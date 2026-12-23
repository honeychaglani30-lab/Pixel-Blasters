# ARENA 3D (gun) - the whole game in ONE file.  Run:  python game.py
#!/usr/bin/env python3
"""
Arena 3D (gun) - ONE server file (no packages needed, Python 3.8+). Contains ALL stages.

It does four jobs:
  1. serves the game files (index(gun).html, part1(gun).js ... part4(gun).js, models/*.glb)
  2. runs the game over WebSocket at /ws
  3. answers /health (for UptimeRobot), /rooms (list of servers), /wallet and /buy (coin shop)
  4. runs every server (room): bots, modes, cars, building

Modes: Deathmatch, Team Deathmatch (10v10, 5x4, 2x10), Gun Game.
Coins live in a signed token saved in the player's browser, so no database is needed.
Set the GUN_SECRET environment variable on Render to any long random text.

Run:  python data6.py        (the PORT environment variable is used on Render)
"""
import asyncio
import base64
import hashlib
import hmac
import json
import math
import os
import random
import struct
import sys
import time
import traceback
import urllib.parse
import zlib

# ----------------------------------------------------------------- settings
PORT = int(os.environ.get("PORT", "8080"))
MAX_ENTITIES = 40        # players + bots in a Deathmatch / Gun Game server (1 player = 39 bots ...)
MAX_ROOMS = 6            # how many servers may exist at once (keeps Render memory safe)
SIM_HZ = 20              # game steps per second
SNAP_EVERY = 2           # send a snapshot every N steps (20/2 = 10 per second)
ARENA = 220.0            # arena goes from -60 to +60
RESPAWN_HUMAN = 3.0
RESPAWN_BOT = 4.0
SPAWN_PROTECT = 2.0      # seconds of invincibility after spawning
FOOD_COUNT = 16
FOOD_RESPAWN = 20.0
BOT_SPEED = 4.4
EYE = 1.55
STAGE = 4
SECRET = os.environ.get("GUN_SECRET", "change-this-secret")
ROOT = os.path.dirname(os.path.abspath(__file__))
INDEX_FILES = ("index(gun).html", "index.html")

MODES = {"dm": dict(title="Deathmatch", secs=300),
         "tdm": dict(title="Team Deathmatch", secs=360, target=50),
         "gg": dict(title="Gun Game", secs=300)}
TEAM_FORMATS = {"10v10": (2, 10), "5x4": (4, 5), "2x10": (10, 2)}   # (teams, players per team)
LADDER = [3, 1, 2, 5, 4, 0]          # Gun Game: every kill gives the next gun in this list
OVER_SECS = 12.0                     # how long the results stay on screen between matches
COINS_TOP = [100, 60, 30]            # Deathmatch / Gun Game: 1st, 2nd, 3rd
COINS_TEAM_WIN = 80
COINS_TEAM_PLAY = 10
START_OWNED = [0, 1]                 # pistol and SMG are free
PRICES = {2: 150, 3: 200, 5: 250, 4: 400}   # weapon index -> coins
PREFERRED = [2, 3, 5, 4, 1, 0]       # best gun first, used for the starting gun

CAR_MODELS = ["sedan", "suv", "hatchback-sports", "race", "taxi", "police"]
CAR_COUNT = 30
CAR_HP = 300
CAR_RESPAWN = 20.0
GRID = 4.0
LEVEL_H = 3.0
MAX_PIECES = 200
PIECE_HP = 150

CHARS = ["character-soldier", "character-raider", "character-robot", "character-zombie",
         "character-knight", "character-alien", "character-male-a", "character-female-a"]

WEAPONS = [
    dict(name="Pistol",   model="blaster-a", dmg=18, cd=0.28,  mag=12, rl=1.1, pel=1, spr=0.012, rng=70,  auto=False),
    dict(name="SMG",      model="blaster-d", dmg=9,  cd=0.075, mag=30, rl=1.6, pel=1, spr=0.035, rng=55,  auto=True),
    dict(name="Rifle",    model="blaster-h", dmg=14, cd=0.11,  mag=30, rl=1.9, pel=1, spr=0.02,  rng=90,  auto=True),
    dict(name="Shotgun",  model="blaster-l", dmg=9,  cd=0.85,  mag=6,  rl=2.2, pel=8, spr=0.09,  rng=28,  auto=False),
    dict(name="Sniper",   model="blaster-n", dmg=85, cd=1.3,   mag=5,  rl=2.4, pel=1, spr=0.002, rng=160, auto=False),
    dict(name="Revolver", model="blaster-b", dmg=40, cd=0.6,   mag=6,  rl=1.8, pel=1, spr=0.008, rng=80,  auto=False),
]

FOODS = [("apple", 10), ("donut", 15), ("sushi-salmon", 25), ("taco", 25),
         ("hot-dog", 25), ("burger", 30), ("pizza", 35), ("cake", 40)]

STREAKS = {3: ("On Fire", 25), 5: ("Unstoppable", 50), 7: ("Rampage", 75), 10: ("Godlike", 100)}

BOT_NAMES = ["Vex", "Nova", "Rex", "Blitz", "Echo", "Zed", "Kira", "Onyx", "Dash", "Fang", "Riot", "Jinx",
             "Moxie", "Ghost", "Axel", "Luna", "Rogue", "Tank", "Viper", "Pixel", "Storm", "Bolt", "Cyrus", "Mako"]


# ------------------------------------------------------------------- maths
def r2(v):
    return round(v, 2)


def angdiff(a, b):
    return (b - a + math.pi) % (2 * math.pi) - math.pi


def ray_sphere(ox, oy, oz, dx, dy, dz, cx, cy, cz, r):
    lx, ly, lz = cx - ox, cy - oy, cz - oz
    tca = lx * dx + ly * dy + lz * dz
    if tca < 0:
        return None
    d2 = lx * lx + ly * ly + lz * lz - tca * tca
    if d2 > r * r:
        return None
    return max(0.0, tca - math.sqrt(r * r - d2))


def ray_box(ox, oy, oz, dx, dy, dz, x0, y0, z0, x1, y1, z1):
    tmin, tmax = 0.0, 1e9
    for o, d, lo, hi in ((ox, dx, x0, x1), (oy, dy, y0, y1), (oz, dz, z0, z1)):
        if abs(d) < 1e-9:
            if o < lo or o > hi:
                return None
        else:
            t1, t2 = (lo - o) / d, (hi - o) / d
            if t1 > t2:
                t1, t2 = t2, t1
            tmin = max(tmin, t1)
            tmax = min(tmax, t2)
            if tmin > tmax:
                return None
    return tmin


# ------------------------------------------------------------------ wallet
def wallet_sign(w):
    raw = json.dumps({"c": w["c"], "o": sorted(w["o"])}, separators=(",", ":")).encode()
    body = base64.urlsafe_b64encode(raw).decode().rstrip("=")
    sig = hmac.new(SECRET.encode(), body.encode(), hashlib.sha256).hexdigest()[:24]
    return body + "." + sig


def wallet_load(tok):
    try:
        body, sig = str(tok).split(".")
        good = hmac.new(SECRET.encode(), body.encode(), hashlib.sha256).hexdigest()[:24]
        if not hmac.compare_digest(sig, good):
            raise ValueError("bad signature")
        d = json.loads(base64.urlsafe_b64decode(body + "=" * (-len(body) % 4)))
        c = max(0, min(10 ** 7, int(d["c"])))
        o = {int(i) for i in d["o"] if 0 <= int(i) < len(WEAPONS)} | set(START_OWNED)
        return {"c": c, "o": sorted(o)}
    except Exception:
        return {"c": 0, "o": list(START_OWNED)}


def wallet_info(w, gain=0):
    return {"coins": w["c"], "owned": w["o"], "token": wallet_sign(w), "gain": gain, "prices": {str(k): v for k, v in PRICES.items()}}


# --------------------------------------------------------------- the world
def make_obstacles(rng):
    """Cover for the arena. Same seed on every server so the map is always the same."""
    kinds = [  # w, d, h, model
        (8.0, 1.2, 3.2, "bevel-lq-brick-2x8"),
        (6.0, 1.2, 1.3, "bevel-lq-brick-2x8"),
        (2.6, 2.6, 1.2, "bevel-lq-brick-2x4"),
        (2.6, 2.6, 2.6, "bevel-lq-brick-2x4"),
        (2.0, 2.0, 5.0, "bevel-lq-brick-2x2"),
    ]
    out = []
    tries = 0
    while len(out) < 90 and tries < 2000:
        tries += 1
        w, d, h, m = rng.choice(kinds)
        if w > 4 and rng.random() < 0.5:
            w, d = d, w
        x = rng.uniform(-ARENA + 8, ARENA - 8)
        z = rng.uniform(-ARENA + 8, ARENA - 8)
        ok = True
        for o in out:
            if abs(x - o["x"]) < (w + o["w"]) / 2 + 3 and abs(z - o["z"]) < (d + o["d"]) / 2 + 3:
                ok = False
                break
        if ok:
            out.append(dict(x=r2(x), z=r2(z), w=w, d=d, h=h, m=m))
    return out


MAP_NAMES = ("downtown", "factory", "suburb")


def make_map(name, rng):
    """Returns the cover for a map. New maps are laid out on a 24 m grid with wide streets."""
    out = []
    def add(x, z, w, d, h, m, y0=0.0):
        out.append(dict(x=r2(x), z=r2(z), w=w, d=d, h=h, m=m, y0=y0))

    def house(x, z, wall):  # walk-in house: doors front and back
        for s in (-1, 1):
            add(x + s * 5, z, 0.4, 9.0, 3.2, wall)
            for t in (-1, 1):
                add(x + t * 3.25, z + s * 4.5, 3.5, 0.4, 3.2, wall)
        add(x, z, 10.6, 9.6, 3.5, "roof", 3.2)
        if int(x + z) % 96:
            return
        add(x - 3.2, z - 2.2, 3.0, 3.5, 1.0, "f-bed")
        add(x + 4.0, z - 1.2, 1.2, 2.9, 1.3, "f-sofa")
        add(x + 2.8, z + 1.8, 1.9, 1.0, 0.8, "f-table")
        add(x + 4.1, z + 3.6, 1.1, 0.8, 2.3, "f-fridge")
        add(x - 4.3, z + 2.8, 0.7, 1.3, 2.2, "f-shelf")

    def hill(x, z):  # steps low enough to walk up
        for i in range(6):
            size = 14.0 - i * 2.0
            add(x, z, size, size, round(0.32 * (i + 1), 2), "hill")

    pts = tuple(range(-192, 193, 48))
    for i, x in enumerate(pts):
        for k, z in enumerate(pts):
            n = i * 8 + k
            if (i * 3 + k) % 11 == 5:
                hill(x, z)
            elif name == "suburb" or n % 3 == 0 or (name == "downtown" and not (3 <= i <= 5 and 3 <= k <= 5)):
                house(x, z, ("wall-a", "wall-b", "wall-c")[n % 3])
            elif name == "downtown":
                if 3 <= i <= 5 and 3 <= k <= 5:
                    add(x, z, 7.0, 7.0, 24.0, "c-tower")
                else:
                    add(x, z, 13.0, 12.0, 9.0 + n % 3 * 3, ("c-a", "c-b", "c-c")[n % 3])
            elif n % 4 == 1:
                add(x, z, 9.0, 9.0, 7.0, "i-tank")
            else:
                w, d = (10.0, 3.4) if (i + k) % 2 else (3.4, 10.0)
                add(x, z, w, d, 3.2, ("i-boxa", "i-boxb")[n % 2])
    for i, x in enumerate(pts):
        for k, z in enumerate(pts):
            add(x + 10, z + 10, 2.6, 2.6, 5.5, ("t-oak", "t-pine", "t-tall")[(i + k) % 3])
            if (i + k) % 3 == 0:
                add(x - 10, z + 10, 2.8, 2.8, 1.5, "t-rock")
    return out


class F:
    """One fighter: a human player or a bot."""

    def __init__(self, fid, name, human, ws=None):
        self.id = fid
        self.name = name
        self.human = human
        self.ws = ws
        self.room = None
        self.team = -1
        self.model = fid % len(CHARS)
        self.x = self.y = self.z = 0.0
        self.yaw = self.pitch = 0.0
        self.hp = 100
        self.alive = True
        self.w = PREFERRED[0]
        self.ammo = [w["mag"] for w in WEAPONS]
        self.reload_end = 0.0
        self.reload_w = 0
        self.last_shot = 0.0
        self.kills = self.deaths = self.streak = 0
        self.respawn_at = 0.0
        self.moving = False
        self.inv_until = 0.0
        self.ready = not human
        self.last_in = time.perf_counter()
        self.owned = set(START_OWNED)
        self.wallet = None
        self.car = 0
        self.last_build = 0.0
        # bot brain
        self.target = None
        self.wp = None
        self.next_think = 0.0
        self.react_until = 0.0
        self.strafe = random.choice((-1, 1))
        self.strafe_flip = 0.0
        self.aim = random.uniform(0.025, 0.06)
        self.slow = random.uniform(1.2, 1.9)
        self.px = self.pz = 0.0
        self.stuck_at = 0.0
        self.stuck = 0

    def protected(self, now):
        return now < self.inv_until or not self.ready


# --------------------------------------------------------------- websocket
GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"


class WS:
    def __init__(self, reader, writer):
        self.r = reader
        self.w = writer
        self.open = True

    async def recv(self):
        msg = b""
        while True:
            h = await self.r.readexactly(2)
            fin = h[0] & 0x80
            op = h[0] & 0x0F
            masked = h[1] & 0x80
            ln = h[1] & 0x7F
            if ln == 126:
                ln = struct.unpack(">H", await self.r.readexactly(2))[0]
            elif ln == 127:
                ln = struct.unpack(">Q", await self.r.readexactly(8))[0]
            if ln > 100000:
                raise ConnectionError("frame too big")
            mask = await self.r.readexactly(4) if masked else None
            data = await self.r.readexactly(ln) if ln else b""
            if mask and ln:
                key = (mask * (ln // 4 + 1))[:ln]
                data = (int.from_bytes(data, "big") ^ int.from_bytes(key, "big")).to_bytes(ln, "big")
            if op == 8:
                return None
            if op == 9:
                self.frame(10, data)
                continue
            if op == 10:
                continue
            msg += data
            if fin:
                return msg.decode("utf-8", "ignore")

    def frame(self, op, data):
        if not self.open:
            return
        n = len(data)
        if n < 126:
            head = struct.pack(">BB", 0x80 | op, n)
        elif n < 65536:
            head = struct.pack(">BBH", 0x80 | op, 126, n)
        else:
            head = struct.pack(">BBQ", 0x80 | op, 127, n)
        try:
            if self.w.transport.get_write_buffer_size() > 2_000_000:
                self.close()  # this client cannot keep up
                return
            self.w.write(head + data)
        except Exception:
            self.open = False

    def send(self, text):
        self.frame(1, text.encode("utf-8"))

    def close(self):
        if self.open:
            self.open = False
            try:
                self.w.close()
            except Exception:
                pass


# -------------------------------------------------------------------- room
class Room:
    def __init__(self, rid, mode="dm", fmt="", autostart=True, map_name="downtown"):
        self.map = map_name
        now = time.perf_counter()
        self.id = rid
        self.mode = mode
        self.fmt = fmt if mode == "tdm" else ""
        if mode == "tdm":
            self.teams, self.tsize = TEAM_FORMATS[self.fmt]
            self.cap = self.teams * self.tsize
        else:
            self.teams = self.tsize = 0
            self.cap = MAX_ENTITIES
        self.tscore = [0] * self.teams
        self.f = {}
        self.next_fid = 1
        self.ev = []
        self.roster_dirty = True
        self.food_dirty = True
        self.tick = 0
        self.rng = random.Random(1234)
        self.obst = make_map(self.map, self.rng)
        self.sboxes = [(o["x"] - o["w"] / 2, o["z"] - o["d"] / 2, o["x"] + o["w"] / 2, o["z"] + o["d"] / 2,
                        o.get("y0", 0.0), o["h"], None) for o in self.obst]
        self.boxes = list(self.sboxes)       # static cover + built pieces: (x0,z0,x1,z1,y0,y1,piece_id)
        self.pieces = {}
        self.pkeys = {}
        self.next_piece = 1
        self.food = []
        for i in range(FOOD_COUNT):
            x, z = self.free_point()
            self.food.append(dict(id=i, t=random.randrange(len(FOODS)), x=x, z=z, alive=True, at=0.0))
        self.cars = []
        for i in range(CAR_COUNT):
            x, z = self.free_point(3.0)
            self.cars.append(dict(id=i + 1, m=i % len(CAR_MODELS), x=x, z=z, yaw=random.uniform(-3, 3), sp=0.0,
                                  driver=0, hp=CAR_HP, alive=True, at=0.0, hit={}))
        self.state = "play"
        self.end_at = now + MODES[mode]["secs"]
        self.over_until = 0.0
        for i in range(self.cap):
            self.add_bot(team=(i // self.tsize if self.teams else -1))
        self.task = asyncio.ensure_future(self.loop()) if autostart else None

    # ---- helpers
    def humans(self):
        return sum(1 for f in self.f.values() if f.human)

    def nid(self):
        self.next_fid += 1
        return self.next_fid - 1

    def zone(self, now):
        """(radius, warm-up seconds left). 10 s peace, 20 s wait, 200 s closing, 40 s hold."""
        if not hasattr(self, "z0") or now - self.z0 > 270 or (self.state == "play" and getattr(self, "was", "play") != "play"):
            self.z0 = now
        self.was = self.state
        t = now - self.z0
        k = max(0.0, min(1.0, (t - 30) / 200.0))
        return ARENA * 1.42 + (25 - ARENA * 1.42) * k, max(0.0, 10 - t)

    def zone_step(self, now, dt):
        r, warm = self.zone(now)
        for f in list(self.f.values()):
            if f.alive and math.hypot(f.x, f.z) > r:
                f.hp -= 6 * dt
                if f.hp <= 0:
                    f.alive, f.hp, f.moving = False, 0, False
                    f.deaths += 1
                    f.respawn_at = now + 4
                    self.drop_car(f)
                    self.ev.append({"k": "kill", "a": f.id, "v": f.id, "w": f.w, "h": 0, "e": 0})
        if now - getattr(self, "zsent", 0) > 0.5:
            self.zsent = now
            msg = json.dumps({"t": "zone", "r": r2(r), "warm": r2(warm)})
            for f in self.f.values():
                if f.human and f.ws:
                    f.ws.send(msg)

    def free_point(self, margin=1.5):
        for _ in range(50):
            lim = min(ARENA - 4, max(16.0, self.zone(time.perf_counter())[0] * 0.65)) if hasattr(self, "sboxes") and hasattr(self, "state") else ARENA - 4
            x = random.uniform(-lim, lim)
            z = random.uniform(-lim, lim)
            if not any(b[0] - margin < x < b[2] + margin and b[1] - margin < z < b[3] + margin for b in self.sboxes):
                return r2(x), r2(z)
        return 0.0, 0.0

    def spawn_point(self):
        best, bd = (0.0, 0.0), -1.0
        for _ in range(25):
            x, z = self.free_point(1.2)
            d = 99.0
            for o in self.f.values():
                if o.alive:
                    d = min(d, math.hypot(o.x - x, o.z - z))
            if d > bd:
                best, bd = (x, z), d
            if d > 22:
                break
        return best

    def push_out(self, x, z, r=0.5):
        for (x0, z0, x1, z1, y0, y1, pid) in self.boxes:
            if y0 >= 1.8 or y1 <= 0.5:
                continue
            nx = min(max(x, x0), x1)
            nz = min(max(z, z0), z1)
            dx, dz = x - nx, z - nz
            d2 = dx * dx + dz * dz
            if d2 < r * r:
                if d2 > 1e-9:
                    d = math.sqrt(d2)
                    x, z = nx + dx / d * r, nz + dz / d * r
                else:  # centre is inside the box: leave by the nearest side
                    opts = [(x - x0, -1, 0), (x1 - x, 1, 0), (z - z0, 0, -1), (z1 - z, 0, 1)]
                    m = min(opts, key=lambda o: o[0])
                    x = x + m[1] * (m[0] + r)
                    z = z + m[2] * (m[0] + r)
        lim = ARENA - 0.5
        return max(-lim, min(lim, x)), max(-lim, min(lim, z))

    def los(self, a, b):
        ox, oy, oz = a.x, a.y + EYE, a.z
        tx, ty, tz = b.x, b.y + 1.0, b.z
        dx, dy, dz = tx - ox, ty - oy, tz - oz
        dist = math.sqrt(dx * dx + dy * dy + dz * dz) + 1e-9
        dx, dy, dz = dx / dist, dy / dist, dz / dist
        for (x0, z0, x1, z1, y0, y1, pid) in self.boxes:
            t = ray_box(ox, oy, oz, dx, dy, dz, x0, y0, z0, x1, y1, z1)
            if t is not None and t < dist:
                return False
        return True

    def friend(self, a, b):
        return self.teams > 0 and a.team == b.team

    def broadcast(self, text):
        for f in self.f.values():
            if f.human and f.ws:
                f.ws.send(text)

    # ---- joining and leaving (bots swap places with players)
    def add_bot(self, at=None, team=-1):
        b = F(self.nid(), "%s%d" % (random.choice(BOT_NAMES), random.randint(1, 99)), False)
        b.room = self
        b.team = team
        now = time.perf_counter()
        if at is None:
            b.x, b.z = self.spawn_point()
        else:
            b.x, b.y, b.z, b.yaw, b.hp, b.alive, b.respawn_at = at
        b.w = LADDER[0] if self.mode == "gg" else random.randrange(len(WEAPONS))
        b.px, b.pz = b.x, b.z
        b.next_think = now + random.random()
        self.f[b.id] = b
        self.roster_dirty = True
        return b

    def start_weapon(self, p):
        if self.mode == "gg":
            return LADDER[min(p.kills, len(LADDER) - 1)]
        for i in PREFERRED:
            if i in p.owned:
                return i
        return 0

    def join(self, ws, name, wallet=None):
        now = time.perf_counter()
        p = F(self.nid(), name, True, ws)
        p.room = self
        p.wallet = wallet or {"c": 0, "o": list(START_OWNED)}
        p.owned = set(p.wallet["o"])
        bots = [f for f in self.f.values() if not f.human]
        pool = bots
        if self.teams:
            counts = [0] * self.teams
            for f in self.f.values():
                if f.human:
                    counts[f.team] += 1
            avail = [t for t in range(self.teams) if any(b.team == t for b in bots)]
            if avail:
                t = min(avail, key=lambda t: (counts[t], random.random()))
                pool = [b for b in bots if b.team == t]
        swapped = None
        if pool:
            b = random.choice(pool)  # the player takes this bot's place
            p.x, p.y, p.z, p.yaw = b.x, b.y, b.z, b.yaw
            p.hp, p.alive, p.respawn_at = b.hp, b.alive, b.respawn_at
            p.ammo = list(b.ammo)
            p.model = b.model
            p.team = b.team
            del self.f[b.id]
            swapped = b.name
            self.ev.append({"k": "swap", "n": p.name, "b": b.name, "in": 1})
        else:
            p.x, p.z = self.spawn_point()
        p.w = self.start_weapon(p)
        p.inv_until = now + SPAWN_PROTECT
        p.last_in = now
        self.f[p.id] = p
        self.roster_dirty = True
        info = wallet_info(p.wallet)
        ws.send(json.dumps({
            "t": "w", "id": p.id, "stage": STAGE, "mode": self.mode, "fmt": self.fmt, "room": self.id,
            "mtitle": MODES[self.mode]["title"], "teams": self.teams, "tsize": self.tsize, "target": MODES[self.mode].get("target", 0),
            "arena": ARENA, "map": self.map, "max": self.cap, "respawn": RESPAWN_HUMAN, "team": p.team,
            "chars": CHARS, "obst": self.obst, "ladder": LADDER, "carmodels": CAR_MODELS,
            "weapons": [dict(name=w["name"], model=w["model"], mag=w["mag"], auto=w["auto"], cd=w["cd"], rl=w["rl"])
                        for w in WEAPONS],
            "foods": [[m, hp] for m, hp in FOODS],
            "streaks": {str(k): v[0] for k, v in STREAKS.items()},
            "pieces": [[q["id"], q["k"], q["x"], q["z"], q["l"], q["r"]] for q in self.pieces.values()],
            "wallet": info,
            "x": p.x, "y": p.y, "z": p.z, "yaw": p.yaw, "swapped": swapped,
        }, separators=(",", ":")))
        self.food_dirty = True
        return p

    def leave(self, p):
        if p.id not in self.f:
            return
        self.drop_car(p)
        del self.f[p.id]
        p.ws = None
        if self.humans() > 0:
            b = self.add_bot((p.x, p.y, p.z, p.yaw, p.hp, p.alive, p.respawn_at), team=p.team)
            self.ev.append({"k": "swap", "n": b.name, "b": p.name, "in": 0})
        else:
            self.close()

    def close(self):
        if self.task:
            self.task.cancel()
            self.task = None
        ROOMS.pop(self.key(), None)

    def key(self):
        return (self.mode, self.fmt, self.id)

    # ---- coins
    def give(self, p, amt):
        if not p.human or amt <= 0:
            return
        p.wallet["c"] = min(10 ** 7, p.wallet["c"] + amt)
        if p.ws:
            p.ws.send(json.dumps({"t": "wallet", **wallet_info(p.wallet, amt)}, separators=(",", ":")))

    # ---- messages from players
    def on_msg(self, p, m):
        t = m.get("t")
        now = time.perf_counter()
        if t == "ready":
            p.ready = True
            p.inv_until = max(p.inv_until, now + SPAWN_PROTECT)
        elif t == "in":
            if not p.alive or not p.ready:
                return
            try:
                x, y, z = float(m["x"]), float(m["y"]), float(m["z"])
                yaw, pitch = float(m["yaw"]), float(m["pitch"])
            except (KeyError, TypeError, ValueError):
                return
            if not all(map(math.isfinite, (x, y, z, yaw, pitch))):
                return
            p.yaw = yaw
            p.pitch = max(-1.5, min(1.5, pitch))
            if p.car:
                return  # a driver's position comes from the car
            dtm = max(0.01, min(0.5, now - p.last_in))
            p.last_in = now
            if math.hypot(x - p.x, z - p.z) > 10.0 * dtm + 1.5 or y < -1 or y > 30:
                self.fix(p)  # moved too fast: put the player back
                return
            lim = ARENA - 0.4
            p.x, p.z = max(-lim, min(lim, x)), max(-lim, min(lim, z))
            p.y = y
            p.moving = bool(m.get("mv"))
        elif t == "shoot":
            if (not p.alive or not p.ready or p.reload_end > now or p.car or self.state != "play"):
                return
            w = WEAPONS[p.w]
            if now - p.last_shot < w["cd"] * 0.85:
                return
            if p.ammo[p.w] <= 0:
                self.start_reload(p, now)
                return
            try:
                self.fire(p, now, float(m["yaw"]), float(m["pitch"]))
            except (KeyError, TypeError, ValueError):
                pass
        elif t == "reload":
            if p.alive:
                self.start_reload(p, now)
        elif t == "w":
            try:
                i = int(m.get("i"))
            except (TypeError, ValueError):
                return
            if 0 <= i < len(WEAPONS) and p.alive and self.can_use(p, i):
                p.w = i
                p.reload_end = 0.0
        elif t == "eat":
            p.want_eat = now + 0.4
        elif t == "enter":
            self.car_enter(p, m)
        elif t == "exit":
            self.drop_car(p, exit_pos=True)
        elif t == "car":
            self.car_drive(p, m, now)
        elif t == "build":
            self.add_piece(p, m, now)

    def can_use(self, p, i):
        if self.mode == "gg":
            return False  # the ladder decides your gun
        return i in p.owned

    def fix(self, p):
        if p.ws:
            p.ws.send(json.dumps({"t": "fix", "x": r2(p.x), "y": r2(p.y), "z": r2(p.z), "yaw": r2(p.yaw)}))

    def start_reload(self, f, now):
        w = WEAPONS[f.w]
        if f.reload_end > now or f.ammo[f.w] >= w["mag"]:
            return
        f.reload_end = now + w["rl"]
        f.reload_w = f.w

    # ---- cars
    def car_by_id(self, cid):
        for c in self.cars:
            if c["id"] == cid:
                return c
        return None

    def car_enter(self, p, m):
        if not p.alive or p.car or self.state != "play":
            return
        c = self.car_by_id(m.get("i"))
        if c and c["alive"] and not c["driver"] and math.hypot(c["x"] - p.x, c["z"] - p.z) < 5.5 and p.y < 2:
            c["driver"] = p.id
            p.car = c["id"]
            p.x, p.z, p.y = c["x"], c["z"], 0.0
            p.moving = False

    def drop_car(self, p, exit_pos=False):
        if not p.car:
            return
        c = self.car_by_id(p.car)
        p.car = 0
        if c and c["driver"] == p.id:
            c["driver"] = 0
            c["sp"] = 0.0
            if exit_pos:
                p.x = max(-ARENA + 1, min(ARENA - 1, c["x"] + math.cos(c["yaw"]) * 2.6))
                p.z = max(-ARENA + 1, min(ARENA - 1, c["z"] - math.sin(c["yaw"]) * 2.6))
                p.y = 0.0
                self.fix(p)

    def car_drive(self, p, m, now):
        c = self.car_by_id(p.car) if p.car else None
        if not c or c["driver"] != p.id or not c["alive"]:
            return
        try:
            x, z, yaw, sp = float(m["x"]), float(m["z"]), float(m["yaw"]), float(m["sp"])
        except (KeyError, TypeError, ValueError):
            return
        if not all(map(math.isfinite, (x, z, yaw, sp))):
            return
        dtm = max(0.01, min(0.5, now - p.last_in))
        p.last_in = now
        if math.hypot(x - c["x"], z - c["z"]) > 30.0 * dtm + 3:
            return
        lim = ARENA - 1.0
        c["x"], c["z"] = max(-lim, min(lim, x)), max(-lim, min(lim, z))
        c["yaw"] = yaw
        c["sp"] = max(-12.0, min(26.0, sp))
        p.x, p.z, p.y = c["x"], c["z"], 0.0
        p.moving = abs(c["sp"]) > 0.5

    def destroy_car(self, c, killer, now):
        d = self.f.get(c["driver"])
        c["alive"] = False
        c["at"] = now + CAR_RESPAWN
        c["driver"] = 0
        c["sp"] = 0.0
        self.ev.append({"k": "boom", "i": c["id"], "x": r2(c["x"]), "z": r2(c["z"])})
        if d is not None:
            d.car = 0
            d.x, d.z, d.y = c["x"], c["z"], 0.0
            if killer is not None and not self.friend(killer, d):
                self.damage(d, 40, killer, killer.w, False, now)
            self.fix(d)

    def step_cars(self, now):
        for c in self.cars:
            if not c["alive"]:
                if now >= c["at"]:
                    c["x"], c["z"] = self.free_point(3.0)
                    c["hp"] = CAR_HP
                    c["alive"] = True
                    c["sp"] = 0.0
                continue
            d = self.f.get(c["driver"]) if c["driver"] else None
            if d is None or abs(c["sp"]) < 6 or self.state != "play":
                continue
            for o in list(self.f.values()):
                if o is d or not o.alive or o.protected(now) or o.car or o.y > 1.5 or self.friend(o, d):
                    continue
                if math.hypot(o.x - c["x"], o.z - c["z"]) < 2.0 and now - c["hit"].get(o.id, 0) > 0.6:
                    c["hit"][o.id] = now
                    self.damage(o, min(100, abs(c["sp"]) * 4), d, -1, False, now)

    # ---- building
    def piece_box(self, q):
        x, z, l = q["x"], q["z"], q["l"]
        y0 = l * LEVEL_H
        if q["k"] == "w":
            if q["r"] % 2 == 0:
                return (x - 2.0, z - 0.2, x + 2.0, z + 0.2, y0, y0 + LEVEL_H, q["id"])
            return (x - 0.2, z - 2.0, x + 0.2, z + 2.0, y0, y0 + LEVEL_H, q["id"])
        if q["k"] == "f":
            return (x - 2.0, z - 2.0, x + 2.0, z + 2.0, y0, y0 + 0.3, q["id"])
        return None  # ramps are walk-on only; bullets pass

    def rebuild_boxes(self):
        self.boxes = list(self.sboxes)
        for q in self.pieces.values():
            b = self.piece_box(q)
            if b:
                self.boxes.append(b)

    def add_piece(self, p, m, now):
        if not p.alive or p.car or now - p.last_build < 0.1:
            return
        try:
            k = str(m["k"])
            x, z = float(m["x"]), float(m["z"])
            l = int(m["l"])
            r = int(m.get("r", 0)) % 4
        except (KeyError, TypeError, ValueError):
            return
        if k not in ("w", "f", "r") or not 0 <= l <= 4 or not (math.isfinite(x) and math.isfinite(z)):
            return
        p.last_build = now
        if k == "w":
            if r % 2 == 0:
                x, z = math.floor(x / GRID) * GRID + 2.0, round(z / GRID) * GRID
            else:
                x, z = round(x / GRID) * GRID, math.floor(z / GRID) * GRID + 2.0
            key = (k, x, z, l, r % 2)
        else:
            x, z = math.floor(x / GRID) * GRID + 2.0, math.floor(z / GRID) * GRID + 2.0
            key = (k, x, z, l, r if k == "r" else 0)
        if abs(x) > ARENA - 1 or abs(z) > ARENA - 1 or math.hypot(x - p.x, z - p.z) > 14:
            return
        if key in self.pkeys:
            return
        if len(self.pieces) >= MAX_PIECES:
            self.del_piece(min(self.pieces), quiet=True)
        pid = self.next_piece
        self.next_piece += 1
        q = dict(id=pid, k=k, x=x, z=z, l=l, r=r, hp=PIECE_HP, key=key)
        self.pieces[pid] = q
        self.pkeys[key] = pid
        self.ev.append({"k": "padd", "p": [pid, k, x, z, l, r]})
        self.rebuild_boxes()

    def del_piece(self, pid, quiet=False):
        q = self.pieces.pop(pid, None)
        if not q:
            return
        self.pkeys.pop(q["key"], None)
        self.ev.append({"k": "pdel", "i": pid})
        if not quiet:
            self.rebuild_boxes()
        else:
            self.rebuild_boxes()

    # ---- shooting
    def fire(self, f, now, yaw, pitch, extra=0.0):
        w = WEAPONS[f.w]
        f.ammo[f.w] -= 1
        f.last_shot = now
        ox, oy, oz = f.x, f.y + EYE, f.z
        hits = {}
        car_dmg = {}
        piece_dmg = {}
        shown = 0
        for _ in range(w["pel"]):
            sy = yaw + random.uniform(-w["spr"], w["spr"]) + (random.uniform(-extra, extra) if extra else 0.0)
            sp = pitch + random.uniform(-w["spr"], w["spr"]) + (random.uniform(-extra, extra) if extra else 0.0)
            cp = math.cos(sp)
            dx, dy, dz = -math.sin(sy) * cp, math.sin(sp), -math.cos(sy) * cp
            tmax = w["rng"]
            hit_piece = None
            for (x0, z0, x1, z1, y0, y1, pid) in self.boxes:
                t = ray_box(ox, oy, oz, dx, dy, dz, x0, y0, z0, x1, y1, z1)
                if t is not None and t < tmax:
                    tmax = t
                    hit_piece = pid
            if dy < -1e-6:
                tg = -oy / dy
                if tg < tmax:
                    tmax = tg
                    hit_piece = None
            victim, head, hit_car = None, False, None
            for o in self.f.values():
                if o is f or not o.alive or o.protected(now) or self.friend(o, f):
                    continue
                t = ray_sphere(ox, oy, oz, dx, dy, dz, o.x, o.y + 1.62, o.z, 0.3)
                if t is not None and t < tmax:
                    tmax, victim, head, hit_piece = t, o, True, None
                t = ray_sphere(ox, oy, oz, dx, dy, dz, o.x, o.y + 0.95, o.z, 0.55)
                if t is not None and t < tmax:
                    tmax, victim, head, hit_piece = t, o, False, None
            for c in self.cars:
                if not c["alive"] or c["driver"] == f.id:
                    continue
                t = ray_sphere(ox, oy, oz, dx, dy, dz, c["x"], 0.9, c["z"], 1.5)
                if t is not None and t < tmax:
                    tmax, victim, head, hit_piece, hit_car = t, None, False, None, c
            if victim is not None:
                rec = hits.setdefault(victim.id, [victim, 0, False])
                rec[1] += w["dmg"] * (2 if head else 1)
                rec[2] = rec[2] or head
            if hit_car is not None:
                car_dmg[hit_car["id"]] = car_dmg.get(hit_car["id"], 0) + w["dmg"]
            if hit_piece is not None:
                piece_dmg[hit_piece] = piece_dmg.get(hit_piece, 0) + w["dmg"]
            if shown < 3:
                shown += 1
                self.ev.append({"k": "shot", "a": f.id, "o": [r2(ox), r2(oy), r2(oz)],
                                "e": [r2(ox + dx * tmax), r2(oy + dy * tmax), r2(oz + dz * tmax)]})
        for v, dmg, head in hits.values():
            self.damage(v, dmg, f, f.w, head, now)
        for cid, dmg in car_dmg.items():
            c = self.car_by_id(cid)
            if not c or not c["alive"]:
                continue
            c["hp"] -= dmg
            d = self.f.get(c["driver"]) if c["driver"] else None
            if d is not None and not self.friend(d, f):
                self.damage(d, dmg * 0.5, f, f.w, False, now)
            if c["hp"] <= 0:
                self.destroy_car(c, f, now)
        for pid, dmg in piece_dmg.items():
            q = self.pieces.get(pid)
            if q:
                q["hp"] -= dmg
                if q["hp"] <= 0:
                    self.del_piece(pid)

    def damage(self, v, amt, killer, widx, head, now):
        if not v.alive or self.zone(now)[1] > 0 or (self.friend(v, killer) and v is not killer):
            return
        v.hp -= amt
        self.ev.append({"k": "hit", "a": killer.id, "v": v.id, "d": int(amt), "h": 1 if head else 0})
        if v.hp <= 0:
            self.kill(v, killer, widx, head, now)

    def kill(self, v, k, widx, head, now):
        v.alive = False
        v.hp = 0
        v.deaths += 1
        v.moving = False
        v.respawn_at = now + (RESPAWN_HUMAN if v.human else RESPAWN_BOT)
        self.drop_car(v)
        ended = v.streak
        v.streak = 0
        k.kills += 1
        k.streak += 1
        self.ev.append({"k": "kill", "a": k.id, "v": v.id, "w": widx, "h": 1 if head else 0,
                        "e": ended if ended >= 3 else 0})
        if k.streak in STREAKS:
            title, heal = STREAKS[k.streak]
            k.hp = min(100, k.hp + heal)
            self.ev.append({"k": "streak", "a": k.id, "n": k.streak, "t": title})
        self.on_kill(v, k, now)

    def on_kill(self, v, k, now):
        if self.mode == "tdm":
            self.tscore[k.team] += 1
        elif self.mode == "gg":
            if k.kills >= len(LADDER):
                self.end_match(now, winner=k)
            else:
                k.w = LADDER[k.kills]
                k.reload_end = 0.0
                self.ev.append({"k": "gun", "a": k.id, "w": k.w})

    # ---- matches
    def end_match(self, now, winner=None):
        if self.state != "play":
            return
        self.state = "over"
        self.over_until = now + OVER_SECS
        fl = list(self.f.values())
        res = {"k": "end", "m": self.mode}
        if self.mode == "tdm":
            best = max(self.tscore)
            winners = [i for i, s in enumerate(self.tscore) if s == best]
            res["ts"] = list(self.tscore)
            res["tw"] = winners
            for p in fl:
                if p.human:
                    if p.team in winners:
                        self.give(p, COINS_TEAM_WIN)
                    elif p.kills > 0:
                        self.give(p, COINS_TEAM_PLAY)
            ranked = sorted(fl, key=lambda f: (-f.kills, f.deaths))
        else:
            ranked = sorted(fl, key=lambda f: (0 if f is winner else 1, -f.kills, f.deaths))
            for i, f in enumerate(ranked[:3]):
                self.give(f, COINS_TOP[i])
        res["top"] = [[f.name, f.kills, 1 if f.human else 0, f.team, f.id] for f in ranked[:5]]
        res["coins"] = COINS_TOP
        self.ev.append(res)

    def reset_match(self, now):
        self.state = "play"
        self.end_at = now + MODES[self.mode]["secs"]
        self.tscore = [0] * self.teams
        for f in self.f.values():
            f.kills = f.deaths = f.streak = 0
            self.drop_car(f)
            self.respawn(f, now)
            if self.mode == "gg":
                f.w = LADDER[0]
            elif f.human and f.w not in f.owned:
                f.w = self.start_weapon(f)
        self.ev.append({"k": "new"})

    def match_step(self, now):
        if self.state == "play":
            if now >= self.end_at:
                self.end_match(now)
            elif self.mode == "tdm" and max(self.tscore) >= MODES["tdm"]["target"]:
                self.end_match(now)
        elif now >= self.over_until:
            self.reset_match(now)

    def respawn(self, f, now):
        f.x, f.z = self.spawn_point()
        f.y = 0.0
        f.hp = 100
        f.alive = True
        f.ammo = [w["mag"] for w in WEAPONS]
        f.reload_end = 0.0
        f.inv_until = now + SPAWN_PROTECT
        f.target = None
        f.yaw = random.uniform(-math.pi, math.pi)
        if f.human:
            self.fix(f)

    # ---- bots
    def bot_think(self, b, now):
        cands = []
        for o in self.f.values():
            if o is b or not o.alive or o.protected(now) or self.friend(o, b):
                continue
            d2 = (o.x - b.x) ** 2 + (o.z - b.z) ** 2
            if d2 < 42 * 42:
                cands.append((d2, o))
        cands.sort(key=lambda c: c[0])
        old = b.target
        b.target = None
        for d2, o in cands[:3]:
            if self.los(b, o):
                b.target = o
                break
        if b.target is not None and b.target is not old:
            b.react_until = now + random.uniform(0.25, 0.6)
        if b.target is None:
            arrived = b.wp is not None and math.hypot(b.wp[0] - b.x, b.wp[1] - b.z) < 2.0
            if b.wp is None or arrived or b.stuck >= 2:
                b.stuck = 0
                b.wp = None
                if b.hp < 55:  # hungry: go and eat
                    best = None
                    for fd in self.food:
                        if fd["alive"]:
                            d = math.hypot(fd["x"] - b.x, fd["z"] - b.z)
                            if best is None or d < best[0]:
                                best = (d, fd)
                    if best:
                        b.wp = (best[1]["x"], best[1]["z"])
                if b.wp is None:
                    b.wp = self.free_point()

    def bot_step(self, b, now, dt):
        if self.state != "play":
            b.moving = False
            return
        if not b.alive:
            if now >= b.respawn_at:
                self.respawn(b, now)
                b.w = LADDER[min(b.kills, len(LADDER) - 1)] if self.mode == "gg" else random.randrange(len(WEAPONS))
            return
        if b.ammo[b.w] <= 0 and b.reload_end <= now:
            self.start_reload(b, now)
        if now >= b.next_think:
            b.next_think = now + 0.3 + random.random() * 0.25
            self.bot_think(b, now)
        t = b.target
        move_f = move_s = 0.0
        if t is not None and t.alive and not t.protected(now):
            dx, dz = t.x - b.x, t.z - b.z
            dist = math.hypot(dx, dz) + 1e-6
            diff = angdiff(b.yaw, math.atan2(-dx, -dz))
            b.yaw += math.copysign(min(abs(diff), 5.0 * dt), diff)
            move_f = 1.0 if dist > 16 else (-0.6 if dist < 7 else 0.0)
            if now >= b.strafe_flip:
                b.strafe = -b.strafe
                b.strafe_flip = now + random.uniform(0.8, 2.2)
            move_s = b.strafe * 0.7
            w = WEAPONS[b.w]
            if (now >= b.react_until and abs(diff) < 0.15 and dist < w["rng"] * 0.8
                    and b.ammo[b.w] > 0 and b.reload_end <= now and now - b.last_shot >= w["cd"] * b.slow):
                pitch = math.atan2((t.y + 0.95) - (b.y + EYE), dist)
                self.fire(b, now, b.yaw, pitch, extra=b.aim * (0.6 + dist / 40.0))
        elif b.wp is not None:
            dx, dz = b.wp[0] - b.x, b.wp[1] - b.z
            diff = angdiff(b.yaw, math.atan2(-dx, -dz))
            b.yaw += math.copysign(min(abs(diff), 4.0 * dt), diff)
            move_f = 1.0 if abs(diff) < 0.6 else 0.25
        if move_f or move_s:
            sy, cy = math.sin(b.yaw), math.cos(b.yaw)
            vx = (-sy * move_f + cy * move_s) * BOT_SPEED
            vz = (-cy * move_f - sy * move_s) * BOT_SPEED
            b.x, b.z = self.push_out(b.x + vx * dt, b.z + vz * dt)
        b.moving = bool(move_f or move_s)
        if now >= b.stuck_at:
            if b.moving and math.hypot(b.x - b.px, b.z - b.pz) < 0.6:
                b.stuck += 1
                b.strafe = -b.strafe
            b.px, b.pz = b.x, b.z
            b.stuck_at = now + 1.0

    # ---- one game step
    def step(self, dt):
        now = time.perf_counter()
        self.tick += 1
        self.match_step(now)
        self.zone_step(now, dt)
        for f in list(self.f.values()):
            if f.reload_end and now >= f.reload_end:
                f.ammo[f.reload_w] = WEAPONS[f.reload_w]["mag"]
                f.reload_end = 0.0
            if not f.human:
                self.bot_step(f, now, dt)
            elif not f.alive and now >= f.respawn_at and self.state == "play":
                self.respawn(f, now)
        for fd in self.food:
            if not fd["alive"]:
                if now >= fd["at"]:
                    fd["alive"] = True
                    self.food_dirty = True
                continue
            for f in self.f.values():
                if f.alive and (not f.human or getattr(f, "want_eat", 0) > now) and f.hp < 100 and f.y < 1.5 and abs(f.x - fd["x"]) < 1.6 and abs(f.z - fd["z"]) < 1.6:
                    f.hp = min(100, f.hp + FOODS[fd["t"]][1])
                    fd["alive"] = False
                    fd["at"] = now + FOOD_RESPAWN
                    self.food_dirty = True
                    self.ev.append({"k": "eat", "a": f.id, "i": fd["id"]})
                    break
        self.step_cars(now)
        if self.tick % SNAP_EVERY == 0:
            self.send_snapshot(now)

    def send_snapshot(self, now):
        if self.roster_dirty:
            self.roster_dirty = False
            self.broadcast(json.dumps({"t": "r", "list": [[f.id, f.name, 1 if f.human else 0, f.model, f.team]
                                                          for f in self.f.values()]}, separators=(",", ":")))
        if self.food_dirty:
            self.food_dirty = False
            self.broadcast(json.dumps({"t": "food", "list": [[d["id"], d["t"], d["x"], d["z"]]
                                                             for d in self.food if d["alive"]]},
                                      separators=(",", ":")))
        fl = []
        for f in self.f.values():
            flags = ((1 if f.alive else 0) | (2 if f.moving else 0) | (4 if f.human else 0)
                     | (8 if f.reload_end > now else 0) | (16 if now - f.last_shot < 0.12 else 0)
                     | (32 if f.protected(now) else 0) | (64 if f.car else 0))
            fl.append([f.id, r2(f.x), r2(f.y), r2(f.z), r2(f.yaw), r2(f.pitch), int(f.hp), f.w, flags,
                       f.ammo[f.w], f.kills, f.streak, f.deaths])
        left = int(max(0, (self.end_at if self.state == "play" else self.over_until) - now))
        msg = {"t": "s", "f": fl, "m": [0 if self.state == "play" else 1, left, self.tscore],
               "c": [[c["id"], r2(c["x"]), r2(c["z"]), r2(c["yaw"]), r2(c["sp"]), c["driver"], int(c["hp"]),
                      1 if c["alive"] else 0, c["m"]] for c in self.cars]}
        if self.ev:
            msg["ev"] = self.ev
            self.ev = []
        self.broadcast(json.dumps(msg, separators=(",", ":")))

    async def loop(self):
        dt = 1.0 / SIM_HZ
        nxt = time.perf_counter()
        while True:
            nxt += dt
            try:
                self.step(dt)
            except Exception:
                traceback.print_exc()
            delay = nxt - time.perf_counter()
            if delay > 0:
                await asyncio.sleep(delay)
            else:
                nxt = time.perf_counter()  # server is behind: skip ahead instead of piling up
                await asyncio.sleep(0)


ROOMS = {}
_next_room = [1]


def lobby_join(ws, m):
    mode = str(m.get("mode", "dm"))
    if mode not in MODES:
        mode = "dm"
    fmt = str(m.get("fmt", "10v10")) if mode == "tdm" else ""
    if mode == "tdm" and fmt not in TEAM_FORMATS:
        fmt = "10v10"
    name = "".join(ch for ch in str(m.get("name", "")) if ch.isprintable()).strip()[:14] or "Player"
    wallet = wallet_load(m.get("wallet", ""))
    want = m.get("map") if m.get("map") in MAP_NAMES else "downtown"
    party = "".join(c for c in str(m.get("party", "")) if c.isalnum())[:8]
    # a mode keeps one server until it is full; then a second server for the same mode is opened
    cands = [r for r in ROOMS.values() if r.mode == mode and r.fmt == fmt and r.humans() < r.cap and getattr(r, "party", "") == party and (party or r.map == want)]
    if cands:
        room = max(cands, key=lambda r: r.humans())
    else:
        if len(ROOMS) >= MAX_ROOMS:
            return None
        room = Room(_next_room[0], mode, fmt, map_name=want)
        room.party = party
        _next_room[0] += 1
    ROOMS[(mode, fmt, room.id)] = room
    return room.join(ws, name, wallet)


# ---- game page, scripts and 3D models, packed (do not edit) ----
from data1 import FILES as F1
from data2 import FILES as F2
from data3 import FILES as F3
from data4 import FILES as F4
FILES = {**F1, **F2, **F3, **F4}
FILES.update({  # latest page and scripts
    'index(gun).html': 'c-pl)Yj@i=vfuqHu++&Osii2AdRV4x?QYT}&7QQ)iJSX4z5M`@pvjsdc}PgISL^?NX8=AxQV%=LZa0zu41k%zya8YT#Y<fNm@*RZb+o*=#xD}l`0hqyv4$OtdhoSooDw&nS<d*4w&DJ8u9e*}U9%f)8?s%RWLzU|5_1*<*e>*VaO1IU=(3?`=wTf4kVeDYr4hTa^fi45*PC_K-sCJ34Z4DMoap7ULqFs<Zn9+=?#n|SvE`@mfkotXM03uv>yhldxX$?_emhx`@cjiL!(kZTJ3Z64Ce~^J&6LJ0a<aP>?ORjbHg)?_H|F*L$D%N1a>$;-Sn<!WCWD1oin9mq^ceGPe}?d0xORG1lwPhT*t|<3&*}O8YHs=14pOH#@xAe-i>(zEgHwBIW7B=4vC|t*J=6Dbbsrcv^yxZ`9v$s94dUDlve4(6uKk*^)y54NCqLan^OoHujC}c^>G>lNzaDNvJ*RO#1onln*3-pz`&IHV%)@_$@tw0uG7tC)J&WOvt?olU<TM=y;aw2HKR$GmD9Ie2!4fIW;P9R<P!jZ2;yv!yG`kC9$6N#qfgQ^<UoG$?{3zKuLFjobUaY8lf0rej*mJft>kFO_7IIzLft(vGcmiY$smsG8cH$&v3wh)$VlI~*C5r8Vr;FYlh}u3)@=#3o;rzWt7=uhYW-&@!8gFU7_rg4l=%cfW68C-~gij)_5b<=e+Hju4dt|&5#sM&o7dTg~O_oD5O+par?CHV)dRetPqV<<>jRH!MX&0mK$eP6)^4;j7hd+)WyC@g%BlfVMa0u}*gmcUtm*GB(KQ=iJ{l{UUOJ#RTJr57mnxzjYF$&i+>Y-xY;Wq&HSrmn7&IsjXY`!A4`AQdJJspF@&nv0cl|v`f>8pW+vP|8Y=+>2PTn!fgg2VLKgJT1e4VPx#Uh;Dt#{G$HrVl!DbI_Fmp=i)A#LuzP2a+dI=n*-Js#XpT5$#P5#{z_vRN8j>Q0zzotCB-vk_kWwZ2<vi&KR2!;~eEBr7q4jruE!Zohn$T$|Y#<Kv~S1)Dy!v-SFSgKHi}8{=Qe_s5%Njl2|1|mE0%`Ucy+D%30NOj43rIdnPrRH9nw9k|@w>km0q!1Mpt)__*v>IFC=EWJ=_BQc*5VvqMb#oYCr)%HFe9))?lruro{S3>xvhvVtOir+Lz4fQshKH0AmZP>;^T+b1Xr{1HR}Y{NR|lyCAq$n3B%0VuiWB%vU~!9zC59EkwEegLHRO#-FVWXW#-Qq@L@Wy2NYI|g?2j;2xxo`+cL^kIJ~w56m1#+Ahr*rSE|@yidwKm{A`n0+ej-H>eo#a!Cu(hMLw-7LxTdNN(Xd2KiYE%doF1ySQkD!wHisL3TB;&;K;p=Alinne667j{<6Pco(#E$Ra*`;uRpw&?DwDvS@_v^x8%h46y`^}tu*MtG7v6Q!lG*Ir;QIFG2CCE_i-OW(An`Mra3NweDI;<98sebun3&?YnJ6NB&r_4cdhR!B>hAf^Ikfqdnl5mANjCvm<qJ$9%68O&d@0^lEneEodE5vIK$Ydlc}=du!<+P*sDmgRte3qlUW2+nv75g`}>)}KrP<3S}Ori73P6`jPerg?#_0TDt8YpJkBP~t-X8XO?0)Fnj#MVCO^LhA#b89u6Lb7JEEjoI`ZZexL)*!K)_25i1RsV-mZsppELo}&vC7O012HkZl-QM}tn@g(097H|7G_1O>vgAN57h6pqmhyy<d3NV9?1w^b$TW$#>FE%Huy#gprw$H#HWCHTsRs!lpXh9Amvm0kJ+wN4}3bR>x)skCqrr<$_!ZkQzJC(9=g)s5L?f%$Fm0l){1skNRFLwa$kgJZ1pVnRji9;6dK)#uXnHV6u%V^pO>;<k>r;IAYTp?OU(h_3>!t-KNAp&iE6oCS&Rf=-?5-BPC+&O3o2Jm%+YELjiotWEQu`|u~rPSEXXr_#{x}i~<D@{I%b^S1k_G*fx1YVs}4AOzBtO68ljxB6X${)BQ!@`KSLNWlO>ve)$e3@9kl#d-z#Q>_H%oagiZ-)hd{i%3G$}}RZkcGCd6KOVdT4*%jbiZ$Shv#W!ZS}>k2n_%K^oLW-Q`(!VsLN1RRV0}Z^k^Kz`MK<v?=lziAWVUyjkwmVD?-1TcsHW!w2vpNPmJkyr=yTIF`Ju(p{Rlvk!hGk{Bp)cO!C^^l(xAf;haN@6COU7(6N1*P?2t(Ms=3A=tTE3tHU&j&N-w#M!i!`Sjm*p--4sX|BT6W&`ieh0|Yo@vP1#0v02A2NYNF&6~SbiHwCH<FEy4ThBiEaxcfZk3oW+KF@IiSaE!OB1k?FvgkuNPNobQURjM|(Q&AAOnt-_#P9i9!c^lMLlx}!(D90!<A{<jVHQg>uG8{)l)0{cwk51-ZE)X2CNOiv0wQZ%wj3tv6RozVHScjsbdP87iYkGTq1vyB!vYZdyAdEb{TH#=C;KV$TeSLeN0IS`5WiLFtdaDe4G9uSCavhgqcnRMh3@qe9D9Pl!8(kc7b6DZ53Kdd#XChIBos5+l-1H`NI-QNt{jn(Bw`8M`m$sCCz3ZFLo*P1pXG#V#J52U7OF4}IuETxI%sJ4Rg)|cBIW&%?=VdBB{x+4wwsD;5bKSCaV~*ktXpm0TZ&p?P3W&f~i)`~oea@DODHakH<(7MB1@i6E27)MMo2yy9T1>aidP`Y8Q2>ajiIvF70T92uJ8^cTtWwS(;l5kWm~=$KK2#zrjYYK-`m@7@w5N;vmA5|{mY&YeB;v!mdeOvfqGWA_D>zoSG_KgXkV>rCi))=MiE=5M*mX`iXA8AXE~2^6y+7t{q#Dm(k_ez+Jx_}*jIXLnm}nf;WBZ&Qcdv)cDW2_poUD%f(xS2?eiZ4Vg3~dSPVG9zT@8L{Pr1QNk<*#|Jem(~)4`*@H=DKtsILi?tOF@dSx@$TUr^anm<ms8KGDY(AR>J6JBZxWl*oRWUwFPm&6Ud3ym=pCO>0(n+%6*d&&@h*<ZagMMOco{V~N{*W>G>Lbq{;~vIG$g-7_|Nzlob^=;USFSkK$$4P@?rf|x7wS-ZU6KuGnc$eBNLBN2Nmwr?_jeyz+tll~SKMiJ6U5gy<Fx4P%$>>C?gvBf)O3wu2OPi*m7*<x&(-+T-3duae}i-2KEHryfijHNk*<4oM2(AX2dd9Ycph`dM6iJv8FB3>zggC&fD+e`o|L!XI}k0D)YQU5A%62WbCvh&HaPSzT$H>H!JGVs*erCCU_W^IUO4M`wUa~0eJAcD+#dD%#*5}60n;4`SVYDMxUxIr6c2?x=(%@>rM&oNs)qQm(>6D?6_Rtm!QcGq%qU3jeXiewHSvJ@Fz{QYFGZ$?k*G+AYD`OlK0Q(65zFr!%-pSEFEX!-C`u;$MR-4zTvyZ|vo8Ka5+^{9B5b3G~^72#C)0`f`d-DvoHLt9>tpuN1PyYU%?w!9!j^tiyJ{6@okM07%TV6|TYL600tm$yNZa2-?;KJrbr4Y$l7Z$UvHNzO9(CIQXK#3VkRD9dt(fVz`3+5op8P&ckeX|b5NSQRK?!BZpRU4Vv?tr0l#h{bn2xY4YM2Ggm_0&w>%yV3qP*<?gcK{;}hbs8}aQxo4WX{d?CyXA@t)mTAxmh50GhZGVB!-`H0T*a1xoGkU^zr-bmZou4o(DLr8Vn=x~-W-(ntlSmyCr!ZOX==+)@OeFwAjjYdjkuf>Bs-pH%O8^+<Ppf2#@u4l&Y^=4Y2|YG;-(e=92Iw<CC2rfkgq$P;*v}uPUR-@M6wK(<2Voz7!;6Lk3P2^YV|o7;Q}-Tdo<SC63k_rEWEL30OCzUMX2(5Y^%b`D{F|7eTP>FryX2Tj26}7&NNw{)ecO-LTBq3yFg{tvjzAjf?Tl{nX@M&%3bREg-i;TfwRz-f2#$rBX5wFw-G&LZB%$n<11bScG)dnA!2`EFPqqUk6H;N8i!9Urdt>}p-?bAzYl?)TllO<I;OG!9ixR>{tTZrw5oPpW}r21(kn7|MSw8X)lLZ?UlqrK37JMb$|=731Kq&(^4*8eZ%@y|97&z`2ez00{PNSM)AMA~qt47^&+_xzkH7rmhtsnmlToMML38>3%g?7Li9lYRR><P7|9IWDZ@HU=DPLlA`N4<aG0aIy?-+q^IK1~E|8cV-pP(nNBFw@~Wt&*Qd}c9t6`i2D$6?tf;QKR{=LCXHrlV2zlZ>zjioS-B+qa+p>+NTUXzNFG;W33|IujEOa7P+|_v3^FoTs@n8VwBck<l$9Y@PB)68hyP0+pOFbf18Gd}m-_y9;A*IL4b_et!4iJ-H$KdOM9gEzt27R2SrvJaa+Kirri<HvY&x7KPi)h#4Qn>3YP2jIqC)hBdh~%#nyIWS;?%C4i&s{n=Fu?&PCC@)1f1IRDZ6kH5bAD1QG3Hrenn%15{N4BUSbf5FzNT~eBHs}CYLI1DAE2!ZSpNEgj<vpFf7LZX=OGneOeU&ct1V)2MZ4oZ>CTEN9Hf`$Vvun<#Bg?0gpMR>HMF$5c29DkqYkFiU9@C~>O=?}>MLdsv?g`|j+lq5d+O>3a4=|pQFTXsy;juy7s?{aNI=#GXQ5ZsYZkaC4N>(~2xfNBXxh(sX=x%3iu1HmLWT=3zXy^R>Q`kLgXCLVa>|8fJ^5Af*%ekL)BhL{~Q*}<|5Xe)Y(In~-C9Hwas3iC!p@_DiDllXpufA7Kf8W3`1ybpa(1N>AESG;(Zu^CNoS)>sWID<em%dK_Fcq&HM@nU(PT<9IY7cc9!S6A%|+%mP870FunEfBuSmvTh5G}-{RU=v~v|Fq>#G<C=iMe}+j!Imv>A1r5*Jr>aKWa}7kzFBRuRRMb|8a3!ha<JAD;KT>aIbm|YA*S`Q-7#Ls!|TTnUcco0z!0oAicAI$y)brohUBk*m1lWt;2>uFe<K<uI~qaTw;)eCnVRNcp`NbHf#l=xc3o85JqyXGAC))isTh88H&8~ECs<0aQYSt9Tu)R_#U+o8FU|(d4s#%$f~zmv1;U+sAY0r6&G2oFvb%Eai&sPku*G~;>25w1X+H@+bVFrL5YMqK|84_Ey(~$GV7B0#omI5SP%92RXgm0)9VK~zwQt^9)ir3>9*<jB>0|K%v3E(wp14bw99kzHt8RiXi&R`0BbcwLX}Em%Dg{o~v@lClxRX^kuC?yA|L~wruH|=c^|n#MoSWagBD*+MjK7=?S{Hzg^8N}^WA)DpdaGMENz20hSXvnQ!~yS1o@(-xs6LFhpcQAW<J5kJd8~PS*a%J!ymmbBAhP)kS;)-6NA*a*w)`LnAbtjl>E%jxQd*0n=BXfk0N%(IdD2bC|88kU(2MmUzoIx`1o&KZO~HQjN9j%f|90OGMg#Kif0N&SAN*$hj=z4QJTO4Wyky-U7(BV<Sjg;;XJ80nAJ(^ZG9Tz<lSQy}wQ>UN3u9oiHtMA}8vJl|vH}Q<9MJ7GaDaZTfLf51flBp88bBQR1lI47$WfRH!Dk;*qVSG_KQKV|GVtxKj{csAtP6~8qY$JCL>+<c(*SH2lHTBxbjmEsS!*NUYAT|5b+f9|*k!=}UjgwxtPPBUxTxh>I&^&u<9i53(vW%R8PM}DF22GuRY(6#Jd+xDjEZ{PNd7J0{{zp#KaK',
    'part1(gun).js': 'c-pmndwbiqlK21p6bQT9QYSJa$(J}*oIYu8%{FPWv3t7bc)finiIQ1Mq(V}b<uu>@o!<-q0u=3}=iTi&u}A;}2Ebr2Hw+&9O+77=ELOYE)sA}q^uwv@tFWx%S)%%#BP5sOBulz#kx!C&Nx!Rkl`iM;CMmjVlEl@;BCf_4T{X(9QkCm?xlFT}TBp^8l451|8>Q4V&nI1Vna<~BRV48xRaLF3yh!6YB`2Fv9v2gJUsd^Pe4)m9Ru%cYjPU83xJnAOj0<WY#Lpo5qf}88aoQfebf~G-Or@EsE{c3LyP)4hy^0r!%13`B<4VO9ClQcUzEJs;-qKP{(|Ho9zdiUSoUXEQmFAfWJL=On!KzFY!I_S$VED~95B{ch=s$du%}TY&S85S&)H=?n)?8I<>W`G5stEM5QqO*R`r-GVUc7$w)2TXE{pfJ0n*Tj`pf2*Ys^a-vjW6ON9#c0<6&Hz`6!ALKHNE=vm*3yNJE2<6dQpF`OO^HZyK1Kw?G4U{rl$2pLf_@o$HELd)jpq~*J+_<E9%*GS8clLrsGun=EX0+zdQZu#Rt^i+k%oR#+UOXo6&UA=y(k@>iPTY7r${W`};$6S3NXMG=zo9*O|JAvx%t)71UiF>~Sac&%Sh(D&kL38-Y`fizG1v_2M5dc&HED8B4Q`x=7|rjE6r%|3-yF!kptLYLbsvizKU}kE^8EoFsF?n7p9Op)Q-2r;L`zijn<oGD+hw2$y-9(VQKP33tn+6LccZPD=IXpDG{}#z(Z6iYh>-*J(D%*QQR!P69zvBmMe`W-Y%gkJP8n^#VCkXXjl5#F2UE%95bWKIJCYRT2M~UnixMp3yqUCNDGnI$EXk$y-{(M`{|+OIpxr_AD;+oBB*$1q9JJ&R(VkAn{g&Dw1kdWa=IlvX!atzSBuu+faSh)zD{d4Ov%BQA@~~+{3f%oQnAGG-_w(ooKl#FT!c3t}R)lm0uqgsZuhKF=ah1ig*((i@eIK%`%C~c{)aC=JPNvW<0q>aQf6s)dWH}I?an0@%X|a1PpOiZ0PSaBC<B$gxP9N)G7vOYK*B?VS-WsBqvgm6b0c;fVx#c#Ekl#aAAz^XEXC9%_`3|0W(XgBd24RL{sZ#rT7&Uo#)h-6Z(z_b41^~u98J~Nmc84p)$wE3gD?9)I=Srt0suL;Dn(8MJ~5mzN%aH+AB?aDAK5xDyutI41myAyr$mL&JZyUhF9uus^9B%)C2sO!f`g6q|+(BhzURWqc9xNHWbsy@#pVfchtYDa6sSN_xs9wZD#M7N7GDFj_ZYfLL@z#(Mwb$M8w8P_~7ij$4`Ru2eYmU#{$DA6?_*Q(Vuv+90pw#Jm$A~#V=3zWyUYx2jAo6<0_|D_4#ak-mxTOJg3ijI0#`({}{GKe2pH<bDD)C3~R?BT0}9bq(QAf6a{flH0G>nWeYy0lOxsZs*G|89D?f)qD$0IyVOCi-S>4~%qJg`c(SocOr?^Ed8hh|yaa7iS+XWrmtlw2a5}rd9_1&}#{Ty-S^KF)zBZJ{(j)+##LL{!By4*65tZo282reQI-nlWNFAv?dMJ`|NjoC(BY+g_!)aR06CsmSEjs>5UGp$(`0tH8$7}vwrWFV$JzYt5p1oq+JR*EwQTO9{dR3Fgi{%k8m68{WoXb-+17>6Rzap9E@x&cb=4-g5fX9!_9ZBl?O+J=H&?rlFQRVbn`aO@!>f{2MJ$ZSZ@neyU^K>q$R7pKYswDQ|N3cycWszUGP!(}TjrP&XGC^mF3>c)rh|4p9K~=>Qo-zF;+CMd&m^>Ar&`DqfP>g6o1!f2{@Xcq7^*;kSKX3CoO>Te~z7qTLM1S|1x4tRuJQf7JyqL`Dgg;h`r5!ob;M;f4U%WYyR%NrWDe|CGOX|P3h2$W1=~RU$(YnMwhF>BJv?xw^{ehtNJCcmA!~ZyW_e)eV1xcqHsz7!qyKLjtB+XUGEJwM?h|wv5VzlpMIdhssgUq6yCzX2oObN*zeq+JnIzrjq0NlN&&uXG9AJ7^zJi}9zenxx-ZT{HDbn-eGU8a?r*$La|wlbT-(`U3h)j*7rWEoD2<Ri`ginx62sI+o&!W!CFCrNYj)j$sg;<%%$#a_#R^SY7ZIf_Tbwb2N_E60RTF*q$E7&9m5RZL`&(ke+?6+{xM({zyxxvD$@M3l!rV71DRD<T_#$p-AJBpYwAb^Se_uac+yx$acek%9nMcgX!Fxh4`t4HDz^foS+??$%%__%1C7d_$X$)B$ksW59InvuH-$XhJ}v2#9-8@1O=m7rnD#`l8owwvk6PtQm2u;f#iVX5Zpyl9YsqG3JwU@`&ksSn20{8M+num_evuahl}6cJ3JjkR*X)aEI75<vp4+uc9BRpTO4BpFX^J5xshI`tl9ugxKsXvZ3@_mMueUU?o$?84>)_MYAfO<d)5w7WpDX%_m7EA9aX-OXsvTg<uT{o_k>ij$24ThdYTSH=*%`h%z+G3-v}KmKd~E@2UE<Oo$c`Pj{7s{B<J_j3s}&pzUspFSW%1r2fPyRV1Y;r)r8c1<und2aNac%VMgB!aRk@?kX2<Fo7j6a9!nG4|9ZvFc8W80rR8uFNkLI5mE3Oo*9~zp%SiqHWX-v*cyn0CG?g|>iy3b4Gi<Uj*E<1OUn`p0B)6<0s6UhGr_afYdn_U&zLBO4y82nJijg`%q(R;L)N*bIx{<cLQzfeU#Ykt;K?P)byc4ITBY;SnbKcD{C|zcbKu4g<|&*-toY~<FRdSS1{ek(&JnRVvY+J9YB?bSMpU9muYUuZrOUe*A@Go_wo7wF^x-98$U9b3P%W57TXPvxgQdg1r{zmx?J7<ruuJts^$6&apzM2JPSfhA1ngSK6G1!;YO(uoN$h>1lB*<}Z=k}s;IfKj%4tIDB+pn|GM(o+(SPbZF*Or!3Y>*ajMOq@@)J)c(p;yWfDsku0g?>bLMVazbwTn#I07+^HpI7&zzjzlS*%<*Vkjf6aoU{FTP#w!DX`4T6y3!rhC88DaZN}r)m}s7fOtSuWk=Vq-*nj<TlU75b=UjMn`j!;H@xP|pwbF7!`d9wGUp*Al$j-v`Dlxv*~1tA>jQd&6i9_9=}i*W75$yn7`tJ|`Pz;?0YV+N+gW)NU8AaK!+&r7&!!<X^I&o}ExCVrT7ER+L9BKcXgtyLf@z_##_mRFzE;=jg8ofvWmwnf1mg-k?pI9>1d6NHIRmGiUb*w8XOU9vF7&U?AP5~#SUf7jH7yzH<P+%IKni#U>6Ir>-8+V6iC!li3<O{zxr5mO8v0`+Bx7ucH9QRDS3$#jjmD^JgHmg%4p5*+8+Vlht+<;5lRA;q8#`ixW5Ayhc*s~du(@B2VAuXa-`tH-x`kGx5{U={kP}vrIK+}zLSmxqM#O{`@f9&f?#@0o`#Pp-9Hr&kq-4T7j>atBp-vhDybLK(*J#uA`_O)Wa+wlGH<4<_#QChsYPEPqTU^5841^(>jL(fdDZj=?p<WHtg?yeD?nb)s5SR;lo71Z#UnIo8n<{7m{o-%p#V9GNx6sZL%Nl-?Hjd;+c5|W-_2dC3E*Ry$lJeEtCeMxRkx@(x#w=rHNSB6oRY5xbRPT64^<%dt*+=zbS5u55{o7?u<B0!u9ftJCd1j57L5ZXKv1>;9$UJmeemdg6UD5R&$q!-B;E4WpjqdBnJanO^I>Mi>D2|S_{zx>3wPpx>h~>l`Mk%d!pNH=3egJEJLI_6OTfvNaJ<Pu)qgQV}=p351m_?2>rVih$b<6oWDc%>!lnP~ID3&g0M0ZFOnC8VIrli13@dqr+_vv*)Vhh0&TFsW0M<>ZuI!@{W5DfZOpH1vbpGeq|8aTBv<pJs!zoiq*7(dIT>QectTCS=W**J$L#<F?khgUzEL|q-v)!TS!#6~Ij{@Kfue5%(Z<)ZMvg~7Ko!mFSIg)fcJvx}5ixDU}JU%Z$nP$Rp0DbEIvvw5rs`2;DNa0~l5ipQ6tmG=rh!)gh8*N>)?-n8eGpXUDRc$v?r*l0X?ln^RCq|K`TP|BYWby*}u>=l1cv}sA}h3LsM&J7>#>v7~UrG@AWY8N6Y<sbC?D(h_{FGS!A{_$V`3~DH`P)*^EpIpQ8Q$k|F5+<rQ%#-%6Cx^)xc;CC;j}PMA80|mW_c)bRrpJ~a>dKy{MZ$O=&rNO9>2xqTKpls=4*JO7H6X7;r#R?&Gl&g|iVBYCZb&akyqZD*v9q^7#B0GE^0CsdBtzFPnuVwfXGx5)>hsG~o)3BkFx?u-j=*yUuU-uM{Q<c79t>Y?shvhGBU-p<847~lfj<LO3>&)p9#wHcTf3fQ)&#fHV0U`CnEpg7fw|n5zjRA;1(f`PIOOV0T2@r72m_K{X%sw()NG?)M++QmjTz+$tlRK>SeF%1jl}am1f4`^3$-Zf?WSz~5lT^pxt8)z^bBD1^GpWE&|8P-Bw0L?-P#nwEO_hyGTglz<~0!>7t++4$WWrpL_}jyC2GoQE=)#|Eb^;ltK3=d+@HL%#oWc#AAiD3ePAB*%F63bHRCxUI_8|xj2*xx+GX|>hSP`@`*k9go;AFR-cOU*Fc`<#Ra^!g@JMT(MB<quEu_*?8XWp8#2DPF)^&!#U=lcu6F0)jWg6<N%3(w}3%=bS?N1L5V9)vXU~q77kOVM7#Ncl?T;MQ%I6WA1fk(TChY$CIbM^Ubfi){8L;7&~DBg>?$iqkR!TumPN2@caqUI;nW{wSkTBp$;>eLUA@rek5b`K8uPpAExe%m((d-&J!awM(Jt5s&nwZG5sn4Z!It%`&=RaVa?*U`ElG6ZF+em=E3<cDNQv+`RZE*(QIQE(cQtnewZ)Vplfqqf~QTX*uM-C0lJ_O96AN8is$YOowBn0M1&SGjLr!KBg*9`WF4?nN4}_c@H(jwc_P5)Eb@iXDfFGQpFgTrWwUjPYs;{>k>0-{9eJMiaX8l%zNk;G`4i12KoN<|7lYt$FoVz#}Ignf9w@9wR5Wew(e^(JyG}VS0u-sj}(W?m0H=-A8+aJ?bBcQr_-5B_!u2r-ZrK0<82j>S`04)`PjDHL@gy25U@|rr_aZiy?;STm*=GR8}o8=N-?qK*BWB{jv)4XhDdu>4CIH^aF+a&?#z2La>hK^PM<2qMl72jdx?}fTWE$ZFG2WxHmOvV@`WC9qo-KFmUEmydNaHqg|RABDFBmUGGm1<K2X41p&d7qIZ25A5I?~x&Y*(KR^-*;vXFCMVFvm<Ie@n?*>-NXafDCnT_pS7VC^HVDyJSCpk1aQt$?Pf68B#N%1_cU{jgT9TZlsxI6m8pEA9}*3(8MY%0%{cx-%9*S#ZZ?3&;sP_cHp>V}hUIB6nD*L^8<-zn9XQupgp8~#vF9=&pj3#%!viN|yv`_3WM>l;=BO<2V<u2K8r*OQp_Uz2#5n5d6;QIU`S>=^wMf7M1=ydnQ6wno$Eg5*+OAv^s8+D3Nz0}zvkG;BLy8}Sb>oJ=KPRfi&y*A$INk(c%Q;<{RvS7DYHWvLK)t4s80&_5W`)8k{MpY9*4!`hqy#f8*JvR`ujZW>;8)MG{a0z)8}a#nQJC6NozEBY<Eu0HBq<CanhEWHeD<1=G5u$XXm78E;ZHqbpq&6LC+2fD}S=PkXYsqo2&V_%>=B5PX~24k}mHupA#zf&cx5fAZNHUGxm(B)x1WZigvE$S_3$MFoMmr<_uq5~h07Ijqa&&$2sYNXtr7%)>`BlMcmAm&dr?V0JN0eZ5~D}em~h~gVYlopLwhx84q3DcA=zdaF4;_GX0m74g=Whom>)Z3-Oup_hKjc_pNXl370cAtr_>|CC~QF7ww7%xS|c*$km8LR=NAzPrVq(3DIjXH;p)0?&gb*xT2%ykZ9K*v_{**;Na?W>$JZqe$w>pxvIEM>fzn}wOOO_P2eE8>h*djGy?ziC%p5I<7Iv@5DnvdJ^{2UXb49Q=gdAjQ%<tUamd37Z<2?L#8VVM+-P;chh;xTw8^=j$Crm3VT8Z98C1;=`|}t0@|!J(9N7gNMDnsp1`X^e_h11L4PDvd0Ss({OZ(!SeBkyEV?sFzy(3aeu$l6@4UOQD4)bGR^!V4VDEp%M{d{AA3^S-PEz38!?GiqUV?!(>%aky0fjyTf~>in|PGWJ#F4!m6Znj2SZn2I@tRQa=~BW+)G~taI!35oNOkvaNl4q;;dYPMXrn&)+AY07r)_)+Ameq9ZP5N4x&9!f&=#FM3$#u9z?s2PX80-AJISB0%(`+qGjFuWwL=M6LwWc^oHZL4F4N(sDm?@a9PfDFv`PU_r41L42-uTt?qevv1BjDj?D_k;_(p#)`s&YqQ=?3=+dRcI$2%%vhACwUAmo#ob8B*H0xFdBngo|fVyr3FYv*^@*0+xa)&s;bQ(Z}M0HQ+=?vPn0CumW;PiQ#CBJDz+DAfJ75Qaiq|>07jbdsM|BDVgfwU%NfJLDU8_TzY11qdL!YvQSx6`SBfy}n=w!~tu;e$@#iNSmH)h;CJ1D35@KBt*^qV{1e55C=-PIe!T10pA!I@ssb>2!41pCT2{`va2b>uQ><5Q$(FeF*$Oo7TbAw*Ll09A!x|DSzcX#-S13f`7Gwu6%NB49a%?u}u(>5vR#B6fxY$`WAl&M+#a;#stY<(912~0Lwhnw!m?#X$&Ak(-Wo>7ubS<6}M4fEN9bHe=?q_KLq+12@&>*%g$c0GzK@;R3xkFsLklAzbztd>6L1WND$|C@6SrID#@#E^qb^<<NGFRM^K?h4R^}&BDcPqj*}==vqRg*Y?T?`%0+seSVzm42TgnQk5}4%5+)nRnNf+-@5g+y3B^!+MaUC_BP;X+kqhgJL+HBGS4TQeiqAo|_=JMpL54~+cf51y5>dHqQRM0pqUNJq>vkUoS2WWBdw$pWaJ8+k)Sz3>#VZmGC!3Cez-kgX)zQvna_-?IVsBv0NK*fF!r7I~HZcNzk#j85pcV1C&f3~e4I0YJYe0BRdTcd`4_!CapOY*jn(Um;nZ{!x`~M^+cvXM_TjSJHTB@CYa;<1gR#WYL({&F6b(-QfzA*AOqk|_p%;wd!7D&e8@x=KwF2FKx`+b_F3+~WcWN~kS0vZFglPo?CQEwER;^pm!AYyQmwu-Zu7aRPzbo;akrOT(B8^%_h^I2rKPwto)Ek-Xo^hTts)m7Ky-hOXSAhuo8bm}u>xUGmL)WvK;DN3Q$g?%ExGf3x7-@{X|Ul<~|<kxOxOdL&<G!D9&<6~W>-k@u4xgHSL2QA(%oU?VMF3y$n494&;BqG^~09I(31Nx$a&mxvtU&fQ<G!NN4*57wA#Pk*b_>K!nh5dy3i2cG{kVK)j*CP_8z8Txu{Qby3BW8irb$ybrd`?@RS7Uk2JolaFfv+Fr8X610CtD1mMghz!AoF^RGi2|kV!*IVH!c>0DOtkIHiRCO`o2^KR*(wz$*OFhen$~@ov8`!ci$<U@grm3@v$<L&Co*0mN9fn>T*Mq>Y%ga+@(6uCGL{xtwitnh`55i);^@H1}(MwV}wB|iTG!e*U->7RgWA;!%-xJnfe>hQ0}nxGpIc_(fTMA&CYh4G|1ej(HTT>MV%b2D(DLJ1kiq(-dd=nJ~4PyYJF#^-?aJK7euV9($H67Ig&ELK>{I3$3|dwG$myU2IjxQR6MDuqeK|WwM~2sn$_V`s%d6as3dl>Yx0k)=`<;x8Zbj@2)Ye9LMF4l7v|B3W<cJyvb?!^oiPfOXQQ-MjcKAKh()k1^{yDgBTT19bz;Xs!cV*`j<!$&_0upOQC(WSp*}bDY|c9AIL$O%1KA4iatmgKxNDY39Fr+;(ei;xUaewn$09bHETCVmBp0MA&Fr$a<o1G>9dc>iTC$+Yv$r}lg}Gx1YVC5tcKr(;Bg{XSdarS~)j5v2y!snHN_Uz|?H7?9-A+`lMj`6&L>XLa<{*bo)5S;b4Z~>~{?8Re>CA81Nkr?@^`vzz^!OlcA4=lB*QB7IQ%mvD0mE0CyKNZ_=C8!dN+V@B#(@!nz|oC0#_r2q;Kub=A8iIL)}^gX^ag*S&M3t)s$8AjN3WqfiLtlIF&uhcSpRdHzrh@bUz+evTWvRL2g=<3;jo#rfodIIIo`q%IN8u1PAZ%sX(%T8<_u(Vy$pBydnBk%s;@Kuf8&rA2q->jx9+DGn`K_n2vkr^U%|>m&o}&h1Nw6yoWV7tZ*`51-N^F|o@H;WcxNObOuxlzbASO~-p9d7+W_=&m-4C3*l@<iX55$z3&!6>kD_!Vl&yX3LQd%FM!kYOr5-b*d$;LwrCvEtc;Gs{?5ng)N33`t?hisGpOwDS2c_MSmR#mMIdgl|!S~!_&I2I_e(N|qo=I{GGb>wfXfE3eX$mqe^d0MXehFm<eZi8g@H&Q54M3r(<jyFsE_S#;aE{Mf(xsBtFSoy8{YpBSCqbuHlpAS6usfVoHmBYw>dnZY`^1QC1|xwlClQIRJZm@Rt)4j}0z1<)q1}9M-yOeZp^l>#)VZi$)DBk>6hJI5Ll$RmKI*cc5Q;PpV=j0=M~CnF&9s>1ak$so;e3><)C2Xf*HibYh~{#9O=vIL+c&yNsI~FIp8f!6kG-Jwb*h!t1kbi!I?rBGdN@x@pWq~kVZ3k{ON8#U)m$H&e&8Es?c+0R%9Deb^-x^IrDV5pm(vL=4EW6OSxmyk`Ebh*U<w@xYXhbe)T2k<EeL0q+no4o(;c(&)>7~4$a>L%Yn>M<w*GTHoyNVrp01ABd2f28PDHqXRYOVvBv+)Z#U$jksR{TCk7UK{vw_L)s`za8yv2Zzj~YH(@+D+8$^455DzuDe7E_nXv4e(N+O*N;1ng&m!Zt)gjfM#^(c`Mz#zgACX%UZ;0*?7xN5dQ|E3@I&_++`2_uw(h@NAnw%DMkJA(WUE@l4Wcw}qEVxM(7gH&E!@;h3O6_dt1*;y_uqk@90)rsHj!7Z4}u9mcH|l6)DDQ&wa~kBo6ddmr=6qG=iBYvYuWA2C2w9kKSc_ck$rYq0p87VhHZb*NXlCpdAfT0yr1-_}$;5pil~$2X!+b?GyR6o@4Raz&&is_NyA<R|J;PY^}AU=St3IXL=TOMR2HBrFGi%<0Ae?WQw$<r0xUV65%i6OpWo^1jl;$VBoHjD2950MG*fBpN3N7k~QodE@x&PZFwSDXL!y69Ba?+za`5JQ3>BJj(A#PU`C;^(V;~-$KN~@J^Ft@{62It&cTPT6j?{SfQMGm@Xa#@K#5mK-=AKvk*?wD=`^OBJqSheftLT2~{nkkyJk+Ml~+WUqm4rEaW^jOzo~Oyg0XMhg4)XoKaz9>F`%Fner9hr)g1E{3<rRgbz07tI7|)#1Kt1hyP1HVaVz?uiA+mQ9amaul3J7lyR29g%JTU^6IoPrj$t{KOqQ=UoD4XVm+*;9L%aQTguq}#uhcaA+>~IDU!o3$NJEVwrsH-31xUh;p)t*GsrXTnF`CD={*2OGXnRm!{Sz^*NN1J5f}{g2-t6^^QrD<TL&fkuI_ye=on$DLJ#!62Kuf6omnQF=81sR*u&{(sOn@hDToT7AKh%}5(qCpII|8;?cG$&Rd*Px>}ew~aAH<cY_{@F)?Tb8p*N)3egS6Cx7QJ1>vN+v`HA>MX5tZhXlckLr|L8zjhLK^Wp!NzoyNr2vzooGV{n%0Jf>x;=lEg?!)3rEQ;^mAQnTffKdp_I_f_!kf#D>jymw@Ui(4D&Ra}HSJJdAzd6OlERLPn_lg-S&ypQ6E7>nzpgKH?9*YwHS4z^>_Ve8id3tmTCLERtB3kx0imP&yB0(>IhFuCJo#f&TK)T2*rVf5Fmw&qv740)i|nVk9Y#~Zny?f2XUY5*IL8aM&3QU_kQsz9c5QWBd2NbApt7NZ`Io&Z{cpQFd11CJk!o~ZA#QMnwd=Nvso=^_$KhRckKCm-TW0!$GK<FW4h2{5GYwKNH^`AHx*aPY4{&yPXJ+aGkc3%^W=gt)=p58s^NL|!$ZI@3(00Yk%J0O0C}y52<Nt9%N4O&a5fvWY`Ps(dz^6A`&cCpb8AudKWysn}q3op`L#;2w}=ZqIPqjwRz;*B6N;5(0-fgi2fZdmTq?`6<%-xpXlZ*OGUg#Ti2etc4bGH>||Vh1`jtDSz@}o-Pp2Bbfk4*s<g!l7KvzgU7VTKN)R!5|VOk^E!f6$PHvga01>xNK7THt2E;eF${HaNB1in)OKfg`ZAw&FL(M|o#fp^_t35<oSo6Zi=cME;Qkaz2uM(op42M|v?UE$0_Wlq=%V4WqjOwm1UZ)j5)bKynL-i)^1|JlBraEN^Em7G!1~AhOItZT43IFwud#iA#{lcZ6I0=A&y&YhLH{nEeEawT{lycQDEq?8-M-1Xwy&~!<n;m76Npc)1zOxm5ZPrMSD}-ER2}rhciOeP7|AGXz&VLhgnjFD?(*_A!`9pv3znXnZX6dY5+aD1H6{Wcko(8#dm0MGbAKFs4<z+~0HzY5wTSqAKtnKjA_dVi<1@^7+vg%QC=)LAn9wydbx-n2>CYmD1yys!BU|$We1OW0J29;bDlS%C#&caWaKGR=Z%G}rruLmwJ8Oa;pgN4W4RR_&#2+!z1Wl{0ATggVQ||iU^I=}Kw-Z8+_QPi6%wIx17O@>3%QPr_8$UV+jkBa8(fx8;`o?)Y+80(O^FR#MqU40F&9Cy<rYe7%WUFvd&dljK9hJ^?c-4XHwtQfXhoz+IK_*7b8w-!npa6&8q$0x0KvJX@v23$EBjHBMtg2fp(e02Bwerd|$Tk;3)l`TYF{k}3tSrwM(JZ-6tM?K%6d~a{>b9KF2uXUlY2d6Ip);%|;*;ksI-RkZoDW|=d-u!B*ROa1J04dTIq$(#GCFzj;qNa#pa2XPtVTkv-7@ilsjfi@-jO&cb~tctY$D^RtYuPM(SAf@h)_i=fT_47nS<l(erc$Trq9{P*_1*B9{f+pkAUUR{@~$%M}PJo4gNdo9~|Pb_uo<H0byTRg($&F0Frx;f{xKJ+I@b-kvE-w|Df(kD@S$zIgThF5`y{rqN<kVQDA8Qy0n4K6z?(6>im|BP7s{03Parp6zpYr^xy$gr8Pf+?C{7F8F;WR&4%cP>2yZ<S-zT2cntL<|Fse1xOT??*IQWT$dA_$S5NtfsT^|TAIR#aUB)vau~mGTsCY#3o!afGQY!&aTu=O(3Y2O^GJz-w$|%or;L35!*<J^L{}AY?^}rKk{$MQ&^e2EnFdly=TJ_Gp#P!mm-Ab!Ge%!o9+^cwbl92c#xZjDc5KT>j=5CHuSYvx!UP$2H@WJvp{O|Ss&V!Ejh=MLqZ*h)GoQB4ng1RL@;2**zezrrgphY3duzECj(t%baDF{wM>fxG}2r3*B;fgCS;_UDB9*@*Kdt1&pRz}^@c%GNrF??;bL!h+;Jq&9yOdYm((&-p_9XwA<jRwgiQtz>_)qBv<D(5((D(2XAf!99A!ELthds-W?85_!V%3WJT^=X`#dJwFGBP#h@G9TxQggZF`yEJr)6jX!>mAhBS9ty2h1UMju2@{)VADFjkuM4{AFI30o5x+*Zj4UFyjkHu+>KgqD^Xw#xm$!hCUUR=+rq}HSZm@y1*ZNP`n%iq#&FA!ynb@cExn8#ta~#>)?INRnL!A;f^4vl^h@pa9RYJs_nkUILUd?HRI;(?rDmeODHL5e^cI-6^p!rPaz_<+KZH|cci`raa*wUDF@tQ9c8;JH7j`{2=>~Hj3Ybp1LM8{`)@FRsDw(WF#i<R6p$lakyveIE8ws7s`DoUkc)45kzHtpA}ExqEq%^yqhv2lDJ`o6;Iv*V!SOoKqAXTqBWL8~?m7SBM!mit9?J;XDcs-g`)-|+JdKVNO!K#B`CvU{#`9sZi_`wOv-fBq&eH`!P@pwugy!SN&foOHEU_#%Q|xQ!jWFd8-+LU<vr!8VTYLX3kpn6M5$pd$+76#sS8@!N*>)scpAUW*@_5r-F%y})2vB*||zRCxW}g2tC9NO5`)Y~;2PH{CtJ`mc<>JFa-=0LQ}S*K>o%b^Qdc(!Oc@TUZBjqZz5039Fbob`(&q0?5?GDol>-ZMwukIk|dq+1Aplow!EW%(Wx6t__lZhR46mW25-gDL&=s3RL!+yJHTUW8{8Kxl>affu^^})R`Oqo;XpQp8FHWzyHLUZ^L-9kE)f^o%5*n80vYaxkT53{SsjcD^)n0vcdWXZ?yhXB6(UiDPG5E)e=Cp27Q9~n?6_R*Ts6DiK9QvEFJV>p4eC?9eY;61So0mlidMikCL63Lu8swz$Omeom#?!e)c~E63Dl_)jFwW)Acv!x{_^?(vI6A-i(q{eZzumKBHuoW?*i@2F-Lcm{7IKg<Aq>Q$pR=_qkGV9Z$kpi*iU*yGM@mqF_c$jW()g(@SC`%8T4MGMgCE#NIu97L_)bbx^KKj1mln$RYYhjB{8|ATzPTZ*v^%Kw|<z7{3Y`thJp}9h#_fx1>En$Z{5)<UjzIM%o1lx_1iIpY6`VcgkQt(I&0nANh*7nEX;9Vua|OO(9@1oV*d+KWL&Ri%l*2p=QLK4Kd>bx?9$A9CuE#Eq@nq@3iCnELKNW$RqR<b2HQ1SQ(xvS2@<Pm9YNNEW_KYaCne(!k^(QKqyCsT{c8inop#O4#Rl=ew~f)Ef}9<>Ay{&AEkbGe7RCOd?gls!zpd?J@?qL_eviqFsH?a?l&CvYNGFy(EeG~we<g-d87@$4CLj8Uv_m4?|)$5hTBeyP3J?`;m~tL^qddnYrEtOM7+7hX9wIa``YpQLw+}_^xi!h;lp$F9eW*ECp$M|z!~Cb=Y4R{85++&FGC;X{0mH}i~=Ko=Y(@-NGGS}ZGRl473jQ`Plv|bbj%1;^L`0UHvU@J@{D7AH5VWV)%F5xVB0O0)mZZ$Jmd|A#UFmdk;tTZ21K{$p%jI#$4lQGSQ-a1@Wk>?W`vomVoM-l0TMNvB}gH}Qb?s{%}rJCMl`oP7&C{lUgGmd=el2p?b3w6<+x(#o`)Vo##RagGR6sxrjDUYSqs)N6E?OQ3U4bHvk({ebM*V~+G-}~{~GQZi63HA4xUN_e*M}IC1<bv5%5VZqeYn9Dts740F8mK2*CbE!mF{Y)lOhZ1UIlK@s36ia6ChXptZV-(wAp!?-74dybkm$!m{u!2>rtzN1b>`d|Vl?Y1gSP0*RGq4*<h=Xu{5zVoUF^2cQ#=-I13+J6*a+sYeZ<kGFunFvk3}T3}ziXm!lE-S^_+F5e3{J4r`r%^(oxZm&o3@S|SO#Dg?fE6BUkDS`N^1!CiVFr{`c#QWf{fjqqn<O2(Gzt2$OO0>q@JZc|&8Ft{RgGm|*_15dofw*1$om1<6`Y}^{hY#cL!7dc=-U_shAEqbmghDNJI@Z?DhFlr@;DXj4&|I;`_`9NvKd$njVy&@P!4+4)&JW)!F^e(dbsUHb;kS?C_~B?TV8a@|T)Rduwu)&RTvvDe&p)NF-Xf9|cXc~mXci=<f+uBvAd_-HlTs09oz3PNc^-Aups`2^Bp#-=;Ze+~s-V5|VDdCg%%@T)YIw%py6&`_!PlU`Uz*G#3v2>4Ci)NxWPI&{+z}+oG}==;fgb#}q5M=ks!?71wYt`I8T3CmkdfXV=)2Yye|jiX4M%}mzNJM*OY4i3^!rTkqFXB&?Dm{>Xk7>}98ZqnB&hj$XDqp=X^Hy>V$~cwW&K0$o?qG*wQkg>s0{T(P1+uTXwYB_#0cpS9keQMNv>#6=`?fD78Ak{R_4w(NgZ{zMUmPUb?fVJM9kRN)?tDC?6X(6d7ujT$~o7271u2419KuT;yM=^;WpbYZQTB;;gjfU)^VZ%n*gJfD(vCa?AAlWxX;ni0bI?5S-6_{4(sOHM^@+Bm%jVLXNKz_uN+wx5cuo`RVLcFFuj$*Fsgk`u~YW*NEu6*jiWb*cdE}G;5&0c;;*IF`qkGTx~bH<`=#a%Q%?!E?TCFJXEV0gRjae8`9v3ZIJ(`g9msGkl%pJI3i$}@kRr&^=Z@jp(uOCd9a3=<kY~rUa=aPOO}8hh=SrKouxhotK8cyR<5PQ=V|={0R$9e)sU9m5J}>K2x+ou}P+g@3E3MSOE9bn__MBi|+b8Oihc>>b>p6h~@nKwSIgv1*^TnI)MVYcJ?VX%%Tnh=As1=2cayU?;OL*QB(8s*R%5$z8InyU&yJEFD7el<gN|y#v?$RxZ%3gNO<*PAH$k6ok_0UhX*22~1Tiwnl&OVK%Bs&-KbS*>U#CPB;9Dj~}PBy<`n17C*7PP<px&%Loqb<0UQSwim{O2G`ri4sgVJmv>6#T#@sja%6Iz`?fQny=|<3Ygs8i(tjQeQ1mLhcjQmySL-Mrm}^JULgSo#DH4yEx2z@SP3vs4tr1o9&L(&-yjZmMeC)d_8QQvUtnq-0mb)R>n2xyLCWNe|hBqQfs9!Gm9&xtA#xF&xc<zG$yuJk+LJt&(X<6I<0t=dC>V)=7rvE>~f-pGN8Ta(V)`^5*F&}eoznj#M54M$YIt%l9sd|zFl!#sJ{E14a<V#Yhv}l>1vydcy2mbD^88x#lX=wLy=vJ`T$`^!<`bhgG}jhjE9252QK-bY*%GBQu2mNj-}*|Dw`#T?r99RcGPsBt3Et^E=TZg3)DAq$buJvz>C70fXdf|jV(e?a68MU&u5f&_nCK3_&%L}bcnc|l-YA)6WD+lBj77RGNS!uE%#rude#k$du^S=Gup^U(RGjiLZ%(x)Oj~Zz2Ur@zUQ(r;ox#OhdHJSCio`9Im|JAGQssPRN!y;b03-XbW`_^@*nfS{SANphzyiR3pLq!)FRH8AB&0#;2;9S&y`=3L_U$4hBBw)8)?)@_n6Z<_GEom;n^AYMFs*#eK=+*Mubu^L?($lDPzJVrPvJ@yAi#>`FYd-blFuOojqeI>WGipq=g>~QpRVZ`D_|38dhA~=TYL$an@if%S559J$aooY6~Vd5~6y?V5&Ah)+n$;1-mHSu{OvW2b|1r^i@l7#+(aZAcp%v_42ca2zvjk>w(w7<72Y`cs&pm;^Zf$QPEc6ZX`^j9PP7-j~TuBTa$RhC2#zaH(c_@FKHIt6K=6n_Y$vWAL7nx%}54ml?l1Mp1a0p=J%M+(YT{Y{=3l*oip1Zr=6K&C&8uLuWXNLlRQ}>Ruz$l*AcEx?Pygc8;1{Rx|REhRrE<=U-2hj?HsGYo+W+K{bQYHQZ139NiooVGKOqPXj-Tp5VYpKmKBBGnf_wvdxK6Z+;!Vm_@cKJy!dNS?RI3d=+@(HrMGV};4#zNHiYQ4VP3xt^ZIR=*KfnTzB8QM#17i?hSXo}&L|EJosS32kKChUN%b0Ri#g_mIx4HZew`6O`y7}1UTvy$c@kR=KEUnVO;Z$Mf4Xa2j>P!i;Xr=!f}6u`%nR;o<G_77j~N1eyR#(m3lv*dM>RvBdBf&u*Q(gyvipDKIG4wo-4nS{bmmQ|@!mR$S5?lkqLjd`#?4Zm+((sFzO~@7T1VrFR@dJqm!dD8NXnh-v^2${BrVaN7xV*Wfsb;)ss^D>dV+8RK%s48G4k13?0ukJ!0Y=^>$thLV_Zf<w6kOE4j3VKX*XMxuoD^;oSWvgXN(ypIjmz5#4ji=Gk($9=*5?A8#69zjs^!kF%EG3`$linP(2^W(R&}yWPrlIj%60fXja$8u2bWQw!`pb%Bi=`U6ZqY&|6;&HE|aDJ$sqcwv<uBJeH7+_PV68uhOx57zkqBiyzdBf4sm#jP^QRWdn1J>%bQJW1gF?c6910r-B}TzTc^D(%EX5Zvv6ao-`Xj=sD%({-ZW{dj=-I<aT7BPGjX^6y9AWMZtGTw<Lz+ZXJZj;+A{h%qH(pK|-)c?TWKHY>A5+_iEX&eq|>eI0g;>g3e7F2N@DX2<ZXQ9W~rm{zI*VvuY9+c#mo|#C?PyFIz6HL;N$6<4e6Pw(o_aDsX3ycQI7bAXwUaW;<lgy|%+0kckir-FTU7e|8oy*95mMt;Mj9&jps?G#&-#_M{RHfMe31FfoNWnYFOb#V<B=JR%Z(caGoa&u3D@xpy0flt;RF?x4+1eMZQ+VZc$V*TrdAKLj01b{Zug{Lk}rmR4u|ok!>YroGp6H>?wZk3k(rM|NL|>O*MzP{`Dg793?X&7M|88y|+&8D1^h=hqz<yA6DCU|jo;4-2<*H#DR9s%YLqW;{}%)d_!YJ3z;70Y9Hzo;xgaXWM?>1o2iVc(r^j-m~&rYhUOwF(ixq|7lu-Z*hBj8=_Mkko^<KZYwn1-e6W=d1$U9rJa36wR*>w+ET+Uk0DDd9hCZ{Cv&u_D(IJwc?J3ITDUbbkuU|@6*fQpR1doA!=QNy*Q>{MR>yFE5jD6}3#xtz4l7e_F*Vk~=9b2wZT?yeuyc6_Pp;hx!5!_u#%Z+K|0QI+XRdYNQpTHDBz-4o$NBOf_DkqHINVTQIG@|caea~SrSL7ISoer_uo^jC0|R_s=2iR;ed&3hJ@>`d_(?6{G;Tt7-wME3qUf{h<`x(&)LU0%&lqjjxD>nxyyJ^Fo3&qLXlKZY(z2{qj9zHkSlPA&ZET2E=gGz~&;~wi6N}C*grLpqrxBM)@9$z-@Pp!<@^P)HL|dOqv~@N<yq=g~=<_^x-=yeVijL)NEN`PKL&$U-D$@5>pv9+SR;F`kq7)bFI=<YQL8W#|gZwX3mwE_r=+=DKMoHjt4pm7z4Dyv$r8r;6o_zZ^cF&gL98~_cvhLdGn=f>jq1(Q(`_Mh-h_Uc++F}9MDh&0Hny5Kd!6!zCzss}ta>jF9mabg$m2rr?NJG^qz&$+d#EO&Zlg2?}ZW75j2}d13q(LdFS!9M`VgmA%e3=QzS6P}fyv9L!JCcz_tFv@+?)BCmINjmUoO9DUTST=T`b;g4ULzO*OS%pqU3Hn|Bb|mv8JPNt1tPL1SURCS5C<g|YuB;8r%bwc)M><O_KlPL4@us5G4Xsu&xF5$l>%3MII#~GL|Q+f*W3{6&==5^52XqEV-sX21?YO*Ia(Qv+B~IrnIn{AAj<grDp+23`DG(79UWl;Hbv7I)eB=I0!eUNAB@JpgadC7Umnepn4YSAuXJ>;6;!WDBs5y)C@GtYKR#wvpU4)(wL#-TJM!Inv^%~-7?Cab5Y4fRC3C}w(QZ}0guxjQd55t0Jn#b(YBgiUn0Fe{!&yb^g4#)^X;J_`DQ$>9?LKu@&wT74HcC57M~ADQ!i^=<vV>zU@*Mn{{qWv6WDDUa_{-XOavEux&p25FKWvy+3LEu>tAGpnkI>D~PW6n3mTz3?3>nAy^c!Eue4ifH`d;4wXKv&iUB2Wzedm$BWnQ2CaaPlCD{8mf;nPTVD2e}%P@OyxCeiN@GQ0)JDc)Li)v@Xp@z7^q%)Lj$FJS%c4C2=#Ju7yd9&xYj{B`_sYx;4ue5i+s8MtPoohAz!`ebZ=-O>D{p+{fCjfOtan{Vn$wwY3co?o1^EwkBQpE)}%P{jQo%*-cmnaO!4O-MBXh2P9A#5rj3%DZ(oJ1+XWl&UtBv=AzfoUzN`tv<c&B<ps9WdvwBt<c)|*G%0PmKV(%q{3|SFD=e79J}UsR^YJIl|F=K*=Y$LtWzb9CpGv<RXBorqyqLlK|Fj+42PDSY>rx_4$Gy~_s9pomJ+hz@#qQDQ^q3pMXqvQ@G3-uDy`tppsx$$)BeRO>qPkOc@fW?ApLxe24OP?f*_VJ$xL+sPsMV3vO0~I`1n75ef!?zGkeU3xZsh1bCq&8-nfWyy+hD`rjrKX@#Sdp<hREU@Wanfo#zwh`MErE$GTb*38;v1m9o(G=`w)Ero+QUr&GVnNYS1&zN~|u<cLE^T^Pqp+?&T4TzwQkwC{TJb)wA`e`TJ2!qqV}UN2vNcwxqi%^o}jA6~q9_w+fZi^KrHM^9e;`U|JYF^Z(bN7fTiEDVwQN&A_X#OcugSI{R<;zc}5?ig_f$Hf~NOVNCI@aYl!U`9{CGod3mudnmy6MjF???fI~r8Aa_^#xqBoC}%pRNU2p?ZJN$Lv~abNj$ex5a1lCni6D)dZJO3+ZBHZ6fP0dCQ>JGX^;V=TCgfmQgB%&CM2+z+_@JWK%C)24ykalDrmZ1BajNtLnE4^il-Gq<Zu*~K@TBm@{EQjXoCGC`iHi3jD{L^A~?mygj_**^iu8h>|K+Q`Yk2qXy0BoiJK?6Uut)sZ=IwP21pLzfd}dgM|a`H7^9eRJ4P3~42bR8Jc&VnP>N&1@JONMrxHX$gNDd22>ye^l6(;l5j5O4HKujG+3qk$Nt2WHbzhOFXznjCT$2so#zwI2^1#2#6q`K5`-6S;)B6rDfql;UmG+c;xkPvz%HHou-b2p&Kx_oUu!Q#??n`>V#~H8k$vnM82I65x>N#so_?o6t2RLH*x~c@;W#3oW(TQ)>)X|@OB5CO4HyuYjgv4!+98(S6K`7cmmQZeZ)W0h-iM3|99<x0;S9|9H<Nu%FQ(lO@un{tmqcRe})<r^t$kVwM3#^Pd-7ASHZp28dHp_%|l2Tvw1r5IeA|RqD=^<n$dGzX=<SijA3Btyi|KD-%Z|!vT{o~XNSa-?IrXay+)D2blAbs*ZAM(et2?OJhubT&n*y^`<mJ1kl<ZM*_CczS$<=n(C_|`fMxx6FmCFi#tGAAT2<WkgN7XMB_{C)-XABP|c-Bvr=i%4*8!uOE~o8&`}&_OACsBec3g6mAPC!BZx{!pWcb>3mnwWdV3P+q1>uZ2V|&C*}`7fgCb^BM8X&6Pw<-jhI{dY57qHSf&VH}SB{8pDE#WCg1XkI!V8VY0y!;l^q1>T?!tp`$Z2SU4z@g<3-y(QfSg^>tVW56}^3IVKe&stYk^c1`?Rz2MA2KplwTosP#`UXT!xXx*}3jV=i<|C+DpF~arrSkQyEj7wS6VJp<t(~Pl{vV{~r_SLO9ApL+A&|ohRvwB-IHJa$aX18EreVYAWh;X2E*f6*vZ%u#%)*~q?T_8%R4ZOL>alnH2yp?KwmEUVURZ_QY=(f>Rw}fx2Ex$INpA8+xhd=XmmEW;EzZ{OjL*lRacq<%(yPCzQ*b0p{q+s`@WlH-j`*nnOLSXBzT>@H8BG|o(uhM9AQ>#^nt^&5<)iy0?hKxE@8!hdHnJ+n$i#Tg;Qit6pf-eVR9Z$GZ>o!D40$+)PPVN47YP{b(;}$yNdjAhyXS<=}kS4@=`?9B@dqu-=%Z;a{L5Wx1IEl|a4Z2EK`puSEk(QP|=m1-k@ng9qS;OZ009q@SJcRm=hpzP-s*f58(cE6`I#MullZjuuPIT6eA+fdJodm$-3pdyjrf+$9bNUiNaOx|Poai{GBm(R{SMzjK#KdHeZ3spPF(d?HDGMveyb?{G8zd1MfXF+M%N*RY-WyJFh(59VJZ#Psk^_C4-d#9L3&?Cnhz^H{3B_V(wbWvtTJj;F7g}N?B0VPlykWpwrC+w*tWuA|`W~^QRXRBixWc~&<|wib0&|2|t3%^^bTmz`i4vw64f#=Ts4bv7tez>Q=*<qh)*S5*>)`W8MLZ#@u`|OjfElO7c%F2f3sO{1?e1RDGVOkg1-ZM2=MFJ#08fKtp@>IiK3`SI5R&ZCe(&FhM6L)P5@<+7p$AqlAN7~lE)b{~Tp*%j-(4+gL#<qWZ^&vA`W4mmoz?PR30Yi^EN1en#ue=j23zfdCEbZ})BBNJ^KJ+Epf}V<#;4Qi5I4pj@pbY2L+`qHsX;ciqn;X2<{tfXA^(2(jZdImOWO*^3LOiJYf*Gq@!KMKN<b31C<VBU>z1@KQsc4p11G^TE|Zt}m7HqBp2OGM2e_1RK5t$JV#6iY?vJ(sq8R2`Uq7NlN-!BSw8MqR-tNQqLDjF%HggPjeHT%m&yB!A@nDZ1*$C5Z)Nt$lK)aKNqv`ZZ_X7<MyR4c!(p5fZMac=J;0Bsyb@5w~R*AjNe45W{^<>S+*qen+N3HhM4o*n|y)Z<JsNn7_BKI8Gnhj#1pm7JLV-6>SSN7y!bAjG>ID+U_7^%Dt?=7L5&18v*ww~p-7{Zcw)?>&9UA5a)H0b;1+kxKF=K0O$S>Lu3q(kRwQ~?B7Lcby<TGN;Tvd+=LW4Fm^O$NBMFTSRp?5aJF*q*o+2{vVE)sTxtT+Gt!=zwU>lBN*~ls>IrcdhUHYkia#gsVFswX5=|-&<ZwAc?c!J+WIklxV@p+gJGckWTr`KNOtRY{l-8Ct14Wu#>@u<SL&NhY+0On6(5+U~r!VEmHJ4qTQ|7oFsF;V(aOgFh+_8ZEknksE}uR51Gj5euYO*J9Aq5H`b;Hj$dQ1G-u4L?=Wfz`oS-`)<LqBComW9$sH|>?0lLZiqO>X5VAG<f#9<wE;!1aAP(O)z+tJpb1rNJyI7J$&R4g5;gU8Z!MkTYYky$((!{BEF{!yd5zXMTy9+lymV3i5W%xI(Lmm3UY7U$}`QFOg?&=8Mz`};LOo^P%4o>wK_FdTg7RMFBo)^GE{1I?E!&}OoU<+Z~efIACi!B#WyTja*C+Ry^h0n#&wbd`s^T>S>p!4-m+|l=zum2Nnu6F}sczP%Nqwm-61`2Na_UlMm4KF-n#O-qY?_*^g&UG+AhHg(HN89&7bCNB!raC%}{kjGq(YplA8shAY&8tif&Y#AM#-RfqrVcM?f4{I`I)3p4q=SYyw#=DG({A(bJ8tW3-*d__`mojHIBwaa&;iXBZ^uT|1JT;ZI9_<}o|>uYINS{tp{0J+y!Xl0>QB)R#L`hKyZd}&rBqV8{ph-Q=VD@E66kfvFCu3W(fmV19XSnQbcp7lStvZ#&M^)<$ldT-XKZ*cIb~YkMrkjP+ooE%^}dQ$v@<;?q8yFcBO`Z?K{zBWZzpN_tt4%~R}**E=XJ0t|39#RN^1',
    'part2(gun).js': 'c-pl*ZF}1`lHdI+P^N9jMxsgT#j+H;m!@gbdz>auoNTV=`gSQ2lo(T_mZbc$uK)YZ3;+_KWGCs~ZMQWA4hDn4yaV9=5A0dV^N<aGW_|Yd*}L~FV0Kl93(f*(ip^OupWpP@s)%{T?4Nm9FIQn5E!jSM&%+fnT3&8)_A*>?r?<x#tMPqQWW}be00Y6)>57*u%wtyaYLnIQVxDa{i_>sbKx<T_c}4H*C1+PWTo*a3mc`m-KkV<>$tI8L6q;;@-R@bNinFRN)2Oy)duhV#Z?4ijF0Nc60*0tJWj@=BioB|cFm}W=h#otI27Gc)d+dXH-qdNPI(-X`cIB|6V-^?DX2tW`{pW_4H>W(~QC*bqa<)g^)?ry!?s`)#?Eu>L_J3e~_#dlb78h*EOD=xHJOu8KFP^=9^V{El{q2`GFv=NlY=56sNM%vR$fb&yQ1SATms6G##kdez4_Q*y4Avwn(=~Dg7=C8GO{==dtRA!GSy<J)?1%W{Srl!`u!i1#z{+Bi$CY*7qaLTPU+Um7{`ebAk0sF1V*{@P|1M23uJ>5d09n>2I9~4PbGj_*#U|H#5sj}lAZBs6LTTHqS(FtOZ~ElvnwNSP>i;I^ICY>bEAj;^!+g<ndB-n{?9%Ksr*U|AdBc_|3fs7$ZSP#I@%tCgUjP01o0B*1P#n&zM@cdYN5r{DgCz8lgdUS54hG_Jn8bsFh#n*FVBP>6h6B+$7;!K5Wa~JYkLYne=H5Wy<rDnJI+wD8s`4B(r33<68LvUer4X~49Un1|{isuWR<rN)-)_e9MZG*{AS|0Ko3T3(LovsSXMp;a#AnJrxF9DbcNe_2tws2EY(=u-mF4tUvZ}X1pb;T_@6z`y2Qf<_Mg^fcT!mT2YZ`^Lc*?vUE3R@L13CPPodTvaX!6ftjJmks`SvIR2M&aUtU<Fm;JIbNl=&m*JD9S-gTEvAi@%3cHuOAp2l4<5{xVE+8g&5=&tMYpM%TouzRAFfJz;AUInvjTN=8)$6KFI&D#5z(7a7N2wnhCdzzATlWY_icBCp{Mbos~LBY@f5e%e%Zn%wjw@n#Cza@_}mTGq397+ow#`leZ$^RVnM$}mn5^Pv~>MXy}UL)-Uy{;=mC_T0mv!@Tdhtp^i_4aVJO&tc=qcg}1Lj7PcWmw>jK=0(o$1ZB*P!ZN<?0EC;mn61L={*tGQWj*yh@4Hz6N|a>9m3mt)(!8JXq@Dt#?X9nSJioN7FyZ|W7}STg<~0F0&fVUBtT-5RW+T?CG_IG^0}uK*w}L@omM-#sTJu#Un8WjUwhrSs%@@<j`uZU@?c~yU7nguZqtOl~;ryICogv!f$HC>YA;llAukQ$iE&baBma|`_|KihN+_bN6<Fs05;f>%kG8(;P)4C|rc(w@FG%d--c~RHJ3iu3I_FRN-z>ym>Vo98qoJ_zJyys?>&$gH*Bnm~aPw%G4{g!sX4yGQNNuH#S4BS+Lz0@-G0ir6hG-j7!Y4`icYDeciu`U>mdg@=-8#<C?HrE*96GN!ET8H^9I{b1fu*T`inQ5SbJ8I_b7Wu6tPw%oQvUoQk{$$u2_&wJTfR0CCk1CUO$Z4QOu<)vcU-%!%_-P;50ro&LK3b;hTg9#e<d(n1t;55^ui#e=z6j<I(NwL^c+d<-^KIb;n&>9Xotc>bBhT~0Aeil7iU1?DS3*`nr+^8<T+YMN<b*CR5l4N0Kn!(iCrE9J71ntLz(R|MTQ4_&Bfr({0~rj1t-~$0j_+rxnC3l9{Q`ct=yw`cq&Y59f1VZ5#Z1g0KyswE(=%AQI*r0iYSAi<<BXF8DcgAko)fHQm6ARt={1jMG}jSWO36k*5ZO3Ya4ow`qX2W98O<jt%9WT|2F~Tb>^@*}X8!`%7>4x^b+wkOx5KOpsA?HPFgx`aN;fPJ10nMC6(xPU-z3xQ<Sc0M>S8TSpPag(>H&(2VlVL(pfEV^GKi)<^_ocqqb-dd^(H+(Ab&RdobYy?s^W@nss$m^sEbL0?AjxwxkqMS_j8A6>J2}q5G(^J(ZE!X4GsMWXdt&Li>ohEI8ra&D1XM9Y#D2*Tev8bX6Sni=a%vaHV=A%H<1Q>;z$(C%~!W1<^EmM084GIZTp4{d)JQ7x|Uucmxe)e>YuR#-fYV-3O67Pqd)ftO01>6PvG}X>%YAeCRtPH70xpr>&Ey|5DtPtbnlE@2xAS$wp{Nr$E)QgzHN*Hu9~n6-o2IqU>-IL+qR&!$Pf{m=3D3iQn9VJV6@SKz)D6WjV&l8ANTmudo*vSizP7~cJZ=QQi8EFSgvvvX01*LtJRT=M(JASHj?1^LqFVdu;zd+u!!Fln;O+>8Z^2FsaS$)UIYIxZky#f_{{Qrldjf~Y=?Obon_VHa|X{3{;E;C&rXiV_eJ-TBx(A-$a!eJOncV}2m;~rn-SL8*W10x1F`6X;pW)U1q-FI6YrXoxvO1ku2~ZkoVn$Nt|LK5=+MB(pkdr)f^I&w7m%wo;Sl-Jz+|S^v6*DCbp-jf(cRl=WB)PRYx2`24`Vl6uOWwezD%>&hQt&T-ll|r0nzE@!Ukv0ZugifCOm#xT`pJzIdgSnA&ez*<0DH<`7!3ms1%Recu8-w*k#JEek!hyEb@~0f9v>Z%#-T)DK2oBy_88COJf*fVX+8+2cz%c;RYVO?*JZh|1~R;1at=wAq~Y^__QPIQ8?yNl34p4Fn2WS0Q$)!*#YQxz`Xe&2`31)Z&C;iL^w<ktCql=C@rIm6UBii2*$sF#h+L#Nwe(8+LW37C|Wo;N?BY0>mJRM1ZzdIK^ST1;*N08byzPMu;O(9%wi{lA^1dg0zU?0b~1(^|IJ?GANFc6RAZp3w)nSIWH52IMuV~1iJ-zTISZV`0noyP7Uj_r*&-rd7*L5RKn3!r(1auF(DP(V60Xt=5Irk_f4vHPRlnk8nka%F1)NXDp~e$09L9*SOXcymPxp}!U_OZA@#ERv-Ck3Cb*0#{BPGBf({1f{z5!8x4Jo`Wgj$qt09hGAk8f=Y@_YP&l^Q16-89d6`Re`a6Lutd6Q`FXo0PL#8q-9aptOTZV=NBqu#b;NSR*@rIzMjf-cR@EAbJoX9sg2t4vZ=p<VZc#iUb+R%L*om?*Wo<fB9gw9IaDoZ-@Mt=2#~Vso36QdBKtrggVY{VDOUv<$)Iq8dnwc+W}u(Vs-cemYXfoOJ1>?Vgtitfp4+NyW@dsrI*^Mis_iW;{XN`m?cXh;Qf)TH6HsOy9CG7;(WN*=z3@!kDyEQ@0a!ruH|qdjwliqe0CyDI!qGO*xO*}prw2|7v>Mkq1LfST$D6mJ0=|SI=7Bb;h{U!tdVTWOYW~q0<@5H+9m;?cf<&@H4`l~+uy|IhqX*$p<CcqE99IMYao<>^;rhTAKNXMr~B|*hl0?!aU3d$u%w*)UTjKH2UaqH|81r%SfV=bbdngZS;vh;AyXQ*BZ@4oYD>K^R~DEGI#^rnaJ08z(%M(Ku66tzU+-FghUfDlzA-#4Vs+Xzx)KHUhu4Up<O<;<tkC@fAb>Ui1PPzV4?q&Vj43S9wnGFS7#VtK1Fx2!A9uAhhnN@FOb!FD1VtF4!*4Xt_~aNvu9h(3onsrpOUZFV>6B;E&hOrUdzNLkMHNNB3C8zD7%jDZ!a44t%msNTATe%TEEXBJtpYcc<}Ru~#0#Q;d31DyJ0<i3rgi7cJ~J$tkbh@bFg(qu@Z1cFY$7A+?7%^+?KPCLZvX+g3S{EmUuF{wJ9mpb%F^h<*oVToG=m*=m^N!RaVm2+Nn@n8lC&v>bNtI}{VbWpQ<KNrM2h{amhHPp)Z0XKQslPv3FGCSHtr`J_><y}n)VEu1SN71Y-sk#KDx96HZwP<<ZHDj)eNz$>-A4C7bD<_l100n{rt^uzx?`={rM-my+irI&2Rv4PhY(I+lzM&?a5)Mtbm*sy6yjuO^?f>s{izZgFoCq{lnl7*B?*t(fh-7_936HY7L7EnO_Rrn_AA9cTPN`Y(ijSKZ0oiI;Z>l7MqIa3V)y{Y>~i>+dKq2;so8IOu-_f^lI9lfFW8wM@J#&jY=ULhtt`9`$!>Ur8KAYFplBl8uuI^Q5O93MDI!`2vmPV^Ds#dkr1JKj-%uS0By&h8_ZgE^N|+PPV=M?q!ViViAz-9tT{v%_)`onG&tX^=Df7pa|=un2c);aGiar4RcKZFs`OSg0)Dy6I#W`nx{DtGprlU{MlZ!?D@w{o`HWk+cQf{8{s~mmz2G;M0l7mxFZAwbPcF{Y$g<_)oCKakpsSG0)~_Uv%%CX*2A>lSf$)D;pplS@X&dF#PHk?z<he#&sX>+QC+zAddK###2xGZ=2;PpO=^%*Cz99EUBK63k`cVX0|KZ)Q&x;jAOz0lfOe7_mWPog89B-ay5tNXfiNgFt#bxZJ+qhJl!>MNdAzo+Sf3GCNU52n$!jQGQ-xx+J(}HFO8%`-~>HD)Sw@Z?(nHvnZWO~&^UoZk9TGlJXVo_kJood-3Ay++?3akpR5@nNgx%p4+Qh3ty8Fi!4o^%3MD$`;FZa1?6wxnp3z~iDlB0Kb0#{21!g}^B_88K}x5-xmu1y&B%x=ns8Y7Jzo7MNNxF<{IV^Z5~LEEw=gw9slDzrk0s-(#Su$-;=H`Q}EaiYBA<|EXjLOoyogb~`JJ2vf$*pJ1DS7u1WeR)9)+k(DCSz=br7B=Wa;vF)7C6tU+IdFcCmG*_=7F-HTiep?pna6w)GwGq6woE~(m%MG7N=zA3rDETriMCk8Rf@)&}=)GkpKD9J5!<>Ht0?}T6atp9@AKW?TYx@w-qj;_#^dJT+(=cDq0V&V*CSZl#k)vjCw^QlO87E;@aTNnHcGp>^9ib8m{?3IE*6yJ|39twYV?QYyh6t-cgKAc>fKZ(*0@<I|aHOPWc<?Jph1jciQ<l!yPG4H`RdK1JSc)PH8*h46Fo+5XX3EaJ^Jyp)R<DTyDDk_$+fE9@IBv<)O{h8#**P_ILWiEJi053Kyy~$Ctaur!UyBVMhdMj&k&>#`ReDY5`shbZ2baq5Mm0d96~hmb2ntlEV5X6pW&*45f+N=kKO2U6A>)Gguim|Q;l3=34TUI-EofrxtJlDF?dPviQH4t$mqq@P7b{+uH@4@FK#0Y0PG<Hzt;0MH%lI|qgIEr<Z<)y3nRgw8lPF1GhP)25oL6`j%pCzLAZD>t4FNPHSy-PgL)s}IeeW^8N~<cp<cP=%gK#_sX>_!VG<qN*1;=?AR=94FOT|Wv`dm@MhDSe`w0N%R-GYla@)~*vv8be6yI7Gxmj>F+d=Izwspbg@>@|g+&u|w40mQaP(~gD-w;(9v6}44?5F0;Af+h$pDx#-Ykw9QoDQ#c9Cz8GeTQVN@*n#KZE3C7&ePp>+z1Z&2%oS)e#Ns*e2|H{`ZbyI{AY8JZuoM6)z^ZpIe|jMswUR(s8^}-`VB%?{$-*jJPZ1|bc6*3JEU~m`0#~?&NfXJpS(tN87{>t`)^Xs_abh4kbk#<j`!7HQLN;ho&;Kpda}#x+a6@ZZ)FNlOfmWFC(tZ1Dt6d@V6i;&*z*4BTFzef`<^qoPho;+9<32%KW9W8;vTvWbWNVD+onnhE)TD~sc5BUCcGOTC^~y{91E3W^lftwZzZ8oG0+b&lX*eXbC$6w+2J~BAR%<-1cFCX9TN}@1QamBVeP8@|MJh<1vWLg;6rrX`dWFir#<S8V2o7`{Ci4lJ67Sj%{Un$phC|&NKwe@Jgxj5}_h1xz*xPr9crY0z4B+j;V(!rgD>Ux0kzfXr10Z_gEnVG@UmWg5{Jz8w;3j^=-DCY>i@(HEaSi??E9ltoy^{L;Cc{nTvJqAv(>n?}2Cz00kk~J`%>KZi2L~O?JnR@|GPp<~(bi7qM(BY*YNkQ}2D9?TLvwjwl$)xV$N`QFffDcsVx@_<HIuGUX{I68RgsCKwt9Kp>LmzYFcYthNx+x`Z8`GAZfSg3rtvGDt$Aq=@vyN+Vi*lZBk>gYQDDg8x`@ASCCR<I2gn6@8U$armT_=6m~_2tXDx?{NkChd2|>G%@Rp$V_vy|7Zt?R{TsB}}j;Ia1z-HB2*CIwNA0T(A(D5$AGK}bmNs+}V)-hCh0U^zt4^NFy-z2StVIUyn#UYl-;dPhRmQ;KTKwynvNUVV25flyiLfzwd{pRNvC#PpSNRyc)61Tv#87y|5u1I{U?r(XhzRd|vTngNbg?^^MU*jt=V-@#H(Gbz6ff;-@P^HD}p_bi;Zcf#7%<h*+cfP=bgi8wxIQq+!f(%$@OjqHZJ_Iz)OtK-&P1nz8JR50pTwH5gB^-O=Ul0R%_h!vwUV(g740jsg|7FDHe3{A{IzmwXLfRjap|JbofHK}6nC%Bc&{tbWBv{Y-5P~`mz_e=ZPdsDI%k_OxFT<CnNhUN^n%h7Gq8+(lq(P<o^a8?Q?S-Qcv*ur?-=vNnVRsLEEb#sx^_wAeU9A~{+Tip_#d&N@W|0+FUv8^K{Emi`jP(vv^@YZo(ZCOwYkJ+8$6?UU1K*nyS+#cP>I@5?`pZpzzhsaBShdx0Fh|NPosj6kTUtAe4gizzd1)<6n2g#CQhitBIK0(Fa8vQ}XUMWCSxn<=$dD;BoZ^3aH0>$<x5ws?MNCOW?nHlS`Tz}CKFlY@O*3j~iUcQAE;3?DTbN3C?u0!<7b4yOLx{i)TA(TlGb+lS!b4cvRKZZ=3mDzu)s^J#FIf@RgWy>SDXcw!tmy|f5HSQqH#SxYQ(Vaz{CUdoG$%`+JVDL_iZj&z0TzpeYC^&g7b^&S`zY|Jh+}|n0Ks7R=SpfC*dM?q;2RS#co-`@PsCbEY2k$-EkA9NMAK)K0$w0@p4D}k&Nnr;EyY%=x7D$QTI1!jfwMc#ppde%0d=n%XjZ!v>M)5ZCZ-*8sy#Is@(E1SjECQaHxXTivlRdq7PRUb(DDM024d+0a){E#&11l9>~Y~rp|+?T0Dr4zH>3=JYW=&z{#gsVS;sJ=w`K83TycT<mFYEAZKM#Nx}pLEz6#b$X7=tjmGWF;jHT5c`PY}EZ(7;PC~`>$1j&;qUCs15mbR0RHRsj`ou%i!udPvIQHl2V&D|&K>0DNj+q$w*QJ$CdyIVq*rxxU?2zmE#tC-xBf5+|KR#OCKayM*78!uG1JOCXPo_Fl2DBP<4xq(DolrM+Q|Jk0HTpU&XMVzM;cVM~zA<H*XD)p@|nNR@Vb_>LU*FRx?3n-pvc#iKKEVbP#0cz<lWwDZ3=`90;Yug;-9{~O@(EQS+J8K}SrKlC5O$adB=&_qA>$lLq6EvO%CSXxc63}3A@cLn+7gVbSYd7b#T_S3Ea}*w*9}42gdT+-_3o}4kk}ncdAwjQTeqt}qUi3(NohH0Pj$#LhUEvQ_lp(HwrGE-TQ;``7(BI4yfeT^&?%HS_+P4bC*w{EQ7n~R9Yg2LE_3}>DJH*nxx#T4zQ{1S(#x+bs+aB!*fh>j-%WB;4iEFcL)P!;P{s+ou9Qr%ds}=W!eh7L<S(od>DsCYg2wdPK+o(|XF{&Xhq`()?YTJ`lhQ6x#3v)?9x6?%5!u-M1H4w~C9GTDTC@<+m$qA0XOpq4ss$ig^p(bu(&@HXu(UA@eO9<8n!UBfg<v_(SCbn+av&}<P4il@O-W%%y8f|diN5=NZ7#yyoPjty7;<~=#*S2n)yTkqnUQ-xOn34@cVndS5Cw{`(5VZ+Vx1u2G;kyuFOd%KP23)&1>${WfzzbOgA=fsmd`L8iH-6A@f#N}x{5pn4-3=#Cey5#LN%OSs`foH$+UEAw#!I7Hm|9k*7X+5C^>j|lQ!(P6(dJf>M`3O6%(tcE!SP>XO`)=B5V`f%7CX1M$heBm3s?{^A_aJU+Jk}VsWV!4`tcleD_fz<eID7GeaQ}x@ihlLiHjwpinhH<mhfFCb`Zk8)Qnr_nm;(bOZwT_Kx^BdGEW6vmoC+);1@g<MYDw_+h<HXNOyyglysw7WDBaI>LLvlwiv4Q^UXk{1})b6Qp9)gek(&ffb=jJerb9Le=v~6uM!B@pNq{r<EPNFW9tAyF}%Q3-=JYSY*R`>s+m;wjjU2abjyIlnc^ufxniiSg0#E`cF{QtpjIw}Y^0_J`?g`Sv4`dkQ9|+V1W2eHs%b6@jMBG6_taIV$Qx5HSKW|H@p+Y3AAa7J#nq~+Y&zLfDW5_Y`GN23Pv&U{x$qJO#GiHrJR5`f;akV8GKeDWzBn^AB?t*vvF{L01Hq|c_=BHgcrDL_G&8*7Sp>pjOmQWo?bKb>X-(T&EBQEsMsX4w+vtg!FgFoR_(V-%xu8>ZEBT0x87wGO=~nU)8&@}Ul3pPcww73T0->NtP-Vj@h!R&VbrlsQ{yL+8OFtB_l85@5W1A~+y!HMKZ=E*}o32%BKqLq7*g;;@$ZhL)Jb4dP$@(m=2*ThYTnR2R0erHgnQU-3koreP@FObp37DU<4Sf*gcb<X6#iy4g=ky7dx0`Y;J^}Mae0~L<fT{FFm$zwtfqzd@T4n1agq++ur|*>b-g$Gp2`5|S;rhPGegiU~=K`H2fwvg>c9srX{c~fruqmLTs8~03SZUTIA<eO0aeh`>K6#+25lZCZ_xZe9&zQ{NNT;;%#c_W;D5RYwq7`eemavAjjytVHb+o;ml`0H$2uK{VXoUAi+*!tpLE51vnIdWz>ab_W+NT1T&Nfvd0Zosoa_r)nR@*X82sK2Db5>>&dKiWW^P%x+2Ruigq$Tb(7jzP<(M#kWUKpwLvqubq0KT;di-l!oLD^+vvVcMW<u0M>H5#rLiF@oSr*#v>>*`Daon@Ej`th-^URz78EnSHr;|HWc@+VYmpPITP0nil&j@Fc3U*)1|-yGZ8=Ev>7OQNOwE>mrQzd)@zs|Sc)lgq$c@J&z3BM}0f9oZ?AOJ%S~b#xoIb!_Z`p)oh5LV~)Q@Ng|bm1J{y<`8=2{F;s&BL3WAdFKqU^&8%H6Mitw<$^REA|Jf%FxA~l<un`fM7L!P`=k{wKnR7rLU0aC3E|__JAnwG=+c=I?gkQqAxlM~yEtG(oUM)j4Pq#w^czbSowrfrx3!SF+zq9rNaN0ao1qlky*d|Mq&WVA8|FFK3^g2;q)A>~@yRj#oE4@=f-+G&ns{<6f7h9}p(ORrbZ@I_@ql*|bCIWj75Rpvr320CJ5OZY@jFl0D8BauO>17_J$kHg01L15I=_I{{pS<XBx>%~$nH#MX)drxrL=Ren$7=%u1@_S?oN@J0At@e7&Hc*yL@QJ8yGys3n1#+9ocvdR2Um6K6D+c(OP4e&gzR3<lqXf$nhxGugpICo>|VWv$fl|vx2Qp$V{61T01-r4vAL<TE9cI5LbX0X(o@sIN-t7Iu#QZIo1^|M#oIH6as?kb8b|xp6>iAjJ&iKXxG*8>bUl)4s~69^x1C`e6{ZtCyEXC`@kZYp8}Z~e%LyGU#zvurp@&=vKLsllmR*@ZC4xz!12M(^P^i^wkvV2tvnl^H+JTMBiZXr9LT0_7_=B6%dv4hy1Wpqu~X$!9~;*OwZqv6_QB;<WS3I3-~oa>7y<D=X1j{!<LF>A8C%CTNUfua=8k@hyE)%oLJ+BkEb4_i-;E4xE?lA6Rin2k%#+wyMMleVmQp0@>BCyPg8{7=vk<m!%dkPb)7ZVI_z^t(HlSu6AwgEALD;>WYlNRH=-gbD+Xt9j;9DM(FEEXyM(a+r`L(!ushsw)=9;Ub$mONY?nT$K_4UF(LT0)n#whR4t=jF4kvNvU<5V_oXY%?zq$tIv?i|Ke?rkJGk9PLH>#-p4XosUM3vKEGGk^NDU?-eV@5GKRka)`|uA5@Q6kV{8$s2QcY-CEInR(S490cCFE^=|Z9Fo0N#j{IZxor2{@F|OyMFDYwygS`v#)W8xNO<1fbFQxnmp<o;1&oSC7!ZJa+mtoP0LF+gWJ!bR7s4f3-OJ#Zi{h$_ZEf`_*CsVc(mbt}ctxI7={1>o*8-jze0gqs2A0Zm4SRkO2!I$LKT#S05X@&##z+&h;Tdqkzu;MJ@Dj2}gkfY9=N(_0b=fIiL?yOj;D{pva(O5F7<+DVbQkmy1ITzwI?oLZ3)irAc)&pRYL16P7u*$KVa?JSXSdf}Z~b3BC2{i',
    'part3(gun).js': 'c-oy=dvn`H4*%bu0%qDC8A~+fS5h%{$FbGNrEW8RG`+f>%!*t|j46^OmwLJS?gwC(6lpuT&SfUnJ^(Bh!2W<;?!JW6TqXkc&!G$NPcN@wAM8Sjv4nl64`Ck7#4wf+h`eyO0N{g&@1e{<r66b&L=r-l%c6h**l7+*WH4}C_^^8gV^Q$@Fc<f-1E;&^P$(($4qRm-kTAhXo^#>l?v_0&lR!mj0=5GWTUJ>}B+sKjS^icu0(*NNC1E;ue-KmYKrU68C;nEDCWQhTgJWn=;37CcE%&MeH&we-QCu;7g@bnC!0`!$X;4mOqTIhqnJ=$oECZG1IO%UOTPAW<xLH|D?0p>D+I<OK{0C|-#XU@9E_EOGp=F<)UVi*}@C&YR;2!u;|J&V#Njir(O~!0h5Xc(lVxAbr!7tZ?%a7+jU0pNpq2Fc<;uP(&OiP%SNIjI~im_A>RRS(ffB*RXhjZlK+v{-ea_}4WUZV%j&IUhYvv<^ix0k2y21JDI^UKp8u(^*myB-WKiNgKXuXl3s@$Ko^I~;xG9(K5Y^Pb4vBeaAj;;kG*BIj@+GTUir9fi<6fmtNyhL%)&fHdjDNW=v?Dhm7Hbzs4NSNwM==KNb^`UhRZ4g8h)scA1FWtx+S<}C}>{#J~}s3QxP;zf)bjhgh+@CmC~Owbb{6e-Bj2)$p}<1%sFPX$sZs7I85nn;*Wq>KwKjgAMcaK14^LE`IR3UVow9K@1(wpFNQEG-NlBy*KqsIwHelPF}dUZ762i-#;NB02?qF)Y%!RML;-NcBBGkH!=F9i~d9)Be8qwNEm-B96vMKVZxFBb3-JqLu9LdD%jD=aM;Jd7fs#o#G+sd$5-+;5Gh#;d$QLf*m~IT8}b((5nR^4(uLEf*myd%r3-8cF|6v8zqHQU8ZuJN+%|Nee_v!O@{Oh#aYDKEDOVj%?|c)-Ab)t8ZKRxmcazt8j4b-+Cqn9kX$6iD9xvRZpCQ*-|a5W)G9K)N;9qNtIz9-G;Kw-h1X9tX(_$8M@su!bqq|T2wjn7G6~NnQ5@Rnd<=m{Xa}GJX!3>d38NVX4@_J<Q5Z2MU@RI5Vo?;oXbiL_Q7CcrE8BX3+F4F(^$D(BEf)Om#e&9SD2oPKYYo!{d~v-1*IPR_VJ4rMG_kF@jDvJ4FVYZ?lGTBYDW)ArkgCuoxuWwrWhz{2+UWiLH{9O&Z4wv#J`lmAVc7)bXn`8K6Wr0774n~G)6#?ZIOhei6gk1!Invf(qEktfoM8g2$4KZ_En*ZYoV8iCri14>CP)pG*FRnk2JR1eS~6hLj4Q&>@X+qK<(659p1Ba13l|^K9F3~-Qa1cJYzcguF7|E5#TfoRPp7{QKOvYInFypSq#e4LFs?9K?G4v&obZs5<r0RH&8sZ7i>R(9?o=%7V&yJKj=MsgIW0%U_fZllNvRYaQ^1>J@EqpvZFW)Mfs^jEj8&Ay%PZ^&onI@03iwEKyK4{KX_UBhI)}8byKqp8J$MO42fBK4X?lisRnx9&T9(h2%~K^<{1Wxz-Ms(FuhIXVOcJ@&X>3Hb$<7}g#``gP`d>Jf=5vvU5Ean<14ZiUgC%1)ZQMS^oI`#WO`j+Fury-zR@}b6gRfiR8_Q&@CU+aR;y7~MV4M}oCK*kaBMQ-(K$7novF1P@8SqeENDOyO|2-G~9MB(c5d{1AuOVdod?1cF3TXwVy>WHIpm-UhQ84y8I_4dH0_PNy%roW@W19!g>*ChC>%h1VV@~kmws*%lUfk~8nKUnM_pzz!SyfM~#=NNnIOpa%>FW_h=b7xYUX=dVjYEi)Y_86cBTB~hOuNJ!WFn_i&G0tEAL=Z)trpZ?>Gq1+sD|!ggZc#>VUJrneS5U;7AR=>KYgqK1m_7L4URe*MSqS8<>qpl&ZMnj+i68p%}&O|qh?mfN<|0>jjlV2a`^<G>X|_}Zp^M>-Lz4fRVLCF;zLbl+7#LF5Ag5Y)dd-jWHP5DERsOFNjm@H_9<?j+k1i=mjz;&l&uVDj?xrYB$OH=4TW(T#~m1wGdBe^M>?VS)68Ik!EAQsau5-E&2&|lH}_sG9ahLOS!SuSXBaPC)Q9kJhVjDfmE+fPLwJKKk*8QO3^Aka41Iu9>*jHxsg?m$Iv&Te>60rri^UQhMT%~d4Yb}(U5QZp&cp{sXlOqGmB-{Ci&kwr-LKeLDZSMhLqo#@m25H`xmwrZ&-(i5x<rimHR|(8V-420)j9>=%VjJ5$|~ToVn=X<<6|r}-pS>_a%!{agv%oIkU4kUHagG_OpLZtyD|Cpc6*Bi9~-5LL}cyaq~QuIMw(VPIG@fx7yL;7OcaVL3MrCj=3+w0*(TU*MA9~!ohUX5#@Ez^p~e_=v<HDP3~32YeFib^?CFjMGXhoWGL(ti1McY1=Yc~WnCRIf?&vdejAj$JukL)a(%79vMMRGT#}&;+Z<52_yCT1T^9?YrP=jpM-C)KE9C;p%H>3IyeEap0X#{!Wcw!A8b)D!ISkOJPbLI4wO1=@OMWS0tL{mEx<|pvl^PDHgu6>M1y>@9SXDHxFWSb30_g)9~Fiodcdn=ESMl#ay%7`_Rv4(q((dIQOiTPj3%zlNb(Q^;*!fq8}uF_OZEE?%iT~t?d9+d_?6c=K}gxt*25L&ql(Vms1gh|G{!O&JwfNASLX_@m&kX&Rj9@cQ%dI~V>+BO?}8^&pHFGCx5wCX@kQmbl=igkKligL_<kd_M45n2Xgv%;zZZZ+Q|Qg@B2Xd#R0r3Y_rxp+$>rnJIJ>B?miM3p2E%6>#g)svy9ieMDKc|rgx1Hq>8NEZMRA$(&A9NF1vyON4?Cb^C7Hg+AlOAk)yo#lw43cEcno6-2hr=p~k&D0YtxD>>+InBsoLwDiv-yXUwST!bBG`!-;RnKXqFOorl6rg~RcqonnWC-^tJuNUWLMpg%4qK~6Xzk%Xa~#a8y@9a|mpNv{P@X_fcE9BtR6CZ7zjB2H7!IUJz$+~<>_QUk11S`&^z!xK+Q`NNSt8rcF%I&Oj;K0&Hlm@GL>bZSP+=|EDk5f8l;Ev5yrB9E?KmRzm@$^-y4h=#<CvuC*rIj?M9o_3Q#s9O=gs#gT?sy>YF1+$^ZH5Q-!~WUVOT1~)mAMAmuiaK-X;ZH{fdg=Q_od8jnE68>m53}SVgnh+;{^Xo&x>!*VoU14jOty{#L}ycGeQ!K(`^HTZuS%DgwDZ_lN}9-I3FlRWa)bh{g#^acT^T5}O-hSm+t^8c9NGtgrXy{6F&c4>r=Cc^HJMps!94b@5hdUQRpJgQ}xRDShJlbQ<(y>B|-)hVBtE_YhS#mLSAPDCo}_$c^r#I!Yrl<|OJ4BrB#{RdhjGJVUn$OVYf8(quvWbnDx%ZI@x*H)eZD0JDF%;f<py7t?}20(A9tU0;K$J!O0xx=7g}a;Lf)ZRUIJ`DY4ss(++w_V06*toO+6rG`>$%{EP4r0~A0jVR8@eBnBQLr>SC=KiIg7M+-qEWUEyxcMGhaN+R1)AUx3xqO;F*;n5&%>c#J+GMWQ%_T|_ng4iwLGS3+o8gIth{cY=>oYFi4nFkNKAnsmB;6gJ!2NW0@+ORCz)!))e_BBrr+NRyw?e!c9yDHWdwbd9Pm6^cfGMsSAie{OKe1HL{+JvsJcm|mz$}OhomhUe&>rRD(MwkY8qFPpuk)7(i_51K?mfNfRFR1Z-|libVGh?nxocGg1z!Z36~$~5AhS(;%vzCP(g6dD<{)I_YPU;WviH5_HxnzKSk)6GZHJ;)B;zm|jcgw3n7Y`It?SaZ^(Hl=;>+W^p5ya$>rH7^1?#3p-Q3uozoIp>)28Ck9|SDFc@=M$#$2K{uP#o-_Bd9qt61TsI8xr5uXXicjj|+Sn_WUpeZY)d`tciY)YXxo2WWniZhy|u<deoV-(1`DO}_)%yn^2>m;?Nii(j$G%cD@X?rgyq9wvgelg|0c@F~JpU$Lt1R~^Q&oo6t%qSPV1@i9M3V!gcA(b0&pKra^6l~I){%_9-(muAGENW~J(jh8ig<EH1dK0JQ(H`U8yuRZ&fm5x2)&47WVa-IwCsaB?!N}MaOB){i*%{)%AwoB*qmY_ev0@klN-b!-%>_$QhH1%9yVS^O>ZPq0@RE4mZs9@2J54Ad=#8^a0194ny3!eSg|IB9eC*wEw!;m&aKd$b5&^>Nn>GtFA$UJx2pgT8o=Hs&FrP|1h*Xnm#D?Z%?kh35!6THNy8C^YQB#^B?k<03eLxD(NV2cUfs%T~kGD*wv#3i&fUl`~@_+JcEZUF',
    'part4(gun).js': 'c-o~|ZFAE|68@fF(P;M;31r1~%(B=?wg`lU+GL>u6m^x#hmkb4g=NW+#_>xw|NWkx(W{f}adi|Gk7imuJ^k`@Piy}fz0PDJ=-@4N=+o<qFEk)KS7IV*;0)<qnyDmGvXiS#EXiL+aTp~NT19F~eij8YT0}CCxwl6|pE8-}bV7ETkrE3!`TF7PtwSm$nJAf=*J+-H(xV<7(MrUzOMQ&Sahhf>9blM=`NE?&G4tN1cONcJX%P!-L24?^ZWJXn&eB9tI;Ks!)SG_;vz$Z{8fH1=DqUd9IF`!H2O=R~Qa();h3P8s=tK*|JLa@ptV9;(ENu`+bKj$9`+N3ynFK0I6S5t;-LsZC-d8xcvPOH+nCvI3C;>0;4>6YxWl}A(WV9EgNv??J_>?t;OP?{pBk!|IU(4}QMREDk&zQ7xhmMXRW3Ze<bKdn*W}DA4mVrt$EROc{YYUO7+*>U3sXf44x$DJ;x8N~w>Fhmz4@$;wKV0zUmzQ0aI=w5GE_*I@`4<!VxuYkpMr8i&@6%WWZ0)Y+v1JlC!<6jK)^SOST)C8|OEq<AC398m^4IJ0Q{Lv5RztGbCYDQM4BxR)FwQW(fWj@h8|}d~G=qBZg0;e846dKp*qG>+f*S|p{pE_z#lm(<2_O3h$)k`u$8<Y$*Y4Jh-ONq>?{@{m$u!LsGrYa4v=-z%QE5ELq)_rSmi%N}+WRf&7-XK3YxM@shZUClC+*eKWq2FQu^I*<4(wicv8Lzn`WrhJW7!d4*NKu`styx5&IrC~NMH3IB?S#A$JnZqM_W1U4HoNB93`?dmC<CXhCT1)okh>#{k0U7FGO;?5Fy9uum|S9;VnPSLYZ|k5k|{=IH+bcL7v7?*Nw>RPKVh$cWrK7n%w##m`$>DnS?__7;Hr1jDj>yv*AzOZcp_4<t}EjNv6-RGD5%Xc1xi>e|8&2Il_B0OwvS-R#B*?!xxb6Ni<);-9(~B#bI}58*1q_7w*8+Lx`^`&f{3F?+~t)ai>y*o>(ko626(@oHncq+qPq!j9*Ou!7IY(20lSkFVYTN>dfM)0Ir<>WdOkP(=|<_P-5k0+xm%VoR$Dnu(@+=4q_eIX<}O|83*ZHo&zo8oP(&6ZthY7s+^_N1A_sUFK=YriLX02HXwVj9^kclR>O6tzy8hAyJ4^WXVk$zAfi|x!t@xRXHL$j_=ijxj@lqd#9=$(fCRXX@N8g@cFBksAtxm)(qyD34f}jrMD&;U7pJG*XBL4Kz!dq^o2NJOOKNxefFy{E8TL%f+?!yMv-kI=x&^OEYn#)x%9f$Tx#m)38#@Pj-BKtQa665hE@^$8Cc=+pI0OR5fc(3XnWr+5<g8vBsL4pG;dY<;6-AaREdSf?oC`JeK7BBY4?vUxI3n&t;OdGNX_NqyYKYa`nu-Hf85gP4JQp+hiNVpHxwLj^3jhVc);0p>@tbUg866#IkS$GPtT2amzIuQgWk2jFnihOOH>cl0JC4*zx@I3V>N<N5J$M6$hFFB7pG&x6YYBhW;+5a^e=FFrJQ@9q6F+3?In3Xv4X5%p*s7sAeRPs+g~mC?KXQ&b41VAoUGKmQA3903xO0|5u-gXr+Sl~^MHJacneCM`G52Mra8j8?BDNWD7&fs%_(}{0$i-vGkGRl4PVigy!}=s`jde15c28}4hH#PQktRe^vEe5%NZB@9rxCo`SMF-((pi@^bZs<k^t|a}uWQe6D1GbNYj{_|?%Jy@+=aq#Y26)Sc8xL<(Ye(RTRe0<Jg$3Y?YUm-nYHI;Z3EH`B5l*-U(BMcx!a>3{WolFtvS}4x3)HG)#i_Feecxc`qYn}^6@i1v<=+N>{GBcINLBzCUvrbd1PLIt<D>$OfsQoy;vp_H8ph<l|}kE%}zxyZ2<apo$7oLH>^I=r}UkBoOQDCiyU%i5|$|q-X+Cq&ELS%hIeUVA1ePDSC-3#slE%q@=-|skjNE|uoa%L6*8+XziV6w*I>uifaYBaw|Ls>r)>>II%<TU+u_=wW9oa|7xeevR8Mcq=?8ZJOD?T1;qfS<S$r@;e1w<XE7%fy^0>$2zJt(Y7^yc`bcp!Cb_#p+9@=2qh&b?2Rp=Q88#+D$4ZHTQ^vf?89&0r^r81`)3YwwL3!F?EsRZSs$t1!kmpK;(n2OvMIE%wlKKbme(ku=yP(p2*(i&N>b>$x+Z}J;1&3M3fi!~4W7;JfPfI-ZI!Ii!ch|3pO#^JBM0;8+c1_QgsdN3OQiTO{a&+`?9p1|D-RiLfkbTv$xznY>D*TeY?h0|~?hQn(VZ(vxcrx{hPfI|&t#EHTt9A1|plY0{|!=j0rC)Z8gltN^ZtC~`d@<p(gN}6|fCEz3aQZDS?fXfZ92ehzqu~KQOrWVh1U-I7<btE=Q$9B<Z<SsT1Vu|t`JN`3leDuHL&gsqMCb!M4$$20kXB^#T`Eqtu)`f-7*>kVBz`=bkuj=<pmvf9OR>C8DC#og7tbJ0JpvxB=M11A9xDD&=szRZrgn~g?Sx|aWv1L{N)_sYp2CjBDS75to^)Z8rDev+qu|Io|d?Qv!@#Af^5~O*(Qs#^bQ^t%bM>WQb*G`p0z~oTp%r25wzgb_e5!<}b!@@z!Kb6SX0h?0ls|QN}vADxhoWrdVYkXBlZm=%PF5Nw`A^5rgE4&hH@2zgj)tX0K63xY$%VRT!h6cr0CkcLegO^dWJC$Ng6JV!?xMlp%eF4Bnz?iCwZQv;5D#PnDolA!--_ByMSOm<(8e_(-jH+4lrkb}MtP74#gOBEH2it;Qd#TO0VF_IBT4vx_;!9t3JJe?`E{JDQt~`}aCb6_FeM5BViH-zK&Ue2`MZ5D2fWZwkNo4l^%lR2!HxK<|-Fc()k8e*8_x<BTKRd>in=Z97QLwn2FRx&yMKg?DiptblsOjk;-~UO=dSpEXi=qJ6_WGTyG_l}|7HsyMo?6G6LdzNDU(#hTWg4ciBdqk8$|6my`$UWum^s|%U5+i2sJ!pE3fTqOQx?4?#1!`=i*!Tg$SRr`-LenyN{E;K;1M~RtwdpfPzxXER%3g?r4w!h0wr&x7NjNQ!;QJuacpx-!+HoKea1-t0jqPX0`}N7`h&F4HtwfhD3n0%@~WWWK~;}cdxGRoEEsq$x@@zNaZnI9z(cdwy->S`TBLezpKz6C5<dhKadad3(dagLBeJF+whw{rc6_#U<>KwdQt2K>;}O@gOlq_Oj*srGoQ9Le>Rp{5cXs}re(f`Q4*EK6c7NrxdA$^wG)eP?2|}%j)}@D?pcTG+H%E?_8B97CNgzGU*pCGztA^j`G&-4w)a!MdT52{qL0sb}S8FAZSL)0qOn6IbSTvX{T~#Triq`zQ)-a{GHj4SzppwG%>#kWq9CVE)UhHUM(5@V`0(73lvVLf$X4C<XC+0w#oFV*AxjC_%wp;xGitVy_8%-kB1EbQBIX8@&8GeVh-=rP?Gwnf>HnW;V2x<zA87E7n_|*PMp?6E8Dh7>{;ibz<%b$JY^>44w&iHp_aXTHe@A&E6*~gC;26u~T{dDpA{8ItMSC0Tj<ry+AKNai<=j$@t*EM##eOVsPN7?O^#h8p6jmhWG1p%&DO*@!E{8mvURn{Nlrq-@0TVPS&3ktj_&|}xcI}w8`i~TsbRPfM5l_LBrAp4){RNay+YgMN%TfLhokNmg^FF)e64@Yj<AT78<va5>Mq|C891g%?-j_+>u-)UY5=R)1<Go6S$3Lfeu9lQv;<1yceM1lmCA!`kbOH#T(NvJkM)1%Wp&~I6!<bzGm8=2*@q06AuWq=gR5;zo~o-hLFqo`5Ep?M3NIAv>U(oi`|G}3deW|f9F<&_O9pj>4W)oeOV+RZT4Xg>9j3>tkgB!zD4o>1}0?(^v|qn)-|9TRGaq>s~@mIoj@QZbZgofIEQIajA4^t&4{MRB!TpL`JuDoZ!6+5o^@m|%)=g};R|kl>e*!w{&cMAFh<T|veL4$pJtqOqGIb?;N@L*G2%3yCB#=5Mqj!PQb`ZsR-Xy)UbNoI<ej)2hEz_dl&#dylo_Ec2E4aOQ`{Cx`p|Lx|PJC9F7?rsx$E=2Nkr>X$E>Z^nA=pqMiskD&|w{rJBt<Fn#pA)xr%GJh||g3w&_d5uiGmf()8we)|g1rB8DG~LSo4_Opuod',
    'effects(gun).js': 'c-oa&Yj4{+68-L9!3MY&QtB{v9&OidS_Fyv0MboScTrpvMZie3twxr#r2I;6{`;QcLl4Kj?HY9~@i83EoEe^B5BJ%*l9^z~mn@hrvXC9H(VI7;i_c>gXjup)O35ZkD#H$Atk2npB$JU6lkz~9n^dw`igGq!<&1_+XQfoEObX5NC7$xE%vn-urjuB9?bBV7v2vj@&6JF(jirgyBtSt#u9#r+d@i%HOKlm86D^8D3Z*%zfX`p~0-{$Li^N<i!Q$M`XBzJVlBn`Dbt;G~X0ghl5mYf+rg^T6s3XqCMUrJnHiam~Rx>FvEy$#dHN)P^<IoJe%0<j_6-z}MO|&rxOVO%XDs;)&rA#FZg{5gdT4oAem@bnvWvg7>=`Q=e&?Q?X<t$&6G(<}#CleW!nzQ}GPB2+yQJLf!3qtmzv$xPRUnNnwH|!)67Cc!cS)8x<TSyLJJTl_26XhAiQX4yCjS*coMgu+ZahLtaKQExsuwx!+gPIo$Jqz|G>%DN;=^XB}1AJJylH!gTkC=C;XV-aiesy&-9$j4j`;x@>_{r(e_~h`A&GHp&0$Um@3v9d;cT&5V7uTOYjz>4+&*y((;t}uJd1j`T7!z9`-sbTJ`xYDcFRLBKZY8i`EW8w1qG3K3D5(np9GG?3@xckxp<C{9bbfhraea0DiPT(ACMWm|?Q*~!(=!oEHeaLwEASUvs2UIfpiLofudcrs8K<W`e1=YExh?@c5;aY+@gUFA4QV__z^Fu|v>Q<}y(o%YmC)O3cJ+RAbM^ksXJfwOBX0&HG)*R@HAA`~R9a(D2w9M4IV2|89ZRw%nw{h???xkd=i_K}3E};giTi{Oi*LdW)E7|+jRn9A1k*2xqcE5wZUEOK%qUk$B>flzkF&;y(t!zohvRl9FjFCVF3Dkm%5y~Z1X<<>qh}5iB1W}rU_Yl$f_u&r{Q>jXpMSEPd$Wd^jxj^_K;L==WQiiz@;pt0IZ62Xjl(FBDDldHoRNrTjaAlul{JZ9b2mM#AA`qhz}Xjhu`!d87EDa8+24P&Cu<%7`BhZ1^$`8mDG|)*x=G~EK5&s4(*@8YL9tH(<T9!zxB~n>$JHQnYDCy<iXg#W+#}brd?%r4`#q@RA{<te<vh_kSxP(KzcoZ`H3d~*7$I)c(Xi7nRtbm(%PvBqVXY-6MAylSd1TlQV59QT+)lF-y%7IC=dh5v6s6!dxk{!@iS*g-hY#izgz7=Q1>NULi472EeuH@fZ?78z@lXT~1|b_%h-i%8r2=J%#~M5^M5Fx4e*A8mxNb`fckW|b(mz-vTcqi5hn}Y0YKXsxfu>uLnN@j7K_4uwmP>wvBtR2OwU9&qZt|OXqq83`OP<8+52TgXNJay8&>vRFr^BK;pHn$0ao93N*oS-%B$8fXcF7G{F+Y5n=;St~H6TdKp9fhZ*vt{V$Q(7G6FHwyW1`p$N4Re8S!VH1c5K(Hbh6<7!R!-Pc_~N$zxTE<&G2Vpnm4xjp|MFL@K?Juc7}rH6wfo9-U?59&FG2CM%0Zt7)Tm_g3hhj8*`suc4Ww9GyV{`Nroe=6=tqOq%LzjadrvYAhClhs5d55;~NHUiMD2@1p7E~uo`Gj&sbdAHk)&C60r}E$LC2F^t<)Q!xn)FyNt})2j?}Ti+mN(3(lzH&~b(TE|TcZu^Dro%d$+Rb_zUpv&Z{B3yjQ<@3H7nh<7<`PHKUmq6Cdm=6tMuUTxuJi%D6tC)tHi!#2Q)-SycFx@cz1=zZN~E1V)k)+)LsrUIPD8-B@CaVt~8oq6E8cobqjF*wq=*<$22pbh^n^Sq{yg_6q)G52KDj=sh)1wDryaA=ZXQ%7gV5L&-NXw+p*m^;~_U&QtMSQ_&p6^2xi&Bh$EYvh`xj1@iVof=IPnWm?Z36J*pY1l;EP8`t$10_4K4HSY%zoO5-@gd@hvWBQCtkDHOnCDp85=F57%&pQwmf7b9TKD-gXk-^XKK(}?A~ysX<i%FS)Ts`v+CvY+$D9yFmG(uIBb+~_g|`2C;**U<-;Hgq$W+x*ld3e)6ysmN4NW?p{(?wm#F-3@%&enhxyGt{M(kcl3bI~kq}qDO5loxw{Vq&@gYVea-%rC1&q_DbSk?F&DcIuGro*ZK^`Y6$jn+&6uJo}MD+l)a4N7k{;Djby&{5r#qYGjdB<yu_G@1wGF#JN9-VSyPG%Yf!`U_+NTjh1B#$O2)Gt|)*t4mq!(!`Ir)qyTTq`DsOowhgDfXohyt!m=rG>?SITEU9SU73}%VgJl+@1qtD&WjE8hb>V`#K}TeIYF!g(ynVn*C9uS;K!8jjVRazHZV%F2n&G3gJU2O`*O^Qbt|pv9I>`qH{PEzSOvMq&Y&fl1>e3&hJVz@&OVMEN8`fneBFx3V^nc;HBl@k6RKdpFXn~0#z^sp!gxD=T`tFP?ShaJH_7-c*A;=ROEcR6AIhK(2iICfxqELHPH`SB=qiXu3j9EhQb}*YUL>-m(0j0M#8*j-3iJ$5m1Uou)MBQlYbwhNRQS*$*gJ~%aPlj(Po3OPu&7Ail3_{w@e#5%zV63-d$!WyA_n6}JvA=#BItG5o|@i@;OO+U>%aYw^x7WDpY0mUpYIyn-!-&HBcZ|+q%BRy=I-r`;ncScpHP33KKS?SgucznENJ*fuGr^ypGG5oVQlCf6NPP_Pu>mIU51+MzUz@-y=U#3Q9^V80i!=cDtOUFrjVwFsC$k%bsg~|(uc110s>27sc(W9H#x|FiKjA~!j~^u{~2{YeOjHyW=TOIksuBX#1)pv=K;k5tQ#UQGCVfW-^yUEt&a<plrq?E_~6Q@;0FrqV$cRI&VO>yfc4hV?d^+y393j$rfuRF7*Y<xA&YYMg@g?(Q$pCeDAaYD0ErCNejib;17UY@f^<TMb&vP)bni!K@Q-SQlQu@Gl9?pn1lqM(Bbo#32h#%vs<&JZwpKA7LdX4JOStP0Q>fnaIRlU&cg^K_qCENQ(yKX&DmM5VM_|kKEq5Ov)1vj2Ma02D+v$ZL{x$jLw#lL6W72;|15KBqXLTWQN22@02E5Ufq&u#l;IJI#=(@gdT>e-cb&)2K43aJ+3~41)YE<PuG**t4nEG=;u8ZK{)MjI^?sCoc&&()VZFyh4x&8(+*0e7>gSOZ1ymy`VyE-@2iGAC?O0qrB0Jt$8ghC=ZJ_WAs44R&Y^}xymc_E^tG_@&zPT~xgy>oc@MM-IE0Xifq4k8^5rK=$G*x=zmA>p30TYlou)*?d|kTlBx@2$!gIIyh5<%Yci>xREg5<|<HAPWl}xNb6$X}Yf}?h4}e662v=v{uVCR@<?Fmuasm+EHU=IttzHG1p)|qH=G?oc>3Ik+J9kkj~@VyhK!gU&K@7*on&L=E~h%-@2O%djLi=kxjwjjTip!BHt0qifp>_k{(g|yfjRit~hQA!Uzl@Ct!xLx#|(k{W?@QTRLu!Nl(ri)5xe5>025fnNh_4j<?y|l2&YwI;_xM-x>((D}#fR%1ul1l9@$64bNA4SNB);ziq0^nXUT^8eMC~niJ}sY%G0!h7+*rH?`w{3MW6+3AEj>i0;1F*4Jz6Ftu%Duirzb{_A~%$xY(-5F)L0{s)`kVt@',
})


# -------------------------------------------------------------- web server
TYPES = {".html": "text/html; charset=utf-8", ".js": "application/javascript; charset=utf-8",
         ".css": "text/css; charset=utf-8", ".glb": "model/gltf-binary", ".png": "image/png",
         ".jpg": "image/jpeg", ".json": "application/json", ".ico": "image/x-icon", ".txt": "text/plain"}


def http_reply(writer, code, body=b"", ctype="text/plain", extra="", head_only=False):
    reasons = {200: "OK", 404: "Not Found", 405: "Method Not Allowed", 400: "Bad Request"}
    h = ("HTTP/1.1 %d %s\r\nContent-Type: %s\r\nContent-Length: %d\r\nAccess-Control-Allow-Origin: *\r\n"
         "Connection: close\r\n%s\r\n" % (code, reasons.get(code, "OK"), ctype, len(body), extra))
    writer.write(h.encode() + (b"" if head_only else body))


def json_reply(writer, obj, head_only=False):
    http_reply(writer, 200, json.dumps(obj).encode(), "application/json", head_only=head_only)


async def handle(reader, writer):
    try:
        head = await asyncio.wait_for(reader.readuntil(b"\r\n\r\n"), 10)
        lines = head.decode("latin1").split("\r\n")
        method, target, _ = lines[0].split(" ", 2)
        headers = {}
        for ln in lines[1:]:
            if ":" in ln:
                k, v = ln.split(":", 1)
                headers[k.strip().lower()] = v.strip()
        parts = urllib.parse.urlsplit(target)
        path = urllib.parse.unquote(parts.path)
        query = urllib.parse.parse_qs(parts.query)
        if headers.get("upgrade", "").lower() == "websocket" and "sec-websocket-key" in headers:
            acc = base64.b64encode(hashlib.sha1((headers["sec-websocket-key"] + GUID).encode()).digest()).decode()
            writer.write(("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                          "Sec-WebSocket-Accept: %s\r\n\r\n" % acc).encode())
            await writer.drain()
            await ws_session(WS(reader, writer))
            return
        head_only = method == "HEAD"
        if method not in ("GET", "HEAD"):
            http_reply(writer, 405)
        elif path == "/health":
            http_reply(writer, 200, b"ok", head_only=head_only)
        elif path == "/rooms":
            json_reply(writer, [dict(id=r.id, mode=r.mode, fmt=r.fmt, players=r.humans(), max=r.cap)
                                for r in ROOMS.values()], head_only)
        elif path == "/wallet":
            json_reply(writer, wallet_info(wallet_load((query.get("token") or [""])[0])), head_only)
        elif path == "/buy":
            w = wallet_load((query.get("token") or [""])[0])
            ok = False
            try:
                i = int((query.get("i") or ["-1"])[0])
                if i in PRICES and i not in w["o"] and w["c"] >= PRICES[i]:
                    w["c"] -= PRICES[i]
                    w["o"] = sorted(set(w["o"]) | {i})
                    ok = True
            except ValueError:
                pass
            json_reply(writer, dict(wallet_info(w), ok=ok), head_only)
        else:
            rel = path.lstrip("/")
            rel = rel or "index(gun).html"
            ext = os.path.splitext(rel)[1].lower()
            if rel not in FILES:
                http_reply(writer, 404, b"not found", head_only=head_only)
            else:
                body = zlib.decompress(base64.b85decode(FILES[rel]))
                cache = "public, max-age=86400" if ext == ".glb" else "no-cache"
                http_reply(writer, 200, body, TYPES[ext], "Cache-Control: %s\r\n" % cache, head_only)
        await writer.drain()
    except (asyncio.IncompleteReadError, asyncio.TimeoutError, ConnectionError, OSError, ValueError):
        pass
    finally:
        try:
            writer.close()
        except Exception:
            pass


async def ws_session(ws):
    player = None
    try:
        while True:
            txt = await ws.recv()
            if txt is None:
                break
            try:
                m = json.loads(txt)
            except ValueError:
                continue
            if not isinstance(m, dict):
                continue
            if player is None:
                if m.get("t") == "join":
                    player = lobby_join(ws, m)
                    if player is None:
                        ws.send(json.dumps({"t": "full"}))
                        break
            else:
                player.room.on_msg(player, m)
    except (asyncio.IncompleteReadError, ConnectionError, OSError):
        pass
    finally:
        if player is not None and player.room is not None:
            player.room.leave(player)
        ws.close()


async def main():
    server = await asyncio.start_server(handle, "0.0.0.0", PORT)
    print("Arena 3D (gun) server, stage %d, on port %d" % (STAGE, PORT), flush=True)
    async with server:
        await server.serve_forever()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
