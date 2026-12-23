# ARENA 3D (gun) - the whole game in ONE file.  Run:  python data5.py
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

Run:  python data5.py        (the PORT environment variable is used on Render)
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
    'index(gun).html': 'c-pl)Yj@+evEThGQ0i=tlu#5&JuFkU+U{m|vpt(+&pO+Cd(wP>NYG?Vkvt?M*;W1DI|J|ml6u&iw5cTl7yvVac>{a>CoggNW6DUt*U|Fg8ox+H<GUM;#Ts@n>cQ8VaZ22PW;x?G+J^hXxmI?^bj@zGZOC?Ml5vf=Nz7RcV7t)c!HvhZq05G%p@(tELmCZpmqzTy(%1AMTyNG@dy}(FH0TQ2aiW*Y4*ihdxXG4fxGxWR#Fn4J2Nsdn5zRTvu1B)-;yUM#`0Zp#!uJ=142NNS@AORHnpmp^G*cS0$jR<jv~Nvy+tlq#-I&`09E-x3$sv0RW5u6gO$H0G6lV|I=`rTp{tV&0aP9Q2D7{=wuz8n6p40RF)!g#29i&cg;(Oyu7h5YT2B-Ga#-{s7W2ZNsdZzE=>OL@T=+ku=Jv!QJ8pOF9WTDSBUHds>tBo5lPJXzB<}JHR82R!+)AL6lem&fTdQRhf2<!`Ct*47`_N(M!n1}xk<2z@SWFGJpdKSYSTiu6z$Z0wZ!n+`XKR$GmD9Ie2!4fIW;P9R<P!jZ2;yv!yG`kC9$6N#qfgQ^<UoG$?{3zKuLFjobUaY8lf0rej*mJft>kFO_7IIzLft(vGcmiY$smsG8cH$&v3wh)$VlI~*C5r8Vr;FYlh}u3)@=#3o;rzWt7=uhYW-&@!8gFU7_rg4l=%cfW68C-~gij)_5b<=e+Hju4dt|&5#sM&o7dTg~O_oD5O+par?CHV)dRetPqV=b6jRH!MX&0k!$eP6)^3CX?hd+)WyC@g%BlfVMa0u}*gmcUtm*GB(-!?f9{l{UUOJ#RTJr57mnxzjYF$&i+>Y-xY;Wq&HSrmn7&IsjXY`!A4`AQdJJspF@&nv0cl|v`f>8pW+vP|8Y=+>2PTn!fghQsvOgJT1e4VPx#Uh;Dt#{G$HrVl!DbI_Fmp=i)A#LuzP2a+dI=n*-Js#XpT5$#P5#{z_vRN8j>Q0zzotCB-vk_kWwZ2<vi&KR2!;~eEBr7q4jruE!Zohn$T$|Y#<Kv~S1)Dy!v-SA(~KHi}8{<>G>s5%Njl2|1|mE0%`Ucy+D%30NOj43rIdnPrRH9nw9k|@w>km0q!1Mpt)__*v>IFC=EWJ=_BQc*5VvqMb#oYCr)%HFe9))?lruro{S3>xvhvVtOir+Lz4fQshKH0AmZP>;^T+b1Xr{1HR}Y{NR|lyCAq$n3B%0VuiWB%vU~!9zC59EkwEegLHRO#-FVWXW#-Qq@L@Wy2NYI|g?2j;2xxo`+cL^kIJ~w56m1#+Ahr*rSE|{>yj5Km{A`n0+ej-H>eo#a!Cu(hMLw-7LxTdNN(Xd2KiYE%doF1ySQkD!wHisL3TB;&;K;p=Alinne667j{<6Pco(#E$Ra*`;uRpw&?DwDvS@_v^x8%h46y`^}tu*MtG7v6Q!lG*Ir;QIFG2CCE_i-OW(An`Mra3NweDI;<98sebun3&?YnJ6NB&r_4cdhR!B>hAf^Ikfqdnl5mANjCvm<qJ$9%69?V~|0^lEneEodE5vIK$Ydlc}=du!<+P*sDmgRte3qlUW2+nv75g`}>)}KrP<3S}Ori73P6`jPerg?#_0TDt8YpJkBP~t-X8XO?0)Fnj#MVCO^LhA#b89u6Lb7JEEjoI`ZZexL)*!K)_25i1RsV-mZsppELo}&vC7O012HkZl-QM}tn@g(087H|7G_1O>vgAN57h6pqmhyy<d3NV9?1w^b$TW$#>FE%Huy#gprw$H#HWCHTsRs!lpXh9Amvm0kJ+wN4}3bR>x)skCqrr<$_!ZkQzJC(9=g)s5L?f%$Fm0l){1skNRFLwa$kgJZ1pVnRji9;6dK)#uXnHV6u%V^pO>;<k>r;IAYTp?OU(h_3>!t-KNAp&iE6oCS&Rf=-?5-BPC+&O3o2Jm%+YELjiotWEQu`|u~rPSEXXr_#{x}i~<D@{I%b^S1k_G*fx1YVs}4AOzBtO68ljxB6X${)BQ!@`KSLNWlO>ve)$e3@9kl#d-z#Q>_H%oagiZ-)hd{i%3G$}}RZkcGCd6KOVdT4*%jbiZ$Shv#W!ZS}>k2n_%K_lHx=Q`(!VsLN1RRV0}Z^k^Kz`MK<v?=lziAWVUyjkwmVD?-1TcsHW!w2vpNPmJkyr=yTIF`Ju(p{Rlvk!hGk{Bp)cO!C^^l(xAf;haN@6COU7(6N1*P?2t(Ms=3A=tTE3tHU&j&N-w#M!i!`Sjm*p--4sX|BT6W&`ieh0|Yo@vP1#0v02A2NYNF&6~SbiHwCH<FEy4ThBiEaxcfZk3oW+KF@IiSaE!OB1k?FvgkuNPNobQURjM|(Q&AAOnt-_#P9i9!c^lMLlx}!(D90!<A{<jVHQg>uG8{)l)0{cwk51-ZE)X2CNOiv0wQZ%wj3tv6RozVHScjsbdP87iYkGTq1vyB!vYZdyAdEb{TH#=C;KV$TeSLeN0IS`5WiLFtdaDe4G9uSCavhgqcnRMh3@qe9D9Pl!8(kc7b6DZ53Kdd#XChIBos5+l-1H`NI-QNt{jn(Bw`8M`m$sCCz3ZFLo*P1pXG#V#J52U7OF4}IuETxI%sJ4Rg)|cBIW&%?=VdBB{$nbMZR0rA=elL<#vH{P&>)?v->j<o6%c`~7TM;F`kXBlQ!FGZ$}RWM3gp|R4FpljHdnKHwU}<3^_H@Hq5u$46DyIE10a5RcjD|wS*4so!hN@#G3kheeW*lM8jETv^k;_)X-^mTD{p@^EIpl_NyLYB^`eQ}M9JC;S8%LuX<V^&A(dFO7uPyj66I1hvFn_4&K7E&TtsuBdw<N^NHw0nBoRQtdY%?r7++PDFwr=w$M!ir?p_a>Q#{-II9VO{rA1{){3y~z1*c;uo!WJbyBhq^o^pekBBwL^c{Cr~rh`X)Z#HcQP+t=&SqD;_vYzbwzM!(DFcqHGe4>vnKt%ZBcM!R$DUtm$zwmsCnk$v5dGkKPn%1oDxLri@@0)en$lI*hi?AG@#}c>s%%X%g>K^v|WeFl0x@T<keiJv-(8<fTv7Wch8_3*$2QgRXvvzsCfspEVku!hhMk4lBY~N)5{92iPCjBiej3T6yB0RqTKXuQ`*&l3h#TM_BE$s39f3d}9Ws9+C{^47I-%A5<TLcVSvf&Q7XDrPj9B1PGgvOru&4bN)MdUqlPW&uc6Y)v`94uiJ+-3q$8Tw3&d<^MIi~3iAlL&6BlbuhVb+Xo2y(yg(m4T<$F3m!cHETmOYe)i-nycU*01;%?%gaVemB>7p2A@H_RV$J=!429lOE`$OZN8x7e2&@b5gpD4nrMkavr-VYx4V{`>%wE5S0r=zkfq4z;%_H|eKUGer^zaN%YT*}oyzL(ff>!x__PhPLd%Djf;E3m=&oSU;RT2x${0=juSdnhoa<5Xs0gRR7m!av??%Jt8`|=E1nuQT-Hp#EwB-dMqQ?a$<u@AUBcc<!1FQWK2zumDy1WgNgzKP+@R4t_ZMbCyc?$~qNOG3JHwkD?CMNOmL|K+Q1k|0R(FV8$fx2-$N{hwB#i~FF3!WMg?*cTGY>mK?M=ZYM!Hs53G?-3Z7J$2F*^TzkWRnp&1?9+1)@j5zOig^hq@gAj@0KerRAU9%S+aw%98yRi3@bW0a1~n$a<bHu{}h)Px&d?VLCd?ViXG*}cymzNvvOC+pELoBr>QMJ!RPfzf*gY<G~#kjknDJ(Ex%88kVhb68gq+HJBJQJq?OCzi<?>ia8%rZmKfJ_LcZ>Fic2zuIF*~o6Uj1Ej^jW?U{F9}J^I{wsMY6SgbUCV?9o_jOE8yhvhc>D0f;vZ6`{)Kv8@U#udE?T_8nd!oOW<UF<MlQJJV!+Ry!~S3!SZF>;jcl&lcdD2y(?*WX_(9D0ivr7cwbW2F^lT{-qYYj=Vuy-bVD0wNc?QjjwnS*k!kPg^2xuy=-FZJ!&P8XdFJZm~LU@ghIje{5}MFZsD^c>6pp_bc_~i`6GPR(5l*XnSs{4Nw3J<6#>FjS34zqd{rC^CS)4%D5v=94|D_D%Xc3>zdbz<b0l@%Z`fY`{mT!ZPS2A`k2*7xJ<HE;KmPQ$?@rH#Oh%o02hHXCFF&51Bm#MLS|N)+|Lt|#zU6KfrhJLf<p&>v$1o=;y<-Hv;qcyv{QJ#{e1e|5iZBZ|m2F}H^O?oqRdj;p9*1R{fbY*(o)ZW*nT|%;Pcp(DDEb;gZr^_X$J@^i(bkXX!ea`_bS5Sm;Epr^@5c!VI8SqDG#VJ>BcoeJ*gEBpB=pNo1S&aU=sp4W_|Cw<b{EFraEv!U{rK*~dvZhe^>!M0TA<@Es4mDSdFFze6}!1!Z2XpcEDE=o5i>rD)Afi48DoDn4Qp~~m?IHa$UXxiO8`gN`@O3c+{s73<s+03aQ>tBAAf%LQT+ZNY_j2Dl#g!j8Myx>{(`MjyQDPZRv$!ga2QHR5dzsIkS?0zW^+<Dg+wvmXD-j{zKoG1#o`f-9F!uNwSbFZ1PupTU?HZM3he?Gi|}YiV+c05IQ~A(A7hvJ;2Urm(jSohg_OU(3rP_tDM@_ti`GC@(}~tVw(OXw9W89NU*+0_&>amqAh;u+Ams{k*01;X0M!zX5Q#z#a_J@R27*a$xZuM%dmAxq^)<;&O+4_%|K$d-AK=pk{7hmL4KX`rvV&zA&{p&mbE>sPI84(N6y}YH<nv<PC-MCRfA7Kf8W3`1ybpa(1N>AESG;(Zu^CNoS)>sWID<em%dK_Fcq&HM@nU(PT<9IY7cc9!S6A%|+%mP870FunEfBuSmvTh5G}-{RU=v~vf7<c~nmXjWqIo@%V9OS`50*2@9t-GqvULnN->f#-s(`%}jT&?$IauonaN+~zoG`iH5YzhD?ierR;q~JOuU~S0U<lS5MJ5A>UKl$(L-OZ8%d@;Sa1b;8zYq<R9gU#vTaYK6OigpJP)}FpK=N^TyDlp3o`q!8kIEbMR18148z`g76D*}ysgoXlt|zLe;*!V47iWWJhdB^W!PS@T0^!a*kS*?kX85*7*<HEz#Veu%*kZn_bT^-hw4a0@x}mZri09ar|84_Ey(~$GV7B0#omI5SP%92RXgl~%J4*5bYu~)Js%y}$Js!8N(#PTjV(*fUJ#m*VIkZkZR^0?&7OA*0MlfGf({TCjRSKM}X<?SAa3`y7Tx;EJ|HFeixt8C()!U*vB3|i~bqrAhed?`l-6So`<YQ&r#@mUfdNC!24&yDz;8|NVwVz>(YKjh<oauqLg$JG=HXr?p6FT^WeFcfQw)`LnAbtjF;N?m#Q0nGUV^EMj0Nd}1tmLNS?Y1-{=rj6|%}^XL0(_jgrl76;QF_z=*Y4ZFXh8n+AM(qugI}y)@z)QO2L>Fem#q5(gD1Bf%ZB~&49pJf!}_*P<^!E<vIv&0R!)F@VGK;xM!ob#gCDL=Rsey18l6l72k6%ds0CRWD8g@~xxtZ7U~3+U9EF(>>h&Q33GXOaUjrmP15euO=<kWhalphi$}XBf)DhS|4Zu<$=?y+f7s#TVwKf8-rXprmH>*00T?Xv`84&No+Q2A?LRxmbL)XVJz6aNzhLDIagztqw^eg;8b@YFTA5h)=sHlF8<iEW8FG?Z~js',
    'part1(gun).js': 'c-pmndwbiqlK21p6bQT9QYSJa$(J}*oIYu8&1uqPWA}8=dcA!piIQ1Mq(V}b<uu>@o!<-q0u=3}=iTi&u}A;}2Ebr2Hw+&9O+77=ELOYE)sA}q^uwv@tFWx%S)%%#BP5sOBulz#kx!C&Nx!Rkl`iM;CMmjVlEl@;BCf_4T{X(9QkCm?xlFT}TBp^8l451|8>Q4V&nI1Vna<~BRV48xRaLF3yh!6YB`2Fv9v2gJUsd^Pe4)m9Ru%cYjPU83xJnAOj0<WY#Lpo5qf}88aoQfebf~G-Or@EsE{c3LyP)4hy^0r!%13`B<4VO9ClQcUzEJs;-qKP{(|Ho9zdiUSoUXEQmFAfWJL=On!KzFY!I_S$VED~95B{ch=s$du%}TY&S85S&)H=?n)?8I<>W`G5stEM5QqO*R`r-GVUc7$w)2TXE{pfJ0n*Tj`pf2*Ys^a-vjW6ON9#c0<6&Hz`6!ALKHNE=vm*3yNJE2<6dQpF`OO^HZyK1Kw?G4U{rl$2pLf_@o$HELd)jpq~*J+_<E9%*GS8clLrsGun=EX0+zdQZu#Rt^i+k%oR#+UOXo6&UA=y(k@>iNg(7r${W`};$6S3NXMG=zo9*O|JAvx%t)71UiF>~Sac&%Sh(D&kL38-Y`fizG1v_2Qo|c&HED8B4Q`x=7|rjE6r%|3-yF!kptLYLbsvizKU}kE^8EoFsF?n7p9Op)Q-2r;L`zijn<oGD+hw2$y-9(VQKP33tn+6LccZPD=IXpDG{}#z(Z6iYh>-*J(D%*QQR!P69zvBmMe`W-Y%gkJP8n^#VCkXXjl5#F2UE%95bWKIJCYRT2M~UnixMp3yqUCNDGnI$EXk$y-{(M`{|+OIpxr_AD;+oBB*$1q9JJ&R(VkAn{g&Dw1kdWa=IlvX!atzSBuu+faSh)zD{d4Ov%BQA@~~+{3f%oQnAGG-_w(ooKl#FT!c3t}R)lm0uqgsZuhKF=ah1ig*((i@eIK%`%C~c{)aC=JPNvW<0q>aQf6s)dWH}I?an0@%X|a1PpOiZ0PSaBC<B$gxP9N)G7vOYK*B?VS-WsBqvgm6b0c;fVx#c#Ekl#aAAz^XEXC9%_`3|0W(XgBd24RL{sZ#rT7&Uo#)h-6Z(z_b41^~u98J~Nmc84p)$wE3gD?9)I=Srt0suL;Dn(8MJ~5mzN%aH+AB?aDAK5xDyutI41myAyr$mL&JZyUhF9uus^9B%)C2sO!f`g6q|+(BhzURWqc9xNHWbsy@#pVfchtYDa6sSN_xs9wZD#M7N7GDFj_ZYfLL@z#(Mwb$M8w8P_~7ij$4`Ru2eYmU#{$DA6?_*Q(Vuv+90pw#Jm$A~#V=3zWyUYx2jAo6<0_|D_4#ak-mxTOJg3ijI0#`({}{GKe2pH<bDD)C3~R?BT0}9bq(QAf6a{flH0G>nWeYy0lOxsZs*G|89D?f)qD$0IyVOCi-S>4~%qJg`c(SocOr?^Ed8hh|yaa7iS+XWrmtlw2a5}rd9_1&}#{Q2qS^KF)zBZJ{(j)+##LL{!By4*65tZo282reQI-nlWNFAv?dMJ`|NjoC(BY+g_!)aR06CsmSEjs>5UGp$(`0tH8$7}vwrWFV$JzYt5p1oq+JR*EwQTO9{dR3Fgi{%k8m68{WoXb-+17>6Rzap9E@x&cb=4-g5fX9!_9ZBl?O+J=H&?rlFQRVbn`aO@!>f{2MJ$ZSZ@neyU^K>q$R7pKYswDQ|N3cycWszUGP!(}TjrP&XGC^mF3>c)rh|4p9K~=>Qo-zF;+CMd&m^>Ar&`DqfP>g6o1!f2{@Xcq7^*;kSKX3CoO>Te~z7qTLM1S|1x4tRuJQf7JyqL`Dgg;h`r5!ob;M;f4U%WYyR%NrWDe|CGOX|P3h2$W1=~RU$(YnMwhF>BJv?xw^{ehtNJCcmA!@r-r`z0!wf~3<8RUkW*UAFORlIAL8mZRKc#ORbjG1_;soH<RRL1t0UlS(~(ri5e<zp-F(9ii-Q0Pfz?XEjll4`_`Up5ZA<KO;VaHh=76I(eOpF4M}*?1XJ}TbWJa=`-4$Y9K~QvJ9t1@{wkLMO;31R9ZPXVGZr8lcc%%YM_S#aoo|>Vy|VudEH3y9K|Ez+GvE|m19Dv7@QUnjG2@3Dkic>X_cg{3L**BX}U;;TvZ+cBFf_*uv+EE6_Jg=WCQk9l8ramy8aQ*SIJZUTz9JKNI`(BJLG<oToZ|+28r?dKs5X`cWbZ|e3upkzM;)W>HxU+F<`p(Su~?=G$Ei-1jN0lcTfYOi{9BVebMVT+sGpt){MB-a7M#Fvu|-UNlHS*81qRvdBpTRtn_of4Bd)+%pg>-I8E|jJNFC%NRq%YxI=83@*d5ZSJ98uPhjimPaj^qh+e%peffrSLTq*x*--i|%a$QFu#zd{j0k?|qFI$sa?9pTi+mBH=98q7k2=J^rE}VvLa>Ge&%H1M$1NnF!=1#Eo6z_|L>Zdpg?b|qOAOko_f&maCPWK}r@Kl*{<@I|#*)8X&~~@Qm)hb0Qh(x<Dw5KaQ#D1J0_SO!1IGLJWii!5VV*){ca;k_n81=3xUO=phdIJS7>MNlfca7S7eur9h$wgs&kW7VPzhH)8wxZ-Yz;)h5_(G}_5SCJ28Q`v$3;f1rDX{P0Jlob0R7y$nc&&#H6F|FXH1kshf<n(o?jOeW|p#_A?sXIotd3Jp{S<#uT)$R@Z^%@x+>3pt<rhvOzE#6{=Y`!IdJ0#^Aye^R(y1bm)4Iu0}O)?=ZIJw*-!FlwVV(EBPvm(*S~?y(&b%@5O_#d+od@o`tXu4<Q=Ois1{74t+|Y;!O~&h)AA*;b`>WQ*rj@+dIWSyQ1-nqr)l+50(LFri6EW^wb=c)B=$a0$yJigH&9_*a9Kq%<usvnl4q<fna=Z^=s$Iyn3{<<1<t}IMrs){`H3eJX|7XGz=#U-07(XIA(X)Vx*&NV9D$fd8{*qXV1}cOELJWYF_e+kIBiboEf%TV6j<hEitb_*!<|s7xF#f*YOf)3Ks+F-vZL$QZ@TP_Eqi0jy6b)BO*9Sa8(wo}P-z94VQmg-nez}5%FGhTe6&T-?BR?5^#Q#>3Z%l5^d<@GivGcBjNP!~d~HXc0HF@s?X0|su2EIA;lDTkXVVaxc`&(~mfXKQEkBy^AXd8zG@j^r!L-m=V|ODoU#n|%LH{PTGOTNKf^h{N_p7D`0>xG9oPpC$uiSalvq-6S7y4Ic5QL5=EFP8NnwAW8@(J{9AO$>w^vaW`?j1w3M6Z($1_CgV+`;Ss4gIkZk}<Z!8XgAntDxb%Mq|{qL8&!W2Pn{^jl0T$R@}{jNu5aQjU6$;G2l-LJY*~!*xav1uxo#zZ|+7Z-9jr;iA00}$O$V*9AZf<Au&;QBVs~}_=*@KcV{1)eH~LZj?(gNQZnHkM`IT6P$!K6UWSyYYqaV5eQ3WwxlD<pn@BZd;(S(RwOTx*EiPek2Evd`#^=VKlwaecP_G8+LO#z6cOzYR2+W1O&FNK=FB0P4O%*hOe(^W)Vw4osTWIHrWeq<`8%OdZyE##adh&o17mRXWN%`t+ljlbE$S5WTW0tWpq)S7)svsSIs&~Aj`mtM+?4$azt0~5j{_QfSam0VS4nun6JhR5kpu|!A*fk@4WFERKKOOPkuIT!X<cBb5a76#QM)!4O9=cFd9pO(`6h}u|e<Yg2S~CPb#B$;eqm)*=&qH^1KY%qqAp|4ttzbsI9_HVY(W^HfbPi2h%pyk`Q-|->y5)SG6z_{<N`<m96iXL0qB|rCO!Hz9Q&M22_yd;Z`}8^?v4!9Xt!7Khqm$$+9Vc}G2nKzt&nEVzPbBO}4V>DT@&NUV-_i+YjGtvvb*X$+EmzfxY@9<AW7)j&!>b=nqOOkT>TSF<Vxts%|Lo;SKGkcIa#8r-!r<E(;Z@Lq!k0$q*+oh$+=pnAFJ8<OsFB^hlxKs-**w;Re1a5BxP^Tj#p6rS%6kQ$VYP(4>qpZ`Z`yOpPji2Dyv%1*Y&4!cN(hx6(q`3vDCJLxx-60+_KLqJ+O(wgLiFSr=Y|jW^*HjF(n53wwF{Ay@(+4`mG!of7b5Tl|NPJY3Th~^P)*^EpIpQ8Q$k|F5+<rQ%#-%6Cx^)xc;CC;j}PMA80|mW_c)bRrpJ~a>dKy{MZ$O=&rNO9>2xqTKpls=4*JO7H6X7;r#R?&Gl&g|iVBYCZb&akyqZD*v9q^7#B0GE^0CsdBtzFPnuVwfXGx5)>hsG~o)3BkFx?u-j=*yUuU-uM{Q<c79t>Y?shvhGBU-p<847~lfj<LO3>&)p9#wHcTf3fQ)&#fHV0U`CnEpg7fw|n5zjRA;1(f`PIOOV0T2@r72m_K{X%sw()NG?)M++QmjTz+$tlRK>SeF%1jl}am1f4`^3$-Zf?WSz~5lT^pxt8)z^bBD1^GpWE&|8P-Bw0L?-P#nwEO_hyGTglz<~0!>7t++4$WWrpL_}jyC2GoQE=)#|Eb^;ltK3=d+@HL%#oWc#AAiD3ePAB*%F63bHRCxUI_8|xj2*xx+GX|>hSP`@`*k9go;AFR-cOU*Fc`<#Ra^!g@JMT(MB<quEu_*?8XWp8#2DPF)^&!#U=lcu6F0)jWg6<N%3(w}3%=bS?N1L5V9)vXU~q77kOVM7#Ncl?T;MQ%I6WA1fk(TChY$CIbM^Ubfi){8L;7&~DBg>?$iqkR!TumPN2@caqUI;nW{wSkTBp$;>eLUA@rek5b`K8uPpAExe%m((d-&J!awM(Jt5s&nwZG5sn4Z!It%`&=RaVa?*U`ElG6ZF+em=E3<cDNQv+`RZE*(QIQE(cQtnewZ)Vplfqqf~QTX*uM-C0lJ_O96AN8is$YOowBn0M1&SGjLr!KBg*9`WF4?nN4}_c@H(jwc_P5)Eb@iXDfFGQpFgTrWwUjPYs;{>k>0-{9eJMiaX8l%zNk;G`4i12KoN<|7lYt$FoVz#}Ignf9w@9wR5Wew(e^(JyG}VS0u-sj}(W?m0H=-A8+aJ?bBcQr_-5B_!u2r-ZrK0<82j>S`04)`PjDHL@gy25U@|rr_aZiy?;STm*=GR8}o8=N-?qK*BWB{jv)4XhDdu>4CIH^aF+a&?#z2La>hK^PM<2qMl72jdx?}fTWE$ZFG2WxHmOvV@`WC9qo-KFmUEmydNaHqg|RABDFBmUGGm1<K2X41p&d7qIZ25A5I?~x&Y*(KR^-*;vXFCMVFvm<Ie@n?*>-NXafDCnT_pS7VC^HVDyJSCpk1aQt$?Pf68B#N%1_cU{jgT9TZlsxI6m8pEA9}*3(8MY%0%{cx-%9*S#ZZ?3&;sP_cHp>V}hUIB6nD*L^8<-zn9XQupgp8~#vF9=&pj3#%!viN|yv`_3WM>l;=BO<2V<u2K8r*OQp_Uz2#5n5d6;QIU`S>=^wMf7M1=ydnQ6wno$Eg5*+OAv^s8+D3Nz0}zvkG;BLy8}Sb>oJ=KPRfi&y*A$INk(c%Q;<{RvS7DYHWvLK)t4s80&_5W`)8k{MpY9*4!`hqy#f8*JvR`ujZW>;8)MG{a0z)8}a#nQJC6NozEBY<Eu0HBq<CanhEWHeD<1=G5u$XXm78E;ZHqbpq&6LC+2fD}S=PkXYsqo2&V_%>=B5PX~24k}mHupA#zf&cx5fAZNHUGxm(B)x1WZigvE$S_3$MFoMmr<_uq5~h07Ijqa&&$2sYNXtr7%)>`BlMcmAm&dr?V0JN0eZ5~D}em~h~gVYlopLwhx84q3DcA=zdaF4;_GX0m74g=Whom>)Z3-Oup_hKjc_pNXl370cAtr_>|CC~QF7ww7%xS|c*$km8LR=NAzPrVq(3DIjXH;p)0?&gb*xT2%ykZ9K*v_{**;Na?W>$JZqe$w>pxvIEM>fzn}wOOO_P2eE8>h*djGy?ziC%p5I<7Iv@5DnvdJ^{2UXb49Q=gdAjQ%<tUamd37Z<2?L#8VVM+-P;chh;xTw8^=j$Crm3VT8Z98C1;=`|}t0@|!J(9N7gNMDnsp1`X^e_h11L4PDvd0Ss({OZ(!SeBkyEV?sFzy(3aeu$l6@4UOQD4)bGR^!V4VDEp%M{d{AA3^S-PEz38!?GiqUV?!(>%aky0fjyTf~>in|PGWJ#F4!m6Znj2SZn2I@tRQa=~BW+)G~taI!35oNOkvaNl4q;;dYPMXrn&)+AY07r)_)+Ameq9ZP5N4x&9!f&=#FM3$#u9z?s2PX80-AJISB0%(`+qGjFuWwL=M6LwWc^oHZL4F4N(sDm?@a9PfDFv`PU_r41L42-uTt?qevv1BjDj?D_k;_(p#)`s&YqQ=?3=+dRcI$2%%vhACwUAmo#ob8B*H0xFdBngo|fVyr3FYv*^@*0+xa)&s;bQ(Z}M0HQ+=?vPn0CumW;PiQ#CBJDz+DAfJ75Qaiq|>07jbdsM|BDVgfwU%NfJLDU8_TzY11qdL!YvQSx6`SBfy}n=w!~tu;e$@#iNSmH)h;CJ1D35@KBt*^qV{1e55C=-PIe!T10pA!I@ssb>2!41pCT2{`va2b>uQ><5Q$(FeF*$Oo7TbAw*Ll09A!x|DSzcX#-S13f`7Gwu6%NB49a%?u}u(>5vR#B6fxY$`WAl&M+#a;#stY<(912~0Lwhnw!m?#X$&Ak(-Wo>7ubS<6}M4fEN9bHe=?q_KLq+12@&>*%g$c0GzK@;R3xkFsLklAzbztd>6L1WND$|C@6SrID#@#E^qb^<<NGFRM^K?h4R^}&BDcPqj*}==vqRg*Y?T?`%0+seSVzm42TgnQk5}4%5+)nRnNf+-@5g+y3B^!+MaUC_BP;X+kqhgJL+HBGS4TQeiqAo|_=JMpL54~+cf51y5>dHqQRM0pqUNJq>vkUoS2WWBdw$pWaJ8+k)Sz3>#VZmGC!3Cez-kgX)zQvna_-?IVsBv0NK*fF!r7I~HZcNzk#j85pcV1C&f3~e4I0YJYe0BRdTcd`4_!CapOY*jn(Um;nZ{!x`~O8u@Tvd<w#KQYv{XC)#kHa_SxvR~P1ijP)M<*__`=BBj1HdYFq>D?S|AyV#}nt%xB$z%?e}SxF1SN)k;T0Q3TO<}PO|toM7>dLikG(^f{4LM+A7XsUTpB=((ThGlrEogZWvp2&S#O`KDlFJv>3hU&>NAiR##n*d;7gTf!KCU)2Yvl;kF{0P#3cWr6`3~7xsw&&mf&UeGgB;eqo5<l3%-(F>y3a(m3d9j*oSjdV{XH<$6F|AGCP8aL(41x;R(PGZ@3akcea_0$8DC4(N*xK8sjpeHl-Z(>!GJSbyKe5Yt-#;5#lP74{SABlZh-K@x@9UXMtW`etlr^Y<hFjF<&d*Y!!h@;PmNUXA57^W1ly2flugYiKM0pKLLN8U-+`fXwSL&XB#EiUGqe-MCl~rep~-+YowC>ibd|SV1b-C#$l3`W;2sb*3h?-+iZa#*d7B$H&T0HbV;~TgK2Ssml#bs)NpwbC>Esm$*x&w-UYQBjO77TKkZ)8no2zj}Zo?B;ub<UPD9UR6TMW4M&j>X6kQ1L%GA&&!G0$MC+qeG&|dE(jarAMrRPk6?Jm7s-P>>6F~cEdTXJQ`o!Q-sr8+ue$(b_Ul6gbN<&|T<w(i|2ML5E9UFn!(Ug=a7?}SIQ}LvtjuK%g*EaDnXjX?$siv7xp_16iuE{^HrqiT&YQPMsA?P;b2${_GUYJKCngMy+%JSywb;c-Ao{iF4HKvJ{AQr*4)VpE`k1(Ac)rlPk2|w|&INCx9)K9~BM0IKPhWgypvpMUe<22K74P-04%Pp7{;;vaDaZIMXMau^&d9{kQ9gEm(vVeZMl3b9gG_%XvlG_VjcF3i5YsrEp&)(|L6y}a4sI|)l+x0Jaj4=OP>b=I{R_8e8^6GE+DBWo;wO>SbbURVG8ilC86J>CznS&fUO&1@zHw>p~_&-(<r8B>2ClRer*OS(@(Bp%&eJF|hUXy};PA$bp2Mk|n?zUw#n7<M)D~*)l7zaiO0!KI27`rcbfg9IfeY6?0SeLdk(Hs1QI-?ZJsB(37AH9a|B*xw*$8hL*Vg1i({swa#erduxZMEH~9Vm1Ahr?#h2C8*<<#-E6;ABI4IH_=kq@kGTn=_Ef^)lS)?~$N7slLwq|BXXhAfWi9-MXJ%Y?gUNBTzvxeFZBMJ>T&24d~B-a0b_mzST84b|cR>c$U4f;+>I%F#Q&<%>f2{c^?NSZ3EE9UCO6AW5XF6n{i_@EEs<iJ&MweP`3893pt^y8}$nElzPmJ?%k%#m3rko;eqS)vaixI9kJqpxIYM$d{+8OACz`ST5_55<jn0+2j6p#IS+&!_^spccqYj$%&cs^p}A}?q$$X>(08ok`6ZMc^aV?{!s{4LH2{UCk~^cky4c|Y!8tx_Nta4mzuf+Y^(*OQo&=p*QEsFO!R~NU*_?W#s5c{n?h_-n8H@zJoJ1tL@~qvMw|eG`2<%MHgm&}2eRuqtg*uK}Q0Jn0Q9E2kPyn&K3|XAL`KZf&LMYNajJe<e9UZ>wH`8L4$KhUUhx1XcQV-O_UQgYpBAUzbHKDy|Z{O%9q1MI+d-?;QJ@$gy*Qr)o6Fl2`={$Q$>ES#reS(uDhVjB-ED^fXR&#x9`hjnlwU5uNDNhb!)<ba-my+GaT}~&gFyJ%8XE6yE=ff>OfGKn&tPPk>P>&vYw;-HdZgb+VO?S-7TT8vGBkM&6u616d*!s`)bQ<^edb&Dh=e_BXIuYRlRt+fykX(_r7L$<ErY7JoJdzc&&ju#HtKzfW^A-a>K5F=E$(NAXB=avKsL(Q=Sxj9j#||29Y12lV6R@8N3fm9~H5w+wM31X-8xyGmr$szY3OMF(9Sw7=tjva6<CEo9-h;<1!?SG$Dd+y@givBu#4|~&-4<Rd;i8E|-aw&qhhu^Q-2>%KiUVccM#_(InU1$@UO=3rcNn)?Nb+SoPFax|Ju=1-?S0HMi>76iuZ>eie#8J#b;R1&-rK|guEFAWTDXgs*P&kJp5Vl_Y6aa6d|OlXM8v6`9p8vP)uqoMQXrNP$Q6;6sH&GclAowYJwX)df<crB=iumXE%i;(lCT{7F{c{?w42W0l}kkafU&l3PeigV%KJ(WBNNF-F!q6I0zeM{kZ7D7T>R<R=Z)j9KS`*TrKo--OaRona4+QJ@kFRg^C-U~IjOIY)So0{d<zi^!#hoq$uDv;wLaEFY2ih+V1;t#VY+w}z*`-K0&RD{%|bXyuf$|DiNq83^z9qSCsehFMpFHR7}dBee-VXju#ofAFtxkB@Z#L29a53ma7KlZrNdvzWXe}~pQc4w@vGSM5<b|RuPQ(I5<@i69R4r)gdwZnylN+MMD<{wz1BbTP{vsX7e)lc$g9)Fm{KN*{DdGdezhEmiS@9WaxkmLY$;>=8(Y-yhSU;<rAQ9D9P2|b+OoxVB$VM1g{w2K&LGdUXDTdrruP6C%?RAL4vSlvUMEr?Mqn_|BVfOw&ZoMcZ5@>CySn!^pksuo3O&&O8tA(QbY_`wnkNEMV-KgFp{kS3q#!DQesr^?OCY@b;LJKWwRcl7SKVQ(vZsx}z=>H&vDwNyS$naXgx-*9`vsUm-(E+6t<R0x<R{`2nTbd2p`{_0oT}4=G-7ftmeq9?bQ%+5&uaF%j=@=~^O%;Yp5u!p43`0uOhH!bOU;%`{<Jn;-dDlD2ZocB^4^gZE^ck8S8);U>`>F-=S`LvQYC8!O*S+8@;-_uVl1wY4z8haUehOQJJ^mzhpk@=EO;Gl1$BQgFD!K6TPgwi3-F12!{m;W6*I1^Q;$Bih0$NL+L~YSGUS0;XL9DpA8+J-w%>Cbr~zy|YTyLCN*#FJssfqLNl9!9Agw<mT8w%;dID$(evTf44m^G^dZNC|M&)v-o^$jVrHe=`87?y_o_vTi2{1({jK{j~C%}-p*U}`w<|l#Nz`?%)JwFB=Z-3C)F8nef65<AXKYVk76M5Bu>P$101`G{@0f4I?>UtB6uktDIHEE0^$|epGsq)!uPDJD)o#5cey|VI-q+)~Bb>gu`gL^=hxjn;aJC=-ZU0)=YNC+I_5Grlq?{yrp<)=vR=hDSwTua_{7H13@uoha#-LMib7jh?pru@l^dAdM6k7NQIVaJk_NCNU;4j$7U|75h`Nl41E&FctOAvcf}!3lW(ATgD&uF{M@#4yyw9o?^RP}`l|>C1f9z1-<<b&_`v-9x*caCSxqFM`?ugZon?As|6TdQz_>(3Ui037m^dpo@mfj?QtN5#(GBNIaw)W(r9J$P0IGlDJ&8&Eu@!1M462FKy-YFhIfxzsB|f9s{fsPfUfgJx?B21^v5t^6ldX^cPQHqU;MVcl##m+P=!_k=F-QPar<I7HDxNL1dS4T!l^sQgzT1-)YzGVkD!m0p}!25%#Uqxy#Gf3|n(wELeJOx^Y~rNQfY2)|d!*K<*!_?`bF$&;4=mJ&@D`0+>pK)*|Bf0S&?Ai4;W7jL$IRZJ&$KpiH>bV?x)=)IG^7r9X=p7F5j@k8I5k@Bu0}?!>e%sJK{l8P9di!2N>fyd`zen%Z|#?W_rYfa);fHpr<A5r4!;6Ev;1g2a5fOu6fW&xd){-cATP+7FwNGk*#7Sj2XCEYqOyZT#pQG|rNWMEA>W=^N+qXkS>B%mXo0i;@$zHowYao2vY6lC8o;IWwo{bW}Rm;Z+B&+wy@m9+r}-2bmZ#Z!A1Qg903WlZps014)ru#InuujD#C0v#M^bM7Kji)XFQ<AlqCBRZ}5q#GLlCu(CX3M6={Nt=>!6P=ti*sM~TvBP8kJrh&6=gwC*<h)<rk=yb+raz1?h?A<RfU%%o7?08&V<h%z{$>`+8hkv~IfC4aFuo?-ucFV*Irn&|tct_%(*x|snv5AbMvX)74Mf(wrAwm_g0H)%SWDbtA`=y~Wnm%VEXHyClc<?_VKLVCN`-6x79sSvVH2CkRe{hJ$-hW4(2ZViP6`}+y0Z8sW3OYu^X!rRQN8WV${e!wEtsK?;=QyH#NC@Wdi>g|dM}eXJ>(T}`Q@qDOtMgkjIze#0DhzcaP_UQf(Srv}mDc<Ovcn@!WZ=QNG#jEDrqdbaXZdPA;W5;c{MSa1<JuhqTyJ5SBR^h4Ts`F@rgF%Ue;})yb{Wrz#8&ZTqT&(BcWSq%O05JyaXs;CDp0Bw$poS#D5E^ffh)%?XL}t0{w~l_>wzc8{J~ll=uZHDU_Aa#wCbIGiR-0ByOmaX{J43IxL5J=Bq8xfaK95>A)1;5&D|WSu*UYdypX`X;e+LI_}}aMod+H55d~eK-r^jWI1P<C1$9e+z(0gb{A`C}L5o6^VfAS6qyw!;QV^Vi)WbC`5mY!N!WCCu#M$5LJszof_O_gHtc<#)@jNfLWBA%=hd^rydKlJZm^y6nq|-6<I(VLz8V!<3q~2p;tM{OzRnBonRm`#L0<V3JgWGK1_p~-(Gd7g#l)JWw>eDze^&nUWM^y5+WIoOp33qY?c4_DoDX0h&DtE7tJrr822yj3Q6DBs#J}__7UKe!JU#O1FBYur+8CgVZ8)>Pu)HV7Q=GjRWFK+=Oz2<(uOt0Gu++YK1ul2uRYi_S~HJ{T*W@4Yt=X%{r%yDFEw~LJS4RuP`$a4$vAchKZRS6MyYMvz1cr~XL>Z}ghso>~q)u_&t+p*UyfaWuu1LHD`w>cu(FKTmzVM}Ay#cRG)Y#`cSIOemfu)ooBt)<)}5*?rI!H*Pr*tXN{Emm^ZAa{o*$x4TX*uu4!t0<L*P3K-=*|cA?w)BecHh(P1$Hwt_==%z*&yItRGYtZfo(XRj1g+XMSUdv>TkaRp^$^c&s){!Je8bN-{Cu@>11T=p$nLq$b@*$x?=QqU{`s4@++<_rfKsn)2FH)^bJEpb;fn}<;Wl>g!f4oR2;qge2HQBo3o#DbV8S~1fQ~4PQ~cLW$8Q_jS4SGgc`bfyMjT#5_5y=xktDy>P~r7=3mRXdAjRoHu#wwF+;sN<>%TJk?zrNe0~`yRU(XF5*Yy*)O8chqZ($wCjb@}~CahxW*ik^a3LsM#t1vmTx9JiG<>czcWm`+HcH$agGuMvPx;9Au86N*KkB#C}r}&hkD^S^Q?v6QZj*<H{<xWj`1e)F=Q)h1cd*VcKdhSmg|Nawaz76BaKB`tucg~~QW2ony<`P{C_Dh5*tW@D}$_DEnywUnkiR5Y7q<9^tRZ9TX8uSU`Z~9!NUl;3rCXW6vvvkmld17OobnICL6QHEMPj&~8JxX?B4v}d#0h>5<cWMa_`q}>wNFd+xR_mmiP1oO?>q@poN;__gcr!{)^$iQM`HYfTnt{0q8#L3+U_#X@7j6llO$l{d-{(rfbvy}YEy^KL?H)PKi-H+3HQK0}O)rU&C@*s3$ZTRr6MOgcSyb9!)<L-{F-kBPB8TW3G0tH<fy~4Tzs+&51C0p?Vf-p&u-0}?b!ei_-IDeQA<J2Gk^=!;8fh0K=-w$*f3`ad-zkIrM4PmNf95OVV)9Fch!LW9Hidx6aPmfM|DcJQEH<_5hnf*{HpGk%=x$ldaojn{w)|bdz0;2OvsfKjA&<~c%*{-1V`X@zT;*8DR>Jy6vkY&q!r?*E34eyK0HGWicG(b7X+DuAIt=6e`*k+Hw_tpdrT;d8ew6y%@#RYC@ReBj4X3ol_uOO0-Yb2ez?>Evy5DfvtBJl-Li=Y`*V6xU=8-o1GLV-We%aMIy#IlH8*V!-Hk}V$heOX1(Q`hOukDgE5b@>~pB-?!>}$vG5Bc4!(tG!4gb&ZvckFdwo$TC<0cVJ#o%g{(XJ|bCybOJi^Di)^G75|Uo)gZUA)TC>xBYRHR-p4%J{=l!(=j7Z&HE)Z+4yT=%QKGg)m(reRND)%fo-=~R%6Y3@Q^nc7Jv8+M<SEv84%r~hf)-}9xr`&U}+r4z!S?mnGt5LiY<YJ1xVCvmLP=?OCgn-H8)kk8`0eIV9XrGdWp{;o$G!Xwo4NNm*a||dmefW8Cxj~$QUO$nmUFqWi438OxW0JD7>v)%tBn;&(ZI{Ypa={|7*BwBz}ldIe01!`1NZ;l$^ctN5Chwj22;XtMFkI0W=1_A^`gv39rVoRy%<u5!}F{#5)>6!0`+jg4XITN?)F_y+`~-@jB422+P8^AoLG=9ChL$@o{Cmrd_AH2qadbJpc^fp$R)<iY>jv9)M0fc1K?R>~!fOr5-haKHdWQ!Wi?@YJq+6qSZ0ucHfJOyL>O;>?9qfHG@E$yS*OC!;gAB6A#i{tsw7Crv&1w7Kn}e!Iav)5buM(2J-YSkPj@#{XRp9E72Nr^Qe9BW!QnM4kl?N)LXAR2jX`14^FN7>Bmg*9X^b|2fI+fdn?d3ewd!L6AHD^=~!Do8**jrg9}=JKy$?!<L`<x{<zAAinYdG1y@`FJ3oA{#4N^)*Kr^&gx@}j<A<ZYfDLQ-a_t(u*ea%Na9!Q;KmU}zdW%R>+|})Lp;?fa3Z9hxflSH)O-e<abvB!8<ayLpgT^8yka(EdhDR}{s)F{;gUQo0F`r7IsNorV>$=l!248~$e`zw0EU*dGnCL?&knyz(az~IT(`Zla1bXn>hVoPGs77`1*Xml=WzhfNKt_6dpzm5+{OO@kH5>(M`IZ(LEv+wB((g0Di*BuCu-kLip>-j^a6CDNlc473ow4MerX}tlh*fj!l=Tm}dwywO)VfihqB7JEHEDYUqCtZ#5F?~RbkM52CAp$OrPItoTTBQ;SeZNDBz4r;7DZ}b)UB_>5iw(5TZaYmv(H}P=7B2UE9YGARa~>E56p?Yi0fQvgxhSpv~l~VhEJlaS;vV6Yyyl@s<4Mwvs(`h<32}62XHkLX5nh)JFJ^)A6cDiU;6F~pBb)$ymDk&K;W|%RGDbw!t_=K!>IN(#ZKAJBV{aMHjdsL-l;x&fbYx&iNBUw>sMcY=%!NZ?w6W7Og$yswj=g^oXyx`SFO&X<`Z4u;pld|b|AyGP>yn-DdZ!pLy90vpF4(YOB<e;c1XodK%O1X%JF7AH{G73o-1wU!m8Eo`XpxNj!*4fj`8v0T4@#IrFyJL_`Ix7>7sm?LUolEth7@9uAK8y+jD|>ZJ(%59@_Y#uIB^}#D{UQ<wU}K&KGaG7iG$_w0Cm4aV;cdqE-|(%HcqXF5!7kKp*oKE6=%Z<V>H8?TXdrTnzE{DqR{xxl6YsDtp;Am#@Y+Aw$#C*F!(mS_@a3Z*@DLIQul3lI&c_)3pqZ6W@WaaQr#?IobS%Vg5OKTG0OX>k|AVj<(=ZM#(>M@}Gk&nG!N}g{|nhQ}6?uq_*mM>J)i{NZoE-jt2qjYaFhBN`19N3As;HUpo5W7^Trs^W<ESc82fH?cy-=!FM*uqrPa4Z?-#DKkL^tTdvsI^7XKJ%Hl1bbGwsJSsB-$@74i9{pFPdNUfE^%q*^$t`_pxKOcU@(3sd>MaqsmKSw7Q>9pce=0WFInHPGuvCD}X%7FHwM}tlyNLZ+=`$0YA6Hj~5A%|H5Nm|l=_;$r{q5AH3HY^K{uZh(Ir>ku;;<@Q$tvEG$7XwG%3`KS=>H~xw4R=c14l<?3F&+vIAGqX$vR#$kNXZ*6IhK+;s%(}Vx~DPN+ELSiuKMuwxg5c}El}UcAq!pv0xt@00xDk<Hns>o!R;)YKA%zA-DloC;rn#@(IMh;QfAMIO<)6JjDW8M$%yuswcLNr>RC51?zMFe&uAkbMb|z43z>F&Q|H|v^@j6q`ku?igoDfB9OjrRnBbcX=P<|g$pqKGP=UYU&wXUl(@otw%74rQ_c#3YBQj7PE!1S^QHwZVek>{~fP)AOKUaQD68S`G8p@oGZ=_Kt-D6Jc*pu~Lg=c5n7a0f~_2HPM7!gXv5Sb+Iq>Krdlwvnr>_+qg=jToT(`8qEboPv;s3SgVlNNp~NEx4r=Cf(EXjpM^pGS#1$614|EE9#Y_T+WWs4bY-NQmkkgQ?p5SfjuW73`vP$J!uk9B?wf(N`_S8FMatff()w)yvNwBIy0Et_NNRkB`j);PpUMh?Ad~MnzkNyOA)Ba<tDTK4$dhZ%yJ2m%Q;y-f+nqzoc1oPq@WS-AlZheTX}&H6t0MRVL*2dhQyZncrhNN8^qr`R_(Mbk1ytoOWi8odlO|zp_21P4Z-kSXD$GUPrh(wWC#)Y#ctM=~nJ1R?#PgeZ`-AwR5ZndzSP`_m6d+Nwq|ZCdEMe$r!RFp=qIZK+u}^T2>T#XZnkw?+rSwaMx{L;fvl@@ZzsQwcC-+qFax*mEOL^fX7U4+YqAHhI#!q%<H#dUcU|V`p$526FX?n8&ZF@JEJ%_bUq$5KXQ+bCDm)NE#{aL>Zq*t`gKMC?Q>l2d$p<3<w<Ng_yD(aH%(E5{pqf8ITGW4hXeV^3vLd(F)z5UjRW`TJZ1>=?aq?KFHme<9n}nh<_(*tU8`b)%kKY`<6ItVc2DF+(U~`;#(V21UR62Eic$i%8aGRMavxPz`PPERY8{OyT3vseT#CMUA}M#S)6x`+lC(s7UeFJi1wP6Fs~Utl=?TIO0EM=V#mHxCvG;*?0k7{vt>fm}j&T_c(aw&sJ79#|rQK{%!cJ&ZaBiB{o-t;a<gkuK5Wk?f%=krXqZePgZOpi=IT{@F#5ln9?;E{QL-l+hNAG<+lK~3<I+j@^qgh=WyH1TK+782$DW~2#cTLXrL2rFA)Wlin_v~d(+fqgi^H@SQ+Ut_WzDmdLVIYWgFMd!j{`mq6G1}{Nl?}`>t^-@>k9lso+R>@2oC<pU`F^LqNoT8Jz6nGwd(v$Dpy!mA`;Xe-?HQQ-lG~AiI*pZwQFwQi6b0WU-I5rNyLAvAi(Br2Gn>3a1qs0(wJXl*uq7^P+^c27`jwq@;21Rg3pzJ#9ArokA*2UHchqoO`46=c&Z<dR;619<5cd&+yllC&4)M=OjxY7H*uEEvs=%E+-o;Q!gJ5azneC7{_u3A3Kqf*gbmL{R{n=T-Toc^3v=+lYJ{MSm(|8n|+mlK-0FFt2!o(EjWY)qy7r)rh@rX$D-8p`vKc7hr=iY4`QXc8zxq~)4^%)`Oh5<*dUKgif{Sb64*=dw~@ITMfSz4X-cOISpoAzGQ-LOssJ_dCh9oc;;st=*<Lm^W~T5y!nG<#YVZG0G7XLz-2pI>)e>^AVlfpP6WJ}lhM-O!BYtD<=enej-4Rww+q?EoFS1^j$=dG4^xoo)Mh6U1Ag;MMZAc+bjft$m@##E>lZ|EFmUzQyhBZHP{FK=w}@yRFc4dxKeh<)OKbly>$N)#@EzYD*2bJccZ-bWrM(p3Kpzs-Ry!<`v|-YvI<&M8XtoSJ?dYQ$6Ue4}<0<T(2J2SslauMbzL@EvWh>IIK*y#ne~_n_C)#w)tx@z|Q3zJh^r&1b4Ip8>i7`|EG}gp1Ib6OBrusk@TIU9p}q`+ApE+;BZ5I;e2i%$Mr?Rm%_J<V%;O!!D{4m4Gi#knOE^Y^`+;1_S_d+<0rL*)3^!UeJcQCiK5T0n_FPCP;Xt4J!7<8<5KV*@QyFyY}S5}p`9ToO3SidF?ykCV`bYCw6P&tohKW|KpXh5O)NUM5P~+ZpGI6Jy}yfT!4Haa%Ez^)5^a4d(bn1c@Ool`q0jT&eUqYdDLR(7vAm6{3?b8Ts7T*iffk>RS((nEiBepw>-chK29??=4f4NCUFspgp<DA^8zq6qIaDR>FvwS0mEwFMd-Cny*gac{b5Qx)%DQW#Z@$oBhHm@D?nC#SBgVqRX^RD1t1#3*YNF;;1)mrl{w~kn%NfscS-Nt~SH>aoA`Mle0Qc~)6Dv-tPZ|e_xk)7BBph`Bkp`uxW|0|&i3!M4@?|C<Uu9{|@EQl@?MOxzt<KWPxz}5N;B<#WbIwicY!TIV=rgrEdW~QNEa^Icbk${+k8~OyWnk(n7Kq56VCjVRKpd1<tX;?Uo-*m)QKu2B**8w|KP7qN#l-UsJrn*0RtjA4;lw^%5NZ8@UUNgNLtj8wK9nZtk4=!B6rk&I=V)axYV(xhWsXpefhgnet6+KE<(G}TbaaFX*c44;R4<H;2qeL6eJ~mW6ArvVe0elWVtT6fz0%RWR#3erk<e(Fqoiyq{`i<xeIi>B*9MIX?Z|iQ(eC&TVMMmzLo~-Omdp(!M!Qx05(Z~L<Q>A|^S}>GsMU-WW8P^*4`&sv3u-5wrbz+(q_iRawENUqJ@c`H*eLBR9UZQI3OANa%My;c$aC;(_QQMQkS&Cx;4f?A$!Vl%KI3E!{IFqODQwgit^zLPKSDP{JJmBDTE20mGh`g+({Fqs^L=_)>wA3%oVk&6bor9=^qoigmU(^l$5~Cot*G5@hfgEfp(Or4LUr;)m_)xr$nX{<r+918RmZAZ#6zEbG4~z~zkv0(Gl*Z0^sLx*dc?i9^Vjjmt?9?r@}V9kX5gBUcA6|`=##Pebw~4)h8}$lHyZjxZ@#H3*=9-&dVX=vw#;UKedg@6KoR$UFf*ULWhUpHG$GXl6n-<e5a*!9EAQ6X?6~OfQmWci(n6>_a>g!$xBB$9ldRhbmJy)kv_fm+Uo&-ISY9-5kP5TOzqB~VaO|4jS%Je+SNaf|Wv3;0uuhdYp48wcRpAKgkqX%J1o7}OF&tWQvN>vzIxLq`-y<LVT1v=<$D=1qPZ^8Y7rDxL!K)Ars<eVXgT5}1Px}|EtP|n8=S4hog7ot>8idUp2!dF?Bs0|kJQd6B$?7y-;^V*n`u4raXZDy6als=2=PKoHym1lZdWWF>OeYP%<IB<H$#0Jz;D?`|I?pH0^K*ITj&-#r5>OH2DrKSV(`5jSO^1hzPN#mCk)l0md|3xQ$q|Q;x-gEHxHpe8xcVr7Xy5hb>qMI?{>nW4gsWp{yk5Tk@WPB2n>~06KD>DI?&)(*7l{FYkDk2x^%qW)V-!h=kE|!4SQsMpllC(&iPNF~ub@w!#EW>A+%e(|j*B-kmZJIa;L{`c!Hk}OXF^ACUSH?YC;Wb(--$e~N@pw;>kGJMITteHsko~H+k^iihU};=l6Y>XAiz0NH6_Rp^+cm6w=4b-C|n|@O{D(5f}4Llza+_*s!3`5Un4RK4mcw`qKc;#V%~6AltB+MX7Y^s8#Lkg5dZ_bb<l+x7@{D>#>7xTyz^4+_3Y)5k@_tqZfD=#9*L_Y8Bn#m&(}y&38Gg3S0ZxYfu@PWweaeSQOx)eW3svo$l820Pht=hl;R*S+;z14RH8y?&=AT6(R^_Fk#E)^3WW=##<XxZ+a2bxXL3}&?kf@%P38rLYqH_%)d<#IMxl3^VjE_7f3UB9df#E3-sh}eX_Ls8OT@dO?ERkPJ><L(#1|m0N_hX_zNGhiobf83%+pI`Ai!m$p0gT+?_DZ&#3F{Tt4bhJ_I-sdnix?{?&=Z3XcLV>C%@@9@*YHJdxn^5@J=?-mav4j!XxKh5i+cK!gYb|$wApWPYnP6M3eGj=7o(Ih#Y2-0Jc648bqGXt>9i|#OYp1OmQRVS+!Xvv^A9a?k=e84G;lQIY|#81j(aU-z0B|Nl6ek4)Onvi+pP@s_!4CUIe;JZZ-u?MWb%)xd-W!@A=d|mQ5HK4}0A_h~`$m#Z_Fus6%0+@;3>V*evHJe!;ia1IT3tS<yJZ?bJ9Sc_Fu)2DA8g0^;{8=<_(HQ0TVW(QZM4a}&N`MED*bdc*=s+2wpY77%=4nmysX`}c<$MXWatgRWH{x`pyGU3x7fatoIJ(!Vj%J8RE~XRe|oV)C9O?9{vEs;HS^zK@BAW!4xLOeAYeWq5q9$qbW?h6uk*bNQaLXbT-~p}~_uLoC!9+J$!O<*%>9IvRiuA<IFg7*Sn_IkRg5(&`0gPWI`@3h#7)<?@20f<!Be{c3bcxb4@BLXQ!yug8KOw5eOlq7GZ3uAXL$#f~kc@UgFM%>n5Lw15VCf!N90nyJx5M=HAo3+v<Q|3b(DrQ?9Xw|Hv;BvKxUJ?R2rKW!w<Jr3*@yyvY{E1>*d>#35uZ9}(>rn)5_TW!j<0s3q#Fh0$hudDoy<@x3K5*`wN#m8Im72MS<R>D?jv}FXlFD+BrXW3CByb}UjcWvWuIa*-%D!v<|(M_!<9l9FThMU^7pcyjyQEi2^H(<WxOfKTAxk(*In+U#~aCKbUPOTphAqkux4m!0z+o^G9^Q=|qi0jTjbiL<>j)$2L=k42@hVGpU!!5s@mIfsNdE;n3_cZ7#UFkPlc0yWO`s4zPOU5zfmShc^@6>0_Qt}Y$OB=e@5vV>pBt&z2wd>Ho$W11G?K;s}JBGy8j&u^yl5fyp)0V!r<<03!M762!JaWR_oDxsJ`&`Y_Q4tf9J+?6wA(fC+hovm6AoEHzd2ZB0Yycv_L@sl1%X)8kxgngy?(?uYQ%DZ<^>}yTEG;0j86n&oLLd~2oz+syacaq@dR}M|jEMA@`16KEZk2x79J5M24(odahgRw2IN%EZ5ty^ZI;zVNf~O9RGttpBy(UVSW;EnSy`eT~?y$b4l%h8~>??D$Kdht49~JS0sK(9=zW`>O7UOx+b#6RSJ+-@gMa#7NEf(bN9-ceIv;jN~l7%83mHB*CB}0g&NBg~h9}>ADcu1fj5rrODV|>(KUb{e`VsL>7cYSxYs13Dp^}QkMJ?K|-&39JIe<cQSJ+hd|uNqghI~Z)W3zl>z#?|dda&NmG<b&Q&p8=mvr$bx;f5i8{_Yb}M-=zlG)Q);;K$&~=&xQQ^;Ws{kc1>q1oD+0RCa#IlVa0C?%_$K^<mMCLHttW-+C`1W*0Gxe$GA*h=2vn|4SNpXS0CV(#reE>zlV)~So<^D28d#qXMLZDjuF9R%+L-O9(!F6U+`4FKHJPO-1X%`eLe^RkHdpKeq^gkw^75b7yj%{9*(BdFJ1UEIP9{n?MPSooHZXOl!7Z|mes{?MOr2He)4HPtM!dFBV(@$G99(*P&+s!3G~7cEuw<EvxwY-VQaQ<g@VQ%*n&Ae3|`qagZ2M<-{Fv;TXCWCI$pQLVm6Z{HrINV+kyg1-dT?!8+6rfSJ9yFpKnKQOPdEWn}>JXj)V@KyG{iVU<v(-lxS^T2FN-`M}yrar!^Vi(!Thbda|o_C1L~NS|r$%rBy>N7I864v!er|IZK*GC{X&ee%-ac@2~YyUJ$PCfYh$aqkeCBEs-J4g7?I3<<N=+CvRWj=R-Q>L;TQKR<jlRJDz0elH*7QACjwlP8>pTj&suz^?<>B60}Is>xg!@Vsnzr`Od7TbHW%Y9<=$<X)8gV={;m3qx%&uI_=D9?XXze5;!1@y`!8lv%Zw5A?OFc<XWl7W}Cp=q$iiIFtYRUd}uaP!$Zi{>_>LblDOcob%Hp2eE`Rq@(!-BS?gj+5;@<+@`YR1j0Eo<-mD#b-CGc+-c6(CIz%*s+v_gefLHF7y_Df!oet&g3#&PB`sBMGZ~LDk8UqU(*3=|&I(sbDU)XnH^IJSo2zy=t3-L$5=?rfvcY-a1arfD~_b;}5I_(Z~PoAXjTopbS&(&5(KhMSXMS#xNLvcsnTfY7e_^sXzh~ep-c#giKz8m?s>8!6qV>R6Bj8(SF0lklv@gUdH{TRAE2?cH62hB;g)SBw(H1_KnfJE;SG;0W)H#V;_IXF-nFB+!^c$hl8p#A;Ag6TNA6OaxX;v6z(B2D|jyYIMuw|&nk$LPaWljFE$k3t7DTf80YP!B|FBjb4C`EP2brsHroRD_oLRr4YzTdO}sKM+ett?cge6_ip*?Z>0*;+>0$g-M{-A-{;6NksDx5q0EvgV7<HlVhRqSUbl!y&#vpYn`#-z2w+veZ8c;4Q`ui<<^}lTG7t*oQQHXW*3XxIoIHjw7i|9<+qZw{a#JnS)bRzru_c^_vt%K',
    'part2(gun).js': 'c-pl*ZF}1`lHdI+P^N9jMxsgT#j+H;m!@gbdz>auoNTV=`gSQ2lo(T_mZbc$uK)YZ3;+_KWGCs~ZMQWA4hDn4yaV9=5A0dV^N<aGW_|Yd*}L~FV0Kl93(f*(ip^OupWpP@s)%{T?4Nm9FIQn5E!jSM&%+fnT3&8)_A*>?r?<x#tMPqQWW}be00Y6)>57*u%wtyaYLnIQVxDa{i_>sbKx<T_c}4H*C1+PWTo*a3mc`m-KkV<>$tI8L6q;;@-R@bNinFRN)2Oy)duhV#Z?4ijF0Nc60*0tJWj@=BioB|cFm}W=h#otI27Gc)d+dXH-qdNPI(-X`cIB|6V-^?DX2tW`{pW_4H>W(~QC*bqa<)g^)?ry!?s`)#?Eu>L_J3e~_#dlb78h*EOD=xHJOu8KFP^=9^V{El{q2`GFv=NlY=56sNM%vR$fb&yQ1SATms6G##kdez4_Q*y4Avwn(=~Dg7=C8GO{==dtRA!GSy<J)?1%W{Srl!`u!i1#z{+Bi$CY*7qaLTPU+Um7{`ebAk0sF1V*{@P|1M23uJ>5d09n>2I9~4PbGj_*#U|H#5sj}lAZBs6LTTHqS(FtOZ~ElvnwNSP>i;I^ICY>bEAj;^!+g<ndB-n{?9%Ksr*U|AdBc_|3fs7$ZSP#I@%tCgUjP01o0B*1P#n&zM@cdYN5r{DgCz8lgdUS54hG_Jn8bsFh#n*FVBP>6h6B+$7;!K5Wa~JYkLYne=H5Wy<rDnJI+wD8s`4B(r33<68LvUer4X~49Un1|{isuWR<rN)-)_e9MZG*{AS|0Ko3T3(LovsSXMp;a#AnJrxF9DbcNe_2tws2EY(=u-mF4tUvZ}X1pb;T_@6z`y2Qf<_Mg^fcT!mT2YZ`^Lc*?vUE3R@L13CPPodTvaX!6ftjJmks`SvIR2M&aUtU<Fm;JIbNl=&m*JD9S-gTEvAi@%3cHuOAp2l4<5{xVE+8g&5=&tMYpM%TouzRAFfJz;AUInvjTN=8)$6KFI&D#5z(7a7N2wnhCdzzATlWY_icBCp{Mbos~LBY@f5e%e%Zn%wjw@n#Cza@_}mTGq397+ow#`leZ$^RVnM$}mn5^Pv~>MXy}UL)-Uy{;=mC_T0mv!@Tdhtp^i_4aVJO&tc=qcg}1Lj7PcWmw>jK=0(o$1ZB*P!ZN<?0EC;mn61L={*tGQWj*yh@4Hz6N|a>9m3mt)(!8JXq@Dt#?X9nSJioN7FyZ|W7}STg<~0F0&fVUBtT-5RW+T?CG_IG^0}uK*w}L@omM-#sTJu#Un8WjUwhrSs%@@<j`uZU@?c~yU7nguZqtOl~;ryICogv!f$HC>YA;llAukQ$iE&baBma|`_|KihN+_bN6<Fs05;f>%kG8(;P)4C|rc(w@FG%d--c~RHJ3iu3I_FRN-z>ym>Vo98qoJ_zJyys?>&$gH*Bnm~aPw%G4{g!sX4yGQNNuH#S4BS+Lz0@-G0ir6hG-j7!Y4`icYDeciu`U>mdg@=-8#<C?HrE*96GN!ET8H^9I{b1fu*T`inQ5SbJ8I_b7Wu6tPw%oQvUoQk{$$u2_&wJTfR0CCk1CUO$Z4QOu<)vcU-%!%_-P;50ro&LK3b;hTg9#e<d(n1t;55^ui#e=z6j<I(NwL^c+d<-^KIb;n&>9Xotc>bBhT~0Aeil7iU1?DS3*`nr+^8<T+YMN<b*CR5l4N0Kn!(iCrE9J71ntLz(R|MTQ4_&Bfr({0~rj1t-~$0j_+rxnC3l9{Q`ct=yw`cq&Y59f1VZ5#Z1g0KyswE(=%AQI*r0iYSAi<<BXF8DcgAko)fHQm6ARt={1jMG}jSWO36k*5ZO3Ya4ow`qX2W98O<jt%9WT|2F~Tb>^@*}X8!`%7>4x^b+wkOx5KOpsA?HPFgx`aN;fPJ10nMC6(xPU-z3xQ<Sc0M>S8TSpPag(>H&(2VlVL(pfEV^GKi)<^_ocqqb-dd^(H+(Ab&RdobYy?s^W@nss$m^sEbL0?AjxwxkqMS_j8A6>J2}q5G(^J(ZE!X4GsMWXdt&Li>ohEI8ra&D1XM9Y#D2*Tev8bX6Sni=a%vaHV=A%H<1Q>;z$(C%~!W1<^EmM084GIZTp4{d)JQ7x|Uucmxe)e>YuR#-fYV-3O67Pqd)ftO01>6PvG}X>%YAeCRtPH70xpr>&Ey|5DtPtbnlE@2xAS$wp{Nr$E)QgzHN*Hu9~n6-o2IqU>-IL+qR&!$Pf{m=3D3iQn9VJV6@SKz)D6WjV&l8ANTmudo*vSizP7~cJZ=QQi8EFSgvvvX01*LtJRT=M(JASHj?1^LqFVdu;zd+u!!Fln;O+>8Z^2FsaS$)UIYIxZky#f_{{Qrldjf~Y=?Obon_VHa|X{3{;E;C&rXiV_eJ-TBx(A-$a!eJOncV}2m;~rn-SL8*W10x1F`6X;pW)U1q-FI6YrXoxvO1ku2~ZkoVn$Nt|LK5=+MB(pkdr)f^I&w7m%wo;Sl-Jz+|S^v6*DCbp-jf(cRl=WB)PRYx2`24`Vl6uOWwezD%>&hQt&T-ll|r0nzE@!Ukv0ZugifCOm#xT`pJzIdgSnA&ez*<0DH<`7!3ms1%Recu8-w*k#JEek!hyEb@~0f9v>Z%#-T)DK2oBy_88COJf*fVX+8+2cz%c;RYVO?*JZh|1~R;1at=wAq~Y^__QPIQ8?yNl34p4Fn2WS0Q$)!*#YQxz`Xe&2`31)Z&C;iL^w<ktCql=C@rIm6UBii2*$sF#h+L#Nwe(8+LW37C|Wo;N?BY0>mJRM1ZzdIK^ST1;*N08byzPMu;O(9%wi{lA^1dg0zU?0b~1(^|IJ?GANFc6RAZp3w)nSIWH52IMuV~1iJ-zTISZV`0noyP7Uj_r*&-rd7*L5RKn3!r(1auF(DP(V60Xt=5Irk_f4vHPRlnk8nka%F1)NXDp~e$09L9*SOXcymPxp}!U_OZA@#ERv-Ck3Cb*0#{BPGBf({1f{z5!8x4Jo`Wgj$qt09hGAk8f=Y@_YP&l^Q16-89d6`Re`a6Lutd6Q`FXo0PL#8q-9aptOTZV=NBqu#b;NSR*@rIzMjf-cR@EAbJoX9sg2t4vZ=p<VZc#iUb+R%L*om?*Wo<fB9gw9IaDoZ-@Mt=2#~Vso36QdBKtrggVY{VDOUv<$)Iq8dnwc+W}u(Vs-cemYXfoOJ1>?Vgtitfp4+NyW@dsrI*^Mis_iW;{XN`m?cXh;Qf)TH6HsOy9CG7;(WN*=z3@!kDyEQ@0a!ruH|qdjwliqe0CyDI!qGO*xO*}prw2|7v>Mkq1LfST$D6mJ0=|SI=7Bb;h{U!tdVTWOYW~q0<@5H+9m;?cf<&@H4`l~+uy|IhqX*$p<CcqE99IMYao<>^;rhTAKNXMr~B|*hl0?!aU3d$u%w*)UTjKH2UaqH|81r%SfV=bbdngZS;vh;AyXQ*BZ@4oYD>K^R~DEGI#^rnaJ08z(%M(Ku66tzU+-FghUfDlzA-#4Vs+Xzx)KHUhu4Up<O<;<tkC@fAb>Ui1PPzV4?q&Vj43S9wnGFS7#VtK1Fx2!A9uAhhnN@FOb!FD1VtF4!*4Xt_~aNvu9h(3onsrpOUZFV>6B;E&hOrUdzNLkMHNNB3C8zD7%jDZ!a44t%msNTATe%TEEXBJtpYcc<}Ru~#0#Q;d31DyJ0<i3rgi7cJ~J$tkbh@bFg(qu@Z1cFY$7A+?7%^+?KPCLZvX+g3S{EmUuF{wJ9mpb%F^h<*oVToG=m*=m^N!RaVm2+Nn@n8lC&v>bNtI}{VbWpQ<KNrM2h{amhHPp)Z0XKQslPv3FGCSHtr`J_><y}n)VEu1SN71Y-sk#KDx96HZwP<<ZHDj)eNz$>-A4C7bD<_l100n{rt^uzx?`={rM-my+irI&2Rv4PhY(I+lzM&?a5)Mtbm*sy6yjuO^?f>s{izZgFoCq{lnl7*B?*t(fh-7_936HY7L7EnO_Rrn_AA9cTPN`Y(ijSKZ0oiI;Z>l7MqIa3V)y{Y>~i>+dKq2;so8IOu-_f^lI9lfFW8wM@J#&jY=ULhtt`9`$!>Ur8KAYFplBl8uuI^Q5O93MDI!`2vmPV^Ds#dkr1JKj-%uS0By&h8_ZgE^N|+PPV=M?q!ViViAz-9tT{v%_)`onG&tX^=Df7pa|=un2c);aGiar4RcKZFs`OSg0)Dy6I#W`nx{DtGprlU{MlZ!?D@w{o`HWk+cQf{8{s~mmz2G;M0l7mxFZAwbPcF{Y$g<_)oCKakpsSG0)~_Uv%%CX*2A>lSf$)D;pplS@X&dF#PHk?z<he#&sX>+QC+zAddK###2xGZ=2;PpO=^%*Cz99EUBK63k`cVX0|KZ)Q&x;jAOz0lfOe7_mWPog89B-ay5tNXfiNgFt#bxZJ+qhJl!>MNdAzo+Sf3GCNU52n$!jQGQ-xx+J(}HFO8%`-~>HD)Sw@Z?(nHvnZWO~&^UoZk9TGlJXVo_kJood-3Ay++?3akpR5@nNgx%p4+Qh3ty8Fi!4o^%3MD$`;FZa1?6wxnp3z~iDlB0Kb0#{21!g}^B_88K}x5-xmu1y&B%x=ns8Y7Jzo7MNNxF<{IV^Z5~LEEw=gw9slDzrk0s-(#Su$-;=H`Q}EaiYBA<|EXjLOoyogb~`JJ2vf$*pJ1DS7u1WeR)9)+k(DCSz=br7B=Wa;vF)7C6tU+IdFcCmG*_=7F-HTiep?pna6w)GwGq6woE~(m%MG7N=zA3rDETriMCk8Rf@)&}=)GkpKD9J5!<>Ht0?}T6atp9@AKW?TYx@w-qj;_#^dJT+(=cDq0V&V*CSZl#k)vjCw^QlO87E;@aTNnHcGp>^9ib8m{?3IE*6yJ|39twYV?QYyh6t-cgKAc>fKZ(*0@<I|aHOPWc<?Jph1jciQ<l!yPG4H`RdK1JSc)PH8*h46Fo+5XX3EaJ^Jyp)R<DTyDDk_$+fE9@IBv<)O{h8#**P_ILWiEJi053Kyy~$Ctaur!UyBVMhdMj&k&>#`ReDY5`shbZ2baq5Mm0d96~hmb2ntlEV5X6pW&*45f+N=kKO2U6A>)Gguim|Q;l3=34TUI-EofrxtJlDF?dPviQH4t$mqq@P7b{+uH@4@FK#0Y0PG<Hzt;0MH%lI|qgIEr<Z<)y3nRgw8lPF1GhP)25oL6`j%pCzLAZD>t4FNPHSy-PgL)s}IeeW^8N~<cp<cP=%gK#_sX>_!VG<qN*1;=?AR=94FOT|Wv`dm@MhDSe`w0N%R-GYla@)~*vv8be6yI7Gxmj>F+d=Izwspbg@>@|g+&u|w40mQaP(~gD-w;(9v6}44?5F0;Af+h$pDx#-Ykw9QoDQ#c9Cz8GeTQVN@*n#KZE3C7&ePp>+z1Z&2%oS)e#Ns*e2|H{`ZbyI{AY8JZuoM6)z^ZpIe|jMswUR(s8^}-`VB%?{$-*jJPZ1|bc6*3JEU~m`0#~?&NfXJpS(tN87{>t`)^Xs_abh4kbk#<j`!7HQLN;ho&;Kpda}#x+a6@ZZ)FNlOfmWFC(tZ1Dt6d@V6i;&*z*4BTFzef`<^qoPho;+9<32%KW9W8;vTvWbWNVD+onnhE)TD~sc5BUCcGOTC^~y{91E3W^lftwZzZ8oG0+b&lX*eXbC$6w+2J~BAR%<-1cFCX9TN}@1QamBVeP8@|MJh<1vWLg;6rrX`dWFir#<S8V2o7`{Ci4lJ67Sj%{Un$phC|&NKwe@Jgxj5}_h1xz*xPr9crY0z4B+j;V(!rgD>Ux0kzfXr10Z_gEnVG@UmWg5{Jz8w;3j^=-DCY>i@(HEaSi??E9ltoy^{L;Cc{nTvJqAv(>n?}2Cz00kk~J`%>KZi2L~O?JnR@|GPp<~(bi7qM(BY*YNkQ}2D9?TLvwjwl$)xV$N`QFffDcsVx@_<HIuGUX{I68RgsCKwt9Kp>LmzYFcYthNx+x`Z8`GAZfSg3rtvGDt$Aq=@vyN+Vi*lZBk>gYQDDg8x`@ASCCR<I2gn6@8U$armT_=6m~_2tXDx?{NkChd2|>G%@Rp$V_vy|7Zt?R{TsB}}j;Ia1z-HB2*CIwNA0T(A(D5$AGK}bmNs+}V)-hCh0U^zt4^NFy-z2StVIUyn#UYl-;dPhRmQ;KTKwynvNUVV25flyiLfzwd{pRNvC#PpSNRyc)61Tv#87y|5u1I{U?r(XhzRd|vTngNbg?^^MU*jt=V-@#H(Gbz6ff;-@P^HD}p_bi;Zcf#7%<h*+cfP=bgi8wxIQq+!f(%$@OjqHZJ_Iz)OtK-&P1nz8JR50pTwH5gB^-O=Ul0R%_h!vwUV(g740jsg|7FDHe3{A{IzmwXLfRjap|JbofHK}6nC%Bc&{tbWBv{Y-5P~`mz_e=ZPdsDI%k_OxFT<CnNhUN^n%h7Gq8+(lq(P<o^a8?Q?S-Qcv*ur?-=vNnVRsLEEb#sx^_wAeU9A~{+Tip_#d&N@W|0+FUv8^K{Emi`jP(vv^@YZo(ZCOwYkJ+8$6?UU1K*nyS+#cP>I@5?`pZpzzhsaBShdx0Fh|NPosj6kTUtAe4gizzd1)<6n2g#CQhitBIK0(Fa8vQ}XUMWCSxn<=$dD;BoZ^3aH0>$<x5ws?MNCOW?nHlS`Tz}CKFlY@O*3j~iUcQAE;3?DTbN3C?u0!<7b4yOLx{i)TA(TlGb+lS!b4cvRKZZ=3mDzu)s^J#FIf@RgWy>SDXcw!tmy|f5HSQqH#SxYQ(Vaz{CUdoG$%`+JVDL_iZj&z0TzpeYC^&g7b^&S`zY|Jh+}|n0Ks7R=SpfC*dM?q;2RS#co-`@PsCbEY2k$-EkA9NMAK)K0$w0@p4D}k&Nnr;EyY%=x7D$QTI1!jfwMc#ppde%0d=n%XjZ!v>M)5ZCZ-*8sy#Is@(E1SjECQaHxXTivlRdq7PRUb(DDM024d+0a){E#&11l9>~Y~rp|+?T0Dr4zH>3=JYW=&z{#gsVS;sJ=w`K83TycT<mFYEAZKM#Nx}pLEz6#b$X7=tjmGWF;jHT5c`PY}EZ(7;PC~`>$1j&;qUCs15mbR0RHRsj`ou%i!udPvIQHl2V&D|&K>0DNj+q$w*QJ$CdyIVq*rxxU?2zmE#tC-xBf5+|KR#OCKayM*78!uG1JOCXPo_Fl2DBP<4xq(DolrM+Q|Jk0HTpU&XMVzM;cVM~zA<H*XD)p@|nNR@Vb_>LU*FRx?3n-pvc#iKKEVbP#0cz<lWwDZ3=`90;Yug;-9{~O@(EQS+J8K}SrKlC5O$adB=&_qA>$lLq6EvO%CSXxc63}3A@cLn+7gVbSYd7b#T_S3Ea}*w*9}42gdT+-_3o}4kk}ncdAwjQTeqt}qUi3(NohH0Pj$#LhUEvQ_lp(HwrGE-TQ;``7(BI4yfeT^&?%HS_+P4bC*w{EQ7n~R9Yg2LE_3}>DJH*nxx#T4zQ{1S(#x+bs+aB!*fh>j-%WB;4iEFcL)P!;P{s+ou9Qr%ds}=W!eh7L<S(od>DsCYg2wdPK+o(|XF{&Xhq`()?YTJ`lhQ6x#3v)?9x6?%5!u-M1H4w~C9GTDTC@<+m$qA0XOpq4ss$ig^p(bu(&@HXu(UA@eO9<8n!UBfg<v_(SCbn+av&}<P4il@O-W%%y8f|diN5=NZ7#yyoPjty7;<~=#*S2n)yTkqnUQ-xOn34@cVndS5Cw{`(5VZ+Vx1u2G;kyuFOd%KP23)&1>${WfzzbOgA=fsmd`L8iH-6A@f#N}x{5pn4-3=#Cey5#LN%OSs`foH$+UEAw#!I7Hm|9k*7X+5C^>j|lQ!(P6(dJf>M`3O6%(tcE!SP>XO`)=B5V`f%7CX1M$heBm3s?{^A_aJU+Jk}VsWV!4`tcleD_fz<eID7GeaQ}x@ihlLiHjwpinhH<mhfFCb`Zk8)Qnr_nm;(bOZwT_Kx^BdGEW6vmoC+);1@g<MYDw_+h<HXNOyyglysw7WDBaI>LLvlwiv4Q^UXk{1})b6Qp9)gek(&ffb=jJerb9Le=v~6uM!B@pNq{r<EPNFW9tAyF}%Q3-=JYSY*R`>s+m;wjjU2abjyIlnc^ufxniiSg0#E`cF{QtpjIw}Y^0_J`?g`Sv4`dkQ9|+V1W2eHs%b6@jMBG6_taIV$Qx5HSKW|H@p+Y3AAa7J#nq~+Y&zLfDW5_Y`GN23Pv&U{x$qJO#GiHrJR5`f;akV8GKeDWzBn^AB?t*vvF{L01Hq|c_=BHgcrDL_G&8*7Sp>pjOmQWo?bKb>X-(T&EBQEsMsX4w+vtg!FgFoR_(V-%xu8>ZEBT0x87wGO=~nU)8&@}Ul3pPcww73T0->NtP-Vj@h!R&VbrlsQ{yL+8OFtB_l85@5W1A~+y!HMKZ=E*}o32%BKqLq7*g;;@$ZhL)Jb4dP$@(m=2*ThYTnR2R0erHgnQU-3koreP@FObp37DU<4Sf*gcb<X6#iy4g=ky7dx0`Y;J^}Mae0~L<fT{FFm$zwtfqzd@T4n1agq++ur|*>b-g$Gp2`5|S;rhPGegiU~=K`H2fwvg>c9srX{c~fruqmLTs8~03SZUTIA<eO0aeh`>K6#+25lZCZ_xZe9&zQ{NNT;;%#c_W;D5RYwq7`eemavAjjytVHb+o;ml`0H$2uK{VXoUAi+*!tpLE51vnIdWz>ab_W+NT1T&Nfvd0Zosoa_r)nR@*X82sK2Db5>>&dKiWW^P%x+2Ruigq$Tb(7jzP<(M#kWUKpwLvqubq0KT;di-l!oLD^+vvVcMW<u0M>H5#rLiF@oSr*#v>>*`Daon@Ej`th-^URz78EnSHr;|HWc@+VYmpPITP0nil&j@Fc3U*)1|-yGZ8=Ev>7OQNOwE>mrQzd)@zs|Sc)lgq$c@J&z3BM}0f9oZ?AOJ%S~b#xoIb!_Z`p)oh5LV~)Q@Ng|bm1J{y<`8=2{F;s&BL3WAdFKqU^&8%H6Mitw<$^REA|Jf%FxA~l<un`fM7L!P`=k{wKnR7rLU0aC3E|__JAnwG=+c=I?gkQqAxlM~yEtG(oUM)j4Pq#w^czbSowrfrx3!SF+zq9rNaN0ao1qlky*d|Mq&WVA8|FFK3^g2;q)A>~@yRj#oE4@=f-+G&ns{<6f7h9}p(ORrbZ@I_@ql*|bCIWj75Rpvr320CJ5OZY@jFl0D8BauO>17_J$kHg01L15I=_I{{pS<XBx>%~$nH#MX)drxrL=Ren$7=%u1@_S?oN@J0At@e7&Hc*yL@QJ8yGys3n1#+9ocvdR2Um6K6D+c(OP4e&gzR3<lqXf$nhxGugpICo>|VWv$fl|vx2Qp$V{61T01-r4vAL<TE9cI5LbX0X(o@sIN-t7Iu#QZIo1^|M#oIH6as?kb8b|xp6>iAjJ&iKXxG*8>bUl)4s~69^x1C`e6{ZtCyEXC`@kZYp8}Z~e%LyGU#zvurp@&=vKLsllmR*@ZC4xz!12M(^P^i^wkvV2tvnl^H+JTMBiZXr9LT0_7_=B6%dv4hy1Wpqu~X$!9~;*OwZqv6_QB;<WS3I3-~oa>7y<D=X1j{!<LF>A8C%CTNUfua=8k@hyE)%oLJ+BkEb4_i-;E4xE?lA6Rin2k%#+wyMMleVmQp0@>BCyPg8{7=vk<m!%dkPb)7ZVI_z^t(HlSu6AwgEALD;>WYlNRH=-gbD+Xt9j;9DM(FEEXyM(a+r`L(!ushsw)=9;Ub$mONY?nT$K_4UF(LT0)n#whR4t=jF4kvNvU<5V_oXY%?zq$tIv?i|Ke?rkJGk9PLH>#-p4XosUM3vKEGGk^NDU?-eV@5GKRka)`|uA5@Q6kV{8$s2QcY-CEInR(S490cCFE^=|Z9Fo0N#j{IZxor2{@F|OyMFDYwygS`v#)W8xNO<1fbFQxnmp<o;1&oSC7!ZJa+mtoP0LF+gWJ!bR7s4f3-OJ#Zi{h$_ZEf`_*CsVc(mbt}ctxI7={1>o*8-jze0gqs2A0Zm4SRkO2!I$LKT#S05X@&##z+&h;Tdqkzu;MJ@Dj2}gkfY9=N(_0b=fIiL?yOj;D{pva(O5F7<+DVbQkmy1ITzwI?oLZ3)irAc)&pRYL16P7u*$KVa?JSXSdf}Z~b3BC2{i',
    'part3(gun).js': 'c-oy=dvn`H4*%bu0%qDC8A~)}Cr&Eb?l`gfxYTXNcA8#YPi94~B*qlUl1sf(efI;f%a`rsI+vMP`v9<50Q&=Wx&IW-a+wG?JcmBKJ-fVyL$C`arV<XFA%uCf5aU=vAo9Z90f6@+zJoFYm4cvA5J?DGE{g(2V5d1Kk-_V;OUH%x`&Td(1yhW3aVL9lwto(Vk}~hXRVD%nGo0i(7oP6#*po5|RFo!QJMd}8Dhr9^c@!wi--#w*?=GVxOqcEtVlExXr7H8p-wD#BP(WjF0xb$$1P7?)UiIKz)h<;OS4>~wpj|j{atdJ@lyjLV_pegs>nj<{K&3fO`a8^)iCh(KRu(h+5XW}*pF$u1fm%v&2Q!&V-N$`s*=U6iKaYOF6`r}ze5n8J@53xzLYyX3wkrr^4Rf(f4CCmR>(S+h^PjG+nfJNhWenmJ?Xpfwn3qUBmgJ17R1j4HF3x`c@csL9<UTm)aqn{U8}?qJ2VTD({fy1QQ4d~Sp1m0n5w_1S&wjw>A=>PEG`b`T_glZ-$;F3PXRqJj=nMCGkNfZ561jVXme54Jl@mzh5-vn$J1woF5c;REh~(1Hl4_qIO@=TLae<DC!XbD)Sn=Nt|6PkE{}!44LDz5te`S7V+N(&J<}9Ll%Yv=H6QeQe$ik&~5#vUqCjGR0!fF;X^h5|n3UV?*?-%y8OdR)Pfz%1=5hb8z5|%S5<3dZL141jDH)beEd>u?dE`^e#SW?fn3bl@<h2eu_u97SDI>qfI3R$cts1xntQ<fGHor0kl7inB7>Bn-ShMu2C(;5AaQ>D`R@X-6(CmDSaN7G~&ux0!SO6(WWMh*|WY^A$P$(%1dPcz_7@sJEXILKD;68}H(Ja22k9v*S6M;U(7s|6ws>;X!GJv9BoF2qFk(N3ZtC52RdrgEH0CnkS+^jUIEhV(7PS;W>X3*%4C4i0hMO097ku3eRu!3??@ic+Q8LeI${xk!phn$L&aiqZPN+kKp=Rb+aVW?I)5pVt*>x{7KGZy##XQTpJ3l=gS(7??>Bx+2SD626{AacHCSF$C_R9e@s?*%!hmj20L?Fmv%lVZ@k#v1lZSMN#~sG0>Vtp~TUzZ0iYXXE~kKXSjB?Sn$6W3tEezEE?#nHBMLX#q|PQZ|m5EnS5r_#I}|)4$`^2NJBhIRu39e%zKa^RiRCCMdx+SRJhi>)%*KzxViPaBrf`WB!XGXvI)x30yT6exT7sA<Ui1+qX+SE)(c`Oa)PsSq^-e3r;;dnjVZ7mBcVIBh)JYy)@Ie(4qoP%A~jH6|9CkXxj*D-$$&{St_VZJL%ZXaTV^48=0adDT)j_oG^)x=+4AGKBk)zaI<y@ZWBB_#o&P%ih+t-9B9Ly7cI;xpxWZ_)8?N6t;UOc-B@88-S6OTyQC-d4xmel7#$AydcY``}T8@hEqa;$2QYkv7fa4SJ9OfT1yD0F$Nq1hxD$3&Z750SAuN6TBe5ASEx5w^0N?bafV_Mf;IjF?}JcXhMeLcB0Jwv;xX*V@3%V*2xsS+%Hje7BJ-u~p*=>JA0iCpV6Hlf;N?~fki{S-a@FC0trrN~2w3h4iVB6an_k};ebx6d)>kl#hy=ZQWntysMgH!pAD>rVK_GMTE`ZR1uPN3M4mXN9s!M%(3xLUbmO<hxd^IWR;9Jd_s_!yVKAz{Nk$=#RGwf<ye*5;A=}5T_i4v;xz<b9KU?c$uP6F!p*n<{f<kmlTuCGvyIun@^nA#f^8{gXs{aoZ!XH;Ffc|xH-5rX<pnMVpG+#s-9M@c~c2+&dqhw*CU9|3pr%HDE)6+hY)MoT%99FluYe~c8NL2L{6ug;cbCG)LC&`t*E`x?G3e24c)^A^$R+}9=CM*_GsT7P|)&!`cMG~&J#cy9Cb8`{u~v`&E-5@NL$0U(}|{<os5Y`&8(1>iVzZ7U3U`Y@&P{8Gox_Yn%%;-ZKE`+Or$NuhnmdP6xr|(@bBE!1sRTHGN&Xgl0dpiy8PnyDQ+Iydx9I61!9<#oeXJ?(i~SLlo}%qg>f0jJs6WSn*y36olyK?W-!5EHoI^+hzPwFx~j|Dd#{!bE9981vsBp&jF&#@LwLBrc;WWO@oTvu9HUC)DOL<a%xJqnA0XAXeOzd&V*r&-r?G7N<jT!ru|`LcqPt`Rt#?~jBGkS!@qrN<+Mj^RWAcwht9G64SM02m-s*y(q2+-}HW`jwt?Tedef@A<BF6k04f&+823y=}or3S=x|4oo74TTGBRImz36>gf<a%T|wOMq+Wf6MFoI7qC9cTw8Mmwq9n0$A)yG4SJMyVnZS+_W8xdMxkw$%;Jr_0X;Khi%Eg`$c=isXg4m{4-I2{v1iw995EiYCGMnz}I57=w=XATWj@Ey1bJAjX{o-O*r1ph{haGI8^aJ391v;5iS>^z0FL^cgupvx%D*x4v0v>Mo)pqGy7Wil)(<<goXy$nW2L1B@%wAY1ht%s7Q3&!h2nRNsSdzdkapAa5N{tO2C16Wsy}x_fr6oZeB%Hv+XtbSsHyYiGjz6kd9s^WfNZj}fWYEiL5&1w4psvjOSe>A)VR>D=mW<sQ;VMjBoju|_i1aPL0ayhJ52|4W(KFEBNF?lZiwTZLGvG*vT;Mg~+D)zzFwrNIEjg;+5mH}kZFR_;QyXJsj2k}=<5Xsal|wDq5~%=s-yuCf>pYq)DY1ek4Yn+D&;aT?so(8e8YdXSUUsv4tWonDxt9P=NfrGj*VmciJpu&RI?%{PnGZL2C;$)bAc!JAtyUeSmtt*}zMa+w5CB?*MG@6l29WGJd47{xbF2tZ{Z*fbvL0w5xUZ!Li%dwX41QgO~CH_>fl*Ri|y;FR83jwq_IJK(YzjZb_kN=n&IJ;91gK}?(Tj4U>GS04Wzpv!_yYjQ)w8=l+@oKE^885BqX3J8gZ;wV6d@PN|O3Iijgf*a?swP}Uc0q!%$!MxfV7|U>(V@3?+DGX%)TfRYcW4ZV%S4e>2K#Bys(h9>aB*8wALcvBaUk`4LY%Gu^vhAJVAP?z?s<US+8ahdo5zP)2){>nfVo^m2-g?6es=v^V6GD##V`;9NgH}0?Nve)5YF9wiuC+dv^Ne=het*)H;C-rgHO4WopA`Q6?&2+sOQpEls>R?^ZIQdXq=2hmQ89e#xk{%AdckwO=Z-E`(QGz1j={rIpr8JR`Z>@+Lr=)xikR8XTEa2(TO#_Eh|`B6klS;QNRZv1I9*v4vyOmhny?h7#-J#%xgo}do-wbHB&5drdVkLUBk%B8BkhrgL8uD)>I6|2Z<Xfdv{yZ-I+~QyC$3MYK|hv0?J#2K9wGApQMIuIAx1($f6hQ|bSKqO8j&$4QTHI(Fx{r23)12dx+W}1^9o9n74g%p@36LAhI!wZ?I{7w;q!(!j^<oU3;qny*VlD@4XXB(@p0%QWsk_6>T1-?54!V@6zWv}NZ0J&=PFt6k=ttxrPx|DO<kn$zN?KW&d7Y>I)&$+u0zfJOFb+)F(p}i<$UMn2WY{S!}m_p+c@U(Y5HVeeaAEd6jNK1xjHwOC`n}g<Mjo-qg%)0QwtG`9fj9tT)Z26=&M6I8GA^&KR$)K`Tp!Uj26I8!6$!OK^mv|@X5DAycj=gz1|KEvelm!3pW5$Tr)s?2bTHBQa$`*dbIE)TBG)WSrV5zwfuIeJ;}wrx2_gAnp*~6=r0i%*AHvlJ9^crViQxo-RFYB9It<J+p0<mz6!K!ibWG5izY%AomemlfuTin5Vmo>+ovvB{7&<mi49L|>IsszNAW9?X&6l=HV^eoWo*c{b#dEym0D2w<?(IL@p-!Qs<f!WwW(5@JKN)zw03@KY7YHL!1CLd@osU<MQZ!<;#6$+qvg7Z7G8{F<*oT<R}a=mOG0+pDb&=5%t)pmzx7UC9SeGd=6C7tCk;(LYhCrt)lJ{_d$7wZ`0b)Oz(2Y86$`yQ3T5Zs7JT7xBIvs5oSzLJqHOggtNMo3V=UWy1ZOKs9n_7N`Dqes=7XM&M~nt~wWzL*s#IwniCDijBMwC>mS}Fgu+cj=J*f@h{=>hiVD9_v(QmDE^bvE=pA09J`&@WS6*Ik8;%tG1`5n(|_GyY0Ub>_g1^p=&u!_y`Zj#f-HxgT*v6lkN8>HYbv@Xe^T7<<!1&eNduC0PfOhuHmaL2WF;L(4>&umD4JU+e~ho__Cefn{A@4fDE`%1U(e^2JQvliXCp)((uH80gjX1v}&ue0LAT>v=@@-o58e45b}WI+Pi12eg<t~wNq^d+{K;q8iM<{*=_oX%XrT=S)YE{6XFx!-Ws',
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
