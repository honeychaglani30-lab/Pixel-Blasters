# ARENA 3D (gun) - the whole game in ONE file.  Run:  python "pixel_blaster(gun).py"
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

Run:  python "pixel_blaster(gun).py"        (the PORT environment variable is used on Render)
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
ARENA = 110.0            # arena goes from -60 to +60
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
CAR_COUNT = 14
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


MAP_NAMES = ("classic", "downtown", "factory", "suburb")


def make_map(name, rng):
    """Returns the cover for a map. New maps are laid out on a 24 m grid with wide streets."""
    if name == "classic":
        return make_obstacles(rng)
    out = []
    def add(x, z, w, d, h, m, y0=0.0):
        out.append(dict(x=r2(x), z=r2(z), w=w, d=d, h=h, m=m, y0=y0))

    def house(x, z, wall):  # walk-in house: doors front and back
        for s in (-1, 1):
            add(x + s * 5, z, 0.4, 9.0, 3.2, wall)
            for t in (-1, 1):
                add(x + t * 3.25, z + s * 4.5, 3.5, 0.4, 3.2, wall)
        add(x, z, 10.6, 9.6, 3.5, "roof", 3.2)
        add(x - 3.2, z - 2.2, 3.0, 3.5, 1.0, "f-bed")
        add(x + 4.0, z - 1.2, 1.2, 2.9, 1.3, "f-sofa")
        add(x + 2.8, z + 1.8, 1.9, 1.0, 0.8, "f-table")
        add(x + 4.1, z + 3.6, 1.1, 0.8, 2.3, "f-fridge")
        add(x - 4.3, z + 2.8, 0.7, 1.3, 2.2, "f-shelf")

    def hill(x, z):  # steps low enough to walk up
        for i in range(6):
            size = 14.0 - i * 2.0
            add(x, z, size, size, round(0.32 * (i + 1), 2), "hill")

    pts = (-80, -48, -16, 16, 48, 80)
    for i, x in enumerate(pts):
        for k, z in enumerate(pts):
            n = i * 5 + k
            if (i, k) in ((0, 0), (5, 5), (0, 5), (5, 0), (2, 3)):
                hill(x, z)
            elif name == "suburb" or n % 3 == 0 or (name == "downtown" and not (1 < i < 4 and 1 < k < 4)):
                house(x, z, ("wall-a", "wall-b", "wall-c")[n % 3])
            elif name == "downtown":
                if 1 < i < 4 and 1 < k < 4:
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
    def __init__(self, rid, mode="dm", fmt="", autostart=True, map_name="classic"):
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

    def free_point(self, margin=1.5):
        for _ in range(50):
            x = random.uniform(-ARENA + 4, ARENA - 4)
            z = random.uniform(-ARENA + 4, ARENA - 4)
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
        if not v.alive or (self.friend(v, killer) and v is not killer):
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
                if f.alive and f.hp < 100 and f.y < 1.5 and abs(f.x - fd["x"]) < 1.6 and abs(f.z - fd["z"]) < 1.6:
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
    want = m.get("map") if m.get("map") in MAP_NAMES else "classic"
    # a mode keeps one server until it is full; then a second server for the same mode is opened
    cands = [r for r in ROOMS.values() if r.mode == mode and r.fmt == fmt and r.humans() < r.cap and r.map == want]
    if cands:
        room = max(cands, key=lambda r: r.humans())
    else:
        if len(ROOMS) >= MAX_ROOMS:
            return None
        room = Room(_next_room[0], mode, fmt, map_name=want)
        _next_room[0] += 1
    ROOMS[(mode, fmt, room.id)] = room
    return room.join(ws, name, wallet)


# ---- game page, scripts and 3D models, packed (do not edit) ----
from data1 import FILES as F1
from data2 import FILES as F2
from data3 import FILES as F3
from data4 import FILES as F4
FILES = {**F1, **F2, **F3, **F4}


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
