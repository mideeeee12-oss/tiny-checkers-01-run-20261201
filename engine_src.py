# Tiny Checkers engine (readable source; main.py is this file packed with
# the kit's own compressor). Design: the board lives in module-level state
# mutated by make()/unmake(); gen() enumerates legal moves including forced
# capture chains; ev() scores a position statically; search() is an
# alpha-beta search with a transposition table and capture-first move
# ordering, run from root() under a fixed node budget so that play is fully
# deterministic (no wall-clock decisions). choose() is the harness entry
# point: it parses the position the environment sends and returns a move.
import json, os, sys, time, urllib.request

# ---- tables ----
DR = (1, 1, -1, -1); DF = (-1, 1, -1, 1)
STEP = [-1]*128; JUMP = [-1]*128
for _sq in range(32):
    _r = _sq >> 2; _f = (_sq & 3)*2 + (_r & 1)
    for _d in range(4):
        _r1 = _r + DR[_d]; _f1 = _f + DF[_d]
        if 0 <= _r1 < 8 and 0 <= _f1 < 8: STEP[_sq*4+_d] = _r1*4 + (_f1 >> 1)
        _r2 = _r1 + DR[_d]; _f2 = _f1 + DF[_d]
        if 0 <= _r2 < 8 and 0 <= _f2 < 8: JUMP[_sq*4+_d] = _r2*4 + (_f2 >> 1)
# PST: man advance + centre + edge + back-rank; king centralisation
_adv = [0, 0, 2, 4, 7, 11, 16, 0]
MPST = [0]*32; KPST = [0]*32
for _sq in range(32):
    _r = _sq >> 2; _f = (_sq & 3)*2 + (_r & 1)
    _m = _adv[_r]
    if 2 <= _r <= 5 and 2 <= _f <= 5: _m += 3
    if _f == 0 or _f == 7: _m -= 1
    if _r == 0: _m += 8 if _f in (2, 6) else (4 if _f == 4 else 0)
    MPST[_sq] = _m
    _c = min(_f, 7-_f) + min(_r, 7-_r)
    KPST[_sq] = 3*_c - 6
MPST = tuple(MPST); KPST = tuple(KPST)

MATE = 100000
B = W = K = 0; S = 0; Q = 0
ST = []
MV = [[] for _ in range(200)]
CP = [[] for _ in range(200)]
TT = {}
KILL = {}
HIST = [0]*1024
ND = [0]
TOT = [0]
CAP = [12000]
class Abort(Exception): pass

def parse(pos):
    global B, W, K, S, Q
    B = W = K = 0
    f = pos.split()
    for i, ch in enumerate(f[0]):
        if ch == 'b': B |= 1 << i
        elif ch == 'B': B |= 1 << i; K |= 1 << i
        elif ch == 'w': W |= 1 << i
        elif ch == 'W': W |= 1 << i; K |= 1 << i
    S = 0 if f[1] == 'b' else 1
    Q = int(f[2])

def _add(ply, m, taken):
    mv = MV[ply]; cp = CP[ply]
    for i in range(len(mv)-1, -1, -1):
        if (mv[i] & 31) != (m & 31): break
        if mv[i] == m and cp[i] == taken: return
    mv.append(m); cp.append(taken)

def _jumps(start, sq, king, first, last, occ, them, taken, crown, ply):
    anyf = False
    for d in range(first, last+1):
        land = JUMP[sq*4+d]
        if land < 0 or (occ >> land) & 1: continue
        mid = STEP[sq*4+d]
        if not (them >> mid) & 1: continue
        anyf = True
        t = taken | (1 << mid)
        if not king and (crown >> land) & 1:
            _add(ply, start | land << 5 | 1 << 10, t)
        else:
            _jumps(start, land, king, first, last, occ & ~(1 << mid), them & ~(1 << mid), t, crown, ply)
    if not anyf and taken:
        _add(ply, start | sq << 5, taken)

def gen(ply):
    mv = MV[ply]; cp = CP[ply]
    del mv[:]; del cp[:]
    us = B if S == 0 else W; them = W if S == 0 else B
    occ = B | W
    crown = 0xF0000000 if S == 0 else 0xF
    first = 0 if S == 0 else 2
    m = us
    while m:
        lb = m & -m; sq = lb.bit_length()-1; m ^= lb
        king = (K >> sq) & 1
        _jumps(sq, sq, king, 0 if king else first, 3 if king else first+1, occ ^ lb, them, 0, crown, ply)
    if mv: return len(mv)
    m = us
    while m:
        lb = m & -m; sq = lb.bit_length()-1; m ^= lb
        king = (K >> sq) & 1
        for d in range(0 if king else first, (3 if king else first+1)+1):
            to = STEP[sq*4+d]
            if to >= 0 and not (occ >> to) & 1:
                mv.append(sq | to << 5 | ((0 if king else (crown >> to) & 1) << 10)); cp.append(0)
    return len(mv)

def make(m, taken):
    global B, W, K, S, Q
    ST.append((B, W, K, S, Q))
    frm = m & 31; to = (m >> 5) & 31
    bit = (1 << frm) | (1 << to)
    if S == 0:
        B ^= bit
        if taken: W &= ~taken; K &= ~taken
        if (m >> 10) & 1: K |= 1 << to
        elif (K >> frm) & 1: K ^= bit
    else:
        W ^= bit
        if taken: B &= ~taken; K &= ~taken
        if (m >> 10) & 1: K |= 1 << to
        elif (K >> frm) & 1: K ^= bit
    Q = 0 if taken else Q+1
    S ^= 1

def unmake():
    global B, W, K, S, Q
    B, W, K, S, Q = ST.pop()

# Static evaluation of the current board, from the side to move's point of
# view: material (men and kings) plus positional terms for advancement,
# central control and back-rank safety. Kept cheap on purpose, since it is
# called at every leaf of the search.
def ev():
    mat = 0; pos = 0
    m = B
    while m:
        lb = m & -m; sq = lb.bit_length()-1; m ^= lb
        if (K >> sq) & 1: mat += 130; pos += KPST[sq]
        else: mat += 130; pos += MPST[sq]
    m = W
    while m:
        lb = m & -m; sq = lb.bit_length()-1; m ^= lb
        s2 = 31-sq
        if (K >> sq) & 1: mat -= 130; pos -= KPST[s2]
        else: mat -= 130; pos -= MPST[s2]
    pc = (B | W).bit_count()
    sc = mat + pos + mat*(24-pc)//96
    return sc if S == 0 else -sc

def order(ply, n, ttm, ttc):
    mv = MV[ply]; cp = CP[ply]
    def key(i):
        m = mv[i]
        if m == ttm and cp[i] == ttc: return 1 << 30
        c = cp[i]
        if c:
            v = 0
            cc = c
            while cc:
                lb = cc & -cc; s2 = lb.bit_length()-1; cc ^= lb
                v += 130 if (K >> s2) & 1 else 100
            return (1 << 24) + v + (((m >> 10) & 1) << 8)
        if (m >> 10) & 1: return 1 << 22
        if m in KILL.get(ply, ()): return 1 << 21
        h = HIST[m & 1023]
        return h if h < (1 << 21) else (1 << 21) - 1
    idx = sorted(range(n), key=key, reverse=True)
    MV[ply] = [mv[i] for i in idx]; CP[ply] = [cp[i] for i in idx]

def search(d, a, b, ply):
    ND[0] += 1
    if ND[0] & 1023 == 0 and ND[0] > CAP[0]: raise Abort
    if Q >= 40: return 0
    n = gen(ply)
    if n == 0: return -MATE + ply
    cap = CP[ply][0] != 0
    if ply >= 128 or (d <= 0 and not cap): return ev()
    key = (B, W, K, S, Q)
    ent = TT.get(key)
    ttm = 0; ttc = 0
    if ent:
        ttm, ttc = ent[3], ent[4]
        if ent[0] >= d:
            s = ent[2]
            if s > MATE-200: s -= ply
            elif s < -MATE+200: s += ply
            if ent[1] == 0: return s
            if ent[1] == 1: a = max(a, s)
            else: b = min(b, s)
            if a >= b: return s
    order(ply, n, ttm, ttc)
    best = -MATE-1; bm = 0; bc = 0; fl = 2
    mv = MV[ply]; cp = CP[ply]
    for i in range(n):
        m = mv[i]; c = cp[i]
        make(m, c)
        if i == 0:
            v = -search(d-1, -b, -a, ply+1)
        else:
            dd = d-1
            if d >= 3 and i > 3 and not c and not ((m >> 10) & 1): dd -= 1
            v = -search(dd, -a-1, -a, ply+1)
            if v > a and dd < d-1: v = -search(d-1, -a-1, -a, ply+1)
            if v > a and v < b: v = -search(d-1, -b, -a, ply+1)
        unmake()
        if v > best: best = v; bm = m; bc = c
        if v > a: a = v; fl = 0
        if a >= b:
            fl = 1
            if not c:
                k = KILL.setdefault(ply, [])
                if m not in k: KILL[ply] = [m]+k[:1]
                HIST[m & 1023] += d*d
            break
    s = best
    if s > MATE-200: s += ply
    elif s < -MATE+200: s -= ply
    TT[key] = (d, fl, s, bm, bc)
    if len(TT) > 400000: TT.clear()
    return best

def root():
    ND[0] = 0
    base = len(ST)
    CAP[0] = 20000 if TOT[0] < 12000000 else 12000 if TOT[0] < 16000000 else 8000
    n = gen(0)
    if n == 1: return MV[0][0], CP[0][0], 0
    bm = MV[0][0]; bc = CP[0][0]; depth = 0
    for d in range(1, 40):
        try:
            a = -MATE-1; cur = None; cc = 0
            order(0, n, bm, bc)
            mv = MV[0]; cp = CP[0]
            for i in range(n):
                m = mv[i]; c = cp[i]
                make(m, c)
                if i == 0:
                    v = -search(d-1, -MATE-1, -a, 1)
                else:
                    v = -search(d-1, -a-1, -a, 1)
                    if v > a: v = -search(d-1, -MATE-1, -a, 1)
                unmake()
                if v > a: a = v; cur = m; cc = c
            bm = cur; bc = cc; depth = d
        except Abort:
            while len(ST) > base: unmake()
            break
        if ND[0] > CAP[0]: break
    TOT[0] += ND[0]
    return bm, bc, depth

def sqname(sq):
    r = sq >> 2; f = (sq & 3)*2 + (r & 1)
    return "abcdefgh"[f] + str(r+1)

def sqof(name):
    f = ord(name[0])-97; r = ord(name[1])-49
    return r*4 + (f >> 1)

def text_of(frm, to, taken, legal):
    # find the env text matching (frm, to, taken) by simulating each legal text
    for t in legal:
        sqs = [sqof(t[i:i+2]) for i in range(0, len(t), 2)]
        if sqs[0] != frm or sqs[-1] != to: continue
        tk = 0
        for j in range(len(sqs)-1):
            r1 = sqs[j] >> 2; f1 = (sqs[j] & 3)*2 + (r1 & 1)
            r2 = sqs[j+1] >> 2; f2 = (sqs[j+1] & 3)*2 + (r2 & 1)
            if abs(r2-r1) == 2:
                tk |= 1 << ((r1+r2)//2*4 + ((f1+f2)//2 >> 1))
        if tk == taken: return t
    return legal[0] if legal else None

def choose(position, legal):
    parse(position)
    m, c, d = root()
    return text_of(m & 31, (m >> 5) & 31, c, legal), d, ND[0]


def post(p, b):
    q = urllib.request.Request(E + p, data=json.dumps(b).encode(), headers={"content-type": "application/json"})
    try:
        with urllib.request.urlopen(q) as x: return json.load(x), None
    except urllib.error.HTTPError as e:
        return None, e.code

E = os.environ.get("MAKEFUN_ENV_URL") or sys.exit("MAKEFUN_ENV_URL is not set")
FB = [0]
while True:
    g, err = post("/game", {})
    if g is None: sys.exit(f"/game: HTTP {err}")
    if g["status"] == "done": break
    while g["status"] == "your_move":
        mv, d, nd = choose(g["position"], g["legal_moves"])
        g2, err = post("/move", {"game": g["game"], "move": mv})
        if g2 is None:
            FB[0] += 1
            g2, err = post("/move", {"game": g["game"], "move": g["legal_moves"][0]})
            if g2 is None: sys.exit(f"/move: HTTP {err}")
        g = g2
    print(f"game {g['game']}: {g['outcome']} by {g['reason']} clock_left={g.get('clock_left_ms')} tot_nodes={TOT[0]}", file=sys.stderr)
print(f"done: {g.get('wins')} won, {g.get('draws')} drawn, {g.get('losses')} lost, fallbacks={FB[0]}", file=sys.stderr)
