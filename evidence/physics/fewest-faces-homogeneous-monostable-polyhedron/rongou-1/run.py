"""Homogeneous monostable polyhedra. See README.md for proofs.

Adapted from PR #287308, commit 226a54c50e389d6e18e93dc790a9f2e14a65a8b4,
in lefttosolve2/open-math-agents under Apache-2.0. This revision keeps the
unrestricted lower verification and changes the Reshetov check. It
adds thirteen-label crossing profiles, a separate last test of their
unresolved boxes, coupled_routes, and a 257-face quarter-turn witness.
Uses shared face clipping and omits unrelated checks and timings.

Earlier adaptation notice from PR #287308 follows.

The twelve-label verification, including numerical choices, is adapted from
Gavin Lewis, PR #273321, commit 830c0d1f52b862ca7a6e2f8fbe07cece83f9a9d5
in open-math-agents, under Apache-2.0. Changes here specialize arithmetic and
caches, use shared exclusions on twelve and thirteen labels, retain only the
necessary numerical records, extend record 20 for additional siblings
and replace the fourteen-face check. New computations are described separately.
"""

# Adapted from Gavin Lewis, PR 273321 at 830c0d1f, Apache-2.0.
# Modified for lower exclusions only, capping decompression memory.
from functools import lru_cache, cache
from math import acos, cos, isqrt
import base64, lzma
from fractions import Fraction

S = 2**24
P = 4096

@cache
def point(i):
  # Half-angle parametrization of the upper semicircle.
  a = i if i <= P else 2*P-i
  return ((P*P-a*a)*(1 if i <= P else-1),2*P*a, P*P+a*a)

@cache
def cheb(k):
  # T and derivative as tuples of polynomial coefficients.
  f, g = [1], [0,1]
  for i in range(1, k):
    f, g = (
      g,
      [-f[0]]+[2*g[j-1]-(f[j] if j < len(f) else 0) for j in range(1, len(g)+1)],
    )
  return g, [j*y for j, y in enumerate(g) if j > 0]

@cache
def line(k, j):
  if k == 1:
    return (0, S)
  w = Fraction(j,1024)
  f, g = cheb(k)
  # cos(pi/k) < w <= 1, checked using the signs of derivative polynomials.
  if not (
    2 <= k <= 10
    and w <= 1
    and all(sum(v*w**i for i, v in enumerate(cheb(h)[1])) > 0 for h in range(2, k+1))
  ):
    raise ArithmeticError("invalid tangency")
  a = sum(v*w**i for i, v in enumerate(f))
  b = sum(v*w**i for i, v in enumerate(g))
  y = k*w**(k-1)/b
  x = w**k-a*y
  return int(x*S)+2, int(y*S)

def tangent(k, f, r):
  if k == 1:
    return 0, S
  if f < -r: f = -r
  if f > r: f = r
  index = int(1024*cos(acos(f/r)/k)+0.5)
  minimum = (0,0,1,513,725,829,887,923,947,963,974)[k]
  return line(k,minimum if index < minimum else index)

def low(L, z, x):
  (a, b, c), (d, e, f) = L
  if L[0] != L[1] and z*b >= x*a and z*e <= x*d:
    return-isqrt(z*z+x*x)-1
  first = (z*a+x*b)//c
  second = (z*d+x*e)//f
  return first if first < second else second

def high(L, z, x):
  (a,b,c),(d,e,f) = L
  if L[0] != L[1] and z*b <= x*a and z*e >= x*d:
    return isqrt(z*z+x*x)+1
  first = (-z*a-x*b)//c
  second = (-z*d-x*e)//f
  return-first if first < second else-second

class Arm:
  def __init__(self, angles, q, n, mult=1, extra=0):
    self.mult = mult
    self.extra = extra
    self.t, self.d = angles
    self.q = q
    self.n = n
    self.delta = (point(0), self.d[1])
    self.co = high(self.t, S,0)+high(self.d, S,0)
    self.cm = low(self.d, S,0)
    self.dm = high(self.d, S,0)

  @lru_cache(maxsize=130000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    low1 = (z+low(self.delta, f, -isqrt(r*r-f*f)-1))//2
    low2 = 0
    if f > 0:
      lo = min((c*S//u+self.cm)*((c*z+s*a)//u) for c, s, u in self.t)
      low2 = max(0, lo//(2*S))
    if not full:
      return low1, low2
    hi1 = (z+high(self.delta, g, isqrt(r*r-g*g)+1)+1)//2

    def top(k):
      if k == 1 and g <= 0:
        return 0
      A, B = tangent(k, (f+g)//2, r)
      # S r T_k((v.b)/r) <= A r + B (v.b).
      # AM-GM, with a freely chosen multiplier beta > 0.
      v = max(0, A*r+B*g)
      u = self.co*v//(2*S*S)+1
      beta = max(1, v*S//max(1, self.co))
      l = max(0, high(self.t, z*B+beta, b*B)+beta*self.dm//S+1+A*r)
      return min(u, l*l//(8*beta*S)+1)

    U = top(self.n-1)
    V = top(self.n-2) if self.n >= 3 else-r
    if self.mult == 0:
      W = top(self.n-3) if self.n > 3 else-r
    elif self.mult == 1:
      W = V
    elif self.mult == 2:
      W = V
      V = U
    else:
      V = W = U
    return low1, low2, hi1, U, V, W

@cache
def free_suffix(n, z, r):
  if n < 1:
    return-r
  A, B = tangent(n+1, z, r)
  return (A*r+B*z)//S+1

@cache
def rays(n, tilt, d):
  # positive and negative coordinate heights h=±H.
  out = []
  for i in range(-n, n+1):
    H = (n-abs(i))*S
    x = S*i
    z = H-tilt*i*(S//16)
    y = z*d//16
    out.append((z, x, y, isqrt(x*x+y*y+z*z)+1, H))
  return tuple(out)

@lru_cache(maxsize=60000)
def value(u, v, a, b):
  C = u*b
  D = v*a
  den = a*b
  return ((C*(C+D)+D*D)<<96)//(den*den*den)

@cache
def fan_table(n):
  # All determinants of the integer rays in one test fan.
  T = [n-abs(i-n) for i in range(2*n+1)]
  K = [i-n for i in range(len(T))]
  table = [[T[i]*K[j]-K[i]*T[j] for j in range(len(T))] for i in range(len(T))]
  return table, [u*S for u in T]

def improve(H, E, n, base, stop):
  ii = [i for i in range(2*n+1) if E[i] < H[i]]
  if len(ii) <= 1:
    return 0
  start = max(0, ii[0]-1)
  end = min(2*n, ii[-1]+1)
  best = stop

  cross, height = fan_table(n)

  middle = (ii[0]+ii[-1])//2
  for i in (middle, *range(middle-1,ii[0]-1,-1), *range(middle+1,ii[-1]+1)):
    # Only constraints at potentially improved directions matter.
    Y = H.copy()
    for j in ii:
      if i == j:
        continue
      if j > i:
        b = (H[i]*cross[j][i+1]+H[i+1]*cross[i][j]+n-1)//n
      else:
        b = (-H[i]*cross[j][i-1]-H[i-1]*cross[i][j]+n-1)//n
      if b < Y[j]:
        Y[j] = E[j] if b < E[j] else b
    t = 0
    for j in range(start, end):
      if H[j] == Y[j] and H[j+1] == Y[j+1]:
        continue
      val = value(height[j], height[j+1], Y[j], Y[j+1])-base[j]-1
      if val > 0:
        t += val
        if t >= best:
          break
    if t < best:
      if t == 0:
        return 0
      best = t
  return best

@lru_cache(maxsize=8192)
def arm(t, d, q, n, m, e):
  return Arm((t, d), q, n, m, e)

@cache
def double(i):
  c, s, r = point(i)
  return c*c-s*s,2*c*s, r*r

DIR = [(x, y) for x in (0,2, -2,4, -4,8, -8,16, -16,32, -32) for y in (0, -2, -6, -16, -40)]
SECT = [
  (0,0,0,12),
  (1,7,1,12),
  (-1, -7,1,12),
  (0,0,2,12),
  (0,0,1,12),
  (1,4,1,12),
  (-1, -4,1,12),
  (0,3,0,12),
  (0, -3,0,12),
  (0,3,1,12),
  (0, -3,1,12),
  (0,0,3,12),
  (1,2,1,12),
  (-1, -2,1,12),
  (0, -1,3,12),
  (0,1,3,12),
  (0,0,4,20),
  (0, -2,4,20),
  (0,2,4,20),
  (0,0,2,20),
  (0, -2,2,20),
  (0,2,2,20),
  (1,9,1,20),
  (-1, -9,1,20),
]
BOX = ((0,2*P),)*4+((0, P),)

class Third:
  def __init__(self, t, d, q, n, m, e):
    self.t = t
    self.radius = d
    self.q = q
    self.n = n
    self.extra = e
    self.mult = m

  @lru_cache(maxsize=80000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    lo = max(0, f*self.radius[0]//S)
    if not full:
      return 0, lo

    def top(k):
      if k == 1 and g <= 0:
        return 0
      A, B = tangent(k, (f+g)//2, r)
      return self.radius[1]*max(0, A*r+B*g)//(S*S)+1

    U = top(self.n-2)
    V = top(self.n-3)
    W = top(self.n-4) if self.n > 4 else-r
    if self.mult > 0:
      W = V
    if self.mult > 1:
      V = U
    if self.mult > 2:
      W = U
    return 0, lo,0, U, V, W

@lru_cache(maxsize=8192)
def third(t, d, q, n, m, e):
  return Third(t, d, q, n, m, e)

def skip(m, b):
  n, o, p, r, e, shared = m
  if shared:
    raise ArithmeticError("unexpected descriptor")
  return (
    (n == o and p == r and b[0][0] > b[1][1])
    or b[0][0]+b[2][0] >= 2*P
    or b[1][0]+b[3][0] >= 2*P
  )

def children(b, i):
  lo, hi = b[i]
  mid = (lo+hi)//2
  if mid == lo:
    raise ValueError("empty split")
  return [b[:i]+((x, y),)+b[i+1 :] for x, y in ((lo, mid), (mid, hi))]

@cache
def suffix11(n, z, r):
  if n >= 0:
    return free_suffix(n, z, r)
  return max(
    0,
    free_suffix(-1-n, z, r),
    max(z, (3*z+1)//2)+2*(isqrt(r*r-z*z)+1),
  )

def support11(A, B, kind, suffix=suffix11):
  for x, y in kind:
    z = -S
    x *= S//8
    y *= S//8
    r = isqrt(z*z+x*x+y*y)+1
    F = A.bounds(z, x, y, r, True)
    G = B.bounds(z, -x, y, r, True)
    h = sorted(F[2:]+G[2:]+(suffix(A.extra, z, r),)*3)[-8:]
    l = max(S, -F[2], -G[2])
    if 6*(h[7]+h[6])+3*h[5] < 5*l:
      return True
  return False

def test11(A, B, d, n=12, tilt=0, suffix=suffix11):
  H = []
  F = []
  G = []
  prev = None
  u = 0
  p = 0
  for z, x, y, r, h in rays(n, tilt, d):
    P = A.bounds(-z, -x, -y, r, True)
    Q = B.bounds(-z, x, -y, r, True)
    L = (
      (z,)
      + A.bounds(z, x, y, r)
      + B.bounds(z, -x, y, r)
      + (-z//3, P[0]//3, P[1]//3, Q[0]//3, Q[1]//3)
    )
    if prev:
      v = None
      front = back = 0
      for a, b in zip(prev,L):
        if a > 0 and b > 0 and (a > front or b > back):
          w = value(u,h,a,b)+1
          if v is None or w < v:
            v, front, back = w, a, b
      if v is None:
        return False
      p += v
    prev = L
    u = h
    R = max(1, -z, P[2], P[4], Q[2], Q[4], suffix(A.extra, -z, r))
    F.append(max(R, P[3]))
    G.append(max(R, Q[3]))
    H.append(max(F[-1], G[-1]))
  _, height = fan_table(n)
  base = [value(height[i], height[i+1], H[i], H[i+1]) for i in range(2*n)]
  v = sum(base)
  if v > 8*p:
    return True
  if v < 6*p:
    return False
  v += improve(H,F,n,base,8*p-v+1)
  return v > 8*p or v+improve(H,G,n,base,8*p-v+1) > 8*p

DIR11 = DIR.copy()
SECT11 = SECT.copy()
SECT11.extend([(s, k*s, d,12) for s in (-1,1) for d in [3,1] for k in [3,5,1]])
DIR11.extend([(x, y) for x in (-1,0,1, -2,2, -3,3) for y in (-1, -2, -3, -4, -5,0) if (x, y) not in DIR11])
SECT11.extend([(s, k*s, d,20) for s in (-1,1) for d in [3,1] for k in [3,5,2]])
SECT11.extend([(0, k,3,20) for k in [-1,1]])

def decision(data, b, weights=(20,20,10,10,14)):
  # In regular subdivisions zero always bisects the weighted widest interval.
  return next(data) or max(range(5), key=lambda i: weights[i]*(b[i][1]-b[i][0]))

class Residual11:
  def __init__(self, n):
    self.n = n

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0,0
    v = free_suffix(self.n, z, r)
    return 0,0,0, v, v, v

def replay_single11(code, data):
  m, j, k, e, cut = code
  B = Residual11(j)

  def rec(b, low_angle):
    t = (point(b[0][0]), point(b[0][1]))
    d, D = b[2]
    if low_angle:
      l = d*S//(2*P)
      u = min(D*S//(2*P), free_suffix(2, high(t, S,0), S))
      if b[0][0] > cut:
        c, s, r = point(cut)
        u = min(u, (high(t, c*S, s*S)+r-1)//r)
      if l > u:
        return
      A = third(t, (l, u), (point(0),)*2, m, k, e)
    else:
      if b[0][0]+d >= 2*P:
        return
      A = arm(t, (point(d), point(D)), (point(0),)*2, m, k, e)
    x = next(data)
    if x < 5:
      for ch in children(b, x):
        rec(ch, low_angle)
    else:
      x -= 5
      if x < len(DIR11):
        ok = support11(A, B, [DIR11[x]])
      else:
        _, tilt, _, n = SECT11[x-len(DIR11)]
        ok = test11(A, B,0, n, tilt)
      if not ok:
        raise ArithmeticError("failed single-anchor bound")

  rec(((cut,2*P),)+BOX[1:], False)
  if m == 6 and cut:
    rec(BOX, True)
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def verify11():
  if 6*free_suffix(6, -S, S) > 3*S:
    raise ArithmeticError("invalid axial limit")
  if free_suffix(6, -S, isqrt(2*S*S)+1) > S:
    raise ArithmeticError("invalid transverse limit")
  if (3*free_suffix(6, -3*S,5*S))**2 > 5*(5*S)**2:
    raise ArithmeticError("invalid norm limit")
  if set(SINGLE11) != {
    (6,3,3, -4,768),
    (8,2,3,2,2048),
  }:
    raise ArithmeticError("missing one-anchor proof")
  for m, data in SINGLE11.items():
    replay_single11(m, iter(chunks[data]))

SINGLE11 = {
  (6,3,3, -4,768): 2,
  (8,2,3,2,2048): 3,
}

@cache
def suffixX(n, z, r):
  if n == -7:  # Record 25 also allows leaves at depth three beside the anchor.
    return max(free_suffix(2,z,r),radius12(2,3,768,z,r))
  if n >= 0:
    return free_suffix(n, z, r)
  g = isqrt(r*r-z*z)+1
  if n == -2:
    return (max(100*z,145*z)+120*g+99)//100
  if n == -6:
    d = max(100*z,130*z)+83*g
    return (max(0,1000*d,65*(1184*r+1000*z+632*g))+99999)//100000
  raise ArithmeticError("bad support")

@cache
def limit12(b, cut, k):
  i, h = b[0]
  t = (point(i), point(h))
  u = min(S*b[2][1]//(2*P), free_suffix(k-1, high(t, S,0), S))
  if i > cut:
    c, s, r = point(cut)
    v = (high(t, c*S, s*S)+r-1)//r
    if high(t, S,0) <= low((double(cut),)*2, S,0):
      v = v*free_suffix(k-2, c*S//r+1, S)//S+1
    u = min(u, v)
  return u

def drop12(m, b, prev, k):
  if not prev:
    return skip(m, b)
  return b[1][0]+b[3][0] >= 2*P or limit12(b, prev, k) < S*b[2][0]//(2*P)

def check12(m, b, idx, prev, k):
  m, j, first, second, e, shared = m
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  first_arm = third if prev else arm
  if prev:
    r = (S*b[2][0]//(2*P), limit12(b, prev, k))
    m = m-k+3
  if 0 <= idx < len(DIR11):
    A = first_arm(t, r, q, m, first, e)
    B = arm(u, s, q, j, second, e)
    return support11(A, B, [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT11[idx-len(DIR11)]
  d = (8*(i+l)+P//2)//P
  dd = [d,0, d+d//2,2, d+1][which]
  if ref:
    zero = (point(0), point(0))
    opp = (double(i), double(l))
    A = first_arm(t, r, zero if ref > 0 else opp, m, first, e)
    B = arm(u, s, opp if ref > 0 else zero, j, second, e)
  else:
    A = first_arm(t, r, q, m, first, e)
    B = arm(u, s, q, j, second, e)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)

def replay12(m, start, prev, k, data):
  def rec(b):
    if drop12(m, b, prev, k):
      return
    x = decision(data, b)
    if x < 5:
      for child in children(b, x):
        rec(child)
    elif not check12(m, b, x-5, prev, k):
      # Refine the first polar angle once where the stronger record needs it.
      if m[4] != -7 or not all(check12(m,c,x-5,prev,k) for c in children(b,0)):
        raise ArithmeticError("unproved branch")

  rec(((start,2*P),)+BOX[1:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

@cache
def radius12(k, d, w, z, r):
  if k == 0:
    return free_suffix(d, z, r)
  f = min(r, high((point(0), point(w)), z, isqrt(r*r-z*z)+1))
  if d == k:
    return max(0, f)
  return min(free_suffix(d, z, r), free_suffix(d-k, f, r))

class Gap12:
  def __init__(self, key):
    self.key = key

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0,0
    q = []
    for k, d, w, s in self.key:
      q.extend([radius12(k, d, w, z, r)]*s)
      if s < 3:
        q.extend([radius12(k, d-1, w, z, r)]*(3-s))
    return (0,0,0)+tuple(sorted(q, reverse=True)[:3])

def replay_gap12(spec, data):
  m, k, mult, start, end, res, extra = spec
  if extra in (-7,-8):
    B = Gap8(res,extra)
    extra = 0
  else:
    B = Gap12(res)

  def rec(b):
    t = tuple(point(i) for i in b[0])
    r, R = b[2]
    if k == 2:
      if b[0][0]+r >= 2*P:
        return
      A = arm(t, (point(r), point(R)), (point(0),)*2, m, mult, extra)
    else:
      l = S*r//(2*P)
      u = min(S*R//(2*P), high(t, S,0)) if k == 1 else limit12(b, end, k)
      if u < l:
        return
      A = third(t, (l, u), (point(0),)*2, m-k+3, mult, extra)
    x = next(data)
    if x < 5:
      for p in children(b, x):
        rec(p)
      return
    x -= 5
    if x < len(DIR11):
      ok = support11(A, B, [DIR11[x]], suffix=suffixX)
    else:
      _, tilt, _, n = SECT11[x-len(DIR11)]
      ok = test11(A, B,0, n, tilt, suffix=suffixX)
    if not ok:
      raise ArithmeticError("failed path test")

  rec(((start,2*P),)+BOX[1:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def facts12():
  def require(t):
    if not t:
      raise ArithmeticError("insufficient projection bound")

  def opposite(h, i, n):
    c, s, r = point(i)
    require(300*free_suffix(h, -c*S, r*S) <= n*S*r)

  def axial(h):
    return Fraction(free_suffix(h, -S, S), S)

  def ratios(i, sec, tan):
    c, s, r = point(i)
    require(c > 0 and r*1000 <= sec*c and s*1000 <= tan*c)

  opposite(5,1088,166)
  opposite(6,1472,194)
  opposite(6,1184,185)
  opposite(4,768,134)
  ratios(1088,1153,580)
  ratios(1472,1297,826)
  ratios(1184,1184,632)
  ratios(768,1073,390)
  require(3*axial(5) <= Fraction(127,100) and 3*axial(6) <= Fraction(145,100))
  require(12*axial(4)+3*axial(3) < 5)
  require(3*(2*axial(6)+2*axial(5)+axial(4)) <= 5*Fraction(130,100))
  require(3*(2*axial(5)+2*axial(4)+axial(3)) <= 5*Fraction(108,100))

def read12(encoded):
  return iter(chunks[encoded])

def verify12():
  facts12()
  for spec, data in GAP12.items():
    replay_gap12(spec, read12(data))
  for spec, data in PAIR12.items():
    m, start, prev = spec
    replay12(m, start, prev,3 if prev else 2, read12(data))

GAP12 = {
  (7,1,3,1472,0, ((0,1,0,3),),0): 9,
  (7,1,0,1184,0, ((0,1,0,3),),0): 10,
  (7,2,0,896,0, ((0,2,0,3),),0): 12,
  (7,2,3,1088,0, ((0,3,0,1),),0): 13,
  (7,2,0,1088,0, ((0,3,0,2),),0): 14,
  (7,3,0,768,1088, ((0,3,0,2),),0): 15,
  (7,3,0,768,896, ((2,4,896,2), (0,2,0,3)),0): 16,
  (7,3,3,768,1088, ((0,3,0,1), (2,3,1088,3)),0): 17,
  (7,4,3,0,768, ((0,3,0,3), (2,4,1088,3), (3,5,768,3)),0): 18,
  (6,2,0,640,0, ((0,3,0,1),), -6): 19,
  (6,3,0,0,640, ((0,3,0,1), (2,3,640,3)), -6): 20,
}

PAIR12 = {
  ((6,4,1,3,2,0),0,0): 23,
  ((6,4,3,3,2,0),768,0): 24,
  ((6,4,3,3, -7,0),0,768): 25,
  ((6,4,0,0, -2,0),0,0): 27,
}

class ReducedArm:
  def __init__(self, t, d, q, m, k, e):
    self.t = t
    self.d = d
    self.q = q
    self.extra = e
    self.m = m
    self.k = k

  @lru_cache(maxsize=50000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    c, s, v = point(944)
    C, D = self.d
    L = 0
    if f > 0:
      h = min((c*u+s*w)*(z*u+a*w)//(n*n) for u, w, n in self.t)
      L = max(0, h*C*(v+c)//(2*v*v*S))
    if not full:
      return 0, L
    M = high(self.t, c*S, s*S)//v+1

    def upper(k):
      A, B = tangent(k, (f+g)//2, r)
      V = max(0, A*r+B*g)
      beta = max(1, V*S//max(M,1))
      X = max(
        0,
        A*r+high(self.t, v*z*B+beta*c, v*b*B+beta*s)//v+1,
      )
      j = min(M*V//S+1, X*X//(4*beta)+1)
      return D*(v+c)*j//(2*v*S*S)+1

    return 0, L,0, upper(self.m-2), upper(self.m-3), upper(self.m-4)

@lru_cache(maxsize=1024)
def reduced(t, d, q, m, k, e):
  return ReducedArm(t, d, q, m, k, e)

def skip74(b, beta):
  if not beta:
    return drop12((7,4,0,0,2,0), b,944,3)
  a = point(b[0][0])
  c, s, v = point(944)
  return b[1][0]+b[3][0] >= 2*P or a[0]*c+a[1]*s <= 0

SECT74 = SECT11+[(0, t,0,25) for t in range(-1,6)]

def check74(b, idx, beta):
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  left = reduced if beta else third
  r = (S*b[2][0]//(2*P), S*b[2][1]//(2*P) if beta else limit12(b,944,3))
  if 0 <= idx < len(DIR11):
    return support11(left(t, r, q,7,0,2), arm(u, s, q,4,0,2), [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT74[idx-len(DIR11)]
  d = (8*(i+l)+P//2)//P
  dd = [d,0, d+d//2,2, d+1][which]
  zero = (point(0), point(0))
  opp = (double(i), double(l))
  A = left(t, r, q if not ref else zero if ref > 0 else opp,7,0,2)
  B = arm(u, s, q if not ref else opp if ref > 0 else zero,4,0,2)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)

def replay74(data):
  c, s, v = point(944)
  l, r, n = point(1664)
  if min(l, c*P-s*944) <= 0 or l*l*v*v*(P*P+944**2) > n*n*(c*P-s*944)**2:
    raise ArithmeticError("angle threshold")

  def rec(b, beta):
    if skip74(b, beta):
      return
    x = decision(data, b, (18,18,30,13,8))
    if x < 5:
      for child in children(b, x):
        rec(child, beta)
    elif not check74(b, x-5, beta):
      raise ArithmeticError("unproved 7+4 branch")

  rec(((0,1664),)+BOX[1:], False)
  rec(((1664,2*P),)+BOX[1:], True)
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def replay47(data):
  spec = (4,7,0,0,2,0)

  def rec(b):
    if drop12(spec, b,580,3):
      return
    x = decision(data, b)
    if x < 5:
      for child in children(b, x):
        rec(child)
    elif not check12(spec, b, x-5,580,3):
      raise ArithmeticError("unproved 4+7 branch")

  rec((BOX[0], (944,2*P))+BOX[2:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def verify_cut12():
  replay12((6,5,0,0,2,0),0,672,3, read12(LOW12[65]))
  replay12((5,6,0,0,2,0),0,672,3, read12(LOW12[56]))
  replay47(read12(LOW12[47]))
  replay74(read12(LOW12[74]))

LOW12 = {
  65: 32,
  56: 33,
  47: 34,
  74: 35,
}

class Gap8(Gap12):
  def __init__(self, res, code):
    super().__init__(res)
    self.coeff = {-7: (148,125), -8: (160,150)}[code]

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0,0
    h, k = self.coeff
    g = isqrt(r*r-z*z)+1
    D = max(0, max(100*z, h*z)+k*g)//100+1
    q = super().bounds(z, x, y, r, True)
    return (0,0,0)+tuple(sorted(q[3:]+(D,)*3, reverse=True)[:3])

def region8():
  return ((700,2*P), (1610,2*P))+BOX[2:]

def zone8(b):
  a, u, d, v, q = (x[1] for x in b)
  return (
    b[1][0] >= (1740 if q > 500 else 1610)
    and q <= 864
    and max(a, u) <= 3584
    and max(d, v) <= 1408
    and a+d <= 4320
    and u+v <= (4140 if q >= 640 else 4224)
  )

# Third anchor of the long arm, after a small second angle.
def outer8(z, r):
  c, s, v = point(1610)
  return z <= 0 or z*z*v*v*(P*P+1610**2) <= r*r*(P*c-1610*s)**2

@cache
def size8(a):
  u, w, n = a
  c, s, v = point(1610)
  if outer8(u, n):
    h = max(0, (v+c)*(c*u+s*w)*S//(2*v*v*n))
    return h, h+1
  j = int(S*cos(acos(u/n)/3))
  while (4*j*j*j-3*j*S*S)*n > u*S**3:
    j -= 1
  if 2*j < S:
    raise ArithmeticError("third angle")
  return j**3//(S*S), free_suffix(2, (u*S+n-1)//n, S)

@lru_cache(maxsize=50000)
def cap8(t, z, b, r, L):
  c, s, v = point(1610)
  u, w, n = t
  value = r
  for f in (1,2,3,5,8,16):
    g = f*r//2
    Z = z+(g*u+n-1)//n
    X2 = r*r-z*z+(g*g*w*w+2*g*w*b*n+n*n-1)//(n*n)
    U = isqrt(Z*Z+X2)+1
    if outer8(Z, U):
      h = max(0, (v+c)*(Z*c+(isqrt(U*U-Z*Z)+1)*s)//(2*v*v)+1)
    else:
      h = free_suffix(2, Z, U)
    value = min(value, h-g*L//S)
  return value

class Anchor8:
  def __init__(self, t, d, q):
    self.t, self.d, self.q = t, d, q
    self.extra = 1
    u, w, n = t[0]
    c, s, v = point(1610)
    self.M = size8(t[0])[1]
    self.minrad = d[0]*size8(t[1])[0]//S
    self.L = (
      d[0]*(v+c)*(c*u+s*w)//(2*v*v*n) if u*v < c*n and 20*d[0] > 13*S else 0
    )
    if outer8(u, n):
      # Numerator of the upper radial function, scaled by 2v².
      self.line = (0, (v+c)*c, (v+c)*s,2*v*v)
    else:
      A, B = tangent(3, high(t, S,0), S)
      self.line = (A, B,0, S)

  @lru_cache(maxsize=50000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    C, D = self.d
    H = 0
    if f > 0:
      h = min(size8(p)[0]*((z*p[0]+a*p[1])//p[2]) for p in self.t)
      H = max(0, h*C//(S*S))
    d = self.minrad

    def sphere(h):
      if h*S >= d*r:
        return r
      return (h*d+isqrt((r*r-h*h)*(S*S-d*d))+S)//S

    L = -sphere(-f)
    u, w, n = self.t[0]
    if self.L and 20*(z*u+a*w) > r*n:
      L = max(L, -cap8(self.t[0], -z, -a, r, self.L))
    if not full:
      return L, H
    V = min(free_suffix(2, z, r), sphere(g))
    if self.L and 20*V > r:
      # Upper horizontal component b, matching the fixed lower angle.
      V = min(V, cap8(self.t[0], z, b, r, self.L))
    M = self.M

    def upper(k):
      A, B = tangent(k, (f+g)//2, r)
      W = max(0, A*r+B*g)
      beta = max(1, W*S//M)
      U, X, Y, T = self.line
      h = max(
        0,
        A*r+(beta*U+high(self.t, T*z*B+beta*X, T*b*B+beta*Y))//T+1,
      )
      j = min(M*W//S+1, h*h//(4*beta)+1)
      return D*j//(S*S)+1

    return L, H, V, upper(6), upper(5), upper(4)

@lru_cache(maxsize=1024)
def anchor8(t, d, q):
  return Anchor8(t, d, q)

def low_skip8(b):
  u, w, n = point(b[0][0])
  c, s, v = point(1610)
  return b[1][0]+b[3][0] >= 2*P or u*c+w*s <= 0

def low_check8(b, idx):
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  r = tuple(S*h//(2*P) for h in b[2])
  if 0 <= idx < len(DIR11):
    return support11(anchor8(t, r, q), arm(u, s, q,3,0,1), [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT11[idx-len(DIR11)]
  d = (8*(i+l)+P//2)//P
  dd = [d,0, d+d//2,2, d+1][which]
  zero = (point(0), point(0))
  opp = (double(i), double(l))
  A = anchor8(t, r, q if not ref else zero if ref > 0 else opp)
  B = arm(u, s, q if not ref else opp if ref > 0 else zero,3,0,1)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)

def facts8():
  c, s, v = point(1610)
  if P*c <= 1610*s:
    raise ArithmeticError("cut angle")
  u, w, n = point(1490)
  A, B, C = [free_suffix(i, -S, S) for i in (7,6,5)]
  if 300*(2*A+2*B+C) > 5*148*S or 148*w > 125*u:
    raise ArithmeticError("simple projection")
  u, w, n = point(1600)
  if 300*A > 160*S or 160*w > 150*u:
    raise ArithmeticError("shared projection")

def replay8(higher, data):
  m = (3,8,0,0,1,0)

  def rec(b):
    if higher:
      if zone8(b) or skip(m, b):
        return
    elif low_skip8(b):
      return
    x = next(data)
    if x < 5:
      for c in children(b, x):
        rec(c)
    elif 160 <= x < 165:
      i = x-160
      pivot = next(data)+256*next(data)
      l, h = b[i]
      if not l < pivot < h:
        raise ArithmeticError("empty angle split")
      rec(b[:i]+((l, pivot),)+b[i+1 :])
      rec(b[:i]+((pivot, h),)+b[i+1 :])
    else:
      ok = check12(m, b, x-5,0,2) if higher else low_check8(b, x-5)
      if not ok:
        raise ArithmeticError("unproved angular sector")

  rec(region8() if higher else ((1088,2*P), (700,2*P))+BOX[2:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")

def verify8():
  facts8()
  for spec, data in PATH8.items():
    replay_gap12(spec, read12(data))
  for higher in (False, True):
    replay8(higher, read12(DUAL8[higher]))

PATH8 = {
  (8,1,0,1490,0, ((0,1,0,3),),0): 36,
  (8,1,3,1600,0, ((0,1,0,3),),0): 37,
  (7,2,0,1110,0, ((0,3,0,1),), -7): 38,
  (7,3,0,768,1110, ((0,3,0,1),), -7): 39,
  (7,4,0,0,768, ((0,3,0,3),), -7): 40,
  (7,2,3,1200,0, ((0,2,0,3),), -8): 41,
  (7,3,3,768,1200, ((0,2,0,3), (2,3,1200,3)), -8): 42,
  (7,4,3,0,768, ((0,3,0,3), (3,4,768,3)), -8): 43,
  (8,2,0,1336,0, ((2,3,700,1), (0,2,0,3)),0): 44,
  (8,3,0,1120,1336, ((2,3,700,1), (0,2,0,3)),0): 45,
  (8,4,0,768,1120, ((2,3,700,1), (0,2,0,3), (2,3,1336,3)),0): 46,
  (8,5,0,0,768, ((0,3,0,3), (3,4,1120,3)),0): 47,
  (8,4,0,768,1088, ((0,3,0,1), (2,3,1610,3)),0): 48,
}

DUAL8 = {
  False: 49,
  True: 50,
}

def zone(p, b):
  a, u, d, v, q = (x[1] for x in b)
  r = b[1][0]
  return (
    r >= ((1312 if q > 600 else 1088) if p == 4 else (888 if q > 600 else 672))
    and q <= (1088 if p == 4 else 1216)
    and a <= (3500 if p == 4 else 3584)
    and u <= 3584
    and max(d, v) <= 1408
    and a+d <= 4320
    and u+v <= 4224
  )

def region(p):
  return (((580 if p == 4 else 672),2*P), ((944 if p == 4 else 672),2*P))+BOX[2:]

def fringe(p, obs):
  m = (p,11-p,0,0,0,0)

  def rec(b):
    if zone(p, b) or skip(m, b):
      return
    code = next(obs)
    if code < 5:
      for c in children(b, code):
        rec(c)
    elif 160 <= code < 165:
      i = code-160
      pivot = next(obs)+256*next(obs)
      l, h = b[i]
      if not l < pivot < h:
        raise ArithmeticError("invalid boundary split")
      rec(b[:i]+((l, pivot),)+b[i+1 :])
      rec(b[:i]+((pivot, h),)+b[i+1 :])
    elif not check12(m, b, code-5,0,2):
      raise ArithmeticError(("unproved edge", p, b))

  rec(region(p))
  if next(obs, None) is not None:
    raise ArithmeticError("unused boundary")

# Dual baseline data (free integer choices, all scales explained below).
from fractions import Fraction as Rat
from math import atan, isqrt, sin, cos

QQ = 10**7
AA = 10**8
BASIS = {
  5: (
    -463735,
    (
      (-6835264,4967976),
      (-3696794,6621279),
      (-646996,6772502),
      (1998728,5743766),
      (3892880,3806506),
    ),
    (
      (-7007369, -4254396),
      (-4054455, -6250762),
      (-1193330, -6876025),
      (1407985, -6420324),
      (3446666, -5089478),
      (4706734, -3063272),
    ),
  ),
  4: (
    -1419814,
    (
      (-6564298,5681005),
      (-3151960,6870944),
      (117549,6346334),
      (2714406,4549141),
    ),
    (
      (-7092412, -3534134),
      (-4255421, -5817040),
      (-1533616, -6798426),
      (977775, -6785555),
      (3055719, -5924047),
      (4505296, -4387152),
      (5166406, -2298493),
    ),
  ),
}
BASIS[3] = (
  -2461104,
  ((-6128350,6379270), (-2300603,6840701), (1120472,5312838)),
  (
    (-7104361, -2787143),
    (-4328413, -5344798),
    (-1704334, -6625441),
    (711372, -6966953),
    (2773324, -6489693),
    (4299917, -5328037),
    (5171734, -3628967),
    (5252001, -1487643),
  ),
)

def demand(b):
  if not b:
    raise ArithmeticError("failed dual geometry check")

def updiv(a, b):
  return-((-a)//b)

def raybox(a, b):
  return (point(a), point(b))

def baseline(p, i, W, n):
  # Return polygonal boundary of the unit sublevel, clipped to u>=0.
  _, f, g = BASIS[p]
  demand(p in (3,4,5) and len(f) == p and len(g) == 11-p)
  forms = [
    (0,70*QQ),
    (0, -70*QQ),
    tuple((a+b)*100 for a, b in zip(f[-1], g[-1])),
  ]
  for j, r in enumerate((f, g)):
    w = W if i == j else 84
    demand(w >= 84)
    forms.extend(((a+c)*w, (b+d)*w) for (a, b), (c, d) in zip(r, r[1:]))
  forms = sorted(set(forms), key=lambda r: (r[1], -r[0]))
  out = []
  for a, b in forms:
    if out and out[-1][1] == b:
      continue
    while len(out) >= 2:
      l, x = out[-2]
      m, y = out[-1]
      if (l-m)*(b-y) < (m-a)*(y-x):
        break
      out.pop()
    out.append((a, b))
  K = 200*QQ
  pt = [(Rat(0), Rat(K, out[0][1]))]
  for (a, b), (c, d) in zip(out, out[1:]):
    det = a*d-b*c
    demand(det > 0)
    pt.append((Rat((d-b)*K, det), Rat((a-c)*K, det)))
  pt.append((Rat(0), Rat(K, out[-1][1])))
  for u, x in pt:
    demand(max(a*u+b*x for a, b in forms) == K and u >= 0)
  # The common baseline already dominates the root on the negative half.
  demand(abs(BASIS[p][0]) < QQ//4)
  return [
    (u+(v-u)*j/n, x+(y-x)*j/n) for (u, x), (v, y) in zip(pt, pt[1:]) for j in range(n)
  ]+pt[-1:]

def weights(T):
  z = []
  for (a, x), (b, y) in zip(T, T[1:]):
    D = (a*y-b*x)/12
    d = 2*a*b
    demand(D > 0)
    z.append((D*(3*a*a+d+b*b), D*(a*a+d+3*b*b)))
  return z

def ff(x):
  return (x.numerator*AA)//x.denominator

@cache
def factors(p, i, W, n):
  V = baseline(p, i, W, n)
  coeff = weights(V)
  I = sum(a+b for a, b in coeff)
  L = [0]+[b*4 for a, b in coeff]
  R = [a*4 for a, b in coeff]+[0]
  rows = []
  for a, b in BASIS[p][1+i]:
    T = [max(Rat(1), (a*u+b*x)*W/(100*QQ)) for u, x in V]
    terms = weights([(u/t, x/t) for (u, x), t in zip(V, T)])
    U = X = C = 0
    before = []
    after = []
    for j, (u, x) in enumerate(V):
      before.append((ff(L[j]*u-U), ff(L[j]*x-X), ff(-L[j]-C)+5))
      after.append((ff(R[j]*u+U), ff(R[j]*x+X), ff(-R[j]+C)+5))
      if j == len(terms):
        continue
      v, y = V[j+1]
      q, r = terms[j]
      C += sum(coeff[j])-5*(q+r)
      U += 4*(q*u/T[j]+r*v/T[j+1])
      X += 4*(q*x/T[j]+r*y/T[j+1])
    rows.append((before, after))
  return ff(I), [(ff(u), ff(x)) for u, x in V], rows

def lift(u, x, t, d):
  # Common integer projection coordinates in units of AA^{-1}.
  z = -u*QQ-t*x
  return z//QQ, x, z*d//(QQ*QQ)

def active(b, q, s, t, d, V, n):
  l, h, u, v = b
  T = raybox(l, h)
  rr = high(T, S,0)+high(raybox(u, u), S,0)
  J = [[] for _ in range(n)]
  for j, (a, g) in enumerate(V):
    z, x, y = lift(a, g, t, d)
    R = isqrt(z*z+x*x+y*y)+1
    f = high(T, z, high(q, x*s, y))
    if (z+R) >= 2*(AA-9):
      J[0].append(j)
    for k in range(1, n):
      A, B = tangent(k, f, R)
      val = max(0, A*R+B*f)
      if val*rr >= 2*(AA-9)*S*S:
        J[k].append(j)
  return J

@lru_cache(maxsize=1)
def projection_table(t,d,q,s):
  # Reuse the projected vectors throughout one side of one angle cell.
  return {}

def charges(p, i, b, q, d, W, n):
  t = BASIS[p][0]
  s = 1-2*i
  l, h, u, v = b
  th, di = raybox(l, h), raybox(u, v)
  I, V, rows = factors(p, i, W, n)
  idx = active(b, q, s, t, d, V, len(rows))
  result = [-I]*4

  # Scaled upper cosines for both values at each boundary
  def cs(idx):
    c, r, m = point(idx)
    return updiv(c*S, m)

  D0, D1 = cs(u), cs(v)
  c0, c1 = cs(l), cs(h)
  f0, g0, w0 = th[0]
  f1, g1, w1 = th[1]
  tc = point((l+h)//2)
  projections = projection_table(t,d,q,s)
  if len(projections)>150000:
    projections.clear()
  T2 = (h-l)**2
  D2 = (v-u)**2
  for k, ids in enumerate(idx):
    if not ids:
      continue
    first, last = rows[k]
    a0 = a1 = a2 = a3 = 0
    for ii, ix in enumerate(ids):
      u0, x0, z0 = first[ix]
      for j in ids[ii:]:
        u1, x1, z1 = last[j]
        key = (u0+u1, x0+x1)
        entry = projections.get(key)
        if entry is None:
          z,x,y = lift(key[0],key[1],t,d)
          R = isqrt(z*z+x*x+y*y)+1
          Y = high(q,s*x,y)
          projections[key] = z,R,Y
        else:
          z,R,Y = entry
        C = z0+z1+3
        if k == 0:
          a0 = max(a0, C+(z+R+1)//2)
          continue
        f = (tc[0]*z+tc[1]*Y)//tc[2]
        A, B = tangent(k, f, R)
        VR = A*R
        # A,B and the following affine upper support values carry factor S.
        j0 = -((-f0*z-g0*Y)//w0)
        j1 = -((-f1*z-g1*Y)//w1)
        H0 = VR+B*j0
        H1 = VR+B*j1
        if H0 < 0: H0 = 0
        if H1 < 0: H1 = 0
        if th[0] != th[1] and z*g0 <= Y*f0 and z*g1 >= Y*f1:
          F = isqrt(z*z+Y*Y)+1
        else:
          F = j1 if j1 > j0 else j0
          if F < 0: F = 0
        G = high(th, Y, -z)
        if G < 0: G = 0
        H = VR+B*F
        E = H+2*B*(F+G)
        # 4*P*P*S = 2^50, 2*S*S = 2^49.
        C += ((E*T2+H*D2)>>50)+2
        b0 = C+((H0*(c0+D0))>>49)
        b1 = C+((H0*(c0+D1))>>49)
        b2 = C+((H1*(c1+D0))>>49)
        b3 = C+((H1*(c1+D1))>>49)
        if b0 > a0: a0 = b0
        if b1 > a1: a1 = b1
        if b2 > a2: a2 = b2
        if b3 > a3: a3 = b3
    if not k:
      a1 = a2 = a3 = a0
    mult = 2 if p == 3 and i == 1 and k == 0 else 1
    result = [a+mult*b for a, b in zip(result, (a0, a1, a2, a3))]
  return result

def cap_positive(p, i, b, q, d, angles):
  t = BASIS[p][0]
  s = 1-2*i
  l, h, u, v = b
  corners = [(point(a), point(c)) for a in (l, h) for c in (u, v)]
  # Consecutive rays and one fixed majorization choice per sector.
  rays = [(1,0)]+angles+[(-s*t, QQ)]
  Y = [0]*4
  last = None
  for j, (jz, jx) in enumerate(rays):
    z, x, y = QQ*jz, QQ*jx, d*jz
    H = z+t*s*jx
    if H < 0 or x < 0:
      return None
    R = isqrt(z*z+x*x+y*y)+1
    A = low(q, x, y)
    demand(z*z+A*A <= R*R)
    data = []
    for (ct, st, nt), (cd, sd, nd) in corners:
      f = (z*ct+A*st)//nt
      g = (f*cd-(isqrt(max(0, R*R-f*f))+1)*sd)//nd if f > 0 else-R
      V = (z+g)//2 if g >= 0 else 0
      W = (f*(ct*nd+cd*nt))//(2*nt*nd) if f > 0 else 0
      data.append((z, V, W))
    if last is not None:
      U, X, m = last
      D = U*x-X*H
      if D <= 0:
        return None
      idx = (
        0
        if j == 1
        else 2
        if j == len(rays)-1 and not (p == 3 and i == 0 and len(angles) > 1 and h > 3190)
        else 1
      )
      for k in range(4):
        a, bb = m[k][idx], data[k][idx]
        if min(a, bb) <= 0:
          return None
        e, f = U*bb, H*a
        Y[k] += updiv(8*AA*D*(e*e+e*f+f*f),3*(a*bb)**3)
    last = (H, x, data)
  return Y

def probes(p, i, b, q, d):
  # These choices affect tightness only. Signs and ordering are checked.
  l, h, u, v = b
  a = atan(l/P)+atan(h/P)
  e = atan(u/P)+atan(v/P)
  if a > e:
    a0 = (a+e)/2
    if p == 3 and i == 0 and h > 3190:
      a = min(a,1.30)
    yield [
      (
        round(QQ*cos(a0+(a-a0)*j/4)),
        round(QQ*sin(a0+(a-a0)*j/4)),
      )
      for j in range(5)
    ]
  sn, cs = sin(a), cos(a)
  w0 = (2/(cs+cos(e))-cs-d/QQ*sn*sin(q))/(sn*cos(q))
  if w0 > 0:
    yield [(QQ, max(1, round(QQ*w0)))]

def capcost(p, i, b, c, e, w, n):
  q = raybox(c, e)
  qa = atan(c/P)+atan(e/P)
  d = round(0.65*qa*QQ)
  demand(0 <= d <= QQ)
  marks = charges(p, i, b, q, d, w, n)
  score = None
  for angles in probes(p, i, b, qa, d):
    z = cap_positive(p, i, b, q, d, angles)
    if z:
      m = max(x+y for x, y in zip(z, marks))
      score = m if score is None else min(score, m)
  if score is None:
    raise ArithmeticError("invalid probes")
  return score

def rectcap(p, i, c, box):
  l, h, u, v = box
  if p == 3:
    l = max(l, (1610 if c < 500 else 1740) if i else 700)
    maxsum = 4320 if not i else (4224 if c < 640 else 4140)
    h = min(h,3584, maxsum-u)
    v = min(v,1408, maxsum-l)
    if h >= l and v >= u:
      return l, h, u, v
    return None
  threshold = (1312 if c >= 600 else 1088) if p == 4 else (888 if c >= 600 else 672)
  l = max(l, threshold if i else (580 if p == 4 else 672))
  h = min(h, (3500 if p == 4 and not i else 3584),4320-96*i-u)
  v = min(v,1408,4320-96*i-l)
  if h >= l and v >= u:
    return l, h, u, v

def subdual(box, axis):
  a, r, b, s = box
  if axis == 0:
    t = (a+r)//2
    demand(a < t < r)
    return ((a, t, b, s), (t, r, b, s))
  t = (b+s)//2
  demand(b < t < s)
  return ((a, r, b, t), (a, r, t, s))

def qcuts(p):
  if p == 3:
    return [0,64,128,192,256,320,384,448,500,568,640,712,784,864]
  return [0,64,128,192,256,320,384,448,512,600,680,760,840,920,1000]+(
    [1088,1152,1216] if p == 5 else [1044,1088]
  )

def dualbound(p, i, c, e, tree):
  def rec(box):
    b = rectcap(p, i, c, box)
    if b is None:
      return-10000*AA
    k = next(tree)
    if k < 2:
      return max(rec(child) for child in subdual(box, k))
    k -= 2
    w = 84+2*(k%16)
    n = 2*(k//16)
    demand(n > 0)
    return capcost(p, i, b, c, e, w, n)

  return rec((0,4096,0,2048))

def jointcheck(p, stream):
  markers = qcuts(p)
  if p == 3:
    demand(markers[0] == 0 and markers[-1] == 864 and 500 in markers and 640 in markers)
  else:
    demand(markers[0] == 0 and markers[-1] == (1088 if p == 4 else 1216) and 600 in markers)
  demand(2*P == 8192 and len(BASIS[p][1]) == p and len(BASIS[p][2]) == 11-p)
  base = factors(p,0,84,1)[0]+1
  for c, e in zip(markers, markers[1:]):
    demand(e > c)
    scores = [dualbound(p, i, c, e, stream) for i in range(2)]
    if base+sum(scores) >= 0:
      raise ArithmeticError(("unsupported rectangle", p, c, e, scores))
  if next(stream, None) is not None:
    raise ArithmeticError("unused dual tree")

def checkdual():
  for p in (4,5):
    fringe(p, iter(chunks[BROAD[p]]))
  for p in (3,4,5):
    jointcheck(p, iter(chunks[FOCUS[p]]))

BROAD = {
  4: 51,
  5: 52,
}
FOCUS = {
  3: 53,
  4: 54,
  5: 55,
}

def verify_paths12():
  """Check the twelfth layer of rooted blocker trees."""
  from functools import cache
  from math import isqrt
  from fractions import Fraction
  from collections import defaultdict
  from itertools import chain

  S = 1<<22
  P = 4096

  @cache
  def trees(n):
    out = []

    def rec(v, lo, m):
      if m == 0:
        out.append(v)
        return
      for j in range(lo, m+1):
        for t in trees(j):
          if v and j == lo and t < v[-1]:
            continue
          rec(v+(t,), j, m-j)

    rec((),1, n-1)
    return tuple(sorted(out))

  def parents(T):
    p = [-1]

    def rec(t, i):
      for v in t:
        k = len(p)
        p.append(i)
        rec(v, k)

    rec(T,0)
    return p

  def lab(p, j):
    dep = [0]
    for u in p[1:]:
      dep.append(dep[u]+1)
    s = {0}
    while j:
      s.add(j)
      j = p[j]

    def tag(i):
      j = i
      while j not in s:
        j = p[j]
      return dep[j], dep[i]-dep[j]

    return tuple(sorted(map(tag, range(len(p)))))

  @cache
  def point(i):
    a = i if i <= P else 2*P-i
    return ((P*P-a*a)*(1 if i <= P else-1),2*P*a, P*P+a*a)

  def low(L, z, x):
    (a, b, c), (d, e, f) = L
    if z*b >= x*a and z*e <= x*d:
      return-isqrt(z*z+x*x)-1
    p = (z*a+x*b)//c
    q = (z*d+x*e)//f
    return p if p < q else q

  def high(L, z, x):
    return-low(L, -z, -x)

  def cheb(k, q):
    d = [Fraction(0), Fraction(1)]
    for j in range(1, k+1):
      d.append(2*q*d[-1]-d[-2])
    if not min(d[1 : k+1]) > 0:
      raise ArithmeticError("bad angle")
    return d

  @cache
  def line(k, j):
    q = Fraction(j,512)
    if not 0 < q <= 1:
      raise ArithmeticError("bad cosine")
    d = cheb(k, q)
    b = q**(k-1)/d[k]
    a = q**k-(d[k+1]-q*d[k])*b
    return int(a*S)+2, int(b*S)

  @cache
  def first_q(k, m):
    # For q=j/m, use only values with a positive Chebyshev sequence up to k.
    for j in range(1, m+1):
      a, b = 0,1
      for _ in range(2, k+1):
        a, b = b,2*j*b-m*m*a
        if b <= 0:
          break
      else:
        return j
    raise ArithmeticError("empty angle range")

  @cache
  def normal(k, s):
    # Binary search near cos(arccos(s/4096)/k). Every returned line
    # is independently validated by the strict positivity check in cheb.
    low = first_q(k,512)
    high = 512
    while low < high:
      m = (low+high)//2
      a, b = 1, m
      for _ in range(2, k+1):
        a, b = b,2*m*b-512**2*a
      if 4096*b < s*512**k:
        low = m+1
      else:
        high = m
    return line(k, low)

  def upper(k, t, u):
    if k == 1:
      return max(0, u)
    if t <= 0:
      return 0
    if u > t: u = t
    if u < -t: u = -t
    A, B = normal(k, ((u<<12)+(t>>1))//t)
    val = ((A*t+B*u)>>22)+1
    return val if val>0 else 0

  @cache
  def green(k, j):
    q = Fraction(j,256)
    d = cheb(k, q)

    def floor(x):
      return (x*S).__floor__()

    E = (floor(d[k-1]), floor(2/q**k), floor(-d[k+1]/q**(2*k)))
    balls = []
    for i in range(1, k):
      balls.append(
        (
          floor(q**i*d[k-i]/d[k]),
          floor(q**(i-k)*d[i]/d[k]),
          1+floor(q**(2*i)*d[i]*d[k-i]/d[k]**2),
        )
      )
    return E, balls

  @cache
  def nodes(k):
    return tuple(range(first_q(k,256)+1,257,5))+(256,)

  def upper_quad(a, b, c, l, h):
    val = max(b*l*S+c*l*l, b*h*S+c*h*h)
    if c < 0 and 2*c*l+b*S >= 0 >= 2*c*h+b*S:
      val = b*b*S*S//(-4*c)
    return a+val//(S*S)+7

  class Bounds:
    def __init__(self, k, box, level):
      l, h, r, t = box
      self.k = k
      self.box = box
      self.ang = [point(l), point(h)]
      self.valid = True
      self.memo = {}
      self.rop = {}
      self.lens = [[] for _ in range(k+1)]
      co = high(self.ang, S,0)
      if upper(k, S, co) < r:
        self.valid = False
        return
      self.xhi = co*(t if co >= 0 else r)//S+1
      self.rmax = [S]*(k+1)
      self.rmax[k] = t
      for j in nodes(k):
        (a, b, c), balls = green(k, j)
        val = upper_quad(a, b*co//S+1, c, r, t)
        if val < 0:
          self.valid = False
          return
        for i, (A, B, C) in enumerate(balls,1):
          R = isqrt(C*val)+4
          M = isqrt(A*A+2*A*B*self.xhi//S+(B*t//S+1)**2+2)+1+R
          self.rmax[i] = min(self.rmax[i], M)
          self.lens[i].append((A, B, R))
      if level < 3:
        for i in range(1, k):
          self.lens[i] = sorted(self.lens[i], key=lambda v: v[2])[:4]+self.lens[i][-1:]

    def chain(self, z, x):
      rr = isqrt((z*z+x*x)*S*S)+1
      hi = [S*z]
      lo = [S*z]
      k = self.k
      u = high(self.ang, z*S, x*S)
      v = low(self.ang, z*S, x*S)
      r, t = self.box[-2:]
      b = u*(t if u > 0 else r)//S+1
      a = v*(r if v > 0 else t)//S
      for j in range(1, k):
        cap = upper(j+1, rr, z*S)
        q, h = cap, None
        for A, B, R in self.lens[j]:
          p0, p1 = A*z, R*rr
          l = p0+((B*a-p1)>>22)
          v = p0+((B*b+p1)>>22)+1
          if h is None or l > h: h = l
          if v < q: q = v
        hi.append(q)
        lo.append(h)
      hi.append(b)
      lo.append(a)
      return lo, hi, rr

    def vect(self, z, x):
      if (z, x) not in self.memo:
        self.memo[z, x] = self.chain(z, x)
      return self.memo[z, x]

    def values(self, z, x, labels):
      lo, hi, rr = self.vect(z, x)
      cache = self.rop.setdefault((z, x), {})

      def bound(i, j):
        if j == 0:
          return hi[i]
        if (i, j) not in cache:
          v = upper(j+i+1, rr, hi[0])
          if i:
            v = min(v, upper(j+1, rr*self.rmax[i]//S+1, hi[i]))
          cache[i, j] = v
        return cache[i, j]

      return {c: bound(*c) for c in labels}

    def lower(self, z, x):
      lo, hi, _ = self.vect(z, x)
      return lo+[-h//3 for h in hi]

  def captest(B, groups, rays):
    labels = set(a for g in groups for a in g)
    for z, x in rays:
      m = max(B.lower(-z, -x))
      h = B.values(z, x, labels)

      def keep(g):
        a, b, c = sorted((h[i] for i in g))[-3:]
        return (a+2*b+2*c)*3 >= 5*m

      groups = [g for g in groups if keep(g)]
      if not groups:
        break
    return groups

  def value(u, v, a, b):
    C = u*b
    D = v*a
    return (C*C+C*D+D*D)*S**6//((a*b)**3)

  @cache
  def shorten(g):
    return tuple(
      sorted(
        a
        for a in set(g)
        if not any(b != a and b[0] <= a[0] and sum(b) >= sum(a) and b[1] > 0 for b in g)
      )
    )

  @cache
  def rays(n, tilt):
    return tuple((16*(n-abs(i))-tilt*i,16*i,16*(n-abs(i))) for i in range(-n, n+1))

  def test(B, groups, n, tilt):
    C = rays(n, tilt)
    last = None
    v = 0
    p = 0
    for z, x, u in C:
      lo = B.lower(z, x)
      if last is not None:
        v = min((value(u, v, a, b)+1 for a, b in zip(lo, last) if a > 0 and b > 0), default=None)
        if v is None:
          return groups
        p += v
      last = lo
      v = u
    gs = defaultdict(list)
    for g in groups:
      gs[shorten(g)].append(g)
    labels = set(a for g in gs for a in g)
    H = [B.values(-z, -x, labels) for z, x, _ in C]
    rem = []
    for sub, G in gs.items():
      m = [max(1, max(h[a] for a in sub)) for h in H]
      v = sum(value(r[2], s[2], a, b) for r, s, a, b in zip(C, C[1:], m, m[1:]))
      if v <= 8*p:
        rem.extend(G)
    return rem

  # Initial centered bins
  main = [
    (-1,0),
    (-4, -1),
    (-2, -1),
    (-1, -1),
    (-1, -2),
    (-1, -4),
    (0, -1),
    (1, -4),
    (1, -2),
    (1, -1),
    (-8,1),
    (-4,1),
    (-2,1),
  ]
  more = [(-8, x) for x in range(-19,21,2)]+[(x, -8) for x in range(-6,9,2)]

  @cache
  def gap(a, b, c, d):
    if a > d:
      a, b, c, d = c, d, a, b
    if b >= c:
      return S
    x, y, z = point(b)
    u, v, w = point(c)
    return (S*(x*u+y*v))//(z*w)+1

  @cache
  def reaches(r, box):
    a, b, c, d = box
    return 3*upper(r+1, d, d*gap(a, b,2*P,2*P)//S+1) >= S

  start = (0,2*P, S//3, S)

  def children(box):
    a, b, c, d = box
    if (b-a)*S > P*(d-c)*3//2:
      m = (a+b)//2
      return ((a, m, c, d), (m, b, c, d))
    m = (c+d)//2
    return ((a, b, c, m), (a, b, m, d))

  class Crossing(Bounds):
    def __init__(self, k, b, cuts):
      l, h, r, t = b
      c = low((point(l), point(h)), S,0)
      self.valid = False
      if c*(r if c > 0 else t) > cuts[k]*S:
        return
      if c > 0:
        t = min(t, cuts[k]*S//c+1)
      t = min(t, upper(k, S, high((point(l), point(h)), S,0)))
      if t < r:
        return
      super().__init__(k, (l, h, r, t),1)
      if not self.valid:
        return
      self.slow = max(0, low(self.ang,0, S))
      self.shigh = high(self.ang,0, S)
      self.r = r
      self.I = [(i, k-i, self.rmax[i], cuts[i], isqrt(S*S-cuts[i]**2)+1) for i in range(1, k)]
      for z, x in [(1,0), (0,1)]:
        lo, hi, _ = self.vect(z, x)
        if any(a > b for a, b in zip(lo, hi)):
          self.valid = False
          return

    def chain(self, z, x):
      lo, hi, rr = super().chain(z, x)
      g = low(self.ang, -abs(x)*S, (z if x >= 0 else-z)*S)
      for i, h, m, u, t in self.I:
        y = min(t, m)*abs(x)
        lo[i] = max(lo[i], min(z*u, z*m)-y)
        hi[i] = min(hi[i], max(z*u, z*m)+y)
        N = min(g*u, g*m)+(h*self.r-(h-1)*m)*abs(x)*S
        if N > 0 or self.slow or (N == 0 and x == 0):
          w = N//(self.shigh if N >= 0 else self.slow)
          if x >= 0:
            lo[i] = max(lo[i], w)
          else:
            hi[i] = min(hi[i], -w)
      return lo, hi, rr

  @cache
  def arcs(i, c):
    ans = []
    for a in range(0, P, P//80):
      b = min(P, a+P//80)
      L = (point(a), point(b))
      z = high(L, S,0)
      m = min(S, upper(i, S, z))
      if m*z < c*S:
        continue
      ans.append((m, L))
    return ans

  @cache
  def off(i, j, c, z, x):
    norm = isqrt((z*z+x*x)*S*S)+1
    return max(
      (upper(j+1, norm, high(L, z*S, abs(x)*S))*m//S+1 for m, L in arcs(i, c)), default=0
    )

  class Grouped(Crossing):
    def __init__(self, k, b, cut):
      self.cut = cut
      super().__init__(k, b, cut)

    def values(self, z, x, labels):
      h = super().values(z, x, labels)
      for i, j in labels:
        if 0 < i < self.k and j > 0:
          h[i, j] = min(h[i, j], off(i, j, self.cut[i], z, x))
      return h

  def tailcap(B, groups):
    k = B.k
    r, t = B.box[2:]
    c = low(B.ang, S,0)
    L = max(S, c*S//t)
    hi = {}
    for i, j in set(chain.from_iterable(groups)):
      if i == k:
        v = upper(j+1, S, -S)
      else:
        h = k-i
        m = B.rmax[i]
        u = (h-1)*m-h*r if i else-c
        v = min(upper(j+1, m, u), upper(i+j+1, S, -c))
        v = v*S//r+1
      hi[i, j] = v

    def keep(g):
      a, b, c = sorted(hi[p] for p in g)[-3:]
      return 3*(a+2*b+2*c) >= 5*L

    return [g for g in groups if keep(g)]

  # Unsigned little-endian data: witness multipliers, instruction table and stream.
  import struct

  raw = chunks[-1]
  TEMPLATES = {}
  cursor = 0
  for k in range(2,8):
    count = raw[cursor]
    cursor += 1
    row = struct.Struct("<" + str(3*k-2) + "H")
    TEMPLATES[k] = list(row.iter_unpack(raw[cursor : cursor+count*row.size]))
    cursor += count*row.size
  length = raw[cursor]
  table = struct.unpack_from("<" + str(length) + "H", raw, cursor+1)
  data = (table[i] for i in raw[cursor+1+length*2 :])
  from fractions import Fraction as Fr

  def inverse(X):
    n = len(X)
    M = [list(map(Fr, row))+[Fr(i == j) for i in range(n)] for j, row in enumerate(X)]
    for j in range(n):
      p = M[j][j]
      if p <= 0:
        raise ArithmeticError("not positive definite")
      U = [v/p for v in M[j]]
      for i in range(n):
        q = M[i][j]
        M[i] = [a-q*b for a, b in zip(M[i], U)] if i != j else U
    return [row[n:] for row in M]

  @cache
  def lengths(k, cuts):
    out = []
    g = 10**10
    for row in TEMPLATES[k]:
      a = list(map(Fr, row[:k]))
      nu = list(map(Fr, row[k : 2*k-1]))
      t = row[2*k-1 :]
      l = [Fr(v, sum(t)) for v in t]
      if min(a+nu+l) < 0:
        raise ArithmeticError("negative multiplier")
      U = inverse(
        [
          [a[i] if i == j else-a[max(i, j)]/2 if abs(i-j) == 1 else 0 for j in range(k-1)]
          for i in range(k-1)
        ]
      )
      A = nu.copy()
      A[0] += a[0]
      B = [Fr(0)]*(k-1)
      B[-1] = a[-1]

      def dot(x, y):
        return sum(u*v*U[i][j] for i, u in enumerate(x) for j, v in enumerate(y))

      V = dot(l, l)
      α = dot(A, l)/2
      β = dot(B, l)/2
      C = V*(dot(A, A)/4-sum(v*p for v, p in zip(nu, cuts[1:k]))/S)
      D = V*dot(A, B)/2
      E = V*(dot(B, B)/4-a[-1])
      out.append(tuple(v*g//1 for v in (α, β, C, D, E)))
    return tuple(out)

  class Extended(Grouped):
    def __init__(self, k, b, cuts):
      super().__init__(k, b, cuts)
      if not self.valid:
        return
      self.ext = []
      self.extension_cache = {}
      if not selected or k not in TEMPLATES:
        return
      r, t = self.box[2:]
      cen = (r+t)//2
      a, c, f = point((self.box[0]+self.box[1])//2)
      x = cen*a//f
      g = 10**10
      for index, (A, B, C, D, E) in enumerate(lengths(k, tuple(cuts))):
        N = C+(D*x)//S+E*cen*cen//S**2
        rho = isqrt(max(g*g//1000000, N*g))
        # Affine upper bound on the radius by AM-GM.
        d = D*g//(2*rho)
        e = E*g//(2*rho)
        h = ((C+4)*g+rho*rho)//(2*rho)+8
        self.ext.append((A, B, d, e, h))

    def extra(self, z, x):
      if (z,x) in self.extension_cache:
        return self.extension_cache[z,x]
      norm = isqrt((z*z+x*x)*S*S)+1
      g = 10**10
      r, t = self.box[2:]
      lo = []
      for A, B, d, e, h in self.ext:
        w = low(self.ang, (B*z)*S-d*norm, B*x*S)
        u = e*norm
        p = w<<22
        v, vt = (p-u*r)*r, (p-u*t)*t
        if vt < v: v = vt
        if u < 0 and 2*u*t <= p <= 2*u*r:
          v = p*p//(4*u)
        lo.append(((A*z<<22)+(v>>44)-h*norm)//g)
      self.extension_cache[z,x] = lo
      return lo

    def lower(self, z, x):
      h = super().lower(z, x)
      if self.ext:
        h.extend(self.extra(z, x))
        h.extend(v//3 for v in self.extra(-z, -x))
      return h

  def apex(u, v, a, b, d):
    A = u*b
    B = v*a
    return (A*A+A*B+B*B)*S**6*d//((a*b)**3)+1

  def above(H, G, u, v):
    # Upper convex envelope of linear endpoint lower bounds.
    a = max(H)
    d = max(G)
    if a <= 0 or d <= 0:
      return None
    i = H.index(a)
    j = G.index(d)
    if G[i] == d:
      return value(u, v, a, d)+1
    g = G[i]
    h = H[j]
    hull = []
    for p, q in sorted(((l, r) for l, r in zip(H, G) if l >= h and r >= g), reverse=True):
      if hull and q <= hull[-1][1]:
        continue
      while len(hull) >= 2:
        (x, y), (z, t) = hull[-2:]
        if (x-z)*(q-t) < (z-p)*(t-y):
          break
        hull.pop()
      hull.append((p, q))
    l, r = 1,0
    u0 = u
    z0 = a
    s = 0
    for (a, b), (c, e) in zip(hull, hull[1:]):
      L = e-b
      R = a-c
      z = a*e-b*c
      U = u*L+v*R
      if z <= 0:
        return None
      s += apex(u0, U, z0, z, l*R-r*L)
      l, r, u0, z0 = L, R, U, z
    return s+apex(u0, v, z0, d, l)

  def pair(n, H, E, P, C, target):
    L = len(H)
    ds = [0]*L
    v = 0
    for j in range(L-1):
      a = H[j]
      b = H[j+1]
      A = C[j][2]*b
      B = C[j+1][2]*a
      den = (a*b)**3
      v += (A*A+A*B+B*B)*S**6//den
      ds[j] += (3*A*A+2*A*B+B*B)*S**7//(a*den)
      ds[j+1] += (A*A+2*A*B+3*B*B)*S**7//(b*den)
    if v > target:
      return v, v
    t = [n-abs(j-n) for j in range(L)]
    X, Y = P
    U = [0]
    V = [0]
    best = 0
    # Trim ends with no possible gain over the baseline.
    candidates = []
    x = y = T = 0
    for j in range(L):
      du, dv = U[-1], V[-1]
      useX = X[j] > E[j] and ds[j] > 0
      useY = Y[j] > E[j] and ds[j] > 0
      if useX or useY:
        candidates.append((j, x, y, T, useX, useY))
      x += ds[j]*t[j]
      y += ds[j]*(j-n)
      T += ds[j]*E[j]
      if useX or useY:
        i = max(0, j-1)
        for l, x0, y0, T0, firstX, firstY in reversed(candidates):
          if not (useX and firstX or useY and firstY):
            continue
          f = x-x0
          g = y-y0
          while i > 0 and t[i]*g < (i-n)*f:
            i -= 1
          a = f*(i+1-n)-t[i+1]*g
          b = t[i]*g-(i-n)*f
          if a < 0 or b < 0:
            raise ArithmeticError("ray ordering")
          if useX and firstX:
            gx = (a*X[i]+b*X[i+1]+n-1)//n-(T-T0)
            du = max(du, gx)
            best = max(best, gx+V[l])
          if useY and firstY:
            gy = (a*Y[i]+b*Y[i+1]+n-1)//n-(T-T0)
            dv = max(dv, gy)
            best = max(best, gy+U[l])
      U.append(du)
      V.append(dv)
    return v, v+max(0, sum(s*(h-e) for s, h, e in zip(ds, H, E))-best)//S

  class Sharp(Extended):
    def __init__(self, k, b, cuts, I=None, angles=None):
      super().__init__(k, b, cuts)
      if not self.valid:
        return
      self.extraoff = {}
      self.prefix = {}
      for i in range(1, k) if I is None else I:
        bins = []
        h = k-i
        rr = self.r
        lo, hi, _ = self.vect(1,0)
        xl, xu, _ = self.vect(0,1)
        c = high(self.ang, S,0)
        step = S//(128 if k == 5 and angles is not None and angles[2] == S*50//100 else 32)
        for t in range(S, max(0, rr-step), -step):
          v = t-step
          if v > self.rmax[i] or t < rr:
            continue
          t = min(t, self.rmax[i])
          z = max(lo[i], v*(i*v-(i-1)*S)//S)
          if angles is not None and i >= 2:
            z = max(z, v*angles[i]//S)
          Z = min(hi[i], t)
          if z > Z:
            continue
          X = max(xl[i], -isqrt(t*t-z*z)-1)
          # lower cos from tangent family
          u = h*rr-(h-1)*t
          if h > 2:
            for s in (-3800, -2180, -440,950,2450):
              A, D = normal(h, s)
              u = max(u, (rr*S-A*t)//D)
          Y = u*S-max(z*c, Z*c)
          if self.slow or Y > 0:
            X = max(X, Y//(self.shigh if Y >= 0 else self.slow))
          H = min(xu[i], isqrt(t*t-z*z)+1)
          if X <= H:
            bins.append((t, z, Z, X, H))
        if not bins:
          self.valid = False
          return
        self.prefix[i] = bins

    def values(self, z, x, labels):
      raw = super().values(z, x, labels)
      for i, j in labels:
        if j > 0 and i in self.prefix:
          key = (z, x, i, j)
          if key not in self.extraoff:
            rr = self.vect(z, x)[-1]
            self.extraoff[key] = max(
              upper(j+1, R*rr//S+1, z*(Z if z >= 0 else l)+x*(H if x >= 0 else L))
              for R, l, Z, L, H in self.prefix[i]
            )
          raw[i, j] = min(self.extraoff[key], raw[i, j])
      return raw

  def set_angles(cuts, b, k):
    c = low((point(b[0]), point(b[1])), S,0)
    if c > cuts[k]:
      return None
    return cuts[:2]+tuple(v*(8*b[2]//S)//8 for v in cuts[2:k])+(S,)

  def set_B(k, b, cuts, cls, groups):
    slices = set_angles(cuts, b, k)
    if slices is None:
      return None
    if cls == 1:
      return Grouped(k, b, slices)
    J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
    return Sharp(k, b, slices, J, cuts)

  @cache
  def choices(g):
    k = max(i for i, j in g)
    Q = max(g, key=lambda v: (sum(v), v[1]))
    R = max((v for v in g if v[0] < k and v[1] > 0 and v != Q), key=lambda v: (v[1], sum(v)), default=None)
    if R is None:
      return keys(g)
    L = list(g)
    L.remove(Q)
    L.remove(R)
    return (Q, R), shorten(tuple(L))

  @cache
  def keys(g):
    a = list(g)
    Q = []
    for j in range(2):
      h = max(a, key=lambda v: (sum(v), v[1]))
      Q.append(h)
      a.remove(h)
    return tuple(Q), shorten(tuple(a))

  def plus(B, n, t):
    C = rays(n, t)
    last = None
    v = 0
    p = 0
    for z, x, u in C:
      lo = B.lower(z, x)
      if last is not None:
        best = above(last, lo, v, u)
        if best is None:
          return 0
        p += best
      last = lo
      v = u
    return p

  def pair_bound(B, g, n, t, p, select):
    C = rays(n, t)
    H = []
    X = []
    Y = []
    E = []
    (q, r), bg = select(g)
    for z, x, u in C:
      h = B.values(-z, -x, bg+(q, r))
      e = max(1, max(h[a] for a in bg))
      E.append(e)
      X.append(h[q])
      Y.append(h[r])
      H.append(max(e, h[q], h[r]))
    V, U = pair(n, H, E, (X, Y), C,8*p)
    if V <= 0:
      return False
    W = min(U-V, V*3//5)
    val = V*(4*V)**4//(4*V-W)**4
    return val > 8*p

  def grouped(B, gs, n, t, select=keys):
    p = plus(B, n, t)
    if p <= 0:
      return gs
    out = []
    tested = {}
    for g in gs:
      q = select(g)
      if q not in tested:
        tested[q] = pair_bound(B, g, n, t, p, select)
      if not tested[q]:
        out.append(g)
    return out

  def stage_tests(m, k, d):
    t = {11: {2: 6,3: 8,4: 11,5: 12,6: 9,7: 7},10: {2: 6,3: 7,4: 7,5: 5,6: 4}}.get(m, {}).get(
      k,5 if k == 2 else 6
    )
    n = (
      12
      if d <= 12
      else 15
      if d <= 14
      else 20
      if d <= 15
      else 23
      if d <= 16
      else 26
      if d <= 17
      else 34
      if d <= 19
      else 42
    )
    return [(n, t), (n, t+1 if d >= 18 else t-2), (n, t+2), (n, t+4), (n, t-4)]

  def check_code(B, groups, m, k, d, j):
    if j == 0:
      return captest(B, groups, main)
    if j == 1:
      return captest(B, groups, more)
    if j <= 7:
      n, t = [(8,7), (10,3), (10,11), (14,5), (14,9), (14,15)][j-2]
      return test(B, groups, n, t)
    n, t = stage_tests(m, k, d)[j-8]
    return grouped(B, groups, n, t)

  def make_B(k, b, cuts, cls, groups):
    if cls == 1:
      return Grouped(k, b, cuts)
    if cls == 2:
      return Extended(k, b, cuts)
    J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
    return Sharp(k, b, cuts, J)

  @cache
  def earlier(cuts, d, k):
    for i in range(2, k):
      success = False
      for c in range(cuts[i], S, S//128):
        v = upper(i, S, min(c+S//128, S))
        if 3*upper(d-i+1, v, -c*v//S+1) >= S:
          success = True
          break
      if not success:
        return False
    return True

  def addon(B, groups, m, k, d, j):
    if j < 8:
      return check_code(B, groups, m, k, d, j)
    n = 12 if d <= 11 else 15 if d <= 13 else 18 if d <= 14 else 22 if d <= 16 else 26
    t = [3,5,2,4,7][j-8]
    return grouped(B, groups, n, t, choices)

  def collect12():
    groups = defaultdict(dict)
    if len(trees(12)) != 4766:
      raise ArithmeticError("twelfth tree count")
    initial_count = arm_count = deep_count = 0
    for idx, t in enumerate(trees(12)):
      p = parents(t)
      paths = [[]]
      for j, u in enumerate(p[1:],1):
        paths.append(paths[u]+[j])
      h = list(map(len, paths))
      m = max(h)
      if idx in (4309,4601):
        mode = 2
      elif idx in (1677,3151,1782,3253):
        mode = 1
      elif m >= 9 or idx in (
        285,
        508,
        630,
        685,
        706,
        713,
        716,
        717,
        889,
        1097,
        1216,
        1268,
        1289,
        1296,
        1299,
        1300,
        1529,
        1576,
        1596,
        1603,
        1606,
        1607,
        1721,
        1740,
        1747,
        1750,
        1751,
        1797,
        1803,
        1806,
        1807,
        1818,
        1824,
        1827,
        1828,
        1832,
        1834,
        1835,
        1837,
        1838,
        2064,
        2186,
        2241,
        2262,
        2269,
        2272,
        2273,
        2417,
        3289,
        4705,
      ):
        mode = 0
      else:
        if common(p):
          initial_count += 1
        elif tuple(p[1:]) in (
          (0,0,2,3,2,5,6,7,8,9,10),  # 3+8 with a shared first edge and a leaf
          (0,1,2,0,4,5,6,7,8,9,10),  # 3+8
          (0,1,2,3,0,5,6,7,8,9,10),  # 4+7
          (0,1,2,3,4,0,6,7,8,9,10),  # 5+6
        ):
          arm_count += 1
        else:
          raise ArithmeticError(("uncovered short tree", idx, p))
        continue
      deep_count += 1
      trunk = max(paths, key=len)
      for path in paths:
        d = len(path)
        if 3*upper(d+1, S, -S) < S:
          continue
        if d < 4:
          raise ArithmeticError("short mark")
        if mode == 2:
          nums = (50,62,74,87,98,100) if path[-1] in trunk else (59,70,100)
        elif mode == 1:
          nums = (57,67,79,90,100)
        elif m == 11:
          nums = (13,4,6,10,14,15,15,15,15,15)
        elif m == 10 and h.count(m) > 1:
          nums = (18,9,21,38,55,70,85,100)
        elif m == 10:
          nums = (20,20,34,52,68,83,100)
        elif m == 9:
          nums = (29,40,65,79,100)
        else:
          nums = (36,55,75,100)
        cuts = tuple(S*u//100 for u in (100,10)+nums)
        if len(cuts) <= d and cuts[-1] < S:
          raise ArithmeticError("insufficient thresholds")
        for k, v in enumerate(path,1):
          if 2 <= k < len(cuts) and (mode != 2 or earlier(cuts, d, k)):
            g = lab(p, v)
            row = groups[mode, m, k, cuts]
            row[g] = max(d, row.get(g,0))
    print("Twelve labels, common, special and path checks", initial_count, arm_count, deep_count)
    print("Twelve labels, profiles and groups", sum(map(len, groups.values())), len(groups))
    if (initial_count, arm_count, deep_count) != (4644,4,118):
      raise ArithmeticError("unexpected distribution of twelve-label trees")
    return groups

  selected = 0

  def check_row(mode, m, k, cuts, row):
    make = set_B if mode else make_B
    apply = addon if mode == 2 else check_code

    # New. End the inherited traversal as soon as its original list
    # is exhausted. Any new profiles left in this box must pass here.
    def terminal(box, d, gs):
      nonlocal selected
      if not gs:
        return True
      if any(len(g)==12 for g in gs):
        return False
      selected = True
      B = make(k, box, cuts, 3, gs)
      if B is None or not B.valid:
        return True
      gs = tailcap(B, gs)
      for j in (0,1,8,9,10,11,12):
        if not gs:
          return True
        gs = apply(B, gs, m, k, d, j)
      if gs:
        raise ArithmeticError(("unresolved extra profiles",mode,m,k,cuts[2],d,box,gs))
      return True

    def rec(box, d, gs):
      nonlocal selected
      gs = [g for g in gs if reaches(row[g]-k, box)]
      # Stop with a proof for every extra term or continue the traversal.
      if terminal(box,d,gs):
        return
      token = next(data)
      cls = token & 3
      selected = bool(token & 32768)
      if cls:
        B = make(k, box, cuts, cls, gs)
        if B is None or not B.valid:
          return
        gs = tailcap(B, gs)
        if terminal(box,d,gs):
          return
        for j in range(13):
          if (token>>(j+2)) & 1:
            gs = apply(B, gs, m, k, d, j)
            if terminal(box,d,gs):
              return
      if d >= 23:
        raise ArithmeticError(("unresolved path", mode, m, k, box))
      for child in children(box):
        rec(child, d+1, gs)

    rec(start,0, list(row))

  checked_groups = collect12()
  inherited = {key:row.copy() for key,row in checked_groups.items()}
  used = set()
  count = 0
  for (mode,m,k,cuts), row in checked_groups.items():
    key = (mode,m,k,cuts[2])
    if key in EXTRA:
      if key in used:
        raise ArithmeticError("ambiguous row key")
      used.add(key)
      for depth, tags in EXTRA[key]:
        g = tuple(sorted(tags + tuple((i,0) for i in range(k+1))))
        if (len(g)!=13 or depth<k or g in row or
            any(i<0 or i>k or j<1 or i+j>12 for i,j in tags)):
          raise ArithmeticError("bad profile")
        row[g] = depth
        count += 1
  if used != set(EXTRA):
    raise ArithmeticError("unused extra row")
  for (mode, m, k, cuts), row in sorted(checked_groups.items()):
    check_row(mode, m, k, cuts, row)
  if next(data, None) is not None:
    raise ArithmeticError("unused path instructions")
  if len(trees(13)) != 12486:
    raise ArithmeticError("tree enumeration")
  extra, left = extend_profiles(trees, parents, lab, inherited, common, S)
  if extra != 117 or len(left) != 397:
    raise ArithmeticError("initial profile count")
  if [i for i,p,v in left if common(p, True)] != [4677,5809,10887]:
    raise ArithmeticError("unexpected sibling test count")
  left = [(i,p,v) for i,p,v in left if not common(p, True)]
  print("Inherited checks give",len(left),"trees. Extra profiles verified",count)
  def depth_four(items):
    # Additional direct probe for marks at depth four. No archived choices.
    nonlocal selected
    selected = True
    cuts = (S, S//10, S)
    by_tree = {i:(p,v) for i,p,v in items}
    witnesses = {}
    for i, label in FOURTH:
      p, live = by_tree[i]
      path, = (v for v in live if v[-1]==label)
      if len(path) != 4:
        raise ArithmeticError("expected a mark at depth four")
      witnesses[i,label] = lab(p,path[1])

    def visit(box, depth, gs):
      if not gs or not reaches(2, box):
        return
      B = make_B(2, box, cuts, 3, gs)
      if not B.valid:
        return
      gs = tailcap(B,gs)
      for choice in (0,1,8,9,10,11,12):
        if not gs:
          return
        gs = check_code(B,gs,8,2,16,choice)
      if gs:
        if depth >= 14:
          raise ArithmeticError(("unfinished fourth-level test",box,gs))
        for sub in children(box):
          visit(sub,depth+1,gs)
    visit(start,0,list(set(witnesses.values())))
    left = []
    for i,p,live in items:
      keep = [v for v in live if (i,v[-1]) not in witnesses]
      if keep:
        left.append((i,p,keep))
    print("Further marks excluded at depth four",len(witnesses))
    print("Final tree and mark pairs",sum(len(v) for i,p,v in left))
    return left
  return depth_four(coupled_routes(left, lab, checked_groups, S, upper))

def certificates():
  # Numeric choices only. Each record begins with its two-byte length.
  raw = lzma.decompress(base64.b85decode(b"".join(ARCHIVE.split())), memlimit=64*1024**2)
  pos = 0
  while pos < len(raw):
    size = int.from_bytes(raw[pos : pos+2], "big")
    pos += 2
    yield raw[pos : pos+size]
    pos += size
  if pos != len(raw):
    raise ArithmeticError("incomplete certificate")

ARCHIVE = b"""
{Wp48S^xk9=GL@E0stWa5C8xGsBn&k<Ks5({{R30X*!+05lIxxdM~T+9Qj=)4i!Mb2bKN6*QQz>SyxH-UOi2#ggr(sxPE9U=fxYzDzu)(Bx3u%A)-FTqU5FXBNw4YB}m#n$Q=23`oRMcJU5!FfPZB2_Is^#q$OG#
?28h)iK>3$YDiV59`O0Uk>XmdyceD8L%_TBk%_g-5_jkkg7VRKwVP)L5!(SOk?LsY5r)KTm>t^;it9%m1nZ$g3A!NpBXwmB5JLdGbZAw?P9FV**YzVb@3@u?LDRt8m^bE_K5J+B<+RTRJ}vl(Ngb{}KT6?f>P${L
0)PYY6At?#ev8L=8H9N5{;M>5FAw#to2OaicW{hZHw)AO6B6&>MKJx0O;%t68-xe3=;XXjA3p8He|f9F4x59Z`(mI(Jvtm}k~nHn1#vP36CY~`7*qdmP{d4EX1#vY5U?egb<B+xHBrWl7(l>qxt-=#CUo#-lfNb?
J;<t}AoC9ybUtd>TDxcuyQGx?FhT<D|3e#gST~pfSBw85%(YH5FzeE^;UyEXeWvKzj-ET0xKXAp{}wMcw6mc<M}M3q#Dui=+$=qLhp!d&zfVI4v-$8=y?}=YrZ9&Z^8nDY4LSS30%i+(R3MI1)b}RxiIz`tp|9Zc
CrtnO(mJTI72Zn4yd>iXvSM}D4@^R9%V&57pT$uPGkvMtv311fdnJ&Fs$c%~)E#OOas8m^B(wHk4yB;eCNV%4=#jhjKP3+%1xGx0&%|74Bn%#Oya;1RFWpeX-^@RTtAycS!%J$o7BW#~^tOTR+lve}asT^Q3nV%V
Dsu6=8bO4#yISVpZ;HNjX2r>$CmiD2>No(PxBsQGJ$(@0VDUV*ST>tF&>y~GY-XlLe0#z1P&H6Z0@O8neE~837m{g#Z7L#?y|{;Ta<mG0960B5%dzV%@8C}a^hr@)FTnC(_PkxcP(Bc|W$#Ys^LoH1ApcPMwcAbj
m7W=@%(c@g7!j<j9_s;ntY4rsN!mUhE-eI}MoNo31sgIy(O71KQ7c$b1aE+=<Kem>1l6t;rc+>M<K(&&c+=Kh(3=R2_$ft<&YG8%(4)v<YZQXW&cI+4T00MEE=Gndaj%kj{)70`C!F=5YmP}U?vOVFy#wP_p|S?F
^XM9<XQ|$jz!}(lO04H=<@oGEqtVP#N&s(u*VFlR<UPjp#FJA0_$08E=|GV$E(yxC6glSgT7cAwByv`31<Ju8{#+E0Q}bkA40rr8VW&C@=p7z1`LST{>yUVg0Rhxsu?xKwaRW?I?d+DVA6&U_T4sB61PV9M4(r&v
SwT!*#7UQXfP`AFt`HBt;jV7?b}DC#$ppWx)I3^!u5_-e0q;t+bh<`5)>yA8LP}HgOM2L$nkvjNz<Y>9&9jpR&^Xu33@(tY6y1=9bt<-85J<=iAQ=-4S0!9K7!NhXlMfkdx0)Qtz2kZ=9LiFNF|EK+BzUY3HRePS
4S(r;4^{zPcD#i=Ek6iadiE-u4nVjZf056Y0m&RH5y{<4YucCLlfpAT-7A);EP$de*YkO})j!4trBT2dnaXNNH@W?2aT>i0*|iWBDQ}wleJNbM9=8dSFNf^1{>_6JA;QNozxCOXTSV!f3t2?DDKY)&-0O;}w=?fR
?=anSF67C~_`y9wJEQq}NK3VjQ3H?GZO`qW*z7o)wS=|Mrh$;x=sn<MH=s&ztVzM;C4->-a`N_8KfhzK-^KFLA1=XoWM0lBRU!qkWs_V3GY9>I-ZS_*)_*o7qhqNS(#k;os7&hbQ0J()JE@%HHu>=uOLYagqdmPC
m1|K6K*4*{q@&}#$MM|vXE>%+?-R|Be)#BowouCO29&YMB>Mn1%C`aDxIDKlik@p~zF4ucsU~)p>PX5Yf386NJHj6*ux4xa*Vf+=`9+C8p3D_Bvq}I?c>9t%eRGfbSCpY6^_H61*j#P;mDNj)YcF=A2crnaf}|D!
PI5a8P#O;T6h>-#_HE-qw@B!Kxhs>2)fHC~)e{g}#BH<@Bc<vQOq}Gv<;R#-&jg<=S0Ly|M1W~18RIq)66>G6OWh9l2o^E_4wBa||A4mY*0nXpi&YVvICI%z>gJcuCo3=4YhxspM~4CKgGQnqMG<YXwqTn@@ZI*R
)!rF`&MIgD-OY~d(4-N57N7P>aSx#J-DdUnL$BORJ$jeyN&zG%kK_4|_QmO@P?;5VS!#o=(@b^vF8~<Pm@I+@fcgn!lh9m;9d|fbzn00ucHlTyP1jd1oOq={^b=2lH3L5n-0W-D53?=Ds_t3pHnAGxRlqi%5&N8{
<^!EUTtzaP<U9UFp@Rh+(^O%=bt$1J2@zEzG*t`>sfwKJ>=**`D03TTBy_LID6_kAwMV^JQHQRWdZ{8;&SoAJ6tGT-X-$k1%fDTUtOzD*O7`yyW0cF+{lQSCo)~bY={AP*r8XF++Z2C~4BlM*6NkHG5qKO47&r%E
aHmGdj6i2I2p3CbyTiMJJs(5WjM=Q;6x?!W3PVuZX=e(Q(k#{3@&R<z&S~Q-3lPDZ`O*9-sEQ;7byH3Z25Oc3cP%qg{a@ub0tSb|-i~pMZI_0epV?$FC{!nHv=}ap0OcaiOK>(XS~>RAKgbi%rB)c>ohW8lrQ77e
j7jjPtPI7b62LB;YeFUIks_(_%^<-7s;Wcm<g&xj26b=ty-asu{{*e#u&!i2aLTHJRqyNYvvELq2Dt%MFipNA^IjLqfxtH_ZbTvy30YD9$H^l<ayLyFv~X^(XlsuPa{Xs9ks}bDD#9PK%cxQ(`Is<$MSo`ZG)}{>
DI(QAVp7f!EBT6i)My(BQ3VWLqU<ZDF@L;LlEy=lda>e|!Hok!eS5v51W9U}Q%U-tqYt>8U1<9|;Gb!Z%f79dlx*|h$i+%1K4tole4}V&37T{j5>A9cxKoIRsjkLMfBRczW4Aq9mc2<-5Jdc0%3W+i@U-jSs+Jz$
!fH4LSL&s|G{#j*c3hFpN3mC*4xL=4dOA_>(y=~#yMO!}WNfP2eQSeq(&P1my+)F><l*N$?nA>XH}{cWXGL-YFDRbYCse8te6@D>6gyOhK{m|?(Pr4uvMk<?6GPCQy~ShZ((BwuJ@c~6A!r&lJ!b~&TwP#t65)3M
1~Y-inssIM+)<IdFOf2xNy{{7+cdu0uDf1VE5_Fkc@7{bWPbD-N`@AsWAGLRB3EzE00Oy@n?$z8O2dYxA&h9oULGi<JgQcSV1tT2tYC!BXiHa&GCGWNStndw-MVYgg)(zJKT=ttj$OV0L#AzJ2g(l&)j*o4eE?AR
L^<v~9M-6gMoaC(Q&jOAA|_D)g)Bon;?BgDv2QIz;3rsVu%rHTA}ny{D)O<2=?*!%&pWLs))vzXtH88?8SVm=7_bs)ZLbf)azGW%@j47^x+0WLhe9=*Uv~|mD(c-Y<v{T8bel6oFlyH|u7IhCSM-y-vuDXCBPGTN
Sfy*r)r#=2q*Jfd)g7?UO#eT~aIQx-e^g(*Wl{BT#Q@74CSNp;|1#Q*_D?#4;!#RMS`obPkR90(7&a<}Ny(I%GZMe1??;}Y7x7S9NZ|_gCO3lrQAzm5Tstqi-!+tA;bA~0pEl7hPWOmuiU=u(S2spcM%ZUptlA%5
5_2ErUB?ZL?n7P$(=D9RG+^g^3@0ywT3uD4ROb^e-NK_u{9`|%EexzhX^o>K@96>8^xna7&%EQK?VBLD?OSC86Cp=K`@&eFc?pB({OLIia)?xkEQ{ScZ5CrBB>#990ovGiRr-t2WBHvK=3H=1Bg<?vJ`11eS#%8|
{`M}clpy9(Tt`y+SiLt3I=>V9;67Zj0&bZ;Bz=~3wtT9e7V39|q}q3q1m4&`6Z!0SS5-+Z=Nq9=+Ds$ds6ZO%e2l$^VGnMP()Wyzokd1kI6xXDc(rvc<F=)5@iYrc6cO&Kp&2H`!_u^66`q(;aCm`yqkQRN$ow2n
#5rv@ETf`1+sZEPYu*|0Z$Q)5=4A8!EOI53ch3K_O5OBGIp8)+NK&u_QVk9wpk2+<bGd@751pfHvZ^hQ0936$S$`F;0*gWtEIC$osy*fIGKN-cOc^4?j05n*`0L_!p5xHjhpnlVMvK<W4VT>i3>%>g*Z|j7M<}+m
$>E_amL1<sOoOP8%=h4w-<fG`&1*_j!zA3jZboLGaYb~jsKzVe1n^doEAku*J}yyn4!wx90L6p2=H`M6cTD(72;N<y=%7PD12wmTKZU-9_wq`yffis#A{1lW8{3RqxgEKtkxjwhLis#Tx4r(Abf-9bFdJMBxrYQa
7qDXrD`FK*P|d%23XZ-_9D*5V<;|UJc`~!K_sqt3;pMPoLe_gPSI*5NAQse}^!F2sZ{45i?f&RHp);Hj={ZzAO8&+agSIV#{0;xxV~74KMV)7UTU``8Vyyj6vlH?J-xde)jCE$2Alm~fqj-*6?g<jR1LJ@Bu{G#0
W4%EF{cAeFBc9&JES@|1CzE?hpYIOBhw!S>MzQ$OPLVVGZzjBhlK2SNQl!hEnXwJ4XDt~Qr`iM<Y#_E9QzWin=Mzf<Xu9>(;G2$lW%sL?6LR#W#-ZJ+&|@IZKM99_E1*5;m^KgN2?)2nb=@1QpFx?Mu;Cs0Bez%1
wMZV1lvt)Iz0{>Y-1F|601+_!6_8ht>=*1aY1e$!RbFR583oRE@Oy<@g{r$n0^<(1l`C~R3))~P!yGESTR{uTOO3dLRKE7>SipSaP$f6BAfp|D=v~>=C5|3}<=zn^DzOJ}8s{ylFdBv^AfC}^h1>a2D3XjHhkBkF
OKy?rL#^gCRQ5@jQqKTz&<A|5-^Nx6gArt=ou5D$=s2<OovRKG5?-?1%_7(+s_;AQw{Kv{f?zGA_?NhLPbtd}86@$|Smlp2>lCzYpzIeuI)I7QOH_VV?Yfsxj)7E9I*f=w&BOz+&*Ujoqe(4(qVsucjDG2toF<@s
R`$YS*J(^D+8+nzg&#Ec6}{r2Z<-u^hX~3s$mv`KO4V3s(s-AWgF^{>;$ADHEmF?o4*lU@bpw^D`r~CD^2%Wi+-a^@xV(w_pL35V&!NWqyGXK_+#6s91F>TP4jK$#g+_6jLYX8yxRe(uz?lU=cwVcM=S0gjg88Z#
->M&7V(}yN1<aWS#HoiUL06*fjwZP8PAW^A%=5CSXCG#JZ2pP4p=N?eZ+t~#CufH?5n=*KCG$N$v2@oyidl*Vu@`_PEc}4zNrrJsz0pZ%!~z(C@L~+waja;2R0q4zx#ym2JCRZX=f7;q!bZ@~c^T7SaE5WEqf1QN
al<eozZx)rT1?T>QH4z;)VH~n^PwG5F|jBjW)4^)yJ*%fLw+$=QBz;^?_c;YiG6|-EyxB~J+nf|9oWEsvPY6U(ua{jSx@9z^St$=bt$_N-g6@2N&`W{t6)g#(Ed2l812Z>gN2SzUN#8Q4lwm>(WN`4W50X922EC~
Y|g&8lNofJfp;{fX6NC+f`?l6`Fd0)Hm3eb+uyTtqLhLeqPeX`<6e$;Rl4Ys+4IY)0T!GltdAc9PT84hIg*Ne^S!BQ+2Qe*)IKP4MLvdLK}cnPsDZ)iR>70KaGDp3fihxH3(>1e(nMCMFJjAqYA2b5{e#6I>T(Py
D;)E4{~{1=K>UKE7Gl(f<&nl$j+pO~s8>DX)UK+~4q8=*O_G+XK-n!q1(P_K%a@=OhRP8LV+(!&{MIT>hX%!#dq%Nb3a7|o1muM?SJj3b8*@kvwdQ45jXA#mDpVvbiT^bj2<7KTW#t}@L7i6SkFjzEU!-t&hXnN!
@oQqzvPs2TQ8uWeA@SYBN66z0d>?(6+~*#9+=D|IH_-2rEgfb?{Jwg~9UkDnnmI43RzP4V^At|#6>rDl2&xgZe!}rsuXR`X-9~y{3mi1+gSaM-AKGUVy;J+Me*s^<w2FLSC}u|o5q18+Pd2+gQ5K_qT~Qs}k1UNR
Cl1GNvfqA5k9_yb*)EwjbY@>Z?slnx`&gcBC|KDtcm~Iq8A}B*!XSY+T0~#~pa~`;wNNEUx4h(2b>y=T4zp47QCd>sK`Y!KwLnBlnJY#E-ymdKzcZhIqMUaAgY6Kh`r><#jijtJf}7xaAADiwm7MXm!LWPyTBiJ_
<dOokQlvXsHCX-f^NN70@Xa%I3{~^zr5y|3YemzPq4`Dfq)p*dYSGX-o9f&YG37hqgynn0S+OVtiYK?@4qNX|x_6_wZpa!xdvhnGQcZ<-o#xax*SqEA4oqC=qog4n1wJg~ji<tO0{#A)h!(NxZm?EwUM|S#z#;FI
eG$)Lv%p|M=K8`@HDjPrl3Hlo7ILev8b5tsj8)oArfmFvB-3<+;rHCnir0iZWUniuH@eO;WTX@|hDpTAJR^hT4c^+-y|fdrO4-;oj;t#WG!ZOaIjJOizE67x8LUgX53hZop_E%8mts&nH&oF+n!4}wY?W|2$UJhB
ZoAf(<Br3ZAR#vgZ7#jQJLeh@(@0m27Cpz&AWk+4K*jW>M?1{|P8i|`N8b7!5tS~)L%UEZW+($|_USG3<rHJz{;j{y2DX0t-sZT%NK#xc^~a>quF7dM(Y|ij5OxY)iQJUtr%!MC+>3>5ZCP<6pq-V}ZX#G0rqgo$
%c5pe9+@pJ%XYhA`6_<TC@k{=P{@$+>FV~RO|8)=hc!l`Tx|h`2`Di9VKAm|QB9qe@Q=$KcD~7yONC+gJ=|bp@PZ%>`^Zzk6&-4%nHZ|}3K}UQk<1ph2tfhyqbzM$HzA2jrCUKRoz~`f%Uv8TI+FNiYno{H^Q1P0
L7`*$m{ve8(OcFnLB!VN4r+Hk@h`fKEZl5hg2C$EDknm(O{5nek2(DYO0WUZM5k+^4$r-xqO1g+$q{snog*GH?sPc0&m6VtuQ=FLi5R~0P&ViX+Qoe+En_GC71e(oi-?XdY16c$BKh8OS;E=es`sj%TP+AlPpU@E
S=LXdL(Fz8oP<?3Y(St3*XB{b<Z9C)DGDG4i&4tVOr(E|2-`4+ufaw!?;5sB$liGcZ>@3xl<d9lX{3#YKotdS%XPLdZC$n-KS7Z-O0aFCY2+~jzw4CIos`|qua@q>UH_c!zPt#M+-ur|-&QLDa#|%p#(0Id_iW!Z
G?TcR&QxDs^9kEH%j$|0ISp=%&O_Gn;re^|6uJln#DUq<qtBw#O!!Nd0<t2bVLs1#EUiMft@ygXN?^5~N$+EZ0#m<&LRj&1bOYP_w*lvp)6Yw17+aCLei|1pJ^L<luGuyTGVaWPK+%$vbvfzL4rB<xiA;HncX)Id
t+m0FH_lkISdll8Q5cGyb-<4=g;8q>v9ohABDQY^2{bEsHG7juJJ?+eJMB1%rSTcuFA(iB`)~VAt7L5TZ6E4NVuN80Jzm$1J%L(}82uempNzY=o~&l!p+@1OtfQrdh4%nhT!%jK{o5RF5<?nZaWiWjS&eB>XJU^?
k4D(N#nZlo1>vUk=NM~zZ>Wj;$mTk9_lK%||BjIo7l$DQ!*7grF?6?S=*F1B*OZm%qA<93!z@N7QqSXSGG?f|qd|11<N&#f_~K|IN0HmSYzJ{l9{-3rOP%M@PVYp0teT2;h@>k>gKZ0mkr$sTnrb6Ii3g!#Jv47O
oZ<k0#;~&f6|CC2=5;K!y*1-{*L2?ou=+7^&QP?%KBW%2*TZAJ&~l2wKsim15>v1^Y?W!SeT^M1?!RsJnMJ11NecuD+K+r({I)nbHB1w}oHTDwpOG%OR|xI*rVXz$&Ib|>4+ULU>NBIQiCeo<T=Q0-Q_7|+TAijK
F&P)<$>0_;9o{vhr;B_H?7G?&D4%@@FU&`VLJ=9iImQ!v0D)wNt#SI4@M`x#VD^T-RTT%F5ddL@_rRdjRY=GA$v7`kR2(bx7s;E_31QFnU62uadLNENWy#DjG&@!8)wkE7BvT`&3+b(c2t3||2SNX1Xe`ljPp@^e
Idq%6f~Uts5~GtQg1c5xpp2hc%NKajp4(gRRa_j2W6GE;KdiE=Zh2mBqMf8R+#_mpfT<?Im~gm(qzjdlYu~j!f#7L!L-4q5SqL%zv@4-($E$4NN&OUH{c~h%Ld^TIKG6Mr54|K!dwYZ)UQp7GS5ZEeEy;$((7-7H
i1Di0vZU*Pi!b&kbMTUI2FDH|Sva;`r2b&B1|fBEXSme@d}J6wmz<a`%;IToCQDSC7dSs0lA?w7Up1AL_3JoifH(>rZn}8d?Dy;J1SD=L5*t8pTv^)r3$cW6xl%7tQn-9zCzW$<n^to(9#ZNZuWWaMMVou;;8h)e
$sm<QCbuQ9eUT+2n-&OX)3=E}%lNHYtO;!-SgP<23~`B;oRbPX_kK(RVp2Sqi8C!npJ0CCxU*F2NAswemhj-o)=9`InvrlW(+MwSlby&(8Lr19qJ+iTLyvAGiG4Un>kJu)3F+o_-3=*YCWfI$+GjO%&VFhXn%V2C
0r%AFw}Kgvce(EI3;N;6)Gn!0K;7E%4t6_zZ2I{O<9-j|uFyAR!yZcrTCaxWnFboH+)V+|H|q<Pwgx(=Z>eD@9$SiZ#KZi2;{%3^9}NC7R-k<G>q7>fONwq<I~XBXkAMZ2G)TfQ{_|3O=yoK<e`iF41J+4Ci)w~q
n0F6a_RMt4e)(|kURk~!7-umVK+RpcvBt#{(glEJt)N?_C@llu#4@B(4@E7q-ZdylV&2dosm;V+tHxySDQ`l#_@1g^H2*N2pI$}u6Z6}6gCKyv9G8EJ42u#?HnMwp+u#Tjy2svs_|ly<Y|6KaVhf{rST?r!i7RaK
B9|tC6NHEkD&{4Ox+t%+??B!{+ZvM)7MCLEQI|1bQNcIWgZvif|J7{hQix2Vr$@!@^FfCcQ|vysWqd=A7szp?(WYvfDXnT>0UvX#*)Enq%Lgg0BJkX{uchQlpo;HVoZl~Le|KpjMcGiyL<Gs>g3QJsIIK=u?4DmL
q%l5$1892zFR#E*{u-oZ&Y@wE5$LB?NwCg~2Tatjh$PpMG+dm&8N;*N`o=#-i@zNZ%BZjf3dIiXvUEU@2Sks(qeFoXmW)f;cRu2)J9ji!BH$~1aN`k6Uy}fBkq=zP*iuHXSwLQyp<OLe40rduLZ-&5sgfDMMo3KP
XmoXQGjv^D^u_xe>CQz@DX*5-o&$zx89*&{(DZ|iCl3T(L+h@%S1;uhq+{O7kTbC6_#_#&*2<ZtrWhPn5#Zn(!N>*#8{xTVZG}>SxJGY_EsCw1{YEbBke0?esjrtVVgMpTIvEA&4^eNjI0Nto6Jyo0AiZK}P@8Q3
9M<cCwtqnYlNIcicXE~E$W=zP_V?vyH7+zElSO{jOx3g{1uoyt$BV|H+_zF&Upm|4W6(cF>C1~vKxe8^HkSyBdHEk>Nzw-{ORv!dH`h(xcw&sbW^6QE+qVhYV>Yrr>Kf>#Mp((NV;Ysb|M8N_Uh@Hha;O%u>4~r-
RGJ(6q?-r3g+o_^0X@b$j))RBk$@OTO+|tCy10{z!!Ck$dXq#%Nr#6$yb+g3=$}0;yd}wS2~?6|yUk$)(bUfL#W|rmul)+6WOKN`+|sJZ#kx$vh7xc+_0%dKSR`V#HL|-`UD(VUbidYJh}mymUVG7?1gS){KGQ9X
+;<xT5*UXyXuS|IiAshtKtPR;8+gz16tKl0&-BKWf6+Rl4(OhV)L)8_sle$8QPdtSOJFbnEwEemoUL8g>U((Hx7tobvtd*R{E5P&&PI>owu9uElgR8H(f)$F=p!pq*T0AK?e2!KLk%dzgv44deP8{$+_F3CZ`t3t
A=Ml7-IIi#B8DO^rTaU}YD6ZcO)SA$vR*nIm?n`gFehk)0H5^BV}Fk68qIRnoH)=k*qA#r4dR6MYEg;tj9ZJXp}*D_^bZ(EgWodxVHKFRuFo;DWy4#pW<((%oX2}=d|N~MDtH7Qd?o9z&+c}Y06TSGwoW@MR$Bzp
iyi=OuX;Zjcs+UY;)M02#nb{k&v|j+RW7P<hgGnBnZ|A>FkiI*2>f{XvpUOMaqAVlnXfWJ)5u7Wc#L5!3nPx}8uq=C(J`YclsHh>O-^NDeHqhH+6b;+7k)#1mDG{ybDjez0Xv<o$f~-e5v>Ax0Q&Tlm`@D*V8()~
zXp8ax>{5yxahfVE(c({-*OQ^S@??LlWND;MDcDf6p?;b3i^w$GJj#<C@zn60SCt{W<4j(Dy~ot`+)pmnz9&0oj$&DxYG6H>kw-vK=yeqaG4T(#o<_6mLTKVI+j{@<LDBaJ5M*_Blyf<EW${iBEP{WVSg0g6V<+T
47EG{9xZ1$7!WAvrsLpT4?pSkk2cs$qK}0Kd2pHg+2!%4m<O%~;5$^ERIA_OlqMUJE<Nt^*y59|(OVsg|HA9s(m@Zl@*2aD+(MYQaG!be!PJ6Cl`zhTTQKjAc%w*O=d3bW1{QY=uix-&z#yR`SOy&tS=8Y)b9RN5
=?Hn1j(UPnyVR}1xam}2V~q&oD&9_gVT|YL%w*8%+f`%rK@a=MLgyO~ZKuO?Xt_uqFv38E46}Ui6L*1pbs<crkJMT;x;3MWVMd~3f#Zh?#jUt1eV;YP;_sTq*&WrkF>;RSz5?{`l(2~e!AJ(ZMJ*^bpZ|-)?5G+B
(1r;MvA(PzH&VxjsW0!pEh~~;N0yTuTIl}Wg^wFEB$v2FF@F?{nW4NfhmWru)-lcnb~hDaxboim{gF4%VO`c@5`>2E-PBK|DnV_L*S8ovi;HMGi`E2`3?L&4Q`kq#1hR4fgn;B(CUc6al%YOL`gAD%iovEn>UCoL
#JR1ohB|);J)w5j5AO)mT}E!Y@C9BT83CKiZ~xT{b8Zd-8`AgPp{;~vlH@1Hl;od`fyb|?gSI~Yv>Xu&ml8N_b&T=cQ*kg%maNn?MZF;g3Z|T<VXF-c=#i;6s8R0DD%eeid4sRyUGDHFK?%R&FU^(;s;|ZqP)(;c
T7oKuzlCO>Q_zG5u-LfQy~NbZnDPV&^qVe}kC;R;MA1GT13ifL8aNF6gFZtF)s{&x$Rpc9eW3+igS^gt;0prWjnzO~)f|he7ohXi&^S8(F)lEGU-W3d<K_W9P2xqpzmCRK6gj*BvL<ngGVqy8E1dM)K0Mtu%Aaq@
%7mTnr;Zp!`gl~SE_p!NTVMf}sUh=dAfozsp?HCI`R&}(%ZZ8niB!I$GxcH!45nqR(-So<tzcyF7U2E26D9AEiy-{J0?w>btaaB0_9PH0u~EnF?ZS+4_g6bD06SLV&!VA79zlrueP@*FZ3T~(;oaP_<{u;MKRZxj
)x1FA@nHELneM;-IDhB7L$G>iU{a%}L%$XpxjI;NI{k1aW6@pjE)90}B@IEyW>|t*NK+=`YC$=!q(_T;33gm~GcNxMI;7#oo1C4Z7`(F=*tW@x5CXZ6*^T4MJd7vdqZv}db-{(Nxc7b7^V8AC`&;szu=3vJrA>S0
y?M&Uhhe4wyJAEKSzq4P#g)Iq=p>|F9h&Zg6~WlVjQRGA<hwyLzvlD}o!a66<?tllVN5W%@I&Xiv@*+R;{Qj0X=>`VsE-+7foj3b*%b|hN0605DxUT!<1CirZp|YYd)te3z;au`9@ShEu3XlkQ!A#*X&JNhuS;!2
#mkg4VoHc-qTL$&LJHCnedmQguh)X_nhN4H48elk&8w(okUs&roj0RD7#zF0WQStt;qzn-n@@-kt_6aUt#@AM@^-%F_eWk&%YZP@`<nnOG<#XMWxXt@coRc)1vmwIEDY;auiLC-Wgacd@Ib2<`RIn)GI@z*38%*d
zSK_%$-O%kCLg(jn~NH77eisVKRcl&YrU7`aR1?Qfn#CzQc<FEHi!Gq<JEnHSUwzy$yNX+^jzcW7OF&o0j_ucMI0;}_2Qx@30WCsg<VMK-g!}<JP<<Igq4%Mt?gLTsS+gm?%yj7XW!PZ)6gUE4WCF@ehuc!lvyKh
V9RjCH70#A<?jn1=P@-^A!aCG6?$Uu#9aY!5bQ=s+nk{|u~ou<dguXFoDM+dcl*Kok`1#?#Pwvs+a!*m54nR{=yo|_%P^s=s-*XNm&-;V6(FexRUUWi>m35K6+fzGiBZF7Mu**tRKL4jX=*RMOeMO>vs^%I0hM+m
l&fy3<>>cE!muVLxaNyeHPO<v`Mq!$k4rcAv+mDBM8LEOYjOC8HD(CK%&Rs_pf$=Cg9q1fl#LsZZyz*)VVYvI0Q^dJG2F$BzePxBo$m7rnVNjai-?CU-m()@d0^t8kmzk6GG29#pu3kz_r3<Hl)~+v^dilR(*yBK
RQie)2~O6pvivBo?GrI5TGqoMr|$f&Z@`;9k@;SyHU8>|fmZY=2`mukVz%qC1+Z2}XLBdz(@n-4Tk2ZEDZM$jvu{id&5IKw%5F=k+F3P6fZ&uTV8`gE0VUG5*>k_t7%VFR9}=Lgx6X(WdRT`Si{kC4h~WzJmJzKB
o?Xv6(P>p*G_XmxY7y%|UBQPXExDL>e&_<xylGp3WgImrAiG`h01gB0Fy#%VOocLVVg&5T(!kE>&HT8GWlZZ^l_=Z=jJ$Z@pfRE+5@Wwg?cyV*cE)VHk6fFFGYp+sK+UTa9rc-*$h%c&8h6ZHPV(=9Tx{(HhV;SB
A0m*mbqHw2ZfSvJBo9A9G@JS5dxBQQAaRJN)=R7LE3z2AS;V+Tyu8f+^$5PMd-(j4V)|ngFVNU&Y?q#pXli45$B>U%12k+8KqBJ8mmjOX>FAKpUvTMVlTtq}zDn<t?WyQ3P?81+<|>U@{LT&2ypf`J3BT9DzGK7t
`Jk=M7**!tSOwZ;{@K3{i_ZP0lHb*m0N9vzbm2Go|C!@~R<Wnhukj22PRBi%k?M~B^R^!93<yTc>bMGnEbvdgGh=4s&hK#wRbzN*{|oH&ao;bJX%+J&7qSeYV}shUl8fiKdtvP3tQ_?(G!Z*KH7@3=U~8~vp0@;2
j~@DYMKK8Ku9fiCr;l<G|8F`ZpW2T_Em0U7qs5wf4Kr3Esrd|B?J-Fnp%{2v+&xMAs^4?L7CptHp}emZiX;?}J}t6$>7U%kLrVdvuyBP~iWn?*GlPUM+2sCc%2+979}<a>#Lz^SCSmdvUgk{8Yi~T=&kF1?>O{c&
H4^>bnDEK>K0+)0ZR$*!0*VWnOz?&M*ba;$v9hLKqYG2HAJGTf>3b=92nhYR?*@V_UXZS%@wNUQj+Sz#!pr*rOjN9tdV!q31}XDP3KkQ0eZ}OvX=-4J&+3MZZa4JsW5(+2*?f!eG>p5s&W4%yo0u&ZekQ!Jn*o#K
%33lRDBSK4Z3W!F<)wM)T#`29{&EXHmsQIKEi8;e#p72He;c<ynl*<nd`ZQ1ul;d6j+qce8%a<Xs*OGhw67Cx&@SjgJ;-~D!SL<Selh}kT6Pp|HengD2BGW$g{AS#i2Y2@eHlx(@`doYPlPymWqcN9p0_;FaaNt3
1E^ZH|BAOmdV%_mQ`)9Ytlq39TPEH(7{!jv_v6)QkYz#B_&!j)`=vb*NMni$M5Y{{<uT6%+eAsiVH-+VL74ydP8dk?6H9KB*=y+-zJ3#KuY4G0!5vItqNWSV+(5R|GYJGj_srE8Wfx@M1j9jESF?NrMkb{Z38{A^
s71U8gIa|!HQq4<ZYz;)wZ*Klz?5#sk_9A=v<A6k2rnlWT&r5Ob(cGS6F})wFu=RQV7RzG@nusb6^F1G9mtspZ$DuErl}$S_n1$x2mdzyfK43bZXA2;y%fDi8m=87_v_yVF)G@(;_@vQWEscsShKv>I*HeP56<TB
$LVlXkp4`z$145F0+11xyTZJCBk-pY8vterT^iFM$=i7{c_cC<8oTLEurljFg?4&}u~-<&Oi?;qv{NS{YL>ZWAv<UQwm0_Of@<AZ7>POr(-y>R4!TxF2QE^B&FHYtt_u<g9G@2z`IK^c103yxlR4{XV{Alq@Jyfr
9PM#QlclYY2#<c3^paijrC*MHVb-4GWAViXxDhY))pg_17V(>Tuu*Zi&b3ltppLy<56~cY1K99WYVz8jtS8h`2WMH@cQDO5m3mxhQ=pA|3zH)5u?!#(n;-z*bv|UbFVyitFh@`Jo<@mHaJRvjJzhtdN&zD8!3Nwo
$|r2#-SSC(f1V13q69bycjLylqy_Vq?DL*aC0-3_+@EmLl~KAJ%^h|Z#}gyGc%C#+*i%fS4OSn(gyC`+i0C!BP3C23hwJSm-1L%8XkHdZd#xc8y@^#+Asxx&cIijSOb8i?Nl^;Jz1A74cq}VD9~`Q+$r~7#L!(M0
p32);UH#*?g_uL+<?kYk4TQa<%OC7K#&@lMGRMQ_>jC-PjVb;`><}$6u!=f+U!MAsqc_o4?axDS1_e(0F0z#rFdS&zgL3?DETs>tpC1j*sPW&HrQ%))dFjjJRV~d;_UH_sx3bno_|h#c@{{KFnV6eXT%2d`W)1OM
*9N5WQLqNrEb7gWMCn&(Yll@&c^S2rIJZzsr!O&sd&BE6?!<v=_8f4fMFBf%1fB!<UVatK1k_J*fShEg1EkLZfE#hDbmHkYf_^_l0yy2Fefck+ru-3TbVtwa<?n!(AfqZZgLbxSD!Jrb5i8pDGWaA`wcib{h8&A=
;bfrQac`c0uM^g?JJfRVB6b_OqzH7*%{WgT^DZ8{wrDs$tVLr9*c7quVCJ}Xn{G=ycK4MGKRI<t+R$dy_**UAmB+T#R_AC$N$$MYBbp5y4u8T3u6OWa%;oQek2A;ZAs3?*{Pf_c;Bk#&@VMa&1r&`AsmsrWReSxz
lx3RF@dRx7_3MEzR)v%Ku;g)$n0;$4(HIpX%08rHpOo#3ak#J24h3hQ4$O;0O{w5X7;ESyQ0h*;3&T;lJCFR`#S%R?s8X#IUtcB0e=+}c$38aGU(Yyk)|6Pzd<oQyzI*Xv2_|w4n7pn4+_e@Qq(yXDE<5}@X{SKK
VNnfv!TuML{je|46c~UmSF3bRi*KH%t+aBX-LhN}H&ZCV26U-vUvou)^wB1l3h1#q?MaC+zO}(aW+Ky$YB<X)K;R%(A+SCzinNV`CD5qB<#^i2o4gu%vm#ik2MVfM*-PD7|Fo8PZ@PtLNFy<mjuyJ3o*IO^^cpig
rF@WMed8ji`6HG0ZHNewA*LH@81)H$pl#MUOi9_Q=r!v?t5R!a<pfU+{ls?J&}xN@AdOSS4TJMJ^ez1~Ne|P?GFY@w#wJT<j2E{Gyh@4V#lFu$fu!2I@;9(n4=_7^9)Tx@(A{50Z*VX1MLCTMW&dC#BS-9)vjj2l
r#l21sB}<7d4>k|3qyj1y2Os?ELpOq<^gFCxTMSbChPD8cp+=_YC*%QxPdP7=OL)1zp5qwILnRPVLr6T$-6(yBjzy3iR)caMYXgzbn`5DZ)0e;J0(k~C{7AsZuYpjyIRdLXWoiM9urVOXsGxa_Q3yNZGUT3;^k{l
3n)PhX1-_4{{EOzEJO>W2Klg~JtS^7dTLtDRPy93iIEPoTpg5CO6n2w1z;3B?|%-{t;i<xhU`aWI7ozhWIjf$QXXBK!kVyZs3XOE5@|u?BfFI*H7Xv{?N`f}zrY60XDnd1pA!1n^P--t=#x7@Hu(*6X1Jjm@}^)&
pILnw#>!S#)amqHp+G3t)&c8_M=z^QMJs9t4J$)Q?Q!psqN*lUGl;xKPD<vflf2PnI9~35b8v>Z8CZ<BMs&atTkrtTUXe~y)GZ?hc%g$_#xsa*397NIebD=T)_XfcI^di<3g-IWuLR!|hKn!J<`U$!*QQ_v5wL$J
yYO+s=->3wN%p!cE|}y54t+Ul6b8J4SHNI<kf|F{l8BYzssDuNFfo`^+|lj9;EBW|P7H!Q+C0-jWJ2O9F;W2Q+dSfl;Llw3zo|X``M$0MXrE!$=id>s0oHJ%ZJ%9+@T+<oVzO5&ZN!N+d|2Dna<*wPypy=s-1Lq)
+SyMa3NO@Gj@jra#yV7smn~ch2!K3Na>fUwGdM2?J?_;mOT;16OSbviKfvD##292JXwBU8yR#zO4QuY}^s<~%DF7WHbL2=wt4XW-Pq3g_|7$F`C;byL%#D!qtmTxJKj86GB^0I2;Dby)b~%c2K39yhG?<r@^-pD9
;#zGd5D`&d(o~MSk%5U!N$v~9ugW9@f#jjuL+-bWs`;sn6dQ`0_bsDWDPW7Mb`YqT$mp1c_Qx=eaM|M$;icP%vI_0$DRjZih{WIaCy&i=H<y;!RXx|}-<2j?(zhZv)d#sYFTpz3wg~V7CdQZzv}E-{pqAie*3VSp
d?92Zw+Qho&~6spgYmWZ2jZT$T|lv^c3KLSwAA#0d%=??No;};iO^SD{8sh3acJT8;@SQxbR`+|Qdh5)4c$gDrlXblu(-zBJN+*x05xI}j!kwU&_jEnC9F)Z$plLu$As@O+EQo29;tSzLVBpWMxTc@qO*7ZBdAOd
cjF5{ph*r3I)-+;zl9@EIVBtKSi4zb|0<AVj~S$N5lNB@KZ}XntRc%+<rx+;1$hsmNXEdxS7ZqcS^y!K6`t8Na`UGOYo`m|@`+r&ZjkVIZ~eAqW<U85GsVCt6WQE?=bjWyQ+o%QzigqxM<mME4JXU3?6Rn_gI^=9
T`w`)<pDUh<KAL)n_UCrHOca260^Rf;u@Yqv?Psc*5n`j%cv8Kz=wMi^lEpr<+uQ#%z&klR<s_V1)f>_436K)DjT>Mi*sx)v%JAn895tT7t-cY>5VJPB`;Pg$N0hyHLQj1DWUm?>=arl3LrWehN78f@J=e}z?rld
HGFb0^-1J!GBp{YyZwd?fT7}f0IG{{uj=JkQ}kt>9b!`wZb>Y_ewfp_`#IovNOfd~AeqasLosWRbjC)G653c#p={%gFJHbsN_NL}c5z~~x2O4b(#iTe&&Ltp(VYZ8PUt*%y`s+11dDgMWXb6<IrrGqR4ry2!z8G>
kkslzYZOypG7Ma#lH(80X@?b;sk!Ef5J3}QqT1KN!vEWvg%tAJS4Feb%LW>Jar<)y8E9fuA`3b?@x9k%0T@QU)m~$5Rl(a_-0+4=SJbLeY4!}(O6E9(ByH*5LlvaUvb5`7dnviU)={Dby+=}vLHfly#J;?-#V72U
T)-Z4NUpE}*{)@U2;%LRC4uP~jD5KwGWupC8dw78edM1BEBbw3sHA!N$^_kP@f=@czUy`CAH@i~&#j|!{-Kf}!Biro;M9xG4$}z|0|T*_Pgt2a&^1yT;@4b}$xGn&r$qfDPdeS3iyjeh&<dD=*37J6Ylppj6yg_R
Nb)1n;tmcS{(|c5RStH$0I4*3GnpfA$(EIBwZvTbIvGZXSn>fvQ1A*4*ZQ(H=%Hah$`nkE+^Lf=#i^Z($A$f+txb&4$BdIfv0y${Wpe0R<5@jWdMtg{5Y#6=KpBQpl~2toqPqPun-dU0)zr~;3Vu`@TTy7wMdNUI
mmC&4ePti?dO72v4$kMI{hMYaNI=q2-FAk_PUQXIM~@nGfs~4I^&+9){*iRB`(X?Axe3x#dBM*c(-AMrJ~A7oC0|I{L7GY%W1kuKg)6)!TDV9^1RILF=$Q09+Ychq2oQnr`${^v3r9fXeNTA|;WzieBVNUr2Po5*
HkD$IKpZBM{VRcLatC~RK^Q>kp`?v1s0^R#rO>hzbyIAQk_}yDN&-d(2LNtXdMdzBU*yH$brYM`u=$-W1)q?4sDf~B`UcEHV^OnT$l?fFR}Pw`+K(<CFfo$)>0*y<6;sOd+CG>$^sigN9Zl5&Nyt$l%ZGDg%zBRE
0Kd?CSZocvZ}gEpKNbv$IUWZNaC?&0-4wtR*kTJ;v<Dt)&yg^-8_M!GMI$UwRO~ujFXGiFR$>^VC%!2GDCa^yNmt$57H`Y;IsjW(hChd67<3_r1-o@+XSF9cM_b$w`oT*D54`c>5worekeVF%5ua0XhJz}@OVb^0
xDes2`;J6j9S6^m4Ku*r4D0O2(t!|*qM?DZKVl-hCrTLZ+tWJ(06<Dl18k6J9-#U;D+NzDyTa+9+C>tChmG2Cc>3MbA(UM3OW&f=P3CdzZZznvzJQYNKolf@S4x5?57d%#V`-H1+npkl(n1J_JPBj(T@}vhoLc8E
8>WCFD6QjQb{g?~Bwma)JUk|$%sGPPE_!_sL$2~Er~R3<x+4L|U<s#c3HXYlO>-3Y%T+&|L>JgH4e&vG8Z~=RQrvHPS#%@;aCf^J)qCS-I+YenGOV3{#?{I$EERq-x`Hcfidvz!_(-^1qwb_`s`r)YG2Y54egA<~
Rg62OL_y0^q2#DWZXfW@R5Lti-7fB*!*oIIzQ!v82CMn>kO~LE?=N5W><`#cMM#jn<@WS%sJ%;PY#GgY0)^v4dzxGmrfo@4&v_^lxCUB*(;}6)xT0EsEZhJEB130JdtCo3<t;^hn7eD8Z%3oYo-{p{Mr_?N=Zri2
bC88{U5#ebTW$~ukv-WLZ1a~8Nfudr)Y0M}NAL{vyA`h$x#*DpA|GWOpJ@DB;=e|PN05Hs`0WoClLqrm_3<n>;#ig~p|tdcwQ|h3;9iHvT<ggTtT_>_Iqi|@pFt?uX1YoPUpR+$sgm}(+HdCyp|zoZ8@~LzB$5eK
?U3<q!&kX){pB6#Rx%%B^O_>?FM^|vehei30*Z8eQgvH?)~ZCKpe<}?aQWPjU0vN<tQ*shi^$f*hn=x+gFz=}bJ@@u`~T5#YB!=8Ec?LCy?4Vn0^_0Hrao=+ko3XCZ0Zd~NdIna=>fZJl@&-{z_lJqS|8O~``IiP
8vnYM)D*OqjMtU!I$c}5lDEXJ#H?;yz7%R6TTBD=GI%!O1eqXv5=U%kGTceFu_Mr}+PHVsiS(_!+eS7cIv5P7gh%S9cX}<xi&W>@qRz)skf}e>+yu*20mq!_DF1*91MPhf&Qn7n{$Ow47g6(8ON|X4*Vds8K`g>0
+j2PT(M}V@*~M3hm%iK_9t_B~8_@_6*VdfYv)`412M(*bnOPw;Y<nnBJ$E$7QEK8E@*ehhIgwt_s>J~1KUIm$^<7}eOT*=+CDPVPVq)25oqIL&(lXTW7_mF9dRuW|+>+*z?A9Y|MyR2CfrsERK5Ky&i4dyKt(oKO
njb_lDB9IcP196dBUsf}|IF+<I~G(+PP!^?!UMH1w$=FEPDS(o3(piHc=ust=+B_$jv)pVbHE^(X;B%g&8+Mr=c@}^u4`?(D1_d8iZJMG^4xxNc+)J8+9e#ADpe>3OG(SlyXwjAC~YQp!ZDAgDpUVf^EW2A&tB}&
ZmBpS)_>YeVTmF=c@bWd+tdqe<-==ioLy(l4~Mwc;2mBg)X7y3U{*x$=90B}Kad*)7;X|NYc<hNJ0MBO#;WLvZ--~4zV?OgiNCQvo0{Swk4D{F7&IkgSP$($HURio64N9E{8KZkht=lF=1fn1YAa@o(iq$Ai}0F<
RF0b&(Eg->*N{)|LH^;B8@d~nv~V2GDH0y<45h(%2;SR2lb9R8-5sl~cmf3m<(V0nf(#+(_;~YkU6?rcH7mOQatM94o$W$^phRtNa2@Ubmlk^$-<VF^hfszA1S3-du|q}b=ySjlN3~I;#)*yw-(f1~@R%xEP{94r
NAnAR80#b<0jYY|qr30;-Nm$x0Np&2!#(F9FHNdp7hr|}3Iz6!s9FwwO)^sa7n=nVCWaI{(7xkT6E<=skcJmTvzSbw>n2Yp0e9ktg~{hVi9ZNr@9rI>zf-=?g4HNbC9#LOmK7%Dq7{I3Q)#Lb&A?VFO8w18dxS0+
C3_K-dkCtzFzEj*7v<%BVfc}TpYutj7-kj;;4}H1^7+s^c6`iQYmUx4|0g#S%34c~UA4(xkXsgwSJW9T#JcUSnlGY=AX5=0QZux@x$NCpzUogY;8z8tSTFJQP;!SXthtqBM+<9KH@a0!MvlUHxzrnO%M(EXr59Zo
E08qW%%4jH8Xe>-{M0b2K7aU@4};9Hq`p<h!3i=IXJaaV>CTK3%&h8itf}nR$>r0~&s!q;#mI}7+G~VS<j-5|U?vg9^TRl@{`S*zN`}w~zEf=iuoo&Mt?rJ^8OTp!Vw|M^GcVl=_8ho`Cj(veNvAvJ%;}f`_rW6G
_}7VY*G9D4gNQw`w@)*+&WKKSo|NX4!Pn9b&>tmj0-Na~aKDUYBNwdKbUh-XKr1uDRt0|E1i#FbHv<DDV(_sQXrzeIq>`2axER}re@QEkWQyP5uY~~6O^Cf4o6$jd+AqOFqI6Bu<BJ@pk}3Vaki+-?_g%D>C;}sV
(=rd5*U;!D9gWo!hCI87+*IF?(ZmiWYNWWmH*FK{4S|oYNhM(W=32M2p#+qfoG^WeEd<Beb86)QVpCY!G!BH4DPYwVNzg;vP8SvJOpvsa2Y9S9+{%H;dnW4oUr1YQjGIsjDd+}xW6hi4Yb$%w6)Ec&#wOd;BvkKR
4VWcz9Y97@7u5BLwEdG%;$9>@NPOm+Rz4)fd9|88P$DN3X`h)5weLO+68(6K)7**ty&R{FAY%1)Xl+qSJBDBDoGB;!*jlg^FOshG8yAC|z`vAl5pEcmw%e${q3rmWUH&PUa&mxa`I;oSBa#GtNnQ!indtomJ5`@L
%&)5l`MPZVSp<UA2G}wqIWklgHH$roGdonYavLruf}$WT4M2?r!m}M6&-FoGmiM$NzK!9dHUHmBC`9RT{ut2ni^95Jym1EU!~gJs$LCA7OTtUtp)a6?V`kqhj3A+XOq+$iUq)aOzp3AX)*MVzPSepj&8Xoz=E9Zw
>mG}C18h|E_7kXD+YP)5N9q;Ey+KPBEcE-j-ML{$h|>xD!#-enLC<}4BTNft55{_djb8h&GwayMXcaFj`A|`TAgv`FpD$fv-mdQ9_5XWwtx%7EHA>+FZXg>*k~Qa`0<G!$-Z&qIZUa?g1(0&u1P6DgIkmV&@kF^9
@8c+7bzYZE+H6YsD-UKcCfZpw`mlL*EjZ(W?zM+j;Xaw|U9pM2>v~N`^9Vd(kUm-Q;}3w>UL`~ozOC6#+zUq(=FL$Lc6IciEzZj7)Qn-Cu&`rZHw5{?M;)awTJ)ls=0Opac@vi_Ie!it@%M8GKvL@06y~`Thd$#a
9%Rj`E8u%obyBIM@BfaQx#)C(w%ykUv_vt>ZAc`L54X3xU+ujlkcabA@2IkjgtjZap`2(<pU^oXTc#By@m0xb!&GFqZT3@6@)#k4CDqrW<s#s}MW+IsSvRXz#+ldUl2@5wO%kuWfhi4g1)k=f5|SBSc$-m*IEG<@
r?bLco(fkzgtW^E#6ImU4+Y2SgV?}Y_cy8$oyOBAV2faJ%(Nd2*BZ|NIQH5wb&ceu>pis$u9zp{X<g(Z9u(?m*p8usXxLAiUH;NJ)>eQKk`LPEDQwfvG0Sva93su)B0nMV{WR)e9qe@Igz8jh+;O4fU=kjrkXiw@
yLh0i%W@Y1kArBqfNXL5HVdpzH?5E|S%cNgpw_mCU*J@%irCrkz?Wy2c&HOX=+7x@5qj}Vf6bBjsH%&;Dj-s*P0AAkb&Q6rA({c^ryAjmL6u|Bu<yWwsKF!0B~Z@<w`h9OyD^Nup|LpC(+$I3f1PhYerN@1|6-K+
p=qa+IW?y#hg%FkvQi;2yE?-Cf~Z<r-k@o&?b2s&O5Rm(cLU>=*dRrW_NOJBBb)QHqlYs3RwU<#uwW`zfP6udn(fOc!*M~%FV5|#+_m5IkP4iE&gW86pjjm}1<B$KZ3M~6O)rxG*h=9L;1vof974TYC}l@*cL1Jj
8Sn~7zRQ?El5-!Cl=~3>u9jkyzi>(lgT&^-xH~aN94r%LC91`;lzgj#Gw}N734~BMIE_l66j*Hb@nS-EGg03T{JRf-PmB-lb@k4aeGe~-QCfd1ESdjj$jmmzmTT&A2G*+&Am2%dZy}yZ5?wLnxYW)hj(6kRv=-m&
e4}1sL1@D7#NG6kBwIPdaa~sIQQxo?cPBmDTR-3UP<py`M5JTZH}-><9_6m5bk-YPQ80iXEM4KJ;qVVRg1>`g*MKPAXiBPSUd|}vO{rIzzq-NbRx5dpq(>|LkCM0{k#=)Z%`9uV|7Td3opGljR;{cAJ>uMfrh?bc
+Y#^iAz%lcVC~Bg{v3`y0d8hn$_WkW+cTcU#A`6!pnm&W-8c1PFM*^aNOlOcJAUe@L`j(`^30k4kDR4jEQuFf(L=U6tA+wl6*A5(z<9Kg9L}0}AFs+4hPDMUQdlkggVK614*)8fuPJ$wF1EnBEz7i<!i<BSnxjf!
JMoo@4fHhw-RPCnQaY?`G*8wkLzBwd+1q_g`9`G@mSK^3C^_p0i0QZFsYU}T;9eFZ;6e2y1P$OoUSl)V;`v#4x9j}i1FASq8aq$e`v+EOna%gWU_IoizAF-r{D%i6#-DR(>o3OXTa~5_!+o{<&u3_t^}Y7m^k7#i
MGRJh|5|S3^bRuBwVwyocmDch2=d{clf9+v4FjrJHv0<Y(RkSJ!)QGrTI<_GL}s|@Ml%Q({i`IsH@<*;r36)Wap(}poVXV{HvE2I%jChlt{4k#Rbd!4T`0_8@x>ZQKaOjjSWXX8hc_1Xjus~P1{9bPYp)kh4Uv;b
X<aB{`6!Usz8vmECdpIOD)wfO1!Ud7GZZ#E$@A(GNfX!Mv6I-Beei~OV_F7R@<1*mn*JG-5&4PoLRS(C=af;zz%-QWSHKhyV2wO2nmT~aVm7Xf>L%3xQ!BejZM$kb=B2ypXyONL|K6G5<mmjG0#Fxp0>JrTNM560
XB>YVa0$sYDwUowJAj{q#T#Ul!I=3DMBkpGKm>`RbY0fpEOEEI3$)U+2?RqKwl1hEt7VMID}r*7Q5hO{-+WfrKaU_&`4Iwfbco0j7VDzedNk(EQ^5DaM49tIJ7#h8WJq}e#MV<C^=ZbmZzd;qp^@${9-_gaJUlzT
3!tIuMg;;HUVQE#c3TjvvtQ$1o%}8t(z|Xo0KMO^=g(3WW0mXW5B{F$t4<DWk0&bk{DmOx3{DyZv?{w23XV6k6LW*U**GrXIV=D`j`|2eVLu)0Rx{|~nLmo)kH!Pn+}cYfk|2n;c#?s2K#2VzGM|o!ljfef@Gi~g
IKH00EW&<yX2~wEIrsUFVo-$1K~L~yR{mtyGp|>M6qoODY3d(&z<>V3*srLSWF3GW8^c)S-Tb#9gQfu=rKTdcAQzp<g)49uy9sJbeyvCz>AKc<9<os4L=fDS7;Za$2ek`&a;;4bc`NVdAV=9p<OzhPeF!kR(`Q`g
Ir0~bv`6@7rjGKog4*)n^ngr=L5Vr15hmvl;kQvh<YSu$oW3JfOz~<M*9jZE>x&m8Qo3t2s94B{P$xD*>4^wyB`E-eWxJeaFb>dcokD8bI~=>wD$p_?$4`@Ap7SN`g0aOXjx58WVA`H92`N%vSKPtJTLX|Xlae3{
;3{R1I~K4uAx<2IIlHmZr*Gcj#pByGH!%9JHZCJ-f`V;8&^A8HNQi_s7+9C+KB%psyJI``wblvWZ3C>Y@Kqmzz7m1<XNmP&bL;unVSmH^X`VsNr@-)FaQb>G1$9dyuXnaL;8$*eg8ysA@v+Yuc^7Ws7zE}Qhi2xy
HL6XebqmH`1>mN7aoagAAGyypB=~jm&&)R}FCrT@5_rL@Z00=m*j(-exT)}E>xc0}Z1Sg4ZAHXv;stczhnXy{h><aj0B4(<RgaGFo_Tq4&=zKh#p}$^|BUqC^LHLf4w}`H?NF2;UJppX4YThid1OTWNjEbD4+hh@
CFamV4H8A1>wW1M?~3?)D)yyZC?sRhZD2J*S~}7%v(WQ9$d^m$IU<Ml1@ZHgkj;*m05g`Gj5)GH%Ef*DoE?Qf!uvedeAk|7BWKC)wFoJAYln}MJ<3Il-PyOZD|@T6I(HK8U;g{0D9bXz$)cmkG%ZZFkg6FhJVja)
JKAm>C#+VF?mNMNW-doxdNl1A!LtyetUwXo)WvD^AVP;x%bFGRIb?lhcS5wBxSv8E?@d3$!0a)Y>q6PevdOv9YXZ{~Y0Ixw&ZjOoDHu}Ht@ZL8o{h2KyF$yxuIK_;2lD*0Id9ZSE%xZ2sCHLF4Fw@^^*T>O+Ts0&
PS)3cVe&$IbC*Av;)Rdj-fWz$6N{kW`@r1iJMM}VjrDZeuf^u;Z%<3*8qONj4uy<ebqSM~RpKQRhTNP_Lv%$xcqPD5jPfQv8z>B_T-NeBQ-_|$mHyJP61Px-vY8`;&{w7+O!c|%vEm2>f=>l_QLDreT)LLm*2%=6
ji1e)fO|NI+U;q1)FN6oV00g+f=d4Onr&B0j7xv@@O$yTwhfvJ*Wev<hl>iOwz&3Td7T6sxWe|Mpg%AvOoZnYDDrGs>^Il*O}=fPyYvqG0RqQd_g(W?>kyyq19;n&W=R=PX!%`u@9W^{Q!Vy4`p(Deaz2Al&D~05
^`m>CAI{xNN}71*<)Exi3_loK7Cg((tH-<cO_bf`sUeN|hmTjgUZ!w<LntL&9@%SuA#+~s|GupX*e|zN;uf$ubV<{-XZB1=_$U?TDmzU@cjHR1zMF(E?Up*aCTG<>`^%rBr_O?un*Qq0&kHJ${&$1LdFl4^?tS$X
FB;%PCbw4G+MKeU1Un#iAH8Cz`g>p}sDSkpNK#tU-b)B+;FH}4M7&5@tlC~L4>Ncnx`&|PdwS0Q&1AwxsU9rYb5zcWhu7MqYib;nd;=&h2qt;^NBOZEgL3XC*2%%aPUe=xVfMAkE==P4MPWd^^qCK=8(4=VM~uT>
ej#E`W=D2zfbtEg))1&lu#;1$?pwn=k75U=uI!x`!UztU0EVEnduD;DT*U_W0uyp*!dEWxEo<@49TLhutB(tJJz(=GzC-s&xxwk%z|618E$YN>sffv_3~S_4Xc9;g&LuB7kVOfyW4S}?G`))+#aowcaHvcw{*Oud
t`;e-QH6S|r=)(=#w3UjmenBZ-}@vjDDE(k1QdVvA{&;@`SqlxMi=X}`8DrP?&7Svs0@fSOhPr<rGynSFZ)Z(GT0eO*)$s>r%6GWU7q<3HewWrk@@*2i(Gyer_gyMFw~pTY}N|nDN|O0eC)E`TMZM3s#d*0v8thn
HrINgy<uwap*zaAW;ODTU+}#WM@D}#Nn*$F9g4ho2kw8KvmD(NMy%eRSOX1&HNS#qsMD3U!A}8zw%0EFGTTm_3SiN%1cS$D`NuU0Y9kv<bOo)eGERRWm;Ihz(7rp68@|TK4m&dp%rZ!eJ6%;l31vI}DM@vD-R$nk
`!eq6(u_b|3ZnX3&B1?c7{y>pB-C8XRhX!gZRT*U5TLFheNJA_q6<VMjeNRR)AI@<|NT*Owq&+vd|~P(U&Y~>?mkjt|EX{9oVLb_oJ=fdHZvmDO*c5bGGB=El|4CPTQ?NgT4(jDrm&vz5GP0%IPL{@K$4TQMFEr~
EG>0cXag-bE?7QCFN!DWiD;Z1sq6CL@Il}_5?WQq4syzVtbmNjL(@`HmEgEG)PS^_LhzgxW~ps}+5YKlmdExa_kmUv_OX(hvK-CH?R*?)wmqC8U7&b?l{z`cX)0CZ=<Ym&q{|?vZGMZ3XN7MZ@GM-k|MGK`8>ult
)xQ`__+e%cIbK{!>hx$VDqcAW2W#gmzH-sS%ld6U+ng0wWGsMmmz<rVlTtIB+Te4F5iZl10=^YD<a*pB1<-+ql2UwM@ah{TMu-<m{*-Ck|9c-<+&J)uOJc(8i@U`~<S#;Z6a>yBG~u85WD`@mGT0-UdbKSXTnUJ}
kg3(`xi^eOByHv(fMEEoaWL$W%>#`J{m59oHtlB*u{U=IOs+s#Y&k_;K-4Ohx|UkuubRSW<swyP;bCF)l7H!eK%!eCNE1G{iT^s0zjeuQ##~?Dm@%8>(9C!Sj%?;8S*<(g0;-}vrmta9iUZWc`NR8qmEJ>6<eHlR
e@ZGALN(<5njP%ad>y3v*vjvS{7qgkfy{x?EM7K9mx>@z+&Yz4ANH*<_r07dyTiZC?yLT1zdrCP@7DB)JRU!Y!KY$<;%?ls@|m_S;P)rItphu{`d~~1A`&wIH|-va<4dgEECS!>YBA~z=`|0}0I%BAQSGA)i*>uJ
53mndlP2s-7ZAzUsX7HfBkZwOt(HpIGyQvI3|g*TxE|P1T5ZiGd08V*#{;<k4?zw*DM;lajf!UH9vKHtBL+W|(<Vkxh_t~GKdkXUr1_BwXh1-L!luoYKa|61ePfpl-7GB$5*Rk3dggQ<_pN}%-}T}vbP`!FK1YHI
$L_D&xapF4bTM_)j{6KDC`x4nZV?}3rOU0tD=C*GB-3fmud0GK#xDoGURx>TF8?7utV}pQYem#wP#MPqTbX3qv06)IL=jr$9bCMcfBVoP4m2j^y3b3OUavpu43YER_uyD|1}NMjfCqgW?}jx;kIXD``t<Nvm|dkl
CHC?dhU9Wh)edq~``-~iF;9H|cRz?}cX<>}75GjUx+1s4NsrB@xB(^`=+fdQY`jTv;V!mJX8Pkj083S89s+7=gq7$!VD$s$4aU!4Ueej!Ypgv~m+Czca$b5nl;<X>s*weCWyngb-<xS95V%-GjHYZZF;|JE2X!<M
r)F3Dn33>u2o*ql5-e)|<KCYXPj5E-jLMUml_iV@6)asI;&HUMv@~}==NpLbFI(j!oRl0vW8GD4BX!a#8NF#0^5{oE#nsHmwM}gkF5@>5m2jxc=dS?F=i-3#KDx+QWoor_zBq8rqoI6)Z~Grq|AlEYVB5bIs5YAF
ToQGB$gjfd$|hr5%a#Y*3UpeEKl_@}G<eea195)O)vUL;9|kD{`&9}wldfEpQ#f*RgPLuVT%}1P@u0+9mN{0-adxvit(0_2QwY?rZmq{t=J-5{bw7u}1N4%=cX;ue>%jRog)h<?%lxwKI8v%`XgS2v2-jZO5aD_(
%U3a&Y;*3Fn%aaQHicqO%?#KUXTT)eAo#J=P*&i_?Jh?OyNPpTD|ZFZz%@%t*_Lt;TH4B(*I-|hspgPDY$8tAIq;8fgA#C7_4XL+Rr#j7;-zmd{zeN&>V?UEOq>GJs(2HSsSM)`x=1~$sJpX=le}`dtWpy`pZ)d+
OvI8~>N_G2Md4N=AeI<sZ-t@LDe)3Wk`M^WT3MJm-CwpM%Nea4#-h3=)p#0pMRvf+b@QNaVZzcHJAOZk8R;ANsmyZH?*S$sQ`2jcyCG9#Gd$|X9~eE=LaLs2N(UZqKrpjtK*ojDLumH83Bmfm$KrB4PT-_6a=@gO
{*4xA_+G;B79p@@bo!L-csV$bnIz>pU?)hS4id9~CIi@yT?Tmdt^;&~hJuGP(eQ~2_Hj_kn6aUFUbmK19sEOnz|QAVbVh#utbh$518y~cYH)L|uR2Vt*yXvwp(;7%Mx4NopJ?}=vS9|vM9o$qi39rjQk8|})sWU|
q{mSCc?M(?CAInR+5w^6<_m02@Y4_q>aHz#onS-Kut@TBb%Rni>Q0qX!9%>-ekfrJ9p<np8U9^#$}R_KImLuY;-%&-Cf;x3KDknpjcG5;7NmfcAq1b!?B97AcqF+ONn~p#pCJ{edXI@dYpkKFK&6ZMC@x&~KaQ`c
@mn9<S$TYlQRQ^jD$1G9NOB*ljCC+`A^PgRl_S6!rbIw#O;2NK;k;rbtTW2kn6_$k*Y4ysDKJw-?z!%jajFW~ea)ObzQQp1*{mL<J~gw|ASf_sAf$t}WSB+E;TUk55P#|Jjv7uwMtRQJzFEzsg)7@S^_*;^A{EX2
6@H<B7fE?F7``VDYb!^n)qu)iVW;=Mb~DudQ>N#FT`IISs>17yrD&DBAs1nM5&S9q`KeuNr@>(H>)&qu6l1=zGL~qRZJ7#ZSB_q+cTAME@$Wo=8e>dw-5Ya(%#F1ShBK{4<N=_pGEy&XoDZa}KJwjt70H~4yMuQs
KQEPy9EFqAb!1eRz7y+6V|c{BKc=`n$Munj0Q{QR^(5;?R!_KLD7{}k^6KEtaWOs1p_M>8isT`ZC07~{Wq8j=3u}o7{B7~XXm{DGt9fbM5vHZCffwiIBG+&Az24Wuno4IDNn!U8v0Nt4@~F<)3L(-_sx1=L|L9f-
yxYv#YR`&2M_xhg>IFk&2rD4AbgNq0a5M<+<(S)8+4;TTJ^GDsTrdx-(79q-n4((ZtE2ryGwzU?1m=l?f|Ur%h6b{kixRO}ct|u27Dp%flyEw&5P2Blc3x&{;SqhixW7SY?wmAX6!DXzC26)rjS#78loXl;G%i{-
?@-<|I4wJ?z(*cXJ4HnUoQr7R!L&$r#-n!TKr4xKF54Trw{BTFTZ%rJ=>i~sdW7wALwv?j37#@V#@|cc?g>%S0bl${%pgPoMnrwbZ9UGghD=rKXQpGOEgyLE+M2w=s}Tz_L<K-XjK1Jz7iQ&a&OB3kjK0ZW*h4;_
NLV>d&U{;QVBsHyDhT0{?GyZ4IBTqb*l%*VYU6)T&W_mqQEJ<R1LnN}p$mAI`agId)1G=G;>xHH^4OEU7(!0Ja#Aa}#PpKlhvnks;aIS&p02|d@x*)hZhh0l2E6BZVTQWwzx9v+{xseKVvGR(Ycm83T=g%l$hZV`
KKru0eR{hS(y#*wDJCHOtn$!foLEuP4oorl6hy=(ey+0@wx)os@`79yR62k6ehL5&5Lx4FR+iFHNAyPRvH>)~WF<rBba&K~<MD2uq-kbV+o6R*Z<1xGWii1`CK~-XB%iPR4)&TNAkn3|w7qC>B9OJ$)1;8O!}D3@
-f7;H$(s`joHJeG%)oC%z<-4l_0B-hZ=0CuJ#!i;AHldM|FOD(u#@~&YT*LXW?hs1S5m<;c;ZTYZH*%1Wh&0YPuC=cO|8@e+!%@7f%Y7k0v><=)!ODrQepqUGXxhTF(PS%3$Y2gE{y7vPyi!EI5?~}cE0VFZe%Lz
@TF)@+bqkb4KN~!=*@ulvg_Pw63T}OKe(V>-rV!6Bxmu}7ggK8Wk!Q9CebRBA0->q3Uy(@%{p}2OK^%$9`!w_h+f;gNbnE>CqSNBSM*XYblx+gX4CkxTc}{sOSYz;wQS$j{V@kT9IwleOV`u+PLz|6Nv=P<3!3J0
CA;XGiw?aajMvySy?SC~M;9ld6P+d?;uXQRswKj8!SG)yq?JvzWZM)N1w)B7{Rzq|ON!EbYp@{$ztENWtMWypylDSW>Bgrrkf@8#Lr-5sL9j0LvJW`wxRC56-Ic%#Wt~ZEnt}Vy;T@R~vI=Kx=mOJJHZm=vOoLnm
hC4P-p<rQ`$69I%7BBR@Px|t3YbRF6trJ|?R<|kH<lrtdPOkortm9AyW`=V=Y>yMG2<_HeS{{VZE6zu4vTUxwRQT^4UuO%5JK8-54}$l$ZYzBf&#`m-PMC_K-Ooldt<&OfJ6Yw%(uq?6L%XSl=ce;VbTH$is-Zh{
H8RqM1I4a<2a8U265~=}kImXFq`U%q5q_m0^Z6BBs255l6Lst|7#Ter7g;uXkCZR74bo1F^sI^xj-($oDq1P>%Yd~7$=OdxDI)J^hlEFW<)9S3>Z(B~#DXl@2*Qr5?P<WZE7cM&FQ?3CpSHXaxfW2&K4P|RT2ti0
5p=w@6srm?N|r0hc|K+va51J|n=<yXXd@NY?HGR)Y%q%#L5>?q3ChXsRl`d%s2aT_r!kYhCii-5*_$OB&feXg!gylGH8Ew1h{xsk3ukdIk!D2cix_F?C28mO)T6yW*ecw_&Qig|oc&3H1VmK88DELJzbq7DK!=IA
%>E0tO)ZYZ$zJ%N!S;6Q83~OKOEx^>jhHPpe<8HLM-6yryl&G2_omjxFy^v8G@#4<i-)5M*X(lXnf{w?23A&ml79;{z|rPInC(n5$Ad161<o_KjjA=Xq&yiS7wWA^c=of=%gie%lgU7XwhT$#$dMZ_e_e!5!Z_&E
J`xpqG${37<>6EWfPS_RyL0*v1}SfDXeWXoJ{3RWoeBB-LjfHKcA#t<zeZyb=(>L2=~W1sr{J3p$}9V8=w8oqB_`X%HgHH67WL?Bn|8u0eY2H3^$x%c4q>TQ1VIY~VR?%Ke~3E;FA=3{kz$%jUCeKW^cXK2!;Bco
a|YLNE8=mr_XJv>>PXn%>UWL9RCH{n$i42~or5~!fbd&DX~M&8FrqI>^aDKE^e7~0Z%@eNsBtvJk3j-}+(C#j@d^1m#>~jP1$qOZiG=|b&yzu)&8O|FDB~U4q;cQz`@pe4i&=M0<g7zkC7TytdVyfWu+w9x{J-88
F_Hq5cAYFY->t+3xlXpP5$7O*7fE^2*M>dO%<vr>+6j=~d=Vdjt3WYfEWUwK01ZSP(|?RN9j^D6<sJQw^wc}mJ)(B!+)}Wu|G?)S+t8Wz&HOI~6G{w+$(#ARq>Dd@wx)0^mD=&@B8oq>M_28@PQ;B_>VQ1iXSW`t
yEhc&e-t<a$!;_bk|(?e>98H5!#piL2rciX`uH1c4?5cSpxw$q=%{zIIUs@d{q-N%LO43KnM}v*aRt?B=2TkY2yE-_(z;{)HM-)DquTDNY_$CP4M$7oKeM%_^4lL0cGA(j;=B)7z=RC%k*(Jd#dJ<yCaNSdWV<IB
Vw@^-S-Vh3nbxHm9~AG*1>#UmjVCm0WCKc_P!H}T6S0y-s(|UjM+<)HBMOOO1%7lAA(JNJ#90|Hy`1n+PYIJFy8RM`Zu{==oOeO@&8@g+{mFpqA1H{;fs3Ea!hp0;-MgX7D78R%y$kT)f=kcMag(_BK0a$*0coY;
DA|?*dKYwd_v|5;f<sXKu;N;*qSWQH`XE)<$oA3GxvDw&?Ioe;^|)<fV6|gim9<7pAoa}6N)|g=PpLRX_2f5>`OS^>%ff^sDGc3~_5mnr0x6I|o2cLr@vJ7UnLJo?l0)rH#US>GVx=V9wBca7E%RPFT|{rDb5w#z
Q<k1W)bO7q^!N#yoc%frn*Q;~LTHc^hF`XX<yW^(xs-7n18IIM+ZFh9?Fx9qS}HM71bc@euaj-(?^64!e9S^dJQ2SJcN2srRuIso;v{jlfLgyLS~qlOh({HdCiFRyWZH%3MiA=fhUn5A8%qVGDm)^DNkzZtwq$i#
exSx)3U)ALT<GKypc(s<i2>|ZK>DR;qYpqHPMt_T))Vdhy?MsS){?^y=;9G)6#8lXM9BR)Eh~058C!DO2``+jOe=#We31PN?)`cO)fx~S_n`UpcH)Oz22b)CFFlZ>2q1+GhyaSXZs{qC>hbP^;C+ZAFenbLTL%B;
`#J7ER{cy~!E!4thlk`y8-G?HjU!k)#<dbj4b}@2G}8kgm%ANV*hq?UT1Wz1Mr`Ay_DQM2;3)}bGo1U;ylfy4HC(xJwC-o?p-m+KHyjH#kRI$59JJ_wAZ6?O(u9~RhuN9LQI+TSFS?cUf9~}Wh(-f`tsM*D&I(dC
ks`<cfuJlo1VKRiVzYOcGQ9~Z%1w9(T=b6H-NmLUDOzbEUh{R|B2~CorR-7+l`9WLj~yz#-y|6S#uuq|zc{~d`QYAEfUi3LAa-%Oppx?JKTbcNGa!?c+)Y+naR{I-?WiE<^kBtF8HBj8OZwOJdr_B``btewq$8S{
aJtB5u##zai>wIQ{Pd<gqKk`3?2Ps@!ge{r0(-T@=eTR*-JDajkV4DEXWHml9*{YO^otmNOmUV(IkDFxCrN_RM?lAY+W_|-tlmvxX3Se^S91{;{c|iNR|aB9nIf=(AO$yRhf1O+EBeVQSOv0;{WRek{%V^K;Z#MU
%xVKUQ?ID_f=7e{jc)pdzwa7i1%mErJ|%+!bNv0t`JbtnTIg|kq=rltZow4|8(baJs*EJDYWoFCj^nd%A;g-hi`QMx>Zk8Gb+Wr8USNyr(SCF8yqqO6%_!y_02zwoTkLfgHN*lQTm0HA8uuGPkPvGK0AuHQx)^-w
z&2hjl0o5Do^k<4Ch+%|KzvYW&qqC>+;i4({ttCNc{igzt_v^q86DQGt?%vZAg<ji&roYkq8Oy|=~~lDN&8v{li+tZmlOa8%lRrI%*5xcQ?X32LD<TG3@AzN!_t#Ul9P~T3~{+xz4<V-^8TDq`A4~vJvp|`Higqz
qD^)s{&1a}0yzrl1r41ocf7ZG1@cMJ!418+QK?I`;SM3+I+$z=Q>}`yJLBLLAF6XB=G6`&WjfdC-!N8zu3|SVoq_wZ%Y&k+@Vbq4i2un&#p&?AX|%jDIhA-tWAT_^T>(uf*Cj9}X9)Mu=MYI$>Pval+$Uj%NQmn{
!~QSr5GK%WCzm_2FY88iv&Nfpl*9!e%V%kaTa8KCb?}QIjml^dZ^<<p0+gKQrpFRS&T&SF$3#>c8cEM}IWvp>`g1>~Re4$IDH%_CO5&(hl6K9Td+x2L0nZ$?36|bbu)sCcaC^sT0p~jfZjpSQ<LqIW_DJQ{HhyH?
+pV4Jrf}$5%&%9q<iv;_MP;yrO6BfBLC4~7^Q~bSa{G4pd<}@yu&r$7a98`aB>2JA)-L8QM`$Bw@FtC@Fv)zT^iR4#IThEI`L#91EG8!&ayKO;a+DzEguje=e0(P--;|j_O550rk7a=DaZL`TWeSl!YK5!(wNZj3
t+^V(^X`J&jE{qnD~`*VPY~V6t9>qKeFO4Y<%~ICyYJh@FPEC3inpYkDAGNMl!q{IHL3v`?*We>!NR7;<pUf%CE9Yc%jh50b^9gPdNM+OwA7w5meS#khPgmV_$G|=BMkX~%!@dYwIx%@<!3F5tekfyP^4Q_9e!~r
j?%*HwqYJ@pbh#5CuEn;uoyd}1fXpZ(vl*MBs#KJ>eoF17Za>*TG`Ec<a67Nep-^jQg0fUtem1cw<y;zwG?T1tE8{1z<!2AJ3#sF-wiVU{!o$?AWe--$J3v`Ida%JA%HC0XP|$;uYJ3;8k7v}*2{g7;X|n<c%h)-
h@}5~BKroKbvDc0Km(U&6pCN46y|eB15@#Y<rq!Pv5J_qN+m#$EXD6qT=6?D7`VCr1HHWylb##gXmt=-?gNXb>>^$thkF{|YcU(;eJX3Qxr_?XVIEgeA$X9hdytj!YAxkv4*C_z3iuwOg_~&x|6HdA{^gR>I$EXO
!H9YRmJ!Oi;VPT^RCOeofw39ze0hX;^qA2SCrai<4)%xbWeZ*lt0RIrJ}7;bbzoCQ+j(t)vp9+iNEG@)csxPfwT_#(p6)#u4PLgj^4L|Rq{|7S<lX6bkgH-;c@qk$Kul*X6mF#*{D0<ZS>~w@#aAyf@*q#s+@T`o
9SOQiA(jS7-=)J)=|RhpGjcL!L?B`j+=oYJTy_<x!T!eo;$qk)%#zEJA9*!9AuE)W2vnfTw0GFjWllO)ZsSHGB(X8vb^K}hctIF5i<aO$B{f+pb5IlP#@2E$Kg&G9i?_fqIUg*4&>+qir5x7YMv>8#>)S_*Le<>7
?HS~e%V%g&TCU>AqJqzGQY}!#7$9x?J*G!J7rvvdjU#HxvzdubeiQG)ET3}XTZq0yj8r`KMndVrzq@`losN83oPa#c#Vzl?JAvXh40YeQ%AdA0E8q2M1K3K$-a?36mKA5BGh0EEDOt2fu&(ep_)*6sC0E~3&IT;Z
3EHu##B%~@*IpnJ@VV4o5)Q@G4?@A3_x-%##!9$lS}DiZKAV2btvaI9JnRKN1pRkY^*4_%4J8R&V`2Bjj9_haq9Z!|2R6XSvbHOF&(+&lnc=Ddl&!oUEhED34zrb~F`9L@oG3S;2x)gb9y0jS`~6NTBBeFzpTQp|
*)S6>D%WWelX^D5`i_!q{2Z%JO7dmwATJt%^NLfYRD&5;9n2*!-iq|VMyK1<$J!=<wdDNIqXL$r!eiv;w01-f7`#2}QtsUFGsNDmM;7}UET?kGc$xn-nj+LA?yZKzmn{Ah17h`ywzQ{x@#yEH6M~aYl6$62HKR*|
|NM};0HdS~Py)meSF!6DzRowBS1qjoP+R_|_0`NeMW_#R4CMtA!H$)v&k}|kFP2!!vxzp<_tR-<cBQNXR`)|vOK^GV`u4st%S588@rZ063uI%3<`l$7uGG!RYJ|*yq5UM!h*K**0z1yoaOM4CS-COMsh|rY7((vE
65MHOIIx8L9})(JotplpT_kjFx8k(Uj1*n36*v4xJ;>5wVKJSdbP3Wu?c5$y8IKF}*h80jEZn&13!M()pFvVf+LOSf`@3WBb3x7_=0eh|>vs@{d>jjCQDI+z^|+d)16~N^Fwmc+CGVkk5KS%zUjN~=FUroy5dmQ>
Bow-+ac-Y(&n4XxGGMVM8b0krq*isgB}*G6?-YJ;7<LAPmgDO6Ub6lgH-<<?F<3z`V;SsBLEqi25WJyp?*odS0Xj#yzD;^>A{q!pX$X`FS{XkNqfTd5>fuYHIw}KG29BZa-`avKpZdLbU(sNyqZZN1NOqJea=nD0
+DxEJQ9xrrmtrXIZh*hU6g!$>b841|zT4207JnNMq*MwFw-Zj826-p_wE^49P6RsB$Q}unBoB>v0+D}J#+s;;QdZOjOQ{C00+@j6Xl}dtoS+SJkeIa15i(-c1O8Tk>p`Q%j$$2Dpa#p6fcAo$59Pd+az_5MeamIR
7RV~6nlzsCGh`sAe+Hg5`iM!_k4sYTOMQS~T`l&&Ji@hQqmTed{+Uy~Fx=_E!>y^1^&lWmlo9E%+!bX7_^%2ZGxwmSo@nM$bqjj|+6H{QhF%^5TSx`AemoVQp(hqGx7ot8Mfsuw7T;f))sOiBJ+X`=zq;Q95~-`h
T%o#9(r>H^j(SFCQ@Mo+$s;mJTPgkUNS<FI*wdirnG#k1KZ!iMCt_WHEs4&|s+jJ@MpL{&!QJ#oG>iK3x<I24ufvO#D+H$ZR^@1}H}O=Q#C*$Zgi(Pgh@2gsExW)pG2{8n^|QCio#0Ksd~-CF><Ur;2g=rdD}N+e
K8>c43oexjS-X|VwpT~Z<~Y@mcJQCh6`~gVo+CSC+Ps!19~<Sb@7R49`E<feF)?MNB_V|yLlI6B{tvNdm*~=$YJ_3zvqi9gj|@v}<rwOdO$Hj8rn3cbI*;fSfja;@zNalCoCzRtJ{G(mVPYuH-dh*pLQ26CP2DSo
tIT`L)r%+dG@^#u(5lBm+khMCA6%n-^k*;pFw{hX+=TZOFMs$ybz{*%VoGKXioPiv(IntRk)T(78^add=Y%6|grhxO^q)hc&D)hEpablP%yT?HRp-{Mj(O6>bXRY2?}G?=0=s<b<6zZMeM}wC3OpbXSGXgCC_ZY5
JHI}qVoBar3P3$Tbi#7LZfhs50|u7xI<c9bGxKjf9^yDGJ(4*fx@}Okvm*Pizt#Oon9J_(RNFMYj{+T6@yr*In+H8;<Z&NdJsf-`)N-nErmVBZs@R)BV?v9^iAj7hgOFX~F|9Mow;!mVop!kwXWZqNqyU>SnM62X
drvxdo}<-yqflj~<wlCZ3)*5_UJ@W;yZY=fmnIhR?%vx9{`uf=373XL`HG0^kHeTk`tCGH#F{p1BUqZ`(dFlTr$-Cm|DgB$kHN8l!Zb)9%3oeKN^ZY3+EIO^xDHX&JA(er*;M2xd}NgRQj0u9IRvG(io`v@<!||H
kg_CrBVRcks)<G0r>C<(UiVG>=T5+BS}~!~Lk!q5-@Q__hJJWY`@VnWPHGHg&>Vo~1yEN|4XXR@&Sds(U8CCaA)8{C85r0>3RCupJb-!c*P^B<|E77q`#1W{MAZ6kS+t00WPD<x33#O2JTF5AZw4xkEYQ_4{7ReX
H@ZzT?Mm|tXR7MYi#j-FWwbZfe*JMoDV~iYaWETx6B5d}bk^F<i>{J~s%F9;|D{#7(UQFmV+%z3=I?61f58JIJT9jDlN1wNBxFw2_941RS{y9M4$)$-s+sNhlkJKrmMP3`z{`SR&i5@CtI&8eG|ZN{pSvOL$x_zp
XUh*1)3*EPJ=rn-k%QJNoD74CkQ=;l8>IFNWN^na<LyNAL36Bo=2c9j1R8j;398?x+eJ3gT@8vi8vsgbGuEGQH&SRUg<4;K@*P{tgS!Eoz*&;_>^0whc1Z&Q@d25ypY^(7XEQ9w6P7i}rBw^xI6HcZGKnb!jcY@l
w4zefknjEHxBnZGF=nBt%OsgOVgQ-dL13HgGd2}BlTN6Ecn;?x+_sb@0-}M=l#SaS7Oal3x2ckqCbGVnr9NQ>di4KaLAC}J*&9rp55&Fo{L$GF(MWN^!)JL{n&17|&~Wfw(;sOhg|jaC<HH8x@FPU!Rzg}J3b(27
e4tSbdQa;SLyrr%D#Sh5D~xd~15&+5Y``0Ac3P_flP$vbmiLr*H*zik;FV3oDxd)9xEqM;U?FTmtg>*AA?GyhbLVIhTWi65>Rj`5Qv?%PMhq=<FctU=b;m;ur`<tppAw?@>(0Fj=2Y$v;H$nJ{F+JJ^UH)!NrjNR
O4bx(d65%nm!bflx}Fo`G`6H-3GG%LE;<FD>Fn-cx?RTGHQ-lygCGje0Plk$$P9bUE!ib??JA;c5jckrc^vQfp}8h@Haxet10=M-Onj;0QjBvs9u83hwfSxlt#ZSlzktW|>6iKSBfBxmxB(7i(MJQmOsjeLX%DjN
H-#7bFk1Ol;nT@x&u3hhsW~RioM+ucj{6U99B5yW@}?LwK}ZL5MV4BiR}H*p)*gbccXS1&JaMRkmu4$@QQw(hvJ#{q{=N>4^1Q7<j&=UZEvbPGVa*?c%64QwUu#N`hr8+!{IT#RJDp(5#5I6dvAJ6H=y>SuieK*n
PA&gmp}puzZ6b?f3nGGo;~LS)4Jsvby`1;I#q3<P08`F9+SglWvEEvAOn+oq6>-)!*dFCQ-{Zrnu2aN~>-s)*wwW2KK3%KyNeC3~PB2uo#s+j{ks2duy|6TPoX6dgdw?7IeoeMdywl6R@zT@U_vnNA3scBies$Lo
75Hl)8Guz!OMV%4xh#$jB_k#FlkWQs6kKn$&EKHLFA0<!lRRUlSJQXHVi8Y};5UJ;1spYokKVt~3#xo!VzJ6v@bsM+85YmFg|~;aL7%K~WFa~<*`19+*riJ9XT~IK{*Z)VGF0lB=1Y@~fANgnV?uZwK*E;<P@xbd
$h#y)Rvl2qZA!OaIywVs9szu;n(oL7)Kg<SiAx`-BX0$^qd)+`vpO0P2n8;2+!=Q4jW0e`&uKXR23XTO*FmR<!fzB-4*SqMT#h=8IO3zEnFp6+4Sow?_e1t#bC&jL5l|*Td2D|TBq3~aGmoLvhzPfJT_?+mKlw-p
xpkjgykE3Ege?&nWx>M-G43%gT#=b=QU!ig;{rPF{rO8;=z&W4$&6B3l%-n(Urybk&>`jrPRxDmL$0|Md7vD3?q3RjEPDE#PcK9;MpHcvJ}&P9$j4@Ms?}OQdG&qCP0eN@BL0o)G?hwZ8J_^$-K}}sMO;>aRp@Hg
^*j-l?gJxIb7Y7VcRw1BVe|BjMg1(lot@nfQm}o%dbP<Vpt@=X+LWc+JogiYDR}|Bfs(c&Lto4!5K;I;c+T$O`KAMKKgNVehZnMF(Nt$22x)>PK@3v@AL3((H}JK%s>1eag8(00g=T~&K{pl6P*upTc71UI?Kq<J
+qkv2H0klsA>b?jk3?%h?I5+ioL&cfV<26Z@^R=?2V;y4zW`6X`<u_o5ec#0`&xPjv<L!A4byqK@axJT#)bhY5`?*=Mr?e*a-RI;Tio!Y(jt7+Vzu{Nz@(oayuGtd3DH3klm;<HFtOm?0KHI|9^6B2<;9d~U`c%c
y;S8L`(O5T_AXj4aw8${ihSsyZJdMH2!dM_IX(-ViVll)9@z!hpnk_#L}8F@IZ(?vUO_R6)nw)BcQ5OSi0$WW_2Va2C-Uw-!+&CbYGao5?_4js0TXogf*Rsu8b`ZH@_#TmmYzSZ4WE#ya_6_KxMRQ>L@Z4Qdkat#
)LX?S%vC%aG@kkI(VSGx;Qt*RNs~Gd7M><%#h8~ZC^-{@$6uA(i$UNvTQwdQ{mNQw?Sv9GeN)KAEtj3zISq)UHY)psZFc(7;3P+o8cuCQQCZz^j|7PFLX8GDljTYVKHc4Q&kmH+M|B4Y4qA1N5sc2%O${HytY}YR
e!-5mT*xbKfP{&L=$|<Rx(&53&i%kNgBH|lzp5Su!3`Kmc9f+x@Fm#y)1Qw;Bs8#5Wj@ePJ}e4J&t9I-jjiHL#cfRi2TdzU&;2dVpqW6FS6F4!YXa=wa#}Z}AIQt9W`#H;*2D?k9Qrt`2n`rHc`=dYzt1Hn;6*On
O9^eTexP&oyHg~)1C$soeu)nIrDv^BXt`~I2K(u=jj{d*1c~-QCx2a?>a3{Ic9tnpFVIue)v&HD$ON0WS3N)U@glD4&oDaE@qq_MG}e^F&`#5_d~VYXVVHkqTej&i`-yV&3Oys#nU+c}aurCDCPH&$uSvb3CHl^w
in-T&E#1-5Z>SW5u*&m@3AK`Veu2_U4=Tnm@&T>1(=Q;q2!bo-@TC!S1;XCOM9&+*>r9f#2b#0w?k|nNO|ZRcBU$67ru-?<2#ym!#E?F~_GC)!KQ8t-^S0(fC`1=nZCs*w*>Y4AE2_w3XpXn9HqZ#;r!JDdS@T-M
l2VFYYFTt!)Aka>rxCkgUtRi5W*zDA_@_~NG2YDf1^3nOE{D;E2d^g94M}YMB$hZnd33(R2CD?OnCGDpP+Fna5X}HSP$q(erI=plVkJ7dRh-VsL6&NwE)@pC<8Nw9z?i}_r5jokQPc^U16aP^YFTEuX*GY7{$=eo
ax|4j?e_#6rUcKF%5|iytRso6{9n(kUYk|-T;OWNdkkO5&)tm^G>mVHkLZ#=@Rboio6eNW90ZSH_e`Db>=>Bdi@eFe^q&Y<p!Luj?Dy&MeoL?ho;aq9Py3ap(J{X4mR>hXy@wT908<yu3^0w6c*4>OgMBIlr+wsy
Y4jpZBMEAw-D3D<r!V*U!9hNqDRP*iYwbuSPD99M8qzZbxtq*HDWFDEd@yQ!Cjydc)UZ;l^ngIX8aqO{7DXrkf3LT5?6rt_-sNfZ#^$tw`+uur{sqxF{i!07`DRz4cLkx$`7e!CAO)c9CQYI&+s#iXGjbGcG^=Dq
ZuPvTjJbg&!USu@Xzlv`uK{JyfRGd2Y<ME7-omB8RfU?MaI;X5WRGt&4XIpxg+5IxhP%2ybL$XZbsb*-&_>y(F6dnH%pnqXA}?^xS#MGPe_g!YX*eb`8E{8-Q(0w@Lt7{0>0S*i=rOw9v`R2vN7ubPE;TFGpcvv}
CSXRd_j>5|m=|tx^&jMze(RCgyCWwYek6e_qjH4{roQ`qcBT-B;~D94*%jT;crPJ^e|MF%n-QSdqxAEF>?TKu$8^N-U-31L(@&XAC|E*Aj-S|spRd0$%?3%(n5k<u-)CW-=6m@{^R#GEdoV$OWk0*$b?g_oFpAIM
T=wVIUgqM+Anu&V^j1X8nbkct%n<xh(}(!8_c&Z0orcpPnT%%e6l5-KD}*J2rNpVe$BoE46D|-UF`26GdNAhBaD)77qaXu&s_@Y|I9s{uT=N%m-!554P`(KEiOyK2o-=E!Bl{VWrBuW)S(P7st51#-NHb+O_A#2V
JaT+_C>RHyD*eju{aALileq)L@<6XfFPjGeCQtqzmTGtWSx<IqYtr_DGfCj7Q(kRuGRh;qZ~4Sj<trJ4NYZucN{`hdDy)=^uJdi^Q!TMiSEe-wU<2NBhE-bqM*_;)6&e}{M=@nMjbB^usnYO7<#7q%0Y$_XbIoyL
_C)_{@{zI1)OuJ<Ri2&-A!idlF4%MOu7@$*eRa!Zf6{Fg!p72&H*XBWyu;i^_ajZDx5BS_{R4_vXey49f~UgbP}i6DQC6^B`~I~v44qN<otA093PBDfedx(X2_X=B;c2nhzU=O;R%V6UKV*$TntG3D3nF_!qFr|=
$FI*PzQDrov?gL*U$JAn@F=FfarKJ$7$>vpA*mGNJIJ*GvG`X5rHNZsXQOYci^5VU=8aIo*5xF0jNOrsagojQIs`nH6|YF$IctX+pMMXWx5oTp#uEfR--dM%`5oZ$wCg<9598qF@piZAyo(jTe)=(mRQMKi&As>G
hW@281&CR^Q|)>m%mrueg$-QvcbPtKJgS*!p_VdKAC7PYS7^kMq1jF85@cmF6I=osnJl3tUE<TsUYy4++|51>d4;%Ty)4%TS1m>05o7sGK}+<#bZVCWU-p%|SmZg(Yc@!|-+n|}>$cI3=Z{@O6$bE<j2S2Z3@EAV
by|IPQYnlV-Nz5i4m|W)dc{jq+wCup6o_^8zoqdoA(#=R;EUE{giAock?*;|lm@s|>E1l^cGc<s+Rr^aeakm^LPCdAqb&o)G9M(~Sk&288cc^Io0Jlhmukje`%DaHIz$k|E|Bx83V(Wn9+QWPpM#iV?{~>)_&vC_
tGSgl&$0Lbe&Y=Xucgp^OV6f*5zQNh<9r>XjKxwPY;#$;#PgO+CFzXUMZ97R8(}*D)Vc5?YQ-J3;sq<&1C=ppBUDN3we8eqs!UY0%u6N^I32d|)EC*_hOhd?t0}U!(hiGxl!FyWS|nrpXK7w9KGUZu&139a1W=^=
pg%gl9lq9Pk)=^$rF-D-UoAl=CHiTPMEva{h*HA!l17lJb+gzs*)cs&EH-Q;wYGS2CN-8W@AtHi)lt+PPJIflCe1*RX^#Wj%Hl!)?g0aRIlMQHP-4k0=wE*1ii>gJDwC&}9lXtpdUTobR)#|mm-9QOl!y>w8gW_P
VoWsr@6@7M9N@N7u~*2c0B$9$tSV8BD*%VCvp?(u?aLC7r}@G!b%+<3$>Ij|3tQ}E5frv|_PReZ2Z=ivABGyQ{GhY05)HCi3N3enoGE~KRTZ~a91J)Ra>0bwlSQjR2|O>_9(6lI`qJh_md5h)erL%2$%ijLsL<T!
$Xf{c-E^p@a&ErqKo-V}Y$YOVXLb}ZIWJ`%1fy-N7(LF`wu)J0cV=-o#waIEEs8AioSl|4RM`PD@5W8^C8fY3JMd0fBn@&8XY~h!mQlxCm^XAEff*S<$9-T7XEC7D^4V<UAXY4;+6e(m(mf)q&k2Ef)Vg1Eaevx$
w*FxRjYij?&;h+y>3%&sPqT<fBinABkyyz5Wt)uuKjv*IO}4(D9;)g^HL)YaFwO{Yzc+|(i58XQW(5Kxi?-x_&?JW-W`Er-CpKY*yw*t=5@I8(tte2VfTW9gGKH}OcgdPV4Ui&Ux`H-iapLhxm)0sY&*b^cbs(}6
6bmG#XVe}6YEOgWQ|R-9^V`BD#lxmacp!igt)`H#!I1>=<A<WiRDtVja&Gp_1PZB)ImKjrP=@achaH>H1TI44@$D&*H+&XZz{LhcH&sVypElKJ*&P3kaLJ<ia_TGU7QRvVsjSGvhenHqyx6_^S0}(sjs}$ndlVck
ntbuVFHr-^%>bx!Is;?flR5)#t;7GWvnG|008~pe?pf(tlOIz#zR+m`Q;18hN7%xM=1X!g>L}OG0P-A2cH8Iw>QMkDb>1L`7#ZfPn8to~G~KbkzzO9*Nbu#Cx5c-gP;URhvv`ZLLtNK5Y2MX))4VKfzBFTc^mD2(
_RYg6t8FR}u%79~t6lCNiwR`#ct*Nu+-XCHCAq*i7bhH@GI;KBnY^&m=#?<M9gi(mW*ZjbYzSiDZoS}iApQ)#8f1(SgTc1>Fwl+ObInp90dI)fxH|g&sS`EjP^{{FC%fxR`-<SaRR<l8Pzl&qJ4UzV{LPJ{=P~sA
M*)}SradmAQU>e4VT7IVt9!jlEhvYzNcUw`XUojJ=&eajPC*qY-$ggP9gKm6eIZ*-u%>-cQ|eKNN(-L$R7lgbt8wr~65OF5bn&lCZGZJ4dw7)TQxe~Y;H}*%urG;$f?VxC3%^~Yz#IK}+1~&zWR3DHcp)T8sE)KE
&4FFv8(O&qz29%9KhFj!=Q1Kh9O4da9rvXsu9z8Y_g{dVujZ?88qLbCQpBV0@M($Z<mSE3JV+ev6GNmJ?g3AJbIsM%7#GuL9K?#~#e7LM8>-TeGIfG*ACvR65~kna3Z~BGu4q*R9kU}S`R<OGdk!81J6yLHiuNoS
&?Z=xx_!hDb7uX6@>NGK9D8&z1rwmw*mC3*8vXF&`5{}XJZHeD;wb1>ZZV5gSfwQcMGpIP!nGydcEFnf^0&sr>%+u{gRXaBClIl(Ve(c7f4BB?0zx84wcDAoQP&8leNb05pT8w)%-Z|}bm)Jcq4pxL?+sHbUIGE~
AX-I4yVx(P$%LqSv4_;#4t-u<um*PO{6&*>*N37X!d0a2S#Naxg~fO98%*|uZEFD=qAX6mbl^W<>P2b6q35ADPEc^mD*9Dx{f|n@2==XOMa0!sdf?+-!&cZ*RPajY^2qU>T6c2zR~U-4vBkoztAhGDM;p+J`rCN{
1-{ZV*{1<Tms<;gnWFrVM4az$3{~=rYN~gq%lPw(+xXY`0-vSzu9epaL5}^Fi^%W@V|fZ>R`W4xN15&GG$8H@)P-&5#rK-e7f^hQLgdmS7SHmad}zLm=kmt576=uy=1aG-p8+<#{<-{V6g9j~^7V|oIdj=umpY?%
fa}4^urE6K4B>ijb-uKp(~cy9p*j?yzkuOO<gKX<Yl*7*2bFKgD`SwjEmQ1`07QobDO6<O(R%D^8j|Fm-NdH$4l?meEgK-roUUbw>x6=v6_2Ab*aWU-$FIfYxt}$we&s1F-0oE57`I;+Z+d5Ns1J888z93yxHb2v
>=yh0LOnXdGT0Vb8Y)H8n;NS&@t(bhY!XjRZ;>M6W3!AG!U|$sAHVQ<bIEZ$2zuD$-%;3KbiRtK)YsZ*Ad53PrjINja148J?MEh0LU8eE+DMx_L)aP%Z%v%(jjc^}3^a&e8Z^wi))~w<y@h87K{SZLKC?1s^kK9!
4!r`>FtD@Xv3#%6=>zHTI8s}|PKgfs&BUyhf>&Sa${q+6(l7Q3r|ddGNK+bEaZ(<O8l)Bhjz2o`xOQ`!e&h(I?OqU$-eCm`!J1^&NG4jJz0UxkJ3?CljWC}L=ja$}m7`W^>Qxa0Awa+XqT)~)1RkgHC$55wo^mJ)
w9Im$bYU6!G9yuhghmJXF%@gyHGSRR4xE*fQ|$VJ6iU<(%S?JzFw~&HP$q>tn2P6VA<n*x25iF_Yf7?hlLsLua!*q&cR1o9vMHqE{wCNJ9333p)VUC*7}DA-p^zd4n`i<G3pnmtQgh3-YZo{?MoK{B>R(dK-<~3%
rg<uAi!w<P9c9Q*NV^h<z*O_~>WJ;f7k76HRzv*ix_sJ<DF*U|vcvFDppd<L=xU3t@TMe~N=N?M5W?&is*g|Gc6fetJA~8RDF9C(>eN8_?~UPMoVb_ldl>(LOKJ^>2p6}__s6f=;RSp6A>KbDJR$8A0H{1_Hw2!g
4a+?CwaEh+VJrB26uS>i(_Q%nsM8`T4spWIJ8ob9tD~6)%vvqhIw;jct#u19l}bCt5YQE(!++A^6Z$t$R$_=7qMgHIrpz~kcxMUu2A!-C|NhK;TzDzZ>5B1sal^XKNw2%zA!OUAbRLiZ{%Kd{E)?)x6UTv>LhL3-
XQU&BrSIiL_?D?{Rf=1dCR8y_fBa+v@%C?5_>(@n7f-k3Y-A+VxZ&~lSC_xlYKWvKAxE7D7Tc~YE-g2g(x+%|-^t(|Zq?BwxY?%IvGrSxJXAen)^kMP3x)<knL3JW%*RfFsaYppn)4~0)lRpS$5|AevcD>26^?iI
U=*_T0%XJ?Z-O|WK^RIy&$Rd0y>R5pZk6skq9%JA7YgdTy0jz7f1pK5ReMxEBLGjwBU=hlgIn^LB4Rob{XqbE79hFl!6uRAlc8WBvVV_3vIaORsl|D6mb>N4RCuX(tL*3p1#)3m3s&%xc5;AFLHWLtnR;5CNb9O^
EYW5v&m1O`=*SfmXwZ9AugaGuu0WJbMCT$^KOoiJ_@DiRYVK*RAWGII2ZPK~1MwC(3XOJVBme`w)k%ql-7jsayH3%hx75`KJ;oP4wG(m%Fy9c0NxR;H2NDNwZr5-0dw$I(BDwEm7gB9DW|^*%ztkLTY?oF=F)~jP
xeaF9s*C<Yx!)+JbO9Rw_f;B8_g~oLcW6jIz8Ag`GuL4Z`7zw}o`uj1o?IHO_pbkw>V+tNi-yk=vwy&5C!Jzf#2Ut1^{}79Ti5<iR@Cq>yu)EQ#Dq%9ODc!t2TCXPN!L?kW9GM4cSF}e4vh800^0?>2a=B+MfJ->
hwO1CxFO{#ks-!0FSiJVDUyjgH{Wki1G&|B(u>Q!J75sMm~Exn->E%eOoC9Et0TPDYpwxSVE4X`c5Yl^P(h71@k?M%W<om{vW&u)=CdljR1+n!iC*?P`puQ93bVP%-m__bmy5)Pi<D&_&dpCkEF)R#>0C2U;s<ct
G-izQ_p1RpF|8SQ4DH*djuf&@p8;$|l{V_#AelL<I@SJ2^xc|U4;2&kJQou2pa*YBTNAD3@t*=1^|CU_N$1gsMjHPegRlz3#O&y?obOsUkEzZj885W;3Jmhm5J;}{U%|jj%CH?1?DcY``M)7?bu{<I2;^3(OkSSc
9`Ix-Jq0BeN)x@YDL@V#yji>XqId4na2skQyVnzHGYw7Z1e7PqNfJ<sg>bt@Fvf*ZE9-J@pUy6nmawB&u^aP9zWTp#h&yb_dOkX6wooEyNXiP*J+LsDi#43~bQxUIT<2%~!{E{I+Z+{N`+Vb!28zvTNr1{|-6r7z
n{qQ}^=xR%+Jz19NgLrEbU`MH=`a=j7VX!JjW_92n$yL11uYg~f;9*@%HV0;SxvxgN+XX!oJ|8Y3aoRTC6^KNa&f37weFu$qivZowZOXG_n_N0+Cg-|i)5r@HU)evaGANPLz+RLpfLrhz0(lS2~)0xmWpe%8c}Yq
`6~XYLQ>PQ)d}bmH||xvE39^G-vtjjbptaF5v2mOcWy?Y)7tu-PZj@o?KyDd!44PL&aRt-7Zr+3jxq-Gj1|6Rbo+!m1z7zGOpID{B*uE_!bh{jmC%36Qo=@$TJGb?)_A;}c2*-HiEdn36rZE>xdnlzy;TW->qkN2
mFs3+KIP^llEXxW%LNF3Gk)fWa6o0DmuA~RTQDy^s#EmQ`ip7QwywF%G~TfQV0t9Ez*F)w4%WTg^sp}DU|4PAp?fds8nkzB4qmT|@1=^gg=*6q14KE(Q*PXC1H;TXq|l=pp0a4DE1gHCO)H(;Ih}yV@saxVg;i$2
pHAQOD;mI<EfYrm-Su+FdW)LED9r9(yL|_y*l#vnT_fGaHzRgab^%!|U@c;EJG&*}IKW`~<wX2sgAv-6&rS;gK!$=hhf__B@}99-NkW1Y+%2Gfb!ITv%}gAOF=xSOHsx_xw?QtB%#t63G-sXYVHb$~d$0RW^<Qj1
tl1eFv+nvja9IX!utA+9)#E6P6R_Hh80@`HYt0@S?3BU<Pd$K(Qp3ite6(&ZCr?Eq9C~?<xG~{<tMu_u2o@!!7?qVnuDYzB&ro9oHUkkV<>~Cm1L}*6tFjXK4;h?=y=mGgxzEixf3zbRH0s_gu|4#9cH|E+(d_x^
es(;<x+96&W{-Nu)SE9SW2$X-0;$aqg^Sf+`kerQlhH65F&Jd7ootbw9iNu3b0VLyr$;jNYP+?xVYKjvRs71BS^KFrGel@&uVqPXjbD%eOw|f|rSZLl7nz0uMYx<tQg|T(8EWpmlyon<4sng|*<Yv|Vkp}Ea>snD
-Xn0j;jT!9^BMBrsp4_3zUALr3D4i24z|1VqM^T&8-5hWZHTG&B@O<a<Ij8}f!+IMmh%<@aA_={EA|;lWS^B={}8ArP#3=e->LBlxqp%OT0~;g=@e=*S7>aJ8|e|I!`w0W6VcrY-hoG0q+0IafjGd(RX=AkFz!y&
6jtZ<4q)L<cUv$LkwV^CmafOf1i;g6d(amkG4}P%ooA6ke*o9S9IdCMFw%_fV&uH*&p_xvzjgd0<EUR8T&TQ$&;uZ}%p6v!w3&)rn^p-1-Z!2N*fi>5cK)OC8Lp@%<79hg05|c^X^AiL&^K?+YS(S-jsaXm0np>O
EVIxCNKE}JDgWgo492{W>%%IWDF<a4Qnp>YGk%06*w8ps9O!2jxd@(|6m=n&o_PG?)H5Et2)F-IB*y0Ffcc_qyHKB#@uQ?NVD$7=%Wgv&3HiW-C<v#PW)qu|y&8>TXqjKil~_l$#b=$P+V_C&nAV9uUyMW>v%Fhn
7b~VRdQNF?i>I$@^XzuiFB)S~=U1G<Md};ae7i3DECol!{U1nu2S)gE0;PNSNz&+{bpu7N*H(gi2B?*x*;Fj!ul@648)<^?A<@4F{9q03f=p#OT3dLsSQ%9B$X0PVXtP3iOZWYPA(QRs-E3#e8}l0l9*F2dK-FKW
{T{AM`{5C5GOsG%KF>!XIwiB0s1PA}9gf71fLNk@fC)#qom0>Y0oS7-J)!Z%sIp;X5{^osjSB3Z5ou^gEsZ@5Q-1_l2{1h4CsYLvdckXdk8S2Je-l4L&Qw$?u!H$g@lHV*dnBO<J<j%~seau*;-Prx#^xDog;+Sp
MEyImp;4iJgXG%g@Qysg2HK1Rha^$X52z;iQb$sg)Z?=Whl*jbD`tGiX)?74UIM);`V~c&SMHDr5k&f`>U25=kwjIBZqv9vSng)YibHE<KRAq&&gjQ|`w24lsC;b(>%Jo~+wY>8y3~xX^E?xx!N!=c1y2<txvtyx
v?gF;<84NESSQGZ_d`8=*UG_yuZ>JGP-GpF-;nF$wE<Ma+L)K(%9WwX+T98*mA-5xDB-{ziD8X%2<?IOK@#BP1!hlU(N}>=t;`m((-96Xr0wQ$PmmzmC$61j`hOE|tA96dW)b;4(z|VI`86FJN8}BObHh>p3X5ve
Opg3+Vg3^}%bc36_+BLdbR?Q$u!H_b<QlsUe^7N<gz7l6jjwhn@-ge*1^qO}BQoQnS}qlgH{xWI1kZ5U*pi5juHOISSupFIjeW_|SP<c?<_x4N1yFjHz#0}>@VSgE9CJrNoE!$D6KOM?E3>(CvSUXP;e6nu?03w5
z@3I?0_~|I1UL*j&Cv%EjD}NqKj?EMG)(@8r-Nx9Fo!w9IAN3u1VW>41908!k=Dz4Cq((hu)ehzd0bLH+2*@hodN_}SZd2MetS%$DbdWkrQ_<YqN23~2~NL<+g$2$(PVP-M&XBeQm5?LIGv%Ot-YdBpFb8-OYZcP
KOU-}X>r`kMk04c8pTT>r?Q1T+gz&jwmtTC1t~NbC69dfRw<0TjLo)-+z<H6ItkVXGLri^-A|J+R7`=iLkf!`)s7eSyw9e?Bb-(v+ASHW6Kc}GInxt#d0*Na#Onb1p@@^|;#}=FoGu`*y;m@R05>UoN8!LiU>!5C
GjZ<co$|1*|BpT=m#xe+3LcTD%wE;l?@JAaYy@4?_mr4cM0I0BY~6X*@pATcY#B;*5PFhSUeK$&T!ju{-eh0}BYRD{gFmQsK{LV%y>Zq+CK_)O)(X)Nq(`lE5orWeD@A3ETUfeejE_;!P}xCl`WM|x+BlaU;JHPk
t1wrJ5&U<^5`~~iv!*NBe^)fEy^9+pi+dr~jF_WN)Gbtz(+zKX=-q<6zAqjUZSV=wi(+lVzywb^h!oiF(fSg$mm8p{wl*^*M-gVjo3I<b@+VZbEdiPuUocp|doeEwmi`TSBifEa>g)xH>iDngsfZ+xVl1)*`Wl(m
9A6w}n{teWZ+1Arc&2OKvCndwc{-`E_U9PVI$7;!TVy$0X?)BEeim^YuUp>oR2EC1Dc4bH61HFWB>a8~GaU=6N!#2GQUWsTIY9slR1PwCz0bEU0P<Iu7!}5`yjfr93A5v{hjMOQzfn`C-l2%e!r$88LP`MxH;lQ>
_Up+!Uh7pE&*TghpPcX&)JUVRU*LW&&l+3!n;zGZ?|$o;@!Qm_e!^Y1v!kmJ!xfOb3d4NpMw)LK=SPA5$*V1WvFy9}+VmP6%gq5SbkUG^k5z@Q=sAy2*?~0~`C8|v66TI;x=xKK1V5Z20+E==T>$uQwCdSX{)qIg
Juk7~WOfr)Q8@}`8<+duK-_DHv^~}I|ETuvYhBcJ1d+>(IKO&Y#x-6H0I(L>3Wl<`ooEpSmGf$iZhZb@1l2#^kloS0IplQ4svvdU0vDP=skGK9e=~<eI1>XrMvn4M!fQQ!2?8iFN;1Zb(M0m-a_vk5LluA3H%A*{
z-td;+fgiaxUq~>=(*iFOMC!aaY-i5LlR?>sr5~}1Nls}yVD!@dLK@bxR9u0kYxeWf15Au)*yI$T|q3D*L00B;ONf&_uTN!CP}^6Vzcz!Ze|;SUo8x?;uH9EAImBt3j{<(5}-#J0nmE?9IS2I$?f$?nIJN;>w7pv
u|G-9VB$(x23;!LOIsOdS6RmfV;xdt>Kg&++k_AAV0ce0pkPj~pGjRxBzx>fj2gpltkK1Ytg*+((vH8n6x1sD*_V&8UaA6N38Jv<35nVbYSu~TN9y79zf5fzGl$T&ZALL<g{+A24W}@a)2Lj`sxU)KN&cPq;~A%N
YVfi;Pmlr(D7FM42bBKBL}+64`uRImOO<{t6|SLB>z3h^WmA@e7ecSdjAeIp^fOkM_Y-h#F;;nJVSM4tY%9bT!$IV~Lntj`nop{2oj>9^#|LdL^zNrxCq@;w_ZUbE0HNDQ7RGE!(O`rDP9_EWKA=f8)Y)w@B`oFU
da*{b--axtGLeQC=e=Wd(!;y8uM*+s<>-=o-6Wz<)LBJ5I>I$Wl4sY}+`w|-IRf1Z=LI|QSTn2U3R@&BxQHR9MUHE>k4b)QFN04j&Yvwhv3*M2@bo&44xyMIcG~ya<FC|I_JLP)|EdrM|D5v1>L4XaU6!KE4s~1F
t`$_Z>yURwP%q;Y-uo!205Bgqou46+N;vBAGk&zpQ%<cLyt_%TD0Mj0(B|<<3v9-|c$#Gk){a`o@vQ3m0n(il#(v9;-JcPVbU1vzv)T83E!#eVm7)F9pb2MP=^YM{Wg9ZcZtOTaU7y}2eHq&7QI?t}?&yGG2u`*2
y7<wV5v#;e$<__z+xAxlOJ=ZnjAfj>%eXJ73IYpKips_0U+(b;ebRz`^F3H&sq=HH;w7kvaO*BwTW|e+c^fs(JijH}K_P)K1*7*>oxMMN@onv#pIN1qnMSN2OcLNRgNt-)K^@Of!!*qB(YpATHBS`ZD5H}3b)Ik?
!2pmEt?oJK6Jd`J<`4Q~<*CH#qSI09QF7rgHLi0(Sb>BnXUKXE6Ka4i(Ban-pPq6uuZjS)-A<4D!rlhFX(cbWJbnA~@fZbk2sLv3?8bFZOFHvO#$Ew^bo_ePKwXI8b9VnO!|z^aC3FN~q8{9G<=5Cjss~-LXH5gl
g`V2^^>kJA6|I7{fyAoLSJkARmGWja39rbjn~yFf?~!Z`H>n3kBVxKqwHSLEtZ(pZOo?-W)s&9@q>CPMep_sMgXDonw$6$$LbylchhnBE$&Znao16C31WEO2GDr(4wA8T}O$T%rLNTyK-n(A~?QqoL`*3Sbk1(IA
PALA9yC5A4J<W!`O(Sy!)#LTk6)_Ya#ob{vfFyn437QC;<6uf;hjX|P-*kH#F!LKnU-$JwYt&nxcnmf8hlsB`t?C;I$QOpa^(`e6$;?i^&Lg($i^WND3=BPSq)NWR7<KOxhr#jf)m<OncIrL`%d#|q*mmN5E_@Bh
M2I2UJ)&TZCpvqjg4J+D0pQkwd5UkYjnz#3+Wb-}3||x?NdkcA%=p8_r{kM7Q!L6ObLX9f#&+Bzzb?&T(a%w=ql4?%MxuWZ5;!iIdZPQ)dOdtgGL0`AO8P&S)$A(sbi+}1h8LiJj`s9e^yHx>7|GFDQ|?MdF4mji
4f$2OayzG3pp1ZOb7e9+0Cn2sG<5-Obxut7r_<94@6AG&)k8=@-3-PR^zp^jwu8*O;CAT1Io~bvcT(u#vC=ihFp$n=1%!z~NqBr*{SEd+sO}Y}DpNNMeW_>jU0uu$$~Uh~nsY9`xHm8uziq+k;sv}~a#K0C^fm%#
3e^I{)Z<0?RJ(+MJUb|sGSv)TT-XgR<IsLGP;}61VBjHxGsME;iAU0cD6M$%1X)US_$mX1y2zA9?r<ie^A%0kBy@T%WI-9zSW7M2)p3sEo)bhVZ{DpkYqg%pyvQ&j`V%aU&b<!dY=`<sRX8=pfhY+kW2Kg+|K$Ey
qetd`9l?7?Y|a8E;$az_U&)w*&X)pa`XLMwhY%`8i=NgEw_7+yBQCk3miUhb(j}}dRQCd7;E<RdA^@lT&ALrpfiIuN;3p=cC}wPO@MDIe6gDpfdHxh^HKO*s-OZcLM;(;1`UT^gJqn7dwUqxh(J<T3*5P^0Qd%s9
^^zQ_pVMZ}gN;^2swCNRKNJu9gpU_cE=9fFi0OA_G%}}y%D<C4?LZ&N_9#8CRI<HUP_YX>f=6;EVzy|5H(_x%1k-YSNB`^!ybr3)9=rSOV}i26l#cJ?h)i&dI5)rs_2Zmmlv3r>pAVR^Ie``_nUI|#KTU5fQ=E*J
Tqa7^ahf$9rMM6{+076d9ecLsY-6_2#9@m=Q<-R*UFzOfFXK&27bj-4m}u*~I9urY@jy8QGLcF<pbI*4;cvW5lDr9jnWWLnav=a2Z-o-n$C8jbDfl~@_cFu#tS}jukA6ihI;nbn2=^(S{a6I%2g@z_qW@s}q*wt6
)1Kt^n$h^T+s|>Me2ioy4*tfcST|(E%`jX`g9H89P<^ULkKPTOi~M81&@)CjwxrW)Q{zr={Gsf{?YU|TWwA|<w<L*o>3#E}?1GK0grlSZpA%E6C7T_vr85aO<jD4~xW57cQHH$Oql32W|H&&ZNLtNG4e1I$5NOK)
u&K*v4z-X$=GQZ}$cXM_w?sj>kxYZJc!=z-{23eAJqRx4Pvrr4KqoZZ5KjZ~D|rP#R-m0#HPS51F;VG*F7)Vy9omgOAb4i|7>bZaEgKOKxgBFhLpy|6Ku>uOC3-}X-121(abhvPL{SZiT>Gi4Up4(+4x56gmWPI@
KIce@7*n;MLBw>(Z-|PP*5JAy>E2(QhRtW)W}oAf`9b|Cj^fk+uP8JL>=|VWJ7Dm?+1iQ9jll`N4|<`QP_Mq~>v-r;FGm6UFly|fngI92)idl9^OJz$?1YF?^9Fxtc+nNHtgwf<{Q3v+nQ>D2pc;r7UB<GW%2Z${
VB`T5_IpIqldYJEK`H8u=COE=u6_3rE84c=FZV{=Eh@Lu_vx0jJ31dDl%RM6fEoM5H{_RDasz(8U^<*~Q@19hhG4kz=nm=mpzw$QU{O>j0n)Gj>PE9XS5anATxEirZ+}U<(ZK7#*&Iz2)rvCoL5vKID_8EPIcSA(
A^oLjqVCee6SDouHV^~icyEoIUOkA+TN%Xshqkr-lP76cX0+)M`g94+`NSng0MY)M<Qnjl5wo!2W5N;|<)x}}N76sAR9lv0CtESWmY;GmFrZ&FC`<p++P8X(cgCudVpTHtE!ZtM`lFTB4jj3>KRnB)8CU0mU*|8)
#C$10%sy7E<vWMfb{KhCZyKGVE7nUfz=M0*lhg~#$DrtQ(mE(P{H`+@L_z%$umwvbCvfEDeWpCl^LRX(&GiKRPx@)V4u6N^TN3bJI=iz~{W5F9I8#ac^{ZsEFNI_@?F_@&5Vo0_ENhZVq6!w$3w3DW^D3|$SvGZK
9I^2tJU8+w*5x==51`Yl(LNGS9|Y@y!Qa}Yx&VSEnXJh${=stW<^vpu5DNl{;v0hwv4hi41gbeWFe+;ZXdJTs5is10h;OcOQr#Z}6{ywGtII%Yq``#yd)1I3Gx8&}vxno1-xI$=9G+g(3hu~;Qyu(_;;upB!@<*)
tdrr+dk}Sk{@?Po0A%px^Jv^|XKn1fF*(KvCpX#h3`jD*eOQ0LGD<=`RbrBQwn*d7+Qw;t-v|n!SBL@>qfu%1TjKJN4NHt6C}Zl02`Zf%_x8pG(yXVnut00k=x&tUgA&R7_0lW?mW?{?6@@TkW;KDVNp>gQD?rIJ
#3v(10j&g&kadp^(O{@6xVx^gq+TmlwsGDG<x?9W`}as29ct6^9z~*3!YMi9BGB#M4s<g!XhXo}9o-vAq;^pGNL}Bl9O+lTiq2AeN0NX`N1tiK*8nfZ`i|lOAeaQG+4b;jKnV8TWKFnEz`5IrWvm&YN(sS%pc6RT
UZ56t8X7euCNI2LXeSZ|#3>T}KGxc(Fw{?o$lcI)WY)s(y0h)h$Y-IRdT93#T{f73O$7eGm?2usc$=OB1ZG3r%^UcreT#;&WknQ<&>cSOLXoZ(O|adn;M^k+jq|5~3mR>_Q~J6h#Lo5R36%;8QZZM<NxRW!=!e&b
Q1IlJB+xV8Vq-W~M6(1ihWn9}FIv(_)W?te*e=3KRMnYpbgX)x5S1cB2L_cQ>)P<NpqB`(zFsj&J$1>r_f?d!&&4{yD9($?urAw7eLukEVB>_VD~D~<Zm$TIV;F$?AUufoOzn)v{15^HDflDzqV*c1>hzOp%4zEM
qWYYohq)Q?4H3S@%U~}bJ@o4A!ROvaqtmUh@BUlNDhndHwK7vuM5yv!gsw{kZ-+(Wt-o*kGKm^VLR~1jmUEycZOHm_|Ma|5Qlq)8K_IlqV$TG`iY9AJr*>L*PZVz{3LMg{TvM|Kzs8~&*5N*{UVt%y>e(2wjQ&>1
IQIj6B)qiB@+$UcDY7kSgEx&E%eKWy_KPDk{2oW$!#<15I<Gwhp%B*3YAZ%<cokbbf>uSulO7O4h^O7Uw5FeJetIdsmM-#wDm@*g>Su<p-Z303c@C!Mo9ev_9GCAc8p0sb!*!uK$-7~Ok7&+#*u@VhR7)*>Cd-OF
w26SR{=FMJ%HT!kl_D%PZQ|rRlbE%mUT+{UD1^pyYaUzwj@b#`=h09ff})|WqLO03JI6<OB2&4VsYT_w%M~P|UErHB6UmC}#o2$Mq39;yAOSYpZLXk}eEzz+fKfKCHa;j9Kv_hd4BwVkZpN$A1xw`Es8Vds#}d}J
O5|+<huJb-+*LY;A1$4LOr*#+?n$h2QVuom<!>9!0)E37A<x0a5Hj809h3y4<xv6XZ>Cf~!w%$YGe9wE?#)!HSA79I-?W)}8i;58;aWh)58jk%t6y`^bZme*bS8J`kvu;qu9YlB1w}8yLGDek)YR|krkM_j)2Y3M
QOVoA`+lNZ)1ASwP)GLW1ysd4t8B>+VO;e;sbPql6{{N*wo7M_O<|jPRfmM1s$Q`XjA!sh@xa&0?Bk3(!gqs;-?RJ6(g5(V-;g|Tuj%p-3P%yLWh<x*0^L!pj5k$hB~o%5(_8TK*Mcz`QeB$+7SDZZVaDm=Qx3uI
UdqSfx3MiKWa4Mhk}HgR<!5o2-7z7To~!L^iLPSQ7n=m!-r}b$SVj3%ciWqoV(XD;fEHs!PtCov@M7qqopTZMBJtD3w{WL5TR<_|xK%Byz3!Mx@nBc8wiLAh0#UN?f4oNY0#+)fn4`;Vi8d{*bS$`nWxRlxzfW-t
r2bbUx|`*)*l^DXEjos`eJ;&_V5Z*>u<&B$N`lX4GN*k}HkkS^(%NNaD2Zw-n?!sUB#(R+?`tG_%NjuLc)=x|?{xB4yYOTTrq|yvnEkEv0w1w??T7$G;5nx^00u?JJ>+g6YlGME>kH@G2YT8Wwt5N_A(g_1O9-OF
9h0B+XmIyvJ~R2o#)Ic*_(p4f$4>5AXB^;e3YGBWWcBNS{vX>Z-3rh*cCgaO&eBNpOCT+e5}FJkZhQVy3V7NpcW=>sJq7LW!^YzI51TMr94{nl&XRn|Fc&pU=hNXnePAMGD)iPw0zh*cUsUTs8(q$Fn8%P4%pr_p
q{C3=o^KsI@l_Px`a0^|vxW(n-&|>LrMjGM>J8L1Kz=d4?gF<3nG#{<L9|Jn8gDO{9NeEx_L{=e#K{E**7iNRFHOvd+AhP3VeCt(7X04iP~$PFwd5dfkU%Qxhwu@e@MFvq#X?R-8y96J<qt;&CKBEN6`g%=oBro;
hcx8(lzVg8S~-+QyeB3Oh<K2HAn-DYpL5AcbCaY;w3uZ17g_Sp)nnvse3kBK{GuS${P<j|KGfg$i~!TuB#$BzzY6CMI|Vd=mKtn|$6Uih?p~B#ykuGq91e}@eA_+Fdtb#N!<T@#1QFhX-fyvDX8VSD4u~0UmOp7A
DH5vSZ$peY$;3%PkJK@F8|X1dn%}<R`^Fra9~w?wZlq7-`Nc#|R<fB}$Tz^?T!`e<(nCDeUX&km`fcz~kfo>368#f4oz+qWweeXf+bOn+Z7c1W17IV{tA^Lf?%@V!SCuoUgkk=nvecb_nVJ-D5u301v?#%x)qkfo
X=J~2yJ(fm@2&o0xGoQYUfWHZF>ani3&Eno@tAh-sxJHj2YrZTO#PCz*MSD$K9zJz%vh&M$6s_>-vVfKryn<Eu(2Bbdq}q3r8;B{@4{iilQ37&vzTVWUuj?F-=Cw4M16O?Nr}{|N9^@ST@j@n%FYW86AN)0F}lsi
-^2?xRb8U)x!Ys;4&bzzL2AYf4ZTGyEunD?`d!bC60F*e+hBFTOxf8n#F6ZSPyREJWU=@?YptuWKBt*W3i!>@kj+0=Mhv-1l=m|hS#HP|=!P$&Q%A$VY~lJeF`8OZ>TtnPbde~t<~z{7=kwC~>Y3GHIzRRsi1(qL
gW}n|LI!!}6kqQ8TM;rQmxTJ=AwrR{@84hd>u0!itCY<<i{)r_+8nHWha;p!6(OxR5(F3C!p(%^yolO)9?AEpCd$&Wy}3OiGHhvfLa71AVTclpRrxw9-9eGOY<ih~>cgj&x9ce+rNyeOM04^EH!Vj+tf1zWY+6PS
ED673M?{h<n%JmBLmc2C`m9c-p*nDfudPSXiaGRy`cd9bDkEHmW$KPN84FxfxFRbc)jGMO72z{~h{wPjv4d>dW_U)vea9g@OL=txa{?rUAdTfod$a3$c0O{|)g+|_Y{jarv2Da&43f|1))8D}h@C(h7Vb_KxY+wh
xHUe!LOr}p%`ZB=dN1&xdl_P2-8ZiIo0%<YrW-3#9``krdm(Xl#DB4sOzC8&@zb0@Fv#G*jtPCcZ_E5`K3tY5yj7YQrakZkeJGCJ*x%d_M?nxM2m5_#%G5VK3{*@pxUNHiw=J{vc_&~AXm}k+jW|bBHMVI+vB_bZ
>NPJ5ho6OUiA8?+`@z%yGaiFU1VwIzNrR<&^ZU<YbB`2XeC@2x52;<UIR0ntsc4PTiYe4Ph7i~*nPsOxjVnn5eQ9dFs=%j}KZrK=h(AmPlEH7Ylu=wHmP5?J&Rc)ORe%evfl{B)i#dFQ2`$F?*=jlrD4}mTYwLwi
P^;~T+WbOe>nBQo#63Fpzz4o`cWQXxd@I?&58~(6tpgIm*MXkPZ1=*>3pRIE6!;=(q9tE&+4tS}GdN3tR4{4U#Vp5DLmc$bl+zl0M;PoZpWjR&-V3OS$P>4}w?Z?lQTO;ARxE0l>X?48&U{STDWGC^57tVpT=6Q*
Hoe6VCscj8QMJvv`CP$i{vh?%)ECDxtCRaeERxicl%DQv0z5l^@(8#+X@Mb!TqrXWPQm=<w!<nF+A@QWqNWTU?J}|wz`$H{qqN0)e?q<_8dtvN%<*GRpYxA9E2;RY0%FCzG0m<)!V)?f6_F-E|IFk2(k)=h6vwTJ
YO<v%YsndvB&R+jB2sAJVm&9dWzGwbFWD9ewdTMou)1SSujCEDrw;7@Fx3^nh^!x28<Q8T(k0Vrq7CcTq`uU-wb6Ch?PK!zv-hOdcZP3$?p(<2&*PibHev(y6=dj&Nf)dt@A0hcra2`y-&<wy9$e5%W#W+dlO%Ei
$cLl&Hh!>Cr68G%4KT=NC)`Y$aTIXM8tRPmnU3Ur&2MK<jYSz>iqB)WD$Hlx0p;GU{R&7shjyu;@)3k75!y!HHEcs_!BYJgYz;z^WH*X>`7_)v6%Q|v<por{1h?VoFRDM)FIorpoVR@MZ1VC&62|M)&s3mq$R{%d
2XmWZ&+ENLt4GrblLL55VHKB)ycq>gi>FwqCt=@VvVLANa=~FgfcC@8`8FUTK0^e4)E+5f0e2+^uIaN)y~{~(s9^Xb1IJRdjXVKvm=HRl6<;45x;sjv=W^N)np{gU%VtxR0FIKRuv_riKL=fxgfjcRFjmv|dZiP2
@w^d#V9ID9;A$b;-=QY4T5W6<%-7=2MD57(RUra?g)Q!pn$pcLJS#xd?sN7C+!Y{d2QGqE;%B`N?rm{P0o~wnZjYHSNj|^c{sq#cPHFjE0LkHL!2^Lj(1U_P6M3@E&DC};S&NnT5@q^CW8aA0R4X;JfPueN&|hr9
5xh3v4>n~G0cmXqoHzp=3WT+XxRNte6a?MYK6>1kG5%gOxWYLd1y_Q%Da2CofFsD0fZRzb8F628Zq1OTAYE6zA{lF5(Re~gnrMU_`(+}6Fbu|dP5RVz+Z-3<IFe=X<IQY8@AvHqARRZtK;2lCE{wF?o<k%8=x&&n
`zu5uI`9Cy?+U7Y+QGa1%m3m7W~u*{v=prRA(lx3e*?!HU<Etd1Gfo;*T{{oq=XPSe~3Ohidsfh-Qj!fEjKuGmM$<^ycp#N0j_-M?4>AK?^Ey)AdT~f0jdc>twu<Ue$ox0deK6l1{iJof$@dvd`+QDlN}7WNnDFq
6kW3St2MGHXW!Ki<Wynsm{HG!s(B{0U6*vlMv97U;#Ep{SYgHRU4<%KAf(esnHHc-8gkc_<PU`0UVpP+Ar%4#Jvcm$MX_S=<I(>tg_Da)QK$zfM-`WUrf#vp_czUA45>C;gJWr@B;KlNqNXI_N7ko2BO+Z|Z8R{~
nUZ7a*_5B2<Z&=H#@6gL{7X!-Vg2_@HY7CSoEY}6F>ek#GF105H0Lk&HLHO-usJ_a{!S`6fV$b^X*Hw)s>{o38iCmH9(?$)=Xr(-P_$c2=VKUCg{Dnk>f!@5s1X22i4tpxml%BRm@^guk+xa<ph>?6Q*5Y!&1_5y
0a*MAGd2;$C;`Ly&}Vj-vNdO(iH0LyO60iJET5`WRwCfuC7Jw9y5%;mMwy*LiK7f@P<4`%6FFI$ac<${ogfs0<ug1zB>EuuY;L3fG89g~ImI*Sw3MyO{{EM?t)bZb^D#&H4a%A(Ax2wcv>1S=@q4hAOvTgmGZYHY
KqREo2dqJt&m2!j-f2$iwV=iU3T83D+~k{gYm)Ikf`x4zVL(3}*YCUT8<12_8p14;RvwyI^zB<Ie=ftWdw6_Mkw*$K&tu6b`kdzTA-;qI_i@X1I5RHXqk}5&_^GmY+bUw-98gV2^fQLgw1_UlvXfM+W|!riV6mzS
kWaFmys(T0;c&GFfVO>XwfHg;R+Q~x)Et8+V_clX1T(Ot03-I|70G5^p-tU;KvIcHZH8!wngkS^{NCVJ{lg!-<2erYwj@Bj*&*D8*kPXsaFz+J<vqg8#Iy=|EY$3GY>H~iXlbZ3-RTL>pUN*)QTa-1am3a2O=goB
pKOD{V6ZZGXz7eub=DxLlk1uD;OssOlSVHcnV_d`;P7{}t0G|8j9Gzsj%qtPKz&|A2GTV!=G?4&t{ad!TM5}N%CX;lu!}oloiu}mMQ<RNewV^KJkw<ypx=t*FOasWns6&1)c@D2?&9{xZgz74=BVpXSj<McKhuvA
B?M3(SeevuZfneE_|HT*b<{CUB!)C%4-rb6pgH<9yAK`|h_m?p45%-a>|xzmaSJkIt(eO7D;)ZS^#!(mCJ<<}OgoBqFWeh(y-h+zZ1KE^S~7)628N_U7BF81Uw8^7|1E#UvLoCg?-Fjm&#+>#{k_5?q4&ZkT%#qe
Ai_ggiwTlmjx^e4Vmz{sdB?L&FNrs<8ti>x|2>(ZmV)eZA%@UlzsvIx@f0!C?_E|`$JdWRRuCIudIleppvK5U-f(00Xt^_8-Qsg@(<8jq)I185+ehbt?EHFB(hBSwW7qzjcw-#e?cfq|dnv||lp<(q-c@&o>D+Ha
Bu3k*$J^g<h!WRZi3ez~6#P2vN8o)zqG5&y9dCO;2`etmX>Ov_aTPlcSDY3eX!*ZVmr9OQy_BRQ?>^gpel4f=)Y9`NiYU0$y~c<2$)y?S=IM*?dkB=Nqy7JU&~&lSn)`&<EAjlv-s#E)gXso;4}YQ^0a}1?K?;Ja
f+7=$qvUM?muU)AdRTU=8_ybL3XZ)Sk49aAx#p~MTDvL)1yz*CuJC2{G8^krY}vK1&jj&s)xn&=M5>!zt5b4Ab~-3Ivv;ORxeh1aASPNL-&n7375lq^KWF3$Jul^iv!E5e57x#+7Vn6W!4kq9%sp4*GR%Kn%7aW!
m!(B<3)oZUsIDvp7pTRoaqonToJ(sl4RS*Oi25zps2|}LW=l8K;jhJ(;2A(?P25hHLWS_LpPb)MxUMLc`G2ww7|9aNZ*V+j`q;&V((Uodb@);bQNVSlY5XgzQg5=C!lf}@a0|Kb4|{+lW74#1OkOQbB3!rP5*UBJ
7aW|cVuNek*=tMBN(4kRRUhv$J)A?6Di`@<@xDExE#Yy!vPvi5NB;;}u%KZkR$ntzVu%Ek!!cGT-#N5iJW#@C-0opBf`<;3`aofYcVo7;np{NhYENU_lIfKsO2SDJI^Z~`KpO*&JHuD(RF~>PE3UAA2<Km3dxe}e
vQ;llk8C@px`P>E`oHvc?@pQJq;Tjx=<0*@u)1eaxEe&TP+ym6{~EK-0{cyen8hg=%hfj8p4&nlSNWLC`)RShK-ygc@ED;X+ztlIZB-u7J4D@@KsW>~X6djcxExiiB`D9v<h>2^Zy1Yt1^w=);b9j65AqGsL@^8~
NWt7S@Z#`j<QGetijIsCk84dk9Aw^iMSOIz5T&;L9U4=pj2mKAgwwl;oqu%9+q6sy1w6ZCW`w^uM#G(1JA^4YSEdJ{(m0!i`5s15@W|vCcW}@mcR*VA`+b?+FAR3&#tBFV|3wMtAlyJPS04df@{r6+uCqTt1;q2I
t&7dPjE)|trok*mE@g)^f%#oXztTujV36O}ANqy`!U-ii{r*2Jo@NS5F2+Yo(mRC3>oNRyyhjJ63}40m3Hn^65-RcG|9aRqGHYoDz>X7Hvr;BsD|c=3Rp*ZRXaN~&B!nx^MpuxcC<>*^C$16dY(O`~-n3W!5iVnY
X<&N|seBh6v*nIKu;hc^tjj!?^hQj<WJm)o%Ov`ne+J}*ppp(#TL(7Z{GgTbCKw1GFNm|>5c4<99XlLem@T<hKX@IU@-;?+P4sbH&4-TW8sfzm{%mlq4p}+CbpwQ<haJ%B`*)P(Ra#VmHIo{ux2q{!*b?kp;~r#I
TaP4SZ1vt*_R%S<qS?GI-#p37)}|k1x1kZ;gqRmH^V`#0Y@J1S9B#GJ<3U}7?hP@x$PY{T%FMMI$gU=hNC)!Ja7|$o%<aWG{;8xZ*K}z9F;;q#4>P-eN2850JcM-eYwK*pjJz#H63c;qJo94XvayuRbG=^f2bqTn
{Mvvx+XC<?HSF{`4n7hQZ8Ix$G6A6l7PcF^FI6dq8h2aM!$kWB3vaCgh@Dv1#aH8|59}`MqO}9U*3Sa;#G=3xKJ*1UJeU9>o5qP)-m;0Bo(P+p!SMrHnTPv$NCM5YQ|hPbA~>{C-$}AR>>2YmU)kWZ=~`GrODlqx
@%eWkLY+xEi4rV;eIM_Ev}$KUq!{>SFk9Db4e;l5>xv+?y?8KWN>}e+Fh%S|q0N2Qg!1;}2icoo5Q8SQOY)3yzhzB?a%S-uF|-_z)|Dl&-E*asVJ^z^eVb0d;F0z=V)cQDd(e5)F3y9YiH2VGtv_s>`;I4N1)$Ha
)lh%klM`JWb#zh2w{%Cpzu_WSac&irYuCvZU|tDq0CZ&$W8Tfz+paiSti={O=5ms3UoK?voWf0X{SmZNa-%JL5ni`6>SlIA$hsz&$s($+le6Us9vOXa1(Gu`lJinXq#yP~!G%QwL@H>F$Fx^b>>NGC`QEF!JYi}(
2+v4}BQZC4vV0P1BfaUe$2<sLoy^C9Q*cystF9tq0_%xsR)TE56dZA`0&Iv*fm-Nw?X1G_y6IfaJc<u3^&qSay+JhhfYws+^8ZdmQ)l;2Qc(|}Z{+%-1R^k2aQWfs-6r&Idf9~(3{F=ym=-){{B!Fr<rp~RVKh-}
|Gl3Q7~k|s7M20Iq4c_HwZ$<Ai@$~DAwPtk$mQi7eiBs7s|_^v)7yLWfc0?h(}r0moFI8Rxbt%nRrmKDlI)8fz>|HSj%?%lYtTh$^j6w{M#basdzW^ECIVV#)*18*372mLV_D?!mhT?@;L%PQsz@KvhfsC|X23iB
zekOf%F+>@>NaKz9B}E{y_()`(KUd|_+VnClu4}>XUvZdx_;kZe`ab$rZuynTX>a>O|#*<H^CGujDePUe0hm!$7~hxX}j(_;nba>i??4QX*W4)Ch1yVV+B;vp6*XT`nGJBN%0dPWM?A`+z>*&MmslCJ($uwZH5$E
_bFr-V1_0=wj6ILZ-1m6TSq|Z<Fk{Buf8O<CYVh2whJ-d#x%?FTU1(}!}{fBJA%W$QtOEjS`*7zkAV9q+Ti4CVFC{2o*61Q0iJQ<V}HX1wEEmC_Bp_9KS(SWXG`eMrt&`h7&JH!%-QyBDe1uibe6-Bt2h3UFxVF6
mW1Np|K8i*1}*0yOyHE*bPWgjvKrOpY1QSyxkD`z`qE{2X8F|heMrKtr^?3z879c|HcZF_<{XRlk#VQf;xkb|`_JPX7a3s(SgJv(K7ZYUFega1+gS!62THe~(romEmcHgJxlKTEUac7x*Q+GY<;DJQYt-*_Jzehw
(nI^w8kbrzr@*D;aL7|!50L;a^3q{cy(G6lA}M;kdmri~YxfK88O#>ODf+d9r+j5Je^SVr#OaGNCz(cgS3QX!U+wbtO=6N0!;)5_JPaJ_YCur$t7HB2=f|+Gua1*{ZJr?<^<QOY5vY+g6Jlb34gX1jz;fh39cN}~
vN)US3xLoD!HJK?to_6la7S$F6W`HQB(ePyW<Tn_VuI`KxiPA-rB`EisGY*Sje3Jd{gBgm#&*gc4qAgIJ%F95_q+U((G)ihg97h46jj?#?Cl8G--|p>4;3;hiQqYlV>5mMvP5p&hGZXX!K6e(Ol=RMQ@h3R-@Q}O
L?sE>>$xwr3UBctvgvUyNRWeUOx>#KrjcI(jZX-L{6#@^o6-4sFmr#^0%l%%RKDLzyy8SAV=!cz7fEmx2}QNR=14?6onop0E8}P0nxU}=SSD=fbLp5MgP9tOw`&%`wKl%k1gqC|Hh|}fCqyHKbG__dI$s+;VB_yS
7<^O_c~=aVP)t8Mpo%mE$OQl(KJC1>e4dANId;p&B)RjzrcMJ^H>5VuVN$85@u-ko#&_1mIPI?n)=F}gNgqm*=&cH4>opkD>JY`KTbzwa-UnA#5KgtHS7nc*5HtRB2`Y2XExVl>i;c@n>rX@Tw{iM$gJuy}>uht(
GQAe!9sF|hFnAXzr$qw{w5VQ4^Ivd9Fma>VR?$s+s|{k6tl7tQs*6OJ1e8|jIlIsBHh$vuJ@S=@TRUuR*BP4#dRMpjuFFso!k)}P5&Z1AM1k5CPnJRWC8`}g*q=_!l!%pPmIs1VG#@b~(bB{Lm@?kZ@1&Hi276ex
Qx$QOlhsC3u_D}wrTHrqE2jqvij@>lcS@7}k=fjPn>}Z5vu&<AKZkZAq;Uk7ukfwYeEn&{q)s0=?4ItBwb-5^dTL$qN#d_sg@9iK{33(CSf&`nmq4(aGB2?85!Qck%(k4QrEE`blmltxpx(}f@M2d81#HN3$o6fj
d>=%Qc0REx3D~NV>NjT@%G_py-S^_}cmubW8>ctTsCiph?0YRnvwmrye>5{0_7CNp8t(|wmgFr4RtDPe#|rilbWF1=(o&&{1%q$Wp@nQ^3BEiwWW4O$ur{B0${>qj6~f#Mv(_;`^@`k25=g-sww@c53t*k-H-h+H
j72AE2wSmb^PuVWX=j~L>+gF#s}kRelZhACy9!Rk-^OcOM~5E<AIwd@av!Bo(!#KYAfGwMV@6@6dWCtoLA3}_l+HnQz#{T~iY1s)`35-%Z&tnZ%n!-hCSkX_Yo{JYBCHn&M7V2B*oJp-vZBm$kioj_8_vrXsG%G`
`2$4N;ZTABp&goPCN!eg7VE>o%pl4L+KZ;>(!(X{{sX%6j@$6!7`Y#M&PJN;Kz6zQRO5>u_4d4ojY3-eTmq;OQ;ktcBvwB*VK$m%rcAM4VpbuywBDL6^Jy2DC8=8<kpwPAYZe*q37zWs&Y-8sW-rR)3HfYdEJyjo
Ix^u-49`nedP0DbSkMx~OPp(9)Ptzuf-_7;;^Z8&G&t@unm&!Rk^a(W50JdBqnI05>}A>1r!7SBnZe{l+nW>S$Io<^t(<M$Xtz?-)YWHXs&HlVlA`zZgHjYH&O51V0O*v46cZ^1P)^V9Rdd#mCb-m950<aeLX~3H
BUdDi-Ow?Sw&9f}1}V2UGd^UzZDO7khCp^iqH$2-!%}Z)A>i_f%+Jjoa<)Z72ZO?Bv6CU~Jf_OfTe*#5{&yL=l$+a?L(p%>-}xkPixW;K$jQU5MT_U<L9jW~q%#3p=qIEbEs1!qP`~G5-T$eo*5<+KBJG+gMZk<l
{|P)Jgf;%l<Ef>sB?RAHve<&BS_Cffn{?Iz72ZTU4bi@My~u}%YxFN{u22;_MmrM<#w7O})&mViDPS&a9c}0WQ}$fobd*HE;;ikwWW?3POXAP9AJ4O3F}^*Ru{+|*<zeIw@)4Zd8d+$$=&XIe-*KViu0Qez!ypkf
-AD}|+9@%;cmdbIaDX6#M_7wih^mE_Vgauw6Kq(@X!rH7B)M-0k}Z#k0$0;MyoD>u9E>D2p0p%`mH!190TplaEzXcYgy1X(&r#DD=^aP+M3$PFyirf~wrnkjHw1AfGG-<L5-mU8V~3xZvKu^$c!}Bfm;FdgTINVE
@~WgB9)`#^eb^?z%|CTcUQj$;PkT_S<Av@`Q_Z%qjQFdI%>*sC-+S}bOdRo-YU-uZ+|o7%1$8a_-!3fOax8-U*-L|V1?CSJw;>Ypyb)a%-EX@O+t#~1JF0d3{&LV+q9HT!%w}ByWaXjH%L>V4k4ku@gnSKOW2!WL
*EpsLh>C7aV%1R;@Rd4phX>L1q59Z6??bzEm#hyoQ+B6LxZz`hpIf8l6wB7surW42u;&i_klqUzm*cO!APIboAMu58bwfTA)W<YoH&NC^UCk)bD$Ch+K^3h1SJ)SF*+u8mt20Z_(72UbmD0IGp~)12xcGW);;Cf!
Jv;_fe;TnEZL<`_U|`E+uv0#5j-l_%s;v^+Si$yXK}^~u=y>d`pCnM(mrl%IBzPMQNO|jfH9wFCRUmvLoNH)#ZL7C~Qc277i~V-#Ew(|)(CN=cjv&aj)F+CKw$GFStYkm#vms-=+YgEVIGTm2Jhw$6W(Uj`bVMNL
OpwX2JtHoxjP`v@G&u6`&<aIsS;Erx792zBHZb;XeB+CsZzHD;zBH)v3Gr`&H3mN3OTERZjg99>71KMPOY?f5ey%1t_l0$X>kWd5*8fX*!jzpJOnYy`K;jqKgu#$dBy2!lFZP<x)Ge1<IQdDnpB^<wRWVd(ILXuu
<+>A1-(`kl-?Zg{pZ4flD_Av^RfgCgj!c4~1)X+A9ar)Y)Nn0Rj!H_VE^JiuS@QyZHk(;XEv5_G@2qiGfmSWZgW(BrN*G&9gbFDL?*ad8W7Dd0Xvd+HPqnRcH&dy;|MbI+McasO!gjn+D}9t=npFd&8ERR^`;mC~
l9Epwhbi+nYy#9%ZX+td>{uD4DWypv24o8aOY#M{a$MVMC)6o5GYU$M|Ct?3;F-8F6TNh9PBNb-w35rw_>}H-Z`X^I4J-0?kqCjL=L=}USF_4oAE22d<Eal(&VZ>dc>?*Ec3l@rMd`Q1tZz}=*k!S%L`^`@&50qj
hEtR?Tq3&!@G0A#QKH^wSv4636vQTcpLQTIr<txQlAtRU{Cjgor-XjfQCro8zGs6U;f4}_=H}9QmUi5v{paN^binNfY~07R06eqTU3ky-4{k-R8M{J8Qs4%*j`-=_L<S9jI+GK5fhX{1iam3%GRII-wwYzeI3zm(
RTOaNql^p$AL7equI9K|b8J-z=zPVgWjNa{<biw%A`^~p7oG$OBS1(UmWv|sL%mhuXUTidm<PZ)bMQr;lamo9+Xr<^eHuq_O$?GR__ocM|K6{K-W3$BA7#L8ScBgLzCns`H3{gaAen*s`o1B_@IrLPS^1Jipl~p<
m@w#bu1v2tz1zc09CdNr(cnhf3DGAIrz9=$?0geS<c0YUg&)m*o=op*w5XVgD1Zvb)s8ho9s9Rgy7&Sk3Q%-Es9}1YjEiE>q1|~{jnE!PgKTm*gjLYUS*@Nfqg?rt;*le#$4%ylgk*P|jNf94$G_*CZ1x6{vt3Dz
gp`vEP}ZnGfbQ+JJgUX@>WCS!0Nn(OJ4L@R<#F{Ht>=A`Z-`H%U^92Wvo@gTKj+Rg6wjB>__G(=T9xzdXYPeVj3PZ~;;9OgG9I>qwsJ0Zd0j7nB$0Nr(G*q}|FMKUCWhXzDTiI|b&KA0pe#YNra*cKdme|M7JMWV
WdmWyRj2L#v{g*GQ9u_${KPMN&$X?Ljf~gHu336r6KAF;^q%?J_?Jiy2JKs>&Wl#W*s#J*nf<C>@~LgpD^R}Ytc5BwE5@ApSG|lMiMo;^NFaoq`<TV<*5k7IIt_-80&1>tj1^zM$yMQx4b$^(+h1+_j0XGQXoz_l
XUEfnu2Fh^e>9nfo<=#b97$E8xz@AHdh#jXXkTAn#{U*+?Hux2h=ZK@rDt-Me1W=5x_ZMEu^twbX?3|2n}Q6)FOu@}^9Xzq#%a;cxdpmRAqq@9iSw%+(dLQ-ri1MPzlW}cRridfSWq_-DZ_|-eL1q%IOz6e3(t|6
P?^Ol^49{fReQaLQkKP66&ViBy2xGHw^FPH1z+W~a;2E;Z%X>f<%EBYMOL{^Y>HnAz_d&gh!%_sVRe9!v2mQ?mmyJsu<Mo&VO?s~fp%1=<sDxPuXF-a=mQqB&SvlDV}QvBjn6sTA?mUuK{i@Ep*&CJ&aZMZmhoJx
(-}%X=<7{mR$j=Gk8t|N;rYuw`pyK#w`2KA1n#TQG+c;}!+*Q9%U?Do$~@1Pa1A)Vpv>(a)oCycJwC|JIzRynV5a_JyDG}#iB-aJC7a-SE;i<<^tZLlOPxWYE#Q_)YXPfP+Eee12Nb8Dt+aCfi*<S{jJr>P`t{=n
d%h6S?CrGB9-b^YFcjnq0GXnrehl9yK3Sap1OnL+$VZx9#Ajd7U|>-eEA9TkfEuGGBZmc{oCPCBR$Ez{^|#t_7-zccM;SIIF=;TVlZB~->qn|Tu+(_>4wsGy_4kb}uB>NEd1JGIXtIV^b;?*b@!tQeMX%M;3AkB^
PzfqpG2RC(x*&KHs1Ed%1KSL*>QkBavO1-E?@|9)xR;Xh`Bz_qfK`bXKb?NiuS>_tN&Oi+l5Z!nj#ZDVpv`XId-i3%pIYm5blNp%se)Ai5Xv_T!+5R`5REn}{<P_B&CIyKor0Ki_N{oI$5#N^!M8dD_!AWjl=tJ7
;mS{cf%ERZuD&^LaH__etBCx>h|E|ns`GF|4qhMr=&W{i)~(V?vxZG14P~|KSUSvRy>n7dz-DAORcxlLhf7n!@=VH{ftrKFbLd<cH{h5;H_)h<E_>)pe{_^Oug8%U4fq1XSTE@UsobV}MrMNG&=j97r)q&>x8BX%
h&^ff_X=;U^h?;5w8<X?ngAaA)#gTPa~y9G_k(B`0qoOL%AZ2JMQO2L4019&bGIksQ(sn64E%dRb8~f|s9~7|xGQYDZz_Pd9K>d$q}BvDH!tst-|5$|880%8ajN4Zhrd=})zpnDUcGIUMsXCaP>>m@t(Anfsk78-
_fhc}_R5J(x(_Y(F<fzRWj^z!nhf-PRniawr^wM5bK4p#1WuR$OwACsZONHGf2ROxW|#XxkhRgPgZRAuPo{*u@DV%<xp*RgsCrm14*ILP`?kw9=c&NLf@MV8RX`gnbJFsbBJJ2fQ}0@HtWZ)bNb>&3^}f{M5$k|$
gP?_kz?d^|U1}!8LyU@=QAe~T1E|WV?Z&HO2<Rokm8V8fKNGp(_Z3nsaz7=1Po@B&!tzx;0*Ud|>|3*sO{ya>wKA~dIp~}~<B;JfEn3;<tp$dbQX}4w4izC@8*G6ZjG(lKzC&@SmJ|A%Y4c^+l#cJgTzl$jbvTQ%
>CPF|9GVqn2aRQLYa)T7z{CcCLj)2&n^@wIY;mbt`YMq{ZOyzZ+WvRoODTmVXOoZ+ME7UgH5bau2ixNdnGO$|mFBai(VMc0?~1<fId!HuBP1VyAQLjMee{HO%VXvq#=UmVc&FzHgV^R=2053Hj>eAR*$Xi25>|z(
-TPi4a$yK)bUz5#N6PXj_>#Zq0kRol@}V*&IYo2a7@Zh@Y7>?dKS>z&jdURT4`TPai-XCp4Y{fxYnJ_l;iSIN|1wBj-OY1b!V_P+eJ4xPwin~I+8MYUZ<0oDin_nwR9my-^r);rR2KJZ{Y6@?H=tQa()S<g0#BN8
hN8zK=`2(gmg1?v={~u|SRwvVm98d}{EYJ&vrO+Hmu5R#O2#gHNUXSO9Kry<9w0Z*zqw!tpbWaW1(au(_Xw-cLe?%mFf*tXcUC2&!Isf;+#$T4&Z}++oDR+afUc0~l#?^x{?Gr5BZI2L%KWpoq(K)#g&`2&dgq83
mcr*=3)vynM#U$$6_HR@qFXaW!_gnolX^!j>_m5qU^|W@Ne9?%1x;^yI<x=PA>;SyJB8`iXF#7^mEya!wDH5G3-?M!vufjoU0ko$#BVRd1QOYty@YdKL<lXxuN}&2Mh+fy8+cc|bIeU0pr7E6AI|d>_o1sPc9o!N
pp+r<g(i}<OdB#H=y@$%H}75`T7W5Iz895_E6X}E5|`Xg(*y!y(Nyp1(DS-&H@3osESbETiW1pH=78yMXw#k%qeE(l`Mx$7P@F_6^?s<0vhrK6&$^0I!apV0b4K&S4lQ%5w|S+OLWsUBt7i<tSAd9!CM>rTNvm;|
{x$$ogDhc&>p?j~TiTyI_3OJp4kz`{zENI;p0n>+(Y^cFvLknl9tT&QemQNf!mY~_acK|ig`&geDy**{w%S|3;`Iw+B(w%`Y%b3^iW=uapIrjJ&=cOuA`_sOPHJoIgc_?Bw@8Nc%m6T_jl~;1Rr=L2%vA1Tkw;0H
O5FT=mU>a0X;9)Mp8fk7cTe8(hY#7T3|siy5P|KhHIRHnXqn=r!=O|{?yV*%Nz11g;le&vWg47G#iM-EBDUqo$~8fd$B8XzLJudNKk&CHA0H}e2M!zZ&^FNrpY!`cSH32n-$5?q_sU}_6rc!)!<G9~w5R~V{^S@U
`gm@!A5XDccJpu<JsTv+tlnt8nOqEL|2wEH-g1#0)U=yT>|#t-_PB>^Jqo#fYewlRW)tE!(L`>ay);o7subfUJQv<U)$1zn>eQhZ<lMCM%kYv8@I1bVTw^_6f5s0X`Z$8EMnxzDCwef!&V6f>WPb(P+Tb?7_aFDA
hW4|m1{|?NMy0XLx594k8PkHFTr2i<Pw0PIuyIAoTqr|CJXP7pk08?}W{FJGVGVP&qxu`fa$iSF0w;rLuZ(?s`<Fqpp+Klm;y!650ln-`*eEr;t{+^x%HA|j@v|BsP<g+FTkWrnUZe0uVwl%#(oz7s1~!D4g!eGE
YmL+6ynWBK`%9+3+uRAdn~3%#_b$fU$ruLjPvK1x+*_enQ!qar;`3~9+9&ocu(iCoG2agitI6{^0UK8pk5-s5%jAVDg2!8rN?PDgJc-$&(Q%LqQ-k%vnotIjQe1&JDD|SY67wUkFEO*M=MM(fV7k&A4G;HbO|J#r
BudU};Qn-WOY2XAndlJe;3{t!(|rvt2CsQR#8uWT!jDN7lO7930M+`G;5Cs4bB^UfkCJrLx-p{}-fpfd`B22Xi{|#!duRigd2LSyjy<@2kfV@-W^rT+xVT|~Z(JUb^_QwlYkXqhaw`w1d-#GSJHWUFlbe8UcyXxE
Om6k2)5uX(05AE;woBdB`gb39Lmzwk0n}h}gkbZzoJ3!3pq(9RV(c8d-81ppKT!QUb;<KIc8-@c!sSbH_wJ*{(<w|V;u{91$0ev|U_UckoSXh(yqOGkp|ROj;j~i=e}S=POyz%SwrPFLt7OO2SD)@0$@aTpSnuf(
8cTW9jhk*uOj_Q?3(>z1&7tuC!(^&j6z<Q>RI*n3g;6l7mD69z$Lv_NC0Z3Ldt$qK|4=}vNCfU3C0uWwt?5>0|A(=^LD<ijny_#B)V=Foq|M6d7EU7~wMv4DGYp=|`Zq-OoX~w!JuFNM)!qL}VMZ0rZ$iof+^(E`
3g6NE&2iWYWU=4oqao?}BN)eli0p{1PsWHZ8!l<(7%e6i&?Ys5(_!$Q!+MkywT%Ek_OPyvP6&F)b&8(G73!tlzs19t+d~DkDm3PGts!|ZdAnD`7|lgp5)k;Lmk0qclAMH_0IZO%z~>|{!p>AqoBq<-{?Z?Uj0CzL
%8Fgv)b%2;UVLPls~XnZv^AtB<Ss3!r4UeO>edZC_{_1CjgInQ$Ry552E+Q<D~zK@hv7;bU1`WxuSq$rba-eNj|<QY3bgn<q=(bu2hMj_7M{9dExn%T!(!wD#&M{C*^7{&LM-h?y0$iDO7`qpq5gS!ksToOw22el
a`>Er0x)Bp1dR32=_+FPrx6d5aYghN4lot-W5AOx^=c*rt^p_A2uhNcvR$?B^CkY|W_i_6y~zP1ub$83tgmPtC0f#K=)m#d0wfdawOlkl=x!!G3OqLZ9m8cEctz4fZPBBQXjTOE=BGGa@-I~%Loqq)!!{v+DA;MJ
hq&inocatDZBznFQ=mIkOQ!Tg5MkgMtp|QBy+C?PNHHEi-z;dMM@EGHFWCl<$B!J&7xMkRbZS8JU@hJGk?JPB?+7IVHoq26ak*`f_$xplKm9Pn34(8Sf?x1TS}l%*b`4??P(cs)vj_@}hi(!2PnYHm{1#~w9(J3<
%UELX=SJdeATsU89*S2%xL%L$t`3*oLSzcPNnuz^f76YLrMI3ALO{CeZhyE&pjtSEFLA!8jgAs<)f&ikgJ~uQ-NbgMVJ79~E}Nh=xzrsm)SUe9-|UjLY>ztn;If_uu0JTrb87+~g+bVVD;mTq`t5dLN8mDxBqYxS
KU!6;fDJu<W!<=P%HdEte-7*}hRozfMmunWoTaXA_5yJCAm`<#E+N=_OI&r`W%WPj%&1$aX3lA@mTIpyf_8}evMALR{L*Be%IJl`25Hj!?z52ul^f;GmDn_~ILW}d^w)VXx)}B@6T5NdR<%o7-LV-7T%-mh$-<Z9
T7#Ov#H~(}qEvjvM>RWnXjMtIT~hY~vK0?Qwg~ZK@k+I}6~wF@<K^@52??ub>huZSrZ*2Z`z+6=gv%k&-6W(2rgi@c@4A}7qzG&wcOX+kU*`So9b9IP)7mP?_dIY`D}#1UBEffZR~J8q;#W$l@9A-S^ddAS#4ivD
Q0XwxWSO{c4thS*^#oRaqxv7nw@hE>Hi&u|D{U*(Kr@fju+h=)<gnL4(xNYX5I=)bK7Krl98ds;InbbqJfbF`lHM(=&e8)pjurMz?i#&KX_0`ertqSI)-Q;t@=H;K+veX+qNV3Pv~ws<+iWw1QB?}IJZ8uM`rnsg
yoH5>9IuOyk=P${5-%NOZZ!kSA{i>hBpw&`vnozX?FttfYw@>}P3sM?N(j&Q7TT#Jau%^^S~W_6<%%>8I9>dwUVs4}rES2{81J->l4+5zaQ8Yy<9ujcChBm2?tSqSN0mL99MhXl!lJSi-fA|$1t~EX+HX9#$@=|}
@RcH_+yf-=9_L(om!xIY@(*j<@PNPiNGd|C8G59*3blf5=2XoV#4c?{=0D}2;_WqurGA`Qt9nN7hCGWHVtEMI5EL1WlXSjFz^+n_>AD^K@7X`%CW6e*`W%_iNkFj}{{Cj{l<q{1O&yZU)G0grlHEdjvWkANQi*Bp
)|6sFCZx(qaEN!T{doMgYKoFzw$(~+F@H))c5BD_P^LTCb>K?2?6Xj6X>nr|kbZC+WJQ_6Ulj~SXdPm*7wd&(f6OZw<+aqe?6i%y$12s3^K?OrsuCwFO$uHubBb|nlBF6QPG*QsqU=)vi$lm`Ets+3#wo*w6`*qK
YYi99jai>+3|94YD<N&(DTIcJTIZ@GjWw=#P@Q}|ZP&BTJ=2`o?u}(zUU9GDt?%-m73rYj)=q@cd4_30Qm4zteJFq+lMA6)bROTPKd;(}x)6B`uAWbg{OV9J_Jkm_V7G{9CfrB?Xi_0!(>U?Le}6k9O+0C6b!`9`
*K+oyfghT?297YP-F=Fq8AMt4wbl&~D&d*+p4Kr_YI<}>Kn4#ITuCgZFg$PW5*MXvt9MTX!}nK#Bk1ISS3Ni!_ky%Mkl0JJCW^8L>ypP!QzY{&CbY(~Og~G9Rc^P&?2JiG))Ox1;(d$#c=TfvCA<kUMNXB>0MxeT
2e0FWsye`-&ygoQTwr!q=wRak>}9=(If&l?DwpXRcd2_v(1`+jlpZ(shXI%k8-t?FxhwC2QHqGxyi$3Te_`AN91D5dWt26b@Mm-ipdUYR(Fm;`p18cJNh?QkD?8?4>$;{L&}Qw<srlY4N>mS1LN?%^JhGItrzugi
teHW$CAc0#W_COa??|znrSwriZlvelgmBoS28BK8o5x24Xw-m&?GWM*Q|RyrsK{HTX+_?%c#V{rEzYw1O=fwWS(USGz2^C6o3$X8$Zm_%p|pV34yh}7C8=}RKCAY0K@@>Pop`^X?vl)i5K&z)44#TR4k|VI^&{QT
plb213#^7n`>Pd<RJhm4)f>L1I8HCq%MJ`8;>69_IuNq@3ynEei?6P=Zq<#x2>s>!p_Rn_knVuUVRyc5%+!<<KugPg&H-$g57+sN-<-C?5-VbcmMapwFg&u9GXa@VyOy5)-{~p)lyf=k^Q8xR9@y|m`$_@*<2xE=
rxi2ZP0UDb3z=P`3H;m+SSFBVBOC#Bp~P41x8obAk@DdD*)BBXozH<fVu&%s<otq4iFhu|#Zz@jwT#!mei}j*SHVVTe?GzJLQpU`Cf22-oz1=EhH-aT2rQU+6G7l$%8#_8@%_PLEpq0`s6~`30x#7z%#zrT_<Ri0
Q_?0C?i=*(A7zUl*lAZS!^F$xNa=h9Llk?_<nV1_S%DQ|3iI#9!jyWw5|T=&FL`Pk`d7D}@g(BzCj4gOJSA*?BVBYx3=6uD8@<y*gnm30Wca<$$i@|UxAh1^C<)}<$0$}kQPlod($4pR@5d)ddeYg$DGj41f*L(P
t-i$MXYF)1mCj33#{9C%VhL8G(;DL7-PQhJGa(r=@PO1UGJ3`fzYm$BT&D`TIgV@6G@M0Mw?0!~z@T0XG)*-X1_4*3{Z>!S@VlGFxyRys=>MpSk<J;ldUdUy)p1A5_i}!NefjPAicI}hBmfo@Kmuq=(%U4@OBW7=
D@Y8FR^BBkz_`-83hMslWZ(?{ZP4)2f<Tromt;>8sR(b6^eIsu)Ga+bqLu0#r(@Foda&5*a>y>C=<aS)MUK*&b+ujTHpD5LE!k0)>T^|Ic!`u2xn53=kkXi-Fv0m+OX|m#16G8^)_VKc>hUo=*~YDf-DJ#czy|<a
m2VCWhT1r`tx$_$$G%@`DZoBC4&U-%=PV_U(L+pG(EGakcDJ%-C%wFu0AkVKAQz|~o(Y%Ok0LJa`Msq-X<b4wC{IoA&izY5%Eys*UHQoU$p7Hxj%w~?c?SYrUA4<TrSMWE6s&ScDimfXHh_KLT$qg<U1@YrVqE@F
Cb4yIyGIMx+C$o;ZB9>MW$>(JFj7z&axd|_pXsxmUYj3D6#Pe-6yVSDEL+aw8w{BC(&T3Dgl^z{%=96G{<3XkqXt&pA}>H<{{Mw+1-;=-(f?zF`(>dJO2W7~05}(PTDBebm<Zt6<7ji{di%$t0YwH5#Yc#1ACN6A
3Ue|5Vj)JG!pfkWo*zh))c4EA!;u4UWM>_x>2eMZiQingk}g(?0%jx}I8K=Rh1w6~DvRh7Pj3IXgu@t-Y8mj@1A=1f<i$!)l@^KBKe-O3-PCnfOgKD$j_WywmyCTQAftM+X#xQzVBge~!y~(~_E4_9eH(ZD_ATrs
C-;!y#*!7bB&c;x##VDIA>y8*$8WKYp0BH$w%Ho@qF$ps?dinzY093t@L$v9F$28n)K2i;mOCf11r<%ve|g87ian3(kE**Dtt-4M0#322jS{%7Gm-t$;qca<a*@ARoOqC|>T#w@ouEaz<3%R}Ip!@+`QIgDL~1gi
XWxF7I?Lp9)b0{E2h6!n@+6gp9ll;&Dv`r|zJrq4uvusiWaeu*kI!UrhHyx;1XGPsd5>DydY`1cBU(wZ8z(i5`)<3)@YI>ckmo`eE(V{+@wW*tR{xOL4E$*MdKEYG61sIjB&Z!a=u=2t2&!V^^i`3`Td2P;EA-n$
0a*n;u%^x>iN?9_5zzPjKC?&CF5^qP-9r5R?_kTn&{CsU8D%boMplTD#n>8w!2NfY&o7Lg9yhWsR$~<Rl`N{QMxmsX45iUOk<ofEqVlIZV?S4dRFN`>kPYkIm>ThiT{?CC6T9cAW<>y5-Zzw$Oz$zFQt@m>h*gzV
bC>PST7oY7en!UhVY(WAyIcb0NB_@>x=g?I7r=RPt6ZXtI}K>)in7QmWps4Pk|B&DYS1QRYM)~n`*aNzX18d{Tm@l1lgVm2k*ciRuSa1!m*|a#0}pT)_Qno6C_Ct6cJS0xLSA|-Cc6?y1-RD2AG<^xE|N>WJW-%3
lWt%z>{7sw-N^*<NS=!gLTA$uTBN?={4^*h8Au<_C7$j-Tm^MHmcr>6a!Ug0ql{>V4aGigR4&QkS8a4gsTT0~c?ZZ4-}{sHAj?yCS&t)ppsnCF#Cr1yJ{nN~o!2G9rk54m=#1+L)ZKhXjEk!PRr}m=^oNlA7Cihu
jkq<WF;#AZCVi+jc%op9Z=KoS6ck)B!%wF5NH2Bs^geRS-#DE?5e#rbxH8)Dcf?^|kT;+jz_+ulU6!8+F{h<C|H)w^YQ<(uYarzAws)kQ0`968K-(la6#?|y>h4uaNh!Q{!7mEDJEUD?SLI(^BX+mPfD;Wsk0IU5
xiM>sPe<axvocN%^Wv@g&`RC&DAq-@zhxWd<Z4^*pWf>S7VhRo8&AUI2(iKw7*+%M@lh-S@1oFUnu1=J^?lX71I?%6bVRGDtZCmF&4TWy><}C}JfAVAK6iF3)}9EI9s4(6dCgc9<*Uz+O$W)tJJB|YE1k;*fs|)&
%TMb}aW*|@Q}4V7gB*^G=Oq#>_K|c#Sy@5%^tHMYhW>JdHy?TFdcK+{^mGc?FMr}u!OTU-+qb(P?r6MsX0DwF6?hbO))2v?04EYtB~u{fIv50j)U3hA-*VQw87FvqWFbu9Q)K{1Fb~1NT~P`I+mi5vwzA1n3#jq{
hRD=rq4pyxK4grQrHeeKyhys`-AqfAGACDz743dW3OzG_y%70FET`AArG%4aUf20uM=!_nZBB1nC^nmp5SOL{SmYK5EM6;#ehB~ww(MvcoeMA`3d~N0lkdiz379ap!*K4ucX{COZ>;-3n;?Xz<jr(`k&3tcMH5}+
r#^JnoAy#yO4^leKVEWs4p)}>7oKWgbF9B~qr-AbK89WukLE@vCb!qxPJAFc$e5~7^0@#1_VBF=5KhwCRMSqAxW^k<72)k_-7lKQB)94%C4efBZKE6W%JwV3!(1FVubN^0THI#-G3F8_npTfjzpE+~GVu9QoWNjP
(JDCBl#C@1(oSONA}VgwV2<SonqcY0@FfIgk6nx=OvyBk(LtenI1<vZwh`T;zMW}3M2esz$Olfhk3Y!>$f@E?o;o{5Bv!+`keG~W-CkQKg${zCe<i9yNL<KbA~Fv+q*Qk-MlK)!0%ZMI&!WYFFsLTDNd;#Db)9C*
qS+U;-c?F|XVbE>IOg~pHtdsYt^r>bH>S7gvuH?PD2CURSW`Rpp&oR7&Dc%hv*_u5l1ypQNumZ)ifD}ivB*u<<XAyg(JIFi%fhZmi%9R@MWx0?dFQHok?NTskPSufx&u0R6{7WNtJ{~k4Plh{=-IYN#AB5vALxOF
ds^n$i<{lys&;!)PQrew(UpPINb<x<g%Yw~UVlUa!=R|{B(TtbK-TWALs7$=LozD#C0>vydQnIwq6=V>@5YpojFw)2em8~+X`|J-&os0Bk!2!9sqhXI)hjkXhblQ3jud_0AtcF?e~d`QO744(w7D0>xdF?4+fs6w
k{0pnKr7@0hJ!Kt=2X{QjachK2piR`sF6+%yGu;<KC5HrXfth73d0mN)YfM$Q}ru}3cDmBTd-EWYa!lsEcduSTBW8B5yd<j`4+zN5NY9G-S4qJeX;>&!t53?NTq;k4CTN`q%0LC<BsByIV1R>?Jz=X;-&Hrd<N5C
2yQ59lMA{(<X{;qrEAGK_L0ZivX~H}*aW>8_&=eFP|l9BJuJm?=U(cfEXkPgz@|9HMGL1N=J1Te6W-DkVFIBP9gKB&850AkK~hsxR%R-2H!B-PPD1)@jJj6BRgx$(>c0tLvDG0>e$>~Lbn+YeUYxzeX9c2lbLsW?
SqHmS^A+YOw#QuFJg=O%>Q)N4<E<IyYRN^p1d52Ekmp&-ViRS3!kpXO{KlWv9}&{1tfZMwhwd*dLL12y{)G~}b&G1G?G=I;DEByNwO*|b)mMyG6B6_&Ses>Li1fIdPaadP4G^zU-*qyZQ{NXC%W&WZ1F|<ErTB0O
HpD69*nF4n+owErqfOXi_9=JWwU6xl;<%>$rwu5D+%SL}fDWd4<x@t;=D%FhU69lZc-h+Hiyx+MC{S@dgjwTMkgtU#wxZRq!$)4tn&|+#3?wUClNytt>T%*9k~xW=@{NT%#-Y$4{B6DyfVwf)sP;Nik5!T{BU^1e
tf~a~(nUqwsU%hmUbIjQJi@|$K7v|kW6bDsVPc{N&$_omYF))^x*HCZMJKy;vw8#BzmyBdq?V`MR+FzAX)~}-oh`>M`d7_0cSS8b(T(p9!{%iE@B}yW%7g%5Qz&6G?wA6A=;BsDZjiz?s52pn!-V{`BO1#b8^X<R
!Ul$aZb2zzdFo1l`eqc7Esr}_eI8;<LneV<of1gplkgMU!0<Qdz_`57C6(oS01AeD2b9U3W6S?#!{`MULo~C~vI?wuv(h$+S7he60>>5F8t<I5BDtRwv;ox!Q;3BN`q0gMinFMy_m~oPH##nfkAtcrUIXF(EzV^M
$h{wYB{GAL(YAFPOyVVa@L$QEAqvM%y-X`cXviHB!z{Eih=D~vjaVT}?*eZt>xvlW#cO-LfcbzO53F=#tx$9t_w7~yergGOI^yqMS5bE1qC<urBzry&h3h7KRpov1f)*<5*1tIgE*_xqC7MEiy4T@`kQ)G>Y?In4
_L6%BoCSrnee_&#zpVZv6KLlE21$^h3z;wZv*>OVp%!Jnd)3~W82`ot5mF1Cuj@5Ja*;9MK2m#a)9DLaixH2Jx?Ng<kSybPj5wXU8{II-Rj%Ol$OrVf+7dvX#_-`!8F!^@X!)Xmz)KE7B&`Z}s%e>Q>z8I1ciazD
L3GEKiLci24+};-<XWk>Au#sl64#~yta|`7f%Nh|<!{M#Q0o_XVkX@$9on8F^aF>@H2pNfiJa{;MSU}4wO6dznR91O`NZl%-G7x1xy3tRm*6)KW;Na@kdqy7RDoLf_i(p1+$hiW>1o4=f#Jhw2M2^Pt~!<6-fu+8
O4X=DL0oA>kucE=TG!H$oh9<^Oj$I<r$jo7TfDfkZb%;aRGTc*I!Dka|DB-Y?KXoax3<|*SaDD$a*|bm$ehWOZxA?o9eb5(SU@g*J?CxfRKrqRbZ8gmdz`WxW1>nrx4q0BSw*%Z?@$3^Affac|K~2W`Oi`74?CI!
VOqL_5fN58ThOtjgku=Y-)D%$nF`uY>dpVD=F*{I)n(_ez+CmOt8GUXTfs$ylc3W@#S|+p9Ggv8KNZ}_#zcz!ODN5W;N)NEA7l~B@6$@H8$R$JZ{e_a0z&y1Ob2ULQQZb5g?8S&bv5n0-xYY!fS)id9H_J{29g4?
zl&NKX|AClDfHaW&7+aT^Ic54IJ993>swL;w802$GgT%EP4<~Hvf2xzUvnc0=oZ9Vk43#+J8P10p!-fKr3?fXDtpW`V-k&PXGpHG&+D3)uV7H5tr>N&^y3>WI{W65MnD*c?6&JxucNC6dj>Cps4q4XrY_ACOr`m-
#^99stzv@}a4LViH0LS|HCBi8?p>P9^N;#G+V49&c>(yexhW@?mDJ_ZImuC3tco%)(8~_#p<J*+hpaN)PF6_(e8v<2P#Wrcn<iMTw9U<b@>lY&WrElVpZ}Y+8wp$0(f~i0A@bxFKUGBU)b5>Y6N(V<JLG_ptrB3s
Yw|n_Ug-hQP@2YZ!v%z_%c9#T7Zr)5?c7-69TJT2u2lhFr;?G(OjfN4GEV%pyc`eW&*=mLG*+%l6!_0|r3L+GWKnvMA}nFEf2TyHi)Q!izwqVLe?N1$iE;xh*z5PnaCjor0Y8Y90~WEC(cMlO&y)mVpZHmspvW6(
a20tT`6`d1mpw||Qrhe({o@KHw?IiB5+q^k{+XExu%d*?^X^E0KU(FYDTD6L8BG3YP!;AYtIs_tj|MoE2g8ZSKD29-_4A?KeCGz8+m;K;u)x$31bjQA;a-GJ%$Wz>B`&wH_zN}a&kyZw_Dx&@C2r#w#QEgJY(p!f
0d9Qo$=pOygD>9!-@06dAgqj><6BtZKL8!g@U2Bn$BJ$cw5QopMc7wLhobaa%c>QOp1vjB`7bTXIr<3qomU`+8$ddEt`t<)`jn8_k7g^<ldI3CWsgR(C&x^0SHB4^faphtFJhW|Wm%&#6|U<SAsRC4M8dh{5}G4s
n|&ng1$H6Mm`1~sndYLQ`W_x#iM``E2VM6A9|s@5TfBJsDhRhS|ALK!ESJdOftgx;eKA9BlhmrY3Bj;hD>%%AmF0Dn6VW!$XVk2er{D9$%BLFd%?0`od?|Yu=}#vCNQ(`J^J1jZ?iF*cxJ7pmX>^~8pk5L*OT|8a
&r+Q@KuWWGp*D*(bG^;D1hA#dSgY<jZ_g9C27%>Kiu9`YmOrVbnx(K-O)C9IUIx-o&-33NBddEADeANcT|{bTuXM#cbqEC83f^mPM|5CjtLPmV#_3woX8Flq)z@6P=Gs<BJSfy8d2G&sFwj1F;SkHXMab`E`yw9y
3u~6_YFP%2NL^Gz&_cP;dL149fNYi)3V{8hQqBvjL<G1Xs$!SV{WC66+ELA$?sACmiu_N45;&u{Uldan7wKD<g7y0ck;c^*6h}6_4z-1%py{}L;}6Y&%_t`oXQ*KAG|QJhLO}1KWbB#LaI8PoCI3dhAjBdC*PGuM
8rC4(dvJ>b6~MUQe<<Q67Tc<*C<}3V;-^a#>c<Ay7lgXPo_gnyx`?HMwj*Q}`GvTMi;}$ZsrZUFKUkYLO@%EHj6Ea84h+c1xTf0Q1p?_8mUt~Nh^>o=^;8Gc&PU^;@t6U1IiN-!V7+IHhVhuN8U=VIYR`rNd2SC5
Nm3FqU|bRb9Y7V=RfY|AWk(exZkTT8+u!}zX`NI-WXaDCnb$Zzdc$S=DigQ%KKJ$<=lwcjD4iEGMluq7fPXEouIM<SQBIAIspBUg%0O%ET-mD6h88xP5T>WDP?pz8e^Et0C6P_V!RrrAy8`#C01ti;%P82$%}>xU
r#x#3g(C@{v2`ulFGa2JxmYTAG~LCKX)*ECt`>*yboVN4q|!!weY!5Y9~AR*2D&S3^pGfA*&_2^>|<034FNi1xKo(b058*aBK&vR@%y%`q^-;4RUipX^o9kX9Nw?>>>qb$6;OD(Nf$<xjv=#CG!f_}&}E!`d5*X*
uwkeenozpkYxP`TF9K=nn=QFc@=NG!xKJOpHH3$sm-7LrYTBO;8g*Y~#Qx}uj{x`xxD<`9_$`L_rj&o`aMKrWXs`+AP?5b|Qb;3Ijba-Wp??+^i2V>d*htU0|Cyh-K!UH-e~K#g#JV{t``9&@u1z&UDf9~qY-4Oa
=>vQed2ReXde)*N6{IsZSH?2Cq1)Kd@~m{iIw$_2HK@KuMI!~zIh`=&Tq<%hN^|ejI9Me~r8W_f6O668iRw-6=*@o+y(ivbJ(b*S`CPmoQBUP6UiQpW<a5h|Y*~N$fBINxN%;3agzL^PS4KQt<$Jm<*acUWaCJw#
h*ZtLii#MTowzmu+fcU@gITxJ!Unq^JLh)!wRYmI$pXmKD{GUCMK|l7&yH;$3w6VAI4AGy*IbhBy<}x7MT562B;b_;fkF8tL_{pas#WIanKSf+g(0;X*O%V?O;Qwk=b8o=d#ii~5zBc2DOeeE^xWynisTRl_Aur$
j^#G(P1QdeEtBuFE+80PF09E2LIEdF5tcJ!#_o3@LjtlM=#d0&byHY=v9WT^)UFvKM`!~HOPw<^GI@muVmf0onp~;yXzG@q0=E^FrXVftti7MI=gJ-Z%yu-(Ad=8h3d7<ud9y{(cRD5G#4*#h%IsK}D?1tBG5+7b
1nNG+;18@3z!OpGb%m3>krVy^9mHS7Za5P=QR$dLqp;uct$B?n9>zuSp#<5Kn#$Ak;k}F?Hm|{v9fJFn=-cUxikY_g!r0X$P+=12mk$T}Y&^nC)d)9CxS9#)PCE3NTP6wURy};Fa%!WnI|&x4i!6ROx%(v$gHG8v
QUhd!X_-Xze4oV9ja4r*ewII78_oa{(oo|Hk$nJ9uX>#kbtsuy#RS$UacsS2MvEM)gJJiR(5hS-6e~y&hQTosRA@QoV0ks9Yu%rr1jJc`bfESf<>WSq=XTn$snqg*z&&u5$T1i(kdVGclNYtz6dxf9a1(iNMvQZ+
!l;cK4qs}&KCPEw{-~pLSFnR6ff+d{R@tzDK4uUVd5m&;!7-^<;o;g}W!PsoMFq#FuPHKbxqhuhBb^_qGCuw+o(q!9kUf+zkxbk%NbFpOfd^lx)9Pi=xrZZVFIhV*G=Lmbyp1GzsG**{5$uFJ!)45V6YQzq2H4{;
8Y3&8s~-UmK02m!3H2|-(Smi>PfxFhP70bPc!m{{je{RSvL9WB#yU5>kGjV)AvJQ5Y0;sb-JB3JCRFB=%wIPkHu`giSKs?ETH?wv7aH@|xG@$f55;~9)-6X>3aT2BRj8LYDA66$6z@Rxg2M(?_&l54TCL7jb5J3v
y@}_Qa!u``x1_z2hbkke&~~FS<uIJ3S$C#3%9N+p6mt#cbm|rlSzbd2r6U^TmFsS_(Y(3<{>^qEg<{k6k#-t&JaRn&>XAd1+T0AOUBR17FtXN^#5W5QVNBnF;1<&$=AFEpKElog=O&vIRpM(33`@r6(C+k2;%Ve2
Al~1m>syh|ll)L^snPd|r^oAo%JBvPh53Ft0x}J0b6$Zqyn)E}T!Fyn!TZQ5TW{e|cD3S<KX<04|1xxZaWafDEM$R+e0|TQ1!YOD;{RliF*_H*Q_5{kkO;ZHGXuto{$?S9zRi#*7i;Nt3>e(uHYC7tKU#d<Jzn<m
Kn`H0&zg7Fo;mKaVE9Db5W#4c4ini!0DCL`>;QnVX($T-R(W5^c?j$J+;ma+`QcBJ7T8~M(HCT>F^j#6TLo}iuEJa*cX=bveQ;m2lVuTro`bTkZz7%<9p)I9l8)W~v$-qcPb;k+QsAq~U0^Z5gu`SI_F<*lqFT%3
>kIFQAFf7fGmz|$?1t5VtFnLDn^PGsb`&sga7$x{Cvk==5)-orIe>r$As^wbaHUl+dWL+^;ALzfOfGjmYU)6#j}XcDO=Z!mslo9nD~f_ZiC8^xpmSfIkk!9GyDZ}8;i-qQ$~P`&PeG5EI1ot|jc%mRlOqvc^V7Xy
EX${*3@rRBXKjQ@%rz(G2ut%Mli{0*Ea~K6o`y*v^WStu@_egP0Kz32zs;mAV!;S3bCle2t9vU3u;{wk`QZTustg3x#C%sb&OrithCgPL0dLTo39XE>U5dj#$A=AGk4eNe=5?>II^PpMtl4HkY2pYaL=C5p3kN*A
U}BsKEJ2x-PVsb%E2ER1M+jadK~iw{^jNy5)#TXJg%X{0K<`$_;rYD1!|1u5+QN4N-^&i1|44^ONNH9YF1>NPa5Q`VmsJG1f6tEv%Hu2#G4vcQ&|BDnFCmfe41<U3$_V<U3LT@EV{`$7edFB5d6r`Q5`&l&kWyO2
RBK@kXPk#_bfr_z*2F`1#*RuJMMVI>wcz7W{bbpLt-j;T%<-c#DM>71{>-*&D*+ZU0v+%VV4SrS-T`v4=z(I5n$30<P33`Hnhu`tJa8%YWx{_gz*jcm479nG5bTu39<=JiNZz8{M<;FIkQhC%c{YUS_G&eaejtw~
5O$F9puAbq^^|G*OoJMEA9A_OeJ6O{yE!||S=6Z=>r<nPmq^_g_!-#$<j#G%Jt#5qd1*T?1B{ddDriFOn49ZU-o!r3Dm9xjG8mJ79Hx$yYuJUx`uN6JnhRUJTQ=>X9d&)C)x>ih&=dQFzLb2YhdJmeAL&Xy%F@_k
^%moJ)bQ<Oj%ad;5jG^sewNrvMHBZ^flsWHY+W<|HkN6gs*&-{4(00G@I4<ee?<WCjtD>2_Xkdp<?L#b{Mti^X0DiY&Z0S5>0D>%-VRp8l`eM6*CLz_tC%||#nnH`G;f?<h0*yCi$h529A&Yoa)Q+WHNHpcA)8={
C;`=JBwsGwq(>tTF-W(KNUrBw+(>=jvTo|jc1{C%s*@RJE&vAR&5qA%LZ)a9`kU$jlaD+0{d$xl_8w_E(3va8>|P^VqbUS5QOCZXjS4K+rpWXVsbLqK0p?@$wCJRhp3JTz6NCvvE)5d2fBu&nbj^Usqm(~!U`l2K
v%rXuK91UXNogtGCk?~sY?nHRh_v9d5?siS5h5rrKAl+=!!>A=wf~%72S6^}pz{R>zvnZ5U!LFNZWM%ze*LGHTo46Qn^@_n`ZJfRm@h%g9c<(EhurL~r=A|#mF(Q_)sXJK`jHYFrKamX3v@21kjcV{h7tnY&QU?m
yyH+!(Zb{BMQRLK7rz#NG-7ffD>pM8rjtDk7pBcIZSp}J)?pvMn1!2t&`sH+b=vMKm2`NQ;eF9P%!4pTT=tr>d;7`q{D}JP^xJr6y~&uJRpuHIr8JQ*=V8y<HvUtwWr*|M+26=1<zNuXSqPYSnb_J$n^g8|-Il%J
YrA>Ls29hkf@8X-(iBWvIp>>jId>*kjS26t4&<@gJPJbKuO6rQMJqd@*eVfZ{8V}4@-j>Rv!`}&<%r4X7F4eP8G#+r12(R|7i_}1Of3!-%Bzju-1wnQ3gGsh81>ciI4E2EhjEH3oc&Lu>REL_!;aIc!@fWeLD@=Z
rPT8x$JVc_YDsc0MJf_#p;o;}fL6*s^yUp@f9D8mek^k<LQ2)e@snOv%EbjZI7+LbG95m<O%m+D8&5NZhEVJ6ZpqkAt$IJNTVyx9SQxm2Q=|teoc!rsJj$y<?iAGEED*HxYFTyTH&xTJ!gf!7$hLqHS!DvJ6+(}c
r#RbReBE>_hzvWgV!X!zfd(Yi*oTri<?n)y!CSNef3K%3GWZ$Yc=XwO9Lg#bIt$la_PUDVtIhU6LLpIDUhx%P$)kEg&;<vzu|tNOwv<P})^t7dEv$oGz9)oiz9N){_ZBBK%fZCaqQNA0A&#FZbzrVinW?#Jc)Sq?
&Z?OSN{_yBXZb39(aWWjuzy@RxL!kf%gA`9#NI??sS}qwrIcqSf1YI+r?$l|3B^R9Zq-LGJd%Z;Z-FMo{tURIsi&OAu<x$q*nkPV&VQY2pJY&8Cs1yzWaC?$6~?cb+tW3NuvS!M*Q6tk0xuwHV(pKbq>x$Yod_P~
ffeRyVyHvt9@CtS;ie>Zc>)?maJ}%C_R<f^VcV@#AJzpaC+)_|L@y8ZDqY8$!wubFmlovF7`{=KG7^#Z7thy=^%KqT$PvbP2-!ssR8-|J#fjc!s$tuj>(NjQq(ZgPKE%UY%5IQvyF*$QHtd^Fq~Hon$ez=4{kl{;
JLnbmu6?!#-;*{UE?55*^T#|k)C2j=HvN2#(kMdh`|$a^5^ur%1U%QFbnsuy-;>={UtoY~kU*TAA__2`pFY@P!#im$k_Lz<UmIcg+6=YbQ|ay91`U0+Q3@q5HQBAFPt1!M^sPag0~3D=LIeh^PMS`FY@MtOu(R|Z
LoCMxt=K5D=v-^u#Rmpj#^Of%W0SS+Vn)xNs+6$iQfOPOb3aYjoavvyaE)$~SH=p9Nnx~$vr@O|5z-Y_vRZ@<G;xR<kJMl!sa;=lorOLf24n=?b;?({CQ1}yS+JJT=5V)%UNY<U-t#)5QM^6*!2FMh=wkJPATWjb
*sFCTe}f=8T8q_Gy(@8Cs;RyU((!YE!^q*tzQ4k@A!idtOWv^su0RFywHM5nd*0BVO+Vu8IfGoY+?2Kl5M7jQ67u<CFi2}jjhw9O$r?&{!_|QE`EZ}$3AtVNy<7U8r%S@2L^=J5q6jXLn8W6yh~%O9*@N+OrjGpf
iZlbR$ouxM^5>SVN1WVYRy6QOPeG%hY^X_V0}7~UG|tcA5<MGH6}~!6+hLP!Lgir5b_QNM;tMg@!n%KhJht~@Z;`Xc3D{*d7D>%)V}7~WeySeVTeR)#dkLkFTINpa@UZe6aWL4B>NT?`()&+IDU*Pr%0EGCa!HXg
2-cD1FBMOwC6vVgr6Y!ci;j+qIr=j5fL~r~cdZh@{$Kat836qQj>e*k>u_H+D`yp}z50iSn;Lf7&d18te}X3l3ctB<9emk@D5`KM7pa7XlQ|JDk7aK&@`dz7sB8MuwV1VjR=XuTL!s3W)nu^ZBAsYjyCEfMZ3{Mk
^$gu95RU`$@Iqa2nzY4)Dy!B}f|R!X*0)vp+-xm3V3M`P%r<x_aQA8D;f&jGQ*o{uxRRbfa&_=jcRY4ddEaw1q4=LhE?ns+;ubRM{~8W^SiSfZCzQd+NOy(=yUT8cUiVYAG>di<xp!abxanD{$pMO4wwGU=#{-?p
!I#z&6lrhB3g7#+poXhT_BzIekjPrtXK#${<?z-F6|%oWS0St+$Iakn1`?S^glpw4x&%>m%?B$Mj>vUThY1K>95=pA5n7=33b?KBAT#a8Y3Md6zw>Ur@=L>O-w;<xcPvzNHCSd_pvR*LbsYQ|7GJf(&Jrjm4;-hV
@!Wa8i?FT**?%e>eQvOw8lms$`gjEw59pQ7rcezdyX-O9K^i9kL!+B2u(SAdu`UZpL5G-;4>7=%xtXV=_r7n6YJC+~;`y({*czdnFv)&&%3JC_T~%r_p=ugs(HCE(piZu2%F}~?-qNe2nLWm<OE9FbAM4Eq(}d2{
$`Mxy&$E-sT}HQ11{@50a48YbSKny@Occ)A$sGIbMzf%<7XoQImN}S0yp^I%xmyXo%i%w5O?9iBS&l?r-kU6Qbx?TEEbY!!PBtl$=}>nIBC5P*Rt=R9O})pag#=I9G1MH$&oS^c=-P}6s<ZCPbwMY_lck1Buob<l
iw~+FX!JbL@;&M$Y>+&|ER2E~FIHtV>|jC$PL9(7EXbAEfWC!gw3MpBQ?igt#J>akwG!|O05)*w1{JkwDs&<EH#B&0M@^^a&o_!Rh=9Q;_H6aj!0HL{-{{%9FI*wwkUzicxh}FM0&+wXmc&jK>ozP=1-)z1CEUlG
44|Vr{h%)Ps?+QqB1ENqIqpRU-Lsv5!OfbUS>%r&-YXeti~MpWd(C651nUoSn0mVVC(SZgY5QI&&WlxSwNB$%y!kZ^9j78`FJ)~yf&%G@;0v@$6~^6yTCDnbu9Z;w`!EQ%3ALWSDguXtt>GeUIHpt8z0l$uV6kvI
34qvwjCr9s7l+uzEjrcO1FmCz$Ta<7U;5HSVV44}S8gJk!1^e##iT{`NdxXYSBlWKq1ensvuX1%0vij%)UsT(^9YuUg`Bb95{HCppUebYS5bK{=mp9$q?$aEZ|co)Gdly9>3Caj2PM>|+)$mb(`*o}0jm65Bushh
g0Ti?v?h?&9dT(r&yxljeI;3QS8CK+qCe7qIe_pD3d>rUd{&GReEidv2HZ$UrZS(=sq0ks=u^WvMWi&rB_LI~7t6~s-W)}0lJXcy64O7x_l(jdp=Und00CrnK$q))1v0O(^rvb9S==!rupgjXP%uJDCHOxW8d%G4
hE_|P$BQ#we&%~&=)twiS;f*aV4#yAMIrj=LkoG9C2MWcEmCgr;Xr!?_d^I}L!5|X-#dP?4?yr37O?Owzs>%aO{W9y536(~;l^Vx^?L^xL&G9udxJXGcHH@?C7Hjg60z9p;$|I1`3u48mS?RJG^I*f+Frr~)x1fU
gruM-xM87^qsaEc_l97_p7ts6$!ZY>3r6LZebD+MKEvLA2^dKe#dPegto7g72(X;a@~6w)m}rxA;Ee#5qY!egYdyPb1LjvCq?4iv+3r~OqH>RH>q@1OryZyYTL*l!nL>nE)fpv_hhs@X`tQ;Zp_D>Wa=B%Bo!{mu
@uj9XH=Hy{K(_&&vtlRr&>EhD;cIR9>W$XtzlX<Wd8D}ez#4*oTJXkP=b=H8>uOpBq8Os7>nas6@9@fO`7q>0q*_+QpMj{m^Odnxg3qBZ+A#-$T&nicWJ~<8H01eYA$BX|4C<{hI|I1|0rRU`HT2cd)wz0ku|&R)
vktpf*~Eb)12$vL&ja);;K~E?PSNzhKGXfK68=~du_>-n5D7~vK>}O7x~v7dSmYzfMlgtq!taM0!+-o&333T5(Qf}$fgIlWwQ0J|i-d#sDDIwjudy3Bx8@4{%r#y4j9nYX5Y}zFo3^^QHl34cw@F6$F#x!bsK1sh
4K*~APFN$9>cT$YM5l9n4s{`(ifJ3^Lqr^a$6ZZp^Z~_^F@r@0hJ8~aw3iX4N(Q|A9z1m4BTPCW0Zw?;Y|8kiJM$DK>ZX%2S-(ogcPzgn`II;Wl$A^t8r0Ao4@n6Y%H@Efbs*CH&yAln<QTiY&F;TII%Z+r%e#QW
e)rl@ddv?b<mY_!lE_pka<K26JAf$m`6P5Y?^OH}5>Nc^;4><EjJg!Mw7EXerNeO7C$}iOru9mDfCYLSK*bAzVoQs{M%_QTX#o2XUI#GfSn^ffS+q@}M>*~c3t6YLCXIy@zHZLoV^k<jvOtt@M!zRTpxwvw0gKk)
2A|&5DJbrzeF=>iD>?+gLsw?^D$rH9mE}zuV{gMNO)9GFO7KR%>rXv|qm)F0ctY1Zre4cU=L67z{BHrwN8@4$E!(wZLRilNNJeSPwh!vueVw)V7Arb6KWxbCveK~|2S3>B@^BR#ex%QNkDHt#>6vU(SB^W=iLkKX
XS#YFx3p4-*AK8GRkIZS`<*VkS_juktPqUu&OLYDVS2*~SuNxDsO6aW0g6||FxLIFQ7vn;nA~YrBp`wXwIDZ8tU^F~82``09BZ<`Plu+MWQm@11-#<sK_|HQ!t(Pc{|Svzq_fhJ{;o|9KL}h`h!Fw31oD)ox1v1y
7w~FL+yT_&c<FLQ)Cq&Ynxe~ot6;v3t^l-_)NJ6AkRN7M5!oZ^lzBk7hesHPZvJIO_B_$fUs4c06>!0uXyAul=*s5(+4n^D+==p+)Kza$f*3VMkxwSJFFnnTgq$SY>ff`n?oE0CHNyO+p(DY>X1aOt3J-0kq!V$e
KA?j@SJt#>S(vbgD$_B6O|*(=0#QC7;<AW2QHgke>lU?JU{QV0yyAQ6=cy@0mmYP<KuVk}%+Wxn+hq|-$V<luCqQ5H9gq$!iDGzAk#q{isRZk5az=BTWXeC8zqndF5bV<<t{((}ZT-0Xp{njG-`1?+a#WaLpN^oz
XyuqX#%OjeMwqr==h+UiT%01AII5pkESq<o8nCwAF<^y2Q8sz_k;blyjZRU}uB`Kmqq$N3D*Y!kmT;?gk2L4>9)pn4r$+EP9z=BuNamIUw`@>|o-o?dD|QUbw2rd_rH_SqTPO<NfC9;*(qZ1*EjG#-)1O{LfLNeE
jSwf0_+NxQ>Jn_Bk(T|X>IZp}d_w889(F)H2gFuM0MKD=HQLhoGQ0K|Q<J7aoz54R?UNjJ|Fhfqhi&dkgdQ&jKxB1%LjBJ}A*5-5QSK#B8_?M9t0S=Y82z3>>jfVtk!eKCMew={Ocg8jA7L@T_iAi>ECftNuiKLa
tdACWI(w(bYg|v;vi_F)9J)Yvea+y`*T$jd70~v&L=ncF92#=!SjnO=iw4}2tL3Y+DY$xMQWi>gP~r4Qn(pSk3OK3_XBX+Qw}_~qRi%8O2RtOasL2%B8Gn7F`PZbI5ob2mK!*UB<EY=dzh-QPbAMF*_siPN3hEN>
Fv&b7oCNXt$|Hq4!kM5EAZDII?;(O}|G^-nX&UO*<ATGF2SuFX;?&VqV?NnrKnNzA%iXQq7nFG-sB9nt>-2CGF7K%wa0${`5jfPzg3dp{J;d!@t}8Lh*nKZ6OzSk74bIWj7sjR(ek*~c$cdLflCyKGZx{$o{e=lH
B2`KQFFM&Fw*s2@wjnucFkonB>5TpHp+9YHt9$QjRv}dpsOdXk)=I@m6)hTMS|S^X3=|o&PL}EW(<g35t}>T)_BNuy5TT{ixX@Bz0<_c3d$fpabE-;WLGXB^avIlRwbVhl%l_X*EYRJ=R~@V3$6*z>{>1dFN!!{{
tC0JXCCAdN6OZj~(7Q~mc=vms>2iTl#9$SzOD!mAQrWY4q)rp-K7oduzFac1?o>XUNCTGf)C`9P%k{#d>C__}9HFvsNT3UltVftQD{h%TSSKaaO<F61<*FK;_uZ*`X{G4fp5Qm7g%#v_n;8)f7hmeHnOO~@R5XVv
bt&dD{B`ZWq-1l`(eft8eLpP>n4=d)6o6WV^*9DPe6NT{=jen8jbZ~s|1huH)?!oo-hN@^M2|DY5{(gGhO=g|?Hs>*?(;!~eZWIXe@?VBhV~r-<Q4-ME0N_nFYojb%|VQGlU$Wz-HC-7C@qwPV3$tQDR{X$u@m#`
zxSvsVn#m9l#gvq(Mln6Lv~3`)%L`dK$J9&<NYmtzs!4b!o&X6=$_gM&OC<8OD~F@3GPwzkh*AtL1%R<r^RD>oAuj3tR)3ds?_nV`?QMaz7J@OZYdh$%SsMm0V2q&0OD9%fUZU4aIzx$<Gw%FIxAS<x=PS7x5c^y
BNjVg6_e>$v690{tUve6)h^hcD06DQsGPHA!X3U*O;av_OPH_3`<NJxDd$+apxPec_046@dZ5X{EFQc;FR38*oo*^M5G=JJ+)SaBrQ;~$fv^)jLT`58$|OiUYCT%boc8^at{%=VDU$v9*w2%;8w7Bo4ALS~Jxswi
z#llFNk;3lE+oV}6i80EU&Lgrw0&AUYpR0yCk5;t)=jF=C;Y)}ft3dd>emks#=@v2PrD0CO~lhhgKYOl!3W@zJlOAwGyQgQ!yoCoCep<cv*Cg|OU<R+P~61OMI<3r*)?-Na-J`*u=?PqVgrHU_dk_m#u|)OVN(Cv
FTwbbxG4@);&vKEm+(#x`{gMTWf^6269;0rHdLgPSN1OLHDfiXw=u7$31lV4lJ7~zwdG#Iy3QfOexY=sRL7$acjv1_>o_G$ymGaRh_6L<%F2b0Cvq+%^B+jGM@HTlT)7)5JH5VZV)HVpT_S2f{Py@D>0!A!yA)&S
g-#v*)__FBy|ssaR$`Vn1afjl4~3bZK*N8w*=<7eEC-v-qFx1N7!x(m55QlMG-K9|_!SkX$bq3D#!QSa0couDB0L;<^~tpOjW-Cu0K2Oi9ROu^)D%7KE}4qj5{YHKw4wFD&=lCKeZxufhU$Qkey7>E%J14WrP;W5
#k4`H{Q;$MSyZx{WDJc^x72(D%>Y}RaZfQL>NeSkqc&m*J1t;;{bSJrwb{91i=Y%$)j4{Tw(~?J^!aQ=O>4qA-@=yCi#TRhpGc9lpZYlsO-it+DCLiX6Nwuu<uP%E8nFFN_6O@xX>%7>gG9?;`fVtC(NfODMF*id
n`t3B!u-Cty^t$d<L{`IS7~yENW-yMEcZ&k-*Jn;ybpSTA&UejvrpEH(c(wzU1hRH@}!~fIJg?LSy6f#(6>@DHER{A#>5PJo<A4!hj89(Z$A3h)m&&R6K#FT0iK$KDO$WeTdwm*42c4(2@v`8i^vSk<kzEY6VxJS
n^)2;Ah|N?y(G9rT|iZ{Os5*!jIRe;=p?w68P82F>?Hb09!tnMOb>K*MvSG+RHu&MufMIJgF^Yqfgb@BB4Er0N>T)%5jygZ#w^g@{Jgc6EB^aK^vna$WmMwwXKHh0mjn3}nZH-OFfB)!x_(R<VE{FglHK>Y53B);
&xer*#C`@$D}9<5g6m}Y1<|6^VJ<e$>@8#N&@{fJAZD*mP)3plR8qI}-nkY0f(^8-mmNq9hZeF$&y(0@-awg~u3LaAsIn+VSqH&kWYh=ysZfZU=eL?|r#Cvxbaf9zIAQDIf`spm@MjsnmhT5tGr2!xrFyV4d_M|C
R*=%{e27V(!@oy=aCBDe-rWTszzvJt<7T|@TlQ7>lfdgnM)gX$P>dedX<Z-y*IrE`LZsQPN#QTSAugjTR8e2w6u<HR9V?B<X}~3rL}5e^S#srNR<K9sh`7eQ9U6Ni7>&Sq82I_`_4X)fwnCRqdRotBzQ6;)qcXE2
Bl8DKTZdh>UAsmmTW>Z5L$9Dp*y0+`e{g)ovS346oucBU1x7(Wd_@sfNW$Jb=0gt40~B|OVpYejE#FGCBEZQ~2tW=QjFQX!!+NCqudYfdj_wt4>Rao0h;)`<<CV$Zz9}^80KAbdyd)Eq7;GkwsYc*t-j7VtkO58O
Fh6h;K{n9wON%#<cYhgaX{Z)znp)Vmfo8jL&aURB^_TA|ddas5(^#zJ{#hG7j$%)CNnxO;W?e-+risoQ9b1S44tq`ZOPyNFg%mHFr_QyZTwKp*3|FyWU#<>D;YH1s^0!TGGBCB9X{L%s0^6Gdd^~e>;n8GedK$XH
$sW$=3fiex`1!*7S#71t{ut%p={u#$kC(coR*Nhccy@by+tiZ;#8l`f^PYlp^a4bEr_u_3_)QmrBjI?6Vq6tFkUMShCSj38VQU*h`m`QfPe+rAE=q%RhN2f>fGIAKZE@@wym?uanXdg`bP^@i+aV<MsQHBeq&dnx
IQ|Aflq}OWu}7dm>Ju?0U5rlLOH%01h4`r?7(CsMHuyz5;MIm8*4U6TO98}N`>k!gUl&=(0aL_LKuRsF%Y|qag=Dj>(au8~a-^)YzjnQZ5Pgxa*pK`*M!WZD{PSp>F-_G$Ww<}9Kmq#C?aL=-(N<4ycqi$Mu+yv~
Xl5;1qHRbTTAFam40dLWI!w8Xk6cqcTgjTzkoi;Q@1%_5_Vbh%vgLRPWX%QJ32b0RocP*ij<Vg<HpZ_X?`_497`!H{JANYqOGe0c5Rb%snK}Ue&Whq4(hXFT?;a>PR>`ZWzzFskM<DF%@PB2LCYJT7ra6pC@2*JE
;h`W!frR!5$wXCD;9;x|47~@-4K9K5pmcV<D+R8Qltf#qnG47zIHB`HKyA>C%I}5m*_WAIh)c+S|Hpbu3m((XXTCc!{)5}@iE_uZ_Ht;qS8`KkYd|?U?0>-N{=<;%J|eU2^|9BO^g<`OGmm0yfE3laab!s(iJbZo
Xdq;VXwz{)7zZY?mbhH6%?R<>Df{ai|G2gE@C;q%wDBg>nw|JMNbmf<6v_;wq^beDcdd8Yu3_ym11YD<dnkf=+Zetdt%^W8R(<lGfAT0I<|2%L9ydce$<*sOrF#C(&)P|p-}#VYeRJAahiWWWmaIp3S*I7XBzEv3
B6ycXNi!$c`gX=amvFv=S;gvnVWSvqln%-enKee4KZ%;iNC2mkXA`nt_~|>FiV$2vYkkax_&uRupi^q$!4PT7OD)VD3#=^_B))-6jx?fVcZ`Pa?e&Cau*tg5bZ~;Y_l&GGe*K3xf#qs!dY=uJ_}|3-6ouwP6sl|}
qT-TxSlBDIC-y-wmc$pRjU5WjAPUvwRYuC_6AZvvNiP+Cgyju8$_=1&RBZ!s%k~NJSz$=KPo4J<o-^WpJoi}b7v?8z5!lW3V%U-6cSHTE|E2OOC%;|TyvEY{$gfs!xypD~#xuapiI3s_mB;5_n1kV?q94O!QZq-L
BF3Rh5k4J--t$JBQi?P}DEjxtbWFfazh^ddB_1+dnj-Gh6RmL!=P}4tY@f6>RHQ7<YqgJ=6c?Gbi3DWGqubrPj2@6YZ>OJTOd;7I2~f|#i45HyprO)+)_^_Cm;g2|#JKBAwosQf24SBs%+=t2{M}v~<EB_gPBE=q
m!glq-sE$T5HX>iUKN-)NCn>+Zl{ACiNMH5U<JKj@D;Z+aSWdg6Blqw{rt3juwZQ}^JUyg89s3?#o6$?yS^c1%2W=_^Ru=vXA<6K(4b-P$=wNhO0S<!caOUV6Ri;yp#{>vkVcLq?FOb#YhKln%J_bSD7PMq_oSf|
<QN}l+UgpcPf<e?0l=XuIO0Ly>xk*O_xI{ru8f+A>tYDb#v(FHR}9@RR~<X3+fPwnkM6m)`1{lkZz)A)YJx^VjE;@r`Aw=NbjrvWe;deIS4d?vH*4qJIqEVQkymR13R{gwH~%Z!v;Q1Zc%p9xt_t8_^t)v)W(NzC
)=LV;-{D0+NdOO(MXo9nGb-b20i?o<{zej{2#93_>`uuQTUHiZ<94ikMd6L>DomPbu&t7=(QLg0F~vII*^oghl`*VnKH;YDDYPN|Obd?puB{=!3Dc~SBG*PJp(}q4gfn|EinL~S8*9Vi?9#|FPK>VyX9I|=Ow>g<
w!E}n<W@(g?Q!dIqi+aV1D}3Xs+&D|jUNxVP4WlOw}mJ>q1=8{dy33&))cy%3DjuK1S{C$Q=zy}7)omYH|ntxmmOcOsqo>n{d%{M$#+WXf*~#L;d}oN>|o`AS93v!ycA-ZLl^B0VMxcpNyKFjdWSihHr@SF*If7{
pAK>yqX8h#Kp%?s8RF{!gv!c1Bf&0=wz3>3Z4HVX+lw&#*YjZ5UPZOPqm66Oq*7ig_#7i)u9c939J+KM9sHo#F2g;nINxD@xsv7uQWYRA8TbN_7%Q2NDtoTnIY|$+M>u0PJnmI4PO=Q7dr(vOC55Zyf2T!rDjRtm
Aw-0N`4!<SiKZ#(Ir|3rd-%v_V=I<CsI~}cO|nbV<GnP6i3$41KD{FdMg}Ss^_n~caXgkZ#d8Vr?2*r>m-jr<3@@OVea9yIbh5g~d$=}~XzS<NJz!ouix-l=7J7-dyH^zG9>K;x{X?=*xx^|yPo=GP8K7DNe~ZOq
vO$DvEBLT&7i-&VPqmYM1mjcM!X0C!Ex<SEXGWRLXQObFih0MkPDP^59QN=Uq*IATErvps+B*RopaLumgNGaL^TQr&gywTG;>{k;rT6Y%@>GRR)`;eI{ZhcXfQ8QiF6W>{DS{V{?-Ik4#GA;n`JXlUEXGMw)+)(L
PgKV?jX?#t-uUsh&?c{j()5|O#~9|$`Q2M>8}pLKbOpI~;pK!^R!9<qygz)zU?u|(g%^zAiZTjY<ypySWdE@8-@K=G$=?Sywc!|)?3BKiN{{z329Jws<@10D=2dQArQ7RHHphcX6BJNPfFv>DPy=AVCl4~AG4->o
aPZ7EAw^dX%CuUrnDFq&c}z<576M!KkmW!8GOM9s8+G{4$w>D{I6x0r7McoAPm>N5dGYOvx<@M%rVOn-%Av(O(l>5!9oWxE#2~FiLrW=a9kd#YV?j^OmU9$pqtJuyVEs<pSx<iO&DP`&nV}`BV~qoLVqhhHpnYS?
Tp?gLZJ%B=l7ivUbh*N^oR3#(B@Qqx8$l8?CR)%7F-Ii&&Grym0$Ityi-kea>{wDD%;0?sj$g89hgQ~2b~ftO=_QKwpuX>d<>sELJ$Fhd0Yfw-7XSEs2Nu#;!BwC3-bSn*Jf7;eJvnCR`PP*k)3i#dXdMO<b$$r{
#U|KyfkIH(M%zDG1UEGf$HPi+xn+{*&VK_Trg@z4rVLzo7%1S!37JrS<^oh(C#cD0C*;j6HfP&3ip`+T|2z}E{|n$okiEV2@LqZ8aw7<vE}lyH*<(G93Bw*1%Qg2%B`jnlT%8DfiBUDk58f*D`d$Kg)yi4{nfdaC
jH-PiQ}quhgLSfVG##IU^3<@6KqWdk^;LLds<}P=HP&5$k5S2Ru$PciAzy4$wW!IxTbblo`1uZUc(4iI{h`kGM7!Gz73azJ8}RRksK;c=G#G>xA#iT#Wd3;SJ-8Ee@RV;9m4`gfTmWZ$Hi1cs;m_7A$$p|6s+mxS
BYI*o#RU=NHh1sk>;7U9CzYd|i2OO@f@_~a?r*T(cKOzY#rH>SoclRkT32YUT9v8+<g<L0J76_(G}PtcWQYOp2=TtsHUH}H+473CqLr$D!ttS_Wpmg-sqV&|c$2FBpu-(lpm5N!gq++4l~H0jIDS+EHFDd4%GnK`
>?lK$OmnAuw;SYwZ$6%U1_A^2gE%4-A_PUaH~zbt_9xJsfnxcD)D2D3IW6xo#Vmoup=2dJNL;ZQb!-J>wPxL7riU=R1i(9|r1o@6_B)?cV6UVVQMHQ@4j8_k#*WJD4J-trWm%2a5B5bHYRYRX)ImFqONMpUB#le|
!KIX|n~gM!ICO6gUDwlp*dLP$HmnFdz!hC|o14+OoJEx#U9fgU7xmZccy#;`v%(ml0%m?qAdQvT1U8fDKHMo(t~=dN^!Jyzwcg0v#_Z$oR$DzPkKm)D$F{ZJ0qGAU!9q;F;@>Rf8y0A+H$Qtf1dsSg|Hj?gl`Ra3
bzYsI7hc4nEq=B+8AQy2p5^irV{v)hWCAm$-h=aIdYR<bJQ>7nlbjR7x0Wmb(9`^-u^UIF00FG91fi)CwA<)rvBYQl0ssI200dcD
"""

chunks = list(certificates())
if len(chunks) != 57 or {i for i,x in enumerate(chunks) if x} != {
    2,3,9,10,27,*range(12,21),*range(23,26),*range(32,57)}:
  raise ArithmeticError("missing numerical records")

def diameter_nine():
  """Exclude height <= 4 or undirected diameter <= 8, for any number of labels."""
  from functools import cache
  from math import isqrt

  U = 15*2**18

  def ceildiv(a, b):
    return-((-a)//b)

  def check(ok):
    if not ok:
      raise ArithmeticError("diameter bound failed")

  def upper4(r, f):
    """Upper bound for r T_4(f/r)."""
    check(r >= abs(f))
    return ceildiv(3*r+f+2*(isqrt(2*r*(r+f))+1),8)

  def upper3(r, f):
    a,b = 4096,8192
    while a < b:
      y = (a+b)//2
      if y*(4*y*y-3*8192**2)*r >= f*8192**3:
        b = y
      else:
        a = y+1
    return ceildiv(b**3*r,8192**3)

  @cache
  def upper(k, c):
    """Upper bound for U T_k(c/U), using Chebyshev polynomials."""
    check(abs(c) <= U)
    start = {5:809017,6:866026,7:900969,8:923880}
    a,b = ceildiv(start[k]*U,10**6),U
    while a < b:
      y = (a+b)//2
      x,w = 1,y
      for _ in range(1, k):
        x,w = w,2*y*w-x*U**2
      if w >= c*U**(k-1):
        b = y
      else:
        a = y+1
    return ceildiv(b**k, U**(k-1))

  @cache
  def fan(n, k=5):
    """Integer rays, upper length and upper support from the younger label."""
    rows = []
    for sign in (-1,1):
      for i in range(-n,n):
        z,x = -sign*i,sign*(n-abs(i))
        t = isqrt((z*z+x*x)*U**2)
        r = t+1
        c = ceildiv(z*U**2, r if z < 0 else t)
        rows.append((z,x,r,ceildiv(r*upper(k,c),U)))
    return rows

  def fan_sum(rows, n):
    """Lower bound for 12 U times the negative second moment."""
    total = 0
    a,u = rows[-1]
    for b,v in rows:
      if u >= 0 and v >= 0:
        s,t = u*b,v*a
        total += (s*s+s*t+t*t)*U**3*n//(a*b)**3
      a,u = b,v
    return total

  @cache
  def cs(t):
    norm = U*U+t*t
    return U*(U*U-t*t)//norm,2*t*U*U//norm

  def angles(lo, hi):
    c0,s0 = cs(lo)
    c1,s1 = cs(hi)
    return c1,c0+1,min(s0,s1),U if lo <= U <= hi else max(s0,s1)+1

  def paircheck(k, n):
    """k = 1,2,3,4 for (B,C), (A,B), (A,C), (v,E) respectively."""
    m = 8 if k == 1 else 6 if k == 4 else 7
    rays = fan(n,m)

    def visit(lo, hi, rl, rh):
      cL,cH,sL,sH = angles(lo,hi)
      rl = max(rl, U+lo*lo//U)
      if k != 3:
        if cH <= 0:
          return 0
        rl = max(rl, U*U//cH)
      rh = min(rh,3*upper(m,-cL))
      if rl > rh:
        return 0
      if k == 4 and 2*rh*sH <= U**2: return 0
      if k == 1 and rh*sH <= U**2:
        return 0
      if k == 2 and rh*sH*25 <= 18*U**2:
        return 0
      if (k == 3 and rh*sH*5 <= 4*U**2
          and rh*cH*5 <= 8*U**2 and rl*cL*25 >= 21*U**2):
        return 0
      a = min(24,max(16,(12*U+11*((lo+hi)//2)+U//2)//U))
      rows = []
      for z,x,r,h in rays:
        f = min(r, max(z*cL,z*cH)+max(x*sL,x*sH))
        if k >= 3:
          cap = upper3(r,f)
        elif k == 2:
          g = max(abs(x*c-z*s) for c in (cL,cH) for s in (sL,sH))
          cap = max(f+g,ceildiv(8*f,5)+g,ceildiv(r+f,2))
        else:
          cap = max(f,0)
        bound = ceildiv(rh*cap,U)
        height = -ceildiv((32-a)*z*U+a*ceildiv(max(rh*f,rl*f),U),32)
        rows.append((max(h,bound),height))
      if fan_sum(rows,n)*a*(32-a)*sL*rl > 8*32**2*U**3:
        return 1
      check(max(hi-lo,rh-rl) > 1)
      if rh-rl > 2*(hi-lo) or hi-lo <= 1:
        mid = (rl+rh)//2
        return visit(lo,hi,rl,mid)+visit(lo,hi,mid,rh)
      mid = (lo+hi)//2
      return visit(lo,mid,rl,rh)+visit(mid,hi,rl,rh)

    return visit(0,3*U//2,U,3*U)

  def outer(D, F):
    """Bound for the last three groups, with any common scale."""
    g = D if F >= 0 else isqrt(D*D-F*F)+1
    return max(ceildiv(max(84*F,160*F)+80*g,100),
           ceildiv(max(1250*D+1000*F,1620*D+1450*F)+720*g,2000))

  def controls():
    check(1000*upper3((isqrt(5*U*U)+2)//2,-U)<277*U)
    check(1000*upper(6,-U)<422*U and 1000*upper(5,-U)<347*U)
    check(3*upper(8,-U)*5 < 8*U)
    check(3*upper(7,-U)*20 < 29*U)
    check(3*upper(5,-U)*25 < 26*U)
    # Tilt by 2/25 relative to -A/|A|.  Bound the W group by cos(alpha).
    D = ceildiv(251*U,250)
    check(3*outer(D,-U) < U)
    for i in range(2048):
      x,y = i*U//2048,(i+1)*U//2048
      f = -x-2*isqrt(U*U-y*y)//25
      check(3*y*upper4(D,f) < U**2)
    # Nearly axial bounds relative to -v.
    check(3*outer(ceildiv(1040*U,1000),-U) < U)
    check(3*upper4(ceildiv(1037*U,1000),-U) < U)
    for j in (1,2):
      check(3*(25-2*j*j)*(5+j)**2 < 4*5**4)

  def near_axis():
    """First-child test on the plane spanned by v and the child."""
    n = 80
    R = ceildiv(26*U,25)
    lines = []
    for o in (-1,1):
      for k in (-1,1):
        rows = []
        for z,x,r,h in fan(n):
          if z > 0:
            continue
          F = R*z+ceildiv(R*abs(x)*282*(o*x >= 0),1000)
          D = ceildiv(R*1040*r,1000*U)
          G = R*z+ceildiv(R*abs(x)*274*(k*x >= 0),1000)
          W = ceildiv(R*1037*r,1000*U)
          rows.append((z,x,max(h,outer(D,F),upper4(W,G))))
        lines.append(rows)

    def visit(a, b, data):
      rL = 4*U**3//(3*(U+b)**2)
      cL = U-ceildiv(2*b*b,U)
      rH = U-2*a*a//U
      if rL > rH:
        return 0
      sL = 2*a*isqrt(U*U-a*a)//U
      sH = ceildiv(2*b*(isqrt(U*U-b*b)+1),U)
      qL,qH = rL*sL//U,ceildiv(rH*sH,U)
      pL = rL*cL//U
      for j in (35,32,40,30,44,37,42):
        rows = [(bound,-ceildiv(z*((100-j)*U+j*pL)+j*x*(qH if x >= 0 else qL),100))
            for z,x,bound in data]
        if fan_sum(rows,n)*qL*j*(100-j) > 8*100**2*U**2:
          return 1
      check(b-a > 1)
      m = (a+b)//2
      return visit(a,m,data)+visit(m,b,data)

    return tuple(visit(U//5,2*U//5,data) for data in lines)

  @cache
  def radius_bound(cL, sH):
    t = min(U,-cL+ceildiv(2*sH,25))
    if t < 0:
      t = ceildiv(t*250,251)
    return ceildiv(753*upper(5,t),250)

  def main_boxes():
    n = 12
    rays = fan(n)
    tally = [0]*4
    u5 = upper(5,-U)

    def visit(lo, hi, rl, rh, ul, uh, bl, bh):
      cL,cH,sL,sH = angles(lo,hi)
      rl = max(rl,U+lo*lo//U)
      rh = min(rh,radius_bound(cL,sH))
      if rl > rh:
        return
      pl = min(rl*cL,rh*cL)//U
      ph = ceildiv(max(rl*cH,rh*cH),U)
      ql,qh = rl*sL//U,ceildiv(rh*sH,U)

      # (2u-p)^2 + (2b-q)^2 <= R^2.
      uh = min(uh,(rh+ph)//2+1)
      e = max(0,2*ul-ph,pl-2*uh)
      if ul > uh or e > rh:
        return
      d = isqrt(rh*rh-e*e)+1
      bl = max(bl,(ql-d)//2)
      bh = min(bh,(qh+d)//2+1)
      f = max(0,2*bl-qh,ql-2*bh)
      if bl > bh or f > rh:
        return
      uh = min(uh,(ph+isqrt(rh*rh-f*f))//2+1)
      if ul > uh:
        return
      if sH*1000 <= cL*282 and bh*1000 <= ul*274:
        tally[0] += 1
        return

      # Lower bound for |W|^2-pu, then signed transverse projections.
      m = max(ul,min(uh,ph//2))
      H = m*m-ph*m-1+bl*bl
      if H > bh*qh:
        return
      wr = min(rh,isqrt(uh*uh+bh*bh)+1)
      if ul > wr or pl > rh:
        return
      mW = isqrt(U*U+(bh*U//ul+1)**2)+1
      if 3*max(ceildiv(uh*upper4(mW,-U),U),ceildiv(rh*outer(U,-cL),U),u5) < max(ul,pl):
        tally[1] += 1
        return

      # Try the two planes, starting with the larger determinant bound.
      small = min(hi-lo,rh-rl,uh-ul,bh-bl) < U//64
      for mode in ((1,0) if bl > ql else (0,1)):
        low = ql if mode == 0 else bl
        if low < U//5 or (not small and 4*low < 3*max(ql,bl)):
          continue
        if mode == 0:
          L = max(-bh,H//(qh if H >= 0 else ql))
          a = min(24,max(16,(13*U+11*((lo+hi)//2)+U//2)//U))
        else:
          K = max(-qh,H//(bh if H >= 0 else bl))
          kL = max(-sH,K*U//(rh if K > 0 else rl))
          a = min(23,16+7*bl//(2*ul))
        rows = []
        for z,x,r,h in rays:
          if mode == 0:
            f = (cH if z >= 0 else cL)*z+(sH if x >= 0 else sL)*x
            F = ceildiv(f*(rh if f >= 0 else rl),U)
            height = -ceildiv((32-a)*z*U+a*F,32)
            if height < 0:
              rows.append((1,-1))
              continue
            G = (uh if z >= 0 else ul)*z+(bh if x >= 0 else L)*x
            g = max((cH if x >= 0 else cL)*x-(sL if z >= 0 else sH)*z,
                -(cL if x >= 0 else cH)*x+(sH if z >= 0 else sL)*z)
            C = max((84 if f < 0 else 160)*f+80*g,0)
            B = max(1250*r+1000*f,1620*r+1450*f)+720*g
            o = ceildiv(max(20*C,B)*rh,2000*U)
          else:
            G = (uh if z >= 0 else ul)*z+(bh if x >= 0 else bl)*x
            height = -ceildiv((32-a)*z*U+a*G,32)
            if height < 0:
              rows.append((1,-1))
              continue
            F = (cH if z >= 0 else cL)*z+(sH if x >= 0 else kL)*x
            if F < -r:
              return
            o = ceildiv(rh*outer(r,F),U)
          W = ceildiv(wr*r,U)
          if G < -W:
            return
          rows.append((max(h,o,upper4(W,min(W,G))),height))

        # Cut a smaller triangle off the positive moment bound using W.
        reduced = U
        if mode == 0 and L > 0 and ph < U:
          alpha = uh-(pl*L//qh if pl > 0 else pl*bh//ql)
          excess = ul-U+L*(U-ph)//qh
          X = min(U,excess*(32-a)*U//(32*alpha)) if alpha > 0 else U
          Y = min(U,excess*a*ql//(32*bh))
          reduced -= X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
        if fan_sum(rows,n)*a*(32-a)*low > 8*32**2*U*reduced:
          tally[2+mode] += 1
          return

      lengths = [3*(hi-lo),rh-rl,uh-ul,bh-bl]
      i = lengths.index(max(lengths))
      args = [lo,hi,rl,rh,ul,uh,bl,bh]
      check(args[2*i+1]-args[2*i] > 1)
      m = (args[2*i]+args[2*i+1])//2
      left,right = args.copy(),args.copy()
      left[2*i+1] = right[2*i] = m
      visit(*left)
      visit(*right)

    visit(0,3*U//2,U,4*U,U,4*U,0,4*U)
    return tuple(tally)

  def stem5(second=False):
    """Original root at most three steps above a height-five subtree."""
    n = 32
    rays = fan(n,6)
    check(3*upper3(U,-4*U//5) < U)
    check(3*upper(6,-U)*100 < 127*U)

    def visit(lo, hi, rl, rh):
      cL,cH,sL,sH = angles(lo,hi)
      if second:
        if cH <= 0:
          return 0
        rl = max(rl,U**2//cH)
        rh = min(rh,ceildiv(139*U,100))
      else:
        rl = max(rl,U**2//upper3(U,min(U,cH)))
        rh = min(rh,3*upper(6,-cL))
      if rl > rh:
        return 0
      if rh*sH*100 <= 55*U**2 and (second or (
          rl*cL*100 >= 85*U**2 and rh*cH*100 <= 155*U**2)):
        return 0
      ph = ceildiv(max(rh*cH,rl*cH),U)
      qh = ceildiv(rh*sH,U)
      dL = -rh
      if second:
        pass
      elif ph*100 < 84*U:
        disc = 10000*qh**2-4*84*U*(84*U-100*ph)
        if disc < 0:
          return 0
        dL = (100*qh-isqrt(disc)-1)//168
      else:
        ql = rl*sL//U
        j = 100*ph
        phi = U*(j-84*U) if j < 168*U else ceildiv(j*j,336)
        dL = (100*ql-isqrt(10000*ql**2+4*84*phi)-1)//168
      a = min(24,max(16,(12*U+11*((lo+hi)//2)+U//2)//U))
      rows = []
      for z,x,r,h in rays:
        f = min(r,max(z*cL,z*cH)+max(x*sL,x*sH))
        wt = max(U*z,rh*z)+abs(x)*(isqrt(rh*rh-U*U)+1)
        if x < 0:
          wt = min(wt,max(U*z,rh*z)+x*dL)
        if second:
          side = ceildiv(max(102*r+85*z*U,139*r+127*z*U)+55*abs(x)*U,200)
        else:
          side = ceildiv(rh*r+wt*U,2*U)
        bound = max(side,ceildiv(rh*(r+f),2*U))
        height = -ceildiv((32-a)*z*U+a*ceildiv(max(rh*f,rl*f),U),32)
        rows.append((max(h,bound),height))
      if fan_sum(rows,n)*a*(32-a)*sL*rl > 8*32**2*U**3:
        return 1
      check(max(hi-lo,rh-rl) > 1)
      if rh-rl > 2*(hi-lo) or hi-lo <= 1:
        mid = (rl+rh)//2
        return visit(lo,hi,rl,mid)+visit(lo,hi,mid,rh)
      mid = (lo+hi)//2
      return visit(lo,mid,rl,rh)+visit(mid,hi,rl,rh)

    return visit(0,3*U,U,3*U)

  def single5(extra=False,n=20, pieces=512):
    """At height five the deepest vertices need two depth-two ancestors."""
    # D=(-1, .7) controls the clipped support at rays close to -e.
    r = isqrt(149*U**2)+1
    check(1000*ceildiv(r*upper(6,ceildiv(-10*U**2,r)),U) <= 7042*U)

    def from_child(k,z,x,r):
      # For P, -L in the first projection, P+(11/5)L <= 6/5.
      value = 0
      for i in range(pieces):
        a,b = i*U//pieces,ceildiv((i+1)*U,pieces)
        j = max(a,min(U//2,b))
        L = min(isqrt(j*(U-j))+1,ceildiv(6*U-5*a,11))
        F = max(z*a,z*b)-x*L
        D = ceildiv(r*(isqrt(b*U)+1),U)
        F = min(D,F)
        if k == 4:
          h = upper4(D,F)
        else:
          h = ceildiv(D*upper(5,ceildiv(F*U,D)),U)
        value = max(value,h)
      return value

    @cache
    def lines(depth,high):
      data = []
      for z,x,r,h in fan(n):
        if not high and x < 0:
          h = min(h,from_child(4,z,x,r))
        if depth == 4:
          a = ceildiv(r*upper(6,ceildiv(z*U**2,r if z<0 else r-1)),U)
          if 10*abs(x) <= -7*z:
            a = min(a,ceildiv(U*(546*abs(x)-322*z),1000))
          if not high and x < 0:
            a = min(a,from_child(5,z,x,r))
          h = max(h,a)
        h = max(h,ceildiv(max(102*r+85*z*U,139*r+127*z*U)+55*abs(x)*U,200),
             ceildiv(max(100*z,139*z)*U+97*abs(x)*U,100))
        Q=50 if (x>0 and extra) or (x<0 and high and not extra) else 10
        for p in range(100,114):
          R=ceildiv(isqrt(((p+1)**2+2500)*r*r)+1,100)
          F=ceildiv((max(z*p,z*(p+1))+Q*abs(x))*U,100)
          h=max(h,upper3(R,min(R,F)))
        data.append((z,x,r,h))
      return data

    def visit(depth,high,lo,hi,rl,rh):
      cL,cH,sL,sH = angles(lo,hi)
      cH = min(U,cH)
      cap = upper4(U,-cL) if depth == 5 else upper3(U,-cL)
      rl = max(rl,161*U**2//(500*cap) if depth == 5 else U**2//(3*cap))
      rh = min(rh,(U+cH)//2)
      if rl > rh:
        return 0
      pl = min(rl*cL,rh*cL)//U
      ql,qh = rl*sL//U,ceildiv(rh*sH,U)
      rows = []
      for z,x,r,h in lines(depth,high):
        f = (cH if z>=0 else cL)*z+(sH if x>=0 else sL)*x
        F = ceildiv(f*(rh if f>=0 else rl),U)
        if depth == 5:
          h = max(h,ceildiv(rh*upper4(r,min(r,f)),U))
        rows.append((z,F,h))

      # Lower estimates for the parent corner intercepts divided by
      # 1-lambda and lambda respectively.
      A = B = 0
      if rl > cH:
        eta = 2*rl-cH
        top = min(U,2*rh-cL)
        H = isqrt(U**2-eta**2)+1
        J = isqrt(U**2-top**2)
        if H < sL:
          den = sH*top+max(cH*H,cH*J)
          A = U-ceildiv(cH*U,rl if cH>=0 else rh)
          B = U*(rl-cH)*(sL-H)//den
      choices = (4,6,3,7,5,8,2,9) if high else (10,9,11,12,8,13,14,15,16)
      for a in choices:
        def cut(A,B):
          X=min(U,(32-a)*A//32)
          Y=min(U,a*B//32)
          return U-X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
        red=cut(A,B)
        if extra:
          ph=ceildiv(max(rh*cH,rl*cH),U)
          red=min(red,cut(min(U,U*(U-ph)//max(1,10*qh-pl)),U-ph))
        if high:
          d = max(0,((32-a)*5*U+a*(5*pl-11*qh))//160)
          red -= (32-a)*2000*d**3//(32*2187*U**2)
        score = fan_sum([(h,-ceildiv((32-a)*z*U+a*F,32)) for z,F,h in rows],n)
        if score*a*(32-a)*ql > 8*32**2*U*red:
          return 1
      check(max(hi-lo,rh-rl) > 1)
      if rh-rl > 2*(hi-lo) or hi-lo<=1:
        m = (rl+rh)//2
        return visit(depth,high,lo,hi,rl,m)+visit(depth,high,lo,hi,m,rh)
      m = (lo+hi)//2
      return visit(depth,high,lo,m,rl,rh)+visit(depth,high,m,hi,rl,rh)

    return tuple(visit(d,h,0,3*U//2,U//4,U) for d in (4,5) for h in (False,True))

  def two5(n=26,pieces=512):
    # Lower and upper M times 1000, hundredths of opposite and same-side
    # height slopes, hundredths of the B budget.
    cases=[(322,335,14,18,900),(335,350,14,20,900),(350,362,14,22,900),
         (362,375,16,22,875),(375,390,16,24,835),(390,403,18,28,791),
         (403,410,18,28,776),(410,415,18,28,763),(415,418,18,28,751),
         (418,420,18,30,744),(420,422,18,30,737)]
    rays,base=[],[]
    for i in range(-n,n+1):
      z,x=i,n-abs(i)
      r=isqrt((z*z+x*x)*U**2)+1
      g=139*r+U*max(100*z,127*z)
      base.append(max(upper4(r,z*U),ceildiv(U*(max(85*z,127*z)+55*x),100),
              ceildiv(g+20*x*U,200)))
      rays.append((z,x,r,max(base[-1],ceildiv(g+55*x*U,200))))
    def case(low,high,D,E,C):
      l=low*U//1000
      m=ceildiv(high*U,1000)
      def smax(p):
        return min((U+isqrt(U*(U+8*p))+1)//4,24*m-p-isqrt(512*m*m-64*m*p))
      weak=base.copy()
      strong=[h for z,x,r,h in rays]
      for i in range(pieces):
        a=9*U*i//(8*pieces)-U//8
        b=ceildiv(9*U*(i+1),8*pieces)-U//8
        s=smax(b)
        t=s*s-max(0,a,-b)**2
        if t<0:
          continue
        q=isqrt(t)+1
        for j,(z,x,r,h) in enumerate(rays):
          if z>=1:
            break
          r0=ceildiv(s*r,U)
          p=a*z if z<0 else b*z
          weak[j]=max(weak[j],upper4(r0,min(r0,p)))
          strong[j]=max(strong[j],upper4(r0,min(r0,p+q*x)))
      weak[0]=strong[0]=n*m
      def negative(h,d):
        return fan_sum([(a,-ceildiv(U*(100*z+d*x),100))
                for a,(z,x,r,_) in zip(h,rays)],n)//8
      full=[max(a,h) for a,(_,_,_,h) in zip(weak,rays)]
      side=negative(strong,E)+negative(full,-E)
      allB=[a if z<=0 else max(a,r) for a,(z,x,r,h) in zip(strong,rays)]
      check(negative(allB,-D)+2000*U//(D*(D+20))>ceildiv(C*U,100))
      countA=countB=0
      def testB(a,b,u,v):
        nonlocal countB
        countB+=1
        s=smax(b)
        t=s*s-max(0,a,-b)**2
        if u*u>t:
          return
        v=min(v,isqrt(t)+1)
        cap=[]
        for j,(z,x,r,h) in enumerate(rays):
          y=ceildiv(s*r,U)
          f=(a if z<0 else b)*z+v*x
          cap.append(max(weak[j],upper4(y,min(y,f))))
        cap[0]=n*m
        val=negative(cap,-D)
        K=D*a+100*u
        if K>D*U:
          val+=U*(K-D*U)**4//(10000*D*K*u**3)
        if 100*val>C*U:
          return
        if max(b-a,v-u)<2:
          raise ArithmeticError(('B',high,a,u,val))
        if b-a>v-u:
          w=(a+b)//2
          testB(a,w,u,v)
          testB(w,b,u,v)
        else:
          w=(u+v)//2
          testB(a,b,u,w)
          testB(a,b,w,v)
      def testA(a,b,i,j):
        nonlocal countA
        countA+=1
        cl,ch,sl,sh=angles(a,b)
        ch=min(U,ch)
        rl=max((cl+U-j)//2,l*U//upper4(U,-cl))
        rh=min((ch+U-i+1)//2,ceildiv(m*U,upper4(U,-ch)-2))
        if rl>rh:
          return
        pl=min(rl*cl,rh*cl)//U
        ph=ceildiv(max(rl*ch,rh*ch),U)
        ql=rl*sl//U
        qh=ceildiv(rh*sh,U)
        A=B=0
        if rl>ch and j<U:
          H=isqrt(j*(2*U-j))+1
          J=isqrt(i*(2*U-i))
          den=sh*(U-i)+max(ch*H,ch*J)
          if H<sl and den>0:
            A=U-ceildiv(ch*U,rl if ch>=0 else rh)
            B=U*(rl-ch)*(sl-H)//den
        def pos(d):
          if ql<=0 or 100*ql<=d*ph:
            return 1000000*U
          X=min(U,A*(100*ql-d*ph)//(100*ql+d*(U-ph)))
          Y=d*min(B,U,U-ph)*U//(100*qh+d*(U-pl))
          red=U-X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
          return max(ceildiv(red*(100*ql+d*(U-p))**4,10000*d*ql**3*(100*ql-d*p)) for p in (pl,ph))
        if pos(E)<side:
          cap=[]
          for k,(z,x,r,h) in enumerate(rays):
            w=(ch if z>=0 else cl)*z+sh*x
            cap.append(max(full[k],ceildiv(rh*upper4(r,min(r,w)),U)))
          cap[0]=n*m
          if pos(D)<negative(cap,D)+C*U//100:
            return
        if max(b-a,j-i)<2:
          raise ArithmeticError(('A',high,a,i))
        if 2*(b-a)>j-i and b-a>=2:
          w=(a+b)//2
          testA(a,w,i,j)
          testA(w,b,i,j)
        else:
          w=(i+j)//2
          testA(a,b,i,w)
          testA(a,b,w,j)
      testB(-U//8,U,0,U)
      testA(0,3*U//2,0,2*U)
      return countA,countB
    return tuple(case(*q) for q in cases)

  controls()
  pairs = paircheck(1,32),paircheck(2,64),paircheck(3,48),paircheck(4,32)
  return pairs,near_axis(),main_boxes(),(stem5(),stem5(True))+single5()+single5(True),two5()

def common(parent, siblings=False):
  """Apply the diameter theorem and the verified arm descriptors of PR #273321."""
  if len(parent) not in (12,13) or parent[0] != -1:
    raise ArithmeticError("expected twelve or thirteen labels")
  paths = [()]
  for i, p in enumerate(parent[1:],1):
    if not 0 <= p < i:
      raise ArithmeticError("parents must precede children")
    paths.append(paths[p]+(i,))
  h = max(map(len, paths))

  def branch(a, ps):
    return [()]+[p[p.index(a)+1:] for p in ps if a in p and p[-1] != a]

  def distance(p, q):
    common = 0
    for a,b in zip(p,q):
      if a != b:
        break
      common += 1
    return len(p)+len(q)-2*common

  if h > 8:
    return False
  if all(distance(p,q) <= 8 for j,p in enumerate(paths) for q in paths[:j]):
    return True

  # Height five after changing coordinates by at most three edges.
  # Off this stem and its terminal subtree allow children of the root
  # and direct children of the last ancestor.
  deep = [p for p in paths if len(p)==h]
  stem = deep[0][:h-5]
  if len({p[:h-3] for p in deep})==1 and all(
      len(p)<=1+(siblings and h==6 and len(deep)==1) or
      p[:h-5]==stem or p==stem[:len(p)] or
      (len(p)==len(stem) and p[:-1]==stem[:-1]) for p in paths):
    return True
  if h<=7 and all(p[:h-5]==stem or p==stem[:len(p)] or
        (siblings and len(p)==len(stem) and p[:-1]==stem[:-1]) for p in paths):
    if len({p[:h-3] for p in paths if len(p)>=h-1})<=2:
      return True

  def fits(lengths, bound):
    return (max(lengths)<=bound and lengths.count(bound)<=1 and
        sum(v>=bound-1 for v in lengths)<=2)

  def paired(ps,j,k):
    if max(map(len,ps))>6:
      return False
    for a in ps:
      if len(a)!=2:
        continue
      A=[p for p in ps if a[-1] in p]
      if k==1 and sum(len(p)==6 for p in A)>1:
        continue
      if k==3 and len({p[2] for p in A if len(p)>(3 if siblings else 2)})!=1:
        continue
      if not k and not fits(list(map(len,A)),6):
        continue
      # Record 20 with the extra depth-three group validated.
      if j==3 and len({p[2] for p in A if len(p)>3})!=1:
        continue
      for b in ps:
        if len(b)!=2 or a==b:
          continue
        B=[len(p) for p in ps if b[-1] in p]
        if max(B)>j or (not k and not fits(B,j)):
          continue
        if all(len(p)<=(2 if k else 0) or p==a[:-1] or p==b[:-1]
             or a[-1] in p or b[-1] in p for p in ps):
          return True
    return False

  # Records 2,3.
  ps=paths
  for shifts in range(3):
    if max(map(len,ps))<=6 and len({p[2] for p in ps if len(p)>3})==1:
      return True
    first=[p[-1] for p in ps if len(p)==1]
    if len(first)!=1 or shifts==2:
      break
    ps=branch(first[0],ps)

  # PATH8 entries 36 through 43 with one first child.
  if h==8:
    if sum(len(p)==1 for p in paths)!=1:
      return False
    ps=branch(next(p[0] for p in paths if p),paths)
    for t in ps:
      if len(t)==7:
        x,y,z=([len(p) for p in ps if a not in p] for a in t[1:4])
        if max(x)<=2 and max(y)<=3 and max(z)<=4:
          return True
        if fits(list(map(len,ps)),7) and max(y)<=3 and y.count(3)<=1 and max(z)<=3:
          return True
    return False

  # Records 23-25 and 12-20,27.
  if paired(paths,4,1) or paired(paths,4,3):
    return True
  d=list(map(len,paths))
  for t in paths:
    if len(t)==7:
      x,y,z=([len(p) for p in paths if a not in p] for a in t[1:4])
      if max(z)>5:
        continue
      if max(x)<=3 and x.count(3)<=1 and max(y)<=3:
        return True
      if fits(d,7):
        if max(y)<=3 and y.count(3)<=2:
          return True
        if max(x)<=2 and max(y)<=4 and y.count(4)<=2:
          return True
    elif len(t)==1:
      r=max(len(p) for p in paths if t[-1] not in p)
      if r<=1:
        ps=branch(t[-1],paths)
        if (r==0 and paired(ps,4,0)) or paired(ps,3,0):
          return True
  return False

"""An extra label using the previously verified path boxes."""
@lru_cache(maxsize=50000)
def fits_slots(tags, slots):
  # Unit-capacity slots. For every set of <=3 live terms the union of
  # their available slots has cardinality >= the size of that set.
  eligible = []
  for i,j in tags:
    mask = sum(1<<v for v,(a,b) in enumerate(slots) if a<=i and a+b>=i+j)
    if not mask:
      return False
    if mask.bit_count()<3:
      eligible.append(mask)
  for k,m in enumerate(eligible):
    if m.bit_count()==1 and m in eligible[:k]:
      return False
    if sum((r&m)==r for r in eligible)>=3:
      return False
  return True

def extend_profiles(trees, parents, lab, groups, covered13, S):
  from functools import cache
  ready = {}
  for (mode, _, k, cuts), row in groups.items():
    for g,depth in row.items():
      terms = tuple(a for a in g if a[1])
      ready.setdefault((mode>0,k),[]).append((cuts[:k+1],depth,terms))
  for key in ready:
    ready[key].sort(key=lambda v:-v[0][-1])

  @cache
  def tests(angular,k,d,terms):
    return [v for v,D,h in ready.get((angular,k),()) if d<=D and fits_slots(terms,h)]

  def route(p,path,angular):
    d = len(path)
    # Reaching step k forces every earlier level to clear its best cutoff.
    cleared = [S,S//10]
    for k in range(2,d+1):
      terms = tuple(a for a in lab(p,path[k-1]) if a[1])
      bound = -S
      for cut in tests(angular,k,d,terms):
        if all(a<=b for a,b in zip(cut,cleared)):
          bound = cut[-1]
          break
      if bound>=S or (k==d and bound>=0):
        return True
      cleared.append(bound)
    return False

  count=0
  survivors=[]
  for idx,t in enumerate(trees(13)):
    p=parents(t)
    if covered13(tuple(p)):
      continue
    paths=[[]]
    for i,j in enumerate(p[1:],1):
      paths.append(paths[j]+[i])
    live=[v for v in paths if len(v)>=4 and not (route(p,v,False) or route(p,v,True))]
    if live:
      survivors.append((idx,p,live))
    else:
      count+=1
  return count,survivors

"""Centroid and area verification. No floating-point predicates."""
from fractions import Fraction as Q
from itertools import combinations as choose

def require_geom(condition):
  if not condition:
    raise ArithmeticError("invalid solid")

def scalar3(u, v):
  return sum(a*b for a,b in zip(u,v))

def wedge3(u, v):
  return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])

def determinant3(u,v,w):
  return scalar3(u,wedge3(v,w))

def polygon(vertices, n):
  # Drop a coordinate with nonzero normal component. The planar projection
  # is injective on the facet, including its boundary.
  axis = max(range(3),key=lambda j: abs(n[j]))
  x,y = (axis+1)%3,(axis+2)%3
  pts = sorted(vertices,key=lambda p:(p[x],p[y]))
  def chain(iterator):
    out = []
    for u in iterator:
      while len(out)>1:
        a,b = out[-2:]
        if (b[x]-a[x])*(u[y]-a[y]) > (b[y]-a[y])*(u[x]-a[x]):
          break
        out.pop()
      out.append(u)
    return out[:-1]
  loop = chain(pts)+chain(reversed(pts))
  require_geom(len(loop)>=3 and len(loop)==len(set(loop))==len(vertices))
  return loop if n[axis]>0 else loop[::-1]

RESHETOV = (
  (19,70,-410), (0,289,-186), (-26,-389,-2), (-6,207,-331), (13,-329,101),
  (1,-167,233), (-5,-263,181), (0,-73,253), (-27,-85,-443), (0,107,201),
  (0,181,103), (0,287,-27), (32,-394,-134), (0,18,244)
)
def check_reshetov():
  from math import lcm
  H = lcm(*(scalar3(v,v) for v in RESHETOV))
  normals = [tuple(x*(H//scalar3(v,v)) for x in v) for v in RESHETOV]
  require_geom(len(set(normals)) == len(normals) == 14)
  # Four normals with a positive linear dependence spanning 3-space.
  for T in choose(normals,4):
    w = [(-1)**i*determinant3(*(T[:i]+T[i+1:])) for i in range(4)]
    if min(w)>0 or max(w)<0:
      break
  else:
    raise ArithmeticError("boundedness")
  volume = 0
  moment = [0]*3
  points = set()
  for a in normals:
    u,*rest = section_vertices(a,normals,H,2**20)
    points.update([u]+rest)
    for v,w in zip(rest,rest[1:]):
      t = determinant3(u,v,w)
      require_geom(t>0)
      volume += t
      for i in range(3):
        moment[i] += t*(u[i]+v[i]+w[i])
  G = tuple(s/(4*volume) for s in moment)
  require_geom(len(points)==24)
  h = [H-scalar3(a,G) for a in normals]
  require_geom(min(h)>0)
  for i,a in enumerate(normals):
    slack = min(h[j]*scalar3(a,a)-h[i]*scalar3(a,b)
                for j,b in enumerate(normals) if i!=j)
    require_geom(slack>0 if i==10 else slack<0)
  print("2014 witness confirmed, 14 faces, 24 vertices")
  return G,points


# New. A key is (mode, m, k, second cutoff in units of 2**-22).
# Values list (maximum mark depth, off-spine tags).
ADDED = b"""
{Wp48S^xk9=GL@E0stWa761SMbT8$j;0((Ivt0lH0#$yk+cKKt_hjIh4ABvYOGZ?-CPa){kLn?d=8w9jq$me`w%k|pAzyp*+D3H1SM{HZKtzdmj0}X3-JiEo!j7}F4%|17S0I=NuV}tQ%1!kcmM?EUevXXKL6kLu
EdNV%emGV9`!4gj3RW`IBPjfEv%ou?)c=cjO^+ohq|9B-w!Du_d&88bBeBIfAYKBp@okJrmHn}=G>GuuUh~pAzZKIig)-Nip>ylgFi_|`U(<Rmx^%U<iV?U!F(((%P7FdK;YltYKt)BUt)!1^vyNk@pRdokcgth}
Yg|xG(@l>+3ll7nb6O?Qs!!VL@Rgv9jo;l+o%aXa`uJV)xcK`@2=mIy(u3ShZw4+fR7H7z@$Zetb4+-8*DHWqh@tN9G#49wo2Sd^j|)v#sNz<24LyMfiqSI_ej{e_sUMjuDErSj11NxxnH*``dp>S#GQYEBZ~!-`
bOlc=P!dsb!mHzENhPkOmz_W7GEZ4fjSNd3$*~kEwR<A#U`gM6Vg1kfFpPrPe`%>|FTZ;mANSYIr=t4;(k=>+WOb<LUc+4u$J-mx;sKbpwsc%n@_%r9Q3vH?;)Gsl2I?QYS&DD2dSfDu<83!_iYj~~NY&*mIK1yH
h8B|&014;*tFU@Tt6YlZ>(X;{cA&>}F}O`5uo!9ix-6SF)Y#EHmuMLrk_L0<GiQU5aF_s5H*N7Rjvn-J7siaOT88cgg*(GG%;&oLP!7;dTzkPmNUd<nJ-5C56mq3BH*Ee#d}!4}N4h3E-{E~KYA?5w_OTLJ*&<u&
Q@F~mn*@BZ1vRl2i7Ve5VQSB;oEu}qr0UXy@`U}W$nj9STAO3^`}`DignPvHSxDhNYVxHtO(}X<EI-x0gJ7~ljlssqrw>PL_eF_goS-)S^3dJ-6a;h_3|poq6?&$)9Vo~yVR|X?($v)SI2c@)IXE>*&Kkr!J(XXC
O?n%GAoXpWiF2BlNo&dcJ5jj4vy(@DP#bu85d<&fDC-Auc{~CiCUtlNpmhEFz&Hz}mvXwY8)sA(d?xEl@gQ9~%GS!%oDL*H3qv9DN{rlCmirE8;AHBCBQUY&M2}F*bcr=;&?qLEia8T8$8bPz({oY#MA-n92jSm|
nI(qPM-a^tKz!6Bv0s}e%Idp2=v9t%1D$Wm3>(a!yb;aQi80@zxKI0V`N|Axq?;jJ^xWbMW7Y_J&k2M=#wflt3tjih)s=&}8xpp=@UrBb`{U@mP|axw=&J27ekl%A+!K|MR<*TG^rT@5#}*cbp`2c*?lH5sXCQU{
rd~-gxV^CM^|{-;kC^TVm9H)Kqw7Zh+#1_rRj`bzjO*OkQo~)X9=#@;9AxiMC>z4|BB3a66OlDEwN7ctvD6Yrq*>*oVG)I&UBKqKm`b)q<?KKqG!pN~r8w_o&JHb&^8`kxhcku9p#h`sC8r==RQ`66rL#RUHKyK#
_*hfdtB{k$=3GR?3f1Nem_)NotV{#;!$U%0{qLY41Tp-9V)vy>b+LcpD#e;3m`j$Q$yxC=8>B<csMj_My7MA&>OjlPMVc=z0OBGZ_y7O^*@#S9(sm-200GYl%ozXxjMJ9^vBYQl0ssI200dcD
"""

def extra_rows():
  raw = lzma.decompress(base64.b85decode(b"".join(ADDED.split())),memlimit=64*1024**2)
  if len(raw)!=3276:
    raise ArithmeticError("profile table size")
  it = iter(raw)
  rows = {}
  for mode in it:
    m,k,n,size = (next(it) for _ in range(4))
    key = mode,m,k,(1<<22)*n//100
    if key in rows:
      raise ArithmeticError("duplicate key")
    rows[key] = [(next(it),tuple(divmod(next(it),16) for _ in range(12-k)))
                 for _ in range(size)]
  return rows

EXTRA = extra_rows()


# Pairs (tree index, marked vertex) for a direct check.
FOURTH = (
  (4309, 5), (4552, 9), (8237, 5), (8465, 9),
  (8962, 7), (9639, 8), (10595, 9), (11249, 4),
  (11602, 9), (11874, 9), (11900, 8), (11901, 8),
  (12048, 9),
)


def coupled_routes(remaining, lab, groups, S, upper):
  """Check the additional crossing profiles, mixing both kinds of bounds."""
  rows = {}
  for (mode, m, k, cuts), row in groups.items():
    for g, depth in row.items():
      slots = tuple(v for v in g if v[1])
      rows.setdefault(k, []).append((mode != 0, cuts[:k+1], depth, slots))

  @cache
  def available(k, d, tags):
    # One proof of each (kind, cutoffs) implication suffices.
    got = set()
    for angular, cuts, D, slots in rows.get(k, ()):
      if d <= D and (angular, cuts) not in got and fits_slots(tags, slots):
        got.add((angular, cuts))
    return sorted(got)

  @cache
  def localize(k, d, z, t):
    # A nonnegative lower bound on either quantity forces both nonnegative.
    if max(z,t) < 0:
      return -S, -S
    if k == d or max(z,t) >= S:
      return None
    step = S//2048
    for l in range(max(z,t), S, step):
      u = min(S, l+step)
      R = min(S, upper(k, S, u))
      P = min(S, upper(d-k+1, S, -l))
      if u*R >= S*z and 3*R*P >= S*S:
        # l is a lower bound on the cosine for every feasible point.
        return max(z, l*S//(3*P)), l
    return None

  def possible(parent, path):
    d = len(path)
    z = [S, S//9]
    t = [S, S//3]
    for k in range(2, d+1):
      terms = tuple(a for a in lab(parent, path[k-1]) if a[1])
      lower = [-S, -S]
      for angular, cuts in available(k, d, terms):
        bounds = t if angular else z
        if all(x <= y for x,y in zip(cuts[:-1], bounds)):
          lower[angular] = max(lower[angular], cuts[-1])
      new = localize(k, d, *lower)
      if new is None:
        return False
      z.append(new[0])
      t.append(new[1])
    return True

  before = after = 0
  out = []
  for i, parent, paths in remaining:
    before += len(paths)
    live = [v for v in paths if possible(parent, v)]
    after += len(live)
    if live:
      out.append((i,parent,live))
  print("Tree and mark pairs before and after", before, after)
  return out



QUARTER = (
    (0, 0, 10000000000),
    (2088272467, 98694664, 9541919916),
    (3245606066, 153389795, 9129524489),
    (4091637066, 193373461, 8732176115),
    (4770877700, 225474720, 8342843356),
    (5341827880, 252458052, 7958729502),
    (5834661466, 275749564, 7578403087),
    (6267257033, 296194218, 7201016193),
    (6651206877, 314339846, 6826015794),
    (6994516727, 330564786, 6453015963),
    (7302977551, 345142727, 6081734183),
    (7580929906, 358278803, 5711954247),
    (7831717179, 370131065, 5343506375),
    (8057971641, 380823866, 4976253129),
    (8261801252, 390456904, 4610081421),
    (8444917545, 399110988, 4244895594),
    (8608724396, 406852526, 3880613816),
    (8754382076, 413736278, 3517164926),
    (8882854131, 419807874, 3154486016),
    (8994942288, 425105053, 2792520564),
    (9091312491, 429662220, 2431217290),
    (9172534541, 433531937, 2070417430),
    (9239078542, 436655973, 1709872765),
    (9291284283, 438954380, 1349439454),
    (9329390966, 440338747, 989059979),
    (9353565095, 440604170, 628746111),
    (9363907554, 439632560, 268574670),
    (9360455348, 437663577, -91312492),
    (9343193175, 435321984, -450717153),
    (9312066519, 433565249, -809386651),
    (9266994892, 433632546, -1167001440),
    (9207898065, 436698536, -1523170780),
    (9134709158, 443802885, -1877429153),
    (9047377158, 456168399, -2229202419),
    (8945910496, 474352212, -2577854947),
    (8830645553, 493495253, -2922769836),
    (8586523211, 1333334588, -3225390088),
    (8708152628, 356840010, -3264378968),
    (8245776217, 2173007599, -3506260251),
    (8569905638, 222146444, -3601559669),
    (7774534775, 3035040130, -3783042652),
    (8414631428, 95708635, -3936470835),
    (7076184925, 3945901282, -4110765004),
    (8243100576, -26885831, -4266994392),
    (8056322528, -151746041, -4590589004),
    (7854592041, -278807141, -4906262763),
    (7691059032, -1034033775, -5001535038),
    (7597466597, -163637279, -5279771736),
    (7462879349, -1795354725, -5067783722),
    (7318622213, -52947555, -5642436401),
    (7157443477, -2585749433, -5095665772),
    (7015967789, 47713707, -5995738410),
    (6329435028, -3211361688, -5665991986),
    (7199842809, -3543787490, -4218403727),
    (6687968776, 136256038, -6339799636),
    (6334689292, 225317588, -6672157784),
    (5958057278, 323074047, -6988685247),
    (5631369233, 1038380738, -7142228484),
    (5489435787, 25193615, -7340132849),
    (5203613283, 1761737080, -7273015502),
    (4962272249, -246716940, -7672307432),
    (4562021675, 2509729366, -7414548506),
    (4347291989, -459908570, -7994426049),
    (3595757254, -495142664, -8317202410),
    (2661519661, -413784280, -8609874026),
)

# New cyclic example. Each row specifies a.X <= 10**10.
from math import gcd


def quarter_turns(v):
  x, y, z = v
  return (x, y, z), (-y, x, z), (-x, -y, z), (y, -x, z)


def section_vertices(a, normals, H, box=4):
  """Clip the plane a.X = H in the two free coordinates."""
  k = max(range(3), key=lambda i: abs(a[i]))
  i, j = (k+1) % 3, (k+2) % 3
  t = abs(a[k])
  sign = 1 if a[k] > 0 else -1
  # Homogeneous coordinates (x,y,w) represent (x/w,y/w) with w positive.
  ring = [(s*box, r*box, 1) for s, r in ((1,1), (-1,1), (-1,-1), (1,-1))]
  for b in normals:
    A = b[i]*t - sign*b[k]*a[i]
    B = b[j]*t - sign*b[k]*a[j]
    C = H*(t - sign*b[k])
    slack = [C*w-A*x-B*y for x, y, w in ring]
    if min(slack) >= 0:
      continue
    clipped = []
    for h, v in enumerate(ring):
      u = ring[h-1]
      s, r = slack[h-1], slack[h]
      if (s < 0 < r) or (s > 0 > r):
        z = tuple(abs(r)*x + abs(s)*y for x, y in zip(u, v))
        g = gcd(*z)
        clipped.append(tuple(x//g for x in z))
      if r >= 0:
        clipped.append(v)
    require_geom(len(clipped) >= 3)
    ring = clipped
  points = set()
  for x, y, w in ring:
    require_geom(w > 0 and max(abs(x),abs(y)) < box*w)
    v = [0]*3
    v[i], v[j] = Q(x,w), Q(y,w)
    v[k] = Q(H*w-a[i]*x-a[j]*y, a[k]*w)
    require_geom(scalar3(a,v) == H)
    points.add(tuple(v))
  return polygon(points, a)


def check_quarter():
  H = 10**10
  require_geom(QUARTER[0] == (0, 0, H))
  normals = [QUARTER[0]] + [v for a in QUARTER[1:] for v in quarter_turns(a)]
  require_geom(len(set(normals)) == len(normals) == 257)
  # Any negative-z orbit, together with the root, bounds z and
  # supplies two independent pairs of horizontal strip bounds.
  require_geom(any(z < 0 and (x or y) for x,y,z in normals))
  vertices = set()
  volume6 = moment24 = 0
  for j, a in enumerate(QUARTER):
    face = section_vertices(a, normals, H)
    for v in face:
      vertices.update(quarter_turns(v))
    for b, c in zip(face[1:-1], face[2:]):
      w = determinant3(face[0], b, c) * (4 if j else 1)
      require_geom(w > 0)
      volume6 += w
      moment24 += w*(face[0][2]+b[2]+c[2])
  z = moment24/(4*volume6)
  require_geom(abs(z) < Q(1, 10**8))
  heights = {a: H*z.denominator - a[2]*z.numerator for a in normals}
  require_geom(min(heights.values()) > 0)
  for j, a in enumerate(QUARTER):
    sq = scalar3(a,a)
    if j == 0:
      require_geom(all(heights[a]*scalar3(a,b) < heights[b]*sq
              for b in normals if a != b))
    else:
      require_geom(any(10**6*heights[a]*scalar3(a,b) > (10**6+3)*heights[b]*sq
              for b in normals if a != b))
  require_geom(len(vertices) == 509)
  print("Quarter-turn example, faces and vertices", len(normals), len(vertices))


if __name__ == "__main__":
  from collections import Counter
  import json
  check_quarter()
  check_reshetov()
  print("Height and diameter", diameter_nine())
  verify11()
  verify12()
  verify_cut12()
  verify8()
  checkdual()
  remaining = verify_paths12()
  if len(remaining)!=131 or sum(len(v) for i,p,v in remaining)!=610:
    raise ArithmeticError("unexpected number of survivors")
  print("All 4766 rooted trees on twelve labels excluded.")
  print("Remaining trees on thirteen labels", len(remaining), "out of 12486")
  print("Counts by deepest possible mark",
        sorted(Counter(max(map(len,v)) for i,p,v in remaining).items()))
  print("Remaining zero-based indices", [i for i,p,v in remaining])
  print(json.dumps({"interval":["13","14"]}))
