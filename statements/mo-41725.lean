import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic

/-!
MathOverflow 41725. Batch factorization in [N,N+D] by five integer lines
per divisor block, following the Diophantine sieve of Helfgott.
After the small-prime sieve, r is the residual cofactor of x.
-/
namespace OMA.S_mo_41725

structure Block where
  b : ℕ
  R : ℕ
  a : ℕ
  q : ℕ

def good (N H : ℕ) (w : Block) : Prop :=
  H < w.b ∧ w.R * H ≤ w.b ∧ 0 < w.q ∧ w.q ≤ w.R ∧
  w.a * w.b^2 * w.R ≤ N*w.q*w.R + w.b^2 ∧
  N*w.q*w.R ≤ w.a*w.b^2*w.R + w.b^2

def line (N : ℕ) (w : Block) (t y : ℕ) : Prop :=
  ∃ j : Fin 5, w.q*y + w.a*t + 1 = N*w.q / w.b + j.val

def hit (N x r : ℕ) (ws : List Block) (m : ℕ) : Prop :=
  ∃ w ∈ ws, ∃ t y : ℕ, t < w.R ∧ m = w.b+t ∧ m*y = x ∧
    line N w t y ∧ m*m ≤ x ∧ m ∣ r

def recovery : Prop := ∀ N D H : ℕ, 0 < H → D ≤ H → N+D ≤ H^3 →
    (∀ (w : Block), good N H w → ∀ t y : ℕ, t < w.R →
      N ≤ (w.b+t)*y → (w.b+t)*y ≤ N+D → line N w t y) ∧
    (∀ ws : List Block, (∀ w ∈ ws, good N H w) →
      (∀ m : ℕ, H < m → m*m ≤ N+D → ∃ w ∈ ws, ∃ t < w.R, m = w.b+t) →
      ∀ x r : ℕ, N ≤ x → x ≤ N+D → 0 < x → r ∣ x →
      (∀ p : ℕ, p.Prime → p ∣ r → H < p) →
      ((∀ m, hit N x r ws m → m.Prime ∧ (r/m = 1 ∨ (r/m).Prime) ∧ m*(r/m) = r) ∧
       ((¬ ∃ m, hit N x r ws m) → r = 1 ∨ r.Prime)))

/-- Euclidean algorithm. Current error has magnitude v and preceding
    error magnitude u. Their signs alternate. -/
def approx (R : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, _, a, q => (a,q)
  | j+1, u, v, c, d, a, q =>
    let t := u / v
    if v = 0 ∨ R < d+t*q then (a,q)
    else approx R j v (u%v) a q (c+t*a) (d+t*q)

def makeBlock (N L b R : ℕ) : Block :=
  let z := approx R (2*(L+1)) (b^2) (N % b^2) 1 0 (N / b^2) 1
  ⟨b,R,z.1,z.2⟩

def blocks (N H L : ℕ) :=
  (List.range L).flatMap fun j =>
    (List.range H).map fun i => makeBlock N L ((H+i)*2^j+1) (2^j)

/-- The records left by clipping each integer line to the product strip.
    The key is the integer being factored and the proposed divisor. -/
def visits (N D : ℕ) (ws : List Block) (v : List (ℕ × ℕ)) :=
  v.Nodup ∧ ∀ x m, (x,m) ∈ v ↔ N ≤ x ∧ x ≤ N+D ∧ m*m ≤ x ∧
    ∃ w ∈ ws, ∃ t y : ℕ, t < w.R ∧ m = w.b+t ∧ m*y = x ∧ line N w t y

def speed : Prop :=
  ∀ N D H L s U : ℕ, 0 < N → 0 < H → D ≤ H → N+D ≤ H^3 →
    N+D < 2^L → 0 < s → N+D ≤ U^s →
    let ws := blocks N H L
    ws.length = L*H ∧ (∀ w ∈ ws, good N H w ∧ Nat.Coprime w.a w.q) ∧
    (∀ m : ℕ, H < m → m*m ≤ N+D → ∃ w ∈ ws, ∃ t < w.R, m = w.b+t) ∧
    (∀ x m, N ≤ x → x ≤ N+D → H < m → m*m ≤ x → m ∣ x →
      ∃ w ∈ ws, ∃ t y : ℕ, t < w.R ∧ m = w.b+t ∧ m*y = x ∧ line N w t y) ∧
    (∀ v, visits N D ws v →
      2*(L+1)*ws.length + 5*ws.length + v.length ≤
      (2*(L+1)+5)*(L*H) + (D+1)*(L^(2^s)*U))


/-- Closed lower, open upper endpoint for the superlevel set
    T*m ≥ a*m² + K, within [0,Z). -/
def window (Z a T K : ℕ) : ℕ × ℕ :=
  if a = 0 then
    if T = 0 then ((if K = 0 then 0 else Z), Z)
    else ((K+T-1)/T,Z)
  else if T*T < 4*a*K then (0,0)
  else
    let r := Nat.sqrt (T*T-4*a*K)
    ((T-r+2*a-1)/(2*a),min Z ((T+r)/(2*a)+1))

def residue (a q T : ℕ) := ((Nat.gcdA a q * (T:ℤ)) % (q:ℤ)).toNat

/-- Emit a congruence class on [l,u) without scanning rejected offsets. -/
def progression (l u q r : ℕ) :=
  let j := (l+q-1-r)/q
  let k := (u+q-1-r)/q
  (List.range' j (k-j)).map fun i => r+q*i

def offsets (N D : ℕ) (w : Block) (T : ℕ) :=
  let Z := min (w.b+w.R) (T/(w.a+w.q)+1)
  let p := window Z w.a T (w.q*N)
  let q := window Z w.a T (w.q*(N+D+1))
  let l := max w.b p.1
  let r := residue w.a w.q T
  progression l (min p.2 q.1) w.q r ++
    progression (max l (max q.1 q.2)) p.2 w.q r

def emit (N D : ℕ) (w : Block) (j : ℕ) :=
  let h := N*w.q/w.b+j
  if h = 0 then [] else
    let T := h-1+w.a*w.b
    (offsets N D w T).map fun m => (m*((T-w.a*m)/w.q),m)

def records (N D H L : ℕ) :=
  (blocks N H L).flatMap fun w => (List.range 5).flatMap (emit N D w)

/-- A streaming event reads the sieved residual at x. A successful
    divisibility test writes this factor pair into the output slot. -/
def updates (N D H L : ℕ) (r : ℕ → ℕ) :=
  ((records N D H L).filter fun z => decide (z.2 ∣ r z.1)).map
    fun z => (z.1,z.2,r z.1 / z.2)

/-- Word-operation budgets. The initial sieve and output use linear
    work per input slot per bit. Each block gets a logarithmic budget
    for approximation and five range computations. The last term bills
    every emitted point, including unsuccessful divisibility tests. -/
def charge (N D H L : ℕ) : ℕ :=
  10*(L+1)*(H+D+1) + 100*(L+1)*(blocks N H L).length + 10*(records N D H L).length

def algorithm : Prop :=
  ∀ N D H L s U : ℕ, 0 < N → 0 < H → D ≤ H → N+D ≤ H^3 →
    N+D < 2^L → 0 < s → N+D ≤ U^s →
    visits N D (blocks N H L) (records N D H L) ∧
    charge N D H L ≤
      10*(L+1)*(H+D+1) + 100*(L+1)*(L*H) + 10*((D+1)*(L^(2^s)*U)) ∧
    ∀ (r : ℕ → ℕ) (x : ℕ), N ≤ x → x ≤ N+D → r x ∣ x →
      (∀ p : ℕ, p.Prime → p ∣ r x → H < p) →
      (∀ m y, (x,m,y) ∈ updates N D H L r →
        m.Prime ∧ (y = 1 ∨ y.Prime) ∧ m*y = r x) ∧
      ((¬ ∃ m y, (x,m,y) ∈ updates N D H L r) → r x = 1 ∨ (r x).Prime)

/-- Compare with one read per stored prime through floor(sqrt N).
    A concrete infinite range, with factor 2^t to spare. -/
def comparison : Prop :=
  ∀ t N D : ℕ, 0 < t →
    let L := 48*t+1
    let H := 2^(16*t+1)
    1024*(L+1)^258 < 2^t →
    2^(48*t) ≤ N → N+D < 2^L → D+1 ≤ H →
    ∀ ps : List ℕ, (∀ p, p ∈ ps ↔ p.Prime ∧ p*p ≤ N) →
      2^t * charge N D H L < ps.length

theorem main : recovery ∧ speed ∧ algorithm ∧ comparison := by sorry

end OMA.S_mo_41725
