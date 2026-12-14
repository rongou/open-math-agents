import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Module.Prod

/-!
MathOverflow 198084. An exact decision test for each reflection word,
hence also a semidecision procedure for unrestricted reachability.
A mirror is the open segment from base to base+(dx,dy). Intermediate
contacts are transverse. Segment endpoints are transparent. An open
leg overlapping the interior of a mirror is obstructed.
-/
namespace OMA.S_mo_198084
noncomputable section
abbrev Pt := ℝ × ℝ

structure Mirror where
  base : Pt
  dx : ℝ
  dy : ℝ
  nz : dx*dx + dy*dy ≠ 0

def slope (m : Mirror) (v : Pt) := m.dx*v.2 - m.dy*v.1
def side (m : Mirror) (x : Pt) := slope m (x-m.base)
def along (m : Mirror) (x : Pt) :=
  m.dx*(x-m.base).1 + m.dy*(x-m.base).2
def inside (m : Mirror) (x : Pt) : Prop :=
  side m x = 0 ∧ 0 < along m x ∧ along m x < m.dx*m.dx + m.dy*m.dy

def normal (m : Mirror) : Pt :=
  (2 / (m.dx*m.dx + m.dy*m.dy)) • (-m.dy,m.dx)
def bounce (m : Mirror) (v : Pt) := v - slope m v • normal m
def reflect (m : Mirror) (x : Pt) := x - side m x • normal m

def fraction (m : Mirror) (x y : Pt) := -side m x / slope m (y-x)
def contact (m : Mirror) (x y : Pt) := x + fraction m x y • (y-x)

/-- Open segment intersection, including the collinear overlap test. -/
def obstructs (m : Mirror) (x y : Pt) : Prop :=
  if slope m (y-x) = 0 then
    side m x = 0 ∧ 0 < max (along m x) (along m y) ∧
      min (along m x) (along m y) < m.dx*m.dx + m.dy*m.dy
  else 0 < fraction m x y ∧ fraction m x y < 1 ∧ inside m (contact m x y)

def freeLeg (ms : List Mirror) (x y : Pt) := ∀ m ∈ ms, ¬ obstructs m x y

/-- Local optical law with arbitrary positive travel times. -/
def follows (ms : List Mirror) (t : Pt) : List Mirror → Pt → Pt → Prop
  | [], x, v => x ≠ t ∧ freeLeg ms x t ∧ ∃ d : ℝ, 0 < d ∧ t = x + d • v
  | m :: w, x, v => m ∈ ms ∧ side m x ≠ 0 ∧
      ∃ (z : Pt) (d : ℝ), 0 < d ∧ z = x + d • v ∧ inside m z ∧
        freeLeg ms x z ∧ follows ms t w z (bounce m v)

def imageOf (t : Pt) : List Mirror → Pt
  | [] => t
  | m :: w => reflect m (imageOf t w)

/-- No unknown intermediate positions, angles or times. -/
def test (ms : List Mirror) (t : Pt) : List Mirror → Pt → Prop
  | [], x => x ≠ t ∧ freeLeg ms x t
  | m :: w, x =>
    let y := reflect m (imageOf t w)
    let z := contact m x y
    m ∈ ms ∧ side m x ≠ 0 ∧ 0 < fraction m x y ∧ fraction m x y < 1 ∧
      inside m z ∧ freeLeg ms x z ∧ test ms t w z

def words (ms : List Mirror) : Nat → List (List Mirror)
  | 0 => [[]]
  | k+1 => [] :: ms.flatMap (fun m => (words ms k).map (m :: ·))

def boundedTest : Prop :=
    ∀ (ms : List Mirror) (s t : Pt) (w : List Mirror),
      (∀ v : Pt, follows ms t w s v ↔
        test ms t w s ∧ ∃ D : ℝ, 0 < D ∧ imageOf t w = s + D • v) ∧
      (test ms t w s ↔ ∃ v : Pt, follows ms t w s v) ∧
      (∀ k : Nat, (∃ u ∈ words ms k, test ms t u s) ↔
        ∃ (u : List Mirror) (v : Pt), u.length ≤ k ∧ follows ms t u s v)

/-- The gap at each end of the horizontal mirror has width one. -/
def height (n : Nat) : ℝ := 4*((n : ℝ)+1)


def wall (n : Nat) (x : ℝ) : Mirror :=
  ⟨(x,0),0,height n,by
    rw [zero_mul,zero_add]
    have hp : 0 < height n := mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    exact (mul_pos hp hp).ne' ⟩
def gate : Mirror := ⟨(1,1),2,0,by
  rw [zero_mul,add_zero]
  exact (mul_pos zero_lt_two zero_lt_two).ne'⟩
def corridor (n : Nat) := [wall n 0,wall n 4,gate]
def target (n : Nat) : Pt := (2,height n)

def prior : Prop := boundedTest ∧
    ∀ n : Nat, ∀ k : Nat,
      ((∃ w ∈ words (corridor n) k, test (corridor n) (target n) w (2,0)) ↔ n+1 ≤ k)

/-- A gap encodes a forbidden residue r modulo p, measured from the top. -/
def hole (M p r : Nat) (a : ℝ) : Prop :=
  |4*(p:ℝ)*(4*M-a) - 4*(4*M + 2*((p:ℝ)-2*r))| ≤ 4

def openWall (M B : Nat) (F : List (Nat × Nat)) (a : ℝ) : Prop :=
  0 < a ∧ 2*(M:ℝ) < (4*M-a)*B ∧ ∀ d ∈ F, ¬ hole M d.1 d.2 a

def vertical (m : Mirror) : Prop :=
  m.dx = 0 ∧ m.dy ≠ 0 ∧ (m.base.1 = 0 ∨ m.base.1 = 4)

def layout (ms : List Mirror) (ok : ℝ → Prop) : Prop :=
  gate ∈ ms ∧ (∀ m ∈ ms, m = gate ∨ vertical m) ∧
  ∀ x a : ℝ, x = 0 ∨ x = 4 →
    (ok a ↔ ∃ m ∈ ms, vertical m ∧ inside m (x,a))

def gapReduction : Prop :=
  ∀ (M B : Nat) (F : List (Nat × Nat)) (ms : List Mirror),
    0 < M → M < B → 2*B < 3*M →
    (∀ d ∈ F, 1 < d.1 ∧ d.2 < d.1 ∧ 4*(B-M)*d.1 < M) →
    layout ms (openWall M B F) →
    ((∃ (w : List Mirror) (v : Pt), follows ms (2,4*(M:ℝ)) w (2,0) v) ↔
      ∃ m : Nat, M ≤ m ∧ m < B ∧ ∀ d ∈ F, m % d.1 ≠ d.2)

theorem main : prior ∧ gapReduction := by sorry
end
end OMA.S_mo_198084
