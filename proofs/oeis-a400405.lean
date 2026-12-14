import OMAStatements.S_oeis_a400405

/-!
# Deterministic Fibonacci growth for all binary vectors, in order

We compare a concatenation of dyadic batches with the mean logarithmic growth of a
uniform finite word.  The free-product estimates below bound cancellations across
batch boundaries.  A homogeneous potential with integer-certified coefficients bounds
the mean growth.  The last section extracts the batches from the actual definition of
A076478, retaining the padding zeros, and uses the seed (0,1).
-/


/-!
The reverse matching obstruction for consecutive fixed-width suffixes, in any group.
This file makes no appeal to the original open declaration.
-/
namespace OrbitSuffix

variable {G : Type*} [Group G] (a b : G)

/-- Word of the low k binary digits, most significant first, including padding zeros. -/
def word : ℕ → ℕ → G
  | 0, _ => 1
  | k + 1, j => word k (j / 2) * (if j % 2 = 0 then a else b)

theorem evenWord (k n : ℕ) : word a b (k + 1) (2 * n) = word a b k n * a := by
  rw [word, if_pos (show 2 * n % 2 = 0 by omega), show 2 * n / 2 = n by omega]

theorem oddWord (k n : ℕ) : word a b (k + 1) (2 * n + 1) = word a b k n * b := by
  rw [word, if_neg (show (2 * n + 1) % 2 ≠ 0 by omega), show (2 * n + 1) / 2 = n by omega]

def step (k n : ℕ) := word a b k (n + 1) * (word a b k n)⁻¹

theorem evenStep (k n : ℕ) :
    step a b (k + 1) (2 * n) = word a b k n * (b * a⁻¹) * (word a b k n)⁻¹ := by
  rw [step, oddWord, evenWord]
  group

theorem carryStep (k n : ℕ) :
    step a b (k + 2) (4 * n + 1) =
      word a b k n * (b * a * (a * b)⁻¹) * (word a b k n)⁻¹ := by
  rw [step, show 4 * n + 1 + 1 = 2 * (2 * n + 1) by omega,
    show 4 * n + 1 = 2 * (2 * n) + 1 by omega]
  rw [evenWord, oddWord a b k, oddWord a b (k + 1), evenWord]
  group

theorem separate {x : G} (hx : b * x * b⁻¹ ≠ a * x * a⁻¹) (w : G) :
    w * b * x * (w * b)⁻¹ ≠ w * a * x * (w * a)⁻¹ := by
  intro he
  apply hx
  have h := congrArg (fun z ↦ w⁻¹ * z * w) he
  group at h
  simpa only [zpow_neg_one] using h

/-- A pair of even lower endpoints for consecutive suffixes. -/
theorem differEven (h : b * (b * a⁻¹) * b⁻¹ ≠ a * (b * a⁻¹) * a⁻¹) (r n : ℕ) :
    step a b (r + 2) (4 * n + 2) ≠ step a b (r + 2) (4 * n) := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by omega, show 4 * n = 2 * (2 * n) by omega]
  rw [evenStep, evenStep, oddWord, evenWord]
  exact separate a b h _

/-- A pair of lower endpoints whose low bits each undergo the carry 01 to 10. -/
theorem differCarry (h : b * (b * a * (a * b)⁻¹) * b⁻¹ ≠ a * (b * a * (a * b)⁻¹) * a⁻¹)
    (r n : ℕ) :
    step a b (r + 3) (8 * n + 5) ≠ step a b (r + 3) (8 * n + 1) := by
  rw [show 8 * n + 5 = 4 * (2 * n + 1) + 1 by omega,
    show 8 * n + 1 = 4 * (2 * n) + 1 by omega]
  rw [carryStep, carryStep, oddWord, evenWord]
  exact separate a b h _

theorem quotient {u v x y A B : G} (hu : u = A * x⁻¹ * B) (hv : v = A * y⁻¹ * B) :
    x * y⁻¹ = B * (u⁻¹ * v) * B⁻¹ := by
  rw [hu, hv]
  group

/-- No fixed two-sided translate of an inverse sequence can agree for twenty steps. -/
theorem noReverse
    (he : b * (b * a⁻¹) * b⁻¹ ≠ a * (b * a⁻¹) * a⁻¹)
    (hc : b * (b * a * (a * b)⁻¹) * b⁻¹ ≠ a * (b * a * (a * b)⁻¹) * a⁻¹)
    (r u s : ℕ) (hs : 19 ≤ s) (A B : G)
    (h : ∀ t < 20, word a b (r + 3) (u + t) = A * (word a b (r + 3) (s - t))⁻¹ * B) :
    False := by
  have eq (t : ℕ) (ht : t ≤ 18) (ht' : (u + t) % 2 = 0) :
      step a b (r + 3) (s - t - 1) = B * (a⁻¹ * b) * B⁻¹ := by
    rw [step, show s - t - 1 + 1 = s - t by omega, show s - t - 1 = s - (t + 1) by omega,
      quotient (h t (by omega)) (h (t + 1) (by omega))]
    let n := (u + t) / 2
    rw [show u + (t + 1) = 2 * n + 1 by dsimp [n]; omega,
      show u + t = 2 * n by dsimp [n]; omega, evenWord, oddWord]
    group
  let z := s - u % 2 - 1
  have hz : z ≥ 17 := by dsimp [z]; omega
  have rangeEq (i : ℕ) (hi : z ≤ i + 14) (hi' : i ≤ z) (hp : i % 2 = z % 2) :
      step a b (r + 3) i = B * (a⁻¹ * b) * B⁻¹ := by
    dsimp [z] at *
    convert eq (s - i - 1) (by omega) (by omega) using 2
    omega
  by_cases heven : z % 2 = 0
  · apply differEven a b he (r + 1) ((z - 2) / 4)
    exact (rangeEq _ (by omega) (by omega) (by omega)).trans
      (rangeEq _ (by omega) (by omega) (by omega)).symm
  · apply differCarry a b hc r ((z - 5) / 8)
    exact (rangeEq _ (by omega) (by omega) (by omega)).trans
      (rangeEq _ (by omega) (by omega) (by omega)).symm

end OrbitSuffix

namespace OrbitSuffix

/-- The two factors in the normal form for the sign matrices. -/
abbrev factors (i : Bool) := Multiplicative (ZMod (if i then 2 else 3))

abbrev Letters := Monoid.CoprodI factors

def rot : Letters := Monoid.CoprodI.of (i := false) (Multiplicative.ofAdd 1)
def flip : Letters := Monoid.CoprodI.of (i := true) (Multiplicative.ofAdd 1)

def negBit : Letters := rot
def posBit : Letters := flip * rot

theorem distinctEven :
    posBit * (posBit * negBit⁻¹) * posBit⁻¹ ≠
    negBit * (posBit * negBit⁻¹) * negBit⁻¹ := by
  decide +kernel

theorem distinctCarry :
    posBit * (posBit * negBit * (negBit * posBit)⁻¹) * posBit⁻¹ ≠
    negBit * (posBit * negBit * (negBit * posBit)⁻¹) * negBit⁻¹ := by
  decide +kernel

theorem signNoReverse (r u s : ℕ) (hs : 19 ≤ s) (A B : Letters)
    (h : ∀ t < 20, word negBit posBit (r + 3) (u + t) =
      A * (word negBit posBit (r + 3) (s - t))⁻¹ * B) :
    False :=
  noReverse negBit posBit distinctEven distinctCarry r u s hs A B h

end OrbitSuffix

/-!
A group-valued prefix path records the product through a given syllable cut.
Within a core all increments are independent of the copy. Comparing two paths
along a common interval forces their cuts to fall at the same relative offset.
-/

namespace OrbitSuffix
namespace Overlap

abbrev Path := ℕ → Letters

/-- Group increment over a subpath of length h. -/
def inc (P : Path) (i h : ℕ) := (P i)⁻¹ * P (i + h)

/-- At the tested scale no two equal subpaths occur inside this reduced core. -/
def Unique (C : Path) (U h : ℕ) : Prop :=
  ∀ i j, i + h ≤ 9000 * U → j + h ≤ 9000 * U → inc C i h = inc C j h → i = j

theorem increment {P C : Path} {s U i h : ℕ}
    (hp : ∀ t ≤ 9000 * U, P (s + t) = P s * C t) (hi : i + h ≤ 9000 * U) :
    inc P (s + i) h = inc C i h := by
  rw [inc, inc, Nat.add_assoc, hp (i + h) hi, hp i (by omega)]
  group

/-- Common relative offsets turn two bridge relations into a reverse progression. -/
theorem obstruction (P : Path) (p q : ℕ → ℕ) (r u s : ℕ) (hs : 19 ≤ s)
    (A B A' B' C D : Letters)
    (hfix : ∀ j < 21, P (p j) * C = P (q j) * D)
    (hfor : ∀ j < 20, (P (p j))⁻¹ * P (p (j + 1)) =
      A * word negBit posBit (r + 3) (u + j) * B)
    (hback : ∀ j < 20, (P (q j))⁻¹ * P (q (j + 1)) =
      A' * (word negBit posBit (r + 3) (s - j))⁻¹ * B') : False := by
  let W := D * C⁻¹
  have h (j : ℕ) (hj : j < 21) : P (p j) = P (q j) * W := by
    unfold W
    rw [← mul_assoc, ← hfix j hj, mul_inv_cancel_right]
  apply signNoReverse r u s hs (A⁻¹ * W⁻¹ * A') (B' * W * B⁻¹)
  intro j hj
  have he : A * word negBit posBit (r + 3) (u + j) * B =
      W⁻¹ * (A' * (word negBit posBit (r + 3) (s - j))⁻¹ * B') * W := by
    rw [← hfor j hj, ← hback j hj, h j (by omega), h (j + 1) (by omega)]
    group
  calc
    _ = A⁻¹ * (A * word negBit posBit (r + 3) (u + j) * B) * B⁻¹ := by group
    _ = _ := by rw [he]; group

theorem align (P C D : Path) (p q : ℕ → ℕ) (U h : ℕ) (hlen : h ≤ U)
    (hnear : p 0 ≤ q 0 + 6000 * U) (hnearr : q 0 ≤ p 0 + 6000 * U)
    (hdrift : ∀ j < 21, p j + q 0 ≤ q j + p 0 + 40 * U)
    (hdriftr : ∀ j < 21, q j + p 0 ≤ p j + q 0 + 40 * U)
    (hcore : ∀ j < 21, ∀ t ≤ 9000 * U, P (p j + t) = P (p j) * C t)
    (hcore' : ∀ j < 21, ∀ t ≤ 9000 * U, P (q j + t) = P (q j) * D t)
    (hu : Unique D U h) :
    ∃ i i', ∀ j < 21, P (p j) * C i = P (q j) * D i' := by
  let i := q 0 - p 0 + 1000 * U
  let t := fun j ↦ p j + i - q j
  have hi : i + h ≤ 9000 * U := by dsimp [i]; omega
  have ht (j : ℕ) (hj : j < 21) : p j + i = q j + t j ∧ t j + h ≤ 9000 * U := by
    have h1 := hdrift j hj
    have h2 := hdriftr j hj
    dsimp [t, i]
    omega
  have he (j : ℕ) (hj : j < 21) : inc D (t j) h = inc C i h := by
    rw [← increment (hcore' j hj) (ht j hj).2, ← (ht j hj).1, increment (hcore j hj) hi]
  refine ⟨i, t 0, ?_⟩
  intro j hj
  have e := hu (t j) (t 0) (ht j hj).2 (ht 0 (by decide)).2
    ((he j hj).trans (he 0 (by decide)).symm)
  rw [← hcore j hj i (by omega), (ht j hj).1, hcore' j hj _ (by have := ht j hj; omega), e]

/-- A regular group of repeated cores with short bridges between successive copies. -/
structure Layout (P C : Path) (p : ℕ → ℕ) (U N len : ℕ) : Prop where
  nonempty : 0 < N
  first : p 0 ≤ 100 * U
  last : len ≤ p (N - 1) + 11000 * U
  gap : ∀ i, i + 1 < N → p i + 9999 * U ≤ p (i + 1) ∧ p (i + 1) ≤ p i + 10001 * U
  core : ∀ i < N, ∀ t ≤ 9000 * U, P (p i + t) = P (p i) * C t

theorem Layout.spread {P C : Path} {p : ℕ → ℕ} {U N len : ℕ}
    (H : Layout P C p U N len) (i j : ℕ) (hj : i + j < N) :
    p i + j * (9999 * U) ≤ p (i + j) ∧ p (i + j) ≤ p i + j * (10001 * U) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he := H.gap (i + j) (by omega)
    have hi := ih (by omega)
    rw [← Nat.add_assoc, Nat.succ_mul j (9999 * U), Nat.succ_mul j (10001 * U)]
    omega

theorem Layout.locate {P C : Path} {p : ℕ → ℕ} {U N len : ℕ}
    (H : Layout P C p U N len) (x : ℕ) (hU : 0 < U) (hx : 100 * U ≤ x)
    (hend : x + 300000 * U ≤ len) :
    ∃ i, i + 20 < N ∧ x ≤ p i ∧ p i ≤ x + 10001 * U := by
  have ex : ∃ i, i < N ∧ x ≤ p i := by
    have hn := H.nonempty
    have hl := H.last
    exact ⟨N - 1, by omega, by omega⟩
  let i := Nat.find ex
  have hi : i < N ∧ x ≤ p i := Nat.find_spec ex
  have upper : p i ≤ x + 10001 * U := by
    by_cases h : i = 0
    · rw [h]
      exact H.first.trans (hx.trans (Nat.le_add_right _ _))
    have hm : ¬ (i - 1 < N ∧ x ≤ p (i - 1)) := Nat.find_min ex (by change i - 1 < i; omega)
    have hp := H.gap (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hp
    omega
  refine ⟨i, ?_, hi.2, upper⟩
  by_contra hf
  have hp := (H.spread i (N - 1 - i) (by omega)).2
  rw [show i + (N - 1 - i) = N - 1 by omega] at hp
  have hmul := Nat.mul_le_mul_right (10001 * U) (show N - 1 - i ≤ 20 by omega)
  have hl := H.last
  omega


theorem relative {P Q : Path} {a b S : ℕ}
    (he : ∀ t ≤ S, inc P a t = inc Q b t) {x y : ℕ} (hx : x ≤ S) (hy : y ≤ S) :
    (P (a + x))⁻¹ * P (a + y) = (Q (b + x))⁻¹ * Q (b + y) := by
  have h := congrArg₂ (fun u v : Letters ↦ u⁻¹ * v) (he x hx) (he y hy)
  simp only [inc, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h
  exact h

theorem Layout.window {P C : Path} {p : ℕ → ℕ} {U N len : ℕ}
    (H : Layout P C p U N len) {i a : ℕ} (hi : i + 20 < N)
    (ha : a ≤ p i) (hupper : p i ≤ a + 50000 * U)
    (j : ℕ) (hj : j < 21) :
    a ≤ p (i + j) ∧ p (i + j) ≤ a + 300000 * U ∧
    p i + j * (10000 * U) ≤ p (i + j) + 20 * U ∧
    p (i + j) ≤ p i + j * (10000 * U) + 20 * U := by
  have hp := H.spread i j (by omega)
  have hmul := Nat.mul_le_mul_right U (show j ≤ 20 by omega)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hp
  simp only [Nat.mul_comm j 9999, Nat.mul_comm j 10001, Nat.mul_assoc] at hp
  rw [← Nat.mul_assoc j 10000 U, Nat.mul_comm j 10000, Nat.mul_assoc 10000 j U]
  omega

/-- No common run of 400000 U syllables between a forward and a reversed group.
The spacings are about 10000 U, so this is the bound of 40 times the typical gap. -/
theorem noLongOverlap {P Q C D : Path} {p q : ℕ → ℕ}
    {U h N M n m : ℕ} (hU : 0 < U) (hh : h ≤ U)
    (Hp : Layout P C p U N n) (Hq : Layout Q D q U M m) (hu : Unique D U h)
    (r : ℕ) (A B E F : Letters)
    (forw : ∀ i, i + 1 < N → (P (p i))⁻¹ * P (p (i + 1)) =
      A * word negBit posBit (r + 3) i * B)
    (back : ∀ i, i + 1 < M → (Q (q i))⁻¹ * Q (q (i + 1)) =
      E * (word negBit posBit (r + 3) (M - 2 - i))⁻¹ * F)
    (a b : ℕ) (ha : a + 400000 * U ≤ n) (hb : b + 400000 * U ≤ m)
    (he : ∀ t ≤ 400000 * U, inc P a t = inc Q b t) : False := by
  obtain ⟨i, hi, hp₁, hp₂⟩ := Hp.locate (a + 20000 * U) hU (by omega) (by omega)
  obtain ⟨l, hl, hq₁, hq₂⟩ := Hq.locate (b + (p i - a) - 5000 * U) hU
    (by omega) (by omega)
  let x := fun j ↦ p (i + j) - a
  let y := fun j ↦ q (l + j) - b
  let W := fun t ↦ P (a + t)
  have xp (j : ℕ) (hj : j < 21) := Hp.window hi (by omega : a ≤ p i) (by omega) j hj
  have yq (j : ℕ) (hj : j < 21) := Hq.window hl (by omega : b ≤ q l) (by omega) j hj
  have px (j : ℕ) (hj : j < 21) : a + x j = p (i + j) := by
    exact Nat.add_sub_of_le (xp j hj).1
  have qy (j : ℕ) (hj : j < 21) : b + y j = q (l + j) := by
    exact Nat.add_sub_of_le (yq j hj).1
  have yb (j : ℕ) (hj : j < 21) : y j ≤ 300000 * U := by
    have := yq j hj
    dsimp [y]
    omega
  have hx (j : ℕ) (hj : j < 21) (t : ℕ) (ht : t ≤ 9000 * U) :
      W (x j + t) = W (x j) * C t := by
    dsimp [W]
    rw [← Nat.add_assoc, px j hj, Hp.core _ (by omega) _ ht]
  have hy (j : ℕ) (hj : j < 21) (t : ℕ) (ht : t ≤ 9000 * U) :
      W (y j + t) = W (y j) * D t := by
    have ht' := yb j hj
    have H := relative he (x := y j) (y := y j + t) (by omega) (by omega)
    rw [← Nat.add_assoc b, qy j hj, Hq.core _ (by omega) _ ht, inv_mul_cancel_left] at H
    exact (inv_mul_eq_iff_eq_mul.mp H)
  have close (j : ℕ) (hj : j < 21) : x j + y 0 ≤ y j + x 0 + 40 * U ∧
      y j + x 0 ≤ x j + y 0 + 40 * U := by
    have := xp j hj
    have := yq j hj
    simp only [x, y, Nat.add_zero]
    omega
  obtain ⟨c, d, hfix⟩ := align W C D x y U h hh
    (by simp only [x, y, Nat.add_zero]; omega) (by simp only [x, y, Nat.add_zero]; omega)
    (fun j hj ↦ (close j hj).1) (fun j hj ↦ (close j hj).2) hx hy hu
  apply obstruction W x y r i (M - 2 - l) (by omega) A B E F (C c) (D d) hfix
  · intro j hj
    dsimp [W]
    rw [px j (by omega), px (j + 1) (by omega), ← Nat.add_assoc]
    exact forw (i + j) (by omega)
  · intro j hj
    have := yb j (by omega)
    have := yb (j + 1) (by omega)
    dsimp [W]
    rw [relative he (x := y j) (y := y (j + 1)) (by omega) (by omega), qy j (by omega),
      qy (j + 1) (by omega), ← Nat.add_assoc, back (l + j) (by omega)]
    rw [Nat.sub_add_eq]

end Overlap
end OrbitSuffix

/-!
A cover of the current reduced word charges L per piece contained in a good
block and one per other syllable. The potential length - 2 * cost pays for
all later cancellation including one final fusion at the join.
-/

namespace OrbitSuffix
namespace Stack
open List

abbrev W := List Letters

def dual (x : W) : W := x.reverse.map (fun a ↦ a⁻¹)

@[simp] theorem dual_nil : dual [] = [] := rfl
@[simp] theorem dual_single (x : Letters) : dual [x] = [x⁻¹] := rfl
@[simp] theorem len_dual (x : W) : (dual x).length = x.length := by simp [dual]
@[simp] theorem dual_dual (x : W) : dual (dual x) = x := by simp [dual, List.map_map]
@[simp] theorem dual_append (x y : W) : dual (x ++ y) = dual y ++ dual x := by simp [dual]
@[simp] theorem dual_prod (x : W) : (dual x).prod = x.prod⁻¹ := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [show a :: x = [a] ++ x by rfl, dual_append, List.prod_append, ih, dual_single]
    simp

theorem dual_infix {x y : W} (hx : x <:+: y) : dual x <:+: dual y := by
  rcases hx with ⟨u, v, rfl⟩
  exact ⟨dual v, dual u, by simp [List.append_assoc]⟩

structure Rule (G : W → Prop) (L : ℕ) : Prop where
  sub : ∀ {x y}, x <:+: y → G y → G x
  opp : ∀ {x}, G x → G (dual x) → x.length ≤ L

inductive Cover (G : W → Prop) (L : ℕ) : W → ℕ → Prop
  | empty : Cover G L [] 0
  | free {w c} (h : Cover G L w c) (x : W) : Cover G L (w ++ x) (c + x.length)
  | mark {w c x} (h : Cover G L w c) (hx : G x) : Cover G L (w ++ x) (c + L)

variable {G : W → Prop} {L : ℕ}

/-- Trim a suffix t. If q = 1 and its inverse lies in a good block, only a
single partly removed marked piece may lose more than its saved charge.
Use q = 0 for simple prefix closure with no bound on t. -/
theorem Cover.cut (R : Rule G L) {w : W} {c q : ℕ} (hq : q ≤ 1)
    (h : Cover G L w c) {a t : W} (he : w = a ++ t)
    (hp : ∀ u, u <:+: t → G u → q * u.length ≤ q * L) :
    ∃ d, Cover G L a d ∧ d + q * t.length ≤ c + q * L := by
  have bound (u : W) : q * u.length ≤ u.length := by
    simpa using Nat.mul_le_mul_right u.length hq
  induction h generalizing a t with
  | empty =>
    have e := List.append_eq_nil_iff.mp he.symm
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨0, .empty, by simp⟩
  | @free w c h x ih =>
    rcases List.append_eq_append_iff.mp he with ⟨u, rfl, rfl⟩ | ⟨u, hw, rfl⟩
    · refine ⟨_, h.free u, ?_⟩
      rw [List.length_append]
      have := bound t
      omega
    · obtain ⟨d, hd, hb⟩ := ih hw (fun v hv ↦ hp v (hv.trans List.infix_append_left))
      refine ⟨d, hd, ?_⟩
      rw [List.length_append, Nat.mul_add]
      have := bound x
      omega
  | @mark w c x h hx ih =>
    rcases List.append_eq_append_iff.mp he with ⟨u, rfl, rfl⟩ | ⟨u, hw, rfl⟩
    · refine ⟨_, h.mark (R.sub List.infix_append_left hx), ?_⟩
      have := hp t (List.infix_refl _) (R.sub List.infix_append_right hx)
      omega
    · obtain ⟨d, hd, hb⟩ := ih hw (fun v hv ↦ hp v (hv.trans List.infix_append_left))
      refine ⟨d, hd, ?_⟩
      rw [List.length_append, Nat.mul_add]
      have b := hp x List.infix_append_right hx
      have b' : q * L ≤ L := by simpa using Nat.mul_le_mul_right L hq
      omega

theorem Cover.trim (R : Rule G L) {a t : W} {c : ℕ}
    (h : Cover G L (a ++ t) c) (ht : G (dual t)) :
    ∃ d, Cover G L a d ∧ d + t.length ≤ c + L := by
  simpa using h.cut R (q := 1) (by decide) (a := a) (t := t) rfl
    (fun _ hu hg ↦ by simpa using R.opp hg (R.sub (dual_infix hu) ht))

theorem Cover.takeLeft (R : Rule G L) {a t : W} {c : ℕ}
    (h : Cover G L (a ++ t) c) : ∃ d, Cover G L a d ∧ d ≤ c := by
  simpa using h.cut R (q := 0) (by decide) (a := a) (t := t) rfl (by simp)



/-- The two words cancel t and its reverse inverse, with at most one
additional pair x,y replaced by a single letter z. -/
def Join (w g out : W) : Prop :=
  ∃ a x t y b z : W, w = a ++ x ++ t ∧ g = dual t ++ (y ++ b) ∧ out = a ++ z ++ b ∧
    x.length ≤ 1 ∧ y.length ≤ 1 ∧ z.length ≤ 1 ∧ z.length ≤ x.length + y.length ∧
    x.prod * y.prod = z.prod

theorem Join.prod {w g out : W} (h : Join w g out) : out.prod = w.prod * g.prod := by
  rcases h with ⟨a, x, t, y, b, z, rfl, rfl, rfl, -, -, -, -, he⟩
  simp only [List.prod_append, dual_prod, ← he]
  group

theorem Join.length_le {w g out : W} (h : Join w g out) :
    out.length ≤ w.length + g.length := by
  rcases h with ⟨a, x, t, y, b, z, rfl, rfl, rfl, -, -, -, hz, -⟩
  simp only [List.length_append, len_dual]
  omega

section
open scoped Classical

/-- The budget of a bad word is proportional to its whole length.
For a good one it only depends on the forbidden overlap scale. -/
noncomputable def budget (G : W → Prop) (L : ℕ) (g : W) : ℕ :=
  if G g then 4 * L + 4 else 2 * g.length + 4

theorem charge (R : Rule G L) {w g out : W} {c : ℕ} (h : Cover G L w c)
    (hj : Join w g out) :
    ∃ d, Cover G L out d ∧
      w.length + g.length + 2 * d ≤ out.length + 2 * c + budget G L g := by
  rcases hj with ⟨a, x, t, y, b, z, rfl, rfl, rfl, hx, hy, hz, -, -⟩
  unfold budget
  split_ifs with hg
  · obtain ⟨c', hc, ht⟩ := h.trim R (R.sub List.infix_append_left hg)
    obtain ⟨d, hd, hd'⟩ := hc.takeLeft R
    have hb := R.sub (List.infix_append_right.trans List.infix_append_right) hg
    refine ⟨_, (hd.free z).mark hb, ?_⟩
    simp only [List.length_append, len_dual]
    omega
  · obtain ⟨c', hc, ht⟩ := h.takeLeft R
    obtain ⟨d, hd, hd'⟩ := hc.takeLeft R
    refine ⟨_, (hd.free z).free b, ?_⟩
    simp only [List.length_append, len_dual]
    omega

end

/-- A left to right stack pass over any finite number of reduced factors. -/
inductive Pass : List W → W → Prop
  | empty : Pass [] []
  | push {blocks : List W} {w g out : W}
      (h : Pass blocks w) (hj : Join w g out) : Pass (blocks ++ [g]) out

theorem Pass.prod {blocks : List W} {out : W} (h : Pass blocks out) :
    out.prod = (blocks.map List.prod).prod := by
  induction h with
  | empty => rfl
  | push _ hj ih => simp [hj.prod, ih]

theorem Pass.total (R : Rule G L) {blocks : List W} {out : W} (h : Pass blocks out) :
    ∃ d, Cover G L out d ∧
      (blocks.map List.length).sum + 2 * d ≤ out.length + (blocks.map (budget G L)).sum := by
  induction h with
  | empty => exact ⟨_, Cover.empty, by simp⟩
  | push hp hj ih =>
    obtain ⟨c, hc, hi⟩ := ih
    obtain ⟨d, hd, he⟩ := charge R hc hj
    refine ⟨d, hd, ?_⟩
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    omega

theorem Pass.bound (R : Rule G L) {blocks : List W} {out : W} (h : Pass blocks out) :
    (blocks.map List.length).sum ≤ out.length + (blocks.map (budget G L)).sum := by
  obtain ⟨_, _, h'⟩ := h.total R
  omega


/-- The prefix path on syllables. -/
def path (w : W) : Overlap.Path := fun t ↦ (w.take t).prod

theorem inc_append (a u b : W) (t : ℕ) (ht : t ≤ u.length) :
    Overlap.inc (path (a ++ u ++ b)) a.length t = path u t := by
  unfold Overlap.inc path
  rw [List.append_assoc, List.take_append, List.take_length, Nat.sub_self, List.take_zero,
    List.append_nil, List.take_append, List.take_of_length_le (by omega : a.length ≤ a.length + t),
    Nat.add_sub_cancel_left, List.take_append_of_le_length ht, List.prod_append, inv_mul_cancel_left]

/-- These are the two explicit descriptions of the same group, read forward
or backward. The inverse side only needs uniqueness of its repeated core. -/
def Regular (r U h : ℕ) (w : W) : Prop :=
  (∃ C p N A B, Overlap.Layout (path w) C p U N w.length ∧
    ∀ i, i + 1 < N → (path w (p i))⁻¹ * path w (p (i + 1)) =
      A * word negBit posBit (r + 3) i * B) ∧
  (∃ D q M E F, Overlap.Layout (path (dual w)) D q U M (dual w).length ∧
    Overlap.Unique D U h ∧ ∀ i, i + 1 < M →
      (path (dual w) (q i))⁻¹ * path (dual w) (q (i + 1)) =
      E * (word negBit posBit (r + 3) (M - 2 - i))⁻¹ * F)

/-- Good pieces are arbitrary contiguous factors of regular groups. -/
def Piece (r U h : ℕ) (x : W) : Prop := ∃ w, x <:+: w ∧ Regular r U h w

theorem Regular.piece {r U h : ℕ} {w : W} (hw : Regular r U h w) : Piece r U h w :=
  ⟨w, List.infix_refl _, hw⟩

theorem piece_rule (r U h : ℕ) (hU : 0 < U) (hh : h ≤ U) :
    Rule (Piece r U h) (400000 * U) where
  sub := by
    rintro x y hxy ⟨w, hy, hw⟩
    exact ⟨w, hxy.trans hy, hw⟩
  opp := by
    rintro x ⟨w, ⟨a, b, hw⟩, ⟨C, p, N, A, B, Hp, forw⟩, -⟩
      ⟨z, hz, -, D, q, M, E, F, Hq, hu, back⟩
    have hz' := dual_infix hz
    rw [dual_dual] at hz'
    obtain ⟨c, d, hz''⟩ := hz'
    by_contra! hlong
    apply Overlap.noLongOverlap hU hh Hp Hq hu r A B E F forw back a.length c.length
    · rw [← hw, List.length_append, List.length_append]
      omega
    · rw [← hz'', List.length_append, List.length_append]
      omega
    · intro t ht
      rw [← hw, ← hz'', inc_append _ _ _ t (by omega), inc_append _ _ _ t (by omega)]

theorem Pass.regular_bound (r U h : ℕ) (hU : 0 < U) (hh : h ≤ U)
    {blocks : List W} {out : W} (pass : Pass blocks out) :
    (blocks.map List.length).sum ≤
      out.length + (blocks.map (budget (Piece r U h) (400000 * U))).sum :=
  pass.bound (piece_rule r U h hU hh)

end Stack
end OrbitSuffix

/-!
Concrete alternating syllable words in C3 * C2, and a stack pass on them.
-/

namespace OrbitSuffix
namespace Stack
open List

def Syll (x : Letters) : Prop := x = flip ∨ x = rot ∨ x = rot⁻¹

def Sep (x y : Letters) : Prop := ¬ (x = flip ↔ y = flip)

structure Reduced (w : W) : Prop where
  syll : ∀ x ∈ w, Syll x
  alt : w.IsChain Sep

theorem reduced_nil : Reduced [] := ⟨by simp, by simp⟩

theorem reduced_single {x : Letters} (hx : Syll x) : Reduced [x] :=
  ⟨by simpa using hx, by simp⟩

theorem Reduced.sub {x w : W} (hw : Reduced w) (hx : x <:+: w) : Reduced x :=
  by
  refine ⟨fun a ha ↦ hw.syll a (hx.subset ha), ?_⟩
  obtain ⟨u, v, rfl⟩ := hx
  exact (List.isChain_append.mp (List.isChain_append.mp hw.alt).1).2.1

theorem Reduced.app {a b : W} (ha : Reduced a) (hb : Reduced b)
    (h : ∀ x ∈ a.getLast?, ∀ y ∈ b.head?, Sep x y) : Reduced (a ++ b) := by
  refine ⟨?_, ha.alt.append hb.alt h⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha.syll x hx
  · exact hb.syll x hx

theorem Reduced.mid {a b : W} {x y : Letters} (ha : Reduced (a ++ [x]))
    (hb : Reduced (y :: b)) (h : Sep x y) : Reduced ((a ++ [x]) ++ y :: b) := by
  apply ha.app hb
  simpa [List.getLast?_append] using h

theorem Reduced.fuse {a b : W} {x y z : Letters} (ha : Reduced (a ++ [x]))
    (hb : Reduced (y :: b)) (hz : Syll z) (hxz : x = flip ↔ z = flip)
    (hyz : y = flip ↔ z = flip) : Reduced (a ++ [z] ++ b) := by
  have h₁ := (List.isChain_append.mp ha.alt).2.2
  have h₂ := ((List.isChain_append (l₁ := [y]) (l₂ := b)).mp hb.alt).2.2
  have hx : Reduced (a ++ [z]) := by
    apply (ha.sub List.infix_append_left).app (reduced_single hz)
    intro u hu v hv
    obtain rfl : z = v := by simpa using hv
    exact fun h ↦ h₁ u hu x (by simp) (h.trans hxz.symm)
  apply hx.app (hb.sub (List.infix_append_right (l₁ := [y])))
  intro u hu v hv
  obtain rfl : z = u := by simpa [List.getLast?_append] using hu
  exact fun h ↦ h₂ y (by simp) v hv (hyz.trans h)

theorem fusion {x y : Letters} (hx : Syll x) (hy : Syll y)
    (hn : ¬ Sep x y) (hne : y ≠ x⁻¹) :
    Syll (x * y) ∧ (x = flip ↔ x * y = flip) ∧ (y = flip ↔ x * y = flip) := by
  revert hn hne
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> unfold Sep Syll <;>
    decide +kernel

theorem Join.direct {a b : W} : Join a b (a ++ b) := by
  exact ⟨a, [], [], [], b, [], by simp⟩

theorem Join.cancel {a b out : W} (h : Join a b out) (x : Letters) :
    Join (a ++ [x]) (x⁻¹ :: b) out := by
  rcases h with ⟨u, s, t, v, w, z, rfl, rfl, rfl, hs, hv, hz, hlen, he⟩
  exact ⟨u, s, t ++ [x], v, w, z, by simp, by simp, rfl, hs, hv, hz, hlen, he⟩

theorem Reduced.join {a b : W} (ha : Reduced a) (hb : Reduced b) :
    ∃ out, Join a b out ∧ Reduced out := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact ⟨[] ++ b, Join.direct, hb⟩
  | append_singleton a x ih =>
    cases b with
    | nil => exact ⟨_, Join.direct, by simpa using ha⟩
    | cons y b =>
      by_cases h : Sep x y
      · exact ⟨_, Join.direct, ha.mid hb h⟩
      by_cases hne : y = x⁻¹
      · subst y
        obtain ⟨out, hj, ho⟩ := ih (ha.sub List.infix_append_left)
          (hb.sub (List.infix_append_right (l₁ := [x⁻¹])))
        exact ⟨out, hj.cancel x, ho⟩
      obtain ⟨hz, hxz, hyz⟩ := fusion (ha.syll x (by simp)) (hb.syll y (by simp)) h hne
      exact ⟨_, ⟨a, [x], [], [y], b, [x*y], by simp⟩, ha.fuse hb hz hxz hyz⟩

theorem build {blocks : List W} (hr : ∀ w ∈ blocks, Reduced w) :
    ∃ out, Pass blocks out ∧ Reduced out := by
  induction blocks using List.reverseRecOn with
  | nil => exact ⟨_, Pass.empty, reduced_nil⟩
  | append_singleton blocks g ih =>
    obtain ⟨w, hp, hw⟩ := ih (fun x hx ↦ hr x (by simp [hx]))
    obtain ⟨out, hj, ho⟩ := hw.join (hr g (by simp))
    exact ⟨out, hp.push hj, ho⟩

theorem stack_bound (r U h : ℕ) (hU : 0 < U) (hh : h ≤ U)
    {blocks : List W} (hr : ∀ w ∈ blocks, Reduced w) :
    ∃ out : W, Reduced out ∧ out.prod = (blocks.map List.prod).prod ∧
      (blocks.map List.length).sum ≤ out.length +
        (blocks.map (budget (Piece r U h) (400000 * U))).sum := by
  obtain ⟨out, hp, ho⟩ := build hr
  exact ⟨out, ho, hp.prod, hp.regular_bound r U h hU hh⟩

end Stack
end OrbitSuffix

/-!
Transfer the cancellation estimate to any subadditive log norm with a
one-sided quasi-additivity estimate on reduced concatenations.
-/

namespace OrbitSuffix
namespace Stack
open List

section
open scoped Classical

/-- Blocks failing the stated structural test are charged at full length. -/
noncomputable def bad (r U h : ℕ) (w : W) : ℕ :=
  if Regular r U h w then 0 else w.length

theorem budget_le (r U h : ℕ) (w : W) :
    budget (Piece r U h) (400000 * U) w ≤ 1600000 * U + 4 + 2 * bad r U h w := by
  unfold budget bad
  split_ifs with hp hg hg
  · omega
  · omega
  · exact (hp hg.piece).elim
  · omega

end

theorem Pass.global (r U h : ℕ) (hU : 0 < U) (hh : h ≤ U)
    {blocks : List W} {w : W} (p : Pass blocks w) :
    (blocks.map List.length).sum ≤ w.length + (1600000 * U + 4) * blocks.length +
      2 * (blocks.map (bad r U h)).sum := by
  have aux (bs : List W) :
      (bs.map (budget (Piece r U h) (400000 * U))).sum ≤
      (1600000 * U + 4) * bs.length + 2 * (bs.map (bad r U h)).sum := by
    induction bs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
      have := budget_le r U h x
      omega
  have := aux blocks
  have := p.regular_bound r U h hU hh
  omega

structure Law (F : Letters → ℝ) (loss : ℕ → ℝ) (C : ℝ) : Prop where
  cost : 0 ≤ C
  start : 0 ≤ F 1
  mono : Monotone loss
  subadd : ∀ x y, F (x * y) ≤ F x + F y
  upper : ∀ w : W, Reduced w → F w.prod ≤ (w.length + 1 : ℝ) * C
  upperInv : ∀ w : W, Reduced w → F w.prod⁻¹ ≤ (w.length + 1 : ℝ) * C
  lower : ∀ a b : W, Reduced (a ++ b) →
    F a.prod + F b.prod ≤ F (a ++ b).prod + loss b.length

variable {F : Letters → ℝ} {loss : ℕ → ℝ} {C : ℝ}

/-- A join loses at most the removed syllable count plus five, in units C,
in addition to the reduced-concatenation error for the new block. -/
theorem join_energy (law : Law F loss C) {w g out : W} (hw : Reduced w)
    (hg : Reduced g) (ho : Reduced out) (hj : Join w g out) :
    F w.prod + F g.prod + out.length * C ≤
    F out.prod + loss g.length + ((w.length : ℝ) + g.length + 5) * C := by
  rcases hj with ⟨a, x, t, y, b, z, rfl, rfl, rfl, _, _, hz, _, _⟩
  rw [List.append_assoc] at hw
  rw [← List.append_assoc] at hg
  have hleft : F (a ++ x ++ t).prod ≤ F a.prod + (((x ++ t).length : ℝ) + 1) * C := by
    rw [List.append_assoc, List.prod_append]
    exact (law.subadd _ _).trans (add_le_add le_rfl (law.upper _ (hw.sub List.infix_append_right)))
  have hright : F (dual t ++ (y ++ b)).prod ≤
      (((dual t ++ y).length : ℝ) + 1) * C + F b.prod := by
    rw [← List.append_assoc, List.prod_append]
    exact (law.subadd _ _).trans (add_le_add (law.upper _ (hg.sub List.infix_append_left)) le_rfl)
  have hmid : F a.prod ≤ F (a ++ z).prod + ((z.length : ℝ) + 1) * C := by
    calc
      _ = F ((a ++ z).prod * z.prod⁻¹) := by rw [List.prod_append, mul_inv_cancel_right]
      _ ≤ _ := (law.subadd _ _).trans
        (add_le_add le_rfl (law.upperInv _ (ho.sub (List.infix_append_right.trans List.infix_append_left))))
  have hjoin := law.lower _ _ ho
  have hmono := law.mono (show b.length ≤ (dual t ++ (y ++ b)).length by simp; omega)
  have hz' : (z.length : ℝ) ≤ 1 := by exact_mod_cast hz
  have hzC := mul_le_mul_of_nonneg_right hz' law.cost
  simp only [List.length_append, len_dual, Nat.cast_add] at hleft hright hmono ⊢
  linarith only [hleft, hright, hmid, hjoin, hmono, hzC]

def mass (bs : List W) : ℕ := (bs.map List.length).sum

noncomputable def energy (F : Letters → ℝ) (bs : List W) :=
  (bs.map (fun w ↦ F w.prod)).sum

noncomputable def accLoss (loss : ℕ → ℝ) (bs : List W) :=
  (bs.map (fun w ↦ loss w.length)).sum

theorem build_energy (law : Law F loss C) {blocks : List W} (hr : ∀ w ∈ blocks, Reduced w) :
    ∃ out, Pass blocks out ∧ Reduced out ∧
      energy F blocks + out.length * C ≤ F out.prod + accLoss loss blocks +
        ((mass blocks : ℝ) + 5 * blocks.length) * C := by
  induction blocks using List.reverseRecOn with
  | nil =>
    refine ⟨_, Pass.empty, reduced_nil, ?_⟩
    simpa [energy, accLoss, mass] using law.start
  | append_singleton blocks g ih =>
    obtain ⟨w, hp, hw, he⟩ := ih (fun x hx ↦ hr x (by simp [hx]))
    have hg := hr g (by simp)
    obtain ⟨out, hj, ho⟩ := hw.join hg
    refine ⟨out, hp.push hj, ho, ?_⟩
    have hstep := join_energy law hw hg ho hj
    simp only [mass, energy, accLoss, List.length_append, List.length_singleton, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, Nat.cast_add, Nat.cast_one] at he ⊢
    linarith only [he, hstep]

/-- A finite, deterministic log norm bound for arbitrary input blocks. -/
theorem energy_bound (law : Law F loss C) (r U h : ℕ) (hU : 0 < U) (hh : h ≤ U)
    {blocks : List W} (hr : ∀ w ∈ blocks, Reduced w) :
    energy F blocks ≤ F (blocks.map List.prod).prod + accLoss loss blocks +
      (((1600000 : ℝ) * U + 9) * blocks.length + 2 * (blocks.map (bad r U h)).sum) * C := by
  obtain ⟨out, hp, _, he⟩ := build_energy law hr
  rw [hp.prod] at he
  have hc : (mass blocks : ℝ) ≤ out.length + ((1600000 : ℝ) * U + 4) * blocks.length +
      2 * (blocks.map (bad r U h)).sum := by
    unfold mass
    exact_mod_cast hp.global r U h hU hh
  have hC := mul_le_mul_of_nonneg_right hc law.cost
  linarith only [he, hC]

end Stack
end OrbitSuffix

/-! Ordinary matrix representation. Sending b to -B makes the cube the identity. -/

namespace OrbitSuffix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def B : Mat := !![1,-1;1,0]
def D : Mat := !![1,0;0,-1]
def Up : Mat := !![1,1;1,0]
def Vp : Mat := !![0,1;1,1]

inductive Positive : ℕ → Mat → Prop
  | one : Positive 0 1
  | stepU {n P} (h : Positive n P) : Positive (n + 1) (P * Up)
  | stepV {n P} (h : Positive n P) : Positive (n + 1) (P * Vp)

def size (A : Mat) : ℤ := |A 0 0| + |A 0 1| + (|A 1 0| + |A 1 1|)

theorem B_cube : (-B) ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

theorem D_square : D ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

theorem BD : B * D = Up := by
  norm_num [B, D, Up, Matrix.mul_fin_two]

theorem BBD : B ^ 2 * D = Vp := by
  norm_num [B, D, Vp, sq, Matrix.mul_fin_two]

def cyclicRep (n : ℕ) [NeZero n] (X : Mat) (h : X ^ n = 1) :
    Multiplicative (ZMod n) →* Mat where
  toFun a := X ^ a.toAdd.val
  map_one' := by change X ^ (0 : ZMod n).val = 1; simp
  map_mul' a b := by
    change X ^ (a.toAdd + b.toAdd).val = X ^ a.toAdd.val * X ^ b.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    have e (k : ℕ) : X ^ (k % n) = X ^ k := by
      calc
        _ = X ^ (k % n + n * (k / n)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    exact e _

def factorRep : (i : Bool) → factors i →* Mat
  | false => cyclicRep 3 (-B) B_cube
  | true => cyclicRep 2 D D_square

def rep : Letters →* Mat := Monoid.CoprodI.lift factorRep

noncomputable def logSize (g : Letters) : ℝ := Real.log (size (rep g) : ℝ)

@[simp] theorem rep_rot : rep rot = -B := by
  rw [rep, rot, Monoid.CoprodI.lift_of]
  change (-B) ^ (1 : ZMod 3).val = -B
  rw [ZMod.val_one, pow_one]

@[simp] theorem rep_rot_inv : rep rot⁻¹ = B ^ 2 := by
  rw [show rot⁻¹ = rot * rot by decide +kernel, map_mul, rep_rot, neg_mul_neg, sq]

@[simp] theorem rep_flip : rep flip = D := by
  rw [rep, flip, Monoid.CoprodI.lift_of]
  change D ^ (1 : ZMod 2).val = D
  rw [ZMod.val_one, pow_one]

def encode (i : ℕ) : Letters := if i = 1 then posBit else negBit

def stream (digit : ℕ → ℕ) : ℕ → Letters
  | 0 => 1
  | n + 1 => stream digit n * encode (digit n)

theorem rep_encode (i : ℕ) :
    rep (encode i) = !![-1,1;if i = 1 then 1 else -1,0] := by
  unfold encode posBit negBit
  split_ifs <;> simp only [map_mul, rep_flip, rep_rot] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [D, B, Matrix.mul_apply, Fin.sum_univ_two]

theorem stream_rec (digit : ℕ → ℕ) (f : ℕ → ℤ) (i : Fin 2) (s : ℤ)
    (h0 : (1 : Mat) i 0 = s * (-f 1)) (h1 : (1 : Mat) i 1 = s * f 0)
    (step : ∀ n, f (n + 2) = f (n + 1) + (if digit n = 1 then f n else -f n)) (n : ℕ) :
    rep (stream digit n) i 0 = (-1 : ℤ)^n * s * (-f (n + 1)) ∧
      rep (stream digit n) i 1 = (-1 : ℤ)^n * s * f n := by
  induction n with
  | zero => simpa [stream] using And.intro h0 h1
  | succ n ih =>
    rw [stream, map_mul, rep_encode, step n, pow_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
    split_ifs <;> constructor <;> norm_num <;> ring

end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open List

/-- The core matrix is a nonnegative product. The optional left D and
right B-power are determined by the endpoint factors. -/
structure Form (w : W) (e j s : ℕ) (u : ℤ) (P : Mat) : Prop where
  small : e < 2
  small' : j < 3
  count : s ≤ w.length
  sign : |u| = 1
  core : Positive s P
  matrix : rep w.prod = u • (D ^ e * P * B ^ j)
  front : e = 1 ↔ w.head? = some flip
  back : j = 0 ↔ w.getLast? = some flip ∨ w = []

theorem form_nil : Form [] 0 0 0 1 1 := by
  constructor <;> simp [Positive.one]

theorem form_flip : Form [flip] 1 0 0 1 1 := by
  constructor <;> simp [Positive.one]

theorem head_snoc (w : W) (x : Letters) (h : w ≠ [] ∨ x ≠ flip) :
    (w ++ [x]).head? = some flip ↔ w.head? = some flip := by
  cases w with
  | nil => simp at h; simp [h]
  | cons => simp

theorem Reduced.form {w : W} (hw : Reduced w) :
    ∃ e j s u P, Form w e j s u P := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨_, _, _, _, _, form_nil⟩
  | append_singleton w x ih =>
    obtain ⟨e, j, s, u, P, hf⟩ := ih (hw.sub List.infix_append_left)
    have hend : ∀ y, w.getLast? = some y → Sep y x := fun y hy ↦
      (List.isChain_append.mp hw.alt).2.2 y hy x (by simp)
    have hj := hf.small'
    have hc := hf.count
    by_cases hflip : x = flip
    · subst x
      by_cases hem : w = []
      · subst w
        exact ⟨_, _, _, _, _, form_flip⟩
      have hne : j ≠ 0 := by
        intro h
        have he := (hf.back.mp h).resolve_right hem
        exact hend _ he Iff.rfl
      have p : j = 1 ∨ j = 2 := by omega
      rcases p with rfl | rfl
      · refine ⟨e, 0, s + 1, u, P * Up, hf.small, by decide, by simpa, hf.sign,
          hf.core.stepU, ?_, ?_, ?_⟩
        · simp only [List.prod_append, List.prod_singleton, map_mul, rep_flip, hf.matrix,
            pow_one, pow_zero, mul_one, smul_mul_assoc, mul_assoc, BD]
        · rw [head_snoc _ _ (.inl hem)]
          exact hf.front
        · simp [List.getLast?_append]
      · refine ⟨e, 0, s + 1, u, P * Vp, hf.small, by decide, by simpa, hf.sign,
          hf.core.stepV, ?_, ?_, ?_⟩
        · simp only [List.prod_append, List.prod_singleton, map_mul, rep_flip, hf.matrix,
            pow_zero, mul_one, smul_mul_assoc, mul_assoc, BBD]
        · rw [head_snoc _ _ (.inl hem)]
          exact hf.front
        · simp [List.getLast?_append]
    have hj0 : j = 0 := by
      apply hf.back.mpr
      cases h : w.getLast? with
      | none => exact .inr (List.getLast?_eq_none_iff.mp h)
      | some y =>
        have hy : y = flip := by
          by_contra hne
          exact hend y h (iff_of_false hne hflip)
        rw [hy]
        exact .inl rfl
    subst j
    have hfront := head_snoc w x (.inr hflip)
    rcases (hw.syll x (by simp)).resolve_left hflip with rfl | rfl
    · refine ⟨e, 1, s, -u, P, hf.small, by decide, by simp; omega, by simp [hf.sign],
        hf.core, ?_, hf.front.trans hfront.symm, ?_⟩
      · simp [hf.matrix, mul_assoc]
      · simp [List.getLast?_append, hflip]
    · refine ⟨e, 2, s, u, P, hf.small, by decide, by simp; omega, hf.sign,
        hf.core, ?_, hf.front.trans hfront.symm, ?_⟩
      · simp [hf.matrix, mul_assoc]
      · simp [List.getLast?_append, hflip]

end Stack
end OrbitSuffix

/-! Norm estimates for the integral representation. -/

namespace OrbitSuffix

theorem size_nonneg (P : Mat) : 0 ≤ size P := by unfold size; positivity
@[simp] theorem size_one : size 1 = 2 := by norm_num [size]
@[simp] theorem size_B : size B = 3 := by norm_num [size, B]
@[simp] theorem size_D : size D = 2 := by norm_num [size, D]
@[simp] theorem size_BB : size (B ^ 2) = 3 := by norm_num [size, sq, B, Matrix.mul_fin_two]
@[simp] theorem size_neg (P : Mat) : size (-P) = size P := by simp [size]

theorem size_sign (u : ℤ) (hu : |u| = 1) (P : Mat) : size (u • P) = size P := by
  simp only [size, Matrix.smul_apply, smul_eq_mul, abs_mul, hu, one_mul]

theorem size_mul (P Q : Mat) : size (P * Q) ≤ size P * size Q := by
  have cell (i j : Fin 2) :
      |(P * Q) i j| ≤ |P i 0| * |Q 0 j| + |P i 1| * |Q 1 j| := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, ← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  have c₁ : 0 ≤ (|P 0 0| + |P 1 0|) * (|Q 1 0| + |Q 1 1|) := by positivity
  have c₂ : 0 ≤ (|P 0 1| + |P 1 1|) * (|Q 0 0| + |Q 0 1|) := by positivity
  unfold size
  linarith only [cell 0 0, cell 0 1, cell 1 0, cell 1 1, c₁, c₂]

theorem size_rep (g : Letters) : 1 ≤ size (rep g) := by
  have h := size_mul (rep g) (rep g⁻¹)
  rw [← map_mul, mul_inv_cancel, map_one, size_one] at h
  by_contra! h'
  have he : size (rep g) = 0 := by have := size_nonneg (rep g); omega
  rw [he, zero_mul] at h
  omega

theorem size_cast_pos (g : Letters) : (0 : ℝ) < size (rep g) := by
  exact_mod_cast (show (0 : ℤ) < size (rep g) by have := size_rep g; omega)

theorem logSize_nonneg (g : Letters) : 0 ≤ logSize g := by
  exact Real.log_nonneg (by exact_mod_cast size_rep g)

theorem logSize_subadd (a b : Letters) : logSize (a * b) ≤ logSize a + logSize b := by
  unfold logSize
  rw [← Real.log_mul (size_cast_pos a).ne' (size_cast_pos b).ne']
  refine Real.log_le_log (size_cast_pos _) ?_
  rw [map_mul]
  exact_mod_cast size_mul (rep a) (rep b)

@[simp] theorem size_D_left (P : Mat) : size (D * P) = size P := by
  norm_num [size, D, Matrix.mul_apply, Fin.sum_univ_two]

theorem size_D_pow_left (P : Mat) (e : ℕ) (he : e < 2) : size (D ^ e * P) = size P := by
  interval_cases e <;> simp

theorem size_B_pow (j : ℕ) (hj : j < 3) : size (B ^ j) ≤ 3 := by
  interval_cases j <;> simp

theorem inverse_B_pow (j : ℕ) (hj : j < 3) : ∃ Q, B ^ j * Q = 1 ∧ size Q ≤ 3 := by
  have hc : B ^ 3 = -1 := by
    have h := B_cube
    rw [neg_pow, show (-1 : Mat) ^ 3 = -1 by norm_num, neg_one_mul] at h
    exact neg_eq_iff_eq_neg.mp h
  interval_cases j
  · exact ⟨1, by simp⟩
  · exact ⟨-(B ^ 2), by rw [mul_neg, ← pow_add, hc, neg_neg], by simp⟩
  · exact ⟨-(B ^ 1), by rw [mul_neg, ← pow_add, hc, neg_neg], by simp⟩

theorem size_outer (P : Mat) (e j : ℕ) (u : ℤ) (he : e < 2) (hj : j < 3) (hu : |u| = 1) :
    size (u • (D ^ e * P * B ^ j)) ≤ 3 * size P ∧
    size P ≤ 3 * size (u • (D ^ e * P * B ^ j)) := by
  rw [size_sign _ hu, mul_assoc, size_D_pow_left _ _ he]
  obtain ⟨Q, hQ, hs⟩ := inverse_B_pow j hj
  constructor
  · rw [mul_comm 3]
    exact (size_mul P _).trans (mul_le_mul_of_nonneg_left (size_B_pow j hj) (size_nonneg P))
  · have h := size_mul (P * B ^ j) Q
    rw [mul_assoc, hQ, mul_one] at h
    rw [mul_comm 3]
    exact h.trans (mul_le_mul_of_nonneg_left hs (size_nonneg _))

namespace Stack

theorem small_syll {x : Letters} (hx : Syll x) : size (rep x) ≤ 3 ∧ size (rep x⁻¹) ≤ 3 := by
  rcases hx with rfl | rfl | rfl <;> simp [show flip⁻¹ = flip by decide +kernel]

theorem small_log {x : Letters} (hx : Syll x) : logSize x ≤ 20 ∧ logSize x⁻¹ ≤ 20 := by
  have aux (g : Letters) (hg : size (rep g) ≤ 3) : logSize g ≤ 20 := by
    have h : (size (rep g) : ℝ) ≤ 3 := by exact_mod_cast hg
    exact (Real.log_le_self (size_cast_pos g).le).trans (h.trans (by norm_num))
  exact ⟨aux _ (small_syll hx).1, aux _ (small_syll hx).2⟩

theorem Reduced.upper {w : W} (hw : Reduced w) :
    logSize w.prod ≤ (w.length + 1 : ℝ) * 20 ∧
    logSize w.prod⁻¹ ≤ (w.length + 1 : ℝ) * 20 := by
  induction w with
  | nil =>
    have h : Real.log 2 ≤ 20 := (Real.log_le_self (by norm_num)).trans (by norm_num)
    simpa [logSize] using h
  | cons x w ih =>
    obtain ⟨h₁, h₂⟩ := ih (hw.sub (List.infix_append_right (l₁ := [x])))
    obtain ⟨h₃, h₄⟩ := small_log (hw.syll x (by simp))
    rw [List.prod_cons, mul_inv_rev, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith only [h₁, h₃, logSize_subadd x w.prod]
    · linarith only [h₂, h₄, logSize_subadd w.prod⁻¹ x⁻¹]

end Stack
end OrbitSuffix

/-!
# Coordinate and multiplication estimates in the positive core
-/
namespace OrbitSuffix
namespace Positive
open Matrix

variable {s t : ℕ} {P Q : Mat}

theorem append (hp : Positive s P) (hq : Positive t Q) : Positive (s+t) (P*Q) := by
  induction hq with
  | one => simpa
  | stepU _ ih => rw [← mul_assoc]; exact ih.stepU
  | stepV _ ih => rw [← mul_assoc]; exact ih.stepV

theorem tr (hp : Positive s P) : Positive s Pᵀ := by
  have a : Upᵀ = Up := by decide
  have b : Vpᵀ = Vp := by decide
  have hu : Positive 1 Up := by simpa using one.stepU
  have hv : Positive 1 Vp := by simpa using one.stepV
  induction hp with
  | one => simpa using Positive.one
  | @stepU n p _ ih =>
    rw [transpose_mul, a, Nat.add_comm]
    exact hu.append ih
  | @stepV n p _ ih =>
    rw [transpose_mul, b, Nat.add_comm]
    exact hv.append ih

private def bal (s : ℕ) (x y : ℤ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧ x ≤ ((s:ℤ)+1)*y ∧ y ≤ ((s:ℤ)+1)*x

private lemma bal_flip {x y : ℤ} (h : bal s x y) : bal s y x :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

private lemma bal_stepU {x y : ℤ} (h : bal s x y) : bal (s+1) (x+y) x := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  unfold bal
  push_cast
  refine ⟨by linarith, ha, by linarith, ?_⟩
  nlinarith [show (0:ℤ) ≤ s from by positivity]

private lemma bal_stepV {x y : ℤ} (h : bal s x y) : bal (s+1) y (x+y) := by
  rw [add_comm x y]
  exact bal_flip (bal_stepU (bal_flip h))

private lemma columns (h : Positive s P) : bal s (P 0 0 + P 1 0) (P 0 1 + P 1 1) := by
  induction h with
  | one => norm_num [bal, Matrix.one_apply]
  | stepU h ih =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [Up]
    convert bal_stepU ih using 1
    ring
  | stepV h ih =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [Vp]
    convert bal_stepV ih using 1
    ring

private lemma rows (h : Positive s P) : bal s (P 0 0 + P 0 1) (P 1 0 + P 1 1) :=
  columns h.tr

private def rowOK (s : ℕ) (x y : ℤ) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ bal s x y

private lemma rowOK_flip {x y : ℤ} (h : rowOK s x y) : rowOK s y x := by
  rcases h with h|h|h
  · exact .inr (.inl h.symm)
  · exact .inl h.symm
  · exact .inr (.inr (bal_flip h))

private lemma rowOK_stepU {x y : ℤ} (h : rowOK s x y) : rowOK (s+1) (x+y) x := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
  · exact .inr (.inl ⟨by norm_num,rfl⟩)
  · right; right; norm_num [bal]; positivity
  · exact .inr (.inr (bal_stepU h))

private lemma rowOK_stepV {x y : ℤ} (h : rowOK s x y) : rowOK (s+1) y (x+y) := by
  rw [add_comm x y]
  exact rowOK_flip (rowOK_stepU (rowOK_flip h))

private lemma coord (h : Positive s P) (i : Fin 2) : rowOK s (P i 0) (P i 1) := by
  induction h with
  | one => fin_cases i <;> norm_num [rowOK, Matrix.one_apply]
  | stepU h ih =>
    simpa [Up, Matrix.mul_apply, Fin.sum_univ_two] using rowOK_stepU ih
  | stepV h ih =>
    simpa [Vp, Matrix.mul_apply, Fin.sum_univ_two] using rowOK_stepV ih

theorem nonneg (h : Positive s P) (i j : Fin 2) : 0 ≤ P i j := by
  have hl := coord h i
  unfold rowOK bal at hl
  fin_cases j <;> simp <;> omega

theorem size_eq (h : Positive s P) : size P = P 0 0 + P 0 1 + (P 1 0 + P 1 1) := by
  simp only [size, abs_of_nonneg (h.nonneg _ _)]

theorem size_pos (h : Positive s P) : 0 < size P := by
  rw [h.size_eq]
  linarith [(rows h).1,(rows h).2.1]

theorem sumMin (h : Positive s P) (i : Fin 2) :
    size P ≤ ((s:ℤ)+2) * (P i 0 + P i 1) := by
  rw [h.size_eq]
  have hh := rows h
  fin_cases i <;> simp <;> linarith [hh.2.2.1,hh.2.2.2]

theorem entryMin (h : Positive s P) (hg : (s:ℤ)+2 < size P) (i j : Fin 2) :
    size P ≤ ((s:ℤ)+2)^2 * P i j := by
  have he := h.sumMin i
  have hh : 1 < P i 0 + P i 1 := by
    by_contra! hnot
    nlinarith [mul_le_mul_of_nonneg_left hnot (show 0 ≤ (s:ℤ)+2 by positivity)]
  have hh' : bal s (P i 0) (P i 1) := by
    have ha := coord h i
    unfold rowOK at ha
    rcases ha with ha|ha|ha <;> first | exact ha | omega
  rw [sq, mul_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  fin_cases j <;> simp <;> linarith [hh'.2.2.1,hh'.2.2.2]

theorem concat (hp : Positive s P) (hq : Positive t Q) :
    size P * size Q ≤ ((t:ℤ)+2) * size (P*Q) := by
  have h0 := mul_le_mul_of_nonneg_left (hq.sumMin 0)
    (add_nonneg (hp.nonneg 0 0) (hp.nonneg 1 0))
  have h1 := mul_le_mul_of_nonneg_left (hq.sumMin 1)
    (add_nonneg (hp.nonneg 0 1) (hp.nonneg 1 1))
  rw [hp.size_eq, (hp.append hq).size_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linarith only [h0,h1]

theorem concatU (hp : Positive s P) (hq : Positive t Q) :
    size P * size Q ≤ ((t:ℤ)+2) * size (P*Up*Q) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hq.size_pos.le) (hp.stepU.concat hq)
  rw [hp.size_eq, hp.stepU.size_eq]
  norm_num [Up, Matrix.mul_apply, Fin.sum_univ_two]
  linarith [hp.nonneg 0 0,hp.nonneg 1 0]

theorem concatV (hp : Positive s P) (hq : Positive t Q) :
    size P * size Q ≤ ((t:ℤ)+2) * size (P*Vp*Q) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hq.size_pos.le) (hp.stepV.concat hq)
  rw [hp.size_eq, hp.stepV.size_eq]
  norm_num [Vp, Matrix.mul_apply, Fin.sum_univ_two]
  linarith [hp.nonneg 0 1,hp.nonneg 1 1]

end Positive
end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open List

private theorem core_concat {P Q : Mat} {s t j e : ℕ} (hp : Positive s P) (hq : Positive t Q)
    (hj : j < 3) (he : e < 2) (h : j = 0 ↔ e = 0) :
    size P * size Q ≤ (t + 2 : ℤ) * size (P * (B ^ j * D ^ e) * Q) := by
  by_cases h0 : j = 0
  · rw [h.mp h0, h0, pow_zero, pow_zero, mul_one, mul_one]
    exact hp.concat hq
  have he1 : e = 1 := by omega
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · rw [he1, pow_one, pow_one, BD]
    exact hp.concatU hq
  · rw [he1, pow_one, BBD]
    exact hp.concatV hq

private theorem endpoint {a b : W} {e j s d k t : ℕ} {u v : ℤ} {P Q : Mat}
    (ha : Form a e j s u P) (hb : Form b d k t v Q) (h : Reduced (a ++ b))
    (hna : a ≠ []) (hnb : b ≠ []) : j = 0 ↔ d = 0 := by
  have hd := hb.small
  obtain ⟨x, hx⟩ : ∃ x, a.getLast? = some x := by
    cases he : a.getLast? with
    | none => exact (hna (List.getLast?_eq_none_iff.mp he)).elim
    | some x => exact ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, b.head? = some y := by
    cases he : b.head? with
    | none => exact (hnb (List.head?_eq_none_iff.mp he)).elim
    | some y => exact ⟨_, rfl⟩
  have hsep := (List.isChain_append.mp h.alt).2.2 x hx y hy
  have hj := ha.back
  have he := hb.front
  simp only [hna, or_false, hx, hy, Option.some.injEq] at hj he
  unfold Sep at hsep
  by_cases h' : j = 0
  · have ht : d ≠ 1 := fun h1 ↦ hsep (iff_of_true (hj.mp h') (he.mp h1))
    omega
  · have ht : d = 1 := by
      by_contra h1
      exact hsep (iff_of_false (mt hj.mpr h') (mt he.mpr h1))
    omega

theorem reduced_mul {a b : W} (hw : Reduced (a ++ b)) :
    size (rep a.prod) * size (rep b.prod) ≤ 27 * ((b.length : ℤ) + 2) * size (rep (a ++ b).prod) := by
  by_cases hna : a = []
  · subst a
    rw [List.prod_nil, map_one, size_one, List.nil_append]
    exact mul_le_mul_of_nonneg_right (by omega) (size_nonneg _)
  by_cases hnb : b = []
  · subst b
    rw [List.prod_nil, map_one, size_one, List.append_nil, mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right (by omega) (size_nonneg _)
  obtain ⟨e, j, s, u, P, ha⟩ := (hw.sub List.infix_append_left).form
  obtain ⟨d, k, t, v, Q, hb⟩ := (hw.sub List.infix_append_right).form
  let R := P * (B ^ j * D ^ d) * Q
  have hmid : size P * size Q ≤ (t + 2 : ℤ) * size R :=
    core_concat ha.core hb.core ha.small' hb.small (endpoint ha hb hw hna hnb)
  have he : rep (a ++ b).prod = (u * v) • (D ^ e * R * B ^ k) := by
    rw [List.prod_append, map_mul, ha.matrix, hb.matrix, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [R, mul_assoc]
  have hr := (size_outer R e k (u * v) ha.small hb.small' (by rw [abs_mul, ha.sign, hb.sign, mul_one])).2
  rw [← he] at hr
  have h1 : size (rep a.prod) ≤ 3 * size P := by
    rw [ha.matrix]
    exact (size_outer P e j u ha.small ha.small' ha.sign).1
  have h2 : size (rep b.prod) ≤ 3 * size Q := by
    rw [hb.matrix]
    exact (size_outer Q d k v hb.small hb.small' hb.sign).1
  have h3 : (t + 2 : ℤ) ≤ b.length + 2 := by exact_mod_cast Nat.add_le_add_right hb.count 2
  calc
    _ ≤ 3 * size P * (3 * size Q) :=
      mul_le_mul h1 h2 (size_nonneg _) (by have := size_nonneg P; positivity)
    _ = 9 * (size P * size Q) := by ring
    _ ≤ 9 * (((b.length : ℤ) + 2) * (3 * size (rep (a ++ b).prod))) :=
      mul_le_mul_of_nonneg_left
        (hmid.trans (mul_le_mul h3 hr (size_nonneg _) (by positivity))) (by norm_num)
    _ = _ := by ring

theorem log_lower {a b : W} (hw : Reduced (a ++ b)) :
    logSize a.prod + logSize b.prod ≤
      logSize (a ++ b).prod + (Real.log (b.length + 2) + 20) := by
  have h := reduced_mul hw
  have h' : (size (rep a.prod) : ℝ) * size (rep b.prod) ≤
      27 * ((b.length : ℝ) + 2) * size (rep (a ++ b).prod) := by exact_mod_cast h
  have h27 : Real.log 27 ≤ 20 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_self (show (0:ℝ) ≤ 3 by norm_num)]
  have hlog := Real.log_le_log (mul_pos (size_cast_pos _) (size_cast_pos _)) h'
  rw [Real.log_mul (size_cast_pos _).ne' (size_cast_pos _).ne',
    Real.log_mul (by positivity) (size_cast_pos _).ne',
    Real.log_mul (by norm_num) (by positivity)] at hlog
  unfold logSize
  linarith only [hlog, h27]

noncomputable def logLoss (n : ℕ) : ℝ := Real.log (n + 2) + 20

theorem logLaw : Law logSize logLoss 20 where
  cost := by norm_num
  start := logSize_nonneg _
  mono := by
    intro n m h
    apply add_le_add_left
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
  subadd := logSize_subadd
  upper _ h := h.upper.1
  upperInv _ h := h.upper.2
  lower _ _ h := log_lower h

theorem log_estimate (r U h : ℕ) (hU : 0 < U) (hh : h ≤ U)
    {blocks : List W} (hr : ∀ w ∈ blocks, Reduced w) :
    energy logSize blocks ≤ logSize (blocks.map List.prod).prod + accLoss logLoss blocks +
      (((1600000 : ℝ) * U + 9) * blocks.length + 2 * (blocks.map (bad r U h)).sum) * 20 :=
  energy_bound logLaw r U h hU hh hr

end Stack
end OrbitSuffix
namespace OrbitSuffix
open Stack
def rowSize (M : Mat) (i : Fin 2) := |M i 0| + |M i 1|

lemma rowSize_le (M : Mat) (i : Fin 2) : rowSize M i ≤ size M := by
  unfold size rowSize
  fin_cases i <;> simp <;> positivity

lemma row_abs {w : W} {e j s : ℕ} {u : ℤ} {P : Mat} (h : Form w e j s u P)
    (i k : Fin 2) : |rep w.prod i k| = |(P * B^j) i k| := by
  rw [h.matrix, mul_assoc, Matrix.smul_apply, smul_eq_mul, abs_mul, h.sign, one_mul]
  have he := h.small
  interval_cases e
  · simp
  · rw [pow_one]
    generalize P * B^j = Q
    fin_cases i <;> norm_num [D, Matrix.mul_apply, Fin.sum_univ_two]

lemma size_row_form {w : W} {e j s : ℕ} {u : ℤ} {P : Mat} (h : Form w e j s u P)
    (i : Fin 2) :
    size (rep w.prod) ≤ 3*((s:ℤ)+2)*rowSize (rep w.prod) i := by
  have hp := h.core
  have hs : size (rep w.prod) ≤ 3 * size P := by
    rw [h.matrix]
    exact (size_outer _ _ _ _ h.small h.small' h.sign).1
  have h0 := hp.nonneg i 0
  have h1 := hp.nonneg i 1
  have h2 := add_nonneg h0 h1
  have h3 : P i 0 + P i 1 ≤ rowSize (rep w.prod) i := by
    rw [rowSize, row_abs h, row_abs h]
    have hj := h.small'
    interval_cases j <;>
      norm_num [B, sq, Matrix.mul_apply, Fin.sum_univ_two, abs_of_nonneg h0, abs_of_nonneg h1,
        abs_of_nonneg h2, abs_of_nonpos (show -P i 0 + -P i 1 ≤ 0 by omega)] <;> omega
  apply hs.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hp.sumMin i).trans
    (mul_le_mul_of_nonneg_left h3 (by positivity))) (by norm_num)

lemma size_entry_form {w : W} {e j s : ℕ} {u : ℤ} {P : Mat} (h : Form w e j s u P)
    (i : Fin 2) (hg : 3*((s:ℤ)+2) < size (rep w.prod)) :
    size (rep w.prod) ≤ 3*((s:ℤ)+2)^2*|rep w.prod i 1| := by
  have hp := h.core
  have hs : size (rep w.prod) ≤ 3 * size P := by
    rw [h.matrix]
    exact (size_outer _ _ _ _ h.small h.small' h.sign).1
  have he : (s:ℤ)+2 < size P := by omega
  have h0 := hp.nonneg i 0
  have h1 := hp.nonneg i 1
  have h2 := add_nonneg h0 h1
  apply hs.trans
  rw [mul_assoc, row_abs h]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hj := h.small'
  interval_cases j
  · simpa [abs_of_nonneg h1] using hp.entryMin he i 1
  · simpa [B, Matrix.mul_apply, Fin.sum_univ_two, abs_of_nonneg h0] using hp.entryMin he i 0
  · apply (hp.entryMin he i 0).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    norm_num [B, sq, Matrix.mul_apply, Fin.sum_univ_two, abs_of_nonneg h2, abs_of_nonpos (show -P i 0 + -P i 1 ≤ 0 by omega)]
    omega

lemma short_encode (i : ℕ) : ∃ w : W, Reduced w ∧ w.prod = encode i ∧ w.length ≤ 2 := by
  unfold encode
  split
  · refine ⟨[flip,rot], ?_, by simp [posBit], by decide⟩
    constructor
    · simp [Syll]
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      unfold Stack.Sep
      decide +kernel
  · exact ⟨[rot], reduced_single (.inr (.inl rfl)), by simp [negBit], by decide⟩

def Short (n : ℕ) (g : Letters) := ∃ w : W, Reduced w ∧ w.prod = g ∧ w.length ≤ 2*n

lemma Short.extend {g : Letters} {n : ℕ} (h : Short n g) (i : ℕ) :
    Short (n+1) (g*encode i) := by
  obtain ⟨w,hw,rfl,hL⟩ := h
  obtain ⟨v,hv,hv',hV⟩ := short_encode i
  obtain ⟨z,hz,hz'⟩ := hw.join hv
  refine ⟨z,hz',hz.prod.trans (by rw [hv']),?_⟩
  have hl := hz.length_le
  omega

lemma short_one : Short 0 1 := ⟨[], reduced_nil, rfl, by decide⟩

lemma short_stream (digit : ℕ → ℕ) (n : ℕ) : Short n (stream digit n) := by
  induction n with
  | zero => exact short_one
  | succ n ih => exact ih.extend _

lemma Short.row {g : Letters} {n : ℕ} (h : Short n g) (i : Fin 2) :
    size (rep g) ≤ 3*(2*(n:ℤ)+2) * rowSize (rep g) i := by
  obtain ⟨w,hw,rfl,hL⟩ := h
  obtain ⟨e,j,s,u,P,hf⟩ := hw.form
  refine (size_row_form hf i).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have hs := hf.count
    omega
  · unfold rowSize; positivity

lemma Short.entry {g : Letters} {n : ℕ} (h : Short n g) (hn : 1 ≤ n) (i : Fin 2)
    (hg : 48*(n:ℤ)^2 < size (rep g)) :
    size (rep g) ≤ 48*(n:ℤ)^2*|rep g i 1| := by
  obtain ⟨w,hw,rfl,hL⟩ := h
  obtain ⟨e,j,s,u,P,hf⟩ := hw.form
  have hs := hf.count
  have hs' : (s:ℤ)+2 ≤ 4*n := by omega
  have hq : 3*((s:ℤ)+2)^2 ≤ 48*(n:ℤ)^2 := by
    nlinarith [sq_le_sq' (by omega : -(4*(n:ℤ)) ≤ (s:ℤ)+2) hs']
  have hsize : 3*((s:ℤ)+2) < size (rep w.prod) := by nlinarith
  exact (size_entry_form hf i hsize).trans (mul_le_mul_of_nonneg_right hq (abs_nonneg _))

end OrbitSuffix
open Filter
namespace OrbitSuffix
open Filter Real

theorem overhead_limit :
    Tendsto (fun n : ℕ ↦ log (48*(n:ℝ)^2)/(n:ℝ)) atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ log n / (n:ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ ↦ log 48 / (n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := hc.add (hlog.const_mul 2)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  ring

lemma entry_le_size (M : Mat) (i : Fin 2) : |M i 1| ≤ size M :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (rowSize_le M i)

theorem entry_limit (digit : ℕ → ℕ) (i : Fin 2) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun n : ℕ ↦ logSize (stream digit n)/(n:ℝ)) atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ |(rep (stream digit n) i 1:ℝ)| ^ ((1:ℝ)/n))
      atTop (nhds (Real.exp L)) := by
  let a (n : ℕ) : ℝ := |(rep (stream digit n) i 1:ℝ)|
  have facts : ∀ᶠ n : ℕ in atTop,
      0 < a n ∧
      logSize (stream digit n)/n - Real.log (48*(n:ℝ)^2)/n ≤ Real.log (a n)/n ∧
      Real.log (a n)/n ≤ logSize (stream digit n)/n := by
    filter_upwards [overhead_limit.eventually_lt h hL, eventually_ge_atTop 1] with n hlt hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have h48 : 0 < 48*(n:ℝ)^2 := by positivity
    have hM := size_cast_pos (stream digit n)
    have hs : 48*(n:ℝ)^2 < (size (rep (stream digit n)):ℝ) :=
      (Real.log_lt_log_iff h48 hM).mp ((div_lt_div_iff_of_pos_right hn').mp hlt)
    have hc : (size (rep (stream digit n)):ℝ) ≤ 48*(n:ℝ)^2 * a n := by
      unfold a
      exact_mod_cast (short_stream digit n).entry hn i (by exact_mod_cast hs)
    have hA : 0 < a n := pos_of_mul_pos_right (hM.trans_le hc) h48.le
    have ha : a n ≤ (size (rep (stream digit n)):ℝ) := by
      unfold a
      exact_mod_cast entry_le_size _ _
    have hl := Real.log_le_log hM hc
    rw [Real.log_mul h48.ne' hA.ne'] at hl
    refine ⟨hA, ?_, div_le_div_of_nonneg_right (Real.log_le_log hA ha) hn'.le⟩
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by unfold logSize; linarith) hn'.le
  have hl := h.sub overhead_limit
  rw [sub_zero] at hl
  have hh : Tendsto (fun n ↦ Real.log (a n)/(n:ℝ)) atTop (nhds L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h
      (facts.mono fun n h ↦ h.2.1) (facts.mono fun n h ↦ h.2.2)
  refine hh.rexp.congr' ?_
  filter_upwards [facts] with n hn
  change Real.exp (Real.log (a n) / (n:ℝ)) = a n ^ ((1:ℝ)/n)
  rw [Real.rpow_def_of_pos hn.1]
  congr 1
  ring

theorem scalar_limit (digit : ℕ → ℕ) (f : ℕ → ℤ) (i : Fin 2) (s : ℤ) (hs : |s| = 1)
    (h0 : (1 : Mat) i 0 = s * (-f 1)) (h1 : (1 : Mat) i 1 = s * f 0)
    (step : ∀ n, f (n + 2) = f (n + 1) + (if digit n = 1 then f n else -f n))
    {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun n : ℕ ↦ logSize (stream digit n)/(n:ℝ)) atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ |(f n:ℝ)| ^ ((1:ℝ)/n)) atTop (nhds (Real.exp L)) := by
  refine (entry_limit digit i hL h).congr ?_
  intro n
  have he := (stream_rec digit f i s h0 h1 step n).2
  have hs' : |(s:ℝ)| = 1 := by exact_mod_cast hs
  simp only [he, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, hs', one_mul]

end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open List

abbrev Signed := (i : Bool) × factors i

def code (x : Letters) : Signed :=
  if x = flip then ⟨true, Multiplicative.ofAdd 1⟩
  else if x = rot then ⟨false, Multiplicative.ofAdd 1⟩
  else ⟨false, Multiplicative.ofAdd (-1)⟩

def decode (z : Signed) : Letters := Monoid.CoprodI.of z.2

theorem code_ok {x : Letters} (hx : Syll x) : decode (code x) = x := by
  rcases hx with rfl | rfl | rfl <;> decide +kernel

theorem code_ne {x : Letters} (hx : Syll x) : (code x).2 ≠ 1 := by
  rcases hx with rfl | rfl | rfl <;> decide +kernel

theorem code_sep {x y : Letters} (h : Sep x y) : (code x).1 ≠ (code y).1 := by
  by_cases hx : x = flip <;> by_cases hy : y = flip
  · exact (h (iff_of_true hx hy)).elim
  · simp [code, hx, hy]; split <;> decide
  · simp [code, hx, hy]; split <;> decide
  · exact (h (iff_of_false hx hy)).elim

def liftWord {w : W} (hw : Reduced w) : Monoid.CoprodI.Word factors where
  toList := w.map code
  ne_one := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact code_ne (hw.syll x hx)
  chain_ne := (List.isChain_map _).mpr (hw.alt.imp (fun _ _ h ↦ code_sep h))

def normal (g : Letters) : W := (Monoid.CoprodI.Word.equiv g).toList.map decode

@[simp] theorem prod_normal (g : Letters) : (normal g).prod = g :=
  Monoid.CoprodI.Word.equiv.symm_apply_apply g

theorem Reduced.normal_prod {w : W} (hw : Reduced w) : normal w.prod = w := by
  have he : (liftWord hw).toList.map decode = w := by
    change (w.map code).map decode = w
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun x hx ↦ code_ok (hw.syll x hx))).trans (List.map_id _)
  have hprod : Monoid.CoprodI.Word.equiv.symm (liftWord hw) = w.prod :=
    congrArg List.prod he
  unfold normal
  rw [← hprod, Equiv.apply_symm_apply, he]

theorem normal_reduced (g : Letters) : Reduced (normal g) := by
  have ex : ∃ w : W, Reduced w ∧ w.prod = g := by
    induction g using Monoid.CoprodI.induction_on with
    | one => exact ⟨[], reduced_nil, rfl⟩
    | of i m =>
      have h : Monoid.CoprodI.of (M := factors) m = 1 ∨ Syll (Monoid.CoprodI.of (M := factors) m) := by
        cases i <;> revert m <;> unfold Syll <;> decide +kernel
      rcases h with h | h
      · exact ⟨[], reduced_nil, h.symm⟩
      · exact ⟨_, reduced_single h, List.prod_singleton⟩
    | mul a b ha hb =>
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      obtain ⟨out, hjoin, ho⟩ := hx.join hy
      exact ⟨out, ho, hjoin.prod⟩
  obtain ⟨w, hw, rfl⟩ := ex
  rw [hw.normal_prod]
  exact hw

@[simp] theorem normal_one : normal 1 = [] := reduced_nil.normal_prod

def depth (g : Letters) : ℕ := (normal g).length

theorem depth_subadd (g k : Letters) : depth (g*k) ≤ depth g + depth k := by
  obtain ⟨w, h, hw⟩ := (normal_reduced g).join (normal_reduced k)
  have e : w.prod = g * k := by simpa using h.prod
  unfold depth
  rw [← e, hw.normal_prod]
  exact h.length_le

theorem Short.depth_bound {n : ℕ} {g : Letters} (hg : Short n g) : depth g ≤ 2 * n := by
  obtain ⟨w, hw, rfl, hl⟩ := hg
  rwa [depth, hw.normal_prod]

end Stack
end OrbitSuffix
namespace OrbitSuffix
noncomputable section

def fair (f : Letters → ℝ) (n : ℕ) :=
  (∑ j ∈ Finset.range (2^n), f (word negBit posBit n j))/(2:ℝ)^n

@[simp] theorem fair_zero (f : Letters → ℝ) : fair f 0 = f 1 := by
  simp [fair,word]

theorem paired_sum (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2*m), f j =
    ∑ j ∈ Finset.range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem fair_succ (f : Letters → ℝ) (n : ℕ) :
    fair f (n+1) = fair (fun g ↦ (f (g * negBit) + f (g * posBit))/2) n := by
  unfold fair
  rw [pow_succ' (2:ℕ), paired_sum, pow_succ (2:ℝ)]
  simp only [evenWord, oddWord, ← Finset.sum_div]
  ring

theorem fair_succ' (f : Letters → ℝ) (n : ℕ) :
    fair f (n+1) =
    (fair (fun g ↦ f (g * negBit)) n + fair (fun g ↦ f (g * posBit)) n)/2 := by
  rw [fair_succ]
  simp only [fair, ← Finset.sum_div, Finset.sum_add_distrib]
  ring

theorem fair_const (b : ℝ) (n : ℕ) : fair (fun _ ↦ b) n = b := by
  simp [fair, mul_div_cancel_left₀, show (2:ℝ)^n ≠ 0 by positivity]

theorem fair_add (f g : Letters → ℝ) (n : ℕ) :
    fair (fun x ↦ f x + g x) n = fair f n + fair g n := by
  simp only [fair, Finset.sum_add_distrib, add_div]

theorem fair_le {f g : Letters → ℝ} (n : ℕ)
    (h : ∀ j, j < 2^n → f (word negBit posBit n j) ≤ g (word negBit posBit n j)) :
    fair f n ≤ fair g n := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj ↦ h j (Finset.mem_range.mp hj))
    (by positivity)

end
end OrbitSuffix

/-!
Exponential anti-concentration by a one-step weighted supermartingale.
The number of C2-syllables carries the exponential factor. The endpoint
C3-exponent carries a bounded weight correcting its local drift.
-/

namespace OrbitSuffix
namespace Stack
open List

noncomputable def tint (x : Option Letters) : ℝ :=
  if x = some rot then 7/8 else if x = some rot⁻¹ then 93/100 else 1

noncomputable def shade (w : W) : ℝ := (9/10 : ℝ) ^ w.count flip * tint w.getLast?

noncomputable def fade (g : Letters) : ℝ := shade (normal g)

theorem tint_bounds (x : Option Letters) : 7/8 ≤ tint x ∧ tint x ≤ 1 := by
  unfold tint
  split_ifs <;> norm_num

theorem shade_upper (w : W) : shade w ≤ (9/10 : ℝ) ^ w.count flip :=
  mul_le_of_le_one_right (by positivity) (tint_bounds _).2

theorem fade_bounds (g : Letters) :
    7/8 * (9/10 : ℝ) ^ (depth g) ≤ fade g ∧ fade g ≤ 1 := by
  constructor
  · unfold depth fade shade
    rw [mul_comm]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) List.count_le_length)
      (tint_bounds _).1 (by norm_num) (by positivity)
  · exact (shade_upper _).trans (pow_le_one₀ (by norm_num) (by norm_num))

@[simp] theorem fade_one : fade 1 = 1 := by simp [fade, shade, tint]

theorem flip_rot : flip ≠ rot := by decide +kernel
theorem flip_rot_inv : flip ≠ rot⁻¹ := by decide +kernel
theorem rot_rot_inv : rot ≠ rot⁻¹ := by decide +kernel

theorem tint_flip : tint (some flip) = 1 := by simp [tint, flip_rot, flip_rot_inv]
theorem tint_rot : tint (some rot) = 7 / 8 := by simp [tint]
theorem tint_rot_inv : tint (some rot⁻¹) = 93 / 100 := by simp [tint, Ne.symm rot_rot_inv]

theorem shade_flip (u : W) : shade (u ++ [flip]) = (9/10 : ℝ)^u.count flip * (9/10) := by
  simp [shade, List.getLast?_append, tint_flip, pow_succ]

theorem shade_rot (u : W) : shade (u ++ [rot]) = (9/10 : ℝ)^u.count flip * (7/8) := by
  simp [shade, List.getLast?_append, tint_rot, Ne.symm flip_rot]

theorem shade_rot_inv (u : W) : shade (u ++ [rot⁻¹]) = (9/10 : ℝ)^u.count flip * (93/100) := by
  simp [shade, List.getLast?_append, tint_rot_inv, Ne.symm flip_rot_inv]

theorem Reduced.replace {u : W} {x y : Letters} (hw : Reduced (u ++ [x]))
    (hy : Syll y) (hxy : x = flip ↔ y = flip) : Reduced (u ++ [y]) := by
  apply (hw.sub List.infix_append_left).app (reduced_single hy)
  intro a ha b hb
  obtain rfl : y = b := by simpa using hb
  exact fun e ↦ (List.isChain_append.mp hw.alt).2.2 a ha x (by simp) (e.trans hxy.symm)

theorem neg_d {u : W} (hw : Reduced (u ++ [flip])) :
    normal ((u ++ [flip]).prod * negBit) = (u ++ [flip]) ++ [rot] := by
  have h : Reduced ((u ++ [flip]) ++ [rot]) :=
    hw.mid (reduced_single (.inr (.inl rfl))) (by unfold Sep; decide +kernel)
  simpa only [List.prod_append, List.prod_singleton, negBit] using h.normal_prod

theorem neg_b {u : W} (hw : Reduced (u ++ [rot])) :
    normal ((u ++ [rot]).prod * negBit) = u ++ [rot⁻¹] := by
  have h : Reduced (u ++ [rot⁻¹]) :=
    hw.replace (.inr (.inr rfl)) (iff_of_false (Ne.symm flip_rot) (Ne.symm flip_rot_inv))
  rw [List.prod_append, List.prod_singleton, negBit, mul_assoc,
    show rot * rot = rot⁻¹ by decide +kernel]
  simpa only [List.prod_append, List.prod_singleton] using h.normal_prod

theorem neg_bb {u : W} (hw : Reduced (u ++ [rot⁻¹])) :
    normal ((u ++ [rot⁻¹]).prod * negBit) = u := by
  rw [List.prod_append, List.prod_singleton, negBit, inv_mul_cancel_right]
  exact (hw.sub List.infix_append_left).normal_prod

theorem pos_nd {u : W} {x : Letters} (hw : Reduced (u ++ [x])) (hn : x ≠ flip) :
    normal ((u ++ [x]).prod * posBit) = ((u ++ [x]) ++ [flip]) ++ [rot] := by
  have hd : Reduced ((u ++ [x]) ++ [flip]) :=
    hw.mid (reduced_single (.inl rfl)) (fun e ↦ hn (e.mpr rfl))
  rw [posBit, ← mul_assoc]
  simpa only [List.prod_append, List.prod_singleton, negBit] using neg_d hd

theorem neg_upper {w : W} (hw : Reduced w) :
    fade (w.prod * negBit) ≤ (9/10 : ℝ)^w.count flip := by
  unfold fade
  refine (shade_upper _).trans ?_
  induction w using List.reverseRecOn with
  | nil =>
    rw [List.prod_nil, one_mul, negBit, show normal rot = [rot] by
      simpa using (reduced_single (x := rot) (.inr (.inl rfl))).normal_prod]
    simp [Ne.symm flip_rot]
  | append_singleton u x _ =>
    rcases hw.syll x (by simp) with rfl | rfl | rfl
    · rw [neg_d hw]
      simp [Ne.symm flip_rot]
    · rw [neg_b hw]
      simp [Ne.symm flip_rot, Ne.symm flip_rot_inv]
    · rw [neg_bb hw]
      simp [Ne.symm flip_rot_inv]

theorem fade_step (g : Letters) :
    (fade (g * negBit) + fade (g * posBit)) / 2 ≤ 199/200 * fade g := by
  suffices h : ∀ w : W, Reduced w →
      (fade (w.prod * negBit) + fade (w.prod * posBit)) / 2 ≤ 199/200 * shade w by
    simpa only [prod_normal, fade] using h (normal g) (normal_reduced g)
  intro w hw
  induction w using List.reverseRecOn with
  | nil =>
    have hd : Reduced ([] ++ [flip]) := reduced_single (.inl rfl)
    have he : normal negBit = [rot] := by
      simpa [negBit] using (reduced_single (x := rot) (.inr (.inl rfl))).normal_prod
    have hp : normal posBit = [flip,rot] := by simpa [posBit, negBit] using neg_d hd
    norm_num [fade, he, hp, shade, List.getLast?, tint, Ne.symm flip_rot]
    split_ifs <;> norm_num
  | append_singleton u x _ =>
    have hu : Reduced u := hw.sub List.infix_append_left
    have h0 : (0 : ℝ) ≤ (9/10 : ℝ)^u.count flip := by positivity
    rcases hw.syll x (by simp) with rfl | rfl | rfl
    · have hpos : (u ++ [flip]).prod * posBit = u.prod * negBit := by
        rw [List.prod_append, List.prod_singleton, posBit, negBit, mul_assoc, ← mul_assoc flip,
          show flip * flip = 1 by decide +kernel, one_mul]
      rw [hpos, fade, neg_d hw, shade_rot, shade_flip, List.count_append]
      simp only [List.count_singleton_self, pow_succ]
      linarith only [h0, neg_upper hu]
    · unfold fade
      rw [neg_b hw, pos_nd hw (Ne.symm flip_rot), shade_rot_inv, shade_rot, shade_rot]
      simp only [List.count_append, List.count_singleton_self, List.count_singleton, beq_iff_eq,
        Ne.symm flip_rot, if_false, add_zero, pow_succ]
      linarith only [h0]
    · unfold fade
      rw [neg_bb hw, pos_nd hw (Ne.symm flip_rot_inv), shade_rot, shade_rot_inv]
      simp only [List.count_append, List.count_singleton_self, List.count_singleton, beq_iff_eq,
        Ne.symm flip_rot_inv, if_false, add_zero, pow_succ]
      linarith only [h0, shade_upper u]

theorem expectation_fade (g : Letters) (n : ℕ) :
    fair (fun a ↦ fade (g * a)) n ≤ (199/200 : ℝ)^n := by
  induction n with
  | zero => simpa using (fade_bounds g).2
  | succ n ih =>
    rw [fair_succ, pow_succ']
    calc
      _ ≤ fair (fun a ↦ 199/200 * fade (g * a)) n := by
        apply fair_le
        intro j hj
        simpa only [mul_assoc] using fade_step (g * word negBit posBit n j)
      _ = 199/200 * fair (fun a ↦ fade (g * a)) n := by
        simp only [fair, ← Finset.mul_sum, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by norm_num)

/-- Every atom at time n is exponentially small, uniformly in the atom. -/
theorem pointwise (g : Letters) (n : ℕ) :
    fair (fun x ↦ if x = g then 1 else 0) n ≤ (199/200 : ℝ)^n := by
  refine le_trans ?_ (expectation_fade g⁻¹ n)
  apply fair_le
  intro j _
  split_ifs with h
  · simp [h]
  · exact le_trans (by positivity) (fade_bounds _).1

/-- A lower-tail estimate for the normal-form length. -/
theorem escape (k n : ℕ) :
    (7/8 * (9/10:ℝ)^k) * fair (fun g ↦ if depth g ≤ k then 1 else 0) n ≤
      (199/200:ℝ)^n := by
  have h : fair (fun g ↦ (7/8 * (9/10:ℝ)^k) * if depth g ≤ k then 1 else 0) n ≤
      fair (fun a ↦ fade (1*a)) n := by
    apply fair_le
    intro j _
    rw [one_mul]
    refine le_trans ?_ (fade_bounds _).1
    split_ifs with ht
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht)
        (by norm_num)
    · rw [mul_zero]
      positivity
  refine le_trans ?_ (h.trans (expectation_fade 1 n))
  simp only [fair, ← Finset.mul_sum, mul_div_assoc, le_refl]

end Stack
end OrbitSuffix

namespace OrbitSuffix
theorem fair_split (F : Letters → ℝ) (m n : ℕ) :
    fair F (m+n) = fair (fun x ↦ fair (fun y ↦ F (x*y)) n) m := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, fair_succ, ih]
    simp only [fair_succ, mul_assoc]
end OrbitSuffix

/-!
Tracking all prefixes of a reduced word during online reduction. A prefix
can end inside a digit. The only correction needed there is right multiplication
by rot⁻¹, which removes the last syllable of the completed digit.
-/

namespace OrbitSuffix
namespace Stack
open List

theorem Reduced.snoc {w : W} (hw : Reduced w) {x : Letters} (hx : Syll x) :
    ∃ a b c : W, w = a ++ b ∧ normal (w.prod * x) = a ++ c ∧ c.length ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨[], [], [x], rfl, by simpa using (reduced_single hx).normal_prod, le_rfl⟩
  | append_singleton u y _ =>
    by_cases he : Sep y x
    · refine ⟨u ++ [y], [], [x], by simp, ?_, le_rfl⟩
      simpa [mul_assoc] using (hw.mid (reduced_single hx) he).normal_prod
    by_cases hi : x = y⁻¹
    · subst x
      refine ⟨u, [y], [], rfl, ?_, by simp⟩
      simpa using (hw.sub List.infix_append_left).normal_prod
    obtain ⟨hz, hy, _⟩ := fusion (hw.syll y (by simp)) hx he hi
    refine ⟨u, [y], [y*x], rfl, ?_, le_rfl⟩
    simpa [mul_assoc] using (hw.replace hz hy).normal_prod

theorem short_change (g : Letters) {x : Letters} (hx : Syll x) (i : ℕ)
    (hi : i < depth (g*x)) : i ≤ depth g ∧ path (normal (g*x)) i = path (normal g) i := by
  obtain ⟨a, b, c, hw, he, hc⟩ := (normal_reduced g).snoc hx
  rw [prod_normal] at he
  unfold depth at hi ⊢
  rw [he, List.length_append] at hi
  rw [he, hw, List.length_append]
  refine ⟨by omega, ?_⟩
  unfold path
  rw [List.take_append_of_le_length (by omega : i ≤ a.length), List.take_append_of_le_length (by omega)]

def edge (c : Bool) : Letters := if c then rot⁻¹ else 1

def Visited (X : ℕ → Letters) (n : ℕ) (g : Letters) : Prop :=
  ∃ tick : ℕ → ℕ, Monotone tick ∧ (∀ i, tick i ≤ n) ∧
    ∀ i ≤ depth g, ∃ c, path (normal g) i = X (tick i) * edge c

theorem Visited.move {X Y : ℕ → Letters} {n m : ℕ} {g : Letters} (h : Visited X n g)
    (hn : n ≤ m) (he : ∀ i ≤ n, X i = Y i) : Visited Y m g := by
  obtain ⟨t, ht, hl, hv⟩ := h
  refine ⟨t, ht, fun i ↦ (hl i).trans hn, ?_⟩
  intro i hi
  rw [← he _ (hl i)]
  exact hv i hi

theorem Visited.push {X : ℕ → Letters} {n : ℕ} {g x : Letters} (h : Visited X n g)
    (hx : Syll x) (c : Bool) (he : g*x = X n * edge c) : Visited X n (g*x) := by
  obtain ⟨t, ht, hl, hv⟩ := h
  let t' := fun i ↦ if i < depth (g*x) then t i else n
  refine ⟨t', ?_, ?_, ?_⟩
  · intro i j hij
    unfold t'
    split_ifs with hi hj hj
    · exact ht hij
    · exact hl _
    · omega
    · exact le_rfl
  · intro i
    unfold t'
    split_ifs
    · exact hl _
    · exact le_rfl
  · intro i hi
    unfold t'
    split_ifs with hi'
    · obtain ⟨h₁, h₂⟩ := short_change g hx i hi'
      rw [h₂]
      exact hv i h₁
    · refine ⟨c, ?_⟩
      rw [show i = depth (g*x) by omega, path, depth, List.take_length, prod_normal, he]

def cut (n j t : ℕ) : Letters := word negBit posBit t (j / 2^(n-t))

@[simp] theorem cut_zero (n j : ℕ) : cut n j 0 = 1 := rfl
@[simp] theorem cut_end (n j : ℕ) : cut n j n = word negBit posBit n j := by simp [cut]

theorem cut_restrict {i m : ℕ} (hi : i ≤ m) (n j : ℕ) :
    cut m (j/2^n) i = cut (m+n) j i := by
  rw [cut, cut, Nat.div_div_eq_div_mul, ← pow_add, show n + (m-i) = m+n-i by omega]

theorem visited (n j : ℕ) : Visited (cut n j) n (word negBit posBit n j) := by
  induction n generalizing j with
  | zero =>
    refine ⟨fun _ ↦ 0, monotone_const, fun _ ↦ le_rfl, ?_⟩
    intro i _
    exact ⟨false, by simp [word, path, edge]⟩
  | succ n ih =>
    have h : Visited (cut (n+1) j) (n+1) (word negBit posBit n (j/2)) :=
      (ih (j/2)).move (by omega) (fun i hi ↦ by simpa using cut_restrict hi 1 j)
    rw [word]
    split_ifs with hh
    · apply h.push (show Syll negBit from .inr (.inl rfl)) false
      simp [word, edge, hh]
    · have hd := h.push (x := flip) (.inl rfl) true (by
        rw [cut_end, word, if_neg hh, posBit, edge, if_pos rfl, ← mul_assoc, mul_inv_cancel_right])
      rw [posBit, ← mul_assoc]
      apply hd.push (.inr (.inl rfl)) false
      rw [cut_end, word, if_neg hh, posBit, edge, if_neg (by decide), mul_one, mul_assoc]

theorem word_split (m n j : ℕ) :
    word negBit posBit (m+n) j =
      word negBit posBit m (j/2^n) * word negBit posBit n j := by
  induction n generalizing j with
  | zero => simp [word]
  | succ n ih =>
    rw [← Nat.add_assoc, word, ih, Nat.div_div_eq_div_mul, ← pow_succ', mul_assoc, word]

theorem cut_mul {i j n : ℕ} (hi : i ≤ j) (hj : j ≤ n) (k : ℕ) :
    cut n k j = cut n k i * word negBit posBit (j-i) (k/2^(n-j)) := by
  rw [cut, cut]
  conv_lhs => arg 3; rw [← Nat.add_sub_of_le hi]
  rw [word_split, Nat.div_div_eq_div_mul, ← pow_add, show n-j+(j-i) = n-i by omega]

theorem depth_word (n j : ℕ) : depth (word negBit posBit n j) ≤ 2*n := by
  suffices h : Short n (word negBit posBit n j) from Short.depth_bound h
  induction n generalizing j with
  | zero => exact short_one
  | succ n ih =>
    rw [word]
    split_ifs
    · exact (ih (j/2)).extend 0
    · exact (ih (j/2)).extend 1

theorem depth_inc {w : W} (hw : Reduced w) {i l : ℕ} (hi : i+l ≤ w.length) :
    depth (Overlap.inc (path w) i l) = l := by
  have hsub : (w.drop i).take l <:+: w :=
    ⟨w.take i, (w.drop i).drop l, by rw [List.append_assoc, List.take_append_drop, List.take_append_drop]⟩
  rw [Overlap.inc, path, path, List.take_add, List.prod_append, inv_mul_cancel_left,
    depth, (hw.sub hsub).normal_prod, List.length_take_of_le (by rw [List.length_drop]; omega)]

end Stack
end OrbitSuffix

namespace OrbitSuffix
namespace Stack

def turn (c : Bool) (g : Letters) : Letters := if c then g⁻¹ else g

/-- Nonoverlapping equal or inverse factors of a given length. -/
def Repeat (w : W) (l : ℕ) : Prop :=
  ∃ i j, i+l ≤ j ∧ j+l ≤ w.length ∧
    ∃ c : Bool, Overlap.inc (path w) j l = turn c (Overlap.inc (path w) i l)

open scoped Classical in
noncomputable def wild (h : ℕ) (g : Letters) : ℝ :=
  if Repeat (normal g) (8*h) then 1 else 0

theorem wild_nonneg (h : ℕ) (g : Letters) : 0 ≤ wild h g := by
  unfold wild
  split <;> norm_num

noncomputable def defect (U h : ℕ) (g : Letters) : ℝ :=
  |(depth g : ℝ) - 10000*U| / U + wild h g

def chunk (r : ℕ) (g : Letters) : Letters :=
  ((List.range (2^(r+3))).map (fun i ↦ g * word negBit posBit (r+3) i)).prod

end Stack
end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open Finset

noncomputable def avg (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (2^n), f j) / (2:ℝ)^n

theorem avg_mono (n : ℕ) {f g : ℕ → ℝ} (h : ∀ j, j < 2^n → f j ≤ g j) :
    avg n f ≤ avg n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj ↦ h j (Finset.mem_range.mp hj))
    (by positivity)

theorem avg_const (n : ℕ) (x : ℝ) : avg n (fun _ ↦ x) = x := fair_const x n

@[simp] theorem avg_zero (f : ℕ → ℝ) : avg 0 f = f 0 := by simp [avg]

theorem avg_next (n : ℕ) (f : ℕ → ℝ) :
    avg (n+1) f = avg n (fun j ↦ (f (2*j) + f (2*j+1))/2) := by
  unfold avg
  rw [pow_succ' (2:ℕ), paired_sum, pow_succ (2:ℝ), ← Finset.sum_div]
  ring

theorem avg_split (n m : ℕ) (f : ℕ → ℝ) :
    avg (n+m) f = avg n (fun j ↦ avg m (fun k ↦ f (j*2^m+k))) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, avg_next, ih]
    apply congrArg (avg _)
    funext j
    rw [avg_next]
    apply congrArg (avg _)
    funext k
    congr 3 <;> ring

theorem div_split (u t n : ℕ) (ht : t < 2^n) : (u*2^n+t)/2^n = u := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ht, Nat.zero_add]

theorem word_low (m n u t : ℕ) (ht : t < 2^n) :
    word negBit posBit (m+n) (u*2^n+t) =
      word negBit posBit m u * word negBit posBit n t := by
  induction n generalizing t with
  | zero => simp at ht; simp [word, ht]
  | succ n ih =>
    rw [← Nat.add_assoc, word, pow_succ, ← Nat.mul_assoc]
    rw [show (u*2^n*2+t)/2 = u*2^n+t/2 by omega,
      show (u*2^n*2+t)%2 = t%2 by omega, ih (t/2) (by rw [pow_succ] at ht; omega), mul_assoc, word]

theorem avg_restrict {s n : ℕ} (hs : s ≤ n) (f : ℕ → ℝ) :
    avg n (fun j ↦ f (j / 2^(n-s))) = avg s f := by
  let m := n-s
  change avg n (fun j ↦ f (j / 2^m)) = _
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hs]
  rw [avg_split]
  apply congrArg (avg _)
  funext j
  unfold m
  calc
    _ = avg (n-s) (fun _ ↦ f j) := by
      unfold avg
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      dsimp
      rw [div_split _ _ _ (Finset.mem_range.mp ht)]
    _ = _ := avg_const _ _

/-- A cut at least h beyond all exposed digits hits any prescribed value
depending on those exposed digits with probability at most (199/200)^h. -/
theorem predict {x y n h : ℕ} (hxy : x + h ≤ y) (hyn : y ≤ n) (f : ℕ → Letters) :
    avg n (fun j ↦ if cut n j y = f (j / 2^(n-x)) then 1 else 0) ≤ (199/200:ℝ)^h := by
  let F : ℕ → ℝ := fun k ↦ if word negBit posBit y k = f (k/2^(y-x)) then 1 else 0
  have e (j : ℕ) :
      (if cut n j y = f (j / 2^(n-x)) then (1:ℝ) else 0) = F (j / 2^(n-y)) := by
    unfold F cut
    rw [Nat.div_div_eq_div_mul, ← pow_add, show n-y+(y-x) = n-x by omega]
  simp only [e]
  rw [avg_restrict hyn F]
  let m := y-x
  have hmx : x + m = y := by dsimp [m]; omega
  change avg y (fun k ↦ if word negBit posBit y k = f (k/2^m) then 1 else 0) ≤ _
  rw [← hmx, avg_split]
  refine le_trans ?_ (avg_const x ((199/200:ℝ)^h)).le
  apply avg_mono
  intro u _
  let g := (word negBit posBit x u)⁻¹ * f u
  refine le_trans ?_ ((pointwise g m).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [m]; omega)))
  change _ ≤ avg m (fun t ↦ if word negBit posBit m t = g then 1 else 0)
  apply avg_mono
  intro t ht
  rw [div_split u t m ht, word_low _ _ _ _ ht]
  unfold g
  simp only [eq_inv_mul_iff_mul_eq, le_refl]

end Stack
end OrbitSuffix

/-! A union bound over four digit cuts, four within-digit flags, and inversion. -/
namespace OrbitSuffix
namespace Stack

abbrev Config (n : ℕ) :=
  Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1) × Bool × Bool × Bool × Bool × Bool

def guess (u v x : ℕ) (a b c d s : Bool) (p : ℕ) : Letters :=
  cut x p x * edge c * turn s ((cut x p u * edge a)⁻¹ * (cut x p v * edge b)) * (edge d)⁻¹

noncomputable def hit {n : ℕ} (h : ℕ) (k : Config n) (j : ℕ) : ℝ :=
  let (u,v,x,y,a,b,c,d,s) := k
  if (x:ℕ) + h ≤ y then
    if cut n j y = guess u v x a b c d s (j/2^(n-(x:ℕ))) then 1 else 0
  else 0

theorem hit_nonneg {n : ℕ} (h : ℕ) (k : Config n) (j : ℕ) : 0 ≤ hit h k j := by
  rcases k with ⟨u,v,x,y,a,b,c,d,s⟩
  unfold hit
  dsimp only
  split_ifs <;> norm_num

theorem hit_bound {n : ℕ} (h : ℕ) (k : Config n) :
    avg n (hit h k) ≤ (199/200:ℝ)^h := by
  rcases k with ⟨u,v,x,y,a,b,c,d,s⟩
  unfold hit
  by_cases he : (x:ℕ) + h ≤ y
  · simp only [he, if_true]
    exact predict he (Nat.le_of_lt_succ y.isLt) _
  · simp only [he, if_false, avg_const]
    positivity

theorem edge_depth (c : Bool) : depth (edge c) ≤ 1 ∧ depth (edge c)⁻¹ ≤ 1 := by
  cases c <;> decide +kernel

theorem far_apart {n j x y h : ℕ} (_hh : 1 ≤ h) (hx : x ≤ y) (hy : y ≤ n) (a b : Bool)
    (he : depth ((cut n j x * edge a)⁻¹ * (cut n j y * edge b)) = 8*h) :
    x + h ≤ y := by
  rw [cut_mul hx hy, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel_left] at he
  let z := word negBit posBit (y-x) (j/2^(n-y))
  have h₁ := depth_subadd (edge a)⁻¹ (z * edge b)
  have h₂ := depth_subadd z (edge b)
  have h₃ : depth z ≤ 2 * (y-x) := depth_word _ _
  have h₄ := (edge_depth a).2
  have h₅ := (edge_depth b).1
  dsimp [z] at h₁ h₂ h₃
  omega

theorem capture {n j h : ℕ} (hh : 1 ≤ h)
    (hr : Repeat (normal (word negBit posBit n j)) (8*h)) :
    ∃ k : Config n, hit h k j = 1 := by
  obtain ⟨i, l, hil, hl, s, he⟩ := hr
  obtain ⟨t, hm, ht, hv⟩ := visited n j
  obtain ⟨a, ha⟩ := hv i (by unfold depth; omega)
  obtain ⟨b, hb⟩ := hv (i+8*h) (by unfold depth; omega)
  obtain ⟨c, hc⟩ := hv l (by unfold depth; omega)
  obtain ⟨d, hd⟩ := hv (l+8*h) hl
  unfold Overlap.inc at he
  rw [ha, hb, hc, hd] at he
  have hl' := depth_inc (normal_reduced _) hl
  rw [Overlap.inc, hc, hd] at hl'
  have hxy := far_apart hh (hm (Nat.le_add_right _ _)) (ht (l+8*h)) c d hl'
  let f : ℕ → Fin (n+1) := fun r ↦ ⟨t r, Nat.lt_succ_of_le (ht r)⟩
  refine ⟨⟨f i, f (i+8*h), f l, f (l+8*h), a,b,c,d,s⟩, ?_⟩
  simp only [hit, f, hxy, if_true]
  apply if_pos
  unfold guess
  have H (r : ℕ) (hr : r ≤ l) :
      cut (t l) (j/2^(n-t l)) (t r) = cut n j (t r) := by
    rw [cut_restrict (hm hr), Nat.add_sub_of_le (ht l)]
  rw [H i (by omega), H (i+8*h) hil, H l le_rfl, ← he]
  group

theorem wild_bound (h n : ℕ) (hh : 1 ≤ h) :
    fair (wild h) n ≤ 32 * ((n:ℝ)+1)^4 * (199/200:ℝ)^h := by
  let H := fun j ↦ ∑ k : Config n, hit h k j
  have hd : fair (wild h) n ≤ avg n H := by
    change avg n (fun j ↦ wild h (word negBit posBit n j)) ≤ _
    apply avg_mono
    intro j _
    unfold wild H
    split_ifs with hr
    · obtain ⟨k, hk⟩ := capture hh hr
      rw [← hk]
      exact Finset.single_le_sum (f := fun t : Config n ↦ hit h t j)
        (fun t _ ↦ hit_nonneg _ _ _) (Finset.mem_univ k)
    · exact Finset.sum_nonneg (fun _ _ ↦ hit_nonneg _ _ _)
  have he : avg n H = ∑ k : Config n, avg n (hit h k) := by
    unfold avg H
    rw [Finset.sum_comm, Finset.sum_div]
  apply hd.trans
  rw [he]
  refine le_trans (Finset.sum_le_sum (fun k _ ↦ hit_bound h k)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Config, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact le_of_eq (by ring)

end Stack
end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open List

def spanAt (w : W) (i l : ℕ) := (w.drop i).take l

theorem span_sub (w : W) (i l : ℕ) : spanAt w i l <:+: w :=
  ⟨w.take i, (w.drop i).drop l, by
    rw [List.append_assoc, spanAt, List.take_append_drop, List.take_append_drop]⟩

theorem span_len {w : W} {i l : ℕ} (hi : i+l ≤ w.length) :
    (spanAt w i l).length = l := List.length_take_of_le (by rw [List.length_drop]; omega)

theorem inc_span (w : W) (i l : ℕ) : Overlap.inc (path w) i l = (spanAt w i l).prod := by
  rw [Overlap.inc, path, path, List.take_add, List.prod_append, inv_mul_cancel_left]
  rfl

theorem append_inc (a x b : W) :
    Overlap.inc (path (a ++ x ++ b)) a.length x.length = x.prod := by
  rw [inc_append _ _ _ _ le_rfl, path, List.take_length]

theorem Repeat.mk {l : ℕ} {x y : W} (a b c : W) (hx : x.length = l) (hy : y.length = l)
    (s : Bool) (he : y.prod = turn s x.prod) : Repeat (a ++ x ++ b ++ y ++ c) l := by
  refine ⟨a.length, (a ++ x ++ b).length, by simp [hx], by simp [hy]; omega, s, ?_⟩
  have e₁ := append_inc a x (b ++ y ++ c)
  have e₂ := append_inc (a ++ x ++ b) y c
  rw [hx] at e₁
  rw [hy] at e₂
  rw [e₂]
  simp only [List.append_assoc] at e₁ ⊢
  rw [e₁, he]

theorem Repeat.parts {w : W} {l : ℕ} (r : Repeat w l) :
    ∃ a x b y c : W, w = a ++ x ++ b ++ y ++ c ∧ x.length = l ∧ y.length = l ∧
      ∃ s : Bool, y.prod = turn s x.prod := by
  obtain ⟨i,j,hij,hj,s,he⟩ := r
  rw [inc_span, inc_span] at he
  refine ⟨w.take i, spanAt w i l, (w.drop (i+l)).take (j-(i+l)), spanAt w j l, w.drop (j+l),
    ?_, span_len (by omega), span_len hj, s, he⟩
  rw [spanAt, spanAt, ← List.take_add, ← List.take_add, Nat.add_sub_of_le hij, ← List.take_add,
    List.take_append_drop]

theorem Repeat.super {v w : W} {l : ℕ} (r : Repeat v l) (hvw : v <:+: w) : Repeat w l := by
  obtain ⟨u, z, rfl⟩ := hvw
  obtain ⟨a,x,b,y,c,rfl,hx,hy,s,he⟩ := r.parts
  simpa only [List.append_assoc] using Repeat.mk (u++a) b (c++z) hx hy s he

theorem Repeat.dual_back {w : W} {l : ℕ} (r : Repeat (dual w) l) : Repeat w l := by
  obtain ⟨a,x,b,y,c,he,hx,hy,s,hs⟩ := r.parts
  have e : w = dual c ++ dual y ++ dual b ++ dual x ++ dual a := by
    simpa only [dual_dual, dual_append, List.append_assoc] using congrArg dual he
  rw [e]
  apply Repeat.mk _ _ _ (by rw [len_dual, hy]) (by rw [len_dual, hx]) s
  rw [dual_prod, dual_prod, hs]
  cases s <;> simp [turn]

theorem Repeat.cross {A C R x : W} {l : ℕ} (h₁ : dual x <:+: A)
    (h₂ : x <:+: R) (hl : l ≤ x.length) : Repeat (A ++ C ++ R) l := by
  obtain ⟨a,b,ha⟩ := h₁
  obtain ⟨u,v,hr⟩ := h₂
  let y := x.take l
  let z := x.drop l
  have he : x = y ++ z := (List.take_append_drop _ _).symm
  have hy : y.length = l := List.length_take_of_le hl
  have hz : (dual y).length = l := (len_dual y).trans hy
  rw [← ha, ← hr, he, dual_append]
  have ht : y.prod = turn true (dual y).prod := by simp [turn]
  simpa only [List.append_assoc] using Repeat.mk (a ++ dual z) (b ++ C ++ u) (z ++ v) hz hy true ht

theorem span_nested (w : W) (i l p t : ℕ) (h : p+t ≤ l) :
    spanAt (spanAt w i l) p t = spanAt w (i+p) t := by
  unfold spanAt
  rw [List.drop_take, List.drop_drop, List.take_take, min_eq_left (by omega)]

/-- Overlapping equal factors of length 3l imply two disjoint equal factors of length l. -/
theorem repeat_overlap {w : W} (hw : Reduced w) {i j l : ℕ} (hi : i < j)
    (hj : j+3*l ≤ w.length) (he : Overlap.inc (path w) i (3*l) = Overlap.inc (path w) j (3*l)) :
    Repeat w l := by
  rw [inc_span, inc_span] at he
  have es : spanAt w i (3*l) = spanAt w j (3*l) := by
    rw [← (hw.sub (span_sub w i _)).normal_prod, ← (hw.sub (span_sub w j _)).normal_prod, he]
  have step (p : ℕ) (hp : p ≤ 2*l) : spanAt w (i+p) l = spanAt w (j+p) l := by
    rw [← span_nested w i (3*l) p l (by omega), ← span_nested w j (3*l) p l (by omega), es]
  have jump (q : ℕ) (hq : i ≤ q) (hq' : q ≤ i+l) (heq : spanAt w i l = spanAt w q l) :
      ∃ k, i+l ≤ k ∧ k+l ≤ w.length ∧ spanAt w i l = spanAt w k l := by
    induction h : i+l-q using Nat.strong_induction_on generalizing q with
    | h n ih =>
      by_cases hn : i+l ≤ q
      · exact ⟨q, hn, by omega, heq⟩
      have e := step (q-i) (by omega)
      rw [Nat.add_sub_of_le hq] at e
      by_cases ht : i+l ≤ j+(q-i)
      · exact ⟨_, ht, by omega, heq.trans e⟩
      exact ih (i+l-(j+(q-i))) (by omega) (j+(q-i)) (by omega) (by omega) (heq.trans e) rfl
  obtain ⟨k, hik, hk, e⟩ := jump i le_rfl (by omega) rfl
  exact ⟨i,k,hik,hk,false,by rw [inc_span, inc_span, e]; rfl⟩

theorem Reduced.dual_red {w : W} (hw : Reduced w) : Reduced (dual w) := by
  induction w using List.reverseRecOn with
  | nil => exact reduced_nil
  | append_singleton w x ih =>
    have hx := hw.syll x (by simp)
    have hxi : Syll x⁻¹ := by
      rcases hx with rfl | rfl | rfl <;> unfold Syll <;> decide +kernel
    rw [dual_append, dual_single]
    apply (reduced_single hxi).app (ih (hw.sub List.infix_append_left))
    intro y hy z hz
    have hy' : x⁻¹ = y := by simpa using hy
    subst y
    cases w using List.reverseRecOn with
    | nil => simp [dual] at hz
    | append_singleton u t =>
      rw [dual_append, dual_single] at hz
      have hz' : t⁻¹ = z := by simpa using hz
      subst z
      have ht := (List.isChain_append.mp hw.alt).2.2 t (by simp [List.getLast?_append]) x (by simp)
      have ht' := hw.syll t (by simp)
      revert ht
      rcases hx with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
        unfold Sep <;> decide +kernel

end Stack
end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open List

theorem core_unique {A C R : W} {U h : ℕ} (hw : Reduced (A ++ C ++ R))
    (hn : ¬ Repeat (A ++ C ++ R) (8*h)) (hc : 9000*U ≤ C.length) :
    Overlap.Unique (path (dual C)) U (24*h) := by
  have hci := List.infix_append A C R
  have hdc := (hw.sub hci).dual_red
  have hh : 9000*U ≤ (dual C).length := by simpa using hc
  rw [show 24*h = 3*(8*h) by omega]
  intro i j hi hj he
  by_contra hne
  apply hn
  refine Repeat.super (Repeat.dual_back ?_) hci
  rcases (lt_or_gt_of_ne hne) with h' | h'
  · exact repeat_overlap hdc h' (hj.trans hh) he
  · exact repeat_overlap hdc h' (hi.trans hh) he.symm

theorem short_join {w g out : W} (hj : Join w g out) :
    ∃ a x b : W, w = a ++ x ∧ out = a ++ b ∧
      x.length ≤ g.length + 1 ∧ b.length ≤ g.length + 1 := by
  rcases hj with ⟨a,x,t,y,b,z,rfl,rfl,rfl,hx,hy,hz,_,_⟩
  refine ⟨a,x++t,z++b,by simp,by simp,?_⟩
  simp only [List.length_append, len_dual]
  omega

theorem right_join {A C R W' out a b x : W} {h : ℕ}
    (hn : ¬ Repeat (A ++ C ++ R) (8*h)) (hh : 1 ≤ h)
    (ha : A.length = 24*h) (hr : R.length = 24*h)
    (he : R = a ++ x) (he' : W' = a ++ b) (hx : x.length ≤ 2*h+1)
    (hb : b.length ≤ 2*h+1) (hj : Join W' A out) :
    out.head? = R.head? ∧ out.getLast? = A.getLast? := by
  rcases hj with ⟨u,s,t,y,w,z,rfl,hA,rfl,hs,hy,_,_,_⟩
  have ht : t.length < b.length + 8*h := by
    by_contra! htoo
    rcases List.append_eq_append_iff.mp he'.symm with ⟨v,_,hb'⟩ | ⟨v,hv,ht⟩
    · rw [hb', List.length_append] at htoo
      omega
    apply hn
    refine Repeat.cross (x := v) ?_ ?_ ?_
    · rw [hA, ht, dual_append]
      exact List.infix_append_right.trans List.infix_append_left
    · rw [he, hv]
      exact List.infix_append_right.trans List.infix_append_left
    · rw [ht, List.length_append] at htoo
      omega
  have hla := congrArg List.length hA
  have hlr := congrArg List.length he
  have hle := congrArg List.length he'
  simp only [List.length_append, len_dual] at hla hlr hle
  have hu : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have han : a ≠ [] := List.ne_nil_of_length_pos (by omega)
  constructor
  · have e := congrArg List.head? he'
    simp only [List.append_assoc, List.head?_append_of_ne_nil _ hu, List.head?_append_of_ne_nil _ han] at e
    rw [he, List.append_assoc, List.head?_append_of_ne_nil _ hu, List.head?_append_of_ne_nil _ han, e]
  · rw [hA, ← List.append_assoc, List.getLast?_append_of_ne_nil _ hw, List.getLast?_append_of_ne_nil _ hw]

def bridge (A R : W) (r N i : ℕ) : W :=
  normal (R.prod * word negBit posBit (r+3) i * (if i+1 < N then A.prod else 1))

theorem bridge_ok {A C R : W} {r h : ℕ} (hw : Reduced (A ++ C ++ R))
    (hn : ¬ Repeat (A ++ C ++ R) (8*h)) (hr : r+3 ≤ h)
    (ha : A.length = 24*h) (hr' : R.length = 24*h) (N i : ℕ) :
    (bridge A R r N i).head? = R.head? ∧
      (i+1 < N → (bridge A R r N i).getLast? = A.getLast?) ∧
      (bridge A R r N i).length ≤ 50*h := by
  let H := word negBit posBit (r+3) i
  have hH : (normal H).length ≤ 2*h := (depth_word _ _).trans (by omega)
  obtain ⟨W',hj,hw'⟩ := (hw.sub List.infix_append_right).join (normal_reduced H)
  have hp : W'.prod = R.prod * H := by simpa using hj.prod
  have hl := hj.length_le
  obtain ⟨a,x,b,he,he',hx,hb⟩ := short_join hj
  change (normal (R.prod * H * (if i+1 < N then A.prod else 1))).head? = R.head? ∧
    (i+1 < N → (normal (R.prod * H * (if i+1 < N then A.prod else 1))).getLast? = A.getLast?) ∧
    (normal (R.prod * H * (if i+1 < N then A.prod else 1))).length ≤ 50*h
  rw [← hp]
  split_ifs with hi
  · obtain ⟨out,hj',ho⟩ := hw'.join (hw.sub (List.infix_append_left.trans List.infix_append_left))
    rw [← hj'.prod, ho.normal_prod]
    have h' := right_join hn (by omega) ha hr' he he' (by omega) (by omega) hj'
    exact ⟨h'.1, fun _ ↦ h'.2, by have := hj'.length_le; omega⟩
  · rw [mul_one, hw'.normal_prod]
    refine ⟨?_, fun h ↦ (hi h).elim, by omega⟩
    have heq := congrArg List.length he
    rw [List.length_append] at heq
    have han : a ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [he', he, List.head?_append_of_ne_nil _ han, List.head?_append_of_ne_nil _ han]

end Stack
end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open List

/-- Core locations in a reduced word. -/
structure Slots (w C : W) (p : ℕ → ℕ) (U N : ℕ) : Prop where
  nonempty : 0 < N
  low : 9999*U ≤ C.length
  high : C.length ≤ 10001*U
  first : p 0 ≤ 100*U
  last : w.length ≤ p (N-1) + C.length + 100*U
  gap : ∀ i, i+1 < N → p i + 9999*U ≤ p (i+1) ∧ p (i+1) ≤ p i + 10001*U
  loc : ∀ i < N, ∃ a b, w = a ++ C ++ b ∧ a.length = p i

variable {w C : W} {p : ℕ → ℕ} {U N : ℕ}

theorem Slots.fits (s : Slots w C p U N) (i : ℕ) (hi : i < N) :
    p i + C.length ≤ w.length := by
  obtain ⟨a,b,rfl,hl⟩ := s.loc i hi
  rw [← hl]; simp

theorem Slots.layout (s : Slots w C p U N) :
    Overlap.Layout (path w) (path C) p U N w.length := by
  refine ⟨s.nonempty, s.first, by have := s.last; have := s.high; omega, s.gap, ?_⟩
  intro i hi t ht
  obtain ⟨a,b,he,hl⟩ := s.loc i hi
  rw [he, ← hl]
  exact inv_mul_eq_iff_eq_mul.mp (inc_append a C b t (by have := s.low; omega))

def reflectPos (w C : W) (p : ℕ → ℕ) (N i : ℕ) := w.length - (p (N-1-i) + C.length)

theorem Slots.rev (s : Slots w C p U N) :
    Slots (dual w) (dual C) (reflectPos w C p N) U N := by
  have hn := s.nonempty
  refine ⟨hn, by simpa using s.low, by simpa using s.high, ?_, ?_, ?_, ?_⟩
  · simp only [reflectPos, Nat.sub_zero]
    have := s.last
    omega
  · simp only [len_dual, reflectPos, Nat.sub_self]
    have := s.first
    omega
  · intro i hi
    let j := N-1-(i+1)
    have hj : N-1-i = j+1 := by unfold j; omega
    have := s.gap j (by omega)
    have := s.fits (j+1) (by omega)
    unfold reflectPos
    rw [hj]
    unfold j at *
    omega
  · intro i hi
    obtain ⟨a,b,he,hl⟩ := s.loc (N-1-i) (by omega)
    exact ⟨dual b, dual a, by rw [he]; simp, by simp [reflectPos, he, ← hl]; omega⟩

theorem Slots.path_rev (s : Slots w C p U N) (i : ℕ) (hi : i < N) :
    path (dual w) (reflectPos w C p N i) =
      w.prod⁻¹ * path w (p (N-1-i)) * C.prod := by
  obtain ⟨a,b,he,hl⟩ := s.loc (N-1-i) (by omega)
  have hb : reflectPos w C p N i = (dual b).length := by simp [reflectPos, he, ← hl]; omega
  rw [hb, ← hl, he, path, path, dual_append, List.take_left, List.append_assoc, List.take_left,
    dual_prod, List.prod_append, List.prod_append]
  group

theorem Slots.regular (s : Slots w C p U N) (r h : ℕ) (P Q : Letters)
    (hu : Overlap.Unique (path (dual C)) U h)
    (hf : ∀ i, i+1 < N → (path w (p i))⁻¹ * path w (p (i+1)) =
      P * word negBit posBit (r+3) i * Q) :
    Regular r U h w := by
  refine ⟨⟨_,_,_,_,_,s.layout,hf⟩, ⟨_,_,_, C.prod⁻¹ * Q⁻¹, P⁻¹ * C.prod, s.rev.layout, hu, ?_⟩⟩
  intro i hi
  let j := N-2-i
  have he := hf j (by unfold j; omega)
  rw [s.path_rev i (by omega), s.path_rev (i+1) hi, show N-1-i = j+1 by unfold j; omega,
    show N-1-(i+1) = j by unfold j; omega]
  have hstep : path w (p (j+1)) = path w (p j) * (P * word negBit posBit (r+3) j * Q) :=
    inv_mul_eq_iff_eq_mul.mp he
  rw [hstep]
  unfold j
  group

end Stack
end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open List

def train (A C : W) (T : ℕ → W) : ℕ → W
  | 0 => A
  | i+1 => train A C T i ++ C ++ T i

variable {A C R : W} {T : ℕ → W} {r N i n h U : ℕ}

theorem train_ext (A C : W) (T : ℕ → W) (hi : i ≤ n) :
    ∃ b : W, train A C T n = train A C T i ++ b := by
  induction n with
  | zero => exact ⟨[], by rw [Nat.eq_zero_of_le_zero hi]; simp⟩
  | succ n ih =>
    by_cases he : i = n+1
    · exact ⟨[], by simp [he]⟩
    obtain ⟨b, hb⟩ := ih (by omega)
    exact ⟨b ++ C ++ T n, by rw [train, hb]; simp⟩

theorem train_path (A C : W) (T : ℕ → W) (hi : i ≤ n) :
    path (train A C T n) (train A C T i).length = (train A C T i).prod := by
  obtain ⟨b,hb⟩ := train_ext A C T hi
  rw [path, hb, List.take_left]

theorem train_slots (A C : W) (T : ℕ → W) (hn : 0 < N) (ha : A.length ≤ 100*U)
    (hc : 9999*U ≤ C.length) (ht : ∀ i < N, C.length + (T i).length ≤ 10001*U)
    (ht' : ∀ i < N, (T i).length ≤ 100*U) :
    Slots (train A C T N) C (fun i ↦ (train A C T i).length) U N := by
  refine ⟨hn,hc, by have := ht _ hn; omega, ha, ?_, ?_, ?_⟩
  · cases N with
    | zero => omega
    | succ n =>
      change (train A C T (n+1)).length ≤ (train A C T n).length + C.length + 100*U
      rw [train, List.length_append, List.length_append]
      have := ht' n (by omega)
      omega
  · intro i hi
    rw [train, List.length_append, List.length_append]
    have := ht i (by omega)
    omega
  · intro i hi
    obtain ⟨b,hb⟩ := train_ext A C T hi
    exact ⟨train A C T i, T i ++ b, by rw [hb, train]; simp, rfl⟩

theorem train_reduced (hw : Reduced (A ++ C ++ R)) (hr : R ≠ [])
    (ht : ∀ i < N, Reduced (T i)) (hhead : ∀ i < N, (T i).head? = R.head?)
    (htail : ∀ i, i+1 < N → (T i).getLast? = A.getLast?) (hn : n ≤ N) :
    Reduced (train A C T n) ∧ (n < N → (train A C T n).getLast? = A.getLast?) := by
  have hw' := hw.sub List.infix_append_left
  induction n with
  | zero => exact ⟨hw'.sub List.infix_append_left, fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨htr, hlast⟩ := ih (by omega)
    have hC := htr.app (hw'.sub List.infix_append_right)
      (by rw [hlast hn]; exact (List.isChain_append.mp hw'.alt).2.2)
    constructor
    · rw [train]
      apply hC.app (ht _ hn)
      rw [hhead _ hn, List.getLast?_append, hlast hn]
      simpa only [List.getLast?_append] using (List.isChain_append.mp hw.alt).2.2
    · intro h
      have he : T n ≠ [] := by
        intro he
        exact hr (List.head?_eq_none_iff.mp ((hhead _ hn).symm.trans (by rw [he]; rfl)))
      rw [train, List.getLast?_append_of_ne_nil _ he, htail _ h]

theorem train_prod (A C R : W) (r : ℕ) (hN : 0 < N) (hn : n ≤ N) :
    (train A C (bridge A R r N) n).prod =
      ((List.range n).map (fun i ↦ (A++C++R).prod * word negBit posBit (r+3) i)).prod *
        (if n < N then A.prod else 1) := by
  induction n with
  | zero => simp [train,hN]
  | succ n ih =>
    rw [train, List.prod_append, List.prod_append, ih (by omega),
      if_pos (by omega : n < N), bridge, prod_normal, List.range_succ]
    simp [mul_assoc]

theorem train_regular (hw : Reduced (A ++ C ++ R)) (hn : ¬ Repeat (A ++ C ++ R) (8*h))
    (hr : r+3 ≤ h) (hu : 1000*h ≤ U)
    (ha : A.length = 24*h) (hr' : R.length = 24*h)
    (hc : 9999*U ≤ C.length) (hc' : C.length + 50*h ≤ 10001*U) (hN : 0 < N) :
    Regular r U (24*h) (train A C (bridge A R r N) N) := by
  let T := bridge A R r N
  have ht (i : ℕ) (_ : i < N) : (T i).length ≤ 50*h :=
    (bridge_ok hw hn hr ha hr' N i).2.2
  have hs := train_slots A C T hN (by omega : A.length ≤ 100*U) hc
    (fun i hi ↦ by have := ht i hi; omega) (fun i hi ↦ by have := ht i hi; omega)
  apply hs.regular r _ (C.prod * R.prod) A.prod (core_unique hw hn (by omega))
  intro i hi
  rw [train_path _ _ _ (by omega : i ≤ N), train_path _ _ _ (by omega : i+1 ≤ N),
    train, List.prod_append, List.prod_append]
  unfold T bridge
  rw [prod_normal, if_pos hi]
  group


theorem train_len (A C : W) (T : ℕ → W) (n : ℕ) :
    n * C.length ≤ (train A C T n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [train, List.length_append, List.length_append, Nat.succ_mul]
    omega

/-- An acceptable common high prefix retains all but 48h of its syllables
in each copy, and its group of copies is regular for the stack bound. -/
theorem chunk_regular (g : Letters) (hr : r+3 ≤ h) (hu : 1000*h ≤ U)
    (hn : ¬ Repeat (normal g) (8*h))
    (hd : 20000*U ≤ 2 * depth g + U) (hd' : 2 * depth g ≤ 20001*U) :
    Regular r U (24*h) (normal (chunk r g)) ∧
    2^(r+3) * depth g ≤ depth (chunk r g) + 2^(r+3) * (48*h) := by
  let w := normal g
  let A := w.take (24*h)
  let C := (w.drop (24*h)).take (w.length - 48*h)
  let R := (w.drop (24*h)).drop (w.length - 48*h)
  have he : w = A ++ C ++ R := by
    unfold A C R
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hlen : w.length = depth g := rfl
  have ha : A.length = 24*h := List.length_take_of_le (by omega)
  have hc : C.length = depth g - 48*h := by
    unfold C
    rw [List.length_take_of_le (by rw [List.length_drop]; omega), hlen]
  have hR : R.length = 24*h := by
    simp only [R, List.length_drop]
    omega
  have hw : Reduced (A ++ C ++ R) := he ▸ normal_reduced g
  have hn' : ¬ Repeat (A ++ C ++ R) (8*h) := by rw [← he]; exact hn
  let N := 2^(r+3)
  have hN : 0 < N := by unfold N; positivity
  let T := bridge A R r N
  have hb (i : ℕ) := bridge_ok hw hn' hr ha hR N i
  have htr : Reduced (train A C T N) :=
    (train_reduced hw (List.ne_nil_of_length_pos (by omega)) (T := T)
      (fun _ _ ↦ normal_reduced _) (fun i _ ↦ (hb i).1) (fun i hi ↦ (hb i).2.1 hi)
      (le_refl N)).1
  have hprod : (train A C T N).prod = chunk r g := by
    have e : (A ++ C ++ R).prod = g := by rw [← he]; exact prod_normal _
    rw [show T = bridge A R r N by rfl, train_prod _ _ _ _ hN le_rfl, if_neg (by omega), mul_one, e]
    rfl
  have hnorm : normal (chunk r g) = train A C T N := by rw [← hprod, htr.normal_prod]
  constructor
  · rw [hnorm]
    exact train_regular hw hn' hr hu ha hR (by omega) (by omega) hN
  · change N * depth g ≤ (normal (chunk r g)).length + N * (48*h)
    rw [hnorm, show depth g = C.length + 48*h by omega, Nat.mul_add]
    exact Nat.add_le_add_right (train_len _ _ _ _) _

end Stack
end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open List

theorem log_prod (l : List Letters) :
    logSize l.prod ≤ 20 + (l.map logSize).sum := by
  induction l with
  | nil => simpa using reduced_nil.upper.1
  | cons x l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    linarith only [ih, logSize_subadd x l.prod]

theorem pass_length {bs : List W} {w : W} (hp : Pass bs w) : w.length ≤ mass bs := by
  induction hp with
  | empty => simp [mass]
  | push _ hj ih =>
    simp only [mass, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at ih ⊢
    exact hj.length_le.trans (Nat.add_le_add_right ih _)

def pairs (r : ℕ) (g : Letters) (n : ℕ) : List W :=
  (List.range n).flatMap fun i ↦ [normal g, normal (word negBit posBit (r+3) i)]

theorem pairs_prop (r : ℕ) (g : Letters) (n : ℕ) :
    (∀ w ∈ pairs r g n, Reduced w) ∧
    (pairs r g n).length = 2*n ∧
    ((pairs r g n).map List.prod).prod =
      ((List.range n).map (fun i ↦ g * word negBit posBit (r+3) i)).prod ∧
    mass (pairs r g n) ≤ n * (depth g + 2*(r+3)) ∧
    (n:ℝ)*logSize g ≤ energy logSize (pairs r g n) ∧
    energy logSize (pairs r g n) ≤ (n:ℝ)*logSize g + n*(2*((r:ℝ)+3)+1)*20 := by
  induction n with
  | zero => simp [pairs,energy,mass]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih
    let H := word negBit posBit (r+3) n
    have hP : pairs r g (n+1) = pairs r g n ++ [normal g, normal H] := by
      simp [pairs, H, List.range_succ]
    have hd : (normal H).length ≤ 2*(r+3) := depth_word _ _
    have hlog : logSize H ≤ (2*((r:ℝ)+3)+1)*20 := by
      have h := (normal_reduced H).upper.1
      rw [prod_normal] at h
      exact h.trans (by gcongr; exact_mod_cast hd)
    rw [hP]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact h₁ w h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact normal_reduced _
    · simp only [List.length_append, List.length_cons, List.length_nil, h₂]
      omega
    · simp [List.range_succ, h₃, H]
    · simp only [mass, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.sum_nil, List.map_nil, Nat.succ_mul, depth] at h₄ ⊢
      omega
    · simp only [energy, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.sum_nil, List.map_nil, prod_normal, Nat.cast_succ] at h₅ ⊢
      linarith only [h₅, logSize_nonneg H]
    · simp only [energy, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.sum_nil, List.map_nil, prod_normal, Nat.cast_succ] at h₆ ⊢
      linarith only [h₆,hlog]

theorem accLoss_le (bs : List W) (n : ℕ) (h : ∀ w ∈ bs, w.length ≤ n) :
    accLoss logLoss bs ≤ bs.length * logLoss n := by
  induction bs with
  | nil => simp [accLoss]
  | cons x bs ih =>
    have hx := logLaw.mono (h x (by simp))
    have ht := ih (fun y hy ↦ h y (by simp [hy]))
    simp only [accLoss, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at ht ⊢
    linarith only [hx, ht]

theorem chunk_basic {r K h : ℕ} (hr : r+3 ≤ h) (hk : h ≤ K)
    {g : Letters} (hg : depth g ≤ 2*K) :
    depth (chunk r g) ≤ 2^(r+3) * (depth g + 2*h) ∧
    logSize (chunk r g) ≤ 20 + (2:ℝ)^(r+3) * logSize g +
      (2:ℝ)^(r+3)*(2*h+1)*20 ∧
    (2:ℝ)^(r+3) * logSize g + (depth (chunk r g) : ℝ)*20 ≤
      logSize (chunk r g) + 2*(2:ℝ)^(r+3) * logLoss (2*K) +
      ((2:ℝ)^(r+3) * ((depth g:ℝ)+2*h) + 10*(2:ℝ)^(r+3))*20 := by
  let N := 2^(r+3)
  let bs := pairs r g N
  obtain ⟨hrd, hlen, hp, hm, hlo, hhi⟩ := pairs_prop r g N
  change (bs.map List.prod).prod = chunk r g at hp
  obtain ⟨out,hpass,hout,hen⟩ := build_energy logLaw hrd
  have he : out.prod = chunk r g := hpass.prod.trans hp
  have hl : out.length = depth (chunk r g) := by rw [depth, ← he, hout.normal_prod]
  have hm' : mass bs ≤ N*(depth g + 2*h) :=
    hm.trans (Nat.mul_le_mul_left N (by omega))
  have hal := accLoss_le bs (2*K) (by
    intro w hw
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hg
    · exact (depth_word _ _).trans (by omega))
  constructor
  · rw [← hl]
    exact (pass_length hpass).trans hm'
  constructor
  · have hlog := log_prod (bs.map List.prod)
    rw [hp, List.map_map] at hlog
    change logSize (chunk r g) ≤ 20 + energy logSize bs at hlog
    have h' : (2:ℝ)^(r+3) = N := by simp [N]
    rw [h']
    have hrr : (r:ℝ)+3 ≤ h := by exact_mod_cast hr
    have hrc := mul_le_mul_of_nonneg_left hrr (show 0 ≤ (N:ℝ) by positivity)
    unfold bs at hlog
    linarith only [hlog, hhi, hrc]
  · have h' : (2:ℝ)^(r+3) = N := by simp [N]
    rw [h']
    change bs.length = 2*N at hlen
    change energy logSize bs + out.length * (20:ℝ) ≤ logSize out.prod + accLoss logLoss bs +
        ((mass bs : ℝ) + 5 * bs.length) * 20 at hen
    rw [he, hl, hlen, Nat.cast_mul, Nat.cast_ofNat] at hen
    rw [hlen, Nat.cast_mul, Nat.cast_ofNat] at hal
    have hmass : (mass bs : ℝ) ≤ N*((depth g:ℝ)+2*h) := by exact_mod_cast hm'
    change (N:ℝ) * logSize g ≤ energy logSize bs at hlo
    linarith only [hen, hlo, hal, hmass]

end Stack
end OrbitSuffix

namespace OrbitSuffix
namespace Stack

noncomputable def costs (r K U h : ℕ) (g : Letters) : ℝ :=
  ((K:ℝ)+1) + (2:ℝ)^(r+3) * ((h:ℝ)+Real.log (2*(K:ℝ)+2)) +
  (2:ℝ)^(r+3) * ((K:ℝ)+1) * defect U h g

theorem defect_nonneg (U h : ℕ) (g : Letters) : 0 ≤ defect U h g :=
  add_nonneg (by positivity) (wild_nonneg _ _)

theorem near_clean {U h : ℕ} {g : Letters} (hU : 0 < U) (hd : defect U h g < 1/2) :
    (¬ Repeat (normal g) (8*h)) ∧ 20000*U ≤ 2 * depth g + U ∧ 2 * depth g ≤ 20001*U := by
  unfold defect at hd
  have hl : 0 ≤ |(depth g : ℝ) - 10000*U| / U := by positivity
  have hr : |(depth g : ℝ) - 10000*U| / U < 1/2 := by linarith [wild_nonneg h g]
  have ha := abs_lt.mp ((div_lt_iff₀ (by positivity : 0 < (U:ℝ))).mp hr)
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have : wild h g = 1 := by unfold wild; rw [if_pos he]
    linarith
  · exact_mod_cast (show 20000*(U:ℝ) ≤ 2 * (depth g:ℝ) + U by linarith)
  · exact_mod_cast (show 2 * (depth g:ℝ) ≤ 20001*(U:ℝ) by linarith)

theorem bad_le (r U h : ℕ) (g : Letters) : bad r U h (normal g) ≤ depth g := by
  unfold bad depth
  split <;> omega

private theorem loss_chunk {r K : ℕ} {g : Letters} (hd : depth g ≤ 2^(r+3) * (4*K)) :
    logLoss (depth g) ≤ 2*(2:ℝ)^(r+3) + Real.log (2*(K:ℝ)+2) + 20 := by
  let N := (2:ℝ)^(r+3)
  have hd' : (depth g:ℝ) ≤ N * (4*K) := by unfold N; exact_mod_cast hd
  have hn : 1 ≤ N := one_le_pow₀ (by norm_num)
  have h : (depth g:ℝ)+2 ≤ 2*N*(2*K+2) := by linarith
  unfold logLoss
  have hx := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by linarith) (by positivity)] at hx
  exact add_le_add_left (hx.trans (add_le_add_left (Real.log_le_self (by linarith)) _)) _

theorem cost_floor (r K U h : ℕ) (g : Letters) : 1 ≤ costs r K U h g := by
  have hl : 0 ≤ Real.log (2*(K:ℝ)+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α:=ℝ) K)])
  have hd := defect_nonneg U h g
  unfold costs
  exact ((show (1:ℝ) ≤ K + 1 by simp).trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))

set_option maxHeartbeats 800000 in
theorem one_cost (r K U h : ℕ) (hr : r+3 ≤ h) (hu : 1000*h ≤ U) (hk : U ≤ K)
    (g : Letters) (hg : depth g ≤ 2*K) :
    logSize (chunk r g) ≤ (2:ℝ)^(r+3) * logSize g + 50000000 * costs r K U h g ∧
    (2:ℝ)^(r+3) * logSize g + logLoss (depth (chunk r g)) +
      (1600000 * (U:ℝ) + 9 + 2 * bad r U (24*h) (normal (chunk r g))) * 20 ≤
      logSize (chunk r g) + 50000000 * costs r K U h g := by
  let N := (2:ℝ)^(r+3)
  let L := Real.log (2*(K:ℝ)+2)
  let E := costs r K U h g
  have n₀ : 1 ≤ N := one_le_pow₀ (by norm_num)
  have n₁ : 0 ≤ N := by linarith
  have l₀ : 0 ≤ L := Real.log_nonneg (by have := (Nat.cast_nonneg (α:=ℝ) K); linarith)
  have e₀ : 1 ≤ E := cost_floor _ _ _ _ _
  have e₁ : E = K+1 + N*(h+L) + N*(K+1)*defect U h g := rfl
  have d₀ := defect_nonneg U h g
  have h₀ : 1 ≤ (h:ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have c₁ : N*(K+1)*defect U h g ≤ E := by rw [e₁]; exact le_add_of_nonneg_left (by positivity)
  have c₂ : (K:ℝ)+1 ≤ E := by
    rw [e₁]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have c₃ : N*(h+L) ≤ E := by
    rw [e₁]
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have c₄ : (U:ℝ) ≤ E := (show (U:ℝ) ≤ K by exact_mod_cast hk).trans (by linarith)
  have c₅ : N*h ≤ E := le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right l₀) n₁) c₃
  have c₆ : N*L ≤ E := le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) n₁) c₃
  have c₇ : N ≤ E := (le_mul_of_one_le_right n₁ h₀).trans c₅
  have c₈ : L ≤ E := (le_mul_of_one_le_left l₀ n₀).trans c₆
  obtain ⟨hd, hhigh, hlow⟩ := chunk_basic hr (by omega : h ≤ K) hg
  have hd' : depth (chunk r g) ≤ 2^(r+3)*(4*K) :=
    hd.trans (Nat.mul_le_mul_left _ (by omega))
  have hcost : logLoss (depth (chunk r g)) ≤ 2*N + L + 20 := loss_chunk hd'
  constructor
  · simp only [E, N] at e₀ c₅ c₇
    linarith only [e₀, c₅, c₇, hhigh]
  by_cases he : defect U h g < 1/2
  · obtain ⟨hn, hd₁, hd₂⟩ := near_clean (by omega : 0 < U) he
    obtain ⟨hrg, hdep⟩ := chunk_regular g hr hu hn hd₁ hd₂
    have hz : bad r U (24*h) (normal (chunk r g)) = 0 := by unfold bad; rw [if_pos hrg]
    rw [hz, Nat.cast_zero]
    have ha : N * (depth g:ℝ) ≤ depth (chunk r g) + N*(48*h) := by unfold N; exact_mod_cast hdep
    have loss : logLoss (2*K) = L+20 := by simp [logLoss,L]
    rw [loss] at hlow
    simp only [E, N] at e₀ c₄ c₅ c₆ c₇ c₈ hcost ha
    linarith only [hlow,e₀,c₄,c₅,c₆,c₇,c₈,hcost,ha]
  · have hnK : N*((K:ℝ)+1) ≤ 2*E := by
      have := mul_le_mul_of_nonneg_left (le_of_not_gt he) (show 0 ≤ N*((K:ℝ)+1) by positivity)
      linarith only [this,c₁]
    have hb : (bad r U (24*h) (normal (chunk r g)):ℝ) ≤ N*(4*K) := by
      unfold N
      exact_mod_cast (bad_le _ _ _ _).trans hd'
    have hx : logSize g ≤ (2*(K:ℝ)+1)*20 := by
      have hlim := (normal_reduced g).upper.1
      rw [prod_normal] at hlim
      exact hlim.trans (by gcongr; exact_mod_cast hg)
    have hy := mul_le_mul_of_nonneg_left hx n₁
    simp only [E, N] at e₀ c₄ c₇ c₈ hcost hnK hb hy n₁
    linarith only [logSize_nonneg (chunk r g), e₀,c₄,c₇,c₈,hcost,hnK,hb,hy,n₁]

end Stack
end OrbitSuffix

namespace OrbitSuffix
namespace Stack
open List

def packed (r : ℕ) (G : List Letters) : List W := G.map (fun g ↦ normal (chunk r g))

theorem costs_sum (r K U h : ℕ) (G : List Letters) :
    (G.map (costs r K U h)).sum =
      (((K:ℝ)+1) + (2:ℝ)^(r+3) * ((h:ℝ)+Real.log (2*(K:ℝ)+2))) * G.length +
      (2:ℝ)^(r+3) * ((K:ℝ)+1) * (G.map (defect U h)).sum := by
  induction G with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, List.length_cons,
      Nat.cast_add, Nat.cast_one, costs]
    ring

theorem costs_floor (r K U h : ℕ) (G : List Letters) :
    (G.length:ℝ) ≤ (G.map (costs r K U h)).sum := by
  induction G with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    linarith [cost_floor r K U h g]

set_option maxHeartbeats 600000 in
theorem costs_total (r K U h : ℕ) (hr : r+3 ≤ h) (hu : 1000*h ≤ U) (hk : U ≤ K)
    (G : List Letters) (hg : ∀ g ∈ G, depth g ≤ 2*K) :
    ((G.map (chunk r)).map logSize).sum ≤ (2:ℝ)^(r+3) * (G.map logSize).sum +
      50000000 * (G.map (costs r K U h)).sum ∧
    (2:ℝ)^(r+3) * (G.map logSize).sum + accLoss logLoss (packed r G) +
      (((1600000:ℝ)*U+9) * (packed r G).length +
        2 * ((packed r G).map (bad r U (24*h))).sum) * 20 ≤
      energy logSize (packed r G) + 50000000 * (G.map (costs r K U h)).sum := by
  induction G with
  | nil => simp [packed,accLoss,energy]
  | cons g gs ih =>
    obtain ⟨hl,hl'⟩ := ih (fun x hx ↦ hg _ (by simp [hx]))
    obtain ⟨he,he'⟩ := one_cost r K U h hr hu hk g (hg _ (by simp))
    simp only [packed,accLoss,energy,List.length_map,List.map_cons,List.sum_cons,prod_normal,
      List.length_cons,Nat.cast_succ,Nat.cast_add,depth] at hl' he' ⊢
    constructor
    · linarith only [hl,he]
    · linarith only [hl',he']

/-- Uniform two-sided estimate for a batch of arbitrary common prefixes.
Neither ordering nor uniqueness of the prefixes is needed. -/
theorem chunk_bound (r K U h : ℕ) (hr : r+3 ≤ h) (hu : 1000*h ≤ U) (hk : U ≤ K)
    (G : List Letters) (hg : ∀ g ∈ G, depth g ≤ 2*K) (hg0 : G ≠ []) :
    |logSize (G.map (chunk r)).prod - (2:ℝ)^(r+3) * (G.map logSize).sum| ≤
      100000000 * ((((K:ℝ)+1) + (2:ℝ)^(r+3) * ((h:ℝ)+Real.log (2*(K:ℝ)+2))) * G.length +
      (2:ℝ)^(r+3) * ((K:ℝ)+1) * (G.map (defect U h)).sum) := by
  have hred : ∀ w ∈ packed r G, Reduced w := by
    intro w hw
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hw
    exact normal_reduced _
  have hs := log_estimate r U (24*h) (by omega) (by omega) hred
  have hp : (packed r G).map List.prod = G.map (chunk r) := by
    simp only [packed, List.map_map, Function.comp_def, prod_normal]
  rw [hp] at hs
  obtain ⟨hl,hl'⟩ := costs_total r K U h hr hu hk G hg
  have hc : 1 ≤ (G.map (costs r K U h)).sum :=
    le_trans (by exact_mod_cast (List.length_pos_of_ne_nil hg0)) (costs_floor _ _ _ _ _)
  rw [← costs_sum, abs_le]
  constructor
  · linarith only [hs, hl', hc]
  · linarith only [hl, hc, log_prod (G.map (chunk r))]

end Stack
end OrbitSuffix

/-!
# Comparison of natural polynomials by packing their coefficients

If the coefficient sum of each polynomial is below B, then the digits
of the value at B are exactly the coefficients.
-/
namespace OrbitBounds
open Polynomial

def digitsLE (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => x == 0
  | k + 1, x, y => decide (x % B ≤ y % B) && digitsLE B k (x / B) (y / B)

lemma split_eval (p : ℕ[X]) (x : ℕ) :
    p.eval x = x * p.divX.eval x + p.coeff 0 := by
  calc
    _ = (X * p.divX + C (p.coeff 0)).eval x :=
      congrArg (eval x) p.X_mul_divX_add.symm
    _ = _ := by simp

lemma coeff_le_packed {B : ℕ} (hB : 0 < B) (p q : ℕ[X])
    (hp : p.eval 1 < B) (hq : q.eval 1 < B) (n : ℕ) {k : ℕ}
    (hd : digitsLE B k (p.eval B) (q.eval B)) : p.coeff n ≤ q.coeff n := by
  induction n generalizing p q k with
  | zero =>
    have ap : p.coeff 0 < B := by rw [split_eval] at hp; omega
    have aq : q.coeff 0 < B := by rw [split_eval] at hq; omega
    rw [split_eval, split_eval q] at hd
    cases k with
    | zero => simp [digitsLE] at hd; omega
    | succ k =>
      simp only [digitsLE, Bool.and_eq_true, decide_eq_true_iff, Nat.mul_add_mod,
        Nat.mod_eq_of_lt ap, Nat.mod_eq_of_lt aq] at hd
      exact hd.1
  | succ n ih =>
    have ap : p.coeff 0 < B := by rw [split_eval] at hp; omega
    have aq : q.coeff 0 < B := by rw [split_eval] at hq; omega
    rw [split_eval, split_eval q] at hd
    rw [split_eval] at hp hq
    rw [← coeff_divX, ← coeff_divX (p := q)]
    cases k with
    | zero =>
      simp [digitsLE, hB.ne'] at hd
      exact ih _ _ (by omega) (by omega) (k := 0) (by simp [digitsLE, hd])
    | succ k =>
      simp only [digitsLE, Bool.and_eq_true, Nat.mul_add_div hB, Nat.div_eq_of_lt ap,
        Nat.div_eq_of_lt aq, add_zero] at hd
      exact ih _ _ (by omega) (by omega) hd.2

def packTest (B k p q s t : ℕ) : Bool :=
  decide (s < B) && decide (t < B) && digitsLE B k p q

theorem pack_sound (B k : ℕ) (hb : 0 < B) (p q : ℕ[X])
    (h : packTest B k (p.eval B) (q.eval B) (p.eval 1) (q.eval 1))
    {x : ℝ} (hx : 0 ≤ x) :
    eval₂ (Nat.castRingHom ℝ) x p ≤ eval₂ (Nat.castRingHom ℝ) x q := by
  simp only [packTest, Bool.and_eq_true, decide_eq_true_iff] at h
  have hp : p.natDegree < max p.natDegree q.natDegree + 1 := by omega
  have hq : q.natDegree < max p.natDegree q.natDegree + 1 := by omega
  rw [eval₂_eq_sum_range' _ hp, eval₂_eq_sum_range' _ hq]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx i)
  simpa using Nat.cast_le (α := ℝ) |>.mpr
    (coeff_le_packed hb p q h.1.1 h.1.2 i h.2)
end OrbitBounds

/-!
# Positive-matrix potential and integer certificate
-/
namespace OrbitBounds
def coeffPos : List ℕ :=
  [ 0,
    89695047628352072335162492615543198593969138370085962917615161906397962519373234977359024360750308992398,
    0,
    438402420069675283925175651352304093628508241085418562261263186694161374113832636069766792562470548342857,
    0,
    10201294560460817154639664237565339788232451277241619592942982992614935570887811344546833742496344543961025,
    0,
    587260668261082872185116485742304907726086200061378466644577401751297094124974746160114296083670367850506523,
    0,
    62588232729034434632710680497280024283688725870221434403734291250066537654053813322001618941432827631974714390,
    0,
    9916604815349657123773854531986558246961244297474103071810534843442523311512366615155818689131468815201122748371,
    0,
    1760167646219131965595237546791250142635814687570723706168798005250583843189262092424006793265505335442811448511597,
    0,
    268244318338053229057897156389579515463118315907071224174282213945593929825068883407856085778774011840525751071203814,
    0,
    30251011962598640184794882125652033619577872807187915882243463344970249456586109578925110892721663680733295303379428658,
    0,
    2385617134507838167645826585738278491850247585375766662360701989062679133751849920194700649256999036032637945785762944271,
    0,
    129838837810674938843359585570588135496283281544442060049769879619358642970246351304220772233526949508486182766424781723135,
    0,
    4895249812865811750332683636468772226158138075121475901778393394402021784585337424735085087870638159172818853349985824060576,
    0,
    129046590855114551978805501821887961616955685656307084118948415595049941829143202946326477692607375518795659786957572181745337,
    0,
    2403071843824448724461229012735507733404651797361915061118405233593868796794251194185067314398063777484652481302832478316596459,
    0,
    31906476371693909179479509382957206507808167712521183107683598798744261513536765134096499171518365351405391618804212630716035618,
    0,
    304358212667316245644382896661935058866121360417484270470701747060193603302797485811744797085271485515950399418657233579186138714,
    0,
    2097492793383788019566925132289905134096006845405970728777461095755071665328471640437184545467551587423080648732304360130144007290,
    0,
    10477948490912624904817631060069287151142522597011206083459810714651424276197932730276155889581953328808097446894467776990332297441,
    0,
    37978175824459026976574331220096910720661042261742004604632786643739169326598545124348579915781480214512130269975978995400858317434,
    0,
    99719915937870080526010267980578403456043153948871881011061924725510768897098408881934859292113389381534670464951074508463988185953,
    0,
    188836891462290507463787691202658235104229109801776184709891920076000881489514491370153943068582180412507539604751050712830940333256,
    0,
    255906458963514449875485801592881409712120046155756310236487022804922983574268311678842364263787125952461859677373810486918651091191,
    0,
    245282327365398824075143445387305401301119680038383077055317847945038753178383286665946672224801734759098597112623859953414783649260,
    0,
    163514506748070291298522637381636881653678506311600509816394615846885574254595054734221749121229204330656496170932348409522518779879,
    0,
    74056550263738258518913124012224036939320665539519143993543414147898420527959466431789739558271545989720100785157990159937768664311,
    0,
    22051101814383903528293928521980660612035448954672307393255876944343186631808144186978859487808664333547867862279731535253550912507,
    0,
    4119206264785414423736951370780677873162236782337332202444253418696736531674193011231533683421254029232660599625015248033451944237,
    0,
    450304063745198617140709614785885485033079074411213232278373798309465513071308255236450506074960271888276294409661144835382492693,
    0,
    25789917723618614203750049618764974368298805932277214529764166086027673100988833150078517560265664059854527578554921544526566593,
    0,
    634360029719523709621981954855577313450242368148285606075179586066903597796918112649142394663327794228997336452381479544273205,
    0,
    4238421610943073238507532684067298068324306836213920139603932198236385898974754786824945619200019567548678323431517397635894,
    0 ]

def coeffNeg : List ℕ :=
  [ 22726461368295182373506833421657404468414853845080626228616360003196099591054472925050122068654762164663,
    0,
    168226870308672875609298685264520437707360853286629128754304788449951733671184314046423801893722499432800,
    0,
    1842906538094372894314884652568461339840054897517500479769886007010528520280067481923599320004963438626309,
    0,
    70665627391956779473806786126072238053500054283808507101378524196424770548024470371765194633465945241022292,
    0,
    5686756528890366530556326064172376927568801775499550415133738255710278231806827767323190039960504087760921748,
    0,
    761890543747482172585307679201594887046493652323893747610715618675230009671280453749244209360279709413503640817,
    0,
    132747592207888151577047115192589579997028116623213941154684649337202656112244544968579606127270308487402452714062,
    0,
    22417290628738347073975442844148238959981416146636126501717767563914482697766572691990425188981913160092236675273896,
    0,
    2972782395204061215227191495891773784543771682845017262302969229952693657246944496946740072633263724849691122222206136,
    0,
    281324864857543787978046899287216900082840468759147712480291097851090057775355609279327393565546189544033099253696192067,
    0,
    18434306321148724169625701797453525037027494897841940212253441455679328555422745965748583841922889048410151509385153416226,
    0,
    834240759620289264888767520429310936528911594019630655787463531930346648631799725644786477868643245851141121467914285153630,
    0,
    26266624606737086561554300832030256033237977972006131378801546346724406913702070139009742672987901657595276975437428047002275,
    0,
    581243452842061294704118985202207415416121446618290794751961398339909948871851914369768612335831065270161584891409372833841336,
    0,
    9129780034994442014187728234721006684045621688925082019329438869853827684467006844679772874180021006251059567098995530444263226,
    0,
    102662036580806371671261767803660132043993437892063109955372176219471868540483119539053460581218369150458874023793429649747657131,
    0,
    831912353790228619387500878077063602719868828808554624852920314597664978121930912175519752723290632027031201385972949510195001257,
    0,
    4879827913446234614298507345313488291527678391855435401553143810289414619600221558608678936978450834473580259371970654214434652255,
    0,
    20765187057085713735287327849652337329297779500436460130929880964579741181313984133314110710767921286873181387241471182951118744709,
    0,
    64083924815467043004132077350800123701710312165750356961016579492716007440031747283067961453507182511600320530706939297765903209712,
    0,
    143004997672826024467476177364015704508062804276581883896690004394461962362231322629592288175303470920761387428398280391002776372436,
    0,
    229362063779237139187484970992322386889143822632578248671488351064655525651649410207831545908730575572290967647252101770523391183086,
    0,
    261861856984897942069385744629901467526144685276854456159038310350509350059940408036005512226515762206645460186572631690240007573504,
    0,
    209836506900047641975889726328042570058733419928026139754588900582951118058540006099979428549292451938221617603124964713333973764443,
    0,
    115697208714233298858231694575208675463285786517332494977704218340742818630618826207010747476566010997633180531229322863692283993780,
    0,
    42693424328692315824128462601108961097597585744964244036288120739019316092029859310713392872014980957848327672584844782061161493154,
    0,
    10139716743267858998341528330496937147485407508758544753531857301562711431473461470592982215250953168944374028175501450614974097173,
    0,
    1464497059216865778538720886735245380979399990751565932480193399249243812211361122763418903547147401992997542157254829268660200648,
    0,
    117941650642566122481576342534179205645071628348251489217175336258145324669346872706240223192183825358867805256994638760648943645,
    0,
    4579770279105197265224413008228131640718992084773831288081708469450402048607873128694870374724817799072379709049338054024306111,
    0,
    64284500828659126002664245900104209788080260784836575985729853172333378464851730527223959323754519231421565336984706205063677,
    0,
    136422353001484693181688185150682786951233726221581962978697715406292393242106245608352037613895311639628428992217693592755 ]

def N : ℕ := 62
def denom : ℕ := 2 ^ N * N.factorial
def unit : ℕ := 1000000000000000000
def golden : ℕ := 618033988749894848
def low : ℕ := 401193465278882000
def high : ℕ := 401193465278890000

variable {R S : Type} [CommSemiring R] [CommSemiring S]

def form (x y : R) : List ℕ → R
  | [] => 0
  | c :: cs => (c : R) * y ^ cs.length + x * form x y cs

def series (f : ℕ → R) : ℕ → R
  | 0 => 0
  | k + 1 => series f k + f k

def taylor (x y : R) : R :=
  series (fun i ↦ ((denom / ((i+1) * 2^(i+1)) : ℕ) : R) *
    x^(i+1) * y^(N - (i+1))) N

lemma map_form (f : R →+* S) (x y : R) (c : List ℕ) :
    f (form x y c) = form (f x) (f y) c := by
  induction c with
  | nil => simp [form]
  | cons a c ih => simp only [form, map_add, map_mul, map_natCast, map_pow, ih]

lemma map_series (f : R →+* S) (u : ℕ → R) (n : ℕ) :
    f (series u n) = series (fun i ↦ f (u i)) n := by
  induction n with
  | zero => simp [series]
  | succ n ih => simp [series, ih]

lemma map_taylor (f : R →+* S) (x y : R) :
    f (taylor x y) = taylor (f x) (f y) := by
  simp only [taylor, map_series, map_mul, map_pow, map_natCast]

def sidePlus (t : ℕ) (x y : R) : R :=
  let s := x + y
  let p := s + x
  let q := s + y
  (unit : R) * (taylor 1 1 * s^N + form x s coeffNeg) * p^N * q^N +
    (t : R) * form s p coeffPos * s^N * q^N +
    ((unit - t : ℕ) : R) * form y q coeffPos * s^N * p^N

def sideMinus (t : ℕ) (x y : R) : R :=
  let s := x + y
  let p := s + x
  let q := s + y
  (unit : R) * form x s coeffPos * p^N * q^N +
    (t : R) * (form s p coeffNeg * s^N + taylor y s * p^N) * q^N +
    ((unit - t : ℕ) : R) * (form y q coeffNeg * s^N + taylor x s * q^N) * p^N

def sideBound (c : ℕ) (x y : R) : R :=
  let s := x + y
  ((c : R) * (denom : R)) * s^N * (s+x)^N * (s+y)^N

def upperExpr (t c : ℕ) (x y : R) := sideMinus t x y + sideBound c x y

lemma map_plus (f : R →+* S) (t : ℕ) (x y : R) :
    f (sidePlus t x y) = sidePlus t (f x) (f y) := by
  simp only [sidePlus, map_add, map_mul, map_one, map_pow, map_natCast, map_form, map_taylor]

lemma map_upper (f : R →+* S) (t c : ℕ) (x y : R) :
    f (upperExpr t c x y) = upperExpr t c (f x) (f y) := by
  simp only [upperExpr, sideMinus, sideBound, map_add, map_mul, map_pow, map_natCast,
    map_form, map_taylor]

def radix : ℕ := 2 ^ 1024

def test (t : ℕ) : Bool :=
  let p := sidePlus t radix 1
  let q := upperExpr t low radix 1
  let r := upperExpr t high radix 1
  let u := sidePlus t 1 (1 : ℕ)
  let v := upperExpr t low 1 (1 : ℕ)
  let w := upperExpr t high 1 (1 : ℕ)
  packTest radix 187 q p v u && packTest radix 187 p r u w &&
    decide (upperExpr t low 1 (0 : ℕ) ≤ sidePlus t 1 0) &&
    decide (sidePlus t 1 (0 : ℕ) ≤ upperExpr t high 1 0)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem testedLo : test golden := by decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem testedHi : test (golden+1) := by decide +kernel

end OrbitBounds

namespace OrbitBounds

section Pack
open Polynomial

theorem test_sound {t : ℕ} (ht : test t) (x : ℝ) (hx : 0 ≤ x) :
    upperExpr t low x 1 ≤ sidePlus t x 1 ∧ sidePlus t x 1 ≤ upperExpr t high x 1 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_iff] at ht
  have h1 := ht.1.1.1
  have h2 := ht.1.1.2
  have h : 0 < radix := pow_pos (by decide : 0 < (2 : ℕ)) _
  have a := pack_sound radix 187 h (upperExpr t low X 1) (sidePlus t X 1)
  have b := pack_sound radix 187 h (sidePlus t X 1) (upperExpr t high X 1)
  have en (r : ℕ) : (evalRingHom r) (X : ℕ[X]) = r := by simp
  have er : eval₂RingHom (Nat.castRingHom ℝ) x (X : ℕ[X]) = x := by simp
  simp only [← Polynomial.coe_evalRingHom, map_plus, map_upper, en, map_one] at a b
  have lo := a h1 hx
  have hi := b h2 hx
  change eval₂RingHom _ _ _ ≤ eval₂RingHom _ _ _ at lo hi
  simp only [map_plus, map_upper, er, map_one] at lo hi
  exact ⟨lo, hi⟩

theorem test_edge {t : ℕ} (ht : test t) :
    upperExpr t low (1 : ℝ) 0 ≤ sidePlus t 1 0 ∧
    sidePlus t (1 : ℝ) 0 ≤ upperExpr t high 1 0 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_iff] at ht
  have lo := Nat.cast_le (α := ℝ) |>.mpr ht.1.2
  have hi := Nat.cast_le (α := ℝ) |>.mpr ht.2
  change Nat.castRingHom ℝ _ ≤ Nat.castRingHom ℝ _ at lo hi
  simp only [map_plus, map_upper, map_one, map_zero] at lo hi
  exact ⟨lo, hi⟩
end Pack

lemma form_div {x y : ℝ} (hy : 0 < y) (n : ℕ) (c : List ℕ)
    (hc : c.length = n + 1) :
    form x y c = y^n * form (x/y) 1 c := by
  induction n generalizing c with
  | zero =>
    obtain _ | ⟨a,_ | ⟨b,c⟩⟩ := c <;> simp_all [form]

  | succ n ih =>
    cases c with
    | nil => simp at hc
    | cons a c =>
      have len : c.length = n + 1 := Nat.succ.inj hc
      rw [form, form, len, ih c len, pow_succ]
      field_simp
      ring

lemma series_sum (f : ℕ → ℝ) (n : ℕ) :
    series f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [Finset.sum_range_succ, series, ih]

lemma taylor_div {x y : ℝ} (hy : 0 < y) :
    taylor x y = y ^ N * taylor (x/y) 1 := by
  simp only [taylor, series_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i + 1 ≤ N := Finset.mem_range.mp hi
  rw [one_pow, mul_one, div_pow]
  field_simp
  have he : y^(N-(i+1)) * y^(i+1) = y^N := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  linear_combination ((denom / ((i+1)*2^(i+1)) : ℕ) : ℝ) * x^(i+1) * he

lemma lenP : coeffPos.length = N + 1 := by decide
lemma lenM : coeffNeg.length = N + 1 := by decide

noncomputable def corr (x : ℝ) : ℝ := (form x 1 coeffPos - form x 1 coeffNeg) / (denom : ℝ)
noncomputable def tay (x : ℝ) : ℝ := taylor x 1 / (denom : ℝ)
noncomputable def approx (r u : ℝ) := tay 1 - corr u +
  r * (corr (1 / (1+u)) - tay (1-u)) +
  (1-r) * (corr ((1-u)/(2-u)) - tay u)

lemma unit_pos : 0 < (unit : ℝ) := by unfold unit; positivity
lemma denom_pos : 0 < (denom : ℝ) := by
  exact_mod_cast show 0 < denom from by decide


set_option maxHeartbeats 1300000 in
lemma side_identity (t c : ℕ) (ht : t ≤ unit) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x + y) :
    sidePlus t x y - upperExpr t c x y =
    (denom:ℝ) * unit * (x+y)^N * (x+y+x)^N * (x+y+y)^N *
      (approx ((t:ℝ)/unit) (x/(x+y)) - (c:ℝ)/unit) := by
  have hp : 0 < x + y + x := by linarith
  have hq : 0 < x + y + y := by linarith
  have e : 1 - x/(x+y) = y/(x+y) := by field_simp; ring
  have e' : 1 / (1 + x/(x+y)) = (x+y)/(x+y+x) := by
    rw [show 1 + x/(x+y) = (x+y+x)/(x+y) by field_simp]
    field_simp
  have e'' : y/(x+y) / (2 - x/(x+y)) = y/(x+y+y) := by
    rw [show 2 - x/(x+y) = (x+y+y)/(x+y) by field_simp; ring]
    field_simp
  unfold upperExpr sideMinus sideBound sidePlus approx corr tay
  simp only [Nat.cast_sub ht, form_div hs N _ lenP, form_div hs N _ lenM,
    form_div hp N _ lenP, form_div hp N _ lenM, form_div hq N _ lenP,
    form_div hq N _ lenM, taylor_div hs, e, e', e'']
  have hd := denom_pos
  have hu := unit_pos
  field_simp
  ring

lemma normalized_bounds {t : ℕ} (ht : t ≤ unit) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x + y)
    (h : upperExpr t low x y ≤ sidePlus t x y ∧ sidePlus t x y ≤ upperExpr t high x y) :
    (low:ℝ)/unit ≤ approx ((t:ℝ)/unit) (x/(x+y)) ∧
      approx ((t:ℝ)/unit) (x/(x+y)) ≤ (high:ℝ)/unit := by
  have ha := sub_nonneg.mpr h.1
  have hb := sub_nonpos.mpr h.2
  rw [side_identity t low ht x y hx hy hs] at ha
  rw [side_identity t high ht x y hx hy hs] at hb
  have hu := unit_pos
  have hd := denom_pos
  have hp : 0 < (denom:ℝ)*unit*(x+y)^N*(x+y+x)^N*(x+y+y)^N := by positivity
  exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right ha hp),
    sub_nonpos.mp (nonpos_of_mul_nonpos_right hb hp)⟩

lemma rational_bounds {t : ℕ} (ht : t ≤ unit) (htest : test t)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (low:ℝ)/unit ≤ approx ((t:ℝ)/unit) u ∧ approx ((t:ℝ)/unit) u ≤ (high:ℝ)/unit := by
  rcases hu'.eq_or_lt with rfl|h
  · simpa using normalized_bounds ht 1 0 zero_le_one le_rfl (by norm_num) (test_edge htest)
  · have he : 0 < 1-u := by linarith
    have hf : 0 ≤ u/(1-u) := by positivity
    have eq : u/(1-u)/(u/(1-u)+1) = u := by
      rw [show u/(1-u)+1 = 1/(1-u) by field_simp; ring]
      field_simp
    simpa only [eq] using normalized_bounds ht _ 1 hf zero_le_one (by positivity)
      (test_sound htest _ hf)

end OrbitBounds

namespace OrbitBounds
noncomputable section
open Real

def theta : ℝ := (√5 - 1) / 2
def err : ℝ := 1 / 2^N
def dlo : ℝ := (low:ℝ) / unit - 2 * err
def dhi : ℝ := (high:ℝ) / unit + 2 * err
def left : ℝ := ((golden:ℝ)/unit) / 2 * dlo
def right : ℝ := ((golden:ℝ)/unit + 1 / (unit:ℝ)) / 2 * dhi

lemma theta_root : theta^2 + theta = 1 := by
  unfold theta
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma theta_range : (golden:ℝ)/unit ≤ theta ∧ theta ≤ ((golden+1:ℕ):ℝ)/unit := by
  unfold theta golden unit
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp := Real.sqrt_nonneg 5
  norm_num
  constructor <;> nlinarith

lemma theta_pos : 0 < theta :=
  lt_of_lt_of_le (by norm_num [unit,golden]) theta_range.1

lemma theta_lt : theta < 1 :=
  lt_of_le_of_lt theta_range.2 (by norm_num [unit,golden])

lemma tay_sum (x : ℝ) :
    tay x = ∑ i ∈ Finset.range N, (x/2)^(i+1) / ((i:ℝ)+1) := by
  simp only [tay, taylor, series_sum, Finset.sum_div, one_pow, mul_one]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : i+1 ≤ N := Finset.mem_range.mp hi
  have hd : (i+1)*2^(i+1) ∣ denom := by
    unfold denom
    rw [Nat.mul_comm (2^N)]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial (Nat.succ_pos i) h) (Nat.pow_dvd_pow 2 h)
  have he : ((denom / ((i+1)*2^(i+1)):ℕ):ℝ) * (((i:ℝ)+1) * 2^(i+1)) = (denom:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hp := denom_pos
  rw [div_pow]
  field_simp
  linear_combination x^(i+1) * he

lemma tay_error (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |tay x + log (1-x/2)| ≤ err := by
  rw [tay_sum]
  have h0 : |x/2| ≤ (1:ℝ)/2 := by rw [abs_of_nonneg (by positivity)]; linarith
  refine (abs_log_sub_add_sum_range_le (by linarith : |x/2| < 1) N).trans ?_
  calc
    _ ≤ ((1:ℝ)/2)^(N+1) / (1/2) := by
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) h0 _)
        (by norm_num) (by linarith)
    _ = err := by rw [pow_succ, div_pow, one_pow, err]; ring

lemma interpolate {p q r K M A B C : ℝ} (hpr : p ≤ r) (hrq : r ≤ q)
    (hp : K ≤ A + p * B + (1-p)*C ∧ A + p * B + (1-p)*C ≤ M)
    (hq : K ≤ A + q * B + (1-q)*C ∧ A + q * B + (1-q)*C ≤ M) :
    K ≤ A + r * B + (1-r)*C ∧ A + r * B + (1-r)*C ≤ M := by
  rcases le_total B C with h|h
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hrq) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr h)]
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hpr) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hrq) (sub_nonneg.mpr h)]

lemma approx_bounds (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (low:ℝ)/unit ≤ approx theta u ∧ approx theta u ≤ (high:ℝ)/unit :=
  interpolate theta_range.1 theta_range.2
    (rational_bounds (by decide) testedLo u hu hu')
    (rational_bounds (by decide) testedHi u hu hu')

def exactDrift (u : ℝ) :=
    theta * (log (1+u) + corr (1/(1+u))) +
    (1-theta) * (log (2-u) + corr ((1-u)/(2-u))) - corr u

lemma log_error (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |log (1+u) - (tay 1 - tay (1-u))| ≤ 2 * err := by
  have h1 := tay_error 1 (by norm_num) le_rfl
  have h2 := tay_error (1-u) (by linarith) (by linarith)
  rw [show 1-(1:ℝ)/2 = 2⁻¹ by norm_num, log_inv] at h1
  rw [show 1-(1-u)/2 = (1+u)/2 by ring, log_div (by positivity) (by norm_num)] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

lemma exact_bounds (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    dlo ≤ exactDrift u ∧ exactDrift u ≤ dhi := by
  have h1 := abs_le.mp (log_error u hu hu')
  have h2 := abs_le.mp (log_error (1-u) (by linarith) (by linarith))
  rw [show 1+(1-u) = 2-u by ring, show 1-(1-u) = u by ring] at h2
  have ht := theta_pos.le
  have hs : 0 ≤ 1-theta := by linarith [theta_lt]
  have h3 := approx_bounds u hu hu'
  unfold approx at h3
  unfold dlo dhi exactDrift
  constructor
  · linarith only [h3.1, mul_le_mul_of_nonneg_left h1.1 ht, mul_le_mul_of_nonneg_left h2.1 hs]
  · linarith only [h3.2, mul_le_mul_of_nonneg_left h1.2 ht, mul_le_mul_of_nonneg_left h2.2 hs]

end
end OrbitBounds

namespace OrbitBounds
noncomputable section
open Real
def decLo : ℝ := 1.1319882487943
def decHi : ℝ := 1.1319882487944

lemma slope_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    left ≤ theta / 2 * exactDrift u ∧ theta / 2 * exactDrift u ≤ right := by
  have h0 : 0 < dlo := by norm_num [dlo, low, unit, err, N]
  have h := exact_bounds u hu hu'
  constructor
  · exact mul_le_mul (div_le_div_of_nonneg_right theta_range.1 (by norm_num)) h.1 h0.le
      (by positivity [theta_pos])
  · have hf := theta_range.2
    rw [Nat.cast_add, Nat.cast_one, add_div] at hf
    exact mul_le_mul (div_le_div_of_nonneg_right hf (by norm_num))
      h.2 (h0.le.trans h.1) (by positivity)

def smallLeft (x y : ℕ) : Prop :=
  2 * unit^2 * (2^N * taylor x y + denom * y^N) + 2 * unit * golden * denom * y^N <
    golden * low * 2^N * denom * y^N

def smallRight (x y : ℕ) : Prop :=
  (golden+1) * (high * 2^N + 2 * unit) * denom * y^N + 2 * unit^2 * denom * y^N <
    2 * unit^2 * 2^N * taylor x y

lemma taylor_cast (x y : ℕ) (hy : 0 < y) :
    ((taylor x y : ℕ) : ℝ) = (y:ℝ)^N * taylor ((x:ℝ)/y) 1 := by
  change Nat.castRingHom ℝ _ = _
  rw [map_taylor, taylor_div (show 0 < Nat.castRingHom ℝ y from by simpa)]
  rfl

lemma left_real {x y : ℕ} (hy : 0 < y) (h : smallLeft x y) :
    tay ((x:ℝ)/y) + err < left := by
  have h' : (2 : ℝ) * unit^2 * (2^N * ((taylor x y : ℕ):ℝ) + (denom:ℝ) * (y:ℝ)^N) +
      2 * unit * golden * denom * (y:ℝ)^N < (golden:ℝ) * low * 2^N * denom * (y:ℝ)^N := by
    unfold smallLeft at h
    exact_mod_cast h
  rw [taylor_cast _ _ hy] at h'
  unfold left dlo tay err
  have hy' : 0 < (y:ℝ)^N := by positivity
  have hd := denom_pos
  have hu := unit_pos
  field_simp
  apply lt_of_mul_lt_mul_left _ hy'.le
  linarith only [h']

lemma right_real {x y : ℕ} (hy : 0 < y) (h : smallRight x y) :
    right < tay ((x:ℝ)/y) - err := by
  have h' : ((golden:ℝ)+1) * ((high:ℝ) * 2^N + 2 * unit) * denom * (y:ℝ)^N +
      2 * (unit:ℝ)^2 * denom * (y:ℝ)^N < 2 * (unit:ℝ)^2 * 2^N * ((taylor x y : ℕ):ℝ) := by
    unfold smallRight at h
    exact_mod_cast h
  rw [taylor_cast _ _ hy] at h'
  unfold right dhi tay err
  have hy' : 0 < (y:ℝ)^N := by positivity
  have hd := denom_pos
  have hu := unit_pos
  field_simp
  apply lt_of_mul_lt_mul_left _ hy'.le
  linarith only [h']

lemma left_cert : smallLeft 2639764975886 11319882487943 := by
  unfold smallLeft
  decide +kernel

lemma right_cert : smallRight 2639764975888 11319882487944 := by
  unfold smallRight
  decide +kernel

lemma loglow : log decLo < left := by
  have h := left_real (by decide) left_cert
  have e := abs_le.mp (tay_error ((2639764975886:ℝ)/11319882487943)
    (by norm_num) (by norm_num))
  rw [show (1:ℝ) - 2639764975886/11319882487943/2 = decLo⁻¹ by norm_num [decLo],
    log_inv] at e
  norm_num only [Nat.cast_ofNat] at h
  linarith

lemma loghigh : right < log decHi := by
  have h := right_real (by decide) right_cert
  have e := abs_le.mp (tay_error ((2639764975888:ℝ)/11319882487944)
    (by norm_num) (by norm_num))
  rw [show (1:ℝ) - 2639764975888/11319882487944/2 = decHi⁻¹ by norm_num [decHi],
    log_inv] at e
  norm_num only [Nat.cast_ofNat] at h
  linarith

end
end OrbitBounds

namespace OrbitBounds
noncomputable section
open Real

abbrev Vec := ℝ × ℝ
def Good (v : Vec) := 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ 0 < v.1 + v.2
def up (v : Vec) : Vec := (v.1+v.2,v.1)
def down (v : Vec) : Vec := (|v.1-v.2|,v.1)
def other (v : Vec) : Vec := (v.2,v.1+v.2)
def coord (v : Vec) := v.1 / (v.1 + v.2)
def weight (v : Vec) := log (v.1 + v.2)
def H (v : Vec) := weight v + corr (coord v)
def increment (v : Vec) :=
  (1-theta)*corr (coord v) + theta * (weight (down v) - weight v)
def seriesTerm (v : Vec) (j : ℕ) := theta^j * increment (down^[j] v)
def potential (v : Vec) := weight v + ∑' j, seriesTerm v j

lemma Good.coord_mem {v : Vec} (h : Good v) : coord v ∈ Set.Icc (0:ℝ) 1 := by
  unfold coord
  exact ⟨div_nonneg h.1 h.2.2.le, (div_le_one h.2.2).mpr (by linarith [h.2.1])⟩

lemma Good.up {v : Vec} (h : Good v) : Good (up v) := by
  exact ⟨h.2.2.le, h.1, add_pos_of_pos_of_nonneg h.2.2 h.1⟩

lemma Good.other {v : Vec} (h : Good v) : Good (other v) := by
  exact ⟨h.2.1, h.2.2.le, add_pos_of_nonneg_of_pos h.2.1 h.2.2⟩

lemma down_size {v : Vec} (h : Good v) :
    (v.1 + v.2) ≤ 2 * ((down v).1 + (down v).2) ∧
    ((down v).1 + (down v).2) ≤ 2 * (v.1 + v.2) := by
  obtain ⟨ha,hb,_⟩ := h
  simp only [down]
  rcases le_total v.1 v.2 with hl|hl
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith

lemma Good.down {v : Vec} (h : Good v) : Good (down v) := by
  refine ⟨abs_nonneg _,h.1,?_⟩
  linarith [(down_size h).1,h.2.2]

lemma weight_down {v : Vec} (h : Good v) : |weight (down v) - weight v| ≤ 1 := by
  have ha := log_le_log h.2.2 (down_size h).1
  have hb := log_le_log h.down.2.2 (down_size h).2
  rw [log_mul (by norm_num) h.down.2.2.ne'] at ha
  rw [log_mul (by norm_num) h.2.2.ne'] at hb
  rw [weight, weight, abs_le]
  constructor <;> linarith [log_two_lt_d9]

lemma corr_cont : Continuous corr := by
  have hh (cs : List ℕ) : Continuous (fun x : ℝ ↦ form x 1 cs) := by
    induction cs with
    | nil => simp [form, continuous_const]
    | cons c cs ih => simp only [form]; exact continuous_const.add (continuous_id.mul ih)
  exact ((hh _).sub (hh _)).div_const _

lemma term_bound : ∃ C : ℝ, ∀ v, Good v → ∀ j, ‖seriesTerm v j‖ ≤ theta^j*C := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (corr_cont.continuousOn (s := Set.Icc (0:ℝ) 1))
  refine ⟨(1-theta)*B + theta, fun v hv j ↦ ?_⟩
  have he : ∀ i : ℕ, Good (down^[i] v) := by
    intro i
    induction i with
    | zero => exact hv
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.down
  have hh := hB _ (he j).coord_mem
  have hs : 0 ≤ 1-theta := by linarith [theta_lt]
  simp only [seriesTerm, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos theta_pos j)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg theta_pos.le j)
  unfold increment
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (by simpa using hh) hs
  · rw [abs_mul, abs_of_pos theta_pos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (weight_down (he j)) theta_pos.le

lemma term_summable {v : Vec} (h : Good v) : Summable (seriesTerm v) := by
  obtain ⟨C,hC⟩ := term_bound
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one theta_pos.le theta_lt).mul_right C) (hC v h)

theorem bounded_difference :
    ∃ C : ℝ, ∀ v, Good v → |potential v - weight v| ≤ C := by
  obtain ⟨C,hC⟩ := term_bound
  refine ⟨∑' j : ℕ, theta ^ j * C, fun v h ↦ ?_⟩
  rw [potential, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hs := (term_summable h).norm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (hC v h)
    ((summable_geometric_of_lt_one theta_pos.le theta_lt).mul_right C))

lemma potential_rec {v : Vec} (h : Good v) :
    potential v = (1-theta) * H v + theta * potential (down v) := by
  have shiftEq (j : ℕ) : seriesTerm v (j+1) = theta * seriesTerm (down v) j := by
    rw [seriesTerm, seriesTerm, Function.iterate_succ_apply, pow_succ]
    ring
  rw [potential, potential, (term_summable h).tsum_eq_zero_add]
  simp only [shiftEq]
  rw [(term_summable h.down).tsum_mul_left]
  simp only [seriesTerm, pow_zero, one_mul, Function.iterate_zero_apply, increment, H]
  ring

lemma shift_one {v : Vec} (h : Good v) : down (up v) = other v := by
  simp [down, up, other, abs_of_nonneg h.2.1]

lemma shift_two {v : Vec} (h : Good v) : down (other v) = v := by
  simp [down, other, abs_of_nonneg h.1]

lemma potential_identity {v : Vec} (h : Good v) :
    (potential (up v) + potential (down v))/2 - potential v =
    theta/2 * (theta * H (up v) + (1-theta) * H (other v) - H v) := by
  have a := potential_rec h.up
  have b := potential_rec h.other
  have c := potential_rec h
  rw [shift_one h] at a
  rw [shift_two h] at b
  linear_combination a/2 + theta/2*b - (1+theta)/2*c +
    (potential v - H (up v) + H v - potential (down v))/2*theta_root

lemma H_identity {v : Vec} (h : Good v) :
    theta * H (up v) + (1-theta) * H (other v) - H v = exactDrift (coord v) := by
  have hp := h.2.2
  have hq := h.up.2.2
  have hr := h.other.2.2
  have hu := h.coord_mem
  have h1 : 1 + coord v = ((up v).1 + (up v).2) / (v.1 + v.2) := by
    simp only [coord, up]
    field_simp
  have h2 : 2 - coord v = ((other v).1 + (other v).2) / (v.1 + v.2) := by
    simp only [coord, other]
    field_simp
    ring
  have h3 : 1 - coord v = v.2 / (v.1 + v.2) := by
    unfold coord
    field_simp
    ring
  rw [exactDrift, h1, h2, h3, log_div hq.ne' hp.ne', log_div hr.ne' hp.ne']
  rw [one_div, inv_div, div_div_div_cancel_right₀ hp.ne']
  unfold H coord weight
  change theta * (log ((up v).1 + (up v).2) + corr (((v.1+v.2)) / ((up v).1 + (up v).2))) +
    (1-theta) * (log ((other v).1 + (other v).2) + corr (v.2 / ((other v).1 + (other v).2))) -
    (log (v.1+v.2) + corr (v.1/(v.1+v.2))) = _
  ring

theorem potential_bounds {v : Vec} (h : Good v) :
    left ≤ (potential (up v) + potential (down v))/2 - potential v ∧
      (potential (up v) + potential (down v))/2 - potential v ≤ right := by
  rw [potential_identity h, H_identity h]
  exact slope_bounds h.coord_mem.1 h.coord_mem.2

end
end OrbitBounds

namespace OrbitSuffix
open OrbitBounds Real Filter
noncomputable section

lemma short_word (n j : ℕ) : Short n (word negBit posBit n j) := by
  induction n generalizing j with
  | zero => exact short_one
  | succ n ih =>
    rw [word]
    split
    · exact (ih _).extend 0
    · exact (ih _).extend 1

def rowvec (g : Letters) : Vec := (|(rep g 0 0:ℝ)|, |(rep g 0 1:ℝ)|)

lemma rowvec_eq (g : Letters) : (rowvec g).1 + (rowvec g).2 = (rowSize (rep g) 0:ℝ) := by
  simp [rowvec, rowSize]

lemma Short.good {n : ℕ} {g : Letters} (h : Short n g) : Good (rowvec g) := by
  refine ⟨abs_nonneg _, abs_nonneg _, ?_⟩
  rw [rowvec_eq]
  have hp : 0 < size (rep g) := by linarith [size_rep g]
  have hq := pos_of_mul_pos_right (hp.trans_le (h.row 0)) (by positivity)
  exact_mod_cast hq

def obs (g : Letters) := potential (rowvec g)

private lemma row_step (g : Letters) :
    obs (g * negBit) + obs (g * posBit) =
      potential (up (rowvec g)) + potential (down (rowvec g)) := by
  have h : ∀ x y : ℝ,
      potential (|-x + -y|, |x|) + potential (|-x + y|, |x|) =
      potential (|x| + |y|, |x|) + potential (abs (|x| - |y|), |x|) := by
    intro x y
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos (by linarith : -x + -y ≤ 0),
        show -(-x + -y) = x+y by ring, show -x+y = -(x-y) by ring, abs_neg]
    · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos (by linarith : -x+y ≤ 0),
        show -(-x+y) = x + -y by ring, show -x + -y = -(x- -y) by ring, abs_neg, add_comm]
    · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg (by linarith : 0 ≤ -x+y),
        show -x + -y = -x-y by ring, add_comm]
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg (by linarith : 0 ≤ -x + -y),
        show -x+y = -x- -y by ring]
  have hn : rep negBit = !![-1,1;-1,0] := rep_encode 0
  have hp : rep posBit = !![-1,1;1,0] := rep_encode 1
  simpa [obs,rowvec,up,down,map_mul,hn,hp,Matrix.mul_apply,Fin.sum_univ_two] using
    h (rep g 0 0) (rep g 0 1)

lemma obs_step {n : ℕ} {g : Letters} (hg : Short n g) :
    obs g + left ≤ (obs (g * negBit) + obs (g * posBit))/2 ∧
    (obs (g * negBit) + obs (g * posBit))/2 ≤ obs g + right := by
  rw [row_step]
  have h := potential_bounds hg.good
  unfold obs
  constructor <;> linarith

lemma obs_fair (n : ℕ) :
    obs 1 + n * left ≤ fair obs n ∧ fair obs n ≤ obs 1 + n * right := by
  induction n with
  | zero => simp
  | succ n ih =>
    have lo : fair (fun g ↦ obs g + left) n ≤ fair obs (n+1) := by
      rw [fair_succ]
      exact fair_le n fun j _ ↦ (obs_step (short_word n j)).1
    have hi : fair obs (n+1) ≤ fair (fun g ↦ obs g + right) n := by
      rw [fair_succ]
      exact fair_le n fun j _ ↦ (obs_step (short_word n j)).2
    rw [fair_add obs (fun _ ↦ left),fair_const] at lo
    rw [fair_add obs (fun _ ↦ right),fair_const] at hi
    push_cast
    constructor <;> linarith

lemma obs_log :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      obs 1 - C + n * left ≤ fair logSize n ∧
      fair logSize n ≤ obs 1 + C + n * right + log (48*(n:ℝ)^2) := by
  obtain ⟨C,hC⟩ := bounded_difference
  refine ⟨C,fun n hn ↦ ?_⟩
  have point {g : Letters} (hg : Short n g) :
      obs g ≤ logSize g + C ∧ logSize g ≤ (obs g + C) + log (48*(n:ℝ)^2) := by
    have hp := hg.good
    have he : |obs g - weight (rowvec g)| ≤ C := hC _ hp
    rw [abs_le,weight,rowvec_eq] at he
    have hb := hp.2.2
    rw [rowvec_eq] at hb
    have hc : (0:ℝ) < n := by exact_mod_cast hn
    have hL : log (rowSize (rep g) 0:ℝ) ≤ logSize g :=
      Real.log_le_log hb (by exact_mod_cast rowSize_le _ _)
    have hR : (size (rep g):ℝ) ≤ 48*(n:ℝ)^2 * (rowSize (rep g) 0:ℝ) := by
      have e : 3*(2*(n:ℤ)+2) ≤ 48*(n:ℤ)^2 := by nlinarith [show (1:ℤ) ≤ n by omega]
      have hp' : 0 ≤ rowSize (rep g) 0 := by unfold rowSize; positivity
      exact_mod_cast (hg.row 0).trans (mul_le_mul_of_nonneg_right e hp')
    have hj := Real.log_le_log (size_cast_pos g) hR
    rw [Real.log_mul (by positivity) hb.ne'] at hj
    change logSize g ≤ _ at hj
    constructor <;> linarith
  have lo : fair obs n ≤ fair (fun g ↦ logSize g + C) n :=
    fair_le n fun j _ ↦ (point (short_word n j)).1
  have hi : fair logSize n ≤ fair (fun g ↦ (obs g + C) + log (48*(n:ℝ)^2)) n :=
    fair_le n fun j _ ↦ (point (short_word n j)).2
  rw [fair_add logSize (fun _ ↦ C), fair_const] at lo
  rw [fair_add (fun g ↦ obs g + C) (fun _ ↦ log (48*(n:ℝ)^2)), fair_const,
    fair_add obs (fun _ ↦ C), fair_const] at hi
  constructor <;> linarith [obs_fair n]

theorem fair_limit_bounds {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ fair logSize n / n) atTop (nhds L)) :
    log decLo < L ∧ L < log decHi := by
  obtain ⟨C,hC⟩ := obs_log
  have lo : Tendsto (fun n : ℕ ↦ (obs 1-C)/(n:ℝ) + left) atTop (nhds left) := by
    simpa using (tendsto_const_nhds (x := obs 1 - C) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add_const left
  have hi : Tendsto (fun n : ℕ ↦ (obs 1+C)/(n:ℝ) + right + log (48*(n:ℝ)^2)/n)
      atTop (nhds right) := by
    simpa using ((tendsto_const_nhds (x := obs 1 + C) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add_const right).add overhead_limit
  constructor
  · refine loglow.trans_le (le_of_tendsto_of_tendsto lo hL ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hh := div_le_div_of_nonneg_right (hC n hn).1 hn'.le
    simpa [add_div, hn'.ne'] using hh
  · refine lt_of_le_of_lt (le_of_tendsto_of_tendsto hL hi ?_) loghigh
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hh := div_le_div_of_nonneg_right (hC n hn).2 hn'.le
    simpa only [add_div, mul_div_cancel_left₀ _ hn'.ne'] using hh

end
end OrbitSuffix

/-!
# L1 concentration of nonnegative subadditive word costs
Both the first moment and the square root of the second moment are subadditive.
Doubling the word length forces equality of their asymptotic slopes.
-/
namespace OrbitSuffix
noncomputable section
open Real Filter

theorem mean_mono {f g : Letters → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) :
    fair f n ≤ fair g n := fair_le n fun _ _ ↦ h _

theorem mean_scale (a : ℝ) (f : Letters → ℝ) (n : ℕ) :
    fair (fun x ↦ a * f x) n = a * fair f n := by
  simp only [fair, ← Finset.mul_sum, mul_div_assoc]

theorem mean_affine (a b : ℝ) (f : Letters → ℝ) (n : ℕ) :
    fair (fun x ↦ a * f x + b) n = a * fair f n + b := by
  rw [fair_add (fun x ↦ a * f x) (fun _ ↦ b), fair_const, mean_scale]

theorem mean_nonneg {f : Letters → ℝ} (hf : ∀ x, 0 ≤ f x) (n : ℕ) : 0 ≤ fair f n := by
  simpa only [fair_const] using mean_mono (f := fun _ ↦ 0) hf n

def moment (F : Letters → ℝ) (n : ℕ) := fair (fun x ↦ (F x)^2) n
lemma moment_nonneg (F : Letters → ℝ) (n) : 0 ≤ moment F n :=
  mean_nonneg (fun x ↦ sq_nonneg (F x)) n

lemma moment_lower (F : Letters → ℝ) (n) : (fair F n)^2 ≤ moment F n := by
  let c := fair F n
  have h : fair (fun x ↦ (2*c)*F x + -(c^2)) n ≤ moment F n :=
    mean_mono (fun x ↦ show (2*c)*F x + -(c^2) ≤ (F x)^2 from by
      nlinarith [sq_nonneg (F x - c)]) n
  rw [mean_affine] at h
  unfold c at h
  linarith

lemma mean_subadd {F : Letters → ℝ} (h : ∀ x y, F (x*y) ≤ F x + F y) :
    Subadditive (fair F) := by
  intro m n
  rw [fair_split]
  calc
    _ ≤ fair (fun x ↦ fair (fun y ↦ F x + F y) n) m :=
      mean_mono (fun x ↦ mean_mono (h x) n) m
    _ = _ := by
      simp only [fair_add, fair_const]

lemma moment_join {F : Letters → ℝ} (h0 : ∀ x, 0 ≤ F x)
    (h : ∀ x y, F (x*y) ≤ F x + F y) (m n : ℕ) :
    moment F (m+n) ≤ moment F m + moment F n + 2 * fair F m * fair F n := by
  unfold moment
  rw [fair_split]
  let Φ (x y : Letters) := (F x)^2 + (F y)^2 + (2*F x)* F y
  calc
    _ ≤ fair (fun x ↦ fair (Φ x) n) m := by
      refine mean_mono (fun x ↦ mean_mono (fun y ↦ ?_) n) m
      unfold Φ
      nlinarith [pow_le_pow_left₀ (h0 (x*y)) (h x y) 2]
    _ = fair (fun x ↦ ((F x)^2 + moment F n) + (2*fair F n) * F x) m := by
      congr 1
      funext x
      unfold Φ moment
      rw [fair_add (fun y ↦ (F x)^2 + (F y)^2) (fun y ↦ (2*F x) * F y),
        mean_scale, fair_add (fun _ ↦ (F x)^2) (fun y ↦ (F y)^2), fair_const]
      ring
    _ = _ := by
      rw [fair_add (fun x ↦ (F x)^2 + moment F n) (fun x ↦ (2*fair F n)*F x),
        mean_scale, fair_add (fun x ↦ (F x)^2) (fun _ ↦ moment F n), fair_const]
      unfold moment
      ring

lemma mean_le_rms (F : Letters → ℝ) (n : ℕ) : fair F n ≤ √(moment F n) :=
  Real.le_sqrt_of_sq_le (moment_lower F n)

lemma rms_subadd {F : Letters → ℝ} (h0 : ∀ x, 0 ≤ F x)
    (h : ∀ x y, F (x*y) ≤ F x + F y) :
    Subadditive (fun n ↦ √(moment F n)) := by
  intro m n
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have hc := mul_le_mul (mean_le_rms F m) (mean_le_rms F n)
    (mean_nonneg h0 n) (sqrt_nonneg _)
  nlinarith only [moment_join h0 h m n, hc, Real.sq_sqrt (moment_nonneg F m),
    Real.sq_sqrt (moment_nonneg F n)]

lemma sub_limit {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) (hs : Subadditive a) :
    ∃ c, 0 ≤ c ∧ Tendsto (fun n ↦ a n / (n:ℝ)) atTop (nhds c) := by
  have hp (n : ℕ) : 0 ≤ a n / n := div_nonneg (h0 n) (Nat.cast_nonneg _)
  have hl := hs.tendsto_lim ⟨0, by rintro _ ⟨n,rfl⟩; exact hp n⟩
  exact ⟨_,le_of_tendsto_of_tendsto tendsto_const_nhds hl (Eventually.of_forall hp),hl⟩

lemma moment_limit {F : Letters → ℝ} (h0 : ∀ x, 0 ≤ F x)
    (h : ∀ x y, F (x*y) ≤ F x + F y) {c : ℝ}
    (hc : Tendsto (fun n ↦ fair F n / (n:ℝ)) atTop (nhds c)) :
    Tendsto (fun n ↦ moment F n / (n:ℝ)^2) atTop (nhds (c^2)) := by
  obtain ⟨d,_,hd⟩ := sub_limit (fun n ↦ Real.sqrt_nonneg _) (rms_subadd h0 h)
  have hl : Tendsto (fun n ↦ moment F n / (n:ℝ)^2) atTop (nhds (d^2)) := by
    simpa only [div_pow, Real.sq_sqrt (moment_nonneg F _)] using hd.pow 2
  have hdbl : Tendsto (fun n : ℕ ↦ n+n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n n) tendsto_id
  have h₁ : c^2 ≤ d^2 := by
    refine le_of_tendsto_of_tendsto (hc.pow 2) hl (Eventually.of_forall fun n ↦ ?_)
    simp only [div_pow]
    exact div_le_div_of_nonneg_right (moment_lower F n) (sq_nonneg _)
  have h₂ : d^2 ≤ (d^2 + c^2)/2 := by
    refine le_of_tendsto_of_tendsto (hl.comp hdbl) ((hl.add (hc.pow 2)).div_const 2) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    change moment F (n+n) / ((↑(n+n:ℕ)):ℝ)^2 ≤
      (moment F n / (n:ℝ)^2 + (fair F n / (n:ℝ))^2) / 2
    push_cast
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [div_pow]
    field_simp
    linarith only [moment_join h0 h n n]
  rwa [← show d^2 = c^2 from by linarith]

lemma mean_deviation (F : Letters → ℝ) (c : ℝ) (n : ℕ) :
    (fair (fun g ↦ |F g/(n:ℝ)-c|) n)^2 ≤
      moment F n/(n:ℝ)^2 - 2*c*(fair F n/(n:ℝ)) + c^2 := by
  apply (moment_lower _ _).trans
  let d := (n:ℝ)
  have he (g : Letters) : |F g/(n:ℝ)-c|^2 =
      (1/d^2)*(F g)^2 + (-2*c/d)*(F g) + c^2 := by
    unfold d
    rw [sq_abs]
    ring
  unfold moment
  simp only [he]
  rw [fair_add (fun g ↦ (1/d^2)*(F g)^2 + (-2*c/d)*F g) (fun _ ↦ c^2),
    fair_add (fun g ↦ (1/d^2)*(F g)^2) (fun g ↦ (-2*c/d)*F g), fair_const,
    mean_scale _ (fun g ↦ (F g)^2), mean_scale _ F]
  unfold d
  exact le_of_eq (by ring)

theorem fair_concentrates (F : Letters → ℝ) (nonneg : ∀ g, 0 ≤ F g)
    (subadd : ∀ g h, F (g*h) ≤ F g + F h) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun n ↦ fair F n/(n:ℝ)) atTop (nhds c) ∧
      Tendsto (fun n : ℕ ↦ fair (fun g ↦ |F g/(n:ℝ)-c|) n) atTop (nhds 0) := by
  obtain ⟨c,hc,h⟩ := sub_limit (mean_nonneg nonneg) (mean_subadd subadd)
  refine ⟨c,hc,h,?_⟩
  have h2 := moment_limit nonneg subadd h
  have h3 := ((h2.sub (h.const_mul (2*c))).add_const (c^2)).sqrt
  rw [show c^2 - 2*c*c + c^2 = 0 by ring, Real.sqrt_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun n ↦ mean_nonneg (fun g ↦ abs_nonneg _) n) ?_
  exact Eventually.of_forall fun n ↦ Real.le_sqrt_of_sq_le (mean_deviation F c n)

end
end OrbitSuffix

namespace OrbitSuffix.Stack
open Filter

def Bundled (digit : ℕ → ℕ) : Prop :=
  ∀ r K₀ : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ (K b c : ℕ) (a z : Letters) (V : List (ℕ × ℕ)),
      K₀ ≤ K ∧ V.Nodup ∧ (∀ p ∈ V, p.1 ≤ K ∧ p.2 < 2^p.1) ∧
      K*2^K*2^(r+3) ≤ 16*n ∧ b+c ≤ 2^(r+8)*(K+r+10) ∧
      n = b+c+2^(r+3)*(V.map (fun p ↦ p.1+r+3)).sum ∧
      Short b a ∧ Short c z ∧
      stream digit n = a * (V.map (fun p ↦ chunk r (word negBit posBit p.1 p.2))).prod * z

end OrbitSuffix.Stack

namespace OrbitSuffix.Stack
noncomputable section
open Filter Real
abbrev Positions := List (ℕ × ℕ)
def atPos (p : ℕ × ℕ) := word negBit posBit p.1 p.2
def total (V : Positions) (f : ℕ × ℕ → ℝ) := (V.map f).sum

structure Sample (K : ℕ) (V : Positions) : Prop where
  unique : V.Nodup
  incl : ∀ p ∈ V, p.1 ≤ K ∧ p.2 < 2^p.1

lemma total_add (V : Positions) (f g : ℕ × ℕ → ℝ) :
    total V (fun p ↦ f p + g p) = total V f + total V g := List.sum_map_add

lemma total_scale (V : Positions) (a : ℝ) (f : ℕ × ℕ → ℝ) :
    total V (fun p ↦ a * f p) = a * total V f := List.sum_map_mul_left V f a

lemma total_const (V : Positions) (a : ℝ) :
    total V (fun _ ↦ a) = V.length * a := by
  simp [total]

lemma total_le {V : Positions} {f g : ℕ × ℕ → ℝ}
    (h : ∀ p ∈ V, f p ≤ g p) : total V f ≤ total V g := by
  induction V with
  | nil => simp [total]
  | cons p V ih =>
    exact add_le_add (h p (by simp)) (ih (fun q hq ↦ h q (by simp [hq])))

private def row (q : ℕ) := (Finset.range (2^q)).image (fun j ↦ (q,j))
private lemma row_mem {q : ℕ} {p : ℕ × ℕ} :
    p ∈ row q ↔ p.1 = q ∧ p.2 < 2^q := by
  rcases p with ⟨a,b⟩
  simp [row,eq_comm,and_comm]

lemma Sample.major {V : Positions} {K : ℕ} (hs : Sample K V) (f : ℕ × ℕ → ℝ)
    (h : ∀ p : ℕ × ℕ, p.1 ≤ K → 0 ≤ f p) :
    total V f ≤ ∑ q ∈ Finset.range (K+1), ∑ j ∈ Finset.range (2^q), f (q,j) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.range (K+1))) row := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hne ((row_mem.mp hp).1.symm.trans (row_mem.mp hq).1)
  rw [total, ← List.sum_toFinset _ hs.unique]
  calc
    _ ≤ ∑ p ∈ (Finset.range (K+1)).biUnion row, f p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        have hi := hs.incl p (List.mem_toFinset.mp hp)
        exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_range.mpr (by omega),
          row_mem.mpr ⟨rfl,hi.2⟩⟩
      · intro p hp _
        obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
        exact h p ((row_mem.mp hp).1.le.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ = _ := by
      rw [Finset.sum_biUnion hd]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_image (by intro a _ b _ he; exact (Prod.mk.inj he).2)

lemma two_sum (K : ℕ) : ∑ q ∈ Finset.range (K+1), (2:ℝ)^q ≤ 2*2^K := by
  induction K with
  | zero => norm_num
  | succ K ih => rw [Finset.sum_range_succ, pow_succ]; linarith

lemma gap_sum (K : ℕ) :
    ∑ q ∈ Finset.range (K+1), (2:ℝ)^q * ((K:ℝ)-q) ≤ 2*2^K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    push_cast
    simp only [sub_self,mul_zero,add_zero]
    have e (q : ℕ) : (2:ℝ)^q * ((K:ℝ)+1-q) = 2^q*(K-q:ℝ)+2^q := by ring
    simp only [e, Finset.sum_add_distrib]
    linarith [two_sum K]

lemma Sample.card {V : Positions} {K : ℕ} (hs : Sample K V) :
    (V.length : ℝ) ≤ 2*2^K := by
  have h := hs.major (fun _ ↦ 1) (by intros; norm_num)
  rw [total_const, mul_one] at h
  exact h.trans (by simpa using two_sum K)

lemma Sample.gap {V : Positions} {K : ℕ} (hs : Sample K V) :
    total V (fun p ↦ (K:ℝ)-p.1) ≤ 2*2^K := by
  have h := hs.major (fun p ↦ (K:ℝ)-p.1) (by
    intro p hp
    exact sub_nonneg.mpr (by exact_mod_cast hp))
  exact h.trans (by simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat] using gap_sum K)

def cost (F : Letters → ℝ) (a : ℝ) (p : ℕ × ℕ) := |F (atPos p) - a*p.1|
def costAvg (F : Letters → ℝ) (a : ℝ) (q : ℕ) :=
  fair (fun g ↦ |F g - a*q|) q

def fullCost (F : Letters → ℝ) (a : ℝ) (K : ℕ) :=
  ∑ q ∈ Finset.range (K+1), (2:ℝ)^q * costAvg F a q

lemma cost_nonneg (F : Letters → ℝ) (a : ℝ) (q : ℕ) : 0 ≤ costAvg F a q :=
  mean_nonneg (fun _ ↦ abs_nonneg _) _

lemma Sample.cost {V : Positions} {K : ℕ} (hs : Sample K V) (F : Letters → ℝ) (a : ℝ) :
    total V (Stack.cost F a) ≤ fullCost F a K := by
  apply (hs.major _ (by intros; exact abs_nonneg _)).trans
  unfold fullCost costAvg fair Stack.cost atPos
  refine le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_)
  field_simp

end
end OrbitSuffix.Stack

namespace OrbitSuffix.Stack
noncomputable section
open Real Filter OrbitBounds

def Concen (F : Letters → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n ↦ fair F n/(n:ℝ)) atTop (nhds a) ∧
  Tendsto (fun n : ℕ ↦ fair (fun g ↦ |F g/(n:ℝ)-a|) n) atTop (nhds 0)

lemma calc_avg {F : Letters → ℝ} {a : ℝ} (hc : Concen F a) :
    Tendsto (fun n : ℕ ↦ costAvg F a n / n) atTop (nhds 0) := by
  refine hc.2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  change fair _ n = costAvg F a n / n
  rw [div_eq_inv_mul, costAvg, ← mean_scale]
  congr 1
  funext x
  rw [← div_eq_inv_mul, ← abs_of_pos hp, ← abs_div, abs_of_pos hp]
  congr 1
  field_simp

lemma finite_cap {F : Letters → ℝ} {a : ℝ} (hc : Concen F a)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q, costAvg F a q ≤ ε*q+C := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((calc_avg hc).eventually_lt_const he |>.and (eventually_ge_atTop 1))
  obtain ⟨C,hC⟩ := ((Finset.range m).finite_toSet.image (costAvg F a)).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun q ↦ ?_⟩
  rcases lt_or_ge q m with h|h
  · have h' : costAvg F a q ≤ C :=
      hC ⟨q,Finset.mem_range.mpr h,rfl⟩
    exact (h'.trans (le_max_left _ _)).trans (le_add_of_nonneg_left (by positivity))
  · have hp : 0 < (q:ℝ) := by exact_mod_cast (hm q h).2
    exact ((div_lt_iff₀ hp).mp (hm q h).1).le.trans (le_add_of_nonneg_right (le_max_right _ _))

def costRate (F : Letters → ℝ) (a : ℝ) (K : ℕ) :=
  fullCost F a K / (K * (2:ℝ)^K)

lemma full_nonneg (F : Letters → ℝ) (a : ℝ) (K : ℕ) : 0 ≤ fullCost F a K :=
  Finset.sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (cost_nonneg F a q)

lemma rate_nonneg (F : Letters → ℝ) (a : ℝ) (K : ℕ) : 0 ≤ costRate F a K :=
  div_nonneg (full_nonneg _ _ _) (by positivity)

lemma cost_tends_zero {F : Letters → ℝ} {a : ℝ} (hc : Concen F a) :
    Tendsto (costRate F a) atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  obtain ⟨C,hC,hb⟩ := finite_cap hc (ε/4) (by positivity)
  have ht : Tendsto (fun K : ℕ ↦ C/(K:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_lt_const (show (0:ℝ)< ε/4 by positivity),
    eventually_ge_atTop 1] with K hK hn
  have hp : 0 < (K:ℝ) := by exact_mod_cast hn
  have bound : fullCost F a K ≤ (ε/4 * K + C) * (2 * 2^K) := by
    calc
      _ ≤ ∑ q ∈ Finset.range (K+1), (ε/4 * K + C) * 2^q := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hq' : (q:ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hq)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((hb q).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left hq' (by positivity)) _)) (by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (two_sum K) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rate_nonneg _ _ _)]
  unfold costRate
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_le_of_lt bound
  have h1 := (div_lt_iff₀ hp).mp hK
  linarith only [mul_lt_mul_of_pos_right h1 (show 0 < (2:ℝ)^K by positivity)]

def speed (g : Letters) : ℝ := depth g

structure Profile (L v : ℝ) : Prop where
  pos : 0 < L
  fast : 0 < v
  bound : v ≤ 2
  energy : Concen logSize L
  length : Concen speed v

lemma profile_exists : ∃ L v : ℝ, Profile L v := by
  have hp (g : Letters) : 0 ≤ speed g := Nat.cast_nonneg _
  have hs (x y : Letters) : speed (x*y) ≤ speed x + speed y := by
    unfold speed
    exact_mod_cast depth_subadd x y
  obtain ⟨L,_,hL,hL'⟩ := fair_concentrates logSize logSize_nonneg logSize_subadd
  obtain ⟨v,hv,hv1,hv2⟩ := fair_concentrates speed hp hs
  have hl : 0 < L := lt_trans (log_pos (by norm_num [decLo])) (fair_limit_bounds hL).1
  have hu : v ≤ 2 := by
    refine le_of_tendsto_of_tendsto hv1 tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ hn').mpr
    rw [← fair_const (2*(n:ℝ)) n]
    refine fair_le _ fun j _ ↦ ?_
    unfold speed
    exact_mod_cast Short.depth_bound (short_word n j)
  have hlv : L ≤ 20*v := by
    have hc : Tendsto (fun n : ℕ ↦ 20/(n:ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hd := (hv1.const_mul 20).add hc
    rw [add_zero] at hd
    refine le_of_tendsto_of_tendsto hL hd (Eventually.of_forall fun n ↦ ?_)
    have h : fair logSize n ≤ fair (fun g ↦ 20*speed g+20) n := by
      refine mean_mono (fun g ↦ ?_) _
      have hb := (normal_reduced g).upper.1
      rw [prod_normal] at hb
      unfold speed depth
      linarith
    rw [mean_affine] at h
    convert div_le_div_of_nonneg_right h (show (0:ℝ) ≤ n by positivity) using 1
    ring
  exact ⟨L,v,hl,by linarith,hu,⟨hL,hL'⟩,⟨hv1,hv2⟩⟩

end
end OrbitSuffix.Stack

namespace OrbitSuffix.Stack
noncomputable section
open Real Filter

def scale (v : ℝ) (K : ℕ) : ℕ := ⌊v/10000*K⌋₊
def rare (K : ℕ) : ℝ := 32 * ((K:ℝ)+1)^4 * (199/200:ℝ)^K.sqrt

lemma sqrt_goes : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro n
  exact (eventually_ge_atTop (n*n)).mono fun _ h ↦ Nat.le_sqrt.mpr h

lemma sqrt_rate : Tendsto (fun K : ℕ ↦ (K.sqrt:ℝ)/K) atTop (nhds 0) := by
  have h : Tendsto (fun K : ℕ ↦ 1/(K.sqrt:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp sqrt_goes)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (by intro; positivity)) ?_
  filter_upwards [eventually_ge_atTop 1, sqrt_goes.eventually_ge_atTop 1] with K hk hs
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hs' : (0:ℝ) < K.sqrt := by exact_mod_cast hs
  rw [div_le_div_iff₀ hk' hs', one_mul]
  exact_mod_cast Nat.sqrt_le K

lemma rare_small : Tendsto rare atTop (nhds 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 8
    (show |(199:ℝ)/200| < 1 by norm_num)).comp sqrt_goes
  have h' := h.const_mul 8192
  rw [mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall (by intro K; unfold rare; positivity)) ?_
  filter_upwards [sqrt_goes.eventually_ge_atTop 1] with K hs
  have a : (K:ℝ)+1 ≤ 4*(K.sqrt:ℝ)^2 := by
    have e : K+1 ≤ 4*K.sqrt^2 := by nlinarith [Nat.lt_succ_sqrt K]
    exact_mod_cast e
  unfold rare
  change _ ≤ 8192*((K.sqrt:ℝ)^8 * (199/200:ℝ)^K.sqrt)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 4) (by norm_num : (0:ℝ)≤32))
    (by positivity)) ?_
  exact le_of_eq (by ring)

variable {L v : ℝ}

lemma Profile.scale_rate (p : Profile L v) :
    Tendsto (fun K : ℕ ↦ (scale v K:ℝ)/K) atTop (nhds (v/10000)) :=
  (tendsto_nat_floor_mul_div_atTop (div_nonneg p.fast.le (by norm_num : (0:ℝ)≤10000))).comp
    tendsto_natCast_atTop_atTop

lemma Profile.scale_le (p : Profile L v) (K : ℕ) : scale v K ≤ K := by
  unfold scale
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_left (by positivity) (by linarith [p.bound])

lemma Profile.scale_err (p : Profile L v) (K : ℕ) :
    |v*K - 10000*(scale v K:ℝ)| ≤ 10000 := by
  have hv := p.fast
  have hl := Nat.floor_le (show 0 ≤ v/10000*K by positivity)
  have hr := Nat.lt_floor_add_one (v/10000*K)
  unfold scale
  rw [abs_le]
  constructor <;> linarith

lemma Profile.valid_scales (p : Profile L v) (r : ℕ) :
    ∀ᶠ K : ℕ in atTop, 1 ≤ K ∧ r+3 ≤ K.sqrt ∧ 1000*K.sqrt ≤ scale v K := by
  have h := sqrt_rate.const_mul 1000
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 1, sqrt_goes.eventually_ge_atTop (r+3),
    h.eventually_lt p.scale_rate (by linarith [p.fast])] with K hk hr hh
  have hK : 0 < (K:ℝ) := by exact_mod_cast hk
  rw [← mul_div_assoc] at hh
  exact ⟨hk,hr,by exact_mod_cast ((div_lt_div_iff_of_pos_right hK).mp hh).le⟩

lemma Sample.rare_bound {V : Positions} {K : ℕ} (hs : Sample K V) (hh : 1 ≤ K.sqrt) :
    total V (fun p ↦ wild K.sqrt (atPos p)) ≤ rare K * (2*2^K) := by
  apply (hs.major _ (fun p _ ↦ wild_nonneg _ _)).trans
  calc
    _ ≤ ∑ q ∈ Finset.range (K+1), rare K * 2^q := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have h : fair (wild K.sqrt) q ≤ rare K := by
        apply (wild_bound K.sqrt q hh).trans
        have h' : q ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
        unfold rare
        gcongr
      exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^q)).mp h
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (two_sum K) (by unfold rare; positivity)

def defRate (v : ℝ) (K : ℕ) :=
  (costRate speed v K + 2*(v + 10000)/K) / ((scale v K:ℝ)/K) + 2 * rare K

lemma Profile.defRate_zero (p : Profile L v) :
    Tendsto (defRate v) atTop (nhds 0) := by
  have ht : Tendsto (fun K : ℕ ↦ 2*(v+10000)/(K:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he := (((cost_tends_zero p.length).add ht).div p.scale_rate
    (by linarith [p.fast])).add (rare_small.const_mul 2)
  simp only [zero_add, zero_div, mul_zero, Pi.div_apply] at he
  exact he

lemma Sample.defect_bound {V : Positions} {K : ℕ} (hs : Sample K V) (p : Profile L v)
    (hk : 0 < K) (hh : 1 ≤ K.sqrt) (hu : 0 < scale v K) :
    total V (fun a ↦ defect (scale v K) K.sqrt (atPos a)) ≤ defRate v K * 2^K := by
  let U := scale v K
  have hv := p.fast
  have hu' : 0 < (U:ℝ) := by exact_mod_cast hu
  have he (a : ℕ × ℕ) (ha : a ∈ V) :
      |(depth (atPos a):ℝ) - 10000*(U:ℝ)| ≤
        Stack.cost speed v a + v*((K:ℝ)-a.1) + 10000 := by
    have h := p.scale_err K
    have h0 : (a.1:ℝ) ≤ K := by exact_mod_cast (hs.incl a ha).1
    have h1 := mul_le_mul_of_nonneg_left h0 hv.le
    change |v*K - 10000*(U:ℝ)| ≤ 10000 at h
    unfold Stack.cost speed
    have h2 := abs_le.mp h
    rw [abs_le]
    constructor <;> linarith [le_abs_self ((depth (atPos a):ℝ)-v*a.1),
      neg_le_abs ((depth (atPos a):ℝ)-v*a.1)]
  let f (a : ℕ × ℕ) := Stack.cost speed v a + v*((K:ℝ)-a.1) + 10000
  have hf : total V f ≤ fullCost speed v K + (v+10000) * (2*2^K) := by
    unfold f
    rw [total_add V _ (fun _ ↦ 10000), total_const, total_add, total_scale]
    linarith only [hs.cost speed v, mul_le_mul_of_nonneg_left hs.gap hv.le, hs.card]
  calc
    _ ≤ total V (fun a ↦ (U:ℝ)⁻¹ * f a + wild K.sqrt (atPos a)) := by
      refine total_le fun a ha ↦ add_le_add_left ?_ _
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (he _ ha) hu'.le
    _ ≤ (U:ℝ)⁻¹ * (fullCost speed v K + (v+10000) * (2*2^K)) + rare K * (2*2^K) := by
      rw [total_add, total_scale]
      exact add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) (hs.rare_bound hh)
    _ = _ := by
      unfold defRate costRate
      have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
      change _ = ((_ + _) / ((U:ℝ)/K) + _) * _
      field_simp

end
end OrbitSuffix.Stack

namespace OrbitSuffix.Stack
noncomputable section
open Real Filter

def blockSize (r : ℕ) : ℝ := 2^(r+3)
def edgeCoeff (r : ℕ) (L : ℝ) := (2:ℝ)^(r+8)*(r+13)*(40+L)
def tailLog (K : ℕ) := log (2*(K:ℝ)+2)
def windowCharge (r K : ℕ) (v : ℝ) : ℝ :=
  100000000 * ((2/blockSize r)*(1+1/(K:ℝ)) +
    2*((K.sqrt:ℝ)/K + tailLog K/K) + (1+1/(K:ℝ))*defRate v K)
def price (r K : ℕ) (L v : ℝ) : ℝ :=
  windowCharge r K v + (costRate logSize L K + 2*L*((r:ℝ)+3)/K) +
    (edgeCoeff r L / blockSize r)/(2:ℝ)^K
def weightN (r K : ℕ) : ℝ := (K:ℝ)*2^K*blockSize r

lemma blockSize_pos (r : ℕ) : 0 < blockSize r := by unfold blockSize; positivity

lemma tailLog_nonneg (K : ℕ) : 0 ≤ tailLog K :=
  log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1:ℝ) ≤ 2*K+2)

lemma tailLog_small : Tendsto (fun K : ℕ ↦ tailLog K/K) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds overhead_limit
    (Eventually.of_forall fun K ↦ div_nonneg (tailLog_nonneg K) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  exact div_le_div_of_nonneg_right (log_le_log (by positivity : (0:ℝ)<2*K+2)
    (by nlinarith : 2*(K:ℝ)+2 ≤ 48*(K:ℝ)^2)) (by positivity)

lemma Profile.price_limit {L v : ℝ} (p : Profile L v) (r : ℕ) :
    Tendsto (fun K ↦ price r K L v) atTop (nhds (200000000/blockSize r)) := by
  have cst (c : ℝ) : Tendsto (fun K : ℕ ↦ c/(K:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hc := (cst 1).const_add 1
  have ha := (((hc.const_mul (2/blockSize r)).add ((sqrt_rate.add tailLog_small).const_mul 2)).add
    (hc.mul p.defRate_zero)).const_mul 100000000
  have hb := (cost_tends_zero p.energy).add (cst (2*L*(r+3)))
  have he : Tendsto (fun K : ℕ ↦ (edgeCoeff r L / blockSize r)/(2:ℝ)^K)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  convert (ha.add hb).add he using 2
  · rfl
  · ring

lemma price_choice {L v : ℝ} (p : Profile L v) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, ∀ᶠ K : ℕ in atTop, 16*price r K L v < ε := by
  have ht : Tendsto (fun r : ℕ ↦ blockSize r) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).comp
      (tendsto_add_atTop_nat 3)
  have h : Tendsto (fun r ↦ 16*(200000000/blockSize r)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (200000000:ℝ)) |>.div_atTop ht).const_mul 16
  obtain ⟨r,hr⟩ := (h.eventually_lt_const he).exists
  exact ⟨r, ((p.price_limit r).const_mul 16).eventually_lt_const hr⟩

lemma edge_bound {L : ℝ} (hL : 0 < L) {r K b c : ℕ} (hk : 1 ≤ K)
    (he : b+c ≤ 2^(r+8)*(K+r+10)) :
    ((b:ℝ)+c+2)*(40+L) ≤ edgeCoeff r L*K := by
  have h1 : (b:ℝ)+c ≤ (2:ℝ)^(r+8)*(K+r+10) := by exact_mod_cast he
  have h2 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h3 : (1:ℝ) ≤ 2^(r+8) := one_le_pow₀ (by norm_num)
  have h4 : (K:ℝ)+r+10+2 ≤ (r+13:ℝ)*K := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (r:ℝ) by positivity)]
  unfold edgeCoeff
  rw [mul_right_comm _ (40+L), mul_assoc ((2:ℝ)^_) _ (K:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [h1,h3,mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 2^(r+8) by positivity)]

theorem overhead_exact (r K : ℕ) (L v : ℝ) (hk : 0 < K) :
    price r K L v * weightN r K =
    windowCharge r K v * weightN r K +
    blockSize r * (fullCost logSize L K + (L * ((r:ℝ)+3))*(2 * 2^K)) +
    edgeCoeff r L*K := by
  have hK : 0 < (K:ℝ) := by exact_mod_cast hk
  have hb := blockSize_pos r
  unfold price weightN costRate
  field_simp

theorem windowCharge_exact (r K : ℕ) (v : ℝ) (hk : 0 < K) :
    windowCharge r K v * weightN r K =
    100000000 * ((((K:ℝ)+1) + blockSize r * ((K.sqrt:ℝ)+tailLog K)) * (2*2^K) +
      blockSize r * ((K:ℝ)+1) * (defRate v K * 2^K)) := by
  have hK : 0 < (K:ℝ) := by exact_mod_cast hk
  have hb := blockSize_pos r
  unfold windowCharge weightN
  field_simp

end
end OrbitSuffix.Stack

namespace OrbitSuffix.Stack
noncomputable section
open Filter Real OrbitBounds

def ChunkBound : Prop := ∀ (r K U h : ℕ), r+3 ≤ h → 1000*h ≤ U → U ≤ K →
  ∀ G : List Letters, (∀ g ∈ G, depth g ≤ 2*K) → G ≠ [] →
    |logSize (G.map (chunk r)).prod - (2:ℝ)^(r+3) * (G.map logSize).sum| ≤
      100000000 * ((((K:ℝ)+1) + (2:ℝ)^(r+3) * ((h:ℝ)+Real.log (2*(K:ℝ)+2))) * G.length +
      (2:ℝ)^(r+3) * ((K:ℝ)+1) * (G.map (defect U h)).sum)

def grouped (r : ℕ) (V : Positions) := (V.map (fun p ↦ chunk r (atPos p))).prod
def width (r : ℕ) (V : Positions) := (V.map (fun p ↦ p.1+r+3)).sum
def whole (V : Positions) := total V (fun p ↦ logSize (atPos p))

variable {K r : ℕ} {L v : ℝ} {V : Positions}

theorem Sample.sum_error (hs : Sample K V) (r : ℕ) (hL : 0 < L) :
    |whole V - L * (width r V:ℝ)| ≤
      fullCost logSize L K + (L * ((r:ℝ)+3))*(2 * 2^K) := by
  have aux (A : Positions) :
      |whole A - L * (width r A:ℝ)| ≤
        total A (Stack.cost logSize L) + (L*((r:ℝ)+3))*A.length := by
    induction A with
    | nil => simp [whole, total, width]
    | cons p A ih =>
      have hw : whole (p::A) = logSize (atPos p)+whole A := rfl
      have ht : total (p::A) (Stack.cost logSize L) =
          |logSize (atPos p)-L*p.1| + total A (Stack.cost logSize L) := rfl
      have he : width r (p::A) = p.1+r+3+width r A := rfl
      rw [hw,ht,he,List.length_cons]
      push_cast
      rw [abs_le] at ih ⊢
      have ha := abs_le.mp (le_refl |logSize (atPos p)-L*p.1|)
      constructor <;> nlinarith
  exact (aux V).trans (add_le_add (hs.cost logSize L)
    (mul_le_mul_of_nonneg_left hs.card (by positivity)))

lemma short_log {g : Letters} {n : ℕ} (h : Short n g) :
    logSize g ≤ 40*((n:ℝ)+1) ∧ logSize g⁻¹ ≤ 40*((n:ℝ)+1) := by
  obtain ⟨w,hw,rfl,hL⟩ := h
  have hl : (w.length:ℝ) ≤ 2*n := by exact_mod_cast hL
  constructor <;> linarith [hw.upper]

lemma edge_log {a z : Letters} {b c : ℕ} (ha : Short b a) (hz : Short c z)
    (g : Letters) (hL : 0 < L) :
    |logSize (a*g*z) - logSize g - L*((b:ℝ)+c)| ≤ ((b:ℝ)+c+2)*(40+L) := by
  have h1 := logSize_subadd (a*g) z
  have h2 := logSize_subadd a g
  have h3 := logSize_subadd (a⁻¹*(a*g*z)) z⁻¹
  have h4 := logSize_subadd a⁻¹ (a*g*z)
  rw [show (a⁻¹*(a*g*z))*z⁻¹ = g by group] at h3
  rw [abs_le]
  have hb : 0 ≤ L*((b:ℝ)+c) := by positivity
  constructor <;> linarith [short_log ha,short_log hz]

theorem Sample.group_error (hc : ChunkBound) (hs : Sample K V) (p : Profile L v)
    (hv : V ≠ []) (hk : 1 ≤ K) (hr : r+3 ≤ K.sqrt) (hu : 1000*K.sqrt ≤ scale v K) :
    |logSize (grouped r V) - blockSize r * whole V| ≤ windowCharge r K v * weightN r K := by
  have hq : ∀ g ∈ V.map atPos, depth g ≤ 2*K := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact (depth_word _ _).trans (Nat.mul_le_mul_left _ (hs.incl a ha).1)
  have h := hc r K _ _ hr hu (p.scale_le K) (V.map atPos) hq (by simpa using hv)
  simp only [List.length_map, List.map_map, Function.comp_def] at h
  rw [windowCharge_exact r K v hk]
  have he := hs.defect_bound p hk (by omega) (by omega)
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · exact mul_le_mul_of_nonneg_left hs.card (by
      have := tailLog_nonneg K
      have := blockSize_pos r
      change 0 ≤ (K:ℝ)+1+blockSize r * ((K.sqrt:ℝ)+tailLog K)
      positivity)
  · exact mul_le_mul_of_nonneg_left he (by positivity)

theorem sample_error (hc : ChunkBound) (hs : Sample K V) (p : Profile L v)
    (hv : V ≠ []) (hk : 1 ≤ K) (hr : r+3 ≤ K.sqrt) (hu : 1000*K.sqrt ≤ scale v K)
    {b c n : ℕ} {a z : Letters} (ha : Short b a) (hz : Short c z)
    (he : b+c ≤ 2^(r+8)*(K+r+10)) (hn : n = b+c+2^(r+3)*width r V) :
    |logSize (a*grouped r V*z) - L*(n:ℝ)| ≤ price r K L v * weightN r K := by
  have h1 := (edge_log ha hz (grouped r V) p.pos).trans (edge_bound p.pos hk he)
  have h2 := Sample.group_error hc hs p hv hk hr hu
  have h3 := mul_le_mul_of_nonneg_left (hs.sum_error r p.pos) (blockSize_pos r).le
  rw [← abs_of_pos (blockSize_pos r), ← abs_mul,abs_of_pos (blockSize_pos r)] at h3
  rw [overhead_exact r K L v hk]
  have hn' : (n:ℝ) = (b:ℝ)+c+blockSize r*(width r V:ℝ) := by
    unfold blockSize
    exact_mod_cast hn
  rw [hn']
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

theorem grouped_limit (hc : ChunkBound) {digit : ℕ → ℕ} (hb : Bundled digit)
    (p : Profile L v) :
    Tendsto (fun n : ℕ ↦ logSize (stream digit n)/(n:ℝ)) atTop (nhds L) := by
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  obtain ⟨r,hr⟩ := price_choice p he
  have hbig : ∀ᶠ K : ℕ in atTop, 16*edgeCoeff r L < (2:ℝ)^K :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_gt_atTop _
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.1 (hr.and ((p.valid_scales r).and hbig))
  filter_upwards [hb r K₀,eventually_ge_atTop 1] with n hn hn'
  obtain ⟨K,b,c,a,z,V,hK,hV,hp,hb',hedge,hwidth,ha,hz,hs⟩ := hn
  obtain ⟨hcost,⟨h1,h2,h3⟩,hbig'⟩ := hK₀ K hK
  have hpos : 0 < weightN r K := by
    have := blockSize_pos r
    have : 0 < K := h1
    unfold weightN
    positivity
  have hw : weightN r K ≤ 16 * (n:ℝ) := by
    unfold weightN blockSize
    exact_mod_cast hb'
  have hv : V ≠ [] := by
    intro hnil
    rw [hnil] at hwidth
    simp at hwidth
    have hx : (n:ℝ) = b + (c:ℝ) := by exact_mod_cast hwidth
    have he := edge_bound p.pos h1 hedge
    have hL' := p.pos
    have hm : (1:ℝ) ≤ blockSize r := one_le_pow₀ (by norm_num)
    unfold weightN at hw
    have hW := mul_le_mul_of_nonneg_left hm (show 0 ≤ (K:ℝ)*2^K by positivity)
    have hBK := mul_lt_mul_of_pos_right hbig' (show (0:ℝ)<K by exact_mod_cast h1)
    have hb'' : 0 ≤ ((b:ℝ)+c+2)*L := by positivity
    linarith [show 0 ≤ (b:ℝ) by positivity,show 0 ≤ (c:ℝ) by positivity]
  have ht := sample_error hc ⟨hV,hp⟩ p hv h1 h2 h3 ha hz hedge hwidth
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [Real.dist_eq,hs,div_sub' hnpos.ne', abs_div,abs_of_pos hnpos,div_lt_iff₀ hnpos]
  rw [mul_comm (n:ℝ)]
  refine ht.trans_lt ?_
  have hcpos : 0 ≤ price r K L v :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ht) hpos
  linarith only [mul_le_mul_of_nonneg_left hw hcpos,mul_lt_mul_of_pos_right hcost hnpos]

theorem bundled_limit_of (hc : ChunkBound) {digit : ℕ → ℕ} (hb : Bundled digit) :
    ∃ L : ℝ, log decLo < L ∧ L < log decHi ∧
      Tendsto (fun n : ℕ ↦ logSize (stream digit n)/(n:ℝ)) atTop (nhds L) := by
  obtain ⟨L,v,p⟩ := profile_exists
  have h := fair_limit_bounds p.energy.1
  exact ⟨L,h.1,h.2,grouped_limit hc hb p⟩

end
end OrbitSuffix.Stack

/-! Reading exact finite cuts of an infinite concatenation. -/

namespace OrbitSuffix.Stack
open List

def bits (v : List ℕ) := (v.map encode).prod

def raw (vec : ℕ → List ℕ) (m : ℕ) := (List.range m).flatMap vec

theorem bits_append (v w : List ℕ) : bits (v++w) = bits v * bits w := by
  simp [bits]

theorem short_bits (v : List ℕ) : Short v.length (bits v) := by
  induction v using List.reverseRecOn with
  | nil => exact short_one
  | append_singleton l x ih =>
    rw [bits_append, List.length_append]
    simpa [bits] using ih.extend x

theorem raw_succ (vec : ℕ → List ℕ) (m : ℕ) : raw vec (m+1) = raw vec m ++ vec m := by
  simp [raw, List.range_succ]

theorem raw_mono (vec : ℕ → List ℕ) : Monotone (fun m ↦ (raw vec m).length) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [raw_succ, List.length_append]
  omega

theorem raw_lb (vec : ℕ → List ℕ) (hv : ∀ j, 1 ≤ (vec j).length) (m : ℕ) :
    m ≤ (raw vec m).length := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [raw_succ, List.length_append]
    exact Nat.add_le_add ih (hv _)

theorem raw_cut (vec : ℕ → List ℕ) {i m n : ℕ}
    (hi : i < (raw vec m).length) (hj : i < (raw vec n).length) :
    (raw vec m).getD i 0 = (raw vec n).getD i 0 := by
  have h (a b : ℕ) (ha : a ≤ b) (he : i < (raw vec a).length) :
      (raw vec b).getD i 0 = (raw vec a).getD i 0 := by
    rw [← Nat.add_sub_of_le ha, raw, List.range_add, List.flatMap_append]
    exact List.getD_append _ _ _ _ he
  rcases le_total n m with e | e
  · exact h n m e hj
  · exact (h m n e hi).symm

theorem stream_raw (vec : ℕ → List ℕ) (hv : ∀ j, 1 ≤ (vec j).length) (m n : ℕ)
    (h : n ≤ (raw vec m).length) :
    stream (fun i ↦ ((List.range (i+1)).flatMap vec).getD i 0) n =
      bits ((raw vec m).take n) := by
  induction n with
  | zero => simp [bits, stream]
  | succ n ih =>
    rw [stream, ih (by omega), List.take_succ_eq_append_getElem h, bits_append]
    have he := raw_cut vec (i := n) (m := n+1) (raw_lb vec hv (n+1)) h
    rw [List.getD_eq_getElem _ _ h] at he
    unfold raw at he
    rw [he]
    simp [raw, bits]
    rfl

theorem stream_split (vec : ℕ → List ℕ) (hv : ∀ j, 1 ≤ (vec j).length) (m n : ℕ)
    (h : (raw vec m).length ≤ n) :
    ∃ z, Short (n - (raw vec m).length) z ∧
      stream (fun i ↦ ((List.range (i+1)).flatMap vec).getD i 0) n = bits (raw vec m) * z := by
  induction n, h using Nat.le_induction with
  | base =>
    exact ⟨1, by rw [Nat.sub_self]; exact short_one, by
      rw [stream_raw vec hv m _ le_rfl, List.take_length, mul_one]⟩
  | succ n h ih =>
    obtain ⟨z,hz,he⟩ := ih
    let b := ((List.range (n+1)).flatMap vec).getD n 0
    refine ⟨z * encode b, ?_, ?_⟩
    · rw [Nat.succ_sub h]
      exact hz.extend b
    · rw [stream, he, mul_assoc]

end OrbitSuffix.Stack

namespace OrbitSuffix.Stack
open Filter

structure Indexed (vec : ℕ → List ℕ) (o e : ℕ) (pos : ℕ → ℕ × ℕ) : Prop where
  off : o ≤ 2
  add : e ≤ 1
  live : ∀ j, 1 ≤ (vec j).length
  small : ∀ d j : ℕ, j+o < 2^d → (vec j).length ≤ d+1
  uniq : Function.Injective (fun i ↦ pos (i+1))
  bound : ∀ j : ℕ, 1 ≤ j → (pos j).1 = Nat.log 2 j + e ∧ (pos j).2 < 2^(pos j).1
  data : ∀ d j t : ℕ, 1 ≤ d → 1 ≤ j → t < 2^d →
    (vec (j*2^d+t-o)).length = (pos j).1+d ∧
    bits (vec (j*2^d+t-o)) = word negBit posBit (pos j).1 (pos j).2 * word negBit posBit d t

namespace Indexed

def batch (pos : ℕ → ℕ × ℕ) (j : ℕ) := (List.range (j-1)).map (fun i ↦ pos (i+1))
def cut (o r j : ℕ) := j * 2^(r+3) - o
def run (vec : ℕ → List ℕ) (o r j : ℕ) := raw vec (cut o r j)

variable {vec : ℕ → List ℕ} {o e : ℕ} {pos : ℕ → ℕ × ℕ}

theorem cut_mono (o r : ℕ) : Monotone (cut o r) :=
  fun _ _ h ↦ Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h) _

theorem run_mono (vec : ℕ → List ℕ) (o r : ℕ) :
    Monotone (fun j ↦ (run vec o r j).length) := (raw_mono vec).comp (cut_mono o r)

theorem bits_flat (l : List ℕ) (v : ℕ → List ℕ) :
    bits (l.flatMap v) = (l.map (fun t ↦ bits (v t))).prod := by
  induction l with
  | nil => simp [bits]
  | cons j l ih => simp [bits_append,ih]

theorem cut_lb (s : Indexed vec o e pos) (r j : ℕ) (hj : 1 ≤ j) :
    o ≤ j * 2^(r+3) := by
  have hg : 2 ≤ 2^(r+3) := by
    rw [pow_add]
    norm_num
    have : 0 < 2^r := by positivity
    omega
  exact s.off.trans (hg.trans (Nat.le_mul_of_pos_left _ hj))

theorem step (s : Indexed vec o e pos) (r j : ℕ) (hj : 1 ≤ j) :
    (run vec o r (j+1)).length = (run vec o r j).length + 2^(r+3)*((pos j).1+r+3) ∧
    bits (run vec o r (j+1)) = bits (run vec o r j) * chunk r (atPos (pos j)) := by
  have hc := s.cut_lb r j hj
  have h : cut o r (j+1) = cut o r j + 2^(r+3) := by
    unfold cut
    rw [Nat.succ_mul,Nat.sub_add_comm hc]
  let v := fun t ↦ vec (cut o r j + t)
  have hv (t : ℕ) (ht : t ∈ List.range (2^(r+3))) :
      (v t).length = (pos j).1+r+3 ∧
      bits (v t) = atPos (pos j) * word negBit posBit (r+3) t := by
    change (vec (cut o r j+t)).length = _ ∧ bits (vec (cut o r j+t)) = _
    rw [show cut o r j+t = j*2^(r+3)+t-o by unfold cut; omega, Nat.add_assoc (pos j).1]
    exact s.data _ j t (by omega) hj (List.mem_range.mp ht)
  have hr : run vec o r (j+1) = run vec o r j ++ (List.range (2^(r+3))).flatMap v := by
    unfold run raw
    rw [h, List.range_add,List.flatMap_append,List.flatMap_map]
  rw [hr,List.length_append,List.length_flatMap,bits_append,bits_flat]
  constructor
  · rw [List.map_congr_left (fun t ht ↦ (hv t ht).1),List.map_const',List.sum_replicate,
        List.length_range,smul_eq_mul]
  · rw [List.map_congr_left (fun t ht ↦ (hv t ht).2)]
    rfl

theorem start_small (s : Indexed vec o e pos) (r : ℕ) :
    (run vec o r 1).length ≤ 2^(r+3)*(r+4) := by
  unfold run raw
  rw [List.length_flatMap]
  refine le_trans (List.sum_le_card_nsmul _ (r+4) ?_) ?_
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    have h := List.mem_range.mp hj
    unfold cut at h
    rw [one_mul] at h
    exact s.small (r+3) j (by omega)
  · rw [smul_eq_mul,List.length_map,List.length_range]
    exact Nat.mul_le_mul_right _ (by unfold cut; rw [one_mul]; exact Nat.sub_le _ _)

theorem collect (s : Indexed vec o e pos) (r j : ℕ) (hj : 1 ≤ j) :
    (run vec o r j).length = (run vec o r 1).length + 2^(r+3)*width r (batch pos j) ∧
    bits (run vec o r j) = bits (run vec o r 1) * grouped r (batch pos j) := by
  induction j, hj using Nat.le_induction with
  | base => simp [batch,width,grouped]
  | succ j hj ih =>
    have hs : batch pos (j+1) = batch pos j ++ [pos j] := by
      unfold batch
      rw [Nat.add_sub_cancel,show j = (j-1)+1 by omega,List.range_succ,List.map_append,
          List.map_singleton,Nat.add_sub_cancel,Nat.sub_add_cancel hj]
    rw [(s.step r j hj).1,(s.step r j hj).2,ih.1,ih.2,hs]
    simp [width,grouped,List.map_append,List.prod_append,List.sum_append,Nat.mul_add,
      Nat.add_assoc,mul_assoc]

theorem good (s : Indexed vec o e pos) (j : ℕ) :
    Sample (Nat.log 2 j + e) (batch pos j) := by
  refine ⟨List.nodup_range.map s.uniq,?_⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨h1,h2⟩ := s.bound (i+1) (by omega)
  refine ⟨?_,h2⟩
  rw [h1]
  have h := List.mem_range.mp hi
  exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) e

theorem mass (s : Indexed vec o e pos) (r k t : ℕ) :
    t * (2^(r+3)*(k+1+e)) ≤ (run vec o r (2^k+t)).length := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h0 : 0 < (2:ℕ)^k := by positivity
    have hj : 1 ≤ 2^k+t := by omega
    have hk : k ≤ Nat.log 2 (2^k+t) := Nat.le_log_of_pow_le one_lt_two (Nat.le_add_right _ _)
    rw [← Nat.add_assoc, (s.step r _ hj).1,Nat.succ_mul]
    apply Nat.add_le_add ih
    apply Nat.mul_le_mul_left
    rw [(s.bound _ hj).1]
    omega

theorem lower (s : Indexed vec o e pos) (r j : ℕ) (hj : 2 ≤ j) :
    (Nat.log 2 j + e) * 2^(Nat.log 2 j + e) * 2^(r+3) ≤ 16 * (run vec o r j).length := by
  have h : 1 ≤ Nat.log 2 j := Nat.le_log_of_pow_le one_lt_two (by simpa)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  have hm : 2^k+2^k ≤ j := by
    have h' := Nat.pow_log_le_self 2 (show j ≠ 0 by omega)
    rwa [hk,pow_succ,Nat.mul_two] at h'
  have ht := (s.mass r k (2^k)).trans (run_mono vec o r hm)
  rw [hk]
  calc
    _ ≤ (k+1+e) * 2^(k+2) * 2^(r+3) := by
      have := s.add
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = 4 * (2^k * (2^(r+3)*(k+1+e))) := by rw [pow_add]; ring
    _ ≤ 16 * (run vec o r j).length := Nat.mul_le_mul (by decide) ht

theorem locate (s : Indexed vec o e pos) (r a n : ℕ) (h : (run vec o r a).length ≤ n) :
    ∃ j, a ≤ j ∧ (run vec o r j).length ≤ n ∧ n < (run vec o r (j+1)).length := by
  have hex : ∃ j, n < (run vec o r j).length := by
    refine ⟨n+o+1,lt_of_lt_of_le ?_ (raw_lb vec s.live _)⟩
    have : n+o+1 ≤ (n+o+1)*2^(r+3) := Nat.le_mul_of_pos_right _ (by positivity)
    unfold cut
    omega
  have hf := Nat.find_spec hex
  have ha : a < Nat.find hex := by
    by_contra! h'
    exact (not_lt_of_ge ((run_mono vec o r h').trans h)) hf
  have hl := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  refine ⟨Nat.find hex - 1,by omega,le_of_not_gt hl,?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

theorem edge (s : Indexed vec o e pos) (r j n : ℕ) (hj : 1 ≤ j)
    (h : n < (run vec o r (j+1)).length) :
    (run vec o r 1).length + (n-(run vec o r j).length) ≤ 2^(r+8)*(Nat.log 2 j+e+r+10) := by
  rw [(s.step r j hj).1,(s.bound j hj).1] at h
  calc
    _ ≤ 2^(r+3)*(r+4) + 2^(r+3)*(Nat.log 2 j+e+r+3) :=
      Nat.add_le_add (s.start_small r) (by omega)
    _ ≤ 2^(r+3)*(32*(Nat.log 2 j+e+r+10)) := by
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      omega
    _ = _ := by rw [show r+8 = r+3+5 by omega,pow_add (2:ℕ) (r+3),Nat.mul_assoc,show (2:ℕ)^5 = 32 by decide]

theorem bundled (s : Indexed vec o e pos) :
    Bundled (fun i ↦ ((List.range (i+1)).flatMap vec).getD i 0) := by
  intro r K₀
  filter_upwards [eventually_ge_atTop (run vec o r (2^(K₀+1))).length] with n hn
  obtain ⟨j,hj,hl,hu⟩ := s.locate r _ n hn
  have hj₂ : 2 ≤ j := le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 1 ≤ K₀+1 by omega)) hj
  have hj₁ : 1 ≤ j := by omega
  have hk := Nat.le_log_of_pow_le one_lt_two hj
  obtain ⟨z,hz,he⟩ := stream_split vec s.live (cut o r j) n hl
  obtain ⟨h1,h2⟩ := s.collect r j hj₁
  have hs := s.good j
  refine ⟨Nat.log 2 j + e,(run vec o r 1).length,n-(run vec o r j).length,
    bits (run vec o r 1),z,batch pos j,by omega,hs.unique,hs.incl,
    (s.lower r j hj₂).trans (Nat.mul_le_mul_left _ hl),s.edge r j n hj₁ hu,?_,
    short_bits _,hz,he.trans (congrArg (· * z) h2)⟩
  change n = _ + 2^(r+3)*width r (batch pos j)
  omega

end Indexed

theorem bundled_vectors (vec : ℕ → List ℕ) (o e : ℕ) (pos : ℕ → ℕ × ℕ)
    (ho : o ≤ 2) (he : e ≤ 1) (hv : ∀ j, 1 ≤ (vec j).length)
    (hb : ∀ d j : ℕ, j+o < 2^d → (vec j).length ≤ d+1)
    (hi : Function.Injective (fun i ↦ pos (i+1)))
    (hp : ∀ j : ℕ, 1 ≤ j → (pos j).1 = Nat.log 2 j + e ∧ (pos j).2 < 2^(pos j).1)
    (hg : ∀ d j t : ℕ, 1 ≤ d → 1 ≤ j → t < 2^d → (vec (j*2^d+t-o)).length = (pos j).1+d ∧
      bits (vec (j*2^d+t-o)) = word negBit posBit (pos j).1 (pos j).2 * word negBit posBit d t) :
    Bundled (fun i ↦ ((List.range (i+1)).flatMap vec).getD i 0) :=
  Indexed.bundled (vec := vec) (o := o) (e := e) (pos := pos) ⟨ho,he,hv,hb,hi,hp,hg⟩

end OrbitSuffix.Stack

namespace OrbitSuffix.Stack
open OMA.S_oeis_a400405

/-- Deleting the leading one leaves exactly k bits, with leading zeros retained. -/
theorem tail_digits (k t : ℕ) (ht : t < 2^k) :
    ∃ v : List ℕ, (Nat.digits 2 (2^k+t)).reverse = 1 :: v ∧
      v.length = k ∧ bits v = word negBit posBit k t := by
  induction k generalizing t with
  | zero =>
    have ht0 : t = 0 := by rw [pow_zero] at ht; omega
    refine ⟨[],?_,rfl,?_⟩
    · rw [ht0,pow_zero,Nat.add_zero,Nat.digits_of_lt _ _ (by decide) (by decide)]
      rfl
    · simp [bits,word]
  | succ k ih =>
    rw [pow_succ] at ht
    obtain ⟨v,hv,hl,hp⟩ := ih (t/2) (by omega)
    refine ⟨v ++ [t%2],?_,by simp [hl],?_⟩
    · rw [pow_succ,Nat.digits_def' one_lt_two (by positivity),List.reverse_cons,
        show (2^k*2+t)%2 = t%2 by omega,show (2^k*2+t)/2 = 2^k+t/2 by omega,hv]
      rfl
    · rw [bits_append,hp,word]
      have hbit : bits [t%2] = if t%2=0 then negBit else posBit := by
        simp only [bits,List.map_singleton,List.prod_singleton,encode]
        split_ifs <;> first | rfl | omega
      rw [hbit]

def trimmed (j : ℕ) := (Nat.digits 2 (j+2)).reverse.tail
def headword (j : ℕ) := (Nat.log 2 j,j - 2^(Nat.log 2 j))

theorem trimmed_length (j : ℕ) : (trimmed j).length = Nat.log 2 (j+2) := by
  rw [trimmed,List.length_tail,List.length_reverse,Nat.length_digits _ _ one_lt_two (by omega),
    Nat.add_sub_cancel]

theorem headword_inj : Function.Injective (fun i ↦ headword (i+1)) := by
  have h (i : ℕ) : 2^(headword (i+1)).1 + (headword (i+1)).2 = i+1 :=
    Nat.add_sub_of_le (Nat.pow_log_le_self _ (by omega))
  intro i j hij
  have he := h i
  change headword (i+1) = headword (j+1) at hij
  rw [hij,h j] at he
  omega

theorem headword_bounds (j : ℕ) (hj : 1 ≤ j) :
    (headword j).1 = Nat.log 2 j + 0 ∧ (headword j).2 < 2^(headword j).1 := by
  have h := Nat.lt_pow_succ_log_self one_lt_two j
  rw [pow_succ] at h
  have hp := Nat.pow_log_le_self 2 (show j ≠ 0 by omega)
  exact ⟨rfl,show j-2^(Nat.log 2 j) < 2^(Nat.log 2 j) by omega⟩

theorem trimmed_group (d j t : ℕ) (hd : 1 ≤ d) (hj : 1 ≤ j) (ht : t < 2^d) :
    (trimmed (j*2^d+t-2)).length = (headword j).1 + d ∧
    bits (trimmed (j*2^d+t-2)) =
      word negBit posBit (headword j).1 (headword j).2 * word negBit posBit d t := by
  let q := (headword j).1
  let i := (headword j).2
  have hr : 2^q+i = j := Nat.add_sub_of_le (Nat.pow_log_le_self _ (by omega))
  have hi : i < 2^q := (headword_bounds j hj).2
  have hl : i*2^d+t < 2^(q+d) := by
    have hm := Nat.mul_le_mul_right (2^d) hi
    rw [Nat.succ_mul] at hm
    rw [pow_add]
    omega
  have h₁ : 2 ≤ j*2^d+t := by
    have h₂ : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hd
    exact (h₂.trans (Nat.le_mul_of_pos_left _ hj)).trans (Nat.le_add_right _ _)
  have h₂ : j*2^d+t = 2^(q+d)+(i*2^d+t) := by
    rw [pow_add,← Nat.add_assoc,← Nat.add_mul,hr]
  obtain ⟨v,hv,hl',hp⟩ := tail_digits _ _ hl
  rw [trimmed,Nat.sub_add_cancel h₁,h₂,hv,List.tail_cons,hl',hp,word_low _ _ _ _ ht]
  exact ⟨rfl,rfl⟩

theorem sign_bundled : Bundled signDigit := by
  refine bundled_vectors trimmed 2 0 headword (by decide) (by decide) ?_ ?_
    headword_inj headword_bounds trimmed_group
  · intro j
    rw [trimmed_length]
    exact Nat.le_log_of_pow_le one_lt_two (by rw [pow_one]; omega)
  · intro d j h
    rw [trimmed_length]
    exact ((Nat.log_lt_iff_lt_pow one_lt_two (by omega : j+2 ≠ 0)).mpr h).le.trans
      (Nat.le_succ _)

end OrbitSuffix.Stack

open OrbitSuffix OrbitSuffix.Stack OMA.S_oeis_a400405 in
theorem OMA.solution : type_of% @OMA.S_oeis_a400405.main := by
  obtain ⟨L,h1,h2,h⟩ := bundled_limit_of chunk_bound sign_bundled
  have h0 : 0 < L := (Real.log_pos (show 1 < OrbitBounds.decLo by norm_num [OrbitBounds.decLo])).trans h1
  refine ⟨Real.exp L, ?_, ?_, scalar_limit signDigit a 0 (-1) (by norm_num) ?_ ?_
    (fun n ↦ by rw [a]) h0 h⟩
  · have hl := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (by norm_num [OrbitBounds.decLo])] at hl
    exact hl.le
  · have hu := Real.exp_lt_exp.mpr h2
    rw [Real.exp_log (by norm_num [OrbitBounds.decHi])] at hu
    exact hu
  · norm_num [a]
  · norm_num [a]
