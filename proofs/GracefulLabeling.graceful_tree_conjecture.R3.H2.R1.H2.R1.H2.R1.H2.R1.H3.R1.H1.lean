import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Spiders S(1^a, 2^b, 3^c, 4^d) with b even and positive and d = 2c ± 1 are graceful

Proves step H1 of `GracefulLabeling.graceful_tree_conjecture.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1`.

Write b = 2r + 2. First we establish explicit piecewise-affine graceful labelings (`labA` for
`d + 1 = 2c` and `labB` for `d = 2c + 1`) of `S(1^(a+1), 2^(2r+1), 3^c, 4^d)` in breadth-first
order whose centre has label `0` and whose `(a+1)`-th leaf has the top label `M0 = m - 1`.
We then apply the general single-leg-of-length-2 complement-and-append extension (`extend_leg2`):
complementing `x ↦ M0 - x` moves the `(a+1)`-th leaf to `0`, and inserting a single level-2 child
labelled `M0 + 1 = m` turns that leaf into the first two-leg while shifting all later breadth-first
indices by `+1` and preserving every other parent-child edge and edge difference.
-/

namespace OMA.SpiderGraceful4Even

/-- `x` is the parent of `y` in the breadth-first numbering of `S(1^a, 2^b, 3^c, 4^d)`. -/
def SpiderRel (a b c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
    (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
    (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
    (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)

/- ### General `L = 2` complement-and-append extension -/

/-- Forward BFS index embedding from `S(1^(a+1), 2^b, 3^c, 4^d)` into `S(1^a, 2^(b+1), 3^c, 4^d)`. -/
def phi2 (a b c d q : ℕ) : ℕ :=
  if q ≤ a + b + c + d + 1 then q else q + 1

/-- Left inverse of `phi2` off the inserted level-2 vertex `a + b + c + d + 2`. -/
def psi2 (a b c d p : ℕ) : ℕ :=
  if p ≤ a + b + c + d + 1 then p else p - 1

/-- Given a graceful BFS labeling `L` of `S(1^(a+1), 2^b, 3^c, 4^d)` whose `(a+1)`-th leaf has
the top label `M0`, produce a graceful BFS labeling of `S(1^a, 2^(b+1), 3^c, 4^d)`. -/
lemma extend_leg2 (a b c d : ℕ) (L : ℕ → ℕ)
    (hLle : ∀ q ≤ a + 1 + 2 * b + 3 * c + 4 * d, L q ≤ a + 1 + 2 * b + 3 * c + 4 * d)
    (hLinj : ∀ p ≤ a + 1 + 2 * b + 3 * c + 4 * d, ∀ q ≤ a + 1 + 2 * b + 3 * c + 4 * d,
      L p = L q → p = q)
    (hLcov : ∀ D, 1 ≤ D → D ≤ a + 1 + 2 * b + 3 * c + 4 * d →
      ∃ x y, SpiderRel (a + 1) b c d x y ∧ Nat.dist (L x) (L y) = D)
    (hTop : L (a + 1) = a + 1 + 2 * b + 3 * c + 4 * d) :
    ∃ L' : ℕ → ℕ,
      (∀ p ≤ a + 2 * (b + 1) + 3 * c + 4 * d, L' p ≤ a + 2 * (b + 1) + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * (b + 1) + 3 * c + 4 * d, ∀ q ≤ a + 2 * (b + 1) + 3 * c + 4 * d,
        L' p = L' q → p = q) ∧
      ∀ D, 1 ≤ D → D ≤ a + 2 * (b + 1) + 3 * c + 4 * d →
        ∃ x y, SpiderRel a (b + 1) c d x y ∧ Nat.dist (L' x) (L' y) = D := by
  let M0 := a + 1 + 2 * b + 3 * c + 4 * d
  let p2 := a + (b + 1) + c + d + 1
  let L' : ℕ → ℕ := fun p => if p = p2 then M0 + 1 else M0 - L (psi2 a b c d p)
  have hpsi_le : ∀ p, p ≤ M0 + 1 → p ≠ p2 → psi2 a b c d p ≤ M0 := by
    intro p hp hne; unfold psi2; split_ifs <;> omega
  have hphi_psi : ∀ q, psi2 a b c d (phi2 a b c d q) = q := by
    intro q; unfold psi2 phi2; split_ifs <;> omega
  have hphi_ne : ∀ q, phi2 a b c d q ≠ p2 := by
    intro q; unfold phi2; split_ifs <;> omega
  have hL'_phi : ∀ q, L' (phi2 a b c d q) = M0 - L q := by
    intro q; simp only [L', if_neg (hphi_ne q), hphi_psi]
  refine ⟨L', ?_, ?_, ?_⟩
  · intro p _
    dsimp only [L']
    split_ifs <;> omega
  · intro p hp q hq heq
    dsimp only [L'] at heq
    split_ifs at heq with hp2 hq2 hq2
    · omega
    · have h1 := hLle _ (hpsi_le q (by omega) hq2)
      omega
    · have h1 := hLle _ (hpsi_le p (by omega) hp2)
      omega
    · have hp' := hpsi_le p (by omega) hp2
      have hq' := hpsi_le q (by omega) hq2
      have hlp := hLle _ hp'
      have hlq := hLle _ hq'
      have hLeq : L (psi2 a b c d p) = L (psi2 a b c d q) := by omega
      have hpsieq := hLinj _ hp' _ hq' hLeq
      unfold psi2 at hpsieq
      split_ifs at hpsieq <;> omega
  · intro D hD1 hD2
    by_cases htop : D = M0 + 1
    · refine ⟨a + 1, p2, ?_, ?_⟩
      · unfold SpiderRel; omega
      · have h1 : L' (a + 1) = 0 := by
          have hne : a + 1 ≠ p2 := by omega
          have hps : psi2 a b c d (a + 1) = a + 1 := by unfold psi2; split_ifs <;> omega
          simp only [L', if_neg hne, hps, hTop]
          omega
        have h2 : L' p2 = M0 + 1 := by simp only [L', if_pos rfl]
        rw [h1, h2]; unfold Nat.dist; omega
    · obtain ⟨x, y, hxy, hdist⟩ := hLcov D hD1 (by omega)
      have hx : x ≤ M0 := by unfold SpiderRel at hxy; omega
      have hy : y ≤ M0 := by unfold SpiderRel at hxy; omega
      have hlx := hLle x hx
      have hly := hLle y hy
      refine ⟨phi2 a b c d x, phi2 a b c d y, ?_, ?_⟩
      · unfold SpiderRel at hxy ⊢
        unfold phi2
        split_ifs <;> omega
      · rw [hL'_phi x, hL'_phi y]
        unfold Nat.dist at hdist ⊢
        omega

/- ### Base family A: `S(1^a, 2^(2r+1), 3^c, 4^d)` with `d + 1 = 2c` -/

/-- Piecewise-affine BFS labeling for `S(1^a, 2^(2r+1), 3^c, 4^d)` when `d + 1 = 2c`. -/
def labA (a r c d p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a then 4 * r + 2 + 3 * c + 4 * d + p
  else if p ≤ a + r + 1 then a + 4 * r + 3 * c + 3 * d + 3 - p
  else if p ≤ a + 2 * r + 1 then p - a - r - 1
  else if p ≤ a + 2 * r + 1 + c then p + r + 2 * c + 3 * d - a
  else if p ≤ a + 2 * r + 1 + c + d then a + 6 * r + 4 * c + 4 * d + 4 - p
  else if p ≤ a + 3 * r + 2 + c + d then p + d - a - r - 1
  else if p ≤ a + 4 * r + 2 + 2 * c + d then a + 6 * r + 3 * c + 4 * d + 4 - p
  else if p ≤ a + 4 * r + 2 + 2 * c + 2 * d then p - a - 3 * r - c - 2
  else if p ≤ a + 4 * r + 2 + 3 * c + 2 * d then p - a - 3 * r - 2 * c - 2 * d - 2
  else if p ≤ a + 4 * r + 2 + 3 * c + 3 * d then a + 6 * r + 4 * c + 5 * d + 4 - p
  else p - a - 3 * r - 2 * c - 3 * d - 2

lemma labA_s1 (a r c d p : ℕ) (h0 : p = 0) : labA a r c d p = 0 := by
  rw [labA, if_pos h0]

lemma labA_s2 (a r c d p : ℕ) (h0 : 0 < p) (h1 : p ≤ a) :
    labA a r c d p = 4 * r + 2 + 3 * c + 4 * d + p := by
  rw [labA, if_neg (by omega), if_pos h1]

lemma labA_s3 (a r c d p : ℕ) (h0 : a < p) (h1 : p ≤ a + r + 1) :
    labA a r c d p = a + 4 * r + 3 * c + 3 * d + 3 - p := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labA_s4 (a r c d p : ℕ) (h0 : a + r + 1 < p) (h1 : p ≤ a + 2 * r + 1) :
    labA a r c d p = p - a - r - 1 := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labA_s5 (a r c d p : ℕ) (h0 : a + 2 * r + 1 < p) (h1 : p ≤ a + 2 * r + 1 + c) :
    labA a r c d p = p + r + 2 * c + 3 * d - a := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labA_s6 (a r c d p : ℕ) (h0 : a + 2 * r + 1 + c < p) (h1 : p ≤ a + 2 * r + 1 + c + d) :
    labA a r c d p = a + 6 * r + 4 * c + 4 * d + 4 - p := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h1]

lemma labA_s7 (a r c d p : ℕ) (h0 : a + 2 * r + 1 + c + d < p) (h1 : p ≤ a + 3 * r + 2 + c + d) :
    labA a r c d p = p + d - a - r - 1 := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labA_s8 (a r c d p : ℕ) (h0 : a + 3 * r + 2 + c + d < p) (h1 : p ≤ a + 4 * r + 2 + 2 * c + d) :
    labA a r c d p = a + 6 * r + 3 * c + 4 * d + 4 - p := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labA_s9 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 2 * c + d < p)
    (h1 : p ≤ a + 4 * r + 2 + 2 * c + 2 * d) :
    labA a r c d p = p - a - 3 * r - c - 2 := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labA_s10 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 2 * c + 2 * d < p)
    (h1 : p ≤ a + 4 * r + 2 + 3 * c + 2 * d) :
    labA a r c d p = p - a - 3 * r - 2 * c - 2 * d - 2 := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h1]

lemma labA_s11 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 3 * c + 2 * d < p)
    (h1 : p ≤ a + 4 * r + 2 + 3 * c + 3 * d) :
    labA a r c d p = a + 6 * r + 4 * c + 5 * d + 4 - p := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labA_s12 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 3 * c + 3 * d < p) :
    labA a r c d p = p - a - 3 * r - 2 * c - 3 * d - 2 := by
  rw [labA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma labA_cases (a r c d p : ℕ) :
    (p = 0 ∧ labA a r c d p = 0) ∨
    (0 < p ∧ p ≤ a ∧ labA a r c d p = 4 * r + 2 + 3 * c + 4 * d + p) ∨
    (a < p ∧ p ≤ a + r + 1 ∧ labA a r c d p = a + 4 * r + 3 * c + 3 * d + 3 - p) ∨
    (a + r + 1 < p ∧ p ≤ a + 2 * r + 1 ∧ labA a r c d p = p - a - r - 1) ∨
    (a + 2 * r + 1 < p ∧ p ≤ a + 2 * r + 1 + c ∧ labA a r c d p = p + r + 2 * c + 3 * d - a) ∨
    (a + 2 * r + 1 + c < p ∧ p ≤ a + 2 * r + 1 + c + d ∧
      labA a r c d p = a + 6 * r + 4 * c + 4 * d + 4 - p) ∨
    (a + 2 * r + 1 + c + d < p ∧ p ≤ a + 3 * r + 2 + c + d ∧
      labA a r c d p = p + d - a - r - 1) ∨
    (a + 3 * r + 2 + c + d < p ∧ p ≤ a + 4 * r + 2 + 2 * c + d ∧
      labA a r c d p = a + 6 * r + 3 * c + 4 * d + 4 - p) ∨
    (a + 4 * r + 2 + 2 * c + d < p ∧ p ≤ a + 4 * r + 2 + 2 * c + 2 * d ∧
      labA a r c d p = p - a - 3 * r - c - 2) ∨
    (a + 4 * r + 2 + 2 * c + 2 * d < p ∧ p ≤ a + 4 * r + 2 + 3 * c + 2 * d ∧
      labA a r c d p = p - a - 3 * r - 2 * c - 2 * d - 2) ∨
    (a + 4 * r + 2 + 3 * c + 2 * d < p ∧ p ≤ a + 4 * r + 2 + 3 * c + 3 * d ∧
      labA a r c d p = a + 6 * r + 4 * c + 5 * d + 4 - p) ∨
    (a + 4 * r + 2 + 3 * c + 3 * d < p ∧
      labA a r c d p = p - a - 3 * r - 2 * c - 3 * d - 2) := by
  by_cases g0 : p = 0
  · left
    exact ⟨g0, labA_s1 a r c d p g0⟩
  by_cases g1 : p ≤ a
  · iterate 1 right
    left
    exact ⟨by omega, g1, labA_s2 a r c d p (by omega) g1⟩
  by_cases g2 : p ≤ a + r + 1
  · iterate 2 right
    left
    exact ⟨by omega, g2, labA_s3 a r c d p (by omega) g2⟩
  by_cases g3 : p ≤ a + 2 * r + 1
  · iterate 3 right
    left
    exact ⟨by omega, g3, labA_s4 a r c d p (by omega) g3⟩
  by_cases g4 : p ≤ a + 2 * r + 1 + c
  · iterate 4 right
    left
    exact ⟨by omega, g4, labA_s5 a r c d p (by omega) g4⟩
  by_cases g5 : p ≤ a + 2 * r + 1 + c + d
  · iterate 5 right
    left
    exact ⟨by omega, g5, labA_s6 a r c d p (by omega) g5⟩
  by_cases g6 : p ≤ a + 3 * r + 2 + c + d
  · iterate 6 right
    left
    exact ⟨by omega, g6, labA_s7 a r c d p (by omega) g6⟩
  by_cases g7 : p ≤ a + 4 * r + 2 + 2 * c + d
  · iterate 7 right
    left
    exact ⟨by omega, g7, labA_s8 a r c d p (by omega) g7⟩
  by_cases g8 : p ≤ a + 4 * r + 2 + 2 * c + 2 * d
  · iterate 8 right
    left
    exact ⟨by omega, g8, labA_s9 a r c d p (by omega) g8⟩
  by_cases g9 : p ≤ a + 4 * r + 2 + 3 * c + 2 * d
  · iterate 9 right
    left
    exact ⟨by omega, g9, labA_s10 a r c d p (by omega) g9⟩
  by_cases g10 : p ≤ a + 4 * r + 2 + 3 * c + 3 * d
  · iterate 10 right
    left
    exact ⟨by omega, g10, labA_s11 a r c d p (by omega) g10⟩
  iterate 11 right
  exact ⟨by omega, labA_s12 a r c d p (by omega)⟩

lemma labA_le (a r c d p : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) :
    labA a r c d p ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d := by
  rcases labA_cases a r c d p with h | h | h | h | h | h | h | h | h | h | h | h <;> omega

lemma labA_inj (a r c d p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d)
    (hq : q ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (e : labA a r c d p = labA a r c d q) :
    p = q := by
  rcases labA_cases a r c d p with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases labA_cases a r c d q with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
  omega

lemma labA_cover (a r c d D : ℕ) (hd : d + 1 = 2 * c) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (labA a r c d x) (labA a r c d y) = D := by
  unfold SpiderRel Nat.dist
  have h0 := labA_s1 a r c d 0 rfl
  by_cases hA : D ≤ r
  · have ey := labA_s4 a r c d (a + r + 1 + D) (by omega) (by omega)
    exact ⟨0, a + r + 1 + D, by omega, by omega⟩
  by_cases hM : D ≤ 3 * r + 2 * c + 3 * d + 1
  · rcases Nat.even_or_odd' (D - r) with ⟨k, hk | hk⟩
    · by_cases k1 : k ≤ d
      · let i := d - k
        let x := a + 4 * r + 2 + 2 * c + d + 1 + i
        let y := x + c + d
        have ex := labA_s9 a r c d x (by omega) (by omega)
        have ey := labA_s11 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k2 : k ≤ d + r + 1
      · let i := d + r + 1 - k
        let x := a + 1 + i
        let y := x + (2 * r + 1) + c + d
        have ex := labA_s3 a r c d x (by omega) (by omega)
        have ey := labA_s7 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      · let i := 2 * d + r + 1 - k
        let x := a + 2 * r + 2 + c + i
        let y := x + (2 * r + 1) + c + d
        have ex := labA_s6 a r c d x (by omega) (by omega)
        have ey := labA_s9 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
    · by_cases k1 : k < c
      · let x := a + 2 * r + 2 + k
        let y := x + (2 * r + 1) + c + d
        have ex := labA_s5 a r c d x (by omega) (by omega)
        have ey := labA_s8 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k2 : k < c + d
      · let i := c + d - 1 - k
        let x := a + 4 * r + 2 + 3 * c + 2 * d + 1 + i
        let y := x + d
        have ex := labA_s11 a r c d x (by omega) (by omega)
        have ey := labA_s12 a r c d y (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k3 : k < 2 * c + d
      · let i := 2 * c + d - 1 - k
        let x := a + 4 * r + 2 + c + d + 1 + i
        let y := x + c + d
        have ex := labA_s8 a r c d x (by omega) (by omega)
        have ey := labA_s10 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      · let i := 2 * c + d + r - 1 - k
        let x := a + r + 2 + i
        let y := x + (2 * r + 1) + c + d
        have ex := labA_s4 a r c d x (by omega) (by omega)
        have ey := labA_s8 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
  by_cases hC1 : D ≤ 3 * r + 3 * c + 3 * d + 1
  · let y := D + a - r - 2 * c - 3 * d
    have ey := labA_s5 a r c d y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  by_cases hB1 : D ≤ 4 * r + 3 * c + 3 * d + 2
  · let y := a + 4 * r + 3 * c + 3 * d + 3 - D
    have ey := labA_s3 a r c d y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  by_cases hD1 : D ≤ 4 * r + 3 * c + 4 * d + 2
  · let y := a + 6 * r + 4 * c + 4 * d + 4 - D
    have ey := labA_s6 a r c d y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  · let y := D - (4 * r + 2 + 3 * c + 4 * d)
    have ey := labA_s2 a r c d y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩

/- ### Base family B: `S(1^a, 2^(2r+1), 3^c, 4^d)` with `d = 2c + 1` -/

/-- Piecewise-affine BFS labeling for `S(1^a, 2^(2r+1), 3^c, 4^d)` when `d = 2c + 1`. -/
def labB (a r c d p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a then 4 * r + 2 + 3 * c + 4 * d + p
  else if p ≤ a + r + 1 then a + 4 * r + 3 * c + 4 * d + 3 - p
  else if p ≤ a + 2 * r + 1 then p - a - r - 1
  else if p ≤ a + 2 * r + 1 + c then p + r + 2 * c + 4 * d - a
  else if p ≤ a + 2 * r + 1 + c + d then p + r + c + 3 * d - a
  else if p ≤ a + 3 * r + 2 + c + d then p - a - r - 1
  else if p ≤ a + 4 * r + 2 + c + d then a + 6 * r + 3 * c + 4 * d + 4 - p
  else if p ≤ a + 4 * r + 2 + 2 * c + d then a + 6 * r + 3 * c + 2 * d + 4 - p
  else if p ≤ a + 4 * r + 2 + 2 * c + 2 * d then a + 6 * r + 4 * c + 4 * d + 4 - p
  else if p ≤ a + 4 * r + 2 + 3 * c + 2 * d then p - a - 3 * r - 2 * c - d - 2
  else if p ≤ a + 4 * r + 2 + 3 * c + 3 * d then p - a - 3 * r - 3 * c - 2 * d - 2
  else a + 6 * r + 5 * c + 5 * d + 4 - p

lemma labB_s1 (a r c d p : ℕ) (h0 : p = 0) : labB a r c d p = 0 := by
  rw [labB, if_pos h0]

lemma labB_s2 (a r c d p : ℕ) (h0 : 0 < p) (h1 : p ≤ a) :
    labB a r c d p = 4 * r + 2 + 3 * c + 4 * d + p := by
  rw [labB, if_neg (by omega), if_pos h1]

lemma labB_s3 (a r c d p : ℕ) (h0 : a < p) (h1 : p ≤ a + r + 1) :
    labB a r c d p = a + 4 * r + 3 * c + 4 * d + 3 - p := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labB_s4 (a r c d p : ℕ) (h0 : a + r + 1 < p) (h1 : p ≤ a + 2 * r + 1) :
    labB a r c d p = p - a - r - 1 := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labB_s5 (a r c d p : ℕ) (h0 : a + 2 * r + 1 < p) (h1 : p ≤ a + 2 * r + 1 + c) :
    labB a r c d p = p + r + 2 * c + 4 * d - a := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labB_s6 (a r c d p : ℕ) (h0 : a + 2 * r + 1 + c < p) (h1 : p ≤ a + 2 * r + 1 + c + d) :
    labB a r c d p = p + r + c + 3 * d - a := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h1]

lemma labB_s7 (a r c d p : ℕ) (h0 : a + 2 * r + 1 + c + d < p) (h1 : p ≤ a + 3 * r + 2 + c + d) :
    labB a r c d p = p - a - r - 1 := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labB_s8 (a r c d p : ℕ) (h0 : a + 3 * r + 2 + c + d < p) (h1 : p ≤ a + 4 * r + 2 + c + d) :
    labB a r c d p = a + 6 * r + 3 * c + 4 * d + 4 - p := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labB_s9 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + c + d < p)
    (h1 : p ≤ a + 4 * r + 2 + 2 * c + d) :
    labB a r c d p = a + 6 * r + 3 * c + 2 * d + 4 - p := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labB_s10 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 2 * c + d < p)
    (h1 : p ≤ a + 4 * r + 2 + 2 * c + 2 * d) :
    labB a r c d p = a + 6 * r + 4 * c + 4 * d + 4 - p := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h1]

lemma labB_s11 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 2 * c + 2 * d < p)
    (h1 : p ≤ a + 4 * r + 2 + 3 * c + 2 * d) :
    labB a r c d p = p - a - 3 * r - 2 * c - d - 2 := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labB_s12 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 3 * c + 2 * d < p)
    (h1 : p ≤ a + 4 * r + 2 + 3 * c + 3 * d) :
    labB a r c d p = p - a - 3 * r - 3 * c - 2 * d - 2 := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labB_s13 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 3 * c + 3 * d < p) :
    labB a r c d p = a + 6 * r + 5 * c + 5 * d + 4 - p := by
  rw [labB, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma labB_cases (a r c d p : ℕ) :
    (p = 0 ∧ labB a r c d p = 0) ∨
    (0 < p ∧ p ≤ a ∧ labB a r c d p = 4 * r + 2 + 3 * c + 4 * d + p) ∨
    (a < p ∧ p ≤ a + r + 1 ∧ labB a r c d p = a + 4 * r + 3 * c + 4 * d + 3 - p) ∨
    (a + r + 1 < p ∧ p ≤ a + 2 * r + 1 ∧ labB a r c d p = p - a - r - 1) ∨
    (a + 2 * r + 1 < p ∧ p ≤ a + 2 * r + 1 + c ∧ labB a r c d p = p + r + 2 * c + 4 * d - a) ∨
    (a + 2 * r + 1 + c < p ∧ p ≤ a + 2 * r + 1 + c + d ∧
      labB a r c d p = p + r + c + 3 * d - a) ∨
    (a + 2 * r + 1 + c + d < p ∧ p ≤ a + 3 * r + 2 + c + d ∧
      labB a r c d p = p - a - r - 1) ∨
    (a + 3 * r + 2 + c + d < p ∧ p ≤ a + 4 * r + 2 + c + d ∧
      labB a r c d p = a + 6 * r + 3 * c + 4 * d + 4 - p) ∨
    (a + 4 * r + 2 + c + d < p ∧ p ≤ a + 4 * r + 2 + 2 * c + d ∧
      labB a r c d p = a + 6 * r + 3 * c + 2 * d + 4 - p) ∨
    (a + 4 * r + 2 + 2 * c + d < p ∧ p ≤ a + 4 * r + 2 + 2 * c + 2 * d ∧
      labB a r c d p = a + 6 * r + 4 * c + 4 * d + 4 - p) ∨
    (a + 4 * r + 2 + 2 * c + 2 * d < p ∧ p ≤ a + 4 * r + 2 + 3 * c + 2 * d ∧
      labB a r c d p = p - a - 3 * r - 2 * c - d - 2) ∨
    (a + 4 * r + 2 + 3 * c + 2 * d < p ∧ p ≤ a + 4 * r + 2 + 3 * c + 3 * d ∧
      labB a r c d p = p - a - 3 * r - 3 * c - 2 * d - 2) ∨
    (a + 4 * r + 2 + 3 * c + 3 * d < p ∧
      labB a r c d p = a + 6 * r + 5 * c + 5 * d + 4 - p) := by
  by_cases g0 : p = 0
  · left
    exact ⟨g0, labB_s1 a r c d p g0⟩
  by_cases g1 : p ≤ a
  · iterate 1 right
    left
    exact ⟨by omega, g1, labB_s2 a r c d p (by omega) g1⟩
  by_cases g2 : p ≤ a + r + 1
  · iterate 2 right
    left
    exact ⟨by omega, g2, labB_s3 a r c d p (by omega) g2⟩
  by_cases g3 : p ≤ a + 2 * r + 1
  · iterate 3 right
    left
    exact ⟨by omega, g3, labB_s4 a r c d p (by omega) g3⟩
  by_cases g4 : p ≤ a + 2 * r + 1 + c
  · iterate 4 right
    left
    exact ⟨by omega, g4, labB_s5 a r c d p (by omega) g4⟩
  by_cases g5 : p ≤ a + 2 * r + 1 + c + d
  · iterate 5 right
    left
    exact ⟨by omega, g5, labB_s6 a r c d p (by omega) g5⟩
  by_cases g6 : p ≤ a + 3 * r + 2 + c + d
  · iterate 6 right
    left
    exact ⟨by omega, g6, labB_s7 a r c d p (by omega) g6⟩
  by_cases g7 : p ≤ a + 4 * r + 2 + c + d
  · iterate 7 right
    left
    exact ⟨by omega, g7, labB_s8 a r c d p (by omega) g7⟩
  by_cases g8 : p ≤ a + 4 * r + 2 + 2 * c + d
  · iterate 8 right
    left
    exact ⟨by omega, g8, labB_s9 a r c d p (by omega) g8⟩
  by_cases g9 : p ≤ a + 4 * r + 2 + 2 * c + 2 * d
  · iterate 9 right
    left
    exact ⟨by omega, g9, labB_s10 a r c d p (by omega) g9⟩
  by_cases g10 : p ≤ a + 4 * r + 2 + 3 * c + 2 * d
  · iterate 10 right
    left
    exact ⟨by omega, g10, labB_s11 a r c d p (by omega) g10⟩
  by_cases g11 : p ≤ a + 4 * r + 2 + 3 * c + 3 * d
  · iterate 11 right
    left
    exact ⟨by omega, g11, labB_s12 a r c d p (by omega) g11⟩
  iterate 12 right
  exact ⟨by omega, labB_s13 a r c d p (by omega)⟩

lemma labB_le (a r c d p : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) :
    labB a r c d p ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d := by
  rcases labB_cases a r c d p with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

lemma labB_inj (a r c d p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d)
    (hq : q ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (e : labB a r c d p = labB a r c d q) :
    p = q := by
  rcases labB_cases a r c d p with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases labB_cases a r c d q with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
  omega

lemma labB_cover (a r c d D : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (labB a r c d x) (labB a r c d y) = D := by
  unfold SpiderRel Nat.dist
  have h0 := labB_s1 a r c d 0 rfl
  by_cases hA : D ≤ r
  · have ey := labB_s4 a r c d (a + r + 1 + D) (by omega) (by omega)
    exact ⟨0, a + r + 1 + D, by omega, by omega⟩
  by_cases hM : D ≤ 3 * r + 2 * c + 3 * d + 1
  · rcases Nat.even_or_odd' (D - r) with ⟨k, hk | hk⟩
    · by_cases k1 : k ≤ c
      · let i := c - k
        let x := a + 4 * r + 2 + c + d + 1 + i
        let y := x + c + d
        have ex := labB_s9 a r c d x (by omega) (by omega)
        have ey := labB_s11 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k2 : k ≤ c + d
      · let i := c + d - k
        let x := a + 4 * r + 2 + 3 * c + 2 * d + 1 + i
        let y := x + d
        have ex := labB_s12 a r c d x (by omega) (by omega)
        have ey := labB_s13 a r c d y (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k3 : k ≤ 2 * c + d
      · let i := k - c - d - 1
        let x := a + 2 * r + 2 + i
        let y := x + (2 * r + 1) + c + d
        have ex := labB_s5 a r c d x (by omega) (by omega)
        have ey := labB_s9 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      · let i := 2 * c + d + r + 1 - k
        let x := a + 1 + i
        let y := x + (2 * r + 1) + c + d
        have ex := labB_s3 a r c d x (by omega) (by omega)
        have ey := labB_s7 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
    · by_cases k1 : k < d
      · let x := a + 2 * r + 2 + c + k
        let y := x + (2 * r + 1) + c + d
        have ex := labB_s6 a r c d x (by omega) (by omega)
        have ey := labB_s10 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k2 : k < 2 * d
      · let i := 2 * d - 1 - k
        let x := a + 4 * r + 2 + 2 * c + d + 1 + i
        let y := x + c + d
        have ex := labB_s10 a r c d x (by omega) (by omega)
        have ey := labB_s12 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      · let i := 2 * d + r - 1 - k
        let x := a + r + 2 + i
        let y := x + (2 * r + 1) + c + d
        have ex := labB_s4 a r c d x (by omega) (by omega)
        have ey := labB_s8 a r c d y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
  by_cases hD1 : D ≤ 3 * r + 2 * c + 4 * d + 1
  · let y := D + a - r - c - 3 * d
    have ey := labB_s6 a r c d y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  by_cases hC1 : D ≤ 3 * r + 3 * c + 4 * d + 1
  · let y := D + a - r - 2 * c - 4 * d
    have ey := labB_s5 a r c d y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  by_cases hB1 : D ≤ 4 * r + 3 * c + 4 * d + 2
  · let y := a + 4 * r + 3 * c + 4 * d + 3 - D
    have ey := labB_s3 a r c d y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  · let y := D - (4 * r + 2 + 3 * c + 4 * d)
    have ey := labB_s2 a r c d y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩

theorem spider_positions (a b c d : ℕ) (hb : Even b) (hb0 : 0 < b)
    (hd : d + 1 = 2 * c ∨ d = 2 * c + 1) :
    ∃ L : ℕ → ℕ, (∀ p ≤ a + 2 * b + 3 * c + 4 * d, L p ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∀ q ≤ a + 2 * b + 3 * c + 4 * d, L p = L q → p = q) ∧
      ∀ D, 1 ≤ D → D ≤ a + 2 * b + 3 * c + 4 * d →
        ∃ x y, SpiderRel a b c d x y ∧ Nat.dist (L x) (L y) = D := by
  obtain ⟨s, hs⟩ := hb
  obtain ⟨r, rfl⟩ : ∃ r, b = (2 * r + 1) + 1 := ⟨s - 1, by omega⟩
  rcases hd with hdA | hdB
  · exact extend_leg2 a (2 * r + 1) c d (labA (a + 1) r c d)
      (fun q hq => labA_le (a + 1) r c d q hq)
      (fun p hp q hq h => labA_inj (a + 1) r c d p q hp hq h)
      (fun D h1 h2 => labA_cover (a + 1) r c d D hdA h1 h2)
      (by have := labA_s2 (a + 1) r c d (a + 1) (by omega) le_rfl; omega)
  · exact extend_leg2 a (2 * r + 1) c d (labB (a + 1) r c d)
      (fun q hq => labB_le (a + 1) r c d q hq)
      (fun p hp q hq h => labB_inj (a + 1) r c d p q hp hq h)
      (fun D h1 h2 => labB_cover (a + 1) r c d D hdB h1 h2)
      (by have := labB_s2 (a + 1) r c d (a + 1) (by omega) le_rfl; omega)

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderGraceful4Even

open SimpleGraph OMA.SpiderGraceful4Even in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro V _ _ T _ hT hclass
  obtain ⟨a, b, c, d, φ, ⟨hb, hb0, hd⟩, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ SpiderRel a b c d (φ u) (φ v) ∨ SpiderRel a b c d (φ v) (φ u) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c + 4 * d := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ _ hinj hle hsurj
    omega
  intro m
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider_positions a b c d hb hb0 hd
  refine ⟨fun v => L (φ v), fun u v h => hinj (hLinj _ (hle u) _ (hle v) h),
    fun v => (hLle _ (hle v)).trans_eq hm.symm, ?_⟩
  intro D hD
  rw [Finset.mem_Icc] at hD
  obtain ⟨x, y, hxy, hd'⟩ := hcov D hD.1 (hD.2.trans_eq hm)
  have hx : x ≤ a + 2 * b + 3 * c + 4 * d := by unfold SpiderRel at hxy; omega
  have hy : y ≤ a + 2 * b + 3 * c + 4 * d := by unfold SpiderRel at hxy; omega
  obtain ⟨u, rfl⟩ := hsurj x hx
  obtain ⟨v, rfl⟩ := hsurj y hy
  exact ⟨u, v, (hadj' u v).mpr (Or.inl hxy), hd'⟩
