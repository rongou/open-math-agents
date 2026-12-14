import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# All spiders S(1^a, 3^c, 4^d) are graceful

Proves step H2 of `GracefulLabeling.graceful_tree_conjecture.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1`.

For `b = 0` and arbitrary `a, c, d : ℕ`:
- When `c = 0` and `d = 0`, the spider is a star `S(1^a)` and the identity labeling is graceful.
- When `Odd (c + d)`, we split `(c, d) = (c1 + c2, d1 + d2)` with `c1 + d1 = c2 + d2 + 1` and
  `c1 = c2 ∨ c1 = c2 + 1`, and define a unified 16-segment piecewise-affine 8-interval palindromic
  shell labeling `labShell` in breadth-first order whose centre has label `0`, whose `a`-th leaf
  has the top label `m`, and whose edge differences cover `1..m` via two contiguous stride-2
  chains plus the centre edges.
- When `Even (c + d)` with `d > 0`, we apply `labShell` to `S(1^(a+1), 3^c, 4^(d-1))` and extend
  the `(a+1)`-th leaf to a length-4 leg via `extend_leg4` (three complement-and-append steps).
- When `Even (c + d)` with `d = 0` and `c > 0`, we apply `labShell` to `S(1^(a+1), 3^(c-1))` and
  extend the `(a+1)`-th leaf to a length-3 leg via `extend_leg3` (two complement-and-append steps).
-/

namespace OMA.SpiderGraceful34

/-- `x` is the parent of `y` in the breadth-first numbering of `S(1^a, 2^b, 3^c, 4^d)`. -/
def SpiderRel (a b c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
    (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
    (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
    (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)

/- ### General `L = 3` and `L = 4` complement-and-append extensions -/

/-- Forward BFS index embedding from `S(1^(a+1), 2^b, 3^c, 4^d)` into `S(1^a, 2^b, 3^(c+1), 4^d)`. -/
def phi3 (a b c d q : ℕ) : ℕ :=
  if q ≤ a then q
  else if q = a + 1 then a + b + 1
  else if q ≤ a + 1 + b then q - 1
  else if q ≤ a + 1 + 2 * b + c + d then q
  else if q ≤ a + 1 + 2 * b + 2 * c + 2 * d then q + 1
  else q + 2

/-- Left inverse of `phi3` off the two inserted vertices. -/
def psi3 (a b c d p : ℕ) : ℕ :=
  if p ≤ a then p
  else if p ≤ a + b then p + 1
  else if p = a + b + 1 then a + 1
  else if p < a + 2 * b + c + d + 2 then p
  else if p < a + 2 * b + 2 * c + 2 * d + 3 then p - 1
  else p - 2

lemma psi3_phi3 (a b c d q : ℕ) : psi3 a b c d (phi3 a b c d q) = q := by
  unfold phi3
  split_ifs <;> (unfold psi3; split_ifs <;> omega)

lemma phi3_psi3 (a b c d p : ℕ)
    (h2 : p ≠ a + 2 * b + c + d + 2) (h3 : p ≠ a + 2 * b + 2 * c + 2 * d + 3) :
    phi3 a b c d (psi3 a b c d p) = p := by
  unfold psi3
  split_ifs <;> (unfold phi3; split_ifs <;> omega)

lemma phi3_rel (a b c d x y : ℕ) (hxy : SpiderRel (a + 1) b c d x y) :
    SpiderRel a b (c + 1) d (phi3 a b c d x) (phi3 a b c d y) := by
  rcases hxy with ⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · have hx : phi3 a b c d 0 = 0 := by unfold phi3; split_ifs <;> omega
    rw [hx]; unfold SpiderRel phi3; split_ifs <;> omega
  · have hx : phi3 a b c d x = if x ≤ a + 1 + b then x - 1 else x := by
      unfold phi3; split_ifs <;> omega
    have hy : phi3 a b c d (x + b + c + d) =
        if x + b + c + d ≤ a + 1 + 2 * b + c + d then x + b + c + d else x + b + c + d + 1 := by
      unfold phi3; split_ifs <;> omega
    rw [hx, hy]; unfold SpiderRel; split_ifs <;> omega
  · have hx : phi3 a b c d x = x + 1 := by unfold phi3; split_ifs <;> omega
    have hy : phi3 a b c d (x + c + d) = x + c + d + 2 := by unfold phi3; split_ifs <;> omega
    rw [hx, hy]; unfold SpiderRel; omega
  · have hx : phi3 a b c d x = x + 2 := by unfold phi3; split_ifs <;> omega
    have hy : phi3 a b c d (x + d) = x + d + 2 := by unfold phi3; split_ifs <;> omega
    rw [hx, hy]; unfold SpiderRel; omega

lemma extend_leg3 (a b c d : ℕ) (L : ℕ → ℕ)
    (hLle : ∀ q ≤ a + 1 + 2 * b + 3 * c + 4 * d, L q ≤ a + 1 + 2 * b + 3 * c + 4 * d)
    (hLinj : ∀ p ≤ a + 1 + 2 * b + 3 * c + 4 * d, ∀ q ≤ a + 1 + 2 * b + 3 * c + 4 * d,
      L p = L q → p = q)
    (hLcov : ∀ D, 1 ≤ D → D ≤ a + 1 + 2 * b + 3 * c + 4 * d →
      ∃ x y, SpiderRel (a + 1) b c d x y ∧ Nat.dist (L x) (L y) = D)
    (hTop : L (a + 1) = a + 1 + 2 * b + 3 * c + 4 * d) :
    ∃ L' : ℕ → ℕ,
      (∀ p ≤ a + 2 * b + 3 * (c + 1) + 4 * d, L' p ≤ a + 2 * b + 3 * (c + 1) + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * (c + 1) + 4 * d, ∀ q ≤ a + 2 * b + 3 * (c + 1) + 4 * d,
        L' p = L' q → p = q) ∧
      ∀ D, 1 ≤ D → D ≤ a + 2 * b + 3 * (c + 1) + 4 * d →
        ∃ x y, SpiderRel a b (c + 1) d x y ∧ Nat.dist (L' x) (L' y) = D := by
  let M0 := a + 1 + 2 * b + 3 * c + 4 * d
  let p2 := a + 2 * b + c + d + 2
  let p3 := a + 2 * b + 2 * c + 2 * d + 3
  let L' : ℕ → ℕ := fun p => if p = p2 then 0 else if p = p3 then M0 + 2 else L (psi3 a b c d p) + 1
  have hpsi_le : ∀ p, p ≤ M0 + 2 → p ≠ p2 → p ≠ p3 → psi3 a b c d p ≤ M0 := by
    intro p hp h2 h3; unfold psi3; split_ifs <;> omega
  have hphi_ne2 : ∀ q, phi3 a b c d q ≠ p2 := by
    intro q; unfold phi3; split_ifs <;> omega
  have hphi_ne3 : ∀ q, phi3 a b c d q ≠ p3 := by
    intro q; unfold phi3; split_ifs <;> omega
  have hL'_phi : ∀ q, L' (phi3 a b c d q) = L q + 1 := by
    intro q; simp only [L', if_neg (hphi_ne2 q), if_neg (hphi_ne3 q), psi3_phi3]
  refine ⟨L', ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [L']
    split_ifs with h2 h3
    · omega
    · omega
    · have := hLle _ (hpsi_le p (by omega) h2 h3); omega
  · intro p hp q hq heq
    have hval : ∀ r, r ≤ M0 + 2 →
        (r = p2 ∧ L' r = 0) ∨ (r = p3 ∧ L' r = M0 + 2) ∨
        (r ≠ p2 ∧ r ≠ p3 ∧ L' r = L (psi3 a b c d r) + 1 ∧ L (psi3 a b c d r) ≤ M0) := by
      intro r hr
      by_cases h2 : r = p2
      · left; exact ⟨h2, by dsimp only [L']; rw [if_pos h2]⟩
      by_cases h3 : r = p3
      · right; left; exact ⟨h3, by dsimp only [L']; rw [if_neg h2, if_pos h3]⟩
      right; right
      exact ⟨h2, h3, by dsimp only [L']; rw [if_neg h2, if_neg h3], hLle _ (hpsi_le r hr h2 h3)⟩
    rcases hval p (by omega) with ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩ | ⟨hp2, hp3, hpv, hpl⟩ <;>
    rcases hval q (by omega) with ⟨rfl, hqv⟩ | ⟨rfl, hqv⟩ | ⟨hq2, hq3, hqv, hql⟩ <;>
    try omega
    have hpsieq := hLinj _ (hpsi_le p (by omega) hp2 hp3) _ (hpsi_le q (by omega) hq2 hq3)
      (by omega)
    rw [← phi3_psi3 a b c d p hp2 hp3, ← phi3_psi3 a b c d q hq2 hq3, hpsieq]
  · intro D hD1 hD2
    by_cases htop2 : D = M0 + 2
    · refine ⟨p2, p3, ?_, ?_⟩
      · unfold SpiderRel; omega
      · have e1 : L' p2 = 0 := by dsimp only [L']; rw [if_pos rfl]
        have e2 : L' p3 = M0 + 2 := by dsimp only [L']; rw [if_neg (by omega), if_pos rfl]
        rw [e1, e2]; unfold Nat.dist; omega
    by_cases htop1 : D = M0 + 1
    · refine ⟨a + b + 1, p2, ?_, ?_⟩
      · unfold SpiderRel; omega
      · have e1 : L' (a + b + 1) = M0 + 1 := by
          have hps : psi3 a b c d (a + b + 1) = a + 1 := by unfold psi3; split_ifs <;> omega
          dsimp only [L']; rw [if_neg (by omega), if_neg (by omega), hps, hTop]
        have e2 : L' p2 = 0 := by dsimp only [L']; rw [if_pos rfl]
        rw [e1, e2]; unfold Nat.dist; omega
    · obtain ⟨x, y, hxy, hdist⟩ := hLcov D hD1 (by omega)
      refine ⟨phi3 a b c d x, phi3 a b c d y, phi3_rel a b c d x y hxy, ?_⟩
      rw [hL'_phi x, hL'_phi y]
      unfold Nat.dist at hdist ⊢
      omega

/-- Forward BFS index embedding from `S(1^(a+1), 2^b, 3^c, 4^d)` into `S(1^a, 2^b, 3^c, 4^(d+1))`. -/
def phi4 (a b c d q : ℕ) : ℕ :=
  if q ≤ a then q
  else if q = a + 1 then a + b + c + 1
  else if q ≤ a + 1 + b + c then q - 1
  else if q ≤ a + 1 + 2 * b + 2 * c + d then q
  else if q ≤ a + 1 + 2 * b + 3 * c + 2 * d then q + 1
  else if q ≤ a + 1 + 2 * b + 3 * c + 3 * d then q + 2
  else q + 3

/-- Left inverse of `phi4` off the three inserted vertices. -/
def psi4 (a b c d p : ℕ) : ℕ :=
  if p ≤ a then p
  else if p ≤ a + b + c then p + 1
  else if p = a + b + c + 1 then a + 1
  else if p < a + 2 * b + 2 * c + d + 2 then p
  else if p < a + 2 * b + 3 * c + 2 * d + 3 then p - 1
  else if p < a + 2 * b + 3 * c + 3 * d + 4 then p - 2
  else p - 3

lemma psi4_phi4 (a b c d q : ℕ) : psi4 a b c d (phi4 a b c d q) = q := by
  unfold phi4
  split_ifs <;> (unfold psi4; split_ifs <;> omega)

lemma phi4_psi4 (a b c d p : ℕ)
    (h2 : p ≠ a + 2 * b + 2 * c + d + 2)
    (h3 : p ≠ a + 2 * b + 3 * c + 2 * d + 3)
    (h4 : p ≠ a + 2 * b + 3 * c + 3 * d + 4) :
    phi4 a b c d (psi4 a b c d p) = p := by
  unfold psi4
  split_ifs <;> (unfold phi4; split_ifs <;> omega)

lemma phi4_rel (a b c d x y : ℕ) (hxy : SpiderRel (a + 1) b c d x y) :
    SpiderRel a b c (d + 1) (phi4 a b c d x) (phi4 a b c d y) := by
  rcases hxy with ⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · have hx : phi4 a b c d 0 = 0 := by unfold phi4; split_ifs <;> omega
    rw [hx]; unfold SpiderRel phi4; split_ifs <;> omega
  · have hx : phi4 a b c d x = if x ≤ a + 1 + b + c then x - 1 else x := by
      unfold phi4; split_ifs <;> omega
    have hy : phi4 a b c d (x + b + c + d) =
        if x + b + c + d ≤ a + 1 + 2 * b + 2 * c + d then x + b + c + d else x + b + c + d + 1 := by
      unfold phi4; split_ifs <;> omega
    rw [hx, hy]; unfold SpiderRel; split_ifs <;> omega
  · have hx : phi4 a b c d x =
        if x ≤ a + 1 + 2 * b + 2 * c + d then x else x + 1 := by
      unfold phi4; split_ifs <;> omega
    have hy : phi4 a b c d (x + c + d) =
        if x + c + d ≤ a + 1 + 2 * b + 3 * c + 2 * d then x + c + d + 1 else x + c + d + 2 := by
      unfold phi4; split_ifs <;> omega
    rw [hx, hy]; unfold SpiderRel; split_ifs <;> omega
  · have hx : phi4 a b c d x = x + 2 := by unfold phi4; split_ifs <;> omega
    have hy : phi4 a b c d (x + d) = x + d + 3 := by unfold phi4; split_ifs <;> omega
    rw [hx, hy]; unfold SpiderRel; omega

lemma extend_leg4 (a b c d : ℕ) (L : ℕ → ℕ)
    (hLle : ∀ q ≤ a + 1 + 2 * b + 3 * c + 4 * d, L q ≤ a + 1 + 2 * b + 3 * c + 4 * d)
    (hLinj : ∀ p ≤ a + 1 + 2 * b + 3 * c + 4 * d, ∀ q ≤ a + 1 + 2 * b + 3 * c + 4 * d,
      L p = L q → p = q)
    (hLcov : ∀ D, 1 ≤ D → D ≤ a + 1 + 2 * b + 3 * c + 4 * d →
      ∃ x y, SpiderRel (a + 1) b c d x y ∧ Nat.dist (L x) (L y) = D)
    (hTop : L (a + 1) = a + 1 + 2 * b + 3 * c + 4 * d) :
    ∃ L' : ℕ → ℕ,
      (∀ p ≤ a + 2 * b + 3 * c + 4 * (d + 1), L' p ≤ a + 2 * b + 3 * c + 4 * (d + 1)) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * (d + 1), ∀ q ≤ a + 2 * b + 3 * c + 4 * (d + 1),
        L' p = L' q → p = q) ∧
      ∀ D, 1 ≤ D → D ≤ a + 2 * b + 3 * c + 4 * (d + 1) →
        ∃ x y, SpiderRel a b c (d + 1) x y ∧ Nat.dist (L' x) (L' y) = D := by
  let M0 := a + 1 + 2 * b + 3 * c + 4 * d
  let p2 := a + 2 * b + 2 * c + d + 2
  let p3 := a + 2 * b + 3 * c + 2 * d + 3
  let p4 := a + 2 * b + 3 * c + 3 * d + 4
  let L' : ℕ → ℕ := fun p =>
    if p = p2 then M0 + 2
    else if p = p3 then 0
    else if p = p4 then M0 + 3
    else M0 + 1 - L (psi4 a b c d p)
  have hpsi_le : ∀ p, p ≤ M0 + 3 → p ≠ p2 → p ≠ p3 → p ≠ p4 → psi4 a b c d p ≤ M0 := by
    intro p hp h2 h3 h4; unfold psi4; split_ifs <;> omega
  have hphi_ne2 : ∀ q, phi4 a b c d q ≠ p2 := by
    intro q; unfold phi4; split_ifs <;> omega
  have hphi_ne3 : ∀ q, phi4 a b c d q ≠ p3 := by
    intro q; unfold phi4; split_ifs <;> omega
  have hphi_ne4 : ∀ q, phi4 a b c d q ≠ p4 := by
    intro q; unfold phi4; split_ifs <;> omega
  have hL'_phi : ∀ q, L' (phi4 a b c d q) = M0 + 1 - L q := by
    intro q; simp only [L', if_neg (hphi_ne2 q), if_neg (hphi_ne3 q), if_neg (hphi_ne4 q), psi4_phi4]
  refine ⟨L', ?_, ?_, ?_⟩
  · intro p _
    dsimp only [L']
    split_ifs <;> omega
  · intro p hp q hq heq
    have hval : ∀ r, r ≤ M0 + 3 →
        (r = p2 ∧ L' r = M0 + 2) ∨ (r = p3 ∧ L' r = 0) ∨ (r = p4 ∧ L' r = M0 + 3) ∨
        (r ≠ p2 ∧ r ≠ p3 ∧ r ≠ p4 ∧ L' r = M0 + 1 - L (psi4 a b c d r) ∧
          L (psi4 a b c d r) ≤ M0) := by
      intro r hr
      by_cases h2 : r = p2
      · left; exact ⟨h2, by dsimp only [L']; rw [if_pos h2]⟩
      by_cases h3 : r = p3
      · right; left; exact ⟨h3, by dsimp only [L']; rw [if_neg h2, if_pos h3]⟩
      by_cases h4 : r = p4
      · right; right; left; exact ⟨h4, by dsimp only [L']; rw [if_neg h2, if_neg h3, if_pos h4]⟩
      right; right; right
      exact ⟨h2, h3, h4, by dsimp only [L']; rw [if_neg h2, if_neg h3, if_neg h4],
        hLle _ (hpsi_le r hr h2 h3 h4)⟩
    rcases hval p (by omega) with ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩ | ⟨rfl, hpv⟩ | ⟨hp2, hp3, hp4, hpv, hpl⟩ <;>
    rcases hval q (by omega) with ⟨rfl, hqv⟩ | ⟨rfl, hqv⟩ | ⟨rfl, hqv⟩ | ⟨hq2, hq3, hq4, hqv, hql⟩ <;>
    try omega
    have hpsieq := hLinj _ (hpsi_le p (by omega) hp2 hp3 hp4) _ (hpsi_le q (by omega) hq2 hq3 hq4)
      (by omega)
    rw [← phi4_psi4 a b c d p hp2 hp3 hp4, ← phi4_psi4 a b c d q hq2 hq3 hq4, hpsieq]
  · intro D hD1 hD2
    by_cases htop3 : D = M0 + 3
    · refine ⟨p3, p4, ?_, ?_⟩
      · unfold SpiderRel; omega
      · have e1 : L' p3 = 0 := by dsimp only [L']; rw [if_neg (by omega), if_pos rfl]
        have e2 : L' p4 = M0 + 3 := by
          dsimp only [L']; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        rw [e1, e2]; unfold Nat.dist; omega
    by_cases htop2 : D = M0 + 2
    · refine ⟨p2, p3, ?_, ?_⟩
      · unfold SpiderRel; omega
      · have e1 : L' p2 = M0 + 2 := by dsimp only [L']; rw [if_pos rfl]
        have e2 : L' p3 = 0 := by dsimp only [L']; rw [if_neg (by omega), if_pos rfl]
        rw [e1, e2]; unfold Nat.dist; omega
    by_cases htop1 : D = M0 + 1
    · refine ⟨a + b + c + 1, p2, ?_, ?_⟩
      · unfold SpiderRel; omega
      · have e1 : L' (a + b + c + 1) = 1 := by
          have hps : psi4 a b c d (a + b + c + 1) = a + 1 := by unfold psi4; split_ifs <;> omega
          dsimp only [L']; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hps, hTop]
          omega
        have e2 : L' p2 = M0 + 2 := by dsimp only [L']; rw [if_pos rfl]
        rw [e1, e2]; unfold Nat.dist; omega
    · obtain ⟨x, y, hxy, hdist⟩ := hLcov D hD1 (by omega)
      have hx : x ≤ M0 := by unfold SpiderRel at hxy; omega
      have hy : y ≤ M0 := by unfold SpiderRel at hxy; omega
      have hlx := hLle x hx
      have hly := hLle y hy
      refine ⟨phi4 a b c d x, phi4 a b c d y, phi4_rel a b c d x y hxy, ?_⟩
      rw [hL'_phi x, hL'_phi y]
      unfold Nat.dist at hdist ⊢
      omega

/- ### Unified 8-interval palindromic shell for `S(1^a, 3^(c1+c2), 4^(d1+d2))` -/

/-- Piecewise-affine BFS labeling for `S(1^a, 3^(c1+c2), 4^(d1+d2))` when `c1 + d1 = c2 + d2 + 1`. -/
def labS (a c1 c2 d1 d2 p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a then 3 * c1 + 3 * c2 + 4 * d1 + 4 * d2 + p
  else if p ≤ a + c1 then a + 3 * c1 + 3 * c2 + 3 * d1 + 4 * d2 + 1 - p
  else if p ≤ a + c1 + c2 then p + d2 - a - c1
  else if p ≤ a + c1 + c2 + d1 then a + 4 * c1 + 4 * c2 + 4 * d1 + 4 * d2 + 1 - p
  else if p ≤ a + c1 + c2 + d1 + d2 then p - a - c1 - c2 - d1
  else if p ≤ a + 2 * c1 + c2 + d1 + d2 then p - a - c1
  else if p ≤ a + 2 * c1 + 2 * c2 + d1 + d2 then a + 4 * c1 + 4 * c2 + 4 * d1 + 4 * d2 + 1 - p
  else if p ≤ a + 2 * c1 + 2 * c2 + 2 * d1 + d2 then p - a - 2 * c1 - c2 - d1
  else if p ≤ a + 2 * c1 + 2 * c2 + 2 * d1 + 2 * d2 then
    a + 4 * c1 + 5 * c2 + 5 * d1 + 5 * d2 + 1 - p
  else if p ≤ a + 3 * c1 + 2 * c2 + 2 * d1 + 2 * d2 then
    a + 4 * c1 + 4 * c2 + 4 * d1 + 5 * d2 + 1 - p
  else if p ≤ a + 3 * c1 + 3 * c2 + 2 * d1 + 2 * d2 then p - a - 2 * c1 - c2 - d1
  else if p ≤ a + 3 * c1 + 3 * c2 + 3 * d1 + 2 * d2 then
    a + 5 * c1 + 5 * c2 + 5 * d1 + 5 * d2 + 1 - p
  else if p ≤ a + 3 * c1 + 3 * c2 + 3 * d1 + 3 * d2 then p - a - 2 * c1 - 2 * c2 - 2 * d1 - d2
  else if p ≤ a + 3 * c1 + 3 * c2 + 4 * d1 + 3 * d2 then p - a - 2 * c1 - c2 - 2 * d1 - d2
  else a + 4 * c1 + 5 * c2 + 6 * d1 + 6 * d2 + 1 - p

/-- Explicit left inverse of `labS` on `0..m`, ordered by the 16 disjoint value bands. -/
def invS (a c1 c2 d1 d2 v : ℕ) : ℕ :=
  if v = 0 then 0
  else if v ≤ d2 then v + a + c1 + c2 + d1
  else if v ≤ c2 + d2 then v + a + c1 - d2
  else if v ≤ c2 + d1 + d2 then v + a + 2 * c1 + c2 + d1
  else if v ≤ c1 + c2 + d1 + d2 then v + a + c1
  else if v ≤ c1 + c2 + d1 + 2 * d2 then v + a + 2 * c1 + 2 * c2 + 2 * d1 + d2
  else if v ≤ c1 + 2 * c2 + d1 + 2 * d2 then v + a + 2 * c1 + c2 + d1
  else if v ≤ c1 + 2 * c2 + 2 * d1 + 2 * d2 then v + a + 2 * c1 + c2 + 2 * d1 + d2
  else if v ≤ c1 + 2 * c2 + 2 * d1 + 3 * d2 then a + 4 * c1 + 5 * c2 + 6 * d1 + 6 * d2 + 1 - v
  else if v ≤ 2 * c1 + 2 * c2 + 2 * d1 + 3 * d2 then a + 4 * c1 + 4 * c2 + 4 * d1 + 5 * d2 + 1 - v
  else if v ≤ 2 * c1 + 2 * c2 + 3 * d1 + 3 * d2 then a + 5 * c1 + 5 * c2 + 5 * d1 + 5 * d2 + 1 - v
  else if v ≤ 2 * c1 + 3 * c2 + 3 * d1 + 3 * d2 then a + 4 * c1 + 4 * c2 + 4 * d1 + 4 * d2 + 1 - v
  else if v ≤ 2 * c1 + 3 * c2 + 3 * d1 + 4 * d2 then a + 4 * c1 + 5 * c2 + 5 * d1 + 5 * d2 + 1 - v
  else if v ≤ 3 * c1 + 3 * c2 + 3 * d1 + 4 * d2 then a + 3 * c1 + 3 * c2 + 3 * d1 + 4 * d2 + 1 - v
  else if v ≤ 3 * c1 + 3 * c2 + 4 * d1 + 4 * d2 then a + 4 * c1 + 4 * c2 + 4 * d1 + 4 * d2 + 1 - v
  else v - (3 * c1 + 3 * c2 + 4 * d1 + 4 * d2)

lemma labS_s1 (a c1 c2 d1 d2 p : ℕ) (h0 : p = 0) : labS a c1 c2 d1 d2 p = 0 := by
  rw [labS, if_pos h0]

lemma labS_s2 (a c1 c2 d1 d2 p : ℕ) (h0 : 0 < p) (h1 : p ≤ a) :
    labS a c1 c2 d1 d2 p = 3 * c1 + 3 * c2 + 4 * d1 + 4 * d2 + p := by
  rw [labS, if_neg (by omega), if_pos h1]

lemma labS_s3 (a c1 c2 d1 d2 p : ℕ) (h0 : a < p) (h1 : p ≤ a + c1) :
    labS a c1 c2 d1 d2 p = a + 3 * c1 + 3 * c2 + 3 * d1 + 4 * d2 + 1 - p := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s4 (a c1 c2 d1 d2 p : ℕ) (h0 : a + c1 < p) (h1 : p ≤ a + c1 + c2) :
    labS a c1 c2 d1 d2 p = p + d2 - a - c1 := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s5 (a c1 c2 d1 d2 p : ℕ) (h0 : a + c1 + c2 < p) (h1 : p ≤ a + c1 + c2 + d1) :
    labS a c1 c2 d1 d2 p = a + 4 * c1 + 4 * c2 + 4 * d1 + 4 * d2 + 1 - p := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s6 (a c1 c2 d1 d2 p : ℕ) (h0 : a + c1 + c2 + d1 < p) (h1 : p ≤ a + c1 + c2 + d1 + d2) :
    labS a c1 c2 d1 d2 p = p - a - c1 - c2 - d1 := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h1]

lemma labS_s7 (a c1 c2 d1 d2 p : ℕ) (h0 : a + c1 + c2 + d1 + d2 < p)
    (h1 : p ≤ a + 2 * c1 + c2 + d1 + d2) :
    labS a c1 c2 d1 d2 p = p - a - c1 := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s8 (a c1 c2 d1 d2 p : ℕ) (h0 : a + 2 * c1 + c2 + d1 + d2 < p)
    (h1 : p ≤ a + 2 * c1 + 2 * c2 + d1 + d2) :
    labS a c1 c2 d1 d2 p = a + 4 * c1 + 4 * c2 + 4 * d1 + 4 * d2 + 1 - p := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s9 (a c1 c2 d1 d2 p : ℕ) (h0 : a + 2 * c1 + 2 * c2 + d1 + d2 < p)
    (h1 : p ≤ a + 2 * c1 + 2 * c2 + 2 * d1 + d2) :
    labS a c1 c2 d1 d2 p = p - a - 2 * c1 - c2 - d1 := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s10 (a c1 c2 d1 d2 p : ℕ) (h0 : a + 2 * c1 + 2 * c2 + 2 * d1 + d2 < p)
    (h1 : p ≤ a + 2 * c1 + 2 * c2 + 2 * d1 + 2 * d2) :
    labS a c1 c2 d1 d2 p = a + 4 * c1 + 5 * c2 + 5 * d1 + 5 * d2 + 1 - p := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h1]

lemma labS_s11 (a c1 c2 d1 d2 p : ℕ) (h0 : a + 2 * c1 + 2 * c2 + 2 * d1 + 2 * d2 < p)
    (h1 : p ≤ a + 3 * c1 + 2 * c2 + 2 * d1 + 2 * d2) :
    labS a c1 c2 d1 d2 p = a + 4 * c1 + 4 * c2 + 4 * d1 + 5 * d2 + 1 - p := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s12 (a c1 c2 d1 d2 p : ℕ) (h0 : a + 3 * c1 + 2 * c2 + 2 * d1 + 2 * d2 < p)
    (h1 : p ≤ a + 3 * c1 + 3 * c2 + 2 * d1 + 2 * d2) :
    labS a c1 c2 d1 d2 p = p - a - 2 * c1 - c2 - d1 := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s13 (a c1 c2 d1 d2 p : ℕ) (h0 : a + 3 * c1 + 3 * c2 + 2 * d1 + 2 * d2 < p)
    (h1 : p ≤ a + 3 * c1 + 3 * c2 + 3 * d1 + 2 * d2) :
    labS a c1 c2 d1 d2 p = a + 5 * c1 + 5 * c2 + 5 * d1 + 5 * d2 + 1 - p := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s14 (a c1 c2 d1 d2 p : ℕ) (h0 : a + 3 * c1 + 3 * c2 + 3 * d1 + 2 * d2 < p)
    (h1 : p ≤ a + 3 * c1 + 3 * c2 + 3 * d1 + 3 * d2) :
    labS a c1 c2 d1 d2 p = p - a - 2 * c1 - 2 * c2 - 2 * d1 - d2 := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h1]

lemma labS_s15 (a c1 c2 d1 d2 p : ℕ) (h0 : a + 3 * c1 + 3 * c2 + 3 * d1 + 3 * d2 < p)
    (h1 : p ≤ a + 3 * c1 + 3 * c2 + 4 * d1 + 3 * d2) :
    labS a c1 c2 d1 d2 p = p - a - 2 * c1 - c2 - 2 * d1 - d2 := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos h1]

lemma labS_s16 (a c1 c2 d1 d2 p : ℕ) (h0 : a + 3 * c1 + 3 * c2 + 4 * d1 + 3 * d2 < p) :
    labS a c1 c2 d1 d2 p = a + 4 * c1 + 5 * c2 + 6 * d1 + 6 * d2 + 1 - p := by
  rw [labS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma labS_le_and_inv (a c1 c2 d1 d2 p : ℕ)
    (hp : p ≤ a + 3 * (c1 + c2) + 4 * (d1 + d2)) :
    labS a c1 c2 d1 d2 p ≤ a + 3 * (c1 + c2) + 4 * (d1 + d2) ∧
      invS a c1 c2 d1 d2 (labS a c1 c2 d1 d2 p) = p := by
  by_cases g0 : p = 0
  · rw [labS_s1 a c1 c2 d1 d2 p g0, invS, if_pos rfl]; omega
  by_cases g1 : p ≤ a
  · rw [labS_s2 a c1 c2 d1 d2 p (by omega) g1]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  by_cases g2 : p ≤ a + c1
  · rw [labS_s3 a c1 c2 d1 d2 p (by omega) g2]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]; omega
  by_cases g3 : p ≤ a + c1 + c2
  · rw [labS_s4 a c1 c2 d1 d2 p (by omega) g3]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  by_cases g4 : p ≤ a + c1 + c2 + d1
  · rw [labS_s5 a c1 c2 d1 d2 p (by omega) g4]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  by_cases g5 : p ≤ a + c1 + c2 + d1 + d2
  · rw [labS_s6 a c1 c2 d1 d2 p (by omega) g5]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_pos (by omega)]; omega
  by_cases g6 : p ≤ a + 2 * c1 + c2 + d1 + d2
  · rw [labS_s7 a c1 c2 d1 d2 p (by omega) g6]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]; omega
  by_cases g7 : p ≤ a + 2 * c1 + 2 * c2 + d1 + d2
  · rw [labS_s8 a c1 c2 d1 d2 p (by omega) g7]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  by_cases g8 : p ≤ a + 2 * c1 + 2 * c2 + 2 * d1 + d2
  · rw [labS_s9 a c1 c2 d1 d2 p (by omega) g8]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  by_cases g9 : p ≤ a + 2 * c1 + 2 * c2 + 2 * d1 + 2 * d2
  · rw [labS_s10 a c1 c2 d1 d2 p (by omega) g9]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]; omega
  by_cases g10 : p ≤ a + 3 * c1 + 2 * c2 + 2 * d1 + 2 * d2
  · rw [labS_s11 a c1 c2 d1 d2 p (by omega) g10]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]; omega
  by_cases g11 : p ≤ a + 3 * c1 + 3 * c2 + 2 * d1 + 2 * d2
  · rw [labS_s12 a c1 c2 d1 d2 p (by omega) g11]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  by_cases g12 : p ≤ a + 3 * c1 + 3 * c2 + 3 * d1 + 2 * d2
  · rw [labS_s13 a c1 c2 d1 d2 p (by omega) g12]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  by_cases g13 : p ≤ a + 3 * c1 + 3 * c2 + 3 * d1 + 3 * d2
  · rw [labS_s14 a c1 c2 d1 d2 p (by omega) g13]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega)]; omega
  by_cases g14 : p ≤ a + 3 * c1 + 3 * c2 + 4 * d1 + 3 * d2
  · rw [labS_s15 a c1 c2 d1 d2 p (by omega) g14]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · rw [labS_s16 a c1 c2 d1 d2 p (by omega)]
    refine ⟨by omega, ?_⟩
    rw [invS, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]; omega

lemma labS_inj (a c1 c2 d1 d2 p q : ℕ)
    (hp : p ≤ a + 3 * (c1 + c2) + 4 * (d1 + d2))
    (hq : q ≤ a + 3 * (c1 + c2) + 4 * (d1 + d2))
    (e : labS a c1 c2 d1 d2 p = labS a c1 c2 d1 d2 q) : p = q := by
  have h1 := (labS_le_and_inv a c1 c2 d1 d2 p hp).2
  have h2 := (labS_le_and_inv a c1 c2 d1 d2 q hq).2
  rw [← h1, ← h2, e]

lemma labS_cover (a c1 c2 d1 d2 D : ℕ)
    (hn : c1 + d1 = c2 + d2 + 1) (hbal : c1 = c2 ∨ c1 = c2 + 1)
    (h1 : 1 ≤ D) (h2 : D ≤ a + 3 * (c1 + c2) + 4 * (d1 + d2)) :
    ∃ x y, SpiderRel a 0 (c1 + c2) (d1 + d2) x y ∧
      Nat.dist (labS a c1 c2 d1 d2 x) (labS a c1 c2 d1 d2 y) = D := by
  unfold SpiderRel Nat.dist
  have h0 := labS_s1 a c1 c2 d1 d2 0 rfl
  by_cases hD2 : D ≤ d2
  · let y := a + c1 + c2 + d1 + D
    have ey := labS_s6 a c1 c2 d1 d2 y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  by_cases hC2 : D ≤ c2 + d2
  · let y := a + c1 + D - d2
    have ey := labS_s4 a c1 c2 d1 d2 y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  by_cases hM : D ≤ 2 * c1 + 3 * c2 + 3 * d1 + 4 * d2
  · by_cases hpar : (D + c1 + d2) % 2 = 1
    · -- Chain 1: D = c1 + d2 + 2*k + 1
      let k := (D - (c1 + d2) - 1) / 2
      have hDk : D = c1 + d2 + 2 * k + 1 := by omega
      by_cases k1 : k < d1
      · let i := d1 - 1 - k
        let x := a + 3 * c1 + 3 * c2 + 2 * d1 + 2 * d2 + 1 + i
        let y := x + (d1 + d2)
        have ex := labS_s13 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s15 a c1 c2 d1 d2 y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k2 : k < d1 + c2
      · let i := d1 + c2 - 1 - k
        let x := a + 2 * c1 + c2 + d1 + d2 + 1 + i
        let y := x + (c1 + c2) + (d1 + d2)
        have ex := labS_s8 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s12 a c1 c2 d1 d2 y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k3 : k < d1 + c2 + d2
      · let i := d1 + c2 + d2 - 1 - k
        let x := a + 2 * c1 + 2 * c2 + 2 * d1 + d2 + 1 + i
        let y := x + (c1 + c2) + (d1 + d2)
        have ex := labS_s10 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s14 a c1 c2 d1 d2 y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k4 : k < d1 + c2 + d2 + c1
      · let i := d1 + c2 + d2 + c1 - 1 - k
        let x := a + 1 + i
        let y := x + (c1 + c2) + (d1 + d2)
        have ex := labS_s3 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s7 a c1 c2 d1 d2 y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      · let i := d1 + c2 + d2 + c1 + d1 - 1 - k
        let x := a + c1 + c2 + 1 + i
        let y := x + (c1 + c2) + (d1 + d2)
        have ex := labS_s5 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s9 a c1 c2 d1 d2 y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
    · -- Chain 2: D = c2 + d1 + 2*k + 1
      let k := (D - (c2 + d1) - 1) / 2
      have hDk : D = c2 + d1 + 2 * k + 1 := by omega
      by_cases k1 : k < d2
      · let i := d2 - 1 - k
        let x := a + 3 * c1 + 3 * c2 + 3 * d1 + 2 * d2 + 1 + i
        let y := x + (d1 + d2)
        have ex := labS_s14 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s16 a c1 c2 d1 d2 y (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k2 : k < d2 + c1
      · let i := d2 + c1 - 1 - k
        let x := a + c1 + c2 + d1 + d2 + 1 + i
        let y := x + (c1 + c2) + (d1 + d2)
        have ex := labS_s7 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s11 a c1 c2 d1 d2 y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k3 : k < d2 + c1 + d1
      · let i := d2 + c1 + d1 - 1 - k
        let x := a + 2 * c1 + 2 * c2 + d1 + d2 + 1 + i
        let y := x + (c1 + c2) + (d1 + d2)
        have ex := labS_s9 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s13 a c1 c2 d1 d2 y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      by_cases k4 : k < d2 + c1 + d1 + c2
      · let i := d2 + c1 + d1 + c2 - 1 - k
        let x := a + c1 + 1 + i
        let y := x + (c1 + c2) + (d1 + d2)
        have ex := labS_s4 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s8 a c1 c2 d1 d2 y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
      · let i := d2 + c1 + d1 + c2 + d2 - 1 - k
        let x := a + c1 + c2 + d1 + 1 + i
        let y := x + (c1 + c2) + (d1 + d2)
        have ex := labS_s6 a c1 c2 d1 d2 x (by omega) (by omega)
        have ey := labS_s10 a c1 c2 d1 d2 y (by omega) (by omega)
        exact ⟨x, y, by omega, by omega⟩
  by_cases hC1 : D ≤ 3 * c1 + 3 * c2 + 3 * d1 + 4 * d2
  · let y := a + 3 * c1 + 3 * c2 + 3 * d1 + 4 * d2 + 1 - D
    have ey := labS_s3 a c1 c2 d1 d2 y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  by_cases hD1 : D ≤ 3 * c1 + 3 * c2 + 4 * d1 + 4 * d2
  · let y := a + 4 * c1 + 4 * c2 + 4 * d1 + 4 * d2 + 1 - D
    have ey := labS_s5 a c1 c2 d1 d2 y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  · let y := D - (3 * c1 + 3 * c2 + 4 * d1 + 4 * d2)
    have ey := labS_s2 a c1 c2 d1 d2 y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩

lemma odd_shell_positions (a c d : ℕ) (hodd : Odd (c + d)) :
    ∃ L : ℕ → ℕ, (∀ p ≤ a + 2 * 0 + 3 * c + 4 * d, L p ≤ a + 2 * 0 + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * 0 + 3 * c + 4 * d, ∀ q ≤ a + 2 * 0 + 3 * c + 4 * d, L p = L q → p = q) ∧
      (∀ D, 1 ≤ D → D ≤ a + 2 * 0 + 3 * c + 4 * d →
        ∃ x y, SpiderRel a 0 c d x y ∧ Nat.dist (L x) (L y) = D) ∧
      (0 < a → L a = a + 2 * 0 + 3 * c + 4 * d) := by
  obtain ⟨k, hk⟩ := hodd
  rcases Nat.even_or_odd' c with ⟨q, hc | hc⟩
  · let s := d / 2
    have hds : d = 2 * s + 1 := by omega
    have hce : c = q + q := by omega
    have hde : d = (s + 1) + s := by omega
    refine ⟨labS a q q (s + 1) s, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have := (labS_le_and_inv a q q (s + 1) s p (by omega)).1
      omega
    · intro p hp q' hq' e
      exact labS_inj a q q (s + 1) s p q' (by omega) (by omega) e
    · intro D h1 h2
      have := labS_cover a q q (s + 1) s D (by omega) (Or.inl rfl) h1 (by omega)
      simpa [← hce, ← hde] using this
    · intro ha
      have := labS_s2 a q q (s + 1) s a ha le_rfl
      omega
  · let s := d / 2
    have hds : d = 2 * s := by omega
    have hce : c = (q + 1) + q := by omega
    have hde : d = s + s := by omega
    refine ⟨labS a (q + 1) q s s, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have := (labS_le_and_inv a (q + 1) q s s p (by omega)).1
      omega
    · intro p hp q' hq' e
      exact labS_inj a (q + 1) q s s p q' (by omega) (by omega) e
    · intro D h1 h2
      have := labS_cover a (q + 1) q s s D (by omega) (Or.inr rfl) h1 (by omega)
      simpa [← hce, ← hde] using this
    · intro ha
      have := labS_s2 a (q + 1) q s s a ha le_rfl
      omega

theorem spider_positions (a c d : ℕ) :
    ∃ L : ℕ → ℕ, (∀ p ≤ a + 2 * 0 + 3 * c + 4 * d, L p ≤ a + 2 * 0 + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * 0 + 3 * c + 4 * d, ∀ q ≤ a + 2 * 0 + 3 * c + 4 * d, L p = L q → p = q) ∧
      ∀ D, 1 ≤ D → D ≤ a + 2 * 0 + 3 * c + 4 * d →
        ∃ x y, SpiderRel a 0 c d x y ∧ Nat.dist (L x) (L y) = D := by
  rcases Nat.even_or_odd (c + d) with hev | hodd
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · refine ⟨fun p => p, fun p hp => hp, fun p _ q _ e => e, fun D h1 h2 => ⟨0, D, ?_, ?_⟩⟩
        · unfold SpiderRel; omega
        · dsimp only; unfold Nat.dist; omega
      · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        obtain ⟨L, hle, hinj, hcov, htop⟩ := odd_shell_positions (a + 1) c' 0 (by
          obtain ⟨t, ht⟩ := hev; exact ⟨t - 1, by omega⟩)
        exact extend_leg3 a 0 c' 0 L hle hinj hcov (htop (by omega))
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨L, hle, hinj, hcov, htop⟩ := odd_shell_positions (a + 1) c d' (by
        obtain ⟨t, ht⟩ := hev; exact ⟨t - 1, by omega⟩)
      exact extend_leg4 a 0 c d' L hle hinj hcov (htop (by omega))
  · obtain ⟨L, hle, hinj, hcov, _⟩ := odd_shell_positions a c d hodd
    exact ⟨L, hle, hinj, hcov⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderGraceful34

open SimpleGraph OMA.SpiderGraceful34 in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro V _ _ T _ hT hclass
  obtain ⟨a, b, c, d, φ, rfl, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ SpiderRel a 0 c d (φ u) (φ v) ∨ SpiderRel a 0 c d (φ v) (φ u) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * 0 + 3 * c + 4 * d := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ _ hinj hle hsurj
    omega
  intro m
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider_positions a c d
  refine ⟨fun v => L (φ v), fun u v h => hinj (hLinj _ (hle u) _ (hle v) h),
    fun v => (hLle _ (hle v)).trans_eq hm.symm, ?_⟩
  intro D hD
  rw [Finset.mem_Icc] at hD
  obtain ⟨x, y, hxy, hd'⟩ := hcov D hD.1 (hD.2.trans_eq hm)
  have hx : x ≤ a + 2 * 0 + 3 * c + 4 * d := by unfold SpiderRel at hxy; omega
  have hy : y ≤ a + 2 * 0 + 3 * c + 4 * d := by unfold SpiderRel at hxy; omega
  obtain ⟨u, rfl⟩ := hsurj x hx
  obtain ⟨v, rfl⟩ := hsurj y hy
  exact ⟨u, v, (hadj' u v).mpr (Or.inl hxy), hd'⟩
