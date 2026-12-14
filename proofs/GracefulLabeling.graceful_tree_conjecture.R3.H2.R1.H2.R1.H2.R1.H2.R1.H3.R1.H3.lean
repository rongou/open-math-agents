import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Spiders S(1^a, 2^b, 3^c, 4^d) with b odd and d = 2c, d = 2c + 2, or d + 3 = 2c are graceful

Proves step H3 of `GracefulLabeling.graceful_tree_conjecture.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1`.

Write `b = 2r + 1`:
- When `d = 2c` and `c = 0`, the spider is `S(1^a, 2^(2r+1))`, handled directly by a 5-segment
  piecewise-affine BFS labeling `lab2`.
- When `d = 2c` and `c > 0`, `d - 1 = 2c - 1`, so we start from the center-0, last-leaf-top
  piecewise-affine labeling `labA` of `S(1^(a+1), 2^(2r+1), 3^c, 4^(d-1))` and apply `extend_leg4`.
- When `d = 2c + 2`, `d - 1 = 2c + 1`, so we start from the center-0, last-leaf-top piecewise-affine
  labeling `labB` of `S(1^(a+1), 2^(2r+1), 3^c, 4^(d-1))` and apply `extend_leg4`.
- When `d + 3 = 2c`, `c ≥ 2` and `d + 1 = 2(c - 1)`, so we start from `labA` of
  `S(1^(a+1), 2^(2r+1), 3^(c-1), 4^d)` and apply `extend_leg3`.
-/

namespace OMA.SpiderGraceful4Band

/-- `x` is the parent of `y` in the breadth-first numbering of `S(1^a, 2^b, 3^c, 4^d)`. -/
def SpiderRel (a b c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
    (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
    (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
    (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)

/- ### General `L = 3` and `L = 4` complement-and-append extensions -/

def phi3 (a b c d q : ℕ) : ℕ :=
  if q ≤ a then q
  else if q = a + 1 then a + b + 1
  else if q ≤ a + 1 + b then q - 1
  else if q ≤ a + 1 + 2 * b + c + d then q
  else if q ≤ a + 1 + 2 * b + 2 * c + 2 * d then q + 1
  else q + 2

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

def phi4 (a b c d q : ℕ) : ℕ :=
  if q ≤ a then q
  else if q = a + 1 then a + b + c + 1
  else if q ≤ a + 1 + b + c then q - 1
  else if q ≤ a + 1 + 2 * b + 2 * c + d then q
  else if q ≤ a + 1 + 2 * b + 3 * c + 2 * d then q + 1
  else if q ≤ a + 1 + 2 * b + 3 * c + 3 * d then q + 2
  else q + 3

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

/- ### Degenerate case `c = 0, d = 0`: `S(1^a, 2^(2r+1))` -/

def lab2 (a r p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a then 4 * r + 2 + p
  else if p ≤ a + r + 1 then a + 4 * r + 3 - p
  else if p ≤ a + 3 * r + 2 then p - a - r - 1
  else a + 6 * r + 4 - p

lemma lab2_s1 (a r p : ℕ) (h0 : p = 0) : lab2 a r p = 0 := by
  rw [lab2, if_pos h0]

lemma lab2_s2 (a r p : ℕ) (h0 : 0 < p) (h1 : p ≤ a) : lab2 a r p = 4 * r + 2 + p := by
  rw [lab2, if_neg (by omega), if_pos h1]

lemma lab2_s3 (a r p : ℕ) (h0 : a < p) (h1 : p ≤ a + r + 1) : lab2 a r p = a + 4 * r + 3 - p := by
  rw [lab2, if_neg (by omega), if_neg (by omega), if_pos h1]

lemma lab2_s4 (a r p : ℕ) (h0 : a + r + 1 < p) (h1 : p ≤ a + 3 * r + 2) :
    lab2 a r p = p - a - r - 1 := by
  rw [lab2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h1]

lemma lab2_s5 (a r p : ℕ) (h0 : a + 3 * r + 2 < p) : lab2 a r p = a + 6 * r + 4 - p := by
  rw [lab2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma lab2_cases (a r p : ℕ) :
    (p = 0 ∧ lab2 a r p = 0) ∨
    (0 < p ∧ p ≤ a ∧ lab2 a r p = 4 * r + 2 + p) ∨
    (a < p ∧ p ≤ a + r + 1 ∧ lab2 a r p = a + 4 * r + 3 - p) ∨
    (a + r + 1 < p ∧ p ≤ a + 3 * r + 2 ∧ lab2 a r p = p - a - r - 1) ∨
    (a + 3 * r + 2 < p ∧ lab2 a r p = a + 6 * r + 4 - p) := by
  by_cases g0 : p = 0
  · left; exact ⟨g0, lab2_s1 a r p g0⟩
  by_cases g1 : p ≤ a
  · right; left; exact ⟨by omega, g1, lab2_s2 a r p (by omega) g1⟩
  by_cases g2 : p ≤ a + r + 1
  · iterate 2 right
    left
    exact ⟨by omega, g2, lab2_s3 a r p (by omega) g2⟩
  by_cases g3 : p ≤ a + 3 * r + 2
  · iterate 3 right
    left
    exact ⟨by omega, g3, lab2_s4 a r p (by omega) g3⟩
  iterate 4 right
  exact ⟨by omega, lab2_s5 a r p (by omega)⟩

lemma lab2_le (a r p : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * 0 + 4 * 0) :
    lab2 a r p ≤ a + 2 * (2 * r + 1) + 3 * 0 + 4 * 0 := by
  rcases lab2_cases a r p with h | h | h | h | h <;> omega

lemma lab2_inj (a r p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * 0 + 4 * 0)
    (hq : q ≤ a + 2 * (2 * r + 1) + 3 * 0 + 4 * 0) (e : lab2 a r p = lab2 a r q) : p = q := by
  rcases lab2_cases a r p with h1 | h1 | h1 | h1 | h1 <;>
  rcases lab2_cases a r q with h2 | h2 | h2 | h2 | h2 <;>
  omega

lemma lab2_cover (a r D : ℕ) (h1 : 1 ≤ D) (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * 0 + 4 * 0) :
    ∃ x y, SpiderRel a (2 * r + 1) 0 0 x y ∧ Nat.dist (lab2 a r x) (lab2 a r y) = D := by
  unfold SpiderRel Nat.dist
  have h0 := lab2_s1 a r 0 rfl
  by_cases hA : D ≤ r
  · have ey := lab2_s4 a r (a + r + 1 + D) (by omega) (by omega)
    exact ⟨0, a + r + 1 + D, by omega, by omega⟩
  by_cases hM : D ≤ 3 * r + 1
  · rcases Nat.even_or_odd' (D - r) with ⟨k, hk | hk⟩
    · let i := r - k
      let x := a + r + 2 + i
      let y := x + (2 * r + 1)
      have ex := lab2_s4 a r x (by omega) (by omega)
      have ey := lab2_s5 a r y (by omega)
      exact ⟨x, y, by omega, by omega⟩
    · let i := r - k
      let x := a + 1 + i
      let y := x + (2 * r + 1)
      have ex := lab2_s3 a r x (by omega) (by omega)
      have ey := lab2_s4 a r y (by omega) (by omega)
      exact ⟨x, y, by omega, by omega⟩
  by_cases hB : D ≤ 4 * r + 2
  · let y := a + 4 * r + 3 - D
    have ey := lab2_s3 a r y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩
  · let y := D - (4 * r + 2)
    have ey := lab2_s2 a r y (by omega) (by omega)
    exact ⟨0, y, by omega, by omega⟩

/- ### Base family A: `S(1^a, 2^(2r+1), 3^c, 4^d)` with `d + 1 = 2c` -/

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

theorem spider_positions (a b c d : ℕ) (hb : Odd b)
    (hd : d = 2 * c ∨ d = 2 * c + 2 ∨ d + 3 = 2 * c) :
    ∃ L : ℕ → ℕ, (∀ p ≤ a + 2 * b + 3 * c + 4 * d, L p ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∀ q ≤ a + 2 * b + 3 * c + 4 * d, L p = L q → p = q) ∧
      ∀ D, 1 ≤ D → D ≤ a + 2 * b + 3 * c + 4 * d →
        ∃ x y, SpiderRel a b c d x y ∧ Nat.dist (L x) (L y) = D := by
  obtain ⟨r, rfl⟩ := hb
  rcases hd with h1 | h2 | h3
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · have hd0 : d = 0 := by omega
      subst hd0
      exact ⟨lab2 a r, fun p hp => lab2_le a r p hp,
        fun p hp q hq e => lab2_inj a r p q hp hq e,
        fun D hD1 hD2 => lab2_cover a r D hD1 hD2⟩
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      exact extend_leg4 a (2 * r + 1) c d' (labA (a + 1) r c d')
        (fun q hq => labA_le (a + 1) r c d' q hq)
        (fun p hp q hq h => labA_inj (a + 1) r c d' p q hp hq h)
        (fun D hD1 hD2 => labA_cover (a + 1) r c d' D (by omega) hD1 hD2)
        (by have := labA_s2 (a + 1) r c d' (a + 1) (by omega) le_rfl; omega)
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact extend_leg4 a (2 * r + 1) c d' (labB (a + 1) r c d')
      (fun q hq => labB_le (a + 1) r c d' q hq)
      (fun p hp q hq h => labB_inj (a + 1) r c d' p q hp hq h)
      (fun D hD1 hD2 => labB_cover (a + 1) r c d' D (by omega) hD1 hD2)
      (by have := labB_s2 (a + 1) r c d' (a + 1) (by omega) le_rfl; omega)
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    exact extend_leg3 a (2 * r + 1) c' d (labA (a + 1) r c' d)
      (fun q hq => labA_le (a + 1) r c' d q hq)
      (fun p hp q hq h => labA_inj (a + 1) r c' d p q hp hq h)
      (fun D hD1 hD2 => labA_cover (a + 1) r c' d D (by omega) hD1 hD2)
      (by have := labA_s2 (a + 1) r c' d (a + 1) (by omega) le_rfl; omega)

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderGraceful4Band

open SimpleGraph OMA.SpiderGraceful4Band in
theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro V _ _ T _ hT hclass
  obtain ⟨a, b, c, d, φ, ⟨hb, hd⟩, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ SpiderRel a b c d (φ u) (φ v) ∨ SpiderRel a b c d (φ v) (φ u) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c + 4 * d := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ _ hinj hle hsurj
    omega
  intro m
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider_positions a b c d hb hd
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
