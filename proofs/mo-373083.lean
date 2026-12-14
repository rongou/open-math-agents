import OMAStatements.S_mo_373083
import Mathlib.Algebra.Polynomial.Coeff

namespace OMA.P_mo_373083

open OMA.S_mo_373083 Polynomial
open scoped BigOperators

/-! ### Section 1: Algebraic properties of `revPoly` -/

private lemma coeff_revPoly (r : ℕ) (p : Polynomial ℤ) (k : ℕ) :
    (revPoly r p).coeff k = if k ≤ r then p.coeff (r - k) else 0 := by
  unfold revPoly
  rw [finsetSum_coeff]
  by_cases hk : k ≤ r
  · rw [if_pos hk]
    rw [Finset.sum_eq_single k]
    · simp [coeff_X_pow]
    · intro b _ hbk
      simp [coeff_X_pow, Ne.symm hbk]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hbr : b < r + 1 := Finset.mem_range.mp hb
    have hne : b ≠ k := by omega
    simp [coeff_X_pow, Ne.symm hne]

private lemma revPoly_zero (r : ℕ) : revPoly r 0 = 0 := by
  ext k
  simp [coeff_revPoly]

private lemma revPoly_add (r : ℕ) (p q : Polynomial ℤ) :
    revPoly r (p + q) = revPoly r p + revPoly r q := by
  ext k
  by_cases hk : k ≤ r <;> simp [coeff_revPoly, hk]

private lemma revPoly_neg (r : ℕ) (p : Polynomial ℤ) :
    revPoly r (-p) = -revPoly r p := by
  ext k
  by_cases hk : k ≤ r <;> simp [coeff_revPoly, hk]

private lemma revPoly_sum {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → Polynomial ℤ) :
    revPoly r (∑ i ∈ s, f i) = ∑ i ∈ s, revPoly r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [revPoly_zero]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, revPoly_add, ih, Finset.sum_insert ha]

private lemma revPoly_revPoly (r : ℕ) (p : Polynomial ℤ)
    (hdeg : ∀ k, r < k → p.coeff k = 0) :
    revPoly r (revPoly r p) = p := by
  ext k
  by_cases hk : k ≤ r
  · rw [coeff_revPoly, if_pos hk, coeff_revPoly, if_pos (by omega)]
    have hsub : r - (r - k) = k := by omega
    rw [hsub]
  · rw [coeff_revPoly, if_neg hk]
    exact (hdeg k (by omega)).symm

private lemma coeff_revPoly_gt (r : ℕ) (p : Polynomial ℤ) (k : ℕ) (hk : r < k) :
    (revPoly r p).coeff k = 0 := by
  rw [coeff_revPoly, if_neg (by omega)]

private lemma coeff_mul_gt {r1 r2 : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ k, r1 < k → p.coeff k = 0) (hq : ∀ k, r2 < k → q.coeff k = 0)
    (k : ℕ) (hk : r1 + r2 < k) :
    (p * q).coeff k = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : r1 < x.1
  · rw [hp x.1 h1, zero_mul]
  · have h2 : r2 < x.2 := by omega
    rw [hq x.2 h2, mul_zero]

private lemma revPoly_mul (r1 r2 : ℕ) (p q : Polynomial ℤ)
    (hp : ∀ k, r1 < k → p.coeff k = 0) (hq : ∀ k, r2 < k → q.coeff k = 0) :
    revPoly (r1 + r2) (p * q) = revPoly r1 p * revPoly r2 q := by
  ext k
  by_cases hk : k ≤ r1 + r2
  · rw [coeff_revPoly, if_pos hk, coeff_mul, coeff_mul]
    set S1 := (Finset.antidiagonal (r1 + r2 - k)).filter (fun x : ℕ × ℕ => x.1 ≤ r1 ∧ x.2 ≤ r2)
    set S2 := (Finset.antidiagonal k).filter (fun y : ℕ × ℕ => y.1 ≤ r1 ∧ y.2 ≤ r2)
    have hL : ∑ x ∈ Finset.antidiagonal (r1 + r2 - k), p.coeff x.1 * q.coeff x.2 =
        ∑ x ∈ S1, p.coeff x.1 * q.coeff x.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (r1 + r2 - k))
        (fun x : ℕ × ℕ => x.1 ≤ r1 ∧ x.2 ≤ r2)]
      have hzero : ∑ x ∈ (Finset.antidiagonal (r1 + r2 - k)).filter
          (fun x : ℕ × ℕ => ¬ (x.1 ≤ r1 ∧ x.2 ≤ r2)), p.coeff x.1 * q.coeff x.2 = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_filter] at hx
        by_cases h1 : x.1 ≤ r1
        · have h2 : r2 < x.2 := by omega
          rw [hq x.2 h2, mul_zero]
        · rw [hp x.1 (by omega), zero_mul]
      rw [hzero, add_zero]
    have hR : ∑ y ∈ Finset.antidiagonal k, (revPoly r1 p).coeff y.1 * (revPoly r2 q).coeff y.2 =
        ∑ y ∈ S2, p.coeff (r1 - y.1) * q.coeff (r2 - y.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal k)
        (fun y : ℕ × ℕ => y.1 ≤ r1 ∧ y.2 ≤ r2)]
      have hzero : ∑ y ∈ (Finset.antidiagonal k).filter
          (fun y : ℕ × ℕ => ¬ (y.1 ≤ r1 ∧ y.2 ≤ r2)),
          (revPoly r1 p).coeff y.1 * (revPoly r2 q).coeff y.2 = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        rw [Finset.mem_filter] at hy
        by_cases h1 : y.1 ≤ r1
        · have h2 : ¬ y.2 ≤ r2 := by omega
          rw [coeff_revPoly r2 q y.2, if_neg h2, mul_zero]
        · rw [coeff_revPoly r1 p y.1, if_neg h1, zero_mul]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [coeff_revPoly r1 p y.1, if_pos hy.2.1, coeff_revPoly r2 q y.2, if_pos hy.2.2]
    rw [hL, hR]
    apply Finset.sum_nbij' (fun x => (r1 - x.1, r2 - x.2)) (fun y => (r1 - y.1, r2 - y.2))
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hy ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      ext <;> dsimp <;> omega
    · intro y hy
      rw [Finset.mem_filter] at hy
      ext <;> dsimp <;> omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      have h1 : r1 - (r1 - x.1) = x.1 := by omega
      have h2 : r2 - (r2 - x.2) = x.2 := by omega
      dsimp only
      rw [h1, h2]
  · rw [coeff_revPoly, if_neg hk]
    symm
    exact coeff_mul_gt (coeff_revPoly_gt r1 p) (coeff_revPoly_gt r2 q) k (by omega)

private lemma revPoly_one (r : ℕ) : revPoly r 1 = X ^ r := by
  ext k
  rw [coeff_revPoly, coeff_X_pow]
  by_cases hk : k ≤ r
  · rw [if_pos hk, coeff_one]
    by_cases heq : k = r
    · subst heq; simp
    · have hne : r - k ≠ 0 := by omega
      simp [hne, heq]
  · rw [if_neg hk, if_neg (by omega)]

private lemma coeff_X_sub_one_gt (k : ℕ) (hk : 1 < k) :
    (X - 1 : Polynomial ℤ).coeff k = 0 := by
  rw [coeff_sub, coeff_X, coeff_one, if_neg (by omega), if_neg (by omega), sub_self]

private lemma coeff_X_sub_one_pow_gt (r k : ℕ) (hk : r < k) :
    ((X - 1 : Polynomial ℤ) ^ r).coeff k = 0 := by
  induction r generalizing k with
  | zero =>
      rw [pow_zero, coeff_one, if_neg (by omega)]
  | succ m ih =>
      rw [pow_succ]
      exact coeff_mul_gt ih coeff_X_sub_one_gt k hk

private lemma revPoly_X_sub_one : revPoly 1 (X - 1) = -(X - 1) := by
  ext k
  simp only [coeff_revPoly, coeff_neg, coeff_sub, coeff_X, coeff_one]
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
      rw [if_neg (by omega)]
      simp

private lemma revPoly_X_sub_one_pow (r : ℕ) :
    revPoly r ((X - 1) ^ r) = C ((-1 : ℤ) ^ r) * (X - 1) ^ r := by
  induction r with
  | zero =>
      simp [revPoly_one]
  | succ m ih =>
      rw [pow_succ, revPoly_mul m 1 ((X - 1) ^ m) (X - 1)
        (coeff_X_sub_one_pow_gt m) coeff_X_sub_one_gt]
      rw [ih, revPoly_X_sub_one, pow_succ, map_mul, map_neg, map_one]
      ring

/-! ### Section 2: Incidence algebra & Stanley–Proudfoot KLS existence/uniqueness (Part 1) -/

private lemma rank_le_of_le {P : Type} [PartialOrder P] {ρ : P → ℕ}
    (hρ : IsGradedRank ρ) {x y : P} (h : x ≤ y) : ρ x ≤ ρ y := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hρ x y hlt)

private lemma incConv_eq_of_eq_on {P : Type} [Fintype P] [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (f1 f2 g1 g2 : P → P → Polynomial ℤ) (x y : P)
    (hf : ∀ z, x ≤ z → z ≤ y → f1 x z = f2 x z)
    (hg : ∀ z, x ≤ z → z ≤ y → g1 z y = g2 z y) :
    incConv f1 g1 x y = incConv f2 g2 x y := by
  unfold incConv
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.mem_filter] at hz
  rw [hf z hz.2.1 hz.2.2, hg z hz.2.1 hz.2.2]

private lemma barInv_conv {P : Type} [Fintype P] [PartialOrder P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {ρ : P → ℕ} (hρ : IsGradedRank ρ)
    (f g : P → P → Polynomial ℤ)
    (hf : ∀ a b, a ≤ b → ∀ k, ρ b - ρ a < k → (f a b).coeff k = 0)
    (hg : ∀ a b, a ≤ b → ∀ k, ρ b - ρ a < k → (g a b).coeff k = 0)
    (x y : P) :
    barInv ρ (incConv f g) x y = incConv (barInv ρ f) (barInv ρ g) x y := by
  unfold barInv incConv
  rw [revPoly_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.mem_filter] at hz
  have h1 : ρ x ≤ ρ z := rank_le_of_le hρ hz.2.1
  have h2 : ρ z ≤ ρ y := rank_le_of_le hρ hz.2.2
  have hsplit : ρ y - ρ x = (ρ z - ρ x) + (ρ y - ρ z) := by omega
  rw [hsplit]
  exact revPoly_mul (ρ z - ρ x) (ρ y - ρ z) (f x z) (g z y)
    (hf x z hz.2.1) (hg z y hz.2.2)

private lemma barInv_delta {P : Type} [PartialOrder P] [DecidableEq P]
    (ρ : P → ℕ) (x y : P) :
    barInv ρ incDelta x y = incDelta x y := by
  unfold barInv incDelta
  by_cases h : x = y
  · subst h
    simp [revPoly_one]
  · rw [if_neg h, revPoly_zero]

private lemma barInv_kernel_conv_kernel {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {ρ : P → ℕ} {κ : P → P → Polynomial ℤ}
    (hρ : IsGradedRank ρ) (hκ : IsPKernel ρ κ)
    (x y : P) (hxy : x ≤ y) :
    incConv (barInv ρ κ) κ x y = incDelta x y := by
  have h1 : barInv ρ (incConv κ (barInv ρ κ)) x y = barInv ρ incDelta x y :=
    congrArg (revPoly (ρ y - ρ x)) (hκ.2.2 x y hxy)
  rw [barInv_delta] at h1
  rw [barInv_conv hρ κ (barInv ρ κ) hκ.2.1
    (fun a b _ k hk => coeff_revPoly_gt (ρ b - ρ a) (κ a b) k hk) x y] at h1
  rw [← h1]
  apply incConv_eq_of_eq_on
  · intro _ _ _; rfl
  · intro z _ hzy
    unfold barInv
    exact (revPoly_revPoly (ρ y - ρ z) (κ z y) (hκ.2.1 z y hzy)).symm

private lemma kls_unique {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    {ρ : P → ℕ} {κ f1 f2 : P → P → Polynomial ℤ}
    (hρ : IsGradedRank ρ) (hκ1 : ∀ x, κ x x = 1)
    (hf1 : IsKLSPoly ρ κ f1) (hf2 : IsKLSPoly ρ κ f2) :
    f1 = f2 := by
  have hmain : ∀ r : ℕ, ∀ x y : P, ρ y - ρ x = r → f1 x y = f2 x y := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro x y hr
        by_cases hxy : x ≤ y
        · rcases eq_or_lt_of_le hxy with rfl | hlt
          · rw [hf1.2.1, hf2.2.1]
          · have hpos : 0 < r := by
              have := hρ x y hlt; omega
            have heq_sub : ∀ z, x < z → z ≤ y → f1 z y = f2 z y := by
              intro z hxz hzy
              have hlt1 := hρ x z hxz
              have hle2 := rank_le_of_le hρ hzy
              exact ih (ρ y - ρ z) (by omega) z y rfl
            have hbar1 := hf1.2.2.2 x y hxy
            have hbar2 := hf2.2.2.2 x y hxy
            have hdiff : barInv ρ f1 x y - f1 x y = barInv ρ f2 x y - f2 x y := by
              rw [hbar1, hbar2]
              unfold incConv
              have hmem : x ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y) := by
                simp [hxy]
              rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
              rw [hκ1 x, one_mul, one_mul, add_sub_cancel_left, add_sub_cancel_left]
              apply Finset.sum_congr rfl
              intro z hz
              rw [Finset.mem_erase, Finset.mem_filter] at hz
              have hxz : x < z := lt_of_le_of_ne hz.2.2.1 (Ne.symm hz.1)
              rw [heq_sub z hxz hz.2.2.2]
            ext k
            by_cases hk : 2 * k < r
            · have hcoeff := congrArg (fun q : Polynomial ℤ => q.coeff k) hdiff
              simp only [coeff_sub] at hcoeff
              unfold barInv at hcoeff
              rw [hr, coeff_revPoly, if_pos (by omega), coeff_revPoly, if_pos (by omega)] at hcoeff
              have h1z : (f1 x y).coeff (r - k) = 0 := hf1.2.2.1 x y hlt (r - k) (by omega)
              have h2z : (f2 x y).coeff (r - k) = 0 := hf2.2.2.1 x y hlt (r - k) (by omega)
              rw [h1z, h2z] at hcoeff
              omega
            · rw [hf1.2.2.1 x y hlt k (by omega), hf2.2.2.1 x y hlt k (by omega)]
        · rw [hf1.1 x y hxy, hf2.1 x y hxy]
  funext x y
  exact hmain (ρ y - ρ x) x y rfl

/-- Constructive existence of KLS polynomials by strong induction on the rank difference `r`. -/
private lemma kls_exists_upto {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (ρ : P → ℕ) (κ : P → P → Polynomial ℤ)
    (hρ : IsGradedRank ρ) (hκ : IsPKernel ρ κ) :
    ∀ R : ℕ, ∃ f : P → P → Polynomial ℤ,
      (∀ x y, ¬ x ≤ y → f x y = 0) ∧
      (∀ x, f x x = 1) ∧
      (∀ x y, x < y → ρ y - ρ x ≤ R → ∀ k, ¬ (2 * k < ρ y - ρ x) → (f x y).coeff k = 0) ∧
      (∀ x y, x ≤ y → ρ y - ρ x ≤ R → barInv ρ f x y = incConv κ f x y) := by
  intro R
  induction R with
  | zero =>
      refine ⟨fun x y => if x = y then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro x y hnot
        have hne : x ≠ y := fun h => hnot (h ▸ le_rfl)
        simp [hne]
      · intro x; simp
      · intro x y hlt hr
        have := hρ x y hlt
        omega
      · intro x y hxy hr
        have heq : x = y := by
          rcases eq_or_lt_of_le hxy with rfl | hlt
          · rfl
          · have := hρ x y hlt; omega
        subst heq
        unfold barInv incConv
        have hfilt : Finset.univ.filter (fun z : P => x ≤ z ∧ z ≤ x) = {x} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
        rw [hfilt, Finset.sum_singleton, hκ.1 x]
        simp [revPoly_one]
  | succ R ih =>
      rcases ih with ⟨f0, hf0_not, hf0_diag, hf0_deg, hf0_bar⟩
      -- Defect polynomial for rank difference `R + 1`
      let defect : P → P → Polynomial ℤ := fun x y =>
        ∑ z ∈ (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y)).erase x, κ x z * f0 z y
      let trunc : P → P → Polynomial ℤ := fun x y =>
        ∑ k ∈ Finset.range ((R + 2) / 2), C (-((defect x y).coeff k)) * X ^ k
      let f : P → P → Polynomial ℤ := fun x y =>
        if x ≤ y ∧ ρ y - ρ x = R + 1 then trunc x y else f0 x y
      have htrunc_coeff : ∀ x y k,
          (trunc x y).coeff k = if 2 * k < R + 1 then -((defect x y).coeff k) else 0 := by
        intro x y k
        dsimp only [trunc]
        rw [finsetSum_coeff]
        by_cases hk : 2 * k < R + 1
        · rw [if_pos hk]
          rw [Finset.sum_eq_single k]
          · simp [coeff_X_pow]
          · intro b _ hbk
            simp [coeff_X_pow, Ne.symm hbk]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [if_neg hk]
          apply Finset.sum_eq_zero
          intro b hb
          have hbr := Finset.mem_range.mp hb
          have hne : b ≠ k := by omega
          simp [coeff_X_pow, Ne.symm hne]
      have hf_eq_f0 : ∀ x y, ρ y - ρ x ≤ R → f x y = f0 x y := by
        intro x y hr
        dsimp only [f]
        rw [if_neg (by omega)]
      have hdeg_f0_le : ∀ a b, a ≤ b → ρ b - ρ a ≤ R → ∀ k, ρ b - ρ a < k → (f0 a b).coeff k = 0 := by
        intro a b hab hrb k hk
        rcases eq_or_lt_of_le hab with rfl | hlt
        · rw [hf0_diag a, coeff_one, if_neg (by omega)]
        · exact hf0_deg a b hlt hrb k (by omega)
      -- Anti-palindromicity of `defect x y` when `x ≤ y` and `ρ y - ρ x = R + 1`
      have hdefect_deg : ∀ x y, x ≤ y → ρ y - ρ x = R + 1 →
          ∀ k, R + 1 < k → (defect x y).coeff k = 0 := by
        intro x y _ hr k hk
        dsimp only [defect]
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro z hz
        rw [Finset.mem_erase, Finset.mem_filter] at hz
        have hxz : x < z := lt_of_le_of_ne hz.2.2.1 (Ne.symm hz.1)
        have hzy : z ≤ y := hz.2.2.2
        have hr1 := hρ x z hxz
        have hr2 := rank_le_of_le hρ hzy
        have hsplit : (ρ z - ρ x) + (ρ y - ρ z) = R + 1 := by omega
        exact coeff_mul_gt (hκ.2.1 x z hz.2.2.1)
          (hdeg_f0_le z y hzy (by omega)) k (by omega)
      have hdefect_anti : ∀ x y, x ≤ y → ρ y - ρ x = R + 1 →
          revPoly (R + 1) (defect x y) = -defect x y := by
        intro x y hxy hr
        dsimp only [defect]
        rw [revPoly_sum]
        have hstep1 : ∑ z ∈ (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y)).erase x,
            revPoly (R + 1) (κ x z * f0 z y) =
            ∑ z ∈ (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y)).erase x,
              ∑ w ∈ Finset.univ.filter (fun w => z ≤ w ∧ w ≤ y),
                barInv ρ κ x z * (κ z w * f0 w y) := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [Finset.mem_erase, Finset.mem_filter] at hz
          have hxz : x < z := lt_of_le_of_ne hz.2.2.1 (Ne.symm hz.1)
          have hzy : z ≤ y := hz.2.2.2
          have hr1 := hρ x z hxz
          have hr2 := rank_le_of_le hρ hzy
          have hsplit : R + 1 = (ρ z - ρ x) + (ρ y - ρ z) := by omega
          rw [hsplit, revPoly_mul (ρ z - ρ x) (ρ y - ρ z) (κ x z) (f0 z y)
            (hκ.2.1 x z hz.2.2.1) (hdeg_f0_le z y hzy (by omega))]
          have hbarz : revPoly (ρ y - ρ z) (f0 z y) = incConv κ f0 z y :=
            hf0_bar z y hzy (by omega)
          rw [hbarz]
          unfold barInv incConv
          rw [Finset.mul_sum]
        rw [hstep1]
        set S := (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y)).erase x
        have hswap : ∑ z ∈ S, ∑ w ∈ Finset.univ.filter (fun w => z ≤ w ∧ w ≤ y),
              barInv ρ κ x z * (κ z w * f0 w y) =
            ∑ w ∈ S, (∑ z ∈ (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ w)).erase x,
              barInv ρ κ x z * κ z w) * f0 w y := by
          have h1 : ∑ z ∈ S, ∑ w ∈ Finset.univ.filter (fun w => z ≤ w ∧ w ≤ y),
              barInv ρ κ x z * (κ z w * f0 w y) =
              ∑ z ∈ S, ∑ w ∈ S, if z ≤ w then barInv ρ κ x z * (κ z w * f0 w y) else 0 := by
            apply Finset.sum_congr rfl
            intro z hz
            rw [← Finset.sum_filter]
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext w
            simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
            rw [Finset.mem_erase, Finset.mem_filter] at hz
            constructor
            · rintro ⟨hzw, hwy⟩
              refine ⟨⟨?_, le_trans hz.2.2.1 hzw, hwy⟩, hzw⟩
              intro hwx
              exact hz.1 (le_antisymm (hwx ▸ hzw) hz.2.2.1)
            · rintro ⟨⟨_, _, hwy⟩, hzw⟩
              exact ⟨hzw, hwy⟩
          rw [h1, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w hw
          rw [Finset.sum_mul, ← Finset.sum_filter]
          apply Finset.sum_congr _ (fun z _ => (mul_assoc _ _ _).symm)
          ext z
          simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          rw [Finset.mem_erase, Finset.mem_filter] at hw
          constructor
          · rintro ⟨⟨hne, hxz, _⟩, hzw⟩
            exact ⟨hne, hxz, hzw⟩
          · rintro ⟨hne, hxz, hzw⟩
            exact ⟨⟨hne, hxz, le_trans hzw hw.2.2.2⟩, hzw⟩
        rw [hswap, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro w hw
        rw [Finset.mem_erase, Finset.mem_filter] at hw
        have hxw : x ≤ w := hw.2.2.1
        have hne : x ≠ w := Ne.symm hw.1
        have hinv := barInv_kernel_conv_kernel hρ hκ x w hxw
        unfold incConv incDelta at hinv
        rw [if_neg hne] at hinv
        have hmemx : x ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ w) := by simp [hxw]
        rw [← Finset.add_sum_erase _ _ hmemx] at hinv
        have hbarxx : barInv ρ κ x x = 1 := by
          unfold barInv
          rw [Nat.sub_self, hκ.1 x, revPoly_one, pow_zero]
        rw [hbarxx, one_mul] at hinv
        have hsum_eq : ∑ z ∈ (Finset.univ.filter (fun z => x ≤ z ∧ z ≤ w)).erase x,
            barInv ρ κ x z * κ z w = -κ x w := eq_neg_of_add_eq_zero_right hinv
        rw [hsum_eq, neg_mul]
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · intro x y hnot
        dsimp only [f]
        rw [if_neg (fun h => hnot h.1)]
        exact hf0_not x y hnot
      · intro x
        dsimp only [f]
        rw [if_neg (by simp)]
        exact hf0_diag x
      · intro x y hlt hr k hk
        by_cases htop : ρ y - ρ x = R + 1
        · dsimp only [f]
          rw [if_pos ⟨le_of_lt hlt, htop⟩, htrunc_coeff, if_neg (by omega)]
        · rw [hf_eq_f0 x y (by omega)]
          exact hf0_deg x y hlt (by omega) k hk
      · intro x y hxy hr
        by_cases htop : ρ y - ρ x = R + 1
        · have hfxy : f x y = trunc x y := by
            dsimp only [f]; rw [if_pos ⟨hxy, htop⟩]
          have hconv : incConv κ f x y = f x y + defect x y := by
            unfold incConv
            have hmemx : x ∈ Finset.univ.filter (fun z => x ≤ z ∧ z ≤ y) := by simp [hxy]
            rw [← Finset.add_sum_erase _ _ hmemx, hκ.1 x, one_mul]
            congr 1
            apply Finset.sum_congr rfl
            intro z hz
            rw [Finset.mem_erase, Finset.mem_filter] at hz
            have hxz : x < z := lt_of_le_of_ne hz.2.2.1 (Ne.symm hz.1)
            have hr1 := hρ x z hxz
            have hr2 := rank_le_of_le hρ hz.2.2.2
            rw [hf_eq_f0 z y (by omega)]
          rw [hconv]
          unfold barInv
          rw [htop, hfxy]
          have hanti := hdefect_anti x y hxy htop
          have hdeg := hdefect_deg x y hxy htop
          ext k
          rw [coeff_revPoly, coeff_add, htrunc_coeff]
          by_cases hkle : k ≤ R + 1
          · rw [if_pos hkle, htrunc_coeff]
            by_cases hlow : 2 * k < R + 1
            · rw [if_neg (by omega), if_pos hlow]; ring
            · by_cases hhi : 2 * (R + 1 - k) < R + 1
              · rw [if_pos hhi, if_neg hlow, zero_add]
                have hc := congrArg (fun q : Polynomial ℤ => q.coeff k) hanti
                rw [coeff_revPoly, if_pos hkle, coeff_neg] at hc
                omega
              · have hmid : R + 1 - k = k := by omega
                rw [if_neg hhi, if_neg hlow, zero_add]
                have hc := congrArg (fun q : Polynomial ℤ => q.coeff k) hanti
                rw [coeff_revPoly, if_pos hkle, hmid, coeff_neg] at hc
                omega
          · rw [if_neg hkle, htrunc_coeff, if_neg (by omega), zero_add]
            exact (hdeg k (by omega)).symm
        · unfold barInv
          rw [hf_eq_f0 x y (by omega)]
          have hconv : incConv κ f x y = incConv κ f0 x y := by
            apply incConv_eq_of_eq_on
            · intro _ _ _; rfl
            · intro z hxz hzy
              have hr1 := rank_le_of_le hρ hxz
              have hr2 := rank_le_of_le hρ hzy
              exact hf_eq_f0 z y (by omega)
          rw [hconv]
          exact hf0_bar x y hxy (by omega)

private lemma kls_exists_unique {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
    [DecidableRel ((· ≤ ·) : P → P → Prop)]
    (ρ : P → ℕ) (κ : P → P → Polynomial ℤ)
    (hρ : IsGradedRank ρ) (hκ : IsPKernel ρ κ) :
    ∃! f : P → P → Polynomial ℤ, IsKLSPoly ρ κ f := by
  let R : ℕ := Finset.univ.sup ρ
  obtain ⟨f, hf_not, hf_diag, hf_deg, hf_bar⟩ := kls_exists_upto ρ κ hρ hκ R
  have hleR : ∀ x y : P, ρ y - ρ x ≤ R := by
    intro x y
    have hy : ρ y ≤ R := Finset.le_sup (f := ρ) (Finset.mem_univ y)
    omega
  refine ⟨f, ⟨hf_not, hf_diag, fun x y hlt => hf_deg x y hlt (hleR x y),
              fun x y hxy => hf_bar x y hxy (hleR x y)⟩, ?_⟩
  intro g hg
  exact kls_unique hρ hκ.1 hg
    ⟨hf_not, hf_diag, fun x y hlt => hf_deg x y hlt (hleR x y),
     fun x y hxy => hf_bar x y hxy (hleR x y)⟩

/-! ### Section 3: Part 2 — Boolean lattice `B_n` -/

private lemma sum_powerset_pow_card {α : Type*} [DecidableEq α] (s : Finset α) (a : Polynomial ℤ) :
    ∑ t ∈ s.powerset, a ^ t.card = (a + 1) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union, ih, Finset.card_insert_of_notMem hx, pow_succ]
      · rw [Finset.sum_image]
        · have hcongr : ∑ t ∈ s.powerset, a ^ (insert x t).card =
              ∑ t ∈ s.powerset, a ^ t.card * a := by
            apply Finset.sum_congr rfl
            intro t ht
            have hnot : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
            rw [Finset.card_insert_of_notMem hnot, pow_succ]
          rw [hcongr, ← Finset.sum_mul, ih]
          ring
        · intro t1 ht1 t2 ht2 heq
          have h1 : x ∉ t1 := fun h => hx (Finset.mem_powerset.mp ht1 h)
          have h2 : x ∉ t2 := fun h => hx (Finset.mem_powerset.mp ht2 h)
          have := congrArg (fun u => u.erase x) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [Finset.mem_powerset] at hu1
        rw [Finset.mem_image] at hu2
        rcases hu2 with ⟨t, _, rfl⟩
        exact hx (hu1 (Finset.mem_insert_self x t))

private lemma boolean_interval_sum {n : ℕ} (s t : Finset (Fin n)) (hst : s ≤ t)
    (g : ℕ → Polynomial ℤ) :
    ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin n) => s ≤ u ∧ u ≤ t), g (u.card - s.card) =
      ∑ v ∈ (t \ s).powerset, g v.card := by
  apply Finset.sum_nbij' (fun u => u \ s) (fun v => s ∪ v)
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff hu.2.2 le_rfl
  · intro v hv
    rw [Finset.mem_powerset] at hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.subset_union_left, ?_⟩
    exact Finset.union_subset hst (le_trans hv Finset.sdiff_subset)
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.union_sdiff_of_subset hu.2.1
  · intro v hv
    rw [Finset.mem_powerset] at hv
    have hdisj : Disjoint s v := Disjoint.mono_right hv disjoint_sdiff_self_right
    exact Finset.union_sdiff_cancel_left hdisj
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.card_sdiff_of_subset hu.2.1]

private lemma boolean_lattice_kls (n : ℕ) :
    IsGradedRank (Finset.card : Finset (Fin n) → ℕ) ∧
    IsPKernel (Finset.card : Finset (Fin n) → ℕ)
      (eulerKernel (Finset.card : Finset (Fin n) → ℕ)) ∧
    IsKLSPoly (Finset.card : Finset (Fin n) → ℕ)
      (eulerKernel (Finset.card : Finset (Fin n) → ℕ))
      (fun s t => if s ≤ t then 1 else 0) := by
  refine ⟨fun s t hlt => Finset.card_lt_card hlt, ?_, ?_⟩
  · refine ⟨fun s => by simp [eulerKernel],
            fun s t _ k hk => coeff_X_sub_one_pow_gt (t.card - s.card) k hk, ?_⟩
    intro s t hst
    unfold incConv barInv eulerKernel incDelta
    have h1 : ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin n) => s ≤ u ∧ u ≤ t),
        (X - 1) ^ (u.card - s.card) * revPoly (t.card - u.card) ((X - 1) ^ (t.card - u.card)) =
        (X - 1) ^ (t.card - s.card) *
          ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin n) => s ≤ u ∧ u ≤ t),
            (-1 : Polynomial ℤ) ^ (t.card - u.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [revPoly_X_sub_one_pow]
      have hle1 : s.card ≤ u.card := Finset.card_le_card hu.2.1
      have hle2 : u.card ≤ t.card := Finset.card_le_card hu.2.2
      have hadd : (u.card - s.card) + (t.card - u.card) = t.card - s.card := by omega
      have hneg : C ((-1 : ℤ) ^ (t.card - u.card)) = (-1 : Polynomial ℤ) ^ (t.card - u.card) := by
        simp [map_pow]
      rw [hneg]
      calc (X - 1 : Polynomial ℤ) ^ (u.card - s.card) *
              ((-1 : Polynomial ℤ) ^ (t.card - u.card) * (X - 1 : Polynomial ℤ) ^ (t.card - u.card))
          = ((X - 1 : Polynomial ℤ) ^ (u.card - s.card) * (X - 1 : Polynomial ℤ) ^ (t.card - u.card)) *
              (-1 : Polynomial ℤ) ^ (t.card - u.card) := by ring
        _ = (X - 1 : Polynomial ℤ) ^ ((u.card - s.card) + (t.card - u.card)) *
              (-1 : Polynomial ℤ) ^ (t.card - u.card) := by rw [← pow_add]
        _ = (X - 1 : Polynomial ℤ) ^ (t.card - s.card) *
              (-1 : Polynomial ℤ) ^ (t.card - u.card) := by rw [hadd]
    rw [h1]
    have h2 : ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin n) => s ≤ u ∧ u ≤ t),
        (-1 : Polynomial ℤ) ^ (t.card - u.card) =
        ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin n) => s ≤ u ∧ u ≤ t),
          (-1 : Polynomial ℤ) ^ (u.card - s.card) * (-1 : Polynomial ℤ) ^ (t.card - s.card) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mem_filter] at hu
      have hle1 : s.card ≤ u.card := Finset.card_le_card hu.2.1
      have hle2 : u.card ≤ t.card := Finset.card_le_card hu.2.2
      have hadd : (u.card - s.card) + (t.card - u.card) = t.card - s.card := by omega
      rw [← hadd, pow_add, ← mul_assoc, ← pow_add]
      have heven : (-1 : Polynomial ℤ) ^ ((u.card - s.card) + (u.card - s.card)) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      rw [heven, one_mul]
    rw [h2, ← Finset.sum_mul, boolean_interval_sum s t hst (fun k => (-1 : Polynomial ℤ) ^ k),
        sum_powerset_pow_card]
    rw [neg_add_cancel, Finset.card_sdiff_of_subset hst]
    by_cases heq : s = t
    · subst heq; simp
    · rw [if_neg heq]
      have hpos : 0 < t.card - s.card := by
        have hlt : s.card < t.card := Finset.card_lt_card (lt_of_le_of_ne hst heq)
        omega
      rw [zero_pow (by omega), zero_mul, mul_zero]
  · refine ⟨fun s t hnot => by simp [hnot], fun s => by simp, ?_, ?_⟩
    · intro s t hlt k hk
      dsimp only
      rw [if_pos (le_of_lt hlt), coeff_one]
      have hpos : 0 < t.card - s.card := by
        have := Finset.card_lt_card hlt; omega
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    · intro s t hst
      unfold barInv incConv eulerKernel
      dsimp only
      rw [if_pos hst, revPoly_one]
      have hcongr : ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin n) => s ≤ u ∧ u ≤ t),
          (X - 1) ^ (u.card - s.card) * (if u ≤ t then (1 : Polynomial ℤ) else 0) =
          ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin n) => s ≤ u ∧ u ≤ t),
            (X - 1) ^ (u.card - s.card) := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [if_pos hu.2.2, mul_one]
      rw [hcongr, boolean_interval_sum s t hst (fun k => (X - 1 : Polynomial ℤ) ^ k),
          sum_powerset_pow_card, sub_add_cancel, Finset.card_sdiff_of_subset hst]

/-! ### Section 4: Part 3 — Face lattice of an `m`-gon (`m ≥ 3`) -/

private lemma poly_graded (m : ℕ) : IsGradedRank (@polyRank m) := by
  intro x y hlt
  have hle : polyLE x y := hlt.1
  have hne : x ≠ y := ne_of_lt hlt
  cases x <;> cases y <;> simp [polyLE, polyRank] at hle hne ⊢ <;> try exact absurd hle hne

private lemma poly_verts_of_edge {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    (Finset.univ.filter (fun z : PolygonFace m => PolygonFace.bot ≤ z ∧ z ≤ PolygonFace.edge j)) =
      {PolygonFace.bot, PolygonFace.vert j,
       PolygonFace.vert ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩,
       PolygonFace.edge j} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  change (polyLE .bot z ∧ polyLE z (.edge j)) ↔ _
  cases z with
  | bot => simp [polyLE]
  | vert i =>
      simp only [polyLE, true_and, reduceCtorEq, false_or, or_false, PolygonFace.vert.injEq]
      constructor
      · rintro (rfl | h)
        · left; rfl
        · right; exact Fin.ext h
      · rintro (rfl | h)
        · left; rfl
        · right; exact congrArg Fin.val h
  | edge e => simp [polyLE]
  | top => simp [polyLE]

private lemma poly_edges_of_vert {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (Finset.univ.filter (fun z : PolygonFace m => PolygonFace.vert i ≤ z ∧ z ≤ PolygonFace.top)) =
      {PolygonFace.vert i, PolygonFace.edge i,
       PolygonFace.edge ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩,
       PolygonFace.top} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  change (polyLE (.vert i) z ∧ polyLE z .top) ↔ _
  cases z with
  | bot => simp [polyLE]
  | vert v =>
      simp only [polyLE, and_true, reduceCtorEq, or_false, PolygonFace.vert.injEq]
      exact eq_comm
  | edge e =>
      simp only [polyLE, and_true, reduceCtorEq, false_or, or_false, PolygonFace.edge.injEq]
      constructor
      · rintro (rfl | h)
        · left; rfl
        · right
          apply Fin.ext
          dsimp only
          have hi : i.val < m := i.isLt
          have he : e.val < m := e.isLt
          by_cases hlast : e.val + 1 = m
          · rw [hlast, Nat.mod_self] at h
            rw [h, zero_add]
            have : m - 1 < m := by omega
            rw [Nat.mod_eq_of_lt this]; omega
          · have hlt : e.val + 1 < m := by omega
            rw [Nat.mod_eq_of_lt hlt] at h
            have hadd : i.val + m - 1 = e.val + m := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt he]
      · rintro (rfl | h)
        · left; rfl
        · right
          have hval : e.val = (i.val + m - 1) % m := congrArg Fin.val h
          have hi : i.val < m := i.isLt
          by_cases hi0 : i.val = 0
          · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
            rw [hval]
            have hsum : m - 1 + 1 = m := by omega
            rw [hsum, Nat.mod_self, hi0]
          · have hadd : i.val + m - 1 = (i.val - 1) + m := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
            rw [hval]
            have hsum : i.val - 1 + 1 = i.val := by omega
            rw [hsum, Nat.mod_eq_of_lt hi]
  | top => simp [polyLE]

private lemma poly_sum_all {m : ℕ} (g : PolygonFace m → Polynomial ℤ) :
    ∑ z : PolygonFace m, g z =
      g .bot + (∑ i : Fin m, g (.vert i)) + (∑ j : Fin m, g (.edge j)) + g .top := by
  let e : Unit ⊕ Fin m ⊕ Fin m ⊕ Unit ≃ PolygonFace m :=
    { toFun := fun
        | .inl () => .bot
        | .inr (.inl i) => .vert i
        | .inr (.inr (.inl j)) => .edge j
        | .inr (.inr (.inr ())) => .top
      invFun := fun
        | .bot => .inl ()
        | .vert i => .inr (.inl i)
        | .edge j => .inr (.inr (.inl j))
        | .top => .inr (.inr (.inr ()))
      left_inv := fun x => by rcases x with ⟨⟩ | i | j | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, e, Equiv.coe_fn_mk]
  ring

private lemma poly_interval_bot_top {m : ℕ} :
    Finset.univ.filter (fun z : PolygonFace m => PolygonFace.bot ≤ z ∧ z ≤ PolygonFace.top) =
      Finset.univ := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  change polyLE .bot z ∧ polyLE z .top
  cases z <;> simp [polyLE]

private lemma poly_interval_eq {m : ℕ} (x : PolygonFace m) :
    Finset.univ.filter (fun z : PolygonFace m => x ≤ z ∧ z ≤ x) = {x} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

private lemma poly_interval_rank1 {m : ℕ} {x y : PolygonFace m}
    (hxy : x ≤ y) (hr : polyRank y = polyRank x + 1) :
    Finset.univ.filter (fun z : PolygonFace m => x ≤ z ∧ z ≤ y) = {x, y} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h1lt
    · left; rfl
    · rcases eq_or_lt_of_le h2 with rfl | h2lt
      · right; rfl
      · exfalso
        have := poly_graded m x z h1lt
        have := poly_graded m z y h2lt
        omega
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, hxy⟩
    · exact ⟨hxy, le_rfl⟩

private lemma poly_pkernel (m : ℕ) (hm : 3 ≤ m) :
    IsPKernel (@polyRank m) (eulerKernel (@polyRank m)) := by
  refine ⟨fun x => by simp [eulerKernel],
          fun x y _ k hk => coeff_X_sub_one_pow_gt (polyRank y - polyRank x) k hk, ?_⟩
  intro x y hxy
  unfold incConv barInv eulerKernel incDelta
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rw [poly_interval_eq, Finset.sum_singleton, if_pos rfl]
    simp [revPoly_one]
  · rw [if_neg (ne_of_lt hlt)]
    cases x with
    | bot =>
        cases y with
        | bot => exact absurd rfl (ne_of_lt hlt)
        | vert i =>
            rw [poly_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
            simp [polyRank, revPoly_one, revPoly_X_sub_one]
        | edge j =>
            rw [poly_verts_of_edge hm j]
            have hjne : j ≠ ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
              intro h
              have hv := congrArg Fin.val h
              dsimp only at hv
              have hjlt := j.isLt
              by_cases hlast : j.val + 1 = m
              · rw [hlast, Nat.mod_self] at hv; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
            rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [hjne]),
                Finset.sum_insert (by simp), Finset.sum_singleton]
            simp only [polyRank, Nat.sub_self, Nat.sub_zero, pow_zero, pow_one,
              revPoly_one, revPoly_X_sub_one_pow]
            norm_num
            ring
        | top =>
            rw [poly_interval_bot_top, poly_sum_all]
            simp only [polyRank, Nat.sub_self, Nat.sub_zero, pow_zero, pow_one,
              revPoly_one, revPoly_X_sub_one_pow,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
            ring
    | vert i =>
        cases y with
        | bot => exact absurd hxy (by change ¬ polyLE (.vert i) .bot; simp [polyLE])
        | vert v =>
            have : i = v := hxy
            subst this; exact absurd rfl (ne_of_lt hlt)
        | edge j =>
            rw [poly_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
            simp [polyRank, revPoly_one, revPoly_X_sub_one]
        | top =>
            rw [poly_edges_of_vert hm i]
            have hine : i ≠ ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
              intro h
              have hv := congrArg Fin.val h
              dsimp only at hv
              have hilt := i.isLt
              by_cases hi0 : i.val = 0
              · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · have hadd : i.val + m - 1 = (i.val - 1) + m := by omega
                rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
            rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [hine]),
                Finset.sum_insert (by simp), Finset.sum_singleton]
            simp only [polyRank, Nat.sub_self, pow_zero,
              revPoly_one, revPoly_X_sub_one_pow]
            norm_num
            ring
    | edge j =>
        cases y with
        | bot => exact absurd hxy (by change ¬ polyLE (.edge j) .bot; simp [polyLE])
        | vert v => exact absurd hxy (by change ¬ polyLE (.edge j) (.vert v); simp [polyLE])
        | edge e =>
            have : j = e := hxy
            subst this; exact absurd rfl (ne_of_lt hlt)
        | top =>
            rw [poly_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
            simp [polyRank, revPoly_one, revPoly_X_sub_one]
    | top =>
        cases y with
        | top => exact absurd rfl (ne_of_lt hlt)
        | bot => exact absurd hxy (by change ¬ polyLE .top .bot; simp [polyLE])
        | vert v => exact absurd hxy (by change ¬ polyLE .top (.vert v); simp [polyLE])
        | edge e => exact absurd hxy (by change ¬ polyLE .top (.edge e); simp [polyLE])

private lemma revPoly_3_linear (c : ℤ) :
    revPoly 3 (1 + C c * X) = X ^ 3 + C c * X ^ 2 := by
  ext k
  simp only [coeff_revPoly, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  match k with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | k + 4 =>
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero, add_zero]

private lemma poly_kls_top (m : ℕ) (hm : 3 ≤ m)
    (f : PolygonFace m → PolygonFace m → Polynomial ℤ)
    (hf : IsKLSPoly (@polyRank m) (eulerKernel (@polyRank m)) f) :
    f .bot .top = 1 + C ((m : ℤ) - 3) * X := by
  let f0 : PolygonFace m → PolygonFace m → Polynomial ℤ := fun x y =>
    if x = .bot ∧ y = .top then 1 + C ((m : ℤ) - 3) * X
    else if x ≤ y then 1 else 0
  have hf0 : IsKLSPoly (@polyRank m) (eulerKernel (@polyRank m)) f0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hnot
      have hne : ¬ (x = .bot ∧ y = .top) := by
        rintro ⟨rfl, rfl⟩
        exact hnot (by change polyLE .bot .top; trivial)
      simp [f0, hne, hnot]
    · intro x
      have hne : ¬ (x = .bot ∧ x = .top) := by rintro ⟨h1, h2⟩; cases h1.symm.trans h2
      simp [f0, hne]
    · intro x y hlt k hk
      by_cases hbt : x = .bot ∧ y = .top
      · rcases hbt with ⟨rfl, rfl⟩
        dsimp only [f0]
        rw [if_pos ⟨rfl, rfl⟩]
        simp only [polyRank, Nat.sub_zero] at hk
        have hk2 : 2 ≤ k := by omega
        rw [coeff_add, coeff_one, coeff_C_mul, coeff_X, if_neg (by omega), if_neg (by omega)]
        ring
      · dsimp only [f0]
        rw [if_neg hbt, if_pos (le_of_lt hlt), coeff_one]
        have hpos : 0 < polyRank y - polyRank x := by
          have := poly_graded m x y hlt; omega
        have hk0 : k ≠ 0 := by omega
        simp [hk0]
    · intro x y hxy
      unfold barInv incConv eulerKernel
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · rw [poly_interval_eq, Finset.sum_singleton]
        have hne : ¬ (x = .bot ∧ x = .top) := by rintro ⟨h1, h2⟩; cases h1.symm.trans h2
        simp [f0, hne, revPoly_one]
      · cases x with
        | bot =>
            cases y with
            | bot => exact absurd rfl (ne_of_lt hlt)
            | vert i =>
                rw [poly_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
                have hle : PolygonFace.bot ≤ PolygonFace.vert i := hxy
                simp [f0, polyRank, hle, revPoly_one]
            | edge j =>
                rw [poly_verts_of_edge hm j]
                have hjne : j ≠ ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
                  intro h
                  have hv := congrArg Fin.val h
                  dsimp only at hv
                  have hjlt := j.isLt
                  by_cases hlast : j.val + 1 = m
                  · rw [hlast, Nat.mod_self] at hv; omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
                rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [hjne]),
                    Finset.sum_insert (by simp), Finset.sum_singleton]
                have h1 : PolygonFace.bot ≤ PolygonFace.edge j := hxy
                have h2 : PolygonFace.vert j ≤ PolygonFace.edge j := by
                  change polyLE (.vert j) (.edge j); simp [polyLE]
                have h3 : PolygonFace.vert ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ≤
                    PolygonFace.edge j := by
                  change polyLE _ (.edge j); simp [polyLE]
                simp only [f0, h1, h2, h3, le_rfl, polyRank, Nat.sub_self, Nat.sub_zero,
                  reduceCtorEq, and_false, ↓reduceIte, pow_zero, pow_one, revPoly_one]
                ring
            | top =>
                rw [poly_interval_bot_top, poly_sum_all]
                have hbt : PolygonFace.bot ≤ PolygonFace.top := hxy
                have hvt : ∀ i : Fin m, PolygonFace.vert i ≤ PolygonFace.top := fun _ => by
                  change polyLE _ .top; trivial
                have het : ∀ j : Fin m, PolygonFace.edge j ≤ PolygonFace.top := fun _ => by
                  change polyLE _ .top; trivial
                simp only [f0, hvt, het, le_rfl, polyRank, Nat.sub_self, Nat.sub_zero,
                  and_self, reduceCtorEq, false_and, ↓reduceIte, pow_zero, pow_one,
                  revPoly_3_linear, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one, one_mul]
                simp only [map_sub, map_natCast, map_ofNat]
                ring
        | vert i =>
            cases y with
            | bot => exact absurd hxy (by change ¬ polyLE (.vert i) .bot; simp [polyLE])
            | vert v =>
                have : i = v := hxy
                subst this; exact absurd rfl (ne_of_lt hlt)
            | edge j =>
                rw [poly_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
                simp [f0, polyRank, hxy, revPoly_one]
            | top =>
                rw [poly_edges_of_vert hm i]
                have hine : i ≠ ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
                  intro h
                  have hv := congrArg Fin.val h
                  dsimp only at hv
                  have hilt := i.isLt
                  by_cases hi0 : i.val = 0
                  · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
                  · have hadd : i.val + m - 1 = (i.val - 1) + m := by omega
                    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
                rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [hine]),
                    Finset.sum_insert (by simp), Finset.sum_singleton]
                have het : ∀ j : Fin m, PolygonFace.edge j ≤ PolygonFace.top := fun _ => by
                  change polyLE _ .top; trivial
                simp only [f0, hxy, het, le_rfl, polyRank, Nat.sub_self,
                  reduceCtorEq, false_and, ↓reduceIte, pow_zero, revPoly_one]
                ring
        | edge j =>
            cases y with
            | bot => exact absurd hxy (by change ¬ polyLE (.edge j) .bot; simp [polyLE])
            | vert v => exact absurd hxy (by change ¬ polyLE (.edge j) (.vert v); simp [polyLE])
            | edge e =>
                have : j = e := hxy
                subst this; exact absurd rfl (ne_of_lt hlt)
            | top =>
                rw [poly_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
                simp [f0, polyRank, hxy, revPoly_one]
        | top =>
            cases y with
            | top => exact absurd rfl (ne_of_lt hlt)
            | bot => exact absurd hxy (by change ¬ polyLE .top .bot; simp [polyLE])
            | vert v => exact absurd hxy (by change ¬ polyLE .top (.vert v); simp [polyLE])
            | edge e => exact absurd hxy (by change ¬ polyLE .top (.edge e); simp [polyLE])
  have heq := kls_unique (poly_graded m) (poly_pkernel m hm).1 hf hf0
  rw [heq]
  simp [f0]

/-! ### Section 5: Part 4 — Uniform matroid `U_{3, m}` (`m ≥ 3`) -/

private lemma u3_graded (m : ℕ) : IsGradedRank (@u3Rank m) := by
  intro x y hlt
  have hle : u3LE x y := hlt.1
  have hne : x ≠ y := ne_of_lt hlt
  cases x <;> cases y <;> simp [u3LE, u3Rank] at hle hne ⊢ <;> try exact absurd hle hne

private lemma card_pairs_lt (m : ℕ) :
    Fintype.card { p : Fin m × Fin m // p.1 < p.2 } = m.choose 2 := by
  have hbij : Fintype.card { p : Fin m × Fin m // p.1 < p.2 } =
      (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
      (fun _ => by simp)]
    apply Finset.card_nbij (fun p : Fin m × Fin m => ({p.1, p.2} : Finset (Fin m)))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      dsimp only at heq
      have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self p1.1 _
      have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (h1a.trans h2a.symm) (ne_of_lt hp1.2)
      · exact Prod.ext h1a h2b
      · exfalso
        have : p1.2 < p1.1 := h2a ▸ h1b ▸ hp2.2
        exact lt_asymm hp1.2 this
      · exact absurd (h1b.trans h2b.symm) (ne_of_lt hp1.2)
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_lines_containing {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (fun p : { p : Fin m × Fin m // p.1 < p.2 } =>
      i = p.val.1 ∨ i = p.val.2)).card = m - 1 := by
  have hbij : (Finset.univ.filter (fun p : { p : Fin m × Fin m // p.1 < p.2 } =>
      i = p.val.1 ∨ i = p.val.2)).card = (Finset.univ.erase i).card := by
    apply Finset.card_nbij (fun p => if i = p.val.1 then p.val.2 else p.val.1)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      simp only [Finset.mem_coe, Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      by_cases h1 : i = p.val.1
      · rw [if_pos h1]; exact ne_of_gt (h1 ▸ p.property)
      · rw [if_neg h1]
        have h2 : i = p.val.2 := hp.2.resolve_left h1
        exact ne_of_lt (h2 ▸ p.property)
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      dsimp only at heq
      apply Subtype.ext
      by_cases h1 : i = p1.val.1 <;> by_cases h2 : i = p2.val.1
      · rw [if_pos h1, if_pos h2] at heq
        exact Prod.ext (h1.symm.trans h2) heq
      · rw [if_pos h1, if_neg h2] at heq
        have h2' : i = p2.val.2 := hp2.2.resolve_left h2
        have : p2.val.1 < p1.val.2 := by
          have hp2' := p2.property
          have hp1' := p1.property
          rw [← h2'] at hp2'
          rw [← h1] at hp1'
          exact lt_trans hp2' hp1'
        exact absurd heq.symm (ne_of_lt this)
      · rw [if_neg h1, if_pos h2] at heq
        have h1' : i = p1.val.2 := hp1.2.resolve_left h1
        have : p1.val.1 < p2.val.2 := by
          have hp1' := p1.property
          have hp2' := p2.property
          rw [← h1'] at hp1'
          rw [← h2] at hp2'
          exact lt_trans hp1' hp2'
        exact absurd heq (ne_of_lt this)
      · rw [if_neg h1, if_neg h2] at heq
        have h1' : i = p1.val.2 := hp1.2.resolve_left h1
        have h2' : i = p2.val.2 := hp2.2.resolve_left h2
        exact Prod.ext heq (h1'.symm.trans h2')
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_erase] at hj
      rcases lt_or_gt_of_ne hj.1 with hlt | hgt
      · refine ⟨⟨(j, i), hlt⟩, ?_, ?_⟩
        · simp
        · simp [ne_of_gt hlt]
      · refine ⟨⟨(i, j), hgt⟩, ?_, ?_⟩
        · simp
        · simp
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma u3_sum_all {m : ℕ} (g : UniformMatroid3 m → Polynomial ℤ) :
    ∑ z : UniformMatroid3 m, g z =
      g .bot + (∑ i : Fin m, g (.atom i)) +
      (∑ p : { p : Fin m × Fin m // p.1 < p.2 }, g (.line p)) + g .top := by
  let e : Unit ⊕ Fin m ⊕ { p : Fin m × Fin m // p.1 < p.2 } ⊕ Unit ≃ UniformMatroid3 m :=
    { toFun := fun
        | .inl () => .bot
        | .inr (.inl i) => .atom i
        | .inr (.inr (.inl p)) => .line p
        | .inr (.inr (.inr ())) => .top
      invFun := fun
        | .bot => .inl ()
        | .atom i => .inr (.inl i)
        | .line p => .inr (.inr (.inl p))
        | .top => .inr (.inr (.inr ()))
      left_inv := fun x => by rcases x with ⟨⟩ | i | p | ⟨⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, e, Equiv.coe_fn_mk]
  ring

private lemma u3_interval_bot_top {m : ℕ} :
    Finset.univ.filter (fun z : UniformMatroid3 m =>
      UniformMatroid3.bot ≤ z ∧ z ≤ UniformMatroid3.top) = Finset.univ := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  change u3LE .bot z ∧ u3LE z .top
  cases z <;> simp [u3LE]

private lemma u3_interval_eq {m : ℕ} (x : UniformMatroid3 m) :
    Finset.univ.filter (fun z : UniformMatroid3 m => x ≤ z ∧ z ≤ x) = {x} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

private lemma u3_interval_rank1 {m : ℕ} {x y : UniformMatroid3 m}
    (hxy : x ≤ y) (hr : u3Rank y = u3Rank x + 1) :
    Finset.univ.filter (fun z : UniformMatroid3 m => x ≤ z ∧ z ≤ y) = {x, y} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h1lt
    · left; rfl
    · rcases eq_or_lt_of_le h2 with rfl | h2lt
      · right; rfl
      · exfalso
        have := u3_graded m x z h1lt
        have := u3_graded m z y h2lt
        omega
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, hxy⟩
    · exact ⟨hxy, le_rfl⟩

private lemma u3_atoms_of_line {m : ℕ} (p : { p : Fin m × Fin m // p.1 < p.2 }) :
    Finset.univ.filter (fun z : UniformMatroid3 m =>
      UniformMatroid3.bot ≤ z ∧ z ≤ UniformMatroid3.line p) =
      {UniformMatroid3.bot, UniformMatroid3.atom p.val.1,
       UniformMatroid3.atom p.val.2, UniformMatroid3.line p} := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  change (u3LE .bot z ∧ u3LE z (.line p)) ↔ _
  cases z <;> simp [u3LE]

private lemma u3_sum_atom_top {m : ℕ} (i : Fin m) (g : UniformMatroid3 m → Polynomial ℤ) :
    ∑ z ∈ Finset.univ.filter (fun z : UniformMatroid3 m =>
        UniformMatroid3.atom i ≤ z ∧ z ≤ UniformMatroid3.top), g z =
      g (.atom i) +
      (∑ p ∈ Finset.univ.filter (fun p : { p : Fin m × Fin m // p.1 < p.2 } =>
        i = p.val.1 ∨ i = p.val.2), g (.line p)) +
      g .top := by
  rw [Finset.sum_filter, u3_sum_all]
  have hbot : ¬ (UniformMatroid3.atom i ≤ (@UniformMatroid3.bot m) ∧
      (@UniformMatroid3.bot m) ≤ (@UniformMatroid3.top m)) := by
    rintro ⟨h, _⟩; exact h
  have htop : UniformMatroid3.atom i ≤ (@UniformMatroid3.top m) ∧
      (@UniformMatroid3.top m) ≤ (@UniformMatroid3.top m) := ⟨trivial, trivial⟩
  rw [if_neg hbot, if_pos htop, zero_add]
  have hatom : ∑ j : Fin m, (if UniformMatroid3.atom i ≤ UniformMatroid3.atom j ∧
      UniformMatroid3.atom j ≤ UniformMatroid3.top then g (.atom j) else 0) = g (.atom i) := by
    rw [Finset.sum_eq_single i]
    · simp [htop.1]
    · intro j _ hji
      have hnot : ¬ (UniformMatroid3.atom i ≤ UniformMatroid3.atom j ∧
          UniformMatroid3.atom j ≤ UniformMatroid3.top) := by
        rintro ⟨h, _⟩
        change i = j at h
        exact hji h.symm
      rw [if_neg hnot]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hline : ∑ p : { p : Fin m × Fin m // p.1 < p.2 },
      (if UniformMatroid3.atom i ≤ UniformMatroid3.line p ∧
          UniformMatroid3.line p ≤ UniformMatroid3.top then g (.line p) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : { p : Fin m × Fin m // p.1 < p.2 } =>
        i = p.val.1 ∨ i = p.val.2), g (.line p) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    have hiff : (UniformMatroid3.atom i ≤ UniformMatroid3.line p ∧
        UniformMatroid3.line p ≤ UniformMatroid3.top) ↔ (i = p.val.1 ∨ i = p.val.2) := by
      change (u3LE (.atom i) (.line p) ∧ u3LE (.line p) .top) ↔ _
      simp [u3LE]
    simp [hiff]
  rw [hatom, hline]

private lemma revPoly_2_quad (a b c : ℤ) :
    revPoly 2 (C a * X ^ 2 + C b * X + C c) = C c * X ^ 2 + C b * X + C a := by
  ext k
  simp only [coeff_revPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  match k with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | k + 3 =>
      rw [if_neg (by omega)]
      simp

private lemma revPoly_3_cubic (a b c d : ℤ) :
    revPoly 3 (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) =
      C d * X ^ 3 + C c * X ^ 2 + C b * X + C a := by
  ext k
  simp only [coeff_revPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  match k with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | k + 4 =>
      rw [if_neg (by omega)]
      simp

private lemma revPoly_u3_atom_top (m : ℕ) :
    revPoly 2 ((X - 1) * (X - C ((m : ℤ) - 2))) =
      C ((m : ℤ) - 2) * X ^ 2 + C (1 - (m : ℤ)) * X + C 1 := by
  have hexp : (X - 1) * (X - C ((m : ℤ) - 2)) =
      C 1 * X ^ 2 + C (1 - (m : ℤ)) * X + C ((m : ℤ) - 2) := by
    simp only [map_one, map_sub, map_natCast, map_ofNat, one_mul]
    ring
  rw [hexp, revPoly_2_quad]

private lemma revPoly_u3_bot_top (m : ℕ) :
    revPoly 3 (charKernelU3 m .bot .top) =
      C (-(((m.choose 2 : ℕ) : ℤ) - (m : ℤ) + 1)) * X ^ 3 +
      C ((m.choose 2 : ℕ) : ℤ) * X ^ 2 +
      C (-(m : ℤ)) * X + C 1 := by
  have hexp : charKernelU3 m .bot .top =
      C 1 * X ^ 3 + C (-(m : ℤ)) * X ^ 2 + C ((m.choose 2 : ℕ) : ℤ) * X +
        C (-(((m.choose 2 : ℕ) : ℤ) - (m : ℤ) + 1)) := by
    unfold charKernelU3
    simp only [map_one, map_neg, one_mul]
    ring
  rw [hexp, revPoly_3_cubic]

private lemma u3_pkernel (m : ℕ) (hm : 3 ≤ m) :
    IsPKernel (@u3Rank m) (charKernelU3 m) := by
  refine ⟨fun x => by cases x <;> rfl, ?_, ?_⟩
  · intro x y hxy k hk
    cases x <;> cases y <;> simp only [u3Rank, charKernelU3, Nat.sub_self, Nat.sub_zero] at hk ⊢
    · rw [coeff_one, if_neg (by omega)]
    · exact coeff_X_sub_one_gt k hk
    · exact coeff_X_sub_one_pow_gt 2 k hk
    · simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        if_neg (show k ≠ 3 by omega), if_neg (show k ≠ 2 by omega),
        if_neg (show 1 ≠ k by omega), if_neg (show k ≠ 0 by omega), mul_zero, add_zero, sub_zero]
    · simp
    · rw [coeff_one, if_neg (by omega)]
    · exact coeff_X_sub_one_gt k hk
    · have hexp : (X - 1) * (X - C ((m : ℤ) - 2)) =
          X ^ 2 - C ((m : ℤ) - 1) * X + C ((m : ℤ) - 2) := by
        simp only [map_sub, map_one, map_natCast, map_ofNat]; ring
      rw [hexp]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        if_neg (show k ≠ 2 by omega), if_neg (show 1 ≠ k by omega),
        if_neg (show k ≠ 0 by omega), mul_zero, sub_zero, add_zero]
    · simp
    · simp
    · rw [coeff_one, if_neg (by omega)]
    · exact coeff_X_sub_one_gt k hk
    · simp
    · simp
    · simp
    · rw [coeff_one, if_neg (by omega)]
  · intro x y hxy
    unfold incConv barInv incDelta
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · rw [u3_interval_eq, Finset.sum_singleton, if_pos rfl]
      cases x <;> simp [charKernelU3, revPoly_one]
    · rw [if_neg (ne_of_lt hlt)]
      cases x with
      | bot =>
          cases y with
          | bot => exact absurd rfl (ne_of_lt hlt)
          | atom i =>
              rw [u3_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
              simp [u3Rank, charKernelU3, revPoly_one, revPoly_X_sub_one]
          | line p =>
              rw [u3_atoms_of_line p]
              have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
              rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [hpne]),
                  Finset.sum_insert (by simp), Finset.sum_singleton]
              simp only [u3Rank, charKernelU3, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
                revPoly_one, revPoly_X_sub_one, revPoly_X_sub_one_pow]
              simp only [map_pow, map_neg, map_one]
              ring
          | top =>
              rw [u3_interval_bot_top, u3_sum_all]
              simp only [u3Rank, Nat.sub_self, Nat.sub_zero, Nat.reduceSub]
              rw [revPoly_u3_bot_top]
              simp only [charKernelU3, revPoly_one, revPoly_X_sub_one, revPoly_u3_atom_top,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_pairs_lt,
                nsmul_eq_mul, one_mul]
              simp only [map_add, map_sub, map_neg, map_one, map_natCast, map_ofNat]
              have hch : (2 : Polynomial ℤ) * ((m.choose 2 : ℕ) : Polynomial ℤ) =
                  (m : Polynomial ℤ) * ((m : Polynomial ℤ) - 1) := by
                have hnat : 2 * m.choose 2 = m * (m - 1) := by
                  rw [Nat.choose_two_right]
                  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
                have h1 : ((2 * m.choose 2 : ℕ) : Polynomial ℤ) =
                    ((m * (m - 1) : ℕ) : Polynomial ℤ) := by
                  rw [hnat]
                have hm1 : ((m - 1 : ℕ) : Polynomial ℤ) = (m : Polynomial ℤ) - 1 := by
                  have ha : (m - 1) + 1 = m := by omega
                  have hb : (((m - 1) + 1 : ℕ) : Polynomial ℤ) = (m : Polynomial ℤ) := by rw [ha]
                  push_cast at hb
                  exact eq_sub_of_add_eq hb
                push_cast at h1
                rw [hm1] at h1
                exact h1
              trans ((X - 2 * X ^ 2 + X ^ 3) *
                ((m : Polynomial ℤ) * ((m : Polynomial ℤ) - 1) -
                  2 * ((m.choose 2 : ℕ) : Polynomial ℤ)))
              · ring
              · rw [hch, sub_self, mul_zero]
      | atom i =>
          cases y with
          | bot => exact absurd hxy (by change ¬ u3LE (.atom i) .bot; simp [u3LE])
          | atom j =>
              have : i = j := hxy
              subst this; exact absurd rfl (ne_of_lt hlt)
          | line p =>
              rw [u3_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
              simp [u3Rank, charKernelU3, revPoly_one, revPoly_X_sub_one]
          | top =>
              rw [u3_sum_atom_top i]
              simp only [u3Rank, charKernelU3, Nat.sub_self, Nat.reduceSub,
                revPoly_one, revPoly_X_sub_one, revPoly_u3_atom_top,
                Finset.sum_const, card_lines_containing i, nsmul_eq_mul, one_mul]
              have hm1 : ((m - 1 : ℕ) : Polynomial ℤ) = (m : Polynomial ℤ) - 1 := by
                have h1 : (m - 1) + 1 = m := by omega
                have h2 : (((m - 1) + 1 : ℕ) : Polynomial ℤ) = (m : Polynomial ℤ) := by rw [h1]
                push_cast at h2
                exact eq_sub_of_add_eq h2
              rw [hm1]
              simp only [map_sub, map_one, map_natCast, map_ofNat]
              ring
      | line p =>
          cases y with
          | bot => exact absurd hxy (by change ¬ u3LE (.line p) .bot; simp [u3LE])
          | atom j => exact absurd hxy (by change ¬ u3LE (.line p) (.atom j); simp [u3LE])
          | line q =>
              have : p = q := hxy
              subst this; exact absurd rfl (ne_of_lt hlt)
          | top =>
              rw [u3_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
              simp [u3Rank, charKernelU3, revPoly_one, revPoly_X_sub_one]
      | top =>
          cases y with
          | top => exact absurd rfl (ne_of_lt hlt)
          | bot => exact absurd hxy (by change ¬ u3LE .top .bot; simp [u3LE])
          | atom j => exact absurd hxy (by change ¬ u3LE .top (.atom j); simp [u3LE])
          | line q => exact absurd hxy (by change ¬ u3LE .top (.line q); simp [u3LE])

private lemma u3_coeff_identity (m : ℕ) (hm : 3 ≤ m) :
    (((m * (m - 3)) / 2 : ℕ) : ℤ) = ((m.choose 2 : ℕ) : ℤ) - (m : ℤ) := by
  have hchoose : m.choose 2 = m * (m - 1) / 2 := Nat.choose_two_right m
  have h1 : m * (m - 1) = m * (m - 3) + 2 * m := by
    have : m - 1 = (m - 3) + 2 := by omega
    rw [this, Nat.mul_add]
    ring
  have hdiv : m * (m - 1) / 2 = m * (m - 3) / 2 + m := by
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  rw [hchoose, hdiv]
  push_cast
  ring

private lemma u3_kls_top (m : ℕ) (hm : 3 ≤ m)
    (f : UniformMatroid3 m → UniformMatroid3 m → Polynomial ℤ)
    (hf : IsKLSPoly (@u3Rank m) (charKernelU3 m) f) :
    f .bot .top = 1 + C (((m * (m - 3)) / 2 : ℕ) : ℤ) * X := by
  let c : ℤ := (((m * (m - 3)) / 2 : ℕ) : ℤ)
  let f0 : UniformMatroid3 m → UniformMatroid3 m → Polynomial ℤ := fun x y =>
    if x = .bot ∧ y = .top then 1 + C c * X
    else if x ≤ y then 1 else 0
  have hf0 : IsKLSPoly (@u3Rank m) (charKernelU3 m) f0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hnot
      have hne : ¬ (x = .bot ∧ y = .top) := by
        rintro ⟨rfl, rfl⟩
        exact hnot (by change u3LE .bot .top; trivial)
      simp [f0, hne, hnot]
    · intro x
      have hne : ¬ (x = .bot ∧ x = .top) := by rintro ⟨h1, h2⟩; cases h1.symm.trans h2
      simp [f0, hne]
    · intro x y hlt k hk
      by_cases hbt : x = .bot ∧ y = .top
      · rcases hbt with ⟨rfl, rfl⟩
        dsimp only [f0]
        rw [if_pos ⟨rfl, rfl⟩]
        simp only [u3Rank, Nat.sub_zero] at hk
        rw [coeff_add, coeff_one, coeff_C_mul, coeff_X, if_neg (by omega), if_neg (by omega)]
        ring
      · dsimp only [f0]
        rw [if_neg hbt, if_pos (le_of_lt hlt), coeff_one]
        have hpos : 0 < u3Rank y - u3Rank x := by
          have := u3_graded m x y hlt; omega
        have hk0 : k ≠ 0 := by omega
        simp [hk0]
    · intro x y hxy
      unfold barInv incConv
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · rw [u3_interval_eq, Finset.sum_singleton]
        have hne : ¬ (x = .bot ∧ x = .top) := by rintro ⟨h1, h2⟩; cases h1.symm.trans h2
        cases x <;> simp [f0, charKernelU3, revPoly_one]
      · cases x with
        | bot =>
            cases y with
            | bot => exact absurd rfl (ne_of_lt hlt)
            | atom i =>
                rw [u3_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
                simp [f0, u3Rank, charKernelU3, hxy, revPoly_one]
            | line p =>
                rw [u3_atoms_of_line p]
                have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
                rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp [hpne]),
                    Finset.sum_insert (by simp), Finset.sum_singleton]
                have h1 : UniformMatroid3.atom p.val.1 ≤ UniformMatroid3.line p := by
                  change u3LE _ _; simp [u3LE]
                have h2 : UniformMatroid3.atom p.val.2 ≤ UniformMatroid3.line p := by
                  change u3LE _ _; simp [u3LE]
                simp only [f0, hxy, h1, h2, le_rfl, u3Rank, charKernelU3, Nat.sub_zero,
                  reduceCtorEq, and_false, ↓reduceIte, revPoly_one, mul_one]
                ring
            | top =>
                rw [u3_interval_bot_top, u3_sum_all]
                have hat : ∀ i : Fin m, UniformMatroid3.atom i ≤ UniformMatroid3.top := fun _ => by
                  change u3LE _ .top; trivial
                have hlt' : ∀ p : { p : Fin m × Fin m // p.1 < p.2 },
                    UniformMatroid3.line p ≤ UniformMatroid3.top := fun _ => by
                  change u3LE _ .top; trivial
                simp only [f0, hat, hlt', le_rfl, u3Rank, charKernelU3, Nat.sub_zero,
                  and_self, reduceCtorEq, false_and, ↓reduceIte, revPoly_3_linear,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_pairs_lt,
                  nsmul_eq_mul, one_mul, mul_one]
                have hc : C c = C ((m.choose 2 : ℕ) : ℤ) - C (m : ℤ) := by
                  dsimp only [c]
                  rw [u3_coeff_identity m hm, map_sub]
                rw [hc]
                simp only [map_add, map_sub, map_one, map_natCast]
                ring
        | atom i =>
            cases y with
            | bot => exact absurd hxy (by change ¬ u3LE (.atom i) .bot; simp [u3LE])
            | atom j =>
                have : i = j := hxy
                subst this; exact absurd rfl (ne_of_lt hlt)
            | line p =>
                rw [u3_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
                simp [f0, u3Rank, charKernelU3, hxy, revPoly_one]
            | top =>
                rw [u3_sum_atom_top i]
                have hlt' : ∀ p : { p : Fin m × Fin m // p.1 < p.2 },
                    UniformMatroid3.line p ≤ UniformMatroid3.top := fun _ => by
                  change u3LE _ .top; trivial
                simp only [f0, hxy, hlt', le_rfl, u3Rank, charKernelU3,
                  reduceCtorEq, false_and, ↓reduceIte, revPoly_one,
                  Finset.sum_const, card_lines_containing i, nsmul_eq_mul, one_mul]
                have hm1 : ((m - 1 : ℕ) : Polynomial ℤ) = (m : Polynomial ℤ) - 1 := by
                  have h1 : (m - 1) + 1 = m := by omega
                  have h2 : (((m - 1) + 1 : ℕ) : Polynomial ℤ) = (m : Polynomial ℤ) := by rw [h1]
                  push_cast at h2
                  exact eq_sub_of_add_eq h2
                rw [hm1]
                simp only [map_sub, map_natCast, map_ofNat]
                ring
        | line p =>
            cases y with
            | bot => exact absurd hxy (by change ¬ u3LE (.line p) .bot; simp [u3LE])
            | atom j => exact absurd hxy (by change ¬ u3LE (.line p) (.atom j); simp [u3LE])
            | line q =>
                have : p = q := hxy
                subst this; exact absurd rfl (ne_of_lt hlt)
            | top =>
                rw [u3_interval_rank1 hxy (by rfl), Finset.sum_pair (ne_of_lt hlt)]
                simp [f0, u3Rank, charKernelU3, hxy, revPoly_one]
        | top =>
            cases y with
            | top => exact absurd rfl (ne_of_lt hlt)
            | bot => exact absurd hxy (by change ¬ u3LE .top .bot; simp [u3LE])
            | atom j => exact absurd hxy (by change ¬ u3LE .top (.atom j); simp [u3LE])
            | line q => exact absurd hxy (by change ¬ u3LE .top (.line q); simp [u3LE])
  have heq := kls_unique (u3_graded m) (u3_pkernel m hm).1 hf hf0
  rw [heq]
  simp [f0, c]

/-! ### Section 6: Final assembly of `main` -/

theorem main :
    (∀ (P : Type) [Fintype P] [PartialOrder P] [DecidableEq P]
       [DecidableRel ((· ≤ ·) : P → P → Prop)]
       (ρ : P → ℕ) (κ : P → P → Polynomial ℤ),
       IsGradedRank ρ → IsPKernel ρ κ →
       ∃! f : P → P → Polynomial ℤ, IsKLSPoly ρ κ f) ∧
    (∀ n : ℕ,
       IsGradedRank (Finset.card : Finset (Fin n) → ℕ) ∧
       IsPKernel (Finset.card : Finset (Fin n) → ℕ)
         (eulerKernel (Finset.card : Finset (Fin n) → ℕ)) ∧
       IsKLSPoly (Finset.card : Finset (Fin n) → ℕ)
         (eulerKernel (Finset.card : Finset (Fin n) → ℕ))
         (fun s t => if s ≤ t then 1 else 0)) ∧
    (∀ m : ℕ, 3 ≤ m →
       IsGradedRank (@polyRank m) ∧
       IsPKernel (@polyRank m) (eulerKernel (@polyRank m)) ∧
       ∀ f : PolygonFace m → PolygonFace m → Polynomial ℤ,
         IsKLSPoly (@polyRank m) (eulerKernel (@polyRank m)) f →
         f .bot .top = 1 + C ((m : ℤ) - 3) * X) ∧
    (∀ m : ℕ, 3 ≤ m →
       IsGradedRank (@u3Rank m) ∧
       IsPKernel (@u3Rank m) (charKernelU3 m) ∧
       ∀ f : UniformMatroid3 m → UniformMatroid3 m → Polynomial ℤ,
         IsKLSPoly (@u3Rank m) (charKernelU3 m) f →
         f .bot .top = 1 + C (((m * (m - 3)) / 2 : ℕ) : ℤ) * X) :=
  ⟨fun _ _ _ _ _ ρ κ hρ hκ => kls_exists_unique ρ κ hρ hκ,
   boolean_lattice_kls,
   fun m hm => ⟨poly_graded m, poly_pkernel m hm, poly_kls_top m hm⟩,
   fun m hm => ⟨u3_graded m, u3_pkernel m hm, u3_kls_top m hm⟩⟩

end OMA.P_mo_373083

theorem OMA.solution : type_of% @OMA.S_mo_373083.main :=
  OMA.P_mo_373083.main
