import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1
import Mathlib

/-!
# Finiteness of exponents for a bounded product

The factors `p / (p + 1)` form a well-ordered set of nonnegative rationals.
Products of bounded length inherit this property, and the balance gives a
strictly decreasing value of the product as the exponent increases.
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1.H3 := by
  intro C D B hC hD
  let factor (p : ℕ) : ℚ≥0 := (p : ℚ≥0) / ((p : ℚ≥0) + 1)
  let factors : Set ℚ≥0 := insert 1 (Set.range factor)
  have hfactor : Monotone factor := by
    intro p q hpq
    dsimp [factor]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [mul_add, mul_one]
    rw [mul_comm (p : ℚ≥0) (q : ℚ≥0)]
    exact add_le_add_right (Nat.cast_le.mpr hpq) _
  have hfactors : factors.IsPWO := by
    simpa [factors] using
      ((Set.IsPWO.of_linearOrder (Set.univ : Set ℕ)).image_of_monotone hfactor).insert 1
  have hpow : ∀ n : ℕ, (factors ^ n).IsPWO := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      exact Set.isPWO_singleton 1
    | succ n ih =>
      rw [pow_succ, ← Set.image_mul_prod]
      exact (ih.prod hfactors).image_of_monotone (monotone_fst.mul' monotone_snd)
  have hprod {P : Finset ℕ} (hP : P.card ≤ B) :
      (∏ p ∈ P, factor p) ∈ factors ^ B := by
    apply Set.pow_subset_pow_right (by simp [factors]) hP
    simpa only [Finset.prod_const] using
      Set.finsetProd_mem_finsetProd P (fun _ => factors) factor
        (fun p _ => Set.mem_insert_of_mem _ (Set.mem_range_self p))
  let ratio (a : ℕ) : ℚ≥0 :=
    (C : ℚ≥0) * ((2 : ℚ≥0) ^ a + 1) / ((2 : ℚ≥0) ^ a * D)
  have hratio : StrictAnti ratio := by
    have hreform (a : ℕ) : ratio a = (C : ℚ≥0) * (1 + 1 / (2 : ℚ≥0) ^ a) / D := by
      dsimp [ratio]
      rw [← div_div, mul_div_assoc, add_div, div_self (by positivity)]
    intro a b hab
    have hab' : (2 : ℚ≥0) ^ a < (2 : ℚ≥0) ^ b :=
      pow_lt_pow_right₀ (by norm_num) hab
    simp only [hreform]
    gcongr
  let exponents : Set ℕ := {a | ∃ P : Finset ℕ, (∀ p ∈ P, 0 < p) ∧ P.card ≤ B ∧
    C * (2 ^ a + 1) * (∏ p ∈ P, (p + 1)) = 2 ^ a * D * ∏ p ∈ P, p}
  change exponents.Finite
  have hmem : Set.MapsTo ratio exponents (factors ^ B) := by
    rintro a ⟨P, _, hcard, hbalance⟩
    have hdenom : 0 < ∏ p ∈ P, ((p : ℚ≥0) + 1) :=
      Finset.prod_pos fun _ _ => by positivity
    have hbalance' :
        (C : ℚ≥0) * (2 ^ a + 1) * (∏ p ∈ P, ((p : ℚ≥0) + 1)) =
          (2 : ℚ≥0) ^ a * D * ∏ p ∈ P, (p : ℚ≥0) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_prod]
        using congrArg (fun n : ℕ => (n : ℚ≥0)) hbalance
    have heq : ratio a = ∏ p ∈ P, factor p := by
      dsimp [ratio, factor]
      rw [Finset.prod_div_distrib, div_eq_div_iff (by positivity) (ne_of_gt hdenom)]
      exact hbalance'.trans (mul_comm _ _)
    rw [heq]
    exact hprod hcard
  rcases exponents.eq_empty_or_nonempty with hempty | hnonempty
  · rw [hempty]
    exact Set.finite_empty
  · obtain ⟨a, ha⟩ :=
      ((hpow B).mono hmem.image_subset).exists_minimalFor ratio exponents hnonempty
    exact (Set.finite_Iic a).subset fun _ hb => hratio.le_iff_ge.mp (ha.le hb)
