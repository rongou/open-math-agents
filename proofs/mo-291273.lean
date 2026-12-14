import OMAStatements.S_mo_291273
import Mathlib

open scoped BigOperators Matrix in
open OMA.S_mo_291273 in
theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro ι _ _ P π hP hrow hπ hsum hstat K
  -- one-step contraction
  have step : ∀ f : ι → ℝ, energy π (P *ᵥ f) ≤ energy π f := by
    intro f
    unfold energy
    have h1 : ∀ i, (P *ᵥ f) i ^ 2 ≤ ∑ j, P i j * f j ^ 2 := by
      intro i
      set m := (P *ᵥ f) i with hm
      have hm' : ∑ j, P i j * f j = m := rfl
      have h0 : 0 ≤ ∑ j, P i j * (f j - m) ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (sq_nonneg _)
      have e : ∑ j, P i j * (f j - m) ^ 2
          = ∑ j, P i j * f j ^ 2 - 2 * m * ∑ j, P i j * f j + m ^ 2 * ∑ j, P i j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e, hm', hrow i] at h0
      nlinarith
    calc ∑ i, π i * (P *ᵥ f) i ^ 2 ≤ ∑ i, π i * ∑ j, P i j * f j ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hπ i).le
      _ = ∑ j, (∑ i, π i * P i j) * f j ^ 2 := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ j, π j * f j ^ 2 := by simp_rw [hstat]
  have contr : ∀ (k : ℕ) (f : ι → ℝ), energy π ((P ^ k) *ᵥ f) ≤ energy π f := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (step _).trans (ih f)
  have enn : ∀ f : ι → ℝ, 0 ≤ energy π f := fun f =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ i).le (sq_nonneg _)
  have hb : ∀ k, ∀ a ∈ rayleighValues P π k, a ≤ 1 := by
    rintro k a (rfl | ⟨f, -, h1, rfl⟩)
    · exact zero_le_one
    · exact h1 ▸ contr k f
  have hs1 : ∀ k, sSup (rayleighValues P π k) ≤ 1 := fun k =>
    csSup_le ⟨0, Or.inl rfl⟩ (hb k)
  have hs0 : ∀ k, 0 ≤ sSup (rayleighValues P π k) := fun k =>
    le_csSup ⟨1, hb k⟩ (Or.inl rfl)
  have g0 : ∀ k, 0 ≤ gapRatio P π k := fun k =>
    div_nonneg (sub_nonneg.2 (hs1 _)) (by positivity)
  have g1 : ∀ k, gapRatio P π k ≤ 1 / ((k : ℝ) + 1) := fun k =>
    div_le_div_of_nonneg_right (by linarith [hs0 (k + 1)]) (by positivity)
  have g1' : ∀ k, gapRatio P π k ≤ 1 := fun k =>
    (g1 k).trans (by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
  have bddR : BddAbove (Set.range (gapRatio P π)) := ⟨1, by rintro _ ⟨k, rfl⟩; exact g1' k⟩
  have bddT : BddAbove {a | a = 0 ∨ ∃ k < K, a = gapRatio P π k} :=
    ⟨1, by
      rintro a (rfl | ⟨k, -, rfl⟩)
      · exact zero_le_one
      · exact g1' k⟩
  have t0 : 0 ≤ truncatedGap P π K := le_csSup bddT (Or.inl rfl)
  constructor
  · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro a (rfl | ⟨k, -, rfl⟩)
    · exact (g0 0).trans (le_csSup bddR ⟨0, rfl⟩)
    · exact le_csSup bddR ⟨k, rfl⟩
  · refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < K
    · have : gapRatio P π k ≤ truncatedGap P π K := le_csSup bddT (Or.inr ⟨k, hk, rfl⟩)
      have : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
      linarith
    · have hKk : (K : ℝ) ≤ k := by exact_mod_cast not_lt.1 hk
      have : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [g1 k]
