import OMAStatements.S_mo_400852
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_400852

private theorem continuous_mvPolynomial_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : Fin n → ℂ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using (continuous_const : Continuous (fun _ : Fin n → ℂ => a))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private theorem bound_on_compact {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (p : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖MvPolynomial.eval z p‖ ≤ C := by
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun z : Fin n → ℂ => ‖MvPolynomial.eval z p‖) K :=
      (continuous_mvPolynomial_eval p).norm.continuousOn
    rcases hK.exists_isMaxOn hne hcont with ⟨z₀, _, hz₀⟩
    refine ⟨‖MvPolynomial.eval z₀ p‖ + 1, by positivity, ?_⟩
    intro z hz
    have hle : ‖MvPolynomial.eval z p‖ ≤ ‖MvPolynomial.eval z₀ p‖ := hz₀ hz
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro z hz
    exact absurd ⟨z, hz⟩ hne

theorem OMA.solution : type_of% @OMA.S_mo_400852.main := by
  intro n k M K p h hK hpM hh ε hε
  by_cases hk : k = 0
  · subst hk
    refine ⟨0, fun z _ => by simp, fun z _ => by simpa using hε⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hC : ∀ i : Fin k, ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ‖MvPolynomial.eval z (p i)‖ ≤ C :=
      fun i => bound_on_compact hK (p i)
    choose C hCpos hCbound using hC
    have hq : ∀ i : Fin k,
        ∃ q : MvPolynomial (Fin n) ℂ,
          ∀ z ∈ K, ‖MvPolynomial.eval z q - h i z‖ < ε / ((k : ℝ) * C i) := by
      intro i
      have hδ : 0 < ε / ((k : ℝ) * C i) := div_pos hε (mul_pos hk_pos (hCpos i))
      rcases hh i (ε / ((k : ℝ) * C i)) hδ with ⟨q, _, hqbound⟩
      exact ⟨q, hqbound⟩
    choose q hqbound using hq
    refine ⟨∑ i : Fin k, p i * q i, ?_, ?_⟩
    · intro z hz
      simp only [map_sum, map_mul]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [hpM i z hz, zero_mul]
    · intro z hz
      simp only [map_sum, map_mul]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin k,
          ‖MvPolynomial.eval z (p i) * MvPolynomial.eval z (q i) -
            MvPolynomial.eval z (p i) * h i z‖ < ε / (k : ℝ) := by
        intro i
        rw [← mul_sub, norm_mul]
        have h1 : ‖MvPolynomial.eval z (p i)‖ ≤ C i := hCbound i z hz
        have h2 : ‖MvPolynomial.eval z (q i) - h i z‖ < ε / ((k : ℝ) * C i) := hqbound i z hz
        have h3 : ‖MvPolynomial.eval z (p i)‖ * ‖MvPolynomial.eval z (q i) - h i z‖ <
            C i * (ε / ((k : ℝ) * C i)) := by
          calc ‖MvPolynomial.eval z (p i)‖ * ‖MvPolynomial.eval z (q i) - h i z‖
              ≤ C i * ‖MvPolynomial.eval z (q i) - h i z‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ < C i * (ε / ((k : ℝ) * C i)) :=
                mul_lt_mul_of_pos_left h2 (hCpos i)
        have h4 : C i * (ε / ((k : ℝ) * C i)) = ε / (k : ℝ) := by
          have hCi : C i ≠ 0 := (hCpos i).ne'
          field_simp
        linarith
      calc ‖∑ i : Fin k,
              (MvPolynomial.eval z (p i) * MvPolynomial.eval z (q i) -
               MvPolynomial.eval z (p i) * h i z)‖
          ≤ ∑ i : Fin k,
              ‖MvPolynomial.eval z (p i) * MvPolynomial.eval z (q i) -
               MvPolynomial.eval z (p i) * h i z‖ :=
            norm_sum_le _ _
        _ < ∑ _i : Fin k, (ε / (k : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty ?_ (fun i _ => hterm i)
            exact Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
        _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
