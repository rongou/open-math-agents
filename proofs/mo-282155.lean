import OMAStatements.S_mo_282155
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Fin

open OMA.S_mo_282155

theorem OMA.solution : type_of% @OMA.S_mo_282155.main := by
  constructor
  · intro n df α β Hf s t q p v₁ v₂ hsym hdiff
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [fiberFlow]
    · simp only [fiberFlow, add_smul, add_assoc]
      congr 1
      ext i
      simp only [Pi.add_apply]
      ring
    · simp only [fiberFlow, one_smul]
      congr 1
      have h := hdiff q
      ext i
      have hi := congrFun h i
      simp only [Pi.sub_apply] at hi
      simp only [Pi.add_apply]
      linarith
    · unfold sympForm fiberFlowDeriv
      dsimp only
      have hsplit : ∀ i : Fin n,
          v₁.1 i * (v₂.2 i + t * ∑ j : Fin n, Hf i j * v₂.1 j) -
            (v₁.2 i + t * ∑ j : Fin n, Hf i j * v₁.1 j) * v₂.1 i =
          (v₁.1 i * v₂.2 i - v₁.2 i * v₂.1 i) +
            t * ((∑ j : Fin n, v₁.1 i * Hf i j * v₂.1 j) -
              (∑ j : Fin n, v₂.1 i * Hf i j * v₁.1 j)) := by
        intro i
        have h1 : v₁.1 i * (∑ j : Fin n, Hf i j * v₂.1 j) =
            ∑ j : Fin n, v₁.1 i * Hf i j * v₂.1 j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        have h2 : (∑ j : Fin n, Hf i j * v₁.1 j) * v₂.1 i =
            ∑ j : Fin n, v₂.1 i * Hf i j * v₁.1 j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [← h1, ← h2]
        ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hcancel :
          (∑ i : Fin n, ∑ j : Fin n, v₁.1 i * Hf i j * v₂.1 j) =
            ∑ i : Fin n, ∑ j : Fin n, v₂.1 i * Hf i j * v₁.1 j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hsym j i]
        ring
      rw [hcancel, sub_self, mul_zero, add_zero]
    · unfold sympForm
      simp only [Pi.zero_apply, zero_mul, zero_sub, Finset.sum_neg_distrib]
  · intro action action' F F' hact hact' hact_int hF hF' hper
    have hzero : ∀ t ∈ Set.uIcc (0 : ℝ) 1, action' t = 0 := by
      intro t ht
      rw [hact_int t ht]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (hF t ht)
        ((hF' t ht).intervalIntegrable (μ := MeasureTheory.volume))
      rw [hper t ht, sub_self] at hFTC
      exact hFTC
    have hFTC_act := intervalIntegral.integral_eq_sub_of_hasDerivAt hact
      (hact'.intervalIntegrable (μ := MeasureTheory.volume))
    have hint0 : (∫ t in (0 : ℝ)..1, action' t) = 0 := by
      have hcongr : (∫ t in (0 : ℝ)..1, action' t) = ∫ _t in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr (fun t ht => hzero t ht)
      rw [hcongr]
      simp
    rw [hint0] at hFTC_act
    linarith
