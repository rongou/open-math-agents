import OMAStatements.S_mo_272682
import Mathlib

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_272682.main := by
  intro Ω _ P _ m B w hmeas hmarg s t hs ht
  have hL2 : ∀ i r, r ∈ Icc (0 : ℝ) 1 → MemLp (B i r) 2 P := by
    intro i r hr
    have h1 : MemLp (id : ℝ → ℝ) 2 (P.map (B i r)) := by
      rw [hmarg i r hr]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas i r).aemeasurable).1 h1
  have hint : ∀ i r, r ∈ Icc (0 : ℝ) 1 → ∫ ω, B i r ω ∂P = 0 := by
    intro i r hr
    have h1 : ∫ x, x ∂(P.map (B i r)) = 0 := by
      rw [hmarg i r hr]; exact integral_id_gaussianReal
    rwa [integral_map (f := fun x : ℝ => x) (hmeas i r).aemeasurable
      aestronglyMeasurable_id] at h1
  have hcov : covariance (fun ω => ∑ i, w i s * B i s ω) (fun ω => ∑ i, w i t * B i t ω) P =
      ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P := by
    rw [covariance_fun_sum_fun_sum (X := fun i ω => w i s * B i s ω)
      (Y := fun j ω => w j t * B j t ω) (fun i => (hL2 i s hs).const_mul _)
      (fun j => (hL2 j t ht).const_mul _)]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  dsimp only
  refine ⟨?_, hcov, ?_⟩
  · rw [integral_finset_sum _ (fun i _ => ((hL2 i s hs).integrable one_le_two).const_mul _)]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul, hint i s hs, mul_zero]
  · intro hInd hc
    rw [hcov, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [hc i]; ring
    · intro j _ hji
      have hij : IndepFun (B i s) (B j t) P :=
        (hInd.indepFun (Ne.symm hji)).comp measurable_fst measurable_snd
      rw [hij.covariance_eq_zero (hL2 i s hs) (hL2 j t ht), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
