import OMAStatements.S_arxiv_2312_06023
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06023.main := by
  intro X n m B hc hskew hlow x k i j hk
  rcases hk with hk | hk
  · exact hlow x k i j hk
  · have hneg := hlow x (-k) j i (by omega)
    have hentry : ∀ θ, B x θ i j = -(starRingEnd ℂ) (B x θ j i) := fun θ => by
      simpa using congrArg star (congrFun (congrFun (hskew x θ) j) i)
    have e : OMA.S_arxiv_2312_06023.coefficient B x k i j =
        -(starRingEnd ℂ) (OMA.S_arxiv_2312_06023.coefficient B x (-k) j i) := by
      unfold OMA.S_arxiv_2312_06023.coefficient fourierCoeff
      simp_rw [hentry]
      rw [← integral_conj, ← integral_neg]
      congr 1
      ext t
      simp only [smul_eq_mul, neg_neg, map_mul, map_neg, fourier_neg]
      ring
    simp [e, hneg]
