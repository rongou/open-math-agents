import OMAStatements.S_mo_363946
import Mathlib
open Filter Topology
open scoped ComplexConjugate ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_363946.main := by
  let u : ℂ → ℂ := fun z => 1 + conj z
  have hu : ContDiff ℝ ∞ u := contDiff_const.add Complex.conjCLE.contDiff
  have hz : u 0 = 1 := by simp [u]
  refine ⟨u, hu, hz, hu.continuous.continuousAt.eventually_ne (by rw [hz]; norm_num), ?_⟩
  rintro ⟨g,hg,h⟩
  have he : (fun z : ℂ => conj z) =ᶠ[𝓝 0] (id * g) := by aesop
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul (hg.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he
  have eqn := Complex.conjCLE.hasFDerivAt.unique hd
  have ha := DFunLike.congr_fun eqn (1 : ℂ)
  have hb := DFunLike.congr_fun eqn Complex.I
  simp at ha hb
  rw [← ha] at hb
  norm_num at hb
  exact Complex.I_ne_zero (by linear_combination -hb / 2)
