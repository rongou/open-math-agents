import OMAStatements.S_mo_372628
import Mathlib
open OMA.S_mo_372628 Filter Topology
open scoped ContDiff
private def field (p : V × W) : V →L[ℝ] W := ContinuousLinearMap.pi fun ij => p.1 ij.1 • (ContinuousLinearMap.proj ij.2 : V →L[ℝ] ℝ)
private def lin : V × W →ₗ[ℝ] (V →L[ℝ] W) where
  toFun := field
  map_add' p q := by ext v ij; change (p.1 ij.1 + q.1 ij.1) * v ij.2 = _; exact add_mul _ _ _
  map_smul' r p := by ext v ij; change (r * p.1 ij.1) * v ij.2 = _; exact mul_assoc _ _ _
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372628.main) := by
  intro h
  obtain ⟨U,x,z,i,j,_,ho,h0,_,hx,hz,ht⟩ := h field lin.toContinuousLinearMap.contDiff 0
  change (0:P) ∈ U at h0
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  let c : W →L[ℝ] ℝ := ContinuousLinearMap.proj (i,j)
  let d : V →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let f := fun t => c (z t)
  have eqn : fderiv ℝ f =ᶠ[𝓝 (0:P)] fun t => a t • b := by
    filter_upwards [ho.mem_nhds h0] with t htU
    have H : U ∈ 𝓝 t := ho.mem_nhds htU
    have dz := ((hz.contDiffAt H).differentiableAt (by simp)).hasFDerivAt
    have dx := ((hx.contDiffAt H).differentiableAt (by simp)).hasFDerivAt
    have dj : (d ∘ x) =ᶠ[𝓝 t] b := by filter_upwards [H] with s hs using (ht s hs).2.1
    have J := dj.fderiv_eq (𝕜 := ℝ)
    rw [(d.hasFDerivAt.comp t dx).fderiv, b.fderiv] at J
    change fderiv ℝ (c ∘ z) t = _
    rw [(c.hasFDerivAt.comp t dz).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change c (fderiv ℝ z t v) = t.1 * b v
    rw [(ht t htU).2.2]
    change x t i * d (fderiv ℝ x t v) = _
    rw [(ht t htU).1]
    exact congrArg (fun L : P →L[ℝ] ℝ => t.1 * L v) J
  have e := eqn.fderiv_eq (𝕜 := ℝ)
  rw [(a.hasFDerivAt.smul_const b).fderiv] at e
  have sm : ContDiffAt ℝ ∞ f 0 := c.contDiff.contDiffAt.comp 0 (hz.contDiffAt (ho.mem_nhds h0))
  have S := sm.isSymmSndFDerivAt (by simp; decide) ((1,0):P) ((0,1):P)
  rw [e] at S
  norm_num [a,b] at S
