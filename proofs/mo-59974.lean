import OMAStatements.S_mo_59974
import Mathlib
open Filter Topology Submodule
theorem OMA.solution : type_of% @OMA.S_mo_59974.main := by
  intro N X V _ _ _ _ _ _ _ _ ρ p o D q
  let A := (span ℝ {w | ∃ x v, D x v = w}).topologicalClosure
  let B := (span ℝ {w | ∃ n v, ρ n v - v = w}).topologicalClosure
  change A = B
  apply le_antisymm
  · apply topologicalClosure_minimal _ _ (isClosed_topologicalClosure _)
    apply span_le.mpr
    rintro _ ⟨x,v,rfl⟩
    apply (isClosed_topologicalClosure _).mem_of_tendsto (q x v)
    apply Eventually.of_forall
    intro t
    apply B.smul_mem
    exact le_topologicalClosure _ (subset_span ⟨_,_,rfl⟩)
  · apply topologicalClosure_minimal _ _ (isClosed_topologicalClosure _)
    apply span_le.mpr
    rintro _ ⟨n,v,rfl⟩
    obtain ⟨x,t,rfl⟩ := o n
    by_contra r
    obtain ⟨l,b,hl,hb⟩ := geometric_hahn_banach_closed_point A.convex (isClosed_topologicalClosure _) r
    have a (w) (hw : w ∈ A) : l w = 0 := by
      by_contra h
      have m := hl _ (A.smul_mem (b / l w) hw)
      simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at m
    let f := fun s => l (ρ (p x (Multiplicative.ofAdd s)) v)
    have b (s) : HasDerivAt f 0 s := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      let w := ρ (p x (Multiplicative.ofAdd s)) v
      have h := l.continuous.continuousAt.tendsto.comp (q x w)
      have c : l (D x w) = 0 := a _ (le_topologicalClosure _ (subset_span ⟨x,w,rfl⟩))
      have d : Tendsto (fun u => u⁻¹ •
          (l (ρ (p x (Multiplicative.ofAdd u)) w) - l w)) (𝓝[≠] 0) (𝓝 0) := by
        convert h using 1
        · ext u
          simp
        · rw [c]
      have e (u) : Multiplicative.ofAdd (s + u) = Multiplicative.ofAdd u * Multiplicative.ofAdd s := congrArg _ (add_comm s u)
      simpa [f, w, e, map_mul, Module.End.mul_apply] using d
    have g := is_const_of_deriv_eq_zero (fun s => (b s).differentiableAt) (fun s => (b s).deriv) t.toAdd 0
    have k : l (ρ (p x t) v) = l v := by simpa [f, show Multiplicative.ofAdd 0 = 1 from rfl] using g
    have l := hl 0 A.zero_mem
    simp [map_sub, k] at hb l
    linarith
