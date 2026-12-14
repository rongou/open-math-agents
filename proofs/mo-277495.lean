import OMAStatements.S_mo_277495
import Mathlib
open OMA.S_mo_277495 Filter Topology
namespace Counter
private noncomputable def p : Quad := ⟨0,0,-1/2,0,-1/2⟩
private def q : Quad := ⟨-1,0,0,1,0⟩
private theorem D (x : ℝ) : detF p q (x,1) ≠ 0 := by simp [detF,field,p,q,Quad.val]; nlinarith [sq_nonneg x]
private theorem C (x : ℝ) : coeff p q (x,1) = 0 := by simp only [coeff,detF,field,p,q,Quad.val,Quad.dx,Quad.dy]; apply div_eq_zero_iff.mpr; left; ring
private theorem line (x : ℝ) : curv p q (x,1) = 0 := by
  have h : ∀ t : ℝ, coeff p q ((x,1)+t • E p q (x,1)) = 0 := by
    intro t
    convert C (x+t*(E p q (x,1)).1) using 2 <;> ext <;> simp [E,field,q,Quad.val] <;> ring
  simp [curv,h,C]
private theorem noOrb (z : Pt) : ¬ orbit p q z := by
  rintro ⟨g,_,hg,⟨T,hT,hper⟩,hr⟩
  have dec : StrictAnti (fun t => (g t).1) := strictAnti_of_deriv_neg fun t => by
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hg t)
    change HasDerivAt (fun t => (g t).1) (field p q (g t)).1 t at hfst
    rw [hfst.deriv]
    have hn := hr t
    simp only [field,p,q,Quad.val] at hn ⊢
    by_contra! h
    have hx : (g t).1 = 0 := by nlinarith [sq_nonneg (g t).2, sq_nonneg (g t).1]
    have hy : (g t).2 = 0 := by nlinarith [sq_nonneg (g t).2]
    simp [hx,hy] at hn
  have hh := dec hT
  have he := hper 0
  simp only [zero_add] at he
  change (g T).1 < (g 0).1 at hh
  simpa [he] using hh
end Counter
open Counter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277495.main) := by
  intro H
  have nc : ¬ ∃ z, center p q z := by
    rintro ⟨z,_,U,hu,hz,h⟩
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hu z hz
    let w : Pt := (z.1+ε/2,z.2)
    have hw : w ∈ Metric.ball z ε := by simp [w,Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hε]; linarith
    exact noOrb w (h w (hball hw) (by intro he; have := congrArg Prod.fst he; dsimp [w] at this; linarith))
  obtain ⟨f,hf,hl,hn⟩ := H p q (by norm_num [Quad.full,p]) (by norm_num [Quad.full,q]) nc (0,1) (D 0) (line 0)
  let g : ℝ → Pt := fun t => (-t/2,1)
  have hg : HasDerivAt g (field p q (0,1)) 0 := by
    convert (((hasDerivAt_id (0:ℝ)).neg.div_const 2).prodMk (hasDerivAt_const (0:ℝ) (1:ℝ))) using 1 <;> norm_num [g,field,p,q,Quad.val]
  have he : (fun t => f (g t)) =ᶠ[𝓝 0] fun _ => 0 := by
    have ht : Tendsto g (𝓝 0) (𝓝 (0,1)) := by simpa [g] using hg.continuousAt.tendsto
    filter_upwards [ht.eventually hl] with t h
    exact h.mpr (line _)
  have hd := ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hg).deriv
  apply hn
  simpa [Function.comp_def,g,he.deriv_eq] using hd.symm
