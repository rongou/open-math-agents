import OMAStatements.S_mo_500706
import Mathlib
open OMA.S_mo_500706 Real Set
namespace Clifford
noncomputable def a := Real.sqrt 2 / 2
private theorem p : 0 < a := by unfold a; positivity
private theorem q : a^2 = 1/2 := by unfold a; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
noncomputable def f (x : P) : E := ![a * cos x.1, a * sin x.1, a * cos x.2, a * sin x.2]
private theorem s : ContDiff ℝ ⊤ f := by
  apply contDiff_pi.mpr
  intro i; fin_cases i <;> simp [f] <;> fun_prop
def w (r : ℝ) : Set P := Ioo (-r) r ×ˢ Ioo (-r) r
noncomputable def v (y : E) : P := (arcsin (y 1 / a), arcsin (y 3 / a))
private theorem t {r : ℝ} (hr : r ≤ 1) {x : P} (hx : x ∈ w r) : v (f x) = x := by
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hx
  have f2 := Real.pi_gt_three
  ext <;> simp [v,f, ne_of_gt p, Real.arcsin_sin (show -(π/2) ≤ x.1 by linarith) (show x.1 ≤ π/2 by linarith), Real.arcsin_sin (show -(π/2) ≤ x.2 by linarith) (show x.2 ≤ π/2 by linarith)]
private theorem u {r : ℝ} (g : 0 < r) (i : r ≤ 1) : FlatChart (f '' w r) := by
  refine ⟨w r,f,1/2,⟨(0,0),by simp [w,g]⟩,isOpen_Ioo.prod isOpen_Ioo, isPreconnected_Ioo.prod isPreconnected_Ioo,s,?_,rfl,by norm_num,?_⟩
  · apply Topology.IsEmbedding.of_comp (g := v) (s.continuous.comp continuous_subtype_val) (by unfold v; fun_prop)
    convert (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : w r → P)) using 1
    funext x; exact t i x.property
  · intro x _
    constructor
    · simp [Fin.sum_univ_four,f,mul_pow]; nlinarith [Real.sin_sq_add_cos_sq x.1, Real.sin_sq_add_cos_sq x.2,q]
    · intro v
      have h (b d : ℝ) : HasDerivAt (fun t : ℝ => b + t*d) d 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const d |>.const_add b
      have hc (b d : ℝ) := (((h b d).cos).const_mul a).deriv
      have hs (b d : ℝ) := (((h b d).sin).const_mul a).deriv
      simp [Fin.sum_univ_four,f,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hc,hs,mul_pow]
      linear_combination a^2*v.1^2 * Real.sin_sq_add_cos_sq x.1 + a^2*v.2^2 * Real.sin_sq_add_cos_sq x.2 + (v.1^2+v.2^2)*q
end Clifford
open Clifford in
theorem OMA.solution : type_of% @OMA.S_mo_500706.main := by
  have h : w (1/2) ⊆ w 1 := by intro x hx; obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hx; exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  refine ⟨_,_,u (r:=1/2) (by norm_num) (by norm_num),u (r:=1) (by norm_num) le_rfl,?_,?_⟩
  · intro he
    let x : P := (3/4,0)
    have a : x ∈ w 1 := by norm_num [x,w]
    have b := mem_image_of_mem f a
    rw [← he] at b
    obtain ⟨y,d,e⟩ := b
    have c : y = x := (t le_rfl (h d)).symm.trans ((congrArg v e).trans (t le_rfl a))
    subst y; norm_num [w,x] at d
  · rw [inter_eq_left.mpr (image_mono h)]; exact u (by norm_num) (by norm_num)
