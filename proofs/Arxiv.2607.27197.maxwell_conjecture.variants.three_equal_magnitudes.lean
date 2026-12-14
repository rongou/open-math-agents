import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture
import Mathlib
abbrev Fs:=Finset
abbrev Zm:=ZMod
abbrev Ms:=Multiset
open InnerProductSpace
open scoped RealInnerProductSpace Gradient
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1
open Arxiv.«2607.27197»
def H1:Prop:=
  ∀ (q:Fin 3->ℝ) (u w:ℝ),w ≠ 0->(∀ j,q j ≠ 0)->(∀ i j,q i = q j)->
    (∀ p:ℝ × ℝ,(∀ j,(p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2 ≠ 0)->
      ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0->
      ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0->
      (∑ j,q j * (2 * (p.1-![0,1,u] j)^2-(p.2-![0,0,w] j)^2) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^5) *
        (∑ j,q j * (2 * (p.2-![0,0,w] j)^2-(p.1-![0,1,u] j)^2) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^5) -
        (∑ j,q j * (3 * (p.1-![0,1,u] j) * (p.2-![0,0,w] j)) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^5)^2 ≠ 0)->
    {p:ℝ × ℝ | (∀ j,(p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2 ≠ 0)/\
      ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0/\
      ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0}.encard ≤ 4
def H2:Prop:=
  ∀ (q:Fin 3->ℝ) (u w:ℝ),w ≠ 0->(∀ j,q j ≠ 0)->(∀ i j,|q i| = |q j|)->(∃ i j,q i ≠ q j)->
    (∀ p:ℝ × ℝ,(∀ j,(p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2 ≠ 0)->
      ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0->
      ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0->
      (∑ j,q j * (2 * (p.1-![0,1,u] j)^2-(p.2-![0,0,w] j)^2) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^5) *
        (∑ j,q j * (2 * (p.2-![0,0,w] j)^2-(p.1-![0,1,u] j)^2) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^5) -
        (∑ j,q j * (3 * (p.1-![0,1,u] j) * (p.2-![0,0,w] j)) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^5)^2 ≠ 0)->
    {p:ℝ × ℝ | (∀ j,(p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2 ≠ 0)/\
      ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0/\
      ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0}.encard ≤ 4
lemma gT (q:ℝ) (a x:(EuclideanSpace ℝ (Fin 3))) (hxa:x ≠ a) :
    HasGradientAt (fun y:(EuclideanSpace ℝ (Fin 3)) => q / dist y a) ((-q / ‖x-a‖^3) • (x-a)) x:=by
  have hn:‖x-a‖ ≠ 0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hs:HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x:=by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  have hd:HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => ‖y-a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x:=by
    convert! hs.sqrt (pow_ne_zero 2 hn) using 1
    · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
    · simp only [Real.sqrt_sq (norm_nonneg _),← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
      congr 1
      field_simp
      <;> norm_num
  have hi:=((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hi using 1 <;> ext v <;>
    simp [dist_eq_norm,div_eq_mul_inv,toDual_apply_apply,inner_smul_left,smul_smul]
  <;> field_simp [hn]
  <;> simp
  <;> ring
lemma bG (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (x:(EuclideanSpace ℝ (Fin 3))) (hx:x ∉ Set.range a) :
    HasGradientAt (Arxiv.«2607.27197».potential q a) (-((∑ j,(q j / ‖x-a j‖^3) • (x-a j)))) x:=by
  have hn (j:Fin 3):x ≠ a j:=fun h => hx ⟨j,h.symm⟩
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hf:Arxiv.«2607.27197».potential q a = fun y => ∑ j,q j / dist y (a j):=rfl
  rw [hf]
  have:=HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (gT (q j) (a j) x (hn j)).hasFDerivAt)
  have key:(toDual ℝ (EuclideanSpace ℝ (Fin 3))) (-((∑ j,(q j / ‖x-a j‖^3) • (x-a j)))) =
      ∑ i,(toDual ℝ (EuclideanSpace ℝ (Fin 3))) ((-q i / ‖x-a i‖ ^ 3) • (x-a i)):=by
    rw [← Finset.sum_neg_distrib,map_sum]
    simp only [neg_div,neg_smul]
  rw [key]
  exact this
lemma br (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (x:(EuclideanSpace ℝ (Fin 3))) :
    x ∈ Arxiv.«2607.27197».equilibria q a ↔ x ∉ Set.range a/\(∑ j,(q j / ‖x-a j‖^3) • (x-a j)) = 0:=by
  constructor
  · rintro ⟨hx,hg⟩
    refine ⟨hx,?_⟩
    have:=(bG q a x hx).gradient
    rw [hg] at this
    exact neg_eq_zero.mp this.symm
  · rintro ⟨hx,hg⟩
    refine ⟨hx,?_⟩
    rw [(bG q a x hx).gradient,hg,neg_zero]
lemma dK (a x:(EuclideanSpace ℝ (Fin 3))) (hxa:x ≠ a) :
    HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => ‖y-a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x:=by
  have hn:‖x-a‖ ≠ 0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hs:HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x:=by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp only [Real.sqrt_sq (norm_nonneg _),← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 1
    field_simp
    norm_num
lemma dx (q:ℝ) (a x:(EuclideanSpace ℝ (Fin 3))) (hxa:x ≠ a) :
    ∃ C:(EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ,HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => q / ‖y-a‖^3) C x/\
      ∀ u:(EuclideanSpace ℝ (Fin 3)),⟪x-a,u⟫ = 0->C u = 0:=by
  have hn:‖x-a‖ ≠ 0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hg:DifferentiableAt ℝ (fun r:ℝ => q / r^3) ‖x-a‖:=
    (differentiableAt_const q).div (differentiableAt_pow 3) (pow_ne_zero 3 hn)
  refine ⟨deriv (fun r:ℝ => q / r^3) ‖x-a‖ • (‖x-a‖⁻¹ • innerSL ℝ (x-a)),?_,?_⟩
  · have h:=hg.hasDerivAt.comp_hasFDerivAt (f:=fun y:(EuclideanSpace ℝ (Fin 3)) => ‖y-a‖) x
      (dK a x hxa)
    exact h
  · intro u hu
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,innerSL_apply_apply,hu]
    simp
lemma dv (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (x:(EuclideanSpace ℝ (Fin 3))) (hx:x ∉ Set.range a) :
    ∃ D:(EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)),HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => (∑ j,(q j / ‖y-a j‖^3) • (y-a j))) D x/\
      ∀ u:(EuclideanSpace ℝ (Fin 3)),(∀ j,⟪x-a j,u⟫ = 0)->D u = (∑ j,q j / ‖x-a j‖^3) • u:=by
  have hn (j:Fin 3):x ≠ a j:=fun h => hx ⟨j,h.symm⟩
  choose C hC hCu using fun j => dx (q j) (a j) x (hn j)
  have hj (j:Fin 3):HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => (q j / ‖y-a j‖^3) • (y-a j))
      ((q j / ‖x-a j‖^3) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))+(C j).smulRight (x-a j)) x:=
    (hC j).fun_smul ((hasFDerivAt_id x).sub_const (a j))
  refine ⟨∑ j,((q j / ‖x-a j‖^3) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))+(C j).smulRight (x-a j)),
    ?_,?_⟩
  · have:=HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hj j)
    exact this
  · intro u hu
    simp only [ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_smul',Pi.smul_apply,ContinuousLinearMap.coe_id',id_eq,
      ContinuousLinearMap.smulRight_apply,hCu _ u (hu _),zero_smul,add_zero,Finset.sum_smul]
lemma dk (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (x:(EuclideanSpace ℝ (Fin 3))) (hx:x ∉ Set.range a)
    (u:(EuclideanSpace ℝ (Fin 3))) (hu:u ≠ 0) (horth:∀ j,⟪x-a j,u⟫ = 0)
    (iz:∑ j,q j / ‖x-a j‖^3 = 0) :
    ¬ Arxiv.«2607.27197».HasNondegenerateHessianAt (Arxiv.«2607.27197».potential q a) x:=by
  intro hnd
  obtain ⟨D,hD,hDu⟩:=dv q a x hx
  have np:IsOpen (Set.range a)ᶜ:=(Set.finite_range a).isClosed.isOpen_compl
  have hev:fderiv ℝ (Arxiv.«2607.27197».potential q a) =ᶠ[nhds x]
      fun y => -(innerSL ℝ ((∑ j,(q j / ‖y-a j‖^3) • (y-a j)))):=by
    filter_upwards [np.mem_nhds hx] with y hy
    rw [(bG q a y hy).hasFDerivAt.fderiv]
    ext w
    simp [toDual_apply_apply,innerSL_apply_apply,inner_neg_left]
  have hF:HasFDerivAt (fun y => -(innerSL ℝ ((∑ j,(q j / ‖y-a j‖^3) • (y-a j))))) (-((innerSL ℝ).comp D)) x:=
    (((innerSL ℝ:(EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).hasFDerivAt).comp x hD).neg
  obtain ⟨w,hw⟩:=hnd u hu
  apply hw
  rw [iteratedFDeriv_two_apply,hev.fderiv_eq,hF.fderiv]
  simp [hDu u horth,iz]
lemma lA (α β h:ℝ) (hh:0 < h) (hα:0 < α) (hab:α^2 < β^2)
    (hβ:0 < β * (β+h)):α^2 * (β+h)^2 < (α+h)^2 * β^2:=by
  rcases lt_or_gt_of_ne (show β ≠ 0 by rintro rfl; simp at hβ) with hb | hb
  · have hb':β+h < 0:=by nlinarith
    have h1:α < -β:=by nlinarith
    have k:α * (-(β+h)) < (α+h) * (-β):=by nlinarith
    have k0:0 ≤ α * (-(β+h)):=by nlinarith
    nlinarith
  · have h1:α < β:=by nlinarith
    have k:α * (β+h) < (α+h) * β:=by nlinarith
    have k0:0 ≤ α * (β+h):=by nlinarith
    nlinarith
lemma mo (α β γ h:ℝ) (hh:0 < h) (hα:0 < α)
    (hβ:0 < β * (β+h)) (hγ:0 < γ * (γ+h))
    (e1:1 / α^2 = 1 / β^2+1 / γ^2)
    (e2:1 / (α+h)^2 = 1 / (β+h)^2+1 / (γ+h)^2):False:=by
  have hb0:β ≠ 0:=by rintro rfl; simp at hβ
  have hc0:γ ≠ 0:=by rintro rfl; simp at hγ
  have hbh:β+h ≠ 0:=by intro h0; rw [h0] at hβ; simp at hβ
  have hch:γ+h ≠ 0:=by intro h0; rw [h0] at hγ; simp at hγ
  have ha0:α ≠ 0:=hα.ne'
  have hah:α+h ≠ 0:=by linarith
  have pa:0 < α^2:=by positivity
  have pb:0 < β^2:=by positivity
  have pc:0 < γ^2:=by positivity
  have pbh:0 < (β+h)^2:=by positivity
  have pch:0 < (γ+h)^2:=by positivity
  have pah:0 < (α+h)^2:=by positivity
  have f1:β^2 * γ^2 = α^2 * γ^2+α^2 * β^2:=by
    field_simp at e1; linarith
  have f2:(β+h)^2 * (γ+h)^2 = (α+h)^2 * (γ+h)^2+(α+h)^2 * (β+h)^2:=by
    field_simp at e2; linarith
  have hab:α^2 < β^2:=by nlinarith
  have hac:α^2 < γ^2:=by nlinarith
  have rb:=lA α β h hh hα hab hβ
  have rc:=lA α γ h hh hα hac hγ
  have g1:α^2 / β^2+α^2 / γ^2 = 1:=by
    field_simp; linarith
  have g2:(α+h)^2 / (β+h)^2+(α+h)^2 / (γ+h)^2 = 1:=by
    field_simp; linarith
  have i1:α^2 / β^2 < (α+h)^2 / (β+h)^2:=by
    rw [div_lt_div_iff₀ pb pbh]; linarith
  have i2:α^2 / γ^2 < (α+h)^2 / (γ+h)^2:=by
    rw [div_lt_div_iff₀ pc pch]; linarith
  linarith
lemma key (α β γ h:ℝ) (hh:0 < h) (hα:0 < α * (α+h))
    (hβ:0 < β * (β+h)) (hγ:0 < γ * (γ+h))
    (e1:1 / α^2 = 1 / β^2+1 / γ^2)
    (e2:1 / (α+h)^2 = 1 / (β+h)^2+1 / (γ+h)^2):False:=by
  rcases lt_or_gt_of_ne (show α ≠ 0 by rintro rfl; simp at hα) with ha | ha
  ·
    have hah:α+h < 0:=by nlinarith
    apply mo (-(α+h)) (-(β+h)) (-(γ+h)) h hh (by linarith)
      (by nlinarith) (by nlinarith)
    · rw [neg_sq,neg_sq,neg_sq]; exact e2
    · have h1: -(α+h)+h = -α:=by ring
      have h2: -(β+h)+h = -β:=by ring
      have h3: -(γ+h)+h = -γ:=by ring
      rw [h1,h2,h3,neg_sq,neg_sq,neg_sq]; exact e1
  · exact mo α β γ h hh ha hβ hγ e1 e2
lemma zi (k δ:Fin 3->ℝ) (h:ℝ) (hh:0 < h) (hδ:∀ j,0 < δ j * (δ j+h))
    (m:ℝ) (hm:0 < m) (hk:∀ j,k j = m\/k j = -m)
    (e1:∑ j,k j / (δ j)^2 = 0) (e2:∑ j,k j / (δ j+h)^2 = 0):False:=by
  simp only [Fin.sum_univ_three] at e1 e2
  have p (j:Fin 3):0 < (δ j)^2:=by
    have:δ j ≠ 0:=by intro h0; have:=hδ j; rw [h0] at this; simp at this
    positivity
  have p' (j:Fin 3):0 < (δ j+h)^2:=by
    have:δ j+h ≠ 0:=by intro h0; have:=hδ j; rw [h0] at this; simp at this
    positivity
  have hm0:m ≠ 0:=hm.ne'
  have d1 (x:ℝ):m / x = m * (1 / x):=by ring
  have d2 (x:ℝ): -m / x = -(m * (1 / x)):=by ring
  rcases hk 0 with h0 | h0 <;> rcases hk 1 with h1 | h1 <;> rcases hk 2 with h2 | h2 <;>
    rw [h0,h1,h2] at e1 e2 <;> simp only [d1,d2] at e1 e2
  · have:=p 0; have:=p 1; have:=p 2
    have:0 < 1 / (δ 0)^2:=by positivity
    have:0 < 1 / (δ 1)^2:=by positivity
    have:0 < 1 / (δ 2)^2:=by positivity
    nlinarith
  · exact key (δ 2) (δ 0) (δ 1) h hh (hδ 2) (hδ 0) (hδ 1)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / δ 2 ^ 2) = m * (1 / δ 0 ^ 2+1 / δ 1 ^ 2) by linarith); exact this)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / (δ 2+h) ^ 2) = m * (1 / (δ 0+h) ^ 2+1 / (δ 1+h) ^ 2) by linarith); exact this)
  · exact key (δ 1) (δ 0) (δ 2) h hh (hδ 1) (hδ 0) (hδ 2)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / δ 1 ^ 2) = m * (1 / δ 0 ^ 2+1 / δ 2 ^ 2) by linarith); exact this)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / (δ 1+h) ^ 2) = m * (1 / (δ 0+h) ^ 2+1 / (δ 2+h) ^ 2) by linarith); exact this)
  · exact key (δ 0) (δ 1) (δ 2) h hh (hδ 0) (hδ 1) (hδ 2)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / δ 0 ^ 2) = m * (1 / δ 1 ^ 2+1 / δ 2 ^ 2) by linarith); exact this)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / (δ 0+h) ^ 2) = m * (1 / (δ 1+h) ^ 2+1 / (δ 2+h) ^ 2) by linarith); exact this)
  · exact key (δ 0) (δ 1) (δ 2) h hh (hδ 0) (hδ 1) (hδ 2)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / δ 0 ^ 2) = m * (1 / δ 1 ^ 2+1 / δ 2 ^ 2) by linarith); exact this)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / (δ 0+h) ^ 2) = m * (1 / (δ 1+h) ^ 2+1 / (δ 2+h) ^ 2) by linarith); exact this)
  · exact key (δ 1) (δ 0) (δ 2) h hh (hδ 1) (hδ 0) (hδ 2)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / δ 1 ^ 2) = m * (1 / δ 0 ^ 2+1 / δ 2 ^ 2) by linarith); exact this)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / (δ 1+h) ^ 2) = m * (1 / (δ 0+h) ^ 2+1 / (δ 2+h) ^ 2) by linarith); exact this)
  · exact key (δ 2) (δ 0) (δ 1) h hh (hδ 2) (hδ 0) (hδ 1)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / δ 2 ^ 2) = m * (1 / δ 0 ^ 2+1 / δ 1 ^ 2) by linarith); exact this)
      (by have:=mul_left_cancel₀ hm0 (show m * (1 / (δ 2+h) ^ 2) = m * (1 / (δ 0+h) ^ 2+1 / (δ 1+h) ^ 2) by linarith); exact this)
  · have:=p 0; have:=p 1; have:=p 2
    have:0 < 1 / (δ 0)^2:=by positivity
    have:0 < 1 / (δ 1)^2:=by positivity
    have:0 < 1 / (δ 2)^2:=by positivity
    nlinarith
lemma md (q δ:ℝ) (hδ:δ ≠ 0) :
    q / |δ|^3 * δ = (q * (if 0 < δ then 1 else -1)) / δ^2:=by
  rcases lt_or_gt_of_ne hδ with h | h
  · rw [abs_of_neg h,if_neg (not_lt.mpr h.le)]
    field_simp
  · rw [abs_of_pos h,if_pos h]
    field_simp
lemma lU (r q:Fin 3->ℝ) (hq:∀ j,q j ≠ 0) (hq':∀ i j,|q i| = |q j|) :
    {s:ℝ | (∀ j,s ≠ r j)/\∑ j,q j / |s-r j|^3 * (s-r j) = 0}.encard ≤ 4:=by
  set S:={s:ℝ | (∀ j,s ≠ r j)/\∑ j,q j / |s-r j|^3 * (s-r j) = 0}
  let φ:ℝ->ℕ:=fun s => (Finset.univ.filter (fun j => r j < s)).card
  have jp:Set.MapsTo φ S ((Finset.range 4:Fs ℕ):Set ℕ):=by
    intro s _
    simp only [Finset.coe_range,Set.mem_Iio,φ]
    have:=Finset.card_filter_le (Finset.univ:Fs (Fin 3)) (fun j => r j < s)
    simp at this
    omega
  have qM:∀ s ∈ S,∀ s' ∈ S,s < s'->φ s = φ s'->False:=by
    intro s hs s' hs' hlt heq
    have jn:Finset.univ.filter (fun j => r j < s) ⊆ Finset.univ.filter (fun j => r j < s'):=by
      intro j; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; intro h; linarith
    have hEq:=Finset.eq_of_subset_of_card_le jn (le_of_eq heq.symm)
    have xl (j:Fin 3):r j < s ↔ r j < s':=by
      constructor
      · intro h; linarith
      · intro h
        have:j ∈ Finset.univ.filter (fun j => r j < s'):=by simp [h]
        rw [← hEq] at this; simpa using this
    have hd (j:Fin 3):s-r j ≠ 0:=sub_ne_zero.mpr (hs.1 j)
    have hd' (j:Fin 3):s'-r j ≠ 0:=sub_ne_zero.mpr (hs'.1 j)
    have hsg (j:Fin 3):(0 < s-r j) ↔ (0 < s'-r j):=by
      rw [sub_pos,sub_pos]; exact xl j
    apply zi (fun j => q j * (if 0 < s-r j then 1 else -1)) (fun j => s-r j) (s'-s)
      (by linarith) (m:=|q 0|) (hm:=abs_pos.mpr (hq 0))
    · intro j
      have e:s-r j+(s'-s) = s'-r j:=by ring
      rw [e]
      rcases lt_or_gt_of_ne (hd j) with h | h
      · have h':s'-r j < 0:=by
          rcases lt_or_gt_of_ne (hd' j) with h2 | h2
          · exact h2
          · exact absurd ((hsg j).mpr h2) (not_lt.mpr h.le)
        nlinarith
      · have h':0 < s'-r j:=(hsg j).mp h
        nlinarith
    · intro j
      have hqj:=hq' j 0
      rcases (abs_eq (abs_nonneg _)).mp hqj with h | h <;> split_ifs <;> simp [h]
    · refine Eq.trans ?_ hs.2
      apply Finset.sum_congr rfl
      intro j _
      rw [md _ _ (hd j)]
    · refine Eq.trans ?_ hs'.2
      apply Finset.sum_congr rfl
      intro j _
      have e:s-r j+(s'-s) = s'-r j:=by ring
      rw [e,md _ _ (hd' j)]
      by_cases h:0 < s-r j
      · simp [h,(hsg j).mp h]
      · simp [h,mt (hsg j).mpr h]
  have nu:Set.InjOn φ S:=by
    intro s hs s' hs' heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact qM s hs s' hs' h heq
    · exact qM s' hs' s hs h heq.symm
  calc S.encard ≤ ((Finset.range 4:Fs ℕ):Set ℕ).encard:=
        Set.encard_le_encard_of_injOn jp nu
    _ = 4:=by rw [Set.encard_coe_eq_coe_finsetCard]; simp
lemma lG (d v:(EuclideanSpace ℝ (Fin 3))):∃ u:(EuclideanSpace ℝ (Fin 3)),u ≠ 0/\⟪d,u⟫ = 0/\⟪v,u⟫ = 0:=by
  set K:Submodule ℝ (EuclideanSpace ℝ (Fin 3)):=Submodule.span ℝ (Set.range ![d,v])
  have hK:Module.finrank ℝ K ≤ 2:=by
    have:=finrank_range_le_card (R:=ℝ) ![d,v]
    simpa [Set.finrank] using this
  have iz:=Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace_fin] at iz
  have hne:Kᗮ ≠ ⊥:=by
    intro h
    rw [h,finrank_bot] at iz
    omega
  obtain ⟨u,hu,hu0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨u,hu0,?_,?_⟩
  · exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (show d ∈ Set.range ![d,v] from ⟨0,rfl⟩)) hu
  · exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (show v ∈ Set.range ![d,v] from ⟨1,rfl⟩)) hu
lemma jw (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (ha:Function.Injective a)
    (hq:∀ j,q j ≠ 0) (hq':∀ i j,|q i| = |q j|)
    (hnd:∀ x ∈ equilibria q a,HasNondegenerateHessianAt (potential q a) x)
    (hcol:Collinear ℝ (Set.range a)):(equilibria q a).encard ≤ 4:=by
  obtain ⟨p₀,v,hv⟩:=(collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  choose r hr using fun j => hv (a j) ⟨j,rfl⟩
  simp only [vadd_eq_add] at hr
  have hv0:v ≠ 0:=by
    intro h0
    have:a 0 = a 1:=by rw [hr 0,hr 1,h0]; simp
    exact absurd (ha this) (by decide)
  have hvv:⟪v,v⟫ ≠ 0:=by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
  have nt:∀ x ∈ equilibria q a,x = (⟪x-p₀,v⟫ / ⟪v,v⟫) • v+p₀:=by
    intro x hx
    by_contra hoff
    have hx':=(br q a x).mp hx
    obtain ⟨d,hd⟩:∃ d,d = x-p₀:=⟨_,rfl⟩
    set c:Fin 3->ℝ:=fun j => q j / ‖x-a j‖^3
    have hxa (j:Fin 3):x-a j = d-r j • v:=by rw [hd,hr j]; abel
    have hF:(∑ j,c j) • d-(∑ j,c j * r j) • v = 0:=by
      have:=hx'.2
      simp only [hxa] at this
      rw [← this,Finset.sum_smul,Finset.sum_smul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [c,smul_sub,smul_smul]
      rw [hxa j]
    have hS:∑ j,c j = 0:=by
      by_contra hS
      apply hoff
      have:d = ((∑ j,c j * r j) / ∑ j,c j) • v:=by
        rw [sub_eq_zero] at hF
        rw [div_eq_inv_mul,mul_smul,← hF,smul_smul,inv_mul_cancel₀ hS,one_smul]
      have h2:⟪d,v⟫ / ⟪v,v⟫ = (∑ j,c j * r j) / ∑ j,c j:=by
        rw [this,real_inner_smul_left,mul_div_assoc,div_self hvv,mul_one]
      rw [← hd,h2,← this,hd,sub_add_cancel]
    obtain ⟨u,hu0,hdu,hvu⟩:=lG d v
    apply dk q a x hx'.1 u hu0 _ hS (hnd x hx)
    intro j
    rw [hxa,inner_sub_left,real_inner_smul_left,hdu,hvu]; ring
  let g:(EuclideanSpace ℝ (Fin 3))->ℝ:=fun x => ⟪x-p₀,v⟫ / ⟪v,v⟫
  have jp:Set.MapsTo g (equilibria q a)
      {s:ℝ | (∀ j,s ≠ r j)/\∑ j,q j / |s-r j|^3 * (s-r j) = 0}:=by
    intro x hx
    have hx':=(br q a x).mp hx
    have hxl:=nt x hx
    set s:=g x
    have hxa (j:Fin 3):x-a j = (s-r j) • v:=by
      rw [hr j]; conv_lhs => rw [hxl]
      rw [sub_smul]; abel
    refine ⟨fun j hj => hx'.1 ⟨j,?_⟩,?_⟩
    · have:=hxa j; rw [hj,sub_self,zero_smul] at this; exact (sub_eq_zero.mp this).symm
    · have h0:=hx'.2
      simp only [hxa,norm_smul,Real.norm_eq_abs,smul_smul,← Finset.sum_smul] at h0
      have h1:=(smul_eq_zero.mp h0).resolve_right hv0
      have hn:‖v‖ ≠ 0:=norm_ne_zero_iff.mpr hv0
      have:∑ j,q j / |s-r j|^3 * (s-r j) = ‖v‖^3 * ∑ j,q j / (|s-r j| * ‖v‖)^3 * (s-r j):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_pow]
        field_simp
      rw [this,h1,mul_zero]
  have nu:Set.InjOn g (equilibria q a):=by
    intro x hx y hy hxy
    rw [nt x hx,nt y hy]
    simp only [g] at hxy
    rw [hxy]
  calc (equilibria q a).encard
      ≤ {s:ℝ | (∀ j,s ≠ r j)/\∑ j,q j / |s-r j|^3 * (s-r j) = 0}.encard:=
        Set.encard_le_encard_of_injOn jp nu
    _ ≤ 4:=lU r q hq hq'
lemma equilibria_subset_affineSpan (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (hq:∀ j,q j ≠ 0)
    (hind:AffineIndependent ℝ a) :
    equilibria q a ⊆ (affineSpan ℝ (Set.range a):Set (EuclideanSpace ℝ (Fin 3))):=by
  intro x hx
  have hx':=(br q a x).mp hx
  have hxa (j:Fin 3):x-a j ≠ 0:=sub_ne_zero.mpr (fun h => hx'.1 ⟨j,h.symm⟩)
  set c:Fin 3->ℝ:=fun j => q j / ‖x-a j‖^3
  have hc (j:Fin 3):c j ≠ 0:=
    div_ne_zero (hq j) (pow_ne_zero 3 (norm_ne_zero_iff.mpr (hxa j)))
  have hF:(∑ j,c j) • x = ∑ j,c j • a j:=by
    have:=hx'.2
    rw [Finset.sum_smul,← sub_eq_zero,← Finset.sum_sub_distrib,← this]
    apply Finset.sum_congr rfl
    intro j _
    simp only [c,smul_sub]
  by_cases hS:∑ j,c j = 0
  · exfalso
    have h0:(Finset.univ:Fs (Fin 3)).weightedVSub a c = (0:(EuclideanSpace ℝ (Fin 3))):=by
      rw [Finset.weightedVSub_eq_linear_combination _ hS,← hF,hS,zero_smul]
    exact hc 0 (hind Finset.univ c hS h0 0 (Finset.mem_univ _))
  · have hw:∑ j,c j / ∑ i,c i = 1:=by
      rw [← Finset.sum_div,div_self hS]
    have ki:=affineCombination_mem_affineSpan (k:=ℝ) hw a
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at ki
    convert ki using 1
    have e:∑ j,(c j / ∑ i,c i) • a j = (∑ i,c i)⁻¹ • ∑ j,c j • a j:=by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_inv_mul,mul_smul]
    rw [e,← hF,smul_smul,inv_mul_cancel₀ hS,one_smul]
    rfl
lemma dx' (q:ℝ) (a x:(EuclideanSpace ℝ (Fin 3))) (hxa:x ≠ a) :
    HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => q / ‖y-a‖^3)
      ((-(3*q) / ‖x-a‖^5) • innerSL ℝ (x-a)) x:=by
  have hn:‖x-a‖ ≠ 0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have h:=(((hasDerivAt_pow 3 ‖x-a‖).inv (pow_ne_zero 3 hn)).const_mul q).comp_hasFDerivAt x
    (dK a x hxa)
  have rL:(fun y:(EuclideanSpace ℝ (Fin 3)) => q / ‖y-a‖^3) = (fun r:ℝ => q * (r^3)⁻¹) ∘ (fun y:(EuclideanSpace ℝ (Fin 3)) => ‖y-a‖):=by
    funext y; simp [div_eq_mul_inv]
  rw [rL]
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply,innerSL_apply_apply,smul_eq_mul]
  field_simp
  ring
lemma dv' (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (x:(EuclideanSpace ℝ (Fin 3))) (hx:x ∉ Set.range a) :
    ∃ D:(EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)),HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => (∑ j,(q j / ‖y-a j‖^3) • (y-a j))) D x/\
      ∀ u:(EuclideanSpace ℝ (Fin 3)),D u = ∑ j,((q j / ‖x-a j‖^3) • u +
        ((-(3 * q j) / ‖x-a j‖^5) * ⟪x-a j,u⟫) • (x-a j)):=by
  have hn (j:Fin 3):x ≠ a j:=fun h => hx ⟨j,h.symm⟩
  have hj (j:Fin 3):HasFDerivAt (fun y:(EuclideanSpace ℝ (Fin 3)) => (q j / ‖y-a j‖^3) • (y-a j))
      ((q j / ‖x-a j‖^3) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        ((-(3*q j) / ‖x-a j‖^5) • innerSL ℝ (x-a j)).smulRight (x-a j)) x:=
    (dx' (q j) (a j) x (hn j)).fun_smul ((hasFDerivAt_id x).sub_const (a j))
  refine ⟨∑ j,((q j / ‖x-a j‖^3) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        ((-(3*q j) / ‖x-a j‖^5) • innerSL ℝ (x-a j)).smulRight (x-a j)),?_,?_⟩
  · exact HasFDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hj j)
  · intro u
    simp only [ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_smul',Pi.smul_apply,ContinuousLinearMap.coe_id',id_eq,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_eq_mul]
lemma dk' (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (x:(EuclideanSpace ℝ (Fin 3))) (hx:x ∉ Set.range a)
    (u:(EuclideanSpace ℝ (Fin 3))) (hu:u ≠ 0)
    (hker:∑ j,((q j / ‖x-a j‖^3) • u +
        ((-(3 * q j) / ‖x-a j‖^5) * ⟪x-a j,u⟫) • (x-a j)) = 0) :
    ¬ HasNondegenerateHessianAt (potential q a) x:=by
  intro hnd
  obtain ⟨D,hD,hDu⟩:=dv' q a x hx
  have np:IsOpen (Set.range a)ᶜ:=(Set.finite_range a).isClosed.isOpen_compl
  have hev:fderiv ℝ (potential q a) =ᶠ[nhds x]
      fun y => -(innerSL ℝ ((∑ j,(q j / ‖y-a j‖^3) • (y-a j)))):=by
    filter_upwards [np.mem_nhds hx] with y hy
    rw [(bG q a y hy).hasFDerivAt.fderiv]
    ext w
    simp [toDual_apply_apply,innerSL_apply_apply,inner_neg_left]
  have hF:HasFDerivAt (fun y => -(innerSL ℝ ((∑ j,(q j / ‖y-a j‖^3) • (y-a j))))) (-((innerSL ℝ).comp D)) x:=
    (((innerSL ℝ:(EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).hasFDerivAt).comp x hD).neg
  obtain ⟨w,hw⟩:=hnd u hu
  apply hw
  rw [iteratedFDeriv_two_apply,hev.fderiv_eq,hF.fderiv]
  simp [hDu u,hker]
section Frame
variable (f1 f2:(EuclideanSpace ℝ (Fin 3)))
lemma gR (hf:⟪f1,f2⟫ = 0) (hn:‖f2‖ = ‖f1‖) (α β:ℝ) :
    ‖α • f1+β • f2‖ = ‖f1‖ * Real.sqrt (α^2+β^2):=by
  have h2:‖α • f1+β • f2‖^2 = ‖f1‖^2 * (α^2+β^2):=by
    rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,hf,hn]
    simp only [Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _),h2,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
lemma gb (hf:⟪f1,f2⟫ = 0) (hn:‖f2‖ = ‖f1‖) (α β γ δ:ℝ) :
    ⟪α • f1+β • f2,γ • f1+δ • f2⟫ = ‖f1‖^2 * (α * γ+β * δ):=by
  have hf':⟪f2,f1⟫ = 0:=by rw [real_inner_comm]; exact hf
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hf,hf',
    real_inner_self_eq_norm_sq,hn]
  ring
lemma gF (hf:⟪f1,f2⟫ = 0) (hn:‖f2‖ = ‖f1‖) (h1:f1 ≠ 0) (α β:ℝ)
    (h:α • f1+β • f2 = 0):α = 0/\β = 0:=by
  have hL:‖f1‖^2 ≠ 0:=pow_ne_zero 2 (norm_ne_zero_iff.mpr h1)
  have e1:=gb f1 f2 hf hn α β 1 0
  have e2:=gb f1 f2 hf hn α β 0 1
  rw [h,inner_zero_left] at e1 e2
  constructor
  · have:‖f1‖^2 * α = 0:=by linarith
    exact (mul_eq_zero.mp this).resolve_left hL
  · have:‖f1‖^2 * β = 0:=by linarith
    exact (mul_eq_zero.mp this).resolve_left hL
end Frame
lemma kX (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (hind:AffineIndependent ℝ a) :
    ∃ (f1 f2:(EuclideanSpace ℝ (Fin 3))) (u w:ℝ),f1 ≠ 0/\⟪f1,f2⟫ = 0/\‖f2‖ = ‖f1‖/\w ≠ 0/\
      a 1 = a 0+f1/\a 2 = a 0+u • f1+w • f2:=by
  set f1:=a 1-a 0
  have hf1:f1 ≠ 0:=sub_ne_zero.mpr (fun h => absurd (hind.injective h) (by decide))
  have hL:‖f1‖ ≠ 0:=norm_ne_zero_iff.mpr hf1
  have hff:⟪f1,f1⟫ ≠ 0:=by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hL
  set t:=⟪a 2-a 0,f1⟫ / ⟪f1,f1⟫
  set g:=(a 2-a 0)-t • f1
  have hg:g ≠ 0:=by
    intro hg0
    have iz:∑ i,(![t-1,-t,1]:Fin 3->ℝ) i = 0:=by
      simp [Fin.sum_univ_three]; ring
    have hv:(Finset.univ:Fs (Fin 3)).weightedVSub a (![t-1,-t,1]:Fin 3->ℝ) = (0:(EuclideanSpace ℝ (Fin 3))):=by
      rw [Finset.weightedVSub_eq_linear_combination _ iz,← hg0]
      simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,g,f1]
      module
    have:=hind Finset.univ _ iz hv 2 (Finset.mem_univ _)
    simp at this
  have hgn:‖g‖ ≠ 0:=norm_ne_zero_iff.mpr hg
  refine ⟨f1,(‖f1‖ / ‖g‖) • g,t,‖g‖ / ‖f1‖,hf1,?_,?_,div_ne_zero hgn hL,by simp [f1],?_⟩
  · rw [real_inner_smul_right]
    have:⟪f1,g⟫ = 0:=by
      rw [show g = (a 2-a 0)-t • f1 from rfl,inner_sub_right,real_inner_smul_right,
        real_inner_comm (a 2-a 0) f1]
      simp only [t]
      rw [div_mul_cancel₀ _ hff,sub_self]
    rw [this,mul_zero]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    field_simp
  · rw [smul_smul,div_mul_div_comm,mul_comm ‖g‖ ‖f1‖,div_self (mul_ne_zero hL hgn),one_smul]
    simp only [g]
    abel
section Coords
variable (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (a0 f1 f2:(EuclideanSpace ℝ (Fin 3))) (X Y:Fin 3->ℝ)
lemma gS (ha:∀ j,a j = a0+X j • f1+Y j • f2) (s t:ℝ) (j:Fin 3) :
    (a0+s • f1+t • f2)-a j = (s-X j) • f1+(t-Y j) • f2:=by
  rw [ha j]; module
lemma la (hf:⟪f1,f2⟫ = 0) (hn:‖f2‖ = ‖f1‖)
    (ha:∀ j,a j = a0+X j • f1+Y j • f2) (s t:ℝ) :
    (∑ j,(q j / ‖(a0+s • f1+t • f2)-a j‖^3) • ((a0+s • f1+t • f2)-a j)) = (‖f1‖^3)⁻¹ •
      ((∑ j,q j * (s-X j) / Real.sqrt ((s-X j)^2+(t-Y j)^2)^3) • f1 +
       (∑ j,q j * (t-Y j) / Real.sqrt ((s-X j)^2+(t-Y j)^2)^3) • f2):=by
  simp only [gS a a0 f1 f2 X Y ha,gR f1 f2 hf hn,Fin.sum_univ_three]
  module
lemma kq (hf:⟪f1,f2⟫ = 0) (hn:‖f2‖ = ‖f1‖) (h1:f1 ≠ 0)
    (ha:∀ j,a j = a0+X j • f1+Y j • f2) (s t:ℝ)
    (hR:∀ j,(s-X j)^2+(t-Y j)^2 ≠ 0) (v1 v2:ℝ) :
    ∑ j,((q j / ‖(a0+s • f1+t • f2)-a j‖^3) • (v1 • f1+v2 • f2) +
        ((-(3 * q j) / ‖(a0+s • f1+t • f2)-a j‖^5) *
          ⟪(a0+s • f1+t • f2)-a j,v1 • f1+v2 • f2⟫) • ((a0+s • f1+t • f2)-a j)) =
    (‖f1‖^3)⁻¹ •
      ((-((∑ j,q j * (2 * (s-X j)^2-(t-Y j)^2) / Real.sqrt ((s-X j)^2+(t-Y j)^2)^5) * v1 +
          (∑ j,q j * (3 * (s-X j) * (t-Y j)) / Real.sqrt ((s-X j)^2+(t-Y j)^2)^5) * v2)) • f1 +
       (-((∑ j,q j * (3 * (s-X j) * (t-Y j)) / Real.sqrt ((s-X j)^2+(t-Y j)^2)^5) * v1 +
          (∑ j,q j * (2 * (t-Y j)^2-(s-X j)^2) / Real.sqrt ((s-X j)^2+(t-Y j)^2)^5) * v2)) • f2):=by
  have hL:‖f1‖ ≠ 0:=norm_ne_zero_iff.mpr h1
  have qO:∀ (c δ1 δ2:ℝ),δ1^2+δ2^2 ≠ 0->
      (c / (‖f1‖ * Real.sqrt (δ1^2+δ2^2))^3) • (v1 • f1+v2 • f2) +
        ((-(3 * c) / (‖f1‖ * Real.sqrt (δ1^2+δ2^2))^5) * (‖f1‖^2 * (δ1 * v1+δ2 * v2))) •
          (δ1 • f1+δ2 • f2) =
      (‖f1‖^3)⁻¹ • ((-(c * (2 * δ1^2-δ2^2) / Real.sqrt (δ1^2+δ2^2)^5 * v1 +
          c * (3 * δ1 * δ2) / Real.sqrt (δ1^2+δ2^2)^5 * v2)) • f1 +
        (-(c * (3 * δ1 * δ2) / Real.sqrt (δ1^2+δ2^2)^5 * v1 +
          c * (2 * δ2^2-δ1^2) / Real.sqrt (δ1^2+δ2^2)^5 * v2)) • f2):=by
    intro c δ1 δ2 hd
    set R:=Real.sqrt (δ1^2+δ2^2) with hRdef
    have hR2:R^2 = δ1^2+δ2^2:=Real.sq_sqrt (by positivity)
    have hR0:R ≠ 0:=by
      intro h0; apply hd; rw [← hR2,h0]; ring
    have e1:c / (‖f1‖ * R)^3 * v1+(-(3 * c) / (‖f1‖ * R)^5) * (‖f1‖^2 * (δ1 * v1+δ2 * v2)) * δ1
        = (‖f1‖^3)⁻¹ * (-(c * (2 * δ1^2-δ2^2) / R^5 * v1+c * (3 * δ1 * δ2) / R^5 * v2)):=by
      field_simp
      linear_combination (c * v1) * hR2
    have e2:c / (‖f1‖ * R)^3 * v2+(-(3 * c) / (‖f1‖ * R)^5) * (‖f1‖^2 * (δ1 * v1+δ2 * v2)) * δ2
        = (‖f1‖^3)⁻¹ * (-(c * (3 * δ1 * δ2) / R^5 * v1+c * (2 * δ2^2-δ1^2) / R^5 * v2)):=by
      field_simp
      linear_combination (c * v2) * hR2
    calc _ = (c / (‖f1‖ * R)^3 * v1+(-(3 * c) / (‖f1‖ * R)^5) * (‖f1‖^2 * (δ1 * v1+δ2 * v2)) * δ1) • f1
          + (c / (‖f1‖ * R)^3 * v2+(-(3 * c) / (‖f1‖ * R)^5) * (‖f1‖^2 * (δ1 * v1+δ2 * v2)) * δ2) • f2:=by
            module
      _ = _:=by rw [e1,e2]; module
  simp only [gS a a0 f1 f2 X Y ha,gR f1 f2 hf hn,gb f1 f2 hf hn]
  rw [Fin.sum_univ_three,qO _ _ _ (hR 0),qO _ _ _ (hR 1),qO _ _ _ (hR 2)]
  simp only [Fin.sum_univ_three]
  module
end Coords
lemma on (A B C:ℝ) (h:A * C-B^2 = 0) :
    ∃ v1 v2:ℝ,¬(v1 = 0/\v2 = 0)/\A * v1+B * v2 = 0/\B * v1+C * v2 = 0:=by
  by_cases hab:A = 0/\B = 0
  · refine ⟨1,0,by simp,?_,?_⟩ <;> simp [hab.1,hab.2]
  · refine ⟨B,-A,?_,by ring,by linear_combination -h⟩
    intro h'; apply hab; exact ⟨by linarith [h'.2],h'.1⟩
lemma mJ (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (hq:∀ j,q j ≠ 0)
    (hind:AffineIndependent ℝ a) (a0 f1 f2:(EuclideanSpace ℝ (Fin 3))) (X Y:Fin 3->ℝ)
    (ha:∀ j,a j = a0+X j • f1+Y j • f2) (x:(EuclideanSpace ℝ (Fin 3))) (hx:x ∈ equilibria q a) :
    ∃ s t:ℝ,x = a0+s • f1+t • f2:=by
  have hx':=(br q a x).mp hx
  have hxa (j:Fin 3):x-a j ≠ 0:=sub_ne_zero.mpr (fun h => hx'.1 ⟨j,h.symm⟩)
  set c:Fin 3->ℝ:=fun j => q j / ‖x-a j‖^3
  have hc (j:Fin 3):c j ≠ 0:=
    div_ne_zero (hq j) (pow_ne_zero 3 (norm_ne_zero_iff.mpr (hxa j)))
  have hF:(∑ j,c j) • x = ∑ j,c j • a j:=by
    have:=hx'.2
    rw [Finset.sum_smul,← sub_eq_zero,← Finset.sum_sub_distrib,← this]
    apply Finset.sum_congr rfl
    intro j _
    simp only [c,smul_sub]
  have hS:∑ j,c j ≠ 0:=by
    intro hS
    have h0:(Finset.univ:Fs (Fin 3)).weightedVSub a c = (0:(EuclideanSpace ℝ (Fin 3))):=by
      rw [Finset.weightedVSub_eq_linear_combination _ hS,← hF,hS,zero_smul]
    exact hc 0 (hind Finset.univ c hS h0 0 (Finset.mem_univ _))
  have hF2:(∑ j,c j) • x = (∑ j,c j) • a0+(∑ j,c j * X j) • f1+(∑ j,c j * Y j) • f2:=by
    rw [hF]
    simp only [ha,Fin.sum_univ_three]
    module
  refine ⟨(∑ j,c j)⁻¹ * (∑ j,c j * X j),(∑ j,c j)⁻¹ * (∑ j,c j * Y j),?_⟩
  have:=congrArg (fun z:(EuclideanSpace ℝ (Fin 3)) => (∑ j,c j)⁻¹ • z) hF2
  simp only [smul_add,smul_smul,inv_mul_cancel₀ hS,one_smul] at this
  exact this
lemma iM (q:Fin 3->ℝ) (a:Fin 3->(EuclideanSpace ℝ (Fin 3))) (hq:∀ j,q j ≠ 0)
    (hind:AffineIndependent ℝ a)
    (hnd:∀ x ∈ equilibria q a,HasNondegenerateHessianAt (potential q a) x) :
    ∃ u w:ℝ,w ≠ 0/\(∀ p:ℝ × ℝ,(∀ j,(p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2 ≠ 0)->
      ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0->
      ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0->
      (∑ j,q j * (2 * (p.1-![0,1,u] j)^2-(p.2-![0,0,w] j)^2) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^5) *
        (∑ j,q j * (2 * (p.2-![0,0,w] j)^2-(p.1-![0,1,u] j)^2) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^5) -
        (∑ j,q j * (3 * (p.1-![0,1,u] j) * (p.2-![0,0,w] j)) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^5)^2 ≠ 0)/\
      (equilibria q a).encard ≤ {p:ℝ × ℝ | (∀ j,(p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2 ≠ 0)/\
      ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0/\
      ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0}.encard:=by
  obtain ⟨f1,f2,u,w,h1,hf,hn,hw,ha1,ha2⟩:=kX a hind
  have ha:∀ j,a j = a 0+(![0,1,u] j) • f1+(![0,0,w] j) • f2:=by
    intro j; fin_cases j
    · simp
    · simp [ha1]
    · simp [ha2]
  have hL:‖f1‖ ≠ 0:=norm_ne_zero_iff.mpr h1
  let ψ:ℝ × ℝ->(EuclideanSpace ℝ (Fin 3)):=fun p => a 0+p.1 • f1+p.2 • f2
  have gE:∀ (p:ℝ × ℝ) j,‖ψ p-a j‖ = ‖f1‖ * Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2):=by
    intro p j
    simp only [ψ]
    rw [gS a (a 0) f1 f2 _ _ ha,gR f1 f2 hf hn]
  have nq:∀ p:ℝ × ℝ,(∀ j,(p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2 ≠ 0)->ψ p ∉ Set.range a:=by
    rintro p hp ⟨j,hj⟩
    have h0:=gE p j
    rw [hj,sub_self,norm_zero] at h0
    have lY:0 < Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2):=Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm (hp j)))
    have:=mul_pos (norm_pos_iff.mpr h1) lY
    linarith
  have nv:∀ p:ℝ × ℝ,(∑ j,(q j / ‖(ψ p)-a j‖^3) • ((ψ p)-a j)) = (‖f1‖^3)⁻¹ •
      ((∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3) • f1+(∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3) • f2):=by
    intro p
    exact la q a (a 0) f1 f2 _ _ hf hn ha p.1 p.2
  have ki:∀ p ∈ {p:ℝ × ℝ | (∀ j,(p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2 ≠ 0)/\
      ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0/\
      ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0},ψ p ∈ equilibria q a:=by
    rintro p ⟨hp,he1,he2⟩
    rw [br]
    refine ⟨nq p hp,?_⟩
    rw [nv p,he1,he2,zero_smul,zero_smul,add_zero,smul_zero]
  refine ⟨u,w,hw,?_,?_⟩
  · intro p hp he1 he2 hdet
    obtain ⟨v1,v2,hv0,hk1,hk2⟩:=on _ _ _ hdet
    have hv:v1 • f1+v2 • f2 ≠ 0:=fun h0 => hv0 (gF f1 f2 hf hn h1 v1 v2 h0)
    apply dk' q a (ψ p) (nq p hp) _ hv _ (hnd _ (ki p ⟨hp,he1,he2⟩))
    have:=kq q a (a 0) f1 f2 _ _ hf hn h1 ha p.1 p.2 hp v1 v2
    simp only [ψ]
    rw [this,hk1,hk2,neg_zero,zero_smul,zero_smul,add_zero,smul_zero]
  · have jn:equilibria q a ⊆ ψ '' {p:ℝ × ℝ | (∀ j,(p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2 ≠ 0)/\
      ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0/\
      ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j)^2+(p.2-![0,0,w] j)^2)^3 = 0}:=by
      intro x hx
      obtain ⟨s,t,rfl⟩:=mJ q a hq hind (a 0) f1 f2 _ _ ha x hx
      have hx':=(br q a _).mp hx
      have hp:∀ j,(s-![0,1,u] j)^2+(t-![0,0,w] j)^2 ≠ 0:=by
        intro j h0
        have h:=gE (s,t) j
        simp only at h
        rw [h0,Real.sqrt_zero,mul_zero,norm_eq_zero,sub_eq_zero] at h
        exact hx'.1 ⟨j,h.symm⟩
      have hz:=hx'.2
      rw [show a 0+s • f1+t • f2 = ψ (s,t) from rfl,nv (s,t)] at hz
      have hz':=(smul_eq_zero.mp hz).resolve_left (inv_ne_zero (pow_ne_zero 3 hL))
      obtain ⟨e1,e2⟩:=gF f1 f2 hf hn h1 _ _ hz'
      exact ⟨(s,t),⟨hp,e1,e2⟩,rfl⟩
    exact (Set.encard_le_encard jn).trans (Set.encard_image_le _ _)
theorem main:H1->H2->type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.three_equal_magnitudes:=by
  intro h1 h2 q a ha hq hq' hnd
  by_cases hind:AffineIndependent ℝ a
  · obtain ⟨u,w,hw,hdet,hle⟩:=iM q a hq hind hnd
    refine hle.trans ?_
    by_cases hall:∀ i j,q i = q j
    · exact h1 q u w hw hq hall hdet
    · push_neg at hall
      exact h2 q u w hw hq hq' hall hdet
  · exact jw q a ha hq hq' hnd (collinear_iff_not_affineIndependent.mpr hind)
end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1
namespace OMACombCase1
namespace OMA.MaxwellH1Astra
abbrev Plane:=ℝ × ℝ
def ds (p q:Plane):ℝ:=(p.1-q.1)^2+(p.2-q.2)^2
noncomputable def rad (p q:Plane):ℝ:=Real.sqrt (ds p q)
lemma iV (p q:Plane):rad p q ^ 2 = ds p q:=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
structure Balance (p A B C:Plane) (a b:ℝ):Prop where
  posa:0 < a
  posb:0 < b
  posc:0 < ds p C
  ra:a^2 * ds p A = ds p C
  rb:b^2 * ds p B = ds p C
  ex:a^3*(p.1-A.1)+b^3*(p.1-B.1)+(p.1-C.1) = 0
  ey:a^3*(p.2-A.2)+b^3*(p.2-B.2)+(p.2-C.2) = 0
def bl (a b c:ℝ):ℝ:=c^3 * ((a+b)*(a^3+b^3)-c^4)
lemma eW (p A B:Plane) (i j k l:ℝ)
    (hx:i*(p.1-A.1)+j*(p.1-B.1) = k) (hy:i*(p.2-A.2)+j*(p.2-B.2) = l) :
    i*j*ds A B = (i+j)*(i*ds p A+j*ds p B)-(k^2+l^2):=by
  rw [← hx,← hy]; unfold ds; ring
lemma Balance.sides {p A B C:Plane} {a b:ℝ} (e:Balance p A B C a b) :
    (a*b)^3*ds A B = ds p C * bl a b 1/\
    (a*b)^3*ds B C = ds p C * bl b 1 a/\
    (a*b)^3*ds A C = ds p C * bl a 1 b:=by
  have hAB:=eW p A B (a^3) (b^3) (-(p.1-C.1)) (-(p.2-C.2))
    (by linarith [e.ex]) (by linarith [e.ey])
  have hBC:=eW p B C (b^3) 1 (-(a^3*(p.1-A.1))) (-(a^3*(p.2-A.2)))
    (by linarith [e.ex]) (by linarith [e.ey])
  have hAC:=eW p A C (a^3) 1 (-(b^3*(p.1-B.1))) (-(b^3*(p.2-B.2)))
    (by linarith [e.ex]) (by linarith [e.ey])
  have xk (r x y:ℝ):(-(r*x))^2+(-(r*y))^2 = r^2*(x^2+y^2):=by ring
  simp only [neg_sq] at hAB
  rw [xk] at hBC hAC
  change _ = _-ds p C at hAB
  change _ = _-(a^3)^2 * ds p A at hBC
  change _ = _-(b^3)^2 * ds p B at hAC
  unfold bl
  refine ⟨?_,?_,?_⟩
  · linear_combination hAB+(a^3+b^3)*(a*e.ra+b*e.rb)
  · linear_combination a^3*hBC+a^3 * (b*(b^3+1)*e.rb-a^4*e.ra)
  · linear_combination b^3*hAC+b^3 * (a*(a^3+1)*e.ra-b^4*e.rb)
lemma Balance.sum_gt_one {p A B C:Plane} {a b:ℝ} (e:Balance p A B C a b)
    (hAB:0 < ds A B):1 < a+b:=by
  have ha:=e.posa
  have hb:=e.posb
  have qL:0 < (a*b)^3 * ds A B:=by positivity
  rw [e.sides.1] at qL
  have h:=(mul_pos_iff_of_pos_left e.posc).mp qL
  simp only [bl,one_pow,one_mul] at h
  by_contra! hle
  have hlt:a^3+b^3 < (a+b)^3:=by nlinarith [mul_pos (mul_pos ha hb) (add_pos ha hb)]
  have hc:(a+b)^3 ≤ 1^3:=pow_le_pow_left₀ (by positivity) hle 3
  nlinarith [mul_le_mul hle (hlt.le.trans hc) (by positivity:0 ≤ a^3+b^3) (by norm_num:(0:ℝ) ≤ 1)]
lemma Balance.unique_point {p p' A B C:Plane} {a b:ℝ}
    (e:Balance p A B C a b) (e':Balance p' A B C a b):p = p':=by
  have ha:=e.posa
  have hb:=e.posb
  have h:a^3+b^3+1 ≠ 0:=by positivity
  apply Prod.ext
  · exact mul_left_cancel₀ h (by linear_combination e.ex-e'.ex)
  · exact mul_left_cancel₀ h (by linear_combination e.ey-e'.ey)
lemma Balance.diff_sq_bound {p A B C:Plane} {a b:ℝ} (e:Balance p A B C a b) :
    (a+b)^2 * (a-b)^2 ≤ 1:=by
  let X:=a^3 * (p.1-A.1)
  let Y:=a^3 * (p.2-A.2)
  let U:=b^3 * (p.1-B.1)
  let V:=b^3 * (p.2-B.2)
  let d:=ds p C
  have ha:X^2+Y^2 = a^4*d:=by
    have h:=e.ra
    dsimp [X,Y,d]; unfold ds at h ⊢; linear_combination a^4*h
  have hb:U^2+V^2 = b^4*d:=by
    have h:=e.rb
    dsimp [U,V,d]; unfold ds at h ⊢; linear_combination b^4*h
  have hc:(X+U)^2+(Y+V)^2 = d:=by
    have h1:X+U = -(p.1-C.1):=by dsimp [X,U]; linarith [e.ex]
    have h2:Y+V = -(p.2-C.2):=by dsimp [Y,V]; linarith [e.ey]
    rw [h1,h2]; simp only [neg_sq]; rfl
  have hh:0 ≤ ((a^2+b^2)^2-1)*(1-(a^2-b^2)^2):=by
    apply nonneg_of_mul_nonneg_left (b:=d^2) _ (sq_pos_of_pos e.posc)
    have h:((a^2+b^2)^2-1)*(1-(a^2-b^2)^2)*d^2 = 4*(X*V-Y*U)^2:=by
      calc _ = 4 * (a^4*d) * (b^4*d)-(d-(a^4*d)-(b^4*d))^2:=by ring
           _ = _:=by rw [← ha,← hb,← hc]; ring
    rw [h]; positivity
  have hd:(a+b)^2 * (a-b)^2 = (a^2-b^2)^2:=by ring
  rw [hd]
  by_contra! h
  have h':0 < (a^2+b^2)^2-1:=by nlinarith [sq_nonneg (a*b)]
  exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg h' (by linarith))
def num {R:Type*} [CommRing R] (u q:R):R:=q^3*(-4*u-1)+q^2*(-16*u^3+3*u^2-4) +
  q*(-12*u^5-3*u^4+24*u)+u^6+4*u^4+8*u^3
def den {R:Type*} [CommRing R] (u q:R):R:=24*q*u^2+8*u^4-32
def dif {R:Type*} [CommRing R] (u q:R):R:= -12*q^2*u^2+q*(-16*u^4-8*u+8)-4*u^6+8*u^3+24*u^2
lemma lN (a b:ℝ):num (a+b) ((a-b)^2) =
    32*(bl b 1 a+bl a 1 b):=by unfold num bl; ring
lemma lP (a b:ℝ):den (a+b) ((a-b)^2) = 32*bl a b 1:=by
  unfold den bl; ring
lemma lO (a b:ℝ):(a-b)*dif (a+b) ((a-b)^2) =
    32*(bl b 1 a-bl a 1 b):=by unfold dif bl; ring
set_option maxHeartbeats 4000000 in
lemma fe (u q r:ℝ) (hu:1 < u) (hq:0 ≤ q) (hr:0 ≤ r)
    (hq':u^2*q ≤ 1) (hr':u^2*r ≤ 1) (hqr:q < r) :
    num u r * den u q < num u q * den u r:=by
  let t:=u-1
  let x:=u^2*q
  let y:=u^2*r
  have ht:0 < t:=sub_pos.mpr hu
  have hx:0 ≤ x:=mul_nonneg (sq_nonneg _) hq
  have hy:0 ≤ y:=mul_nonneg (sq_nonneg _) hr
  have hx':0 ≤ 1-x:=sub_nonneg.mpr hq'
  have hy':0 ≤ 1-y:=sub_nonneg.mpr hr'
  let c00:ℝ:=(((((((((((((((((96 * t+1680) * t+13824) * t+71136) * t+256320) * t+685056) * t+1401600) * t+2231328) * t+2780160) * t+2704992) * t+2038272) * t+1177632) * t+522432) * t+186624) * t+60672) * t+18912) * t+4511) * t+528)
  have hc00:0 ≤ c00:=by dsimp [c00]; positivity
  let c01:ℝ:=(((((((((((((((((96 * t+1680) * t+13824) * t+71136) * t+256384) * t+685876) * t+1406448) * t+2248856) * t+2823184) * t+2779884) * t+2131680) * t+1259504) * t+569376) * t+199948) * t+58160) * t+15000) * t+3055) * t+324)
  have hc01:0 ≤ c01:=by dsimp [c01]; positivity
  let c02:ℝ:=((((((((((((((((96 * t+1680) * t+13824) * t+71136) * t+256448) * t+686696) * t+1411296) * t+2266384) * t+2866240) * t+2855072) * t+2226304) * t+1344288) * t+620672) * t+217192) * t+57376) * t+10992) * t+1183) * t^1
  have hc02:0 ≤ c02:=by dsimp [c02]; positivity
  let c10:ℝ:=(((((((((((((((((96 * t+1680) * t+13824) * t+71136) * t+256384) * t+685876) * t+1406448) * t+2248856) * t+2823184) * t+2779884) * t+2131680) * t+1259504) * t+569376) * t+199948) * t+58160) * t+15000) * t+3055) * t+324)
  have hc10:0 ≤ c10:=by dsimp [c10]; positivity
  let c11:ℝ:=(((((((((((((((((96 * t+1680) * t+13824) * t+71136) * t+256448) * t+686696) * t+1411296) * t+2266384) * t+2866312) * t+2855696) * t+2228704) * t+1349688) * t+628640) * t+225448) * t+63616) * t+14376) * t+2359) * t+192)
  have hc11:0 ≤ c11:=by dsimp [c11]; positivity
  let c12:ℝ:=((((((((((((((((96 * t+1680) * t+13824) * t+71136) * t+256512) * t+687516) * t+1416144) * t+2283912) * t+2909472) * t+2931804) * t+2326944) * t+1442784) * t+692304) * t+255120) * t+71328) * t+14208) * t+1535) * t^1
  have hc12:0 ≤ c12:=by dsimp [c12]; positivity
  let c20:ℝ:=((((((((((((((((96 * t+1680) * t+13824) * t+71136) * t+256448) * t+686696) * t+1411296) * t+2266384) * t+2866240) * t+2855072) * t+2226304) * t+1344288) * t+620672) * t+217192) * t+57376) * t+10992) * t+1183) * t^1
  have hc20:0 ≤ c20:=by dsimp [c20]; positivity
  let c21:ℝ:=((((((((((((((((96 * t+1680) * t+13824) * t+71136) * t+256512) * t+687516) * t+1416144) * t+2283912) * t+2909472) * t+2931804) * t+2326944) * t+1442784) * t+692304) * t+255120) * t+71328) * t+14208) * t+1535) * t^1
  have hc21:0 ≤ c21:=by dsimp [c21]; positivity
  let c22:ℝ:=((((((((((((((((96 * t+1680) * t+13824) * t+71136) * t+256576) * t+688336) * t+1420992) * t+2301440) * t+2952736) * t+3008832) * t+2428800) * t+1544192) * t+768384) * t+297472) * t+88064) * t+18432) * t+2047) * t^1
  have hc22:0 ≤ c22:=by dsimp [c22]; positivity
  let s0:=1*c00*x^0*(1-x)^2*y^0*(1-y)^2 +
    2*c01*x^0*(1-x)^2*y^1*(1-y)^1 +
    1*c02*x^0*(1-x)^2*y^2*(1-y)^0 +
    2*c10*x^1*(1-x)^1*y^0*(1-y)^2 +
    4*c11*x^1*(1-x)^1*y^1*(1-y)^1 +
    2*c12*x^1*(1-x)^1*y^2*(1-y)^0 +
    1*c20*x^2*(1-x)^0*y^0*(1-y)^2 +
    2*c21*x^2*(1-x)^0*y^1*(1-y)^1 +
    1*c22*x^2*(1-x)^0*y^2*(1-y)^0
  have hs0:0 ≤ s0:=by dsimp only [s0]; positivity
  have hi:(num u q*den u r-num u r*den u q)*u^8 = (r-q)*(t+s0):=by
    dsimp only [num,den,t,s0,x,y,c00,c01,c02,c10,c11,c12,c20,c21,c22]; ring
  have hp:0 < (num u q * den u r-num u r * den u q)*u^8:=by
    rw [hi]; exact mul_pos (sub_pos.mpr hqr) (add_pos_of_pos_of_nonneg ht hs0)
  exact sub_pos.mp (pos_of_mul_pos_left hp (by positivity))
def b50 {R:Type*} [CommRing R] (u:R):R:= -23328*u^16+93312*u^12
def b40 {R:Type*} [CommRing R] (u:R):R:=3456*u^22+10368*u^19-34236*u^18+27216*u^16-7776*u^15+98496*u^14+1728*u^13-64800*u^12-41472*u^11-19872*u^10-6912*u^9+10368*u^8-3456*u^6
def b31 {R:Type*} [CommRing R] (u:R):R:= -3456*u^22-10368*u^19+13824*u^18+10368*u^16-4536*u^15-23004*u^14+864*u^13-101736*u^12+50544*u^11+23112*u^10-3456*u^9-38880*u^8-25920*u^7-4320*u^6
def b30 {R:Type*} [CommRing R] (u:R):R:= -128*u^28-768*u^25+3536*u^24-7488*u^22+1008*u^21-20580*u^20-8768*u^19+34968*u^18+18768*u^17+31544*u^16-8632*u^15-70572*u^14-39648*u^13-5036*u^12+11040*u^11+30064*u^10+13632*u^9-2664*u^8-1568*u^7+176*u^6+384*u^5+664*u^4+128*u^3-192*u^2+32
def b22 {R:Type*} [CommRing R] (u:R):R:= -1728*u^13-1296*u^12-324*u^11-27*u^10+6912*u^9+5184*u^8+1296*u^7+108*u^6
def b21 {R:Type*} [CommRing R] (u:R):R:= -3024*u^24-1728*u^22-6480*u^21+13392*u^20-10176*u^19+22608*u^18-11628*u^17-40686*u^16+38184*u^15-90864*u^14+58248*u^13+72780*u^12+20448*u^11-35994*u^10-26532*u^9-1674*u^8+24264*u^7+21432*u^6+6552*u^5+1092*u^4-288*u^3-576*u^2-288*u-48
def b20 {R:Type*} [CommRing R] (u:R):R:= -112*u^30+320*u^28-32*u^27+1200*u^26+1152*u^25-3696*u^24-3504*u^23-1287*u^22+1536*u^21+15264*u^20+16032*u^19-496*u^18-16932*u^17-30598*u^16-11912*u^15+11898*u^14+18432*u^13+18412*u^12+6876*u^11-5627*u^10-5900*u^9-2706*u^8-808*u^7+649*u^6+336*u^5-252*u^4-120*u^3
def b12 {R:Type*} [CommRing R] (u:R):R:=2688*u^22-672*u^21-336*u^20+8448*u^19-12288*u^18+1920*u^17+8580*u^16-1608*u^15+14172*u^14-3060*u^13+22296*u^12-29136*u^11-5616*u^10+5064*u^9+25644*u^8+9216*u^7-6480*u^6-948*u^5+4056*u^4+3360*u^3+1368*u^2+288*u+24
def b11 {R:Type*} [CommRing R] (u:R):R:= -128*u^28-480*u^27-672*u^26+1152*u^25-2032*u^24+1440*u^23+10728*u^22-6288*u^21+7812*u^20+5880*u^19-26040*u^18+8256*u^17-1940*u^16+9744*u^15+40488*u^14-3900*u^13-22084*u^12-8148*u^11-6088*u^10+11736*u^9+13212*u^8-320*u^7-5756*u^6-4476*u^5-2208*u^4-316*u^3+384*u^2+144*u
def b10 {R:Type*} [CommRing R] (u:R):R:= -16*u^32+160*u^30+224*u^29-140*u^28-352*u^27-1056*u^26-1924*u^25+880*u^24+3856*u^23+3636*u^22+2112*u^21-3992*u^20-8820*u^19-5792*u^18+600*u^17+6560*u^16+7912*u^15+4196*u^14-960*u^13-3868*u^12-3028*u^11-1240*u^10-52*u^9+576*u^8+432*u^7+96*u^6
def b03 {R:Type*} [CommRing R] (u:R):R:= -256*u^19-192*u^18-48*u^17-772*u^16+448*u^15+624*u^14-396*u^13-416*u^12-1644*u^11-1161*u^10-2592*u^9+552*u^8+2320*u^7+1164*u^6-2076*u^5-3248*u^4-1840*u^3-516*u^2-72*u-4
def b02 {R:Type*} [CommRing R] (u:R):R:= -768*u^25+2160*u^24-736*u^23-2868*u^22+8560*u^21-11152*u^20-800*u^19+3308*u^18-3684*u^17+12074*u^16-14120*u^15+24952*u^14-27372*u^13-8628*u^12-8348*u^11+19062*u^10+9268*u^9-7914*u^8-8272*u^7-3140*u^6-556*u^5-1140*u^4-1276*u^3-580*u^2-136*u-16
def b01 {R:Type*} [CommRing R] (u:R):R:=16*u^30-240*u^29+52*u^28+704*u^27-480*u^26+276*u^25+2016*u^24-1728*u^23-3141*u^22+1440*u^21-1656*u^20-2124*u^19+4720*u^18+1692*u^17+2458*u^16-4792*u^15-9642*u^14-816*u^13+2336*u^12+2472*u^11+3131*u^10-1216*u^9-2634*u^8-1280*u^7-829*u^6+240*u^5+684*u^4+216*u^3
def b00 {R:Type*} [CommRing R] (u:R):R:=4*u^34+24*u^31-64*u^30-144*u^29+4*u^28+96*u^27+360*u^26+608*u^25-16*u^24-624*u^23-880*u^22-992*u^21+24*u^20+1056*u^19+1060*u^18+768*u^17-16*u^16-744*u^15-624*u^14-272*u^13+4*u^12+192*u^11+144*u^10+32*u^9
def mb (u L M:ℝ):ℝ:=
  b50 u * L^5 * M^0 +
  b40 u * L^4 * M^0 +
  b31 u * L^3 * M^1 +
  b30 u * L^3 * M^0 +
  b22 u * L^2 * M^2 +
  b21 u * L^2 * M^1 +
  b20 u * L^2 * M^0 +
  b12 u * L^1 * M^2 +
  b11 u * L^1 * M^1 +
  b10 u * L^1 * M^0 +
  b03 u * L^0 * M^3 +
  b02 u * L^0 * M^2 +
  b01 u * L^0 * M^1 +
  b00 u * L^0 * M^0
def dG {R:Type*} [CommRing R] (u n m d:R):R:=
  b50 u * n^5 * m^0 * d^1 +
  b40 u * n^4 * m^0 * d^2 +
  b31 u * n^3 * m^1 * d^1 +
  b30 u * n^3 * m^0 * d^3 +
  b22 u * n^2 * m^2 * d^0 +
  b21 u * n^2 * m^1 * d^2 +
  b20 u * n^2 * m^0 * d^4 +
  b12 u * n^1 * m^2 * d^1 +
  b11 u * n^1 * m^1 * d^3 +
  b10 u * n^1 * m^0 * d^5 +
  b03 u * n^0 * m^3 * d^0 +
  b02 u * n^0 * m^2 * d^2 +
  b01 u * n^0 * m^1 * d^4 +
  b00 u * n^0 * m^0 * d^6
lemma mc (u L M n m d:ℝ) (hn:L*d=n) (hm:M*d^2=m) :
    mb u L M * d^6 = dG u n m d:=by
  rw [← hn,← hm]; unfold mb dG; ring
namespace Grid
def aE {R:Type*} [CommRing R] (u q:R):R:=
  dG u (num u q) (q*dif u q^2) (den u q)
set_option maxHeartbeats 1500000 in
lemma dq {R S:Type*} [CommRing R] [CommRing S] (h:R →+* S) (u q:R):h (aE u q) = aE (h u) (h q):=by
  simp [map_ofNat,aE,num,den,dif,b50,b40,b31,b30,b22,b21,b20,b12,b11,b10,b03,b02,b01,b00,dG]
open Polynomial
set_option maxHeartbeats 4000000 in
lemma tP (q:ℝ):(aE X (C q)).natDegree ≤ 58:=by
  unfold aE dG b00 b01 b02 b03 b10 b11 b12 b20 b21 b22 b30 b31 b40 b50 dif den num
  compute_degree
set_option maxHeartbeats 4000000 in
lemma tQ (u:ℝ):(aE (C u) X).natDegree ≤ 16:=by
  unfold aE dG b00 b01 b02 b03 b10 b11 b12 b20 b21 b22 b30 b31 b40 b50 dif den num
  compute_degree
set_option maxRecDepth 10000 in
lemma ta:∀ i:Fin 59,aE (i:ℤ) 0 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sZ:∀ i:Fin 59,aE (i:ℤ) 1 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sY:∀ i:Fin 59,aE (i:ℤ) 2 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sX:∀ i:Fin 59,aE (i:ℤ) 3 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sW:∀ i:Fin 59,aE (i:ℤ) 4 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sV:∀ i:Fin 59,aE (i:ℤ) 5 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sU:∀ i:Fin 59,aE (i:ℤ) 6 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sT:∀ i:Fin 59,aE (i:ℤ) 7 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sS:∀ i:Fin 59,aE (i:ℤ) 8 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma sR:∀ i:Fin 59,aE (i:ℤ) 9 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma rA:∀ i:Fin 59,aE (i:ℤ) 10 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma rz:∀ i:Fin 59,aE (i:ℤ) 11 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma ry:∀ i:Fin 59,aE (i:ℤ) 12 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma rx:∀ i:Fin 59,aE (i:ℤ) 13 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma rv:∀ i:Fin 59,aE (i:ℤ) 14 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma ru:∀ i:Fin 59,aE (i:ℤ) 15 = 0:=by decide +kernel
set_option maxRecDepth 10000 in
lemma rt:∀ i:Fin 59,aE (i:ℤ) 16 = 0:=by decide +kernel
lemma xv (i:Fin 59) (j:Fin 17):aE (i:ℤ) (j:ℤ) = 0:=by
  fin_cases j
  · exact ta i
  · exact sZ i
  · exact sY i
  · exact sX i
  · exact sW i
  · exact sV i
  · exact sU i
  · exact sT i
  · exact sS i
  · exact sR i
  · exact rA i
  · exact rz i
  · exact ry i
  · exact rx i
  · exact rv i
  · exact ru i
  · exact rt i
lemma du {n:ℕ}:Function.Injective (fun i:Fin n => (i:ℝ)):=by
  intro i j h; apply Fin.ext; change ((i:ℕ):ℝ) = ((j:ℕ):ℝ) at h; exact_mod_cast h
lemma expanded_zero (u q:ℝ):aE u q = 0:=by
  have he (i:Fin 59) (j:Fin 17):aE (i:ℝ) (j:ℝ) = 0:=by
    have h:=congrArg (Int.castRingHom ℝ) (xv i j)
    rw [dq] at h; simpa using h
  have h1 (j:Fin 17):aE X (C (j:ℝ)) = 0:=by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (@du 59) (fun i => ?_) ?_
    · change (evalRingHom (i:ℝ)) _ = _
      rw [dq]; simpa using he i j
    · simpa using (Nat.lt_succ_of_le (tP j))
  have h2:aE (C u) X = 0:=by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (@du 17) (fun j => ?_) ?_
    · have H:=congrArg (evalRingHom u) (h1 j)
      rw [dq] at H
      change (evalRingHom (j:ℝ)) _ = _
      rw [dq]; simpa using H
    · simpa using (Nat.lt_succ_of_le (tQ u))
  have H:=congrArg (evalRingHom q) h2
  rw [dq] at H; simpa using H
end Grid
lemma ia (u q:ℝ) :
    dG u (num u q) (q * dif u q ^ 2) (den u q) = 0:=Grid.expanded_zero u q
lemma kY (u q L M:ℝ) (hd:den u q ≠ 0)
    (hl:L*den u q=num u q) (hm:M*den u q^2=q*dif u q^2):mb u L M = 0:=by
  apply (mul_eq_zero.mp _).resolve_right (pow_ne_zero 6 hd)
  rw [mc _ _ _ _ _ _ hl hm,ia]
noncomputable def ratioA (p A C:Plane):ℝ:=rad p C / rad p A
def Equil (p A B C:Plane):Prop:=
  ds p A ≠ 0/\ds p B ≠ 0/\ds p C ≠ 0/\
  (p.1-A.1)/rad p A^3+(p.1-B.1)/rad p B^3+(p.1-C.1)/rad p C^3 = 0/\
  (p.2-A.2)/rad p A^3+(p.2-B.2)/rad p B^3+(p.2-C.2)/rad p C^3 = 0
lemma kk {p A B C:Plane} (e:Equil p A B C) :
    Balance p A B C (ratioA p A C) (ratioA p B C):=by
  obtain ⟨eA,eB,eC,ex,ey⟩:=e
  have rp (X:Plane) (hX:ds p X ≠ 0):0 < rad p X:=by
    apply Real.sqrt_pos.mpr
    exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne hX.symm
  have ha:=rp A eA
  have hb:=rp B eB
  have hc:=rp C eC
  unfold ratioA
  refine ⟨div_pos hc ha,div_pos hc hb,by rw [← iV]; positivity,?_,?_,?_,?_⟩
  · rw [← iV,← iV]; field_simp
  · rw [← iV,← iV]; field_simp
  · calc _ = rad p C^3 * ((p.1-A.1)/rad p A^3+(p.1-B.1)/rad p B^3+(p.1-C.1)/rad p C^3):=by field_simp
         _ = 0:=by rw [ex,mul_zero]
  · calc _ = rad p C^3 * ((p.2-A.2)/rad p A^3+(p.2-B.2)/rad p B^3+(p.2-C.2)/rad p C^3):=by field_simp
         _ = 0:=by rw [ey,mul_zero]
noncomputable def shapeL (A B C:Plane):=(ds B C+ds A C) / ds A B
noncomputable def shapeJ (A B C:Plane):=(ds B C-ds A C) / ds A B
lemma Balance.shape {p A B C:Plane} {a b:ℝ} (e:Balance p A B C a b)
    (hAB:0 < ds A B) :
    0 < den (a+b) ((a-b)^2)/\
    shapeL A B C * den (a+b) ((a-b)^2) = num (a+b) ((a-b)^2)/\
    shapeJ A B C * den (a+b) ((a-b)^2) = (a-b)*dif (a+b) ((a-b)^2):=by
  obtain ⟨h0,h1,h2⟩:=e.sides
  have hp:=e.posc
  have ha:=e.posa
  have hb:=e.posb
  rw [lN,lP,lO]
  have hw:0 < bl a b 1:=(mul_pos_iff_of_pos_left hp).mp (h0 ▸ (by positivity))
  refine ⟨by positivity,?_,?_⟩
  · unfold shapeL; field_simp
    apply mul_left_cancel₀ hp.ne'
    linear_combination (ds B C+ds A C)*(-h0)+ds A B*(h1+h2)
  · unfold shapeJ; field_simp
    apply mul_left_cancel₀ hp.ne'
    linear_combination (ds B C-ds A C)*(-h0)+ds A B*(h1-h2)
lemma Balance.eliminant {p A B C:Plane} {a b:ℝ} (e:Balance p A B C a b)
    (hAB:0 < ds A B):mb (a+b) (shapeL A B C) ((shapeJ A B C)^2) = 0:=by
  obtain ⟨hd,hL,hJ⟩:=e.shape hAB
  apply kY _ _ _ _ hd.ne' hL
  rw [← mul_pow,hJ,mul_pow]
lemma gU {u q r L:ℝ} (hu:1 < u) (hq:0 ≤ q) (hr:0 ≤ r)
    (hq':u^2*q ≤ 1) (hr':u^2*r ≤ 1)
    (h:L * den u q = num u q) (h':L * den u r = num u r):q = r:=by
  rcases lt_trichotomy q r with hqr | hqr | hrq
  · have hlt:=fe _ _ _ hu hq hr hq' hr' hqr
    rw [← h,← h'] at hlt; linarith only [show L*den u r*den u q = L*den u q*den u r by ring,hlt]
  · exact hqr
  · have hlt:=fe _ _ _ hu hr hq hr' hq' hrq
    rw [← h,← h'] at hlt; linarith only [show L*den u r*den u q = L*den u q*den u r by ring,hlt]
lemma lQ {p p' A B C:Plane} {a b a' b':ℝ}
    (hAB:0 < ds A B) (e:Balance p A B C a b) (e':Balance p' A B C a' b')
    (hs:a+b = a'+b') (hJ:shapeJ A B C ≠ 0):p=p':=by
  obtain ⟨hd,hL,h⟩:=e.shape hAB
  obtain ⟨_,hL',h'⟩:=e'.shape hAB
  have he':=e'.diff_sq_bound
  rw [← hs] at hL' h' he'
  have hq:=gU (e.sum_gt_one hAB) (sq_nonneg _) (sq_nonneg _) e.diff_sq_bound he' hL hL'
  rw [← hq] at h'
  have hn:dif (a+b) ((a-b)^2) ≠ 0:=by
    intro hz; rw [hz,mul_zero] at h; exact mul_ne_zero hJ hd.ne' h
  have hh:=mul_right_cancel₀ hn (h.symm.trans h')
  have aa:a = a':=by linarith
  have bb:b = b':=by linarith
  subst a'; subst b'; exact e.unique_point e'
lemma lc {A B C:Plane} (hc:0 < ds A B) (ha:0 < ds B C) (hb:0 < ds A C)
    (h₁:ds B C ≤ ds A B) (h₂:ds A C ≤ ds A B) :
    ∃ x v:ℝ,0 ≤ x/\x ≤ 1/\0 ≤ v/\v ≤ 1/\
      shapeL A B C = (1+x^2+v*(3-2*x-x^2))/2/\(shapeJ A B C)^2=x^2:=by
  let aa:=ds B C / ds A B
  let bb:=ds A C / ds A B
  let x:=|aa-bb|
  have hap:0 < aa:=div_pos ha hc
  have hbp:0 < bb:=div_pos hb hc
  have ha1:aa ≤ 1:=(div_le_one hc).mpr h₁
  have hb1:bb ≤ 1:=(div_le_one hc).mpr h₂
  have hx:0 ≤ x:=abs_nonneg _
  have hx1:x < 1:=abs_lt.mpr ⟨by linarith,by linarith⟩
  have hh:aa+bb+x ≤ 2:=by
    dsimp only [x]; rcases le_total aa bb with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have hs:x^2=(aa-bb)^2:=sq_abs _
  have hl:shapeL A B C = aa+bb:=by unfold shapeL aa bb; ring
  have hj:shapeJ A B C = aa-bb:=by unfold shapeJ aa bb; ring
  have tA:0 ≤ 2*(aa+bb)-1-x^2:=by
    rw [hs]; dsimp only [aa,bb]
    have he:(2*(ds B C / ds A B+ds A C / ds A B)-1-(ds B C/ds A B-ds A C/ds A B)^2)*ds A B^2 =
        4*((A.1-C.1)*(B.2-C.2)-(A.2-C.2)*(B.1-C.1))^2:=by
      field_simp; unfold ds; ring
    apply nonneg_of_mul_nonneg_left (b:=ds A B^2) _ (by positivity)
    rw [he]; positivity
  have hd:0 < 3-2*x-x^2:=by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 3+x by linarith)]
  let v:=(2*(aa+bb)-1-x^2)/(3-2*x-x^2)
  refine ⟨x,v,hx,hx1.le,div_nonneg tA hd.le,(div_le_one hd).mpr (by linarith),?_,?_⟩
  · rw [hl]; dsimp only [v]; rw [div_mul_cancel₀ _ hd.ne']; ring
  · rw [hj,hs]
abbrev aj:=Array (Array ℤ)
def aC (p:aj) (i j:ℕ):ℤ:=(p[i]?.getD #[])[j]?.getD 0
def mon (d i:ℕ) (x y:ℝ):ℝ:=x^i*y^(d-i)
def aM (p:aj) (x y v w:ℝ):ℝ:=
  ∑ i:Fin 11,∑ j:Fin 6,(aC p i j:ℝ) * mon 10 i x y * mon 5 j v w
def tx (m p:aj):aj:=Array.ofFn fun i:Fin 11 => Array.ofFn fun j:Fin 6 =>
  (List.ofFn (fun k:Fin 11 => aC m i k * aC p k j)).sum
def ty (m p:aj):aj:=Array.ofFn fun i:Fin 11 => Array.ofFn fun j:Fin 6 =>
  (List.ofFn (fun k:Fin 6 => aC m j k * aC p i k)).sum
lemma lK (m p:aj) (i:Fin 11) (j:Fin 6) :
    aC (tx m p) i j = ∑ k:Fin 11,aC m i k * aC p k j:=by
  simp [tx,aC,i.isLt,j.isLt,Fin.sum_univ_succ]
lemma lJ (m p:aj) (i:Fin 11) (j:Fin 6) :
    aC (ty m p) i j = ∑ k:Fin 6,aC m j k * aC p i k:=by
  simp [ty,aC,i.isLt,j.isLt,Fin.sum_univ_succ]
lemma nQ (m p:aj) (x y v w X Y:ℝ)
    (h:∀ k:Fin 11,mon 10 k X Y = ∑ i:Fin 11,(aC m i k:ℝ)*mon 10 i x y) :
    aM p X Y v w = aM (tx m p) x y v w:=by
  unfold aM
  simp_rw [h,lK,Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]; enter [2,j]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _; ring
lemma nP (m p:aj) (x y v w V W:ℝ)
    (h:∀ k:Fin 6,mon 5 k V W = ∑ i:Fin 6,(aC m i k:ℝ)*mon 5 i v w) :
    aM p x y V W = aM (ty m p) x y v w:=by
  unfold aM
  simp_rw [h,lJ,Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _; ring
inductive Mark where
  | up | down | both
  deriving DecidableEq

def u (n:Nat):List Mark:=List.replicate n .up
def d (n:Nat):List Mark:=List.replicate n .down
def b (n:Nat):List Mark:=List.replicate n .both
def Mark.fits:Mark->ℝ->Prop
  | .up,c => 0 ≤ c
  | .down,c => c ≤ 0
  | .both,_ => True
def dR:List Mark->ℕ × ℕ
  | [] => (0,0)
  | m::ms =>
    let (p,n):=dR ms
    match m with
    | .up => (p,max n (p+1))
    | .down => (max p (n+1),n)
    | .both => (max p (n+1),max n (p+1))
noncomputable def signs (cs:List ℝ):=(cs.map SignType.sign).filter (· ≠ 0)
lemma lq {ms:List Mark} {cs:List ℝ}
    (h:List.Forall₂ Mark.fits ms cs) :
    ((signs cs).destutter' (· ≠ ·) 1).length ≤ (dR ms).1+1/\
    ((signs cs).destutter' (· ≠ ·) (-1)).length ≤ (dR ms).2+1:=by
  induction h with
  | nil => simp [signs,dR]
  | @cons m c ms cs hm h ih =>
    obtain ⟨hp,hn⟩:=ih
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hs:=sign_eq_neg_one_iff.mpr hc
      cases m <;> simp_all [signs,dR,Mark.fits] <;> first | (exfalso; linarith) | omega
    · cases m <;> simp_all [signs,dR] <;> omega
    · have hs:=sign_eq_one_iff.mpr hc
      cases m <;> simp_all [signs,dR,Mark.fits] <;> first | (exfalso; linarith) | omega
lemma kZ (p:SignType) (cs:List SignType) :
    (cs.destutter (· ≠ ·)).length ≤ (cs.destutter' (· ≠ ·) p).length:=by
  cases cs with
  | nil => simp [List.destutter,List.destutter']
  | cons h t =>
    by_cases e:p=h
    · subst h; simp [List.destutter,List.destutter']
    · simp [List.destutter,List.destutter',e]
lemma kr (P:Polynomial ℝ) (ms:List Mark)
    (h:List.Forall₂ Mark.fits ms P.coeffList):P.signVariations ≤ (dR ms).1:=by
  have H:=(lq h).1
  have D:=kZ 1 (signs P.coeffList)
  change ((signs P.coeffList).destutter (· ≠ ·)).length-1 ≤ _
  omega
def gf (p:aj):Mark:=
  if ∀ i:Fin 11,∀ j:Fin 6,0 ≤ aC p i j then .up
  else if ∀ i:Fin 11,∀ j:Fin 6,aC p i j ≤ 0 then .down else .both
lemma mC (p:aj) (x y v w:ℝ) (hx:0 ≤ x) (hy:0 ≤ y)
    (hv:0 ≤ v) (hw:0 ≤ w):(gf p).fits (aM p x y v w):=by
  unfold gf
  split_ifs with h k
  · apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
    have hc:(0:ℝ) ≤ aC p i j:=by exact_mod_cast h i j
    unfold mon; positivity
  · apply Finset.sum_nonpos; intro i _; apply Finset.sum_nonpos; intro j _
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity)
    exact_mod_cast k i j
  · trivial
def sJ (ts:List aj):Prop:=∀ x y v w:ℝ,0 ≤ x->0 ≤ y->0 ≤ v->0 ≤ w->
  ∃ ms:List Mark,(dR ms).1 ≤ 4/\List.Forall₂ Mark.fits ms (ts.map (fun p => aM p x y v w))
lemma good_leaf (ts:List aj) (h:(dR (ts.map gf)).1 ≤ 4):sJ ts:=by
  intro x y v w hx hy hv hw
  refine ⟨ts.map gf,h,?_⟩
  clear h; induction ts with
  | nil => constructor
  | cons p ts ih => exact .cons (mC p x y v w hx hy hv hw) ih
def sH (f:ℕ->Bool):Bool:=f 0 && f 1 && f 2 && f 3 && f 4 && f 5
lemma qI (f:ℕ->Bool) (h:sH f = true) (i:Fin 6):f i = true:=by
  simp only [sH,Bool.and_eq_true] at h; fin_cases i <;> tauto
def my (f:ℕ->Bool):Bool:=f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9 && f 10
lemma lM (f:ℕ->Bool) (h:my f = true) (i:Fin 11):f i = true:=by
  simp only [my,Bool.and_eq_true] at h; fin_cases i <;> tauto
def ii:aj:=#[
  #[800,74752,2099432,16773992,51531712,53789312],
  #[8000,700352,18394416,138390800,400264544,392949888],
  #[45440,3275328,73736136,519737768,1395194784,1248294144],
  #[171520,9751936,177175200,1155241024,2835358240,2250819840],
  #[460288,20032768,284858400,1673631424,3659385376,2519778432],
  #[898048,29210112,323580672,1641517696,3072436224,1797850752],
  #[1230848,29788160,265763328,1088307200,1657713152,806611968],
  #[1114112,20062208,153182208,466847744,548827136,216213504],
  #[524288,8650752,54263808,116129792,101449728,31457280],
  #[0,2097152,8388608,12582912,8388608,2097152],
  #[0,0,0,0,0,0]]
def ig:aj:=#[
  #[24960,1746144,34945296,242945328,681252480,652929792],
  #[249600,16380544,307515616,2013453216,5319778624,4807033600],
  #[1331584,75190240,1247617616,7618877872,18642550720,15422294528],
  #[4662272,217466048,3053443392,17127597888,38157472960,28170331648],
  #[11389952,426235776,4994725312,25133999616,49775266496,32087691008],
  #[19841024,577091840,5694700288,24911659520,42450388736,23440590592],
  #[23926784,536970240,4559414272,16580573184,23393758208,10859555840],
  #[18513920,332619776,2476511232,7062994944,7934365696,3033776128],
  #[7340032,132775936,812908544,1715470336,1486618624,458620928],
  #[0,29360128,117440512,176160768,117440512,29360128],
  #[0,0,0,0,0,0]]
def dj:aj:=#[
  #[341248,17697920,264351112,1585859656,4037980352,3515408512],
  #[3412480,166318080,2338237424,13215579472,31726335456,26128043648],
  #[17226496,740055808,9423479784,49907342344,111293937952,84599128320],
  #[55912448,2033027072,22687131936,111281725376,227094373280,155871841536],
  #[123982848,3715487360,36018870944,160721170752,294283449248,178889095808],
  #[190441472,4570406912,39067979520,155029639808,248213755904,131311983744],
  #[192569344,3689787904,28812011520,98691268096,134068532224,60692057088],
  #[107569152,1796454400,13652021248,38905350144,43502608384,16560394240],
  #[6651904,408420352,3446857728,7956570112,7172988928,2261508096],
  #[-28311552,-36700160,136314880,346030080,277872640,76546048],
  #[-8388608,-41943040,-83886080,-83886080,-41943040,-8388608]]
def dQ:aj:=#[
  #[2669376,101502624,1166685120,6008905056,13866265344,10739197440],
  #[26693760,956255744,10381944704,50404610688,109697819264,80838826496],
  #[127706944,4074642336,40753494848,187683651424,382470744192,263842279424],
  #[381005312,10333967552,92658576384,404218554816,765161228416,486646457344],
  #[747627520,16629009792,133238420864,549003583616,955821267584,552840168960],
  #[945511424,16359787776,121884497152,477169706240,756377580288,393322213888],
  #[632818688,7673198592,64237622272,250869642240,361773191168,168100791296],
  #[-76836864,-1914191872,9658880000,61521301504,86793379840,36768313344],
  #[-551518208,-4848599040,-9991241728,-6397313024,542294016,1245446144],
  #[-441974784,-2693267456,-6353321984,-7320109056,-4143448064,-925368320],
  #[-117440512,-587202560,-1174405120,-1174405120,-587202560,-117440512]]
def di:aj:=#[
  #[12921952,350051120,3093174496,13575408016,28708684928,18796314880],
  #[129219520,3310216960,27740981952,114789613120,228630900160,144447889152],
  #[578163296,13064707376,101407854880,408471225104,775805367488,472379766784],
  #[1524037888,27931432864,193275644160,784846630688,1445506417344,849027120640],
  #[2367027712,29973316032,180030640448,831082834496,1557821305280,893495546112],
  #[1549187584,-1769270912,-7868656768,349101731200,871470998656,521641128704],
  #[-1764261376,-53908644352,-231932881920,-235788518400,52216285696,108216305152],
  #[-5476354048,-79839492096,-291458766848,-419686803456,-256973504512,-54382329856],
  #[-6122168320,-59565801472,-183205216256,-253442523136,-164921761792,-41240821760],
  #[-3492806656,-23892590592,-60642295808,-73499410432,-43178262528,-9921363968],
  #[-834666496,-4173332480,-8346664960,-8346664960,-4173332480,-834666496]]
def bH:aj:=#[
  #[37306592,626601952,3657459488,12930977312,28126955008,11461697024],
  #[373065920,5972640192,33368920768,110762737472,223505639808,95162616832],
  #[1454033504,17892958496,79855449504,290019959648,637262085248,289726298112],
  #[2678685952,7582995328,-69638817408,31758651520,623553682816,356008768512],
  #[98530176,-97161231296,-755564154752,-1418263570368,-721918300544,-69454547456],
  #[-11840392448,-325338009344,-1842175580160,-3559913413376,-2770422065408,-767852061696],
  #[-31331894272,-543912080128,-2487553022208,-4502134514944,-3561925916416,-1034764237824],
  #[-44141927424,-552545244160,-2084348710912,-3391147057152,-2518719321088,-703517658112],
  #[-37552144384,-346693070848,-1079510667264,-1533895020544,-1028269600768,-264744321024],
  #[-18316001280,-124821176320,-316124692480,-382607032320,-224544686080,-51557171200],
  #[-3980394496,-19901972480,-39803944960,-39803944960,-19901972480,-3980394496]]
def eV:aj:=#[
  #[39602144,-327535856,-6941302432,-27633453136,-28433121920,-31817284864],
  #[396021440,-2924994176,-61031383360,-234950229952,-245354164928,-231070647040],
  #[295575008,-45471057296,-448057042720,-1347608097904,-1407243561152,-896476125184],
  #[-7139914496,-280021105376,-2029440915456,-5125064741216,-5191703805248,-2402599123968],
  #[-39070176512,-928524061408,-5544449940992,-12425618708576,-11924666037568,-4540310275328],
  #[-107849615360,-1921266965632,-9675301752320,-19534617203072,-17456612369152,-5886884072192],
  #[-187755094016,-2620793588352,-11163803424640,-20212538209664,-16583059967616,-5101286688256],
  #[-215992088576,-2372286863872,-8529460665344,-13668374134784,-10157553286144,-2862345041408],
  #[-160993392640,-1379081529344,-4154801391616,-5799848925184,-3846652829696,-983517159424],
  #[-71028047872,-468851589120,-1165125877760,-1392548577280,-809985638400,-184739397632],
  #[-14230749184,-71153745920,-142307491840,-142307491840,-71153745920,-14230749184]]
def ie:aj:=#[
  #[-169209056,-5806986880,-45824140832,-145965505664,-164750195200,-105862572032],
  #[-1692090560,-54762574400,-412627852224,-1259372326976,-1402788772352,-815583943680],
  #[-13658745184,-339741426880,-2242358591776,-6025257812416,-6422247755776,-3146892866560],
  #[-68659788032,-1390234078400,-8083139591808,-19118526067904,-19185042434048,-7939584351744],
  #[-222424896640,-3769590841792,-19360693241856,-41062074797248,-38445493471744,-13937947760640],
  #[-487020833024,-6939147574784,-31263748948736,-59935133597696,-51950451745280,-17024540831744],
  #[-737005067776,-8765134706176,-34336978644480,-59307599142400,-47188565128192,-14189814991872],
  #[-766276502528,-7508745004544,-25367681839104,-39082047128576,-28264646245376,-7807812453888],
  #[-526112806912,-4183942721536,-12071367995392,-16371575726080,-10634254317568,-2676216672256],
  #[-215976312832,-1373566304256,-3334502088704,-3921871568896,-2254620524544,-509661052928],
  #[-40447770624,-202238853120,-404477706240,-404477706240,-202238853120,-40447770624]]
def ic:aj:=#[
  #[-995183064,-19429212456,-120829324248,-335215601928,-329827597632,-158739477120],
  #[-9951830640,-184656593136,-1098998710032,-2923383463920,-2865689851872,-1278148245888],
  #[-62821735512,-1059484274136,-5777023000920,-13842672279288,-13245194267424,-5280343544832],
  #[-263729948736,-4035399152256,-20107329747360,-43277811576768,-39766940570208,-14288070996480],
  #[-757639829952,-10381261309872,-46988956947840,-91987719553392,-80175282304608,-26528419191936],
  #[-1522382716416,-18363194457600,-74651672848704,-133628620979712,-109314949288512,-33757328342400],
  #[-2152567154688,-22463352596928,-81081308569920,-132249781886016,-100510654464960,-29031395706624],
  #[-2110175230464,-18733197400320,-59440429115904,-87543688427520,-61148002956288,-16421721474816],
  #[-1371704916480,-10197207058944,-28155109459968,-36999135191040,-23463245655552,-5793717782016],
  #[-533927755776,-3277750370304,-7771723923456,-8987947106304,-5102085144576,-1142039347200],
  #[-94692704256,-473463521280,-946927042560,-946927042560,-473463521280,-94692704256]]
def ib:aj:=#[
  #[-2697212752,-37745129072,-197608143376,-490906848688,-388693131968,-120208024576],
  #[-26972127520,-361278580512,-1813257586784,-4322471076256,-3504958766016,-1060515585152],
  #[-163750718640,-2115577194704,-9907262430000,-21362479335504,-17669172629312,-5326333945344],
  #[-662674688640,-8208799874880,-35876331515712,-70224838107072,-57893735490624,-17418043309824],
  #[-1842645593696,-21320732824416,-86328083465248,-155681369527712,-124994226301056,-37108812739072],
  #[-3590954890560,-37772274309952,-139913671118784,-233644278957888,-179450395566592,-51790724236416],
  #[-4923833508224,-46026175422208,-154050985149440,-237331120854272,-171874654016128,-47492176397312],
  #[-4673129961216,-38109149676544,-114052497634816,-160692622983168,-108298701961984,-28222556898304],
  #[-2933229883392,-20556101153792,-54469346746368,-69403732150272,-42957679259648,-10400422585344],
  #[-1099008933888,-6538979426304,-15165828366336,-17253697880064,-9670783696896,-2142943690752],
  #[-186830028800,-934150144000,-1868300288000,-1868300288000,-934150144000,-186830028800]]
def bF:aj:=#[
  #[-4230843576,-39425251224,-178634227416,-427963638840,-208422220224,32203155072],
  #[-42308435760,-382071823344,-1653297307536,-3780977565552,-2099047800096,75739553664],
  #[-271984921848,-2651909663064,-10848929885880,-21658387896504,-14548866295008,-2139900321408],
  #[-1160476916544,-11801385079104,-45991311207456,-82898011586176,-60645320993888,-14138268156928],
  #[-3330718347456,-33240546257088,-122155378038048,-204626636797312,-151739307884768,-40051925018752],
  #[-6580760136192,-61597160394240,-210331321150464,-329877358763136,-239017929296640,-64640479106688],
  #[-9027902155264,-76873794522752,-240720697725184,-352175235905024,-243991006654720,-64690576107392],
  #[-8486630377984,-64393317136640,-182960964487168,-247577289219584,-161411801634304,-40888790143232],
  #[-5233587343872,-34876697465856,-89086338247680,-110334703386624,-66749245174272,-15857769913344],
  #[-1913475051520,-11085478516736,-25207163551744,-28243370070016,-15639788294144,-3431578310656],
  #[-315407958016,-1577039790080,-3154079580160,-3154079580160,-1577039790080,-315407958016]]
def aL:aj:=#[
  #[-1755851200,17888838496,66250314368,3625041440,216652382656,235144164608],
  #[-17558512000,161109655296,621872960512,161500960256,1593617528064,1712062685824],
  #[-211495111744,-857770224352,-3091830439680,-8023690415392,-1865026717888,3277751903232],
  #[-1270556605952,-9961141441856,-35596585659648,-62520631984064,-40110931452800,-5076775582080],
  #[-4317859172096,-37423807910400,-127696606867264,-203855383341440,-142413024885312,-33535283199232],
  #[-9299294555648,-78806576542976,-252288921505920,-377524281835136,-262118272244096,-67478825534592],
  #[-13316169242752,-104985107007040,-311344766066112,-437061917572288,-292542044503744,-75155955233280],
  #[-12738947041792,-91098876392064,-247859454961664,-324274012388608,-205670430251520,-50895943474304],
  #[-7864764640768,-50285572595200,-124515807553536,-150481633497088,-89234311510528,-20847677612544],
  #[-2845643937792,-16129171234816,-36060245561344,-39862148653056,-21832025872384,-4746595483648],
  #[-460057411584,-2300287057920,-4600574115840,-4600574115840,-2300287057920,-460057411584]]
def bp:aj:=#[
  #[11509865952,180843787680,614467195776,781972925568,721820402880,374686384896],
  #[115098659520,1726241571520,5807632463872,7484717796096,6335980188544,2979122834560],
  #[332539566896,5380618741920,17338653364560,20736392227040,16791167987328,8162338990464],
  #[-102051293312,3301151081440,7586970561984,-1722878957088,-457406492032,5205226039808],
  #[-3093196613424,-22361401424896,-77546267426992,-132200252766880,-94924879500096,-21165365757056],
  #[-9395831654432,-73715517740832,-229382387892576,-340430157728096,-235457797579392,-60133722033024],
  #[-15429557178432,-114992752214336,-329476076289728,-452382267162688,-298153565231104,-75684179322240],
  #[-15716936911232,-107546002336512,-283598937406720,-362510307391488,-225823127352704,-55082691942656],
  #[-9968215014400,-61758458200704,-149314028557824,-177073486613248,-103397645283840,-23847944042112],
  #[-3629983105024,-20231158359552,-44624802387968,-48787288056832,-26474886862848,-5711225939456],
  #[-582827294720,-2914136473600,-5828272947200,-5828272947200,-2914136473600,-582827294720]]
def bd:aj:=#[
  #[42381559296,466422862464,1408032736128,1683076474368,1069650793728,367391278080],
  #[423815592960,4494551913984,13446744679680,16280677267200,10088207786496,3162375716352],
  #[1679475382080,17042420186496,49261690522880,57942140947968,33981366972480,9881536645376],
  #[3264228825600,31303706712192,83488063988736,87660151178752,43619386763264,11332574889856],
  #[2150941649792,19510726558720,34781218784000,1387070147328,-25359410769024,-9375211572480],
  #[-4313145812736,-34345536822528,-124322668146176,-213852070553088,-166275807425280,-46727391216896],
  #[-12723083133888,-93599822129664,-271232225586816,-380175323555072,-256589182309312,-66769345345280],
  #[-15454151604992,-103537207574656,-270003422778368,-343346205722368,-213560215383296,-52134376469632],
  #[-10549980423936,-64135871805696,-152926563900928,-179464265107968,-103942423616256,-23818831027456],
  #[-3962783072256,-21840559398912,-47734406873088,-51787694948352,-27920491511808,-5989427109888],
  #[-641784168448,-3208920842240,-6417841684480,-6417841684480,-3208920842240,-641784168448]]
def av:aj:=#[
  #[92328005296,834116165792,2248733456464,2401762540960,1113131122496,217633633024],
  #[923280052960,8092844231712,21713333064800,23711567240608,11365311619584,2192978301824],
  #[3905748426544,32688908411200,85428996537744,92135414070208,43251522568384,7749851816064],
  #[9087266141312,71090977804064,176011305145920,179443325397152,76316425201280,10864568973696],
  #[12029471735840,85002322766208,187875535385824,160153451232320,42464550146880,-2796966272384],
  #[6999523995584,38486704485440,46681382276928,-29351912418496,-76949564359936,-32406316699008],
  #[-3913104341216,-38294584051424,-140912314262496,-234856419522848,-180020302161344,-51694717190784],
  #[-10866789476480,-75298754650752,-203357000559616,-267302276063744,-171394621669248,-43017380990848],
  #[-9016118347136,-54875558514560,-131208675215616,-154533858030848,-89863332737408,-20678709754752],
  #[-3656191193088,-20072760885248,-43729131610112,-47312741449728,-25448175644672,-5447996112896],
  #[-611238758400,-3056193792000,-6112387584000,-6112387584000,-3056193792000,-611238758400]]
def ax:aj:=#[
  #[153296194720,1190705879360,2888965119712,2729434154944,885700889984,7731470848],
  #[1532961947200,11624242189760,28212913382464,27613403478976,10134385399808,642010398976],
  #[6653043205088,48491814349888,115552113475616,113383172022080,42986834323072,3315392200448],
  #[16433258907904,113131011289792,259362215093376,247146570767808,90083742359552,5599484394752],
  #[24969015493312,158806612580480,340037440311616,298791004545792,91042727718528,-1549866875136],
  #[22763511101056,128262794252672,238332649508224,161228173501312,8229516416000,-20165672934656],
  #[9646540393600,38847199051776,28146250509824,-56376440468736,-89728230044288,-34406197723904],
  #[-2635542060032,-28697107513600,-99940672781312,-154618677917184,-111026057244672,-30286486655232],
  #[-5585731560448,-35778121950464,-89128327478272,-108573566336512,-64945980237824,-15308350989568],
  #[-2754300204032,-15244102344704,-33433407338496,-36378609987584,-19661906318336,-4226901528576],
  #[-496274407424,-2481372037120,-4962744074240,-4962744074240,-2481372037120,-496274407424]]
def ap:aj:=#[
  #[208907710224,1430971618320,3155607596856,2648476229784,552025256256,-162912953472],
  #[2089077102240,14052094138400,31164523488272,27499025031984,7579486852256,-718069518976],
  #[9181509932768,59837839154960,131304073320136,117938075222840,36357959180576,-932472721280],
  #[23314229008384,145218444527200,310367797935264,276475571758368,87688351690592,-323772020608],
  #[37440070406552,219599571485624,448789469204424,384766085672008,115756740054816,-2379467071360],
  #[38627197592464,209125816099408,396914405035856,310016914653424,73330159219552,-10270992792832],
  #[24148891149896,115609471909304,188295747496440,108237265875304,-6584837077920,-17986936216192],
  #[6877986386272,22787453723968,10844998694400,-36105743094720,-47986599308128,-16945324856704],
  #[-1266545989984,-12421978023424,-38808333275072,-54558591584512,-36047365487584,-9141675144704],
  #[-1527192476672,-8785610444672,-19870517011968,-22169813134592,-12234554628608,-2676840537984],
  #[-331535620096,-1657678100480,-3315356200960,-3315356200960,-1657678100480,-331535620096]]
def ak:aj:=#[
  #[241605213792,1488286962048,3020738576496,2290787314512,279411730176,-237318756096],
  #[2416052137920,14696029025088,30148499561760,24367775669088,5103402440640,-1395850553856],
  #[10693468931616,63521054141568,129876312496368,108401809639248,28125013845696,-3228068507136],
  #[27562500142848,158227853707968,318476006824128,268418302153536,77047227810624,-3560421083904],
  #[45522872885424,250005785271888,489318543595728,408217638386544,121378013665344,-2003993511936],
  #[49620938980896,257872774448544,483730308785952,390136788914400,112705001839680,-1953313756416],
  #[35073243168048,169891546058448,298509919284048,223194142510320,55105685057856,-4396841058816],
  #[14732041812288,64287040827264,99538355114496,59625755415936,4124399736000,-5517999580416],
  #[2623792411584,8431799111424,5952255114624,-6496105208832,-10240741373760,-3600387750144],
  #[-341192183808,-2568435065088,-6861818422272,-8586766714368,-5155857503232,-1203666329856],
  #[-164641720320,-823208601600,-1646417203200,-1646417203200,-823208601600,-164641720320]]
def al:aj:=#[
  #[241456905056,1361929738192,2584127427272,1824776822936,141727621696,-219394607104],
  #[2414569050560,13516200573312,26027583671536,19766469438032,3472371656352,-1368145632896],
  #[10732723215696,59102736426496,114161743440632,90535830074280,21425813660896,-3318286183552],
  #[27912128512128,150030569056608,287909994824928,233863880161824,64708406041632,-3363919839744],
  #[46852849798408,244126644630072,461558069826104,378505482951016,114714241271520,493033314944],
  #[52606339818288,264088337363312,488138693062192,399248208748752,127467123766496,4875610534912],
  #[39392845576312,189433536336008,339642106655560,273753868582744,89364361680032,5211908993152],
  #[18824010604704,86137911676736,148329784357376,116004121448640,37450483508576,2462245345280],
  #[5082932402400,21857781040000,35440847447744,26005180127232,7704280059232,365098742144],
  #[510948731136,1935553595520,2632727070720,1394346950400,77983415040,-108241329024],
  #[-34811181056,-174055905280,-348111810560,-348111810560,-174055905280,-34811181056]]
def am:aj:=#[
  #[210736514208,1107881381472,2000917262496,1368773941152,113502932160,-151498613760],
  #[2107365142080,11042681274432,20295633292224,14952026054208,2657386757376,-934322136960],
  #[9393405879648,48732871325088,90298079346720,69860816352480,16811143942656,-2091058508544],
  #[24570483627264,125492107437696,232726706514816,186072790401664,53112700625792,-1155007071488],
  #[41666342085408,208548133509792,384899917868640,314582170106464,100353737032832,3789693370624],
  #[47626219278528,232828869113280,425867227563456,353180086900032,121956522646656,9441013475328],
  #[36833278533152,175557718826848,317456990603360,265969843101216,97635927329280,10398634537728],
  #[18731275131776,87082469641216,155688805145600,131662769581824,50932626632832,6607467687168],
  #[5807998553280,26463475255296,47014094901888,40341418706688,16454460962496,2471660455680],
  #[917182473344,4167773268352,7499268339968,6662990143232,2913355973248,499043374976],
  #[40764087296,203820436480,407640872960,407640872960,203820436480,40764087296]]
def au:aj:=#[
  #[161607185576,805782861640,1411931659352,973840041080,127109953216,-78974104576],
  #[1616071855760,8059330660560,14385495345424,10614583647344,2230593045024,-441754061696],
  #[7217502699368,35823867625592,64678816538904,50084014051304,13342423871072,-669138567552],
  #[18954297056704,93266665494688,169429537625760,135991805814112,41994850501792,1120213875456],
  #[32364750106648,157421639810232,286657757898632,236558191186120,81010158144864,6052835153792],
  #[37428370553104,179658761082832,327196777872336,276209014283632,102322930256224,11080303315200],
  #[29531488133240,139889036245256,254698547763912,219435255402968,86673980577056,11579724825984],
  #[15559829700128,72914799372864,133011695235328,117042083589824,48909130464480,7523772437248],
  #[5159438700512,24080546410112,44299540989120,40009731511808,17645832194144,3014533961856],
  #[943356059904,4457008343168,8394472773632,7874928860928,3677692474112,683584103552],
  #[67138400256,335692001280,671384002560,671384002560,335692001280,67138400256]]
def bc:aj:=#[
  #[109227603312,525101119248,908828186448,651508148016,130810514304,-27742963200],
  #[1092276033120,5265035790688,9276780600544,7029721557024,1827954635584,-97746078464],
  #[4885167657488,23530226743152,41997290801008,33207213472208,10117898310336,262916553472],
  #[12866716465024,61767449689024,111271430410560,91016161178432,30954692799552,2309228807680],
  #[22079171588688,105456421455344,191285085584816,160935094716880,59445164439232,6417905440512],
  #[25741948447456,122249653414752,223017100473824,192314574249760,75866913141696,10061734398464],
  #[20583826330224,97268706036880,178518598166032,157535300909872,65670538746432,9968956295936],
  #[11089690778944,52287806107776,96763134470144,87420037474688,38253442075328,6398423741952],
  #[3821071246784,18083226723072,33915264499072,31457145626624,14396048414400,2592011810560],
  #[749780512256,3603476126976,6916099385344,6625246516736,3167196824064,604354077952],
  #[61947810304,309739051520,619478103040,619478103040,309739051520,61947810304]]
def bs:aj:=#[
  #[65110937352,306259589784,531334335768,402261356040,110003937024,-2071735680],
  #[651109373520,3075459295824,5421589816080,4280759519856,1343044012896,59524386816],
  #[2915298189336,13797422589672,24635196421416,20129347373304,6966317398176,590042045952],
  #[7695760550208,36435991024416,65740642828512,55289897244768,20623047588960,2333562698496],
  #[13255562691224,62725852033000,114202536514472,98498558699384,39015120889504,5248809362816],
  #[15547278344976,73525714232016,135011088178704,119142382170096,49617973854624,7508243976192],
  #[12549978835560,59373840485400,110016032830296,99226425678216,43150222398816,7115967901056],
  #[6863590169056,32563809401024,60999056276992,56237667477568,25415452882976,4476622450432],
  #[2422808087136,11580579206400,22008993773760,20771586954240,9724468977120,1804104677376],
  #[494932106880,2402538971136,4660834815744,4516591689216,2186174281344,422810543616],
  #[43911804032,219559020160,439118040320,439118040320,219559020160,43911804032]]
def gr:aj:=#[
  #[34184079232,159247987328,279826945408,224459363968,75509444864,5813118208],
  #[341840792320,1600261479168,2849828159744,2355328802560,853015080960,89093751296],
  #[1531950224512,7197120623488,12965307080832,10995134436736,4223079002368,528081247488],
  #[4051422780416,19084841788928,34733031292416,30133212448256,12149584272896,1715984108544],
  #[6999254259584,33047361998976,60715659969664,53774977036160,22596150861312,3488726055424],
  #[8247307875584,39039103504640,72396159104256,65372572234496,28476541796864,4708333037568],
  #[6704238794368,31846871998336,59645132501376,54876192856192,24683282229760,4309588670976],
  #[3705839824384,17700779458560,33526907678720,31431186832384,14555569340928,2656350553088],
  #[1329608629504,6407265377536,12303279610368,11762332860928,5595845253376,1059135254784],
  #[278555137536,1361533869568,2660584102912,2598100466688,1267808415232,247313319424],
  #[25730423040,128652115200,257304230400,257304230400,128652115200,25730423040]]
def gq:aj:=#[
  #[15753310144,73362670208,131339531968,111090937984,42847410176,5486644096],
  #[157533101440,737229289088,1333909730944,1151406567808,462335591936,65142567424],
  #[706517408384,3320382429952,6066012459008,5333134039424,2217173379712,336186777728],
  #[1871344832512,8828495167744,16275117288960,14553107170560,6238118982656,1002978765824],
  #[3240935055040,15347963830016,28542334412224,25931918900352,11424014608896,1927401345792],
  #[3833007091840,18227366374016,34198303907200,31549521421696,14248561158656,2502984361984],
  #[3132825265792,14972643711360,28356050102912,26556322356096,12270942919936,2230852221184],
  #[1745453673472,8396533053440,16067768611840,15277969314816,7211496640512,1350216557568],
  #[633501261824,3074567913856,5954613698048,5751446229248,2769816710656,531917527424],
  #[134978065408,663218988544,1303095300096,1279752623104,628204973056,123306726912],
  #[12784463488,63922317440,127844634880,127844634880,63922317440,12784463488]]
def gp:aj:=#[
  #[6337428672,29692724736,54279073152,48009787392,20266110912,3180100608],
  #[63374286720,298256859776,549599233280,492636445440,212631196544,34711411328],
  #[284413341440,1344175162880,2495891419392,2265516571904,997992829952,168605856000],
  #[754323850240,3579797335552,6696675609600,6152135501824,2761814265856,480880888320],
  #[1309139593088,6239354391296,11759018591232,10929672030464,4994007886976,893139649536],
  #[1553055722752,7436403806464,14122686437376,13278399050752,6169075401472,1130014704384],
  #[1274884000256,6137237282048,11750296647936,11175634100480,5274907384064,987216649728],
  #[714634353664,3462452013568,6688120375296,6435885036544,3084045233152,588462912000],
  #[261579717056,1277568368384,2492408908416,2427613685504,1180375534016,229182105600],
  #[56396804992,278272603264,549122363136,541699519744,267138338176,52685383296],
  #[5430937856,27154689280,54309378560,54309378560,27154689280,5430937856]]
def go:aj:=#[
  #[2208139392,10448203776,19493935104,17868751104,8007815040,1392934656],
  #[22081393920,104877033216,196809314304,181937879040,82548978432,14624774400],
  #[99154973184,472717161984,892184980224,831658871040,381856583424,68820503808],
  #[263286331392,1260047198208,2391921626112,2248074826752,1044141911040,191227843584],
  #[457767730176,2199719642880,4200443711232,3980384984832,1869478756608,347585570304],
  #[544467412992,2627930093568,5049167377920,4824389005824,2290659187200,431974878720],
  #[448540756224,2175689428224,4207736556288,4054403247360,1945650757632,371835394560],
  #[252640035840,1232472431616,2400538460160,2333168762880,1131411692544,218948994048],
  #[93071366016,457101670656,897297090816,879994908672,431148397440,84420274944],
  #[20239279872,100206796032,198434385408,196455178752,97237986048,19249676544],
  #[1971489024,9857445120,19714890240,19714890240,9857445120,1971489024]]
def gn:aj:=#[
  #[659224320,3155278848,5996388096,5649347328,2634524160,485510400],
  #[6592243200,31646683648,60382773760,57187554816,26852306944,4993085440],
  #[29617111552,142617786880,273234888448,260158479616,122997883648,23073617152],
  #[78723055616,380309712896,731710172160,700482782208,333458621440,63099354112],
  #[137089913088,664571608832,1284294176000,1236329369344,592613080576,113096191488],
  #[163415442944,795169963520,1543865672192,1494716354048,721438330880,138833128448],
  #[135023177984,659744107776,1287317534464,1253714002176,609335942144,118218544640],
  #[76346334208,374777121792,735208239104,720424411136,352600921088,68953961472],
  #[28266373120,139491222784,275242722304,271444561408,133793981440,26367292672],
  #[6186276864,30714287104,60994379776,60560185344,30062995456,5969179648],
  #[607552768,3037763840,6075527680,6075527680,3037763840,607552768]]
def gm:aj:=#[
  #[166197312,804687360,1553277696,1493668224,715266240,136385664],
  #[1661973120,8064406400,15607572992,15055901184,7236843392,1386081920],
  #[7470112256,36331320320,70509467776,68241226112,32928768896,6335802496],
  #[19873543168,96895974400,188601137664,183162283520,88737335808,17153758720],
  #[34655574784,169419464832,330789487232,322406612096,156844747904,30463732992],
  #[41388438016,202921275904,397515016448,388901227264,190000318720,37081270016],
  #[34281898368,168611948416,331475728000,325574272384,159759662592,31331068160],
  #[19444919808,95971510784,189390061568,186790285312,92071830016,18145015296],
  #[7227544256,35809821056,70957597312,70289308160,34807387328,6893399680],
  #[1589492096,7909270656,15742161664,15665782016,7794701184,1551302272],
  #[157039232,785196160,1570392320,1570392320,785196160,157039232]]
def gl:aj:=#[
  #[34691584,169728512,331756288,323813632,157814528,30720256],
  #[346915840,1699771392,3327830528,3254021632,1589058048,310011392],
  #[1559885824,7655064064,15013468416,14708879104,7198180096,1407591168],
  #[4153106432,20416271360,40116925440,39384212480,19317201920,3786749952],
  #[7250612992,35709834496,70310225664,69177799936,34011195904,6684400128],
  #[8672932352,42801285632,84456089088,83289876992,41051967488,8089826304],
  #[7198347520,35602131712,70414487808,69614148352,34401622528,6798177792],
  #[4093266944,20293074944,40236404736,39883433984,19763618816,3916781568],
  #[1526125312,7585665280,15080977920,14990195200,7449491200,1480733952],
  #[336870912,1679166976,3347958784,3337583616,1663604224,331683328],
  #[33429248,167146240,334292480,334292480,167146240,33429248]]
def gk:aj:=#[
  #[5832576,28784256,56803200,56029824,27624192,5445888],
  #[58325760,288094976,569052416,561844992,277283840,54722048],
  #[262340224,1297055616,2564555904,2534736256,1252326144,247430400],
  #[698903552,3459140096,6846955008,6775059968,3351297536,662956032],
  #[1221320576,6051704960,11992848000,11881520000,5884712960,1165656576],
  #[1462764800,7257067776,14399965440,14285137664,7084826112,1405350912],
  #[1216028800,6041047936,12003551616,11924655232,5922703360,1176580608],
  #[692852224,3446957056,6859198464,6824375296,3394722304,675440640],
  #[258932992,1290199296,2571452928,2562492928,1276759296,254452992],
  #[57314816,286062080,571100160,570076160,284526080,56802816],
  #[5705984,28529920,57059840,57059840,28529920,5705984]]
def gj:aj:=#[
  #[758528,3768064,7486976,7437824,3694336,733952],
  #[7585280,37697024,74935296,74476544,37008896,7355904],
  #[34125568,169677568,337454592,335554048,166826752,33175296],
  #[90957824,452495360,900403200,895815680,445614080,88664064],
  #[159061504,791752192,1576393728,1569283072,781086208,155506176],
  #[190690304,949781504,1892222976,1884882944,938771456,187020288],
  #[158717440,791064064,1577081856,1572035584,783494656,156194304],
  #[90564608,451708928,901189632,898961408,448366592,89450496],
  #[33904384,169235200,337896960,337323520,168375040,33617664],
  #[7519744,37565952,75066368,75000832,37467648,7486976],
  #[750336,3751680,7503360,7503360,3751680,750336]]
def gi:aj:=#[
  #[71552,356992,712448,710912,354688,70784],
  #[715520,3570432,7126528,7112192,3548928,708352],
  #[3219584,16068224,32077056,32017664,15979136,3189888],
  #[8584192,42849280,85555200,85411840,42634240,8512512],
  #[15018752,74982656,149743104,149520896,74649344,14907648],
  #[18016768,89969152,179708928,179479552,89625088,17902080],
  #[15008000,74961152,149764608,149606912,74724608,14929152],
  #[8571904,42824704,85579776,85510144,42720256,8537088],
  #[3212672,16054400,32090880,32072960,16027520,3203712],
  #[713472,3566336,7130624,7128576,3563264,712448],
  #[71296,356480,712960,712960,356480,71296]]
def gh:aj:=#[
  #[4352,21760,43520,43520,21760,4352],
  #[43520,217600,435200,435200,217600,43520],
  #[195840,979200,1958400,1958400,979200,195840],
  #[522240,2611200,5222400,5222400,2611200,522240],
  #[913920,4569600,9139200,9139200,4569600,913920],
  #[1096704,5483520,10967040,10967040,5483520,1096704],
  #[913920,4569600,9139200,9139200,4569600,913920],
  #[522240,2611200,5222400,5222400,2611200,522240],
  #[195840,979200,1958400,1958400,979200,195840],
  #[43520,217600,435200,435200,217600,43520],
  #[4352,21760,43520,43520,21760,4352]]
def gg:aj:=#[
  #[128,640,1280,1280,640,128],
  #[1280,6400,12800,12800,6400,1280],
  #[5760,28800,57600,57600,28800,5760],
  #[15360,76800,153600,153600,76800,15360],
  #[26880,134400,268800,268800,134400,26880],
  #[32256,161280,322560,322560,161280,32256],
  #[26880,134400,268800,268800,134400,26880],
  #[15360,76800,153600,153600,76800,15360],
  #[5760,28800,57600,57600,28800,5760],
  #[1280,6400,12800,12800,6400,1280],
  #[128,640,1280,1280,640,128]]
def gJ:List aj:=[gg,gh,gi,gj,gk,gl,gm,gn,go,gp,gq,gr,bs,bc,au,am,al,ak,ap,ax,av,bd,bp,aL,bF,ib,ic,ie,eV,bH,di,dQ,dj,ig,ii]
def cf0 (L M:ℝ):ℝ:=32*((L^2-M)*(69984*L^3-26892*L^2-46980*L*M-20100*L+10125*M^2+22122*M+8125))
def cf1 (L M:ℝ):ℝ:=32*(2*(L^2-M)*(373248*L^3-27756*L^2-236952*L*M-190864*L+35775*M^2+103962*M+57275))
def cf2 (L M:ℝ):ℝ:=32*(3359232*L^5+1418148*L^4-6431076*L^3*M-2941956*L^3+183465*L^2*M^2-302850*L^2*M+822393*L^2+2792676*L*M^2+3131652*L*M-41600*L-327465*M^3-1130402*M^2-794361*M)
def cf3 (L M:ℝ):ℝ:=32*(4*(1866240*L^5+2982312*L^4-5800626*L^3*M-3474734*L^3+20601*L^2*M^2-2296848*L^2*M+1139751*L^2+3043074*L*M^2+4056206*L*M-148912*L-293001*M^3-1112440*M^2-899127*M))
def cf4 (L M:ℝ):ℝ:=32*(3732480*L^5+49321872*L^4-65852028*L^3*M-49947428*L^3-708858*L^2*M^2-54883584*L^2*M+21580922*L^2+42044700*L*M^2+60981604*L*M-4000992*L-3341222*M^3-13448400*M^2-11615642*M+53248)
def cf5 (L M:ℝ):ℝ:=32*(-4*(6998400*L^5-34344000*L^4+40245984*L^3*M+38818980*L^3+554445*L^2*M^2+52403184*L^2*M-20752545*L^2-29706396*L*M^2-43997628*L*M+4331284*L+1957407*M^3+8012008*M^2+6769245*M-193536))
def cf6 (L M:ℝ):ℝ:=32*(-100590336*L^5+297883440*L^4-357176412*L^3*M-429205692*L^3-3583170*L^2*M^2-609375732*L^2*M+250011054*L^2+281060508*L*M^2+395222492*L*M-56562912*L-15422318*M^3-60564924*M^2-41599614*M+5192704)
def cf7 (L M:ℝ):ℝ:=32*(-8*(24121152*L^5-69631812*L^4+90189693*L^3*M+127158561*L^3+476280*L^2*M^2+181072146*L^2*M-74274404*L^2-70645179*L*M^2-83525779*L*M+19102648*L+3190962*M^3+11010928*M^2+2372276*M-2618368))
def cf8 (L M:ℝ):ℝ:=32*(-3*(84680640*L^5-316344744*L^4+429540084*L^3*M+665898608*L^3+950913*L^2*M^2+969681480*L^2*M-384513517*L^2-324236396*L*M^2-242263136*L*M+117169352*L+11719383*M^3+29566880*M^2-37265355*M-18201856))
def cf9 (L M:ℝ):ℝ:=32*(-2*(123171840*L^5-733209192*L^4+986819544*L^3*M+1610252976*L^3+765909*L^2*M^2+2495071872*L^2*M-958421069*L^2-716147286*L*M^2-8729172*L*M+331543330*L+19985081*M^3+18420844*M^2-206977861*M-43327616))
def qH (L M:ℝ):ℝ:=32*(-180652032*L^5+1983415032*L^4-2547183132*L^3*M-4314311356*L^3-583335*L^2*M^2-7316939226*L^2*M+2843803161*L^2+1797468732*L*M^2-2092339932*L*M-923969928*L-37355973*M^3+58137234*M^2+834220899*M+39791168)
def qG (L M:ℝ):ℝ:=32*(-4*(25194240*L^5-568878552*L^4+688013190*L^3*M+1237351038*L^3+37665*L^2*M^2+2287597878*L^2*M-954814197*L^2-478601928*L*M^2+1447530867*L*M+164470669*L+7156053*M^3-33938641*M^2-277204266*M+50284512))
def qF (L M:ℝ):ℝ:=32*(-4*(10590912*L^5-544147524*L^4+621495153*L^3*M+1273541368*L^3+5940*L^2*M^2+2435392263*L^2*M-1128824908*L^2-430984512*L*M^2+2585944368*L*M-199725651*L+4477655*M^3-31104688*M^2-209955944*M+166633808))
def qE (L M:ℝ):ℝ:=32*(-4*(3265920*L^5-430714800*L^4+469233864*L^3*M+1238218856*L^3+432*L^2*M^2+2204600448*L^2*M-1097827648*L^2-326900355*L*M^2+3556202599*L*M-942098996*L+2270507*M^3-2512271*M^2+53759524*M+286440736))
def qD (L M:ℝ):ℝ:=32*(-4*(699840*L^5-281042460*L^4+295557417*L^3*M+1169179965*L^3+1694818674*L^2*M-762070107*L^2-207833889*L*M^2+3982525446*L*M-1914492229*L+920556*M^3+35710042*M^2+463482657*M+297846888))
def qC (L M:ℝ):ℝ:=32*(-8*(46656*L^5-75259692*L^4+77268087*L^3*M+527935007*L^3+551972691*L^2*M-87237177*L^2-54982719*L*M^2+1862733530*L*M-1375851171*L+145920*M^3+30664317*M^2+431504439*M+49632016))
def qB (L M:ℝ):ℝ:=32*(-23328*L^5+262698228*L^4-265783680*L^3*M-3503059924*L^3-2426612730*L^2*M-1795008493*L^2+191604564*L*M^2-11797409048*L*M+12341650512*L-279028*M^3-254976706*M^2-4341045887*M+1227757392)
def qA (L M:ℝ):ℝ:=32*(6*(15361164*L^4-15422400*L^3*M-428498224*L^3-186164058*L^2*M-575565553*L^2+11267696*L*M^2-1325904420*L*M+1862386740*L-7880*M^3-32408414*M^2-706214323*M+523660712))
def qz (L M:ℝ):ℝ:=32*(25443396*L^4-25463808*L^3*M-1630480128*L^3-425903280*L^2*M-3828868165*L^2+18853344*L*M^2-4578878752*L*M+8260781832*L-5056*M^3-114941296*M^2-3362961707*M+4574574212)
def qy (L M:ℝ):ℝ:=32*(4*(1333152*L^4-1333152*L^3*M-220385516*L^3-33074088*L^2*M-793793403*L^2+1000032*L*M^2-561498942*L*M+1240701435*L-64*M^3-13391100*M^2-553030440*M+1251941518))
def qx (L M:ℝ):ℝ:=32*(798336*L^4-798336*L^3*M-402796884*L^3-32654880*L^2*M-2107112337*L^2+606480*L*M^2-934288500*L*M+2361871952*L-19649036*M^2-1214268159*M+4446366372)
def qw (L M:ℝ):ℝ:=32*(76032*L^4-76032*L^3*M-154279184*L^3-6165072*L^2*M-1147865514*L^2+58464*L*M^2-326792000*L*M+825268192*L-5584104*M^2-555746742*M+3306975032)
def qv (L M:ℝ):ℝ:=32*(3456*L^4-3456*L^3*M-49020672*L^3-836352*L^2*M-518066535*L^2+2688*L*M^2-94886904*L*M+152849124*L-1190036*M^2-210543669*M+2093936232)
def qu (L M:ℝ):ℝ:=32*(-8*(1590672*L^3+9072*L^2*M+24218526*L^2+2806596*L*M+4985368*L+22412*M^2+8135598*M-142277709))
def qt (L M:ℝ):ℝ:=32*(-2636464*L^3-3024*L^2*M-59629296*L^2-4216432*L*M-50974200*L-17040*M^2-16023984*M+533014924)
def qs (L M:ℝ):ℝ:=32*(-420096*L^3-14891232*L^2-604128*L*M-26344084*L-768*M^2-3014892*M+214992008)
def qr (L M:ℝ):ℝ:=32*(-24*(2016*L^3+122836*L^2+2584*L*M+389969*L+16679*M-3101127))
def qq (L M:ℝ):ℝ:=32*(-8*(448*L^3+55724*L^2+508*L*M+310718*L+3790*M-2744441))
def qp (L M:ℝ):ℝ:=32*(-128*L^3-48400*L^2-128*L*M-499404*L+52*M+5455484)
def qo (L M:ℝ):ℝ:=32*(-3360*L^2-74336*L+240*M+1122120)
def qn (L M:ℝ):ℝ:=32*(-112*L^2-7776*L+16*M+186184)
def qm (L _M:ℝ):ℝ:=32*(23960-512*L)
def ql (L _M:ℝ):ℝ:=32*(2244-16*L)
def qk (_L _M:ℝ):ℝ:=32*(136)
def qj (_L _M:ℝ):ℝ:=32*(4)
def lb (L M:ℝ):Fin 35->ℝ:=![cf0 L M,cf1 L M,cf2 L M,cf3 L M,cf4 L M,cf5 L M,cf6 L M,cf7 L M,cf8 L M,cf9 L M,qH L M,qG L M,qF L M,qE L M,qD L M,qC L M,qB L M,qA L M,qz L M,qy L M,qx L M,qw L M,qv L M,qu L M,qt L M,qs L M,qr L M,qq L M,qp L M,qo L M,qn L M,qm L M,ql L M,qk L M,qj L M]
def lo:Array ℤ:=#[69984,-53784,-467856,-80400,81000,392112,65000,751680,321600,0,-324000,-707904,-260000,0]
def ln:Array ℤ:=#[746496,-111024,-4881600,-1526912,572400,2107488,916400,7582464,6107648,0,-2289600,-6653568,-3665600,0]
def lm:Array ℤ:=#[3359232,2836296,-25724304,-11767824,1467720,-2422800,6579144,44682816,50106432,-665600,-10478880,-36172864,-25419552,0]
def ll:Array ℤ:=#[7464960,23858496,-92810016,-55595744,659232,-73499136,36472032,194756736,259597184,-9530368,-37504128,-142392320,-115088256,0]
def lk:Array ℤ:=#[3732480,98643744,-263408112,-199789712,-5670864,-439068672,172647376,672715200,975705664,-64015872,-106919104,-430348800,-371700544,1703936]
def lj:Array ℤ:=#[-27993600,274752000,-643935744,-621103680,-17742240,-1676901888,664081440,1901209344,2815848192,-277202176,-250548096,-1025537024,-866463360,24772608]
def li:Array ℤ:=#[-100590336,595766880,-1428705648,-1716822768,-28665360,-4875005856,2000088432,4496968128,6323559872,-905006592,-493514176,-1938077568,-1331187648,166166528]
def lh:Array ℤ:=#[-192969216,1114108992,-2886070176,-4069073952,-30481920,-11588617344,4753561856,9042582912,10691299712,-2445138944,-816886272,-2818797568,-607302656,670302208]
def lg:Array ℤ:=#[-254041920,1898068464,-5154481008,-7990783296,-22821912,-23272355520,9228324408,15563347008,11628630528,-5624128896,-1125060768,-2838420480,3577474080,1747378176]
def lf:Array ℤ:=#[-246343680,2932836768,-7894556352,-12882023808,-12254544,-39921149952,15334737104,22916713152,279333504,-10609386560,-1279045184,-1178934016,13246583104,2772967424]
def jW:Array ℤ:=#[-180652032,3966830064,-10188732528,-17257245424,-4666680,-58535513808,22750425288,28759499712,-33477438912,-14783518848,-1195391136,1860391488,26695068768,1273317376]
def jV:Array ℤ:=#[-100776960,4551028416,-11008211040,-19797616608,-1205280,-73203132096,30554054304,30630523392,-92641975488,-10526122816,-915974784,4344146048,35482146048,-6436417536]
def jU:Array ℤ:=#[-42363648,4353180192,-9943922448,-20376661888,-190080,-77932552416,36122397056,27583008768,-165500439552,12782441664,-573139840,3981400064,26874360832,-21329127424]
def jT:Array ℤ:=#[-13063680,3445718400,-7507741824,-19811501696,-13824,-70547214336,35130484736,20921622720,-227596966336,60294335744,-290624896,321570688,-6881219072,-36664414208]
def jS:Array ℤ:=#[-2799360,2248339680,-4728918672,-18706879440,0,-54234197568,24386243424,13301368896,-254881628544,122527502656,-117831168,-4570885376,-59325780096,-38124401664]
def jR:Array ℤ:=#[-373248,1204155072,-2472578784,-16893920224,0,-35326252224,5583179328,7037788032,-238429891840,176108949888,-37355520,-7850065152,-110465136384,-12705796096]
def jQ:Array ℤ:=#[-23328,525396456,-1063134720,-14012239696,0,-19412901840,-14360067944,3065673024,-188758544768,197466408192,-8928896,-8159254592,-138913468384,39288236544]
def jP:Array ℤ:=#[0,184333968,-370137600,-10283957376,0,-8935874784,-27627146544,1081698816,-127286824320,178789127040,-1512960,-6222415488,-135593150016,100542856704]
def jO:Array ℤ:=#[0,50886792,-101855232,-6521920512,0,-3407226240,-30630945320,301653504,-73262060032,132172509312,-161792,-3678121472,-107614774624,146386374784]
def jN:Array ℤ:=#[0,10665216,-21330432,-3526168256,0,-1058370816,-25401388896,64002048,-35935932288,79404891840,-8192,-1714060800,-70787896320,160248514304]
def jM:Array ℤ:=#[0,1596672,-3193344,-1611187536,0,-261239040,-16856898696,9703680,-14948616000,37789951232,0,-628769152,-38856581088,142283723904]
def jL:Array ℤ:=#[0,152064,-304128,-617116736,0,-49320576,-9182924112,935424,-5228672000,13204291072,0,-178691328,-17783895744,105823201024]
def jK:Array ℤ:=#[0,6912,-13824,-196082688,0,-6690816,-4144532280,43008,-1518190464,2445585984,0,-38081152,-6737397408,67005959424]
def jJ:Array ℤ:=#[0,0,0,-50901504,0,-580608,-1549985664,0,-359244288,-638127104,0,-5737472,-2082713088,36423093504]
def jI:Array ℤ:=#[0,0,0,-10545856,0,-24192,-477034368,0,-67462912,-815587200,0,-545280,-512767488,17056477568]
def jH:Array ℤ:=#[0,0,0,-1680384,0,0,-119129856,0,-9666048,-421505344,0,-24576,-96476544,6879744256]
def jG:Array ℤ:=#[0,0,0,-193536,0,0,-23584512,0,-992256,-149748096,0,0,-12809472,2381665536]
def jF:Array ℤ:=#[0,0,0,-14336,0,0,-3566336,0,-65024,-39771904,0,0,-970240,702576896]
def jE:Array ℤ:=#[0,0,0,-512,0,0,-387200,0,-2048,-7990464,0,0,1664,174575488]
def jD:Array ℤ:=#[0,0,0,0,0,0,-26880,0,0,-1189376,0,0,7680,35907840]
def jC:Array ℤ:=#[0,0,0,0,0,0,-896,0,0,-124416,0,0,512,5957888]
def jB:Array ℤ:=#[0,0,0,0,0,0,0,0,0,-8192,0,0,0,766720]
def jA:Array ℤ:=#[0,0,0,0,0,0,0,0,0,-256,0,0,0,71808]
def jz:Array ℤ:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,4352]
def jy:Array ℤ:=#[0,0,0,0,0,0,0,0,0,0,0,0,0,128]
def bA (c:Array ℤ) (i:ℕ):ℤ:=c.getD i 0
def aF {R:Type*} [CommRing R] (c:Array ℤ) (A M:R):R:=
  (bA c 0:R) * A^5+(bA c 1:R) * A^4 +
  (bA c 2:R) * A^3 * M+(bA c 3:R) * A^3 +
  (bA c 4:R) * A^2 * M^2+(bA c 5:R) * A^2 * M+(bA c 6:R) * A^2 +
  (bA c 7:R) * A * M^2+(bA c 8:R) * A * M+(bA c 9:R) * A +
  (bA c 10:R) * M^3+(bA c 11:R) * M^2+(bA c 12:R) * M +
  (bA c 13:R)
def dh {R:Type*} [CommRing R] (p:aj) (x v:R):R:=
  ∑ i:Fin 11,∑ j:Fin 6,(aC p i j:R) * (x^(i:ℕ) * (1-x)^(10-(i:ℕ))) *
    (v^(j:ℕ) * (1-v)^(5-(j:ℕ)))
lemma lB {R S:Type*} [CommRing R] [CommRing S] (h:R →+* S)
    (p:aj) (x v:R):h (dh p x v) = dh p (h x) (h v):=by
  simp [dh]
lemma lV {R S:Type*} [CommRing R] [CommRing S] (h:R →+* S)
    (c:Array ℤ) (A M:R):h (aF c A M) = aF c (h A) (h M):=by
  simp [aF]
def cj {R:Type*} [CommRing R] (p:aj) (c:Array ℤ) (x v:R):R:=
  dh p x v-aF c (1+x^2+v * (3-2*x-x^2)) (x^2)
lemma dr {R S:Type*} [CommRing R] [CommRing S] (h:R →+* S)
    (p:aj) (c:Array ℤ) (x v:R):h (cj p c x v) = cj p c (h x) (h v):=by
  simp [cj,lB,lV,map_ofNat]
lemma dB {p q:Polynomial ℝ} {n:ℕ} (hp:p.natDegree ≤ n) (hq:q.natDegree ≤ n) :
    (p+q).natDegree ≤ n:=
  le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)
lemma iY (z:ℤ):((z:Polynomial ℝ)).natDegree ≤ 0:=by
  have h:(z:Polynomial ℝ) = Polynomial.C (z:ℝ):=by simp
  rw [h,Polynomial.natDegree_C]
lemma eF (d:ℕ) (i:Fin (d+1)) :
    ((Polynomial.X:Polynomial ℝ) ^ (i:ℕ) * (1-(Polynomial.X:Polynomial ℝ)) ^ (d-(i:ℕ))).natDegree ≤ d:=by
  have h1:((Polynomial.X:Polynomial ℝ) ^ (i:ℕ)).natDegree ≤ (i:ℕ):=by simp
  have h1x:(1-(Polynomial.X:Polynomial ℝ)).natDegree ≤ 1:=by compute_degree
  have h2:((1-(Polynomial.X:Polynomial ℝ)) ^ (d-(i:ℕ))).natDegree ≤ d-(i:ℕ):=
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d-(i:ℕ)) h1x)
  exact Polynomial.natDegree_mul_le.trans (by omega)
lemma ko (p:aj) (v:ℝ) :
    (dh p Polynomial.X (Polynomial.C v)).natDegree ≤ 10:=by
  unfold dh
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have hc1:((aC p i j:Polynomial ℝ)).natDegree ≤ 0:=iY _
  have hc2:(Polynomial.C v ^ (j:ℕ) * (1-Polynomial.C v) ^ (5-(j:ℕ))).natDegree ≤ 0:=by
    have h:Polynomial.C v ^ (j:ℕ) * (1-Polynomial.C v) ^ (5-(j:ℕ)) =
        Polynomial.C (v ^ (j:ℕ) * (1-v) ^ (5-(j:ℕ))):=by simp
    rw [h,Polynomial.natDegree_C]
  have hb:=eF 10 i
  have hm1:((aC p i j:Polynomial ℝ) *
      ((Polynomial.X:Polynomial ℝ) ^ (i:ℕ) * (1-(Polynomial.X:Polynomial ℝ)) ^ (10-(i:ℕ)))).natDegree ≤ 10:=
    Polynomial.natDegree_mul_le.trans (by omega)
  exact Polynomial.natDegree_mul_le.trans (by omega)
lemma kp (p:aj) (x:ℝ) :
    (dh p (Polynomial.C x) Polynomial.X).natDegree ≤ 5:=by
  unfold dh
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have hc1:((aC p i j:Polynomial ℝ) * (Polynomial.C x ^ (i:ℕ) * (1-Polynomial.C x) ^ (10-(i:ℕ)))).natDegree ≤ 0:=by
    have h:(aC p i j:Polynomial ℝ) * (Polynomial.C x ^ (i:ℕ) * (1-Polynomial.C x) ^ (10-(i:ℕ))) =
        Polynomial.C ((aC p i j:ℝ) * (x ^ (i:ℕ) * (1-x) ^ (10-(i:ℕ)))):=by simp
    rw [h,Polynomial.natDegree_C]
  have hb:=eF 5 j
  exact Polynomial.natDegree_mul_le.trans (by omega)
lemma dl {A M:Polynomial ℝ} {dA dM:ℕ}
    (hA:A.natDegree ≤ dA) (hM:M.natDegree ≤ dM) (c:Polynomial ℝ) (hc:c.natDegree ≤ 0)
    (k l:ℕ):(c * A ^ k * M ^ l).natDegree ≤ k * dA+l * dM:=by
  have hpA:(A ^ k).natDegree ≤ k * dA:=Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left k hA)
  have hpM:(M ^ l).natDegree ≤ l * dM:=Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left l hM)
  have h1:(c * A ^ k).natDegree ≤ k * dA:=Polynomial.natDegree_mul_le.trans (by omega)
  exact Polynomial.natDegree_mul_le.trans (by omega)
lemma dT {A M:Polynomial ℝ} {dA dM:ℕ}
    (hA:A.natDegree ≤ dA) (hM:M.natDegree ≤ dM) (c:Array ℤ) (D:ℕ)
    (hD1:5 * dA ≤ D) (hD2:3 * dA+dM ≤ D) (hD3:2 * dA+2 * dM ≤ D) (hD4:3 * dM ≤ D) :
    (aF c A M).natDegree ≤ D:=by
  unfold aF
  have hA' (z:ℤ) (k:ℕ) (hk:k * dA ≤ D):((z:Polynomial ℝ) * A ^ k).natDegree ≤ D:=by
    have:=dl hA hM (z:Polynomial ℝ) (iY z) k 0
    simp only [pow_zero,mul_one,zero_mul,add_zero] at this; omega
  have hM' (z:ℤ) (l:ℕ) (hl:l * dM ≤ D):((z:Polynomial ℝ) * M ^ l).natDegree ≤ D:=by
    have:=dl hA hM (z:Polynomial ℝ) (iY z) 0 l
    simp only [pow_zero,mul_one,zero_mul,zero_add] at this; omega
  have hAM' (z:ℤ) (k l:ℕ) (hkl:k * dA+l * dM ≤ D) :
      ((z:Polynomial ℝ) * A ^ k * M ^ l).natDegree ≤ D:=
    (dl hA hM (z:Polynomial ℝ) (iY z) k l).trans hkl
  refine dB ?_ ((iY _).trans (Nat.zero_le D))
  refine dB ?_ (by simpa only [pow_one] using hM' _ 1 (by omega))
  refine dB ?_ (hM' _ 2 (by omega))
  refine dB ?_ (hM' _ 3 (by omega))
  refine dB ?_ (by simpa only [pow_one] using hA' _ 1 (by omega))
  refine dB ?_ (by simpa only [pow_one] using hAM' _ 1 1 (by omega))
  refine dB ?_ (by simpa only [pow_one] using hAM' _ 1 2 (by omega))
  refine dB ?_ (hA' _ 2 (by omega))
  refine dB ?_ (by simpa only [pow_one] using hAM' _ 2 1 (by omega))
  refine dB ?_ (hAM' _ 2 2 (by omega))
  refine dB ?_ (hA' _ 3 (by omega))
  refine dB ?_ (by simpa only [pow_one] using hAM' _ 3 1 (by omega))
  refine dB (hA' _ 5 (by omega)) (hA' _ 4 (by omega))
lemma ju (p:aj) (c:Array ℤ) (v:ℝ) :
    (cj p c Polynomial.X (Polynomial.C v)).natDegree ≤ 10:=by
  unfold cj
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (ko p v) ?_)
  have hA:(1+Polynomial.X ^ 2+Polynomial.C v * (3-2 * Polynomial.X-Polynomial.X ^ 2)).natDegree ≤ 2:=by
    compute_degree!
  have hM:(Polynomial.X ^ 2:Polynomial ℝ).natDegree ≤ 2:=by simp
  exact dT hA hM c 10 (by omega) (by omega) (by omega) (by omega)
lemma jv (p:aj) (c:Array ℤ) (x:ℝ) :
    (cj p c (Polynomial.C x) Polynomial.X).natDegree ≤ 5:=by
  unfold cj
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (kp p x) ?_)
  have hA:(1+Polynomial.C x ^ 2+Polynomial.X * (3-2 * Polynomial.C x-Polynomial.C x ^ 2)).natDegree ≤ 1:=by
    compute_degree!
  have hM:(Polynomial.C x ^ 2:Polynomial ℝ).natDegree ≤ 0:=by rw [← map_pow,Polynomial.natDegree_C]
  exact dT hA hM c 5 (by omega) (by omega) (by omega) (by omega)
lemma du' {n:ℕ}:Function.Injective (fun i:Fin n => (i:ℝ)):=by
  intro i j h; apply Fin.ext; change ((i:ℕ):ℝ) = ((j:ℕ):ℝ) at h; exact_mod_cast h
lemma gH {α:Type*} (a:Array α) (i:ℕ) (d:α) :
    a.getD i d = a[i]?.getD d:=by
  by_cases h:i < a.size
  · simp [Array.getD,h]
  · simp [Array.getD,h]
lemma dJ (p:aj) (i j:ℕ):(p.getD i #[]).getD j 0 = aC p i j:=by
  rw [gH,gH]; rfl
def cc (r:Array ℤ) (mv0 mv1 mv2 mv3 mv4 mv5:ℤ):ℤ:=
  r.getD 0 0 * mv0+r.getD 1 0 * mv1+r.getD 2 0 * mv2 +
  r.getD 3 0 * mv3+r.getD 4 0 * mv4+r.getD 5 0 * mv5
def js (p:aj) (x v:ℤ):ℤ:=
  let y:=1-x
  let w:=1-v
  let x1:=x; let x2:=x1*x; let x3:=x2*x; let x4:=x3*x; let x5:=x4*x
  let x6:=x5*x; let x7:=x6*x; let x8:=x7*x; let x9:=x8*x; let x10:=x9*x
  let y1:=y; let y2:=y1*y; let y3:=y2*y; let y4:=y3*y; let y5:=y4*y
  let y6:=y5*y; let y7:=y6*y; let y8:=y7*y; let y9:=y8*y; let y10:=y9*y
  let w1:=w; let w2:=w1*w; let w3:=w2*w; let w4:=w3*w; let w5:=w4*w
  let v1:=v; let v2:=v1*v; let v3:=v2*v; let v4:=v3*v; let v5:=v4*v
  let mv0:=w5; let mv1:=v1*w4; let mv2:=v2*w3; let mv3:=v3*w2; let mv4:=v4*w1; let mv5:=v5
  cc (p.getD 0 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * y10 +
  cc (p.getD 1 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x1*y9) +
  cc (p.getD 2 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x2*y8) +
  cc (p.getD 3 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x3*y7) +
  cc (p.getD 4 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x4*y6) +
  cc (p.getD 5 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x5*y5) +
  cc (p.getD 6 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x6*y4) +
  cc (p.getD 7 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x7*y3) +
  cc (p.getD 8 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x8*y2) +
  cc (p.getD 9 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * (x9*y1) +
  cc (p.getD 10 #[]) mv0 mv1 mv2 mv3 mv4 mv5 * x10
lemma lI (p:aj) (i:Fin 11) (v:ℤ) :
    cc (p.getD i #[]) ((1-v)^5) (v*(1-v)^4) (v^2*(1-v)^3) (v^3*(1-v)^2) (v^4*(1-v)) (v^5) =
    ∑ j:Fin 6,aC p i j * (v^(j:ℕ) * (1-v)^(5-(j:ℕ))):=by
  simp only [cc,dJ,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,add_zero]
  ring
lemma lH (p:aj) (x v:ℤ):js p x v = dh p x v:=by
  have hx:∀ i:Fin 11,
      (∑ j:Fin 6,aC p i j * (x^(i:ℕ) * (1-x)^(10-(i:ℕ))) * (v^(j:ℕ) * (1-v)^(5-(j:ℕ)))) =
      (∑ j:Fin 6,aC p i j * (v^(j:ℕ) * (1-v)^(5-(j:ℕ)))) * (x^(i:ℕ) * (1-x)^(10-(i:ℕ))):=by
    intro i; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
  unfold dh
  simp only [Int.cast_id]
  simp_rw [hx,← lI]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,add_zero]
  unfold js
  dsimp only
  have hm0:(1-v) * (1-v) * (1-v) * (1-v) * (1-v) = (1-v)^5:=by ring
  have hm1:v * ((1-v) * (1-v) * (1-v) * (1-v)) = v * (1-v)^4:=by ring
  have hm2:v * v * ((1-v) * (1-v) * (1-v)) = v^2 * (1-v)^3:=by ring
  have hm3:v * v * v * ((1-v) * (1-v)) = v^3 * (1-v)^2:=by ring
  have hm4:v * v * v * v * (1-v) = v^4 * (1-v):=by ring
  have hm5:v * v * v * v * v = v^5:=by ring
  rw [hm0,hm1,hm2,hm3,hm4,hm5]
  ring
def ao (p:aj) (c:Array ℤ):Bool:=
  my fun i => sH fun j =>
    let x:ℤ:=i
    let v:ℤ:=j
    decide (js p x v = aF c (1+x^2+v * (3-2*x-x^2)) (x^2))
lemma an (p:aj) (c:Array ℤ) (h:ao p c = true) (x v:ℝ) :
    aM p x (1-x) v (1-v) = aF c (1+x^2+v * (3-2*x-x^2)) (x^2):=by
  have tm (i:Fin 11) (j:Fin 6):cj p c (i:ℤ) (j:ℤ) = 0:=by
    have hij:=of_decide_eq_true (qI _ (lM _ h i) j)
    rw [lH] at hij
    exact sub_eq_zero.mpr hij
  have he (i:Fin 11) (j:Fin 6):cj p c (i:ℝ) (j:ℝ) = 0:=by
    have hc:=congrArg (Int.castRingHom ℝ) (tm i j)
    rw [dr] at hc; simpa using hc
  have h1 (j:Fin 6):cj p c Polynomial.X (Polynomial.C (j:ℝ)) = 0:=by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (@du' 11) (fun i => ?_) ?_
    · change (Polynomial.evalRingHom (i:ℝ)) _ = _
      rw [dr]; simpa using he i j
    · simpa using Nat.lt_succ_of_le (ju p c j)
  have h2:cj p c (Polynomial.C x) Polynomial.X = 0:=by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (@du' 6) (fun j => ?_) ?_
    · have H:=congrArg (Polynomial.evalRingHom x) (h1 j)
      rw [dr] at H
      change (Polynomial.evalRingHom (j:ℝ)) _ = _
      rw [dr]; simpa using H
    · simpa using Nat.lt_succ_of_le (jv p c x)
  have H:=congrArg (Polynomial.evalRingHom v) h2
  rw [dr] at H
  have hz:cj p c x v = 0:=by simpa using H
  have hv:dh p x v = aM p x (1-x) v (1-v):=rfl
  rw [← hv]; exact sub_eq_zero.mp hz
lemma bL {a b:Bool} (h:(a && b) = true):a = true:=(Bool.and_eq_true a b ▸ h).1
lemma bR {a b:Bool} (h:(a && b) = true):b = true:=(Bool.and_eq_true a b ▸ h).2
def ld:Bool:=
  (((((ao ii lo && ao ig ln) && (ao dj lm && ao dQ ll)) && ((ao di lk && ao bH lj) && (ao eV li && ao ie lh))) && (((ao ic lg && ao ib lf) && (ao bF jW && ao aL jV)) && ((ao bp jU && ao bd jT) && (ao av jS && (ao ax jR && ao ap jQ))))) && ((((ao ak jP && ao al jO) && (ao am jN && ao au jM)) && ((ao bc jL && ao bs jK) && (ao gr jJ && (ao gq jI && ao gp jH)))) && (((ao go jG && ao gn jF) && (ao gm jE && ao gl jD)) && ((ao gk jC && ao gj jB) && (ao gi jA && (ao gh jz && ao gg jy))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma ar:ld = true:=by decide +kernel
lemma ua (x v:ℝ):aM ii x (1-x) v (1-v) =
    cf0 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an ii lo (bL (bL (bL (bL (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,lo,cf0]; ring
lemma tZ (x v:ℝ):aM ig x (1-x) v (1-v) =
    cf1 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an ig ln (bR (bL (bL (bL (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,ln,cf1]; ring
lemma tY (x v:ℝ):aM dj x (1-x) v (1-v) =
    cf2 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an dj lm (bL (bR (bL (bL (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,lm,cf2]; ring
lemma tX (x v:ℝ):aM dQ x (1-x) v (1-v) =
    cf3 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an dQ ll (bR (bR (bL (bL (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,ll,cf3]; ring
lemma tW (x v:ℝ):aM di x (1-x) v (1-v) =
    cf4 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an di lk (bL (bL (bR (bL (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,lk,cf4]; ring
lemma tV (x v:ℝ):aM bH x (1-x) v (1-v) =
    cf5 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an bH lj (bR (bL (bR (bL (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,lj,cf5]; ring
lemma tU (x v:ℝ):aM eV x (1-x) v (1-v) =
    cf6 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an eV li (bL (bR (bR (bL (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,li,cf6]; ring
lemma tT (x v:ℝ):aM ie x (1-x) v (1-v) =
    cf7 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an ie lh (bR (bR (bR (bL (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,lh,cf7]; ring
lemma tS (x v:ℝ):aM ic x (1-x) v (1-v) =
    cf8 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an ic lg (bL (bL (bL (bR (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,lg,cf8]; ring
lemma tR (x v:ℝ):aM ib x (1-x) v (1-v) =
    cf9 ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an ib lf (bR (bL (bL (bR (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,lf,cf9]; ring
lemma sG (x v:ℝ):aM bF x (1-x) v (1-v) =
    qH ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an bF jW (bL (bR (bL (bR (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jW,qH]; ring
lemma sF (x v:ℝ):aM aL x (1-x) v (1-v) =
    qG ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an aL jV (bR (bR (bL (bR (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jV,qG]; ring
lemma sE (x v:ℝ):aM bp x (1-x) v (1-v) =
    qF ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an bp jU (bL (bL (bR (bR (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jU,qF]; ring
lemma sD (x v:ℝ):aM bd x (1-x) v (1-v) =
    qE ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an bd jT (bR (bL (bR (bR (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jT,qE]; ring
lemma sC (x v:ℝ):aM av x (1-x) v (1-v) =
    qD ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an av jS (bL (bR (bR (bR (bL (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jS,qD]; ring
lemma sB (x v:ℝ):aM ax x (1-x) v (1-v) =
    qC ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an ax jR (bL (bR (bR (bR (bR (bL (ar))))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jR,qC]; ring
lemma sA (x v:ℝ):aM ap x (1-x) v (1-v) =
    qB ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an ap jQ (bR (bR (bR (bR (bR (bL (ar))))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jQ,qB]; ring
lemma sz (x v:ℝ):aM ak x (1-x) v (1-v) =
    qA ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an ak jP (bL (bL (bL (bL (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jP,qA]; ring
lemma sy (x v:ℝ):aM al x (1-x) v (1-v) =
    qz ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an al jO (bR (bL (bL (bL (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jO,qz]; ring
lemma sx (x v:ℝ):aM am x (1-x) v (1-v) =
    qy ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an am jN (bL (bR (bL (bL (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jN,qy]; ring
lemma sw (x v:ℝ):aM au x (1-x) v (1-v) =
    qx ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an au jM (bR (bR (bL (bL (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jM,qx]; ring
lemma sv (x v:ℝ):aM bc x (1-x) v (1-v) =
    qw ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an bc jL (bL (bL (bR (bL (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jL,qw]; ring
lemma su (x v:ℝ):aM bs x (1-x) v (1-v) =
    qv ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an bs jK (bR (bL (bR (bL (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jK,qv]; ring
lemma st (x v:ℝ):aM gr x (1-x) v (1-v) =
    qu ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gr jJ (bL (bR (bR (bL (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jJ,qu]; ring
lemma ss (x v:ℝ):aM gq x (1-x) v (1-v) =
    qt ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gq jI (bL (bR (bR (bR (bL (bR (ar))))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jI,qt]; ring
lemma sr (x v:ℝ):aM gp x (1-x) v (1-v) =
    qs ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gp jH (bR (bR (bR (bR (bL (bR (ar))))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jH,qs]; ring
lemma sp (x v:ℝ):aM go x (1-x) v (1-v) =
    qr ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an go jG (bL (bL (bL (bR (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jG,qr]; ring
lemma so (x v:ℝ):aM gn x (1-x) v (1-v) =
    qq ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gn jF (bR (bL (bL (bR (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jF,qq]; ring
lemma sn (x v:ℝ):aM gm x (1-x) v (1-v) =
    qp ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gm jE (bL (bR (bL (bR (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jE,qp]; ring
lemma sm (x v:ℝ):aM gl x (1-x) v (1-v) =
    qo ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gl jD (bR (bR (bL (bR (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jD,qo]; ring
lemma sl (x v:ℝ):aM gk x (1-x) v (1-v) =
    qn ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gk jC (bL (bL (bR (bR (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jC,qn]; ring
lemma sk (x v:ℝ):aM gj x (1-x) v (1-v) =
    qm ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gj jB (bR (bL (bR (bR (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jB,qm]; ring
lemma sj (x v:ℝ):aM gi x (1-x) v (1-v) =
    ql ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gi jA (bL (bR (bR (bR (bR (ar)))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jA,ql]; ring
lemma si (x v:ℝ):aM gh x (1-x) v (1-v) =
    qk ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gh jz (bL (bR (bR (bR (bR (bR (ar))))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jz,qk]
lemma sh (x v:ℝ):aM gg x (1-x) v (1-v) =
    qj ((1+x^2+v*(3-2*x-x^2))/2) (x^2):=by
  rw [an gg jy (bR (bR (bR (bR (bR (bR (ar))))))) x v]
  generalize (1+x^2+v*(3-2*x-x^2)) = A
  generalize x^2 = M
  norm_num [aF,bA,Array.getD,jy,qj]
lemma kx (x v:ℝ):gJ.map (fun p => aM p x (1-x) v (1-v)) =
    (List.ofFn (lb ((1+x^2+v*(3-2*x-x^2))/2) (x^2))).reverse:=by
  simp only [gJ,List.map_cons,List.map_nil,ua,tZ,tY,tX,tW,tV,tU,tT,tS,tR,sG,sF,sE,sD,sC,sB,sA,sz,sy,sx,sw,sv,su,st,ss,sr,sp,so,sn,sm,sl,sk,sj,si,sh]; rfl
def ai (a b c d:ℤ):aj:=#[
  #[d^5,b*d^4,b^2*d^3,b^3*d^2,b^4*d,b^5],
  #[5*c*d^4,4*b*c*d^3+a*d^4,3*b^2*c*d^2+2*a*b*d^3,2*b^3*c*d+3*a*b^2*d^2,b^4*c+4*a*b^3*d,5*a*b^4],
  #[10*c^2*d^3,6*b*c^2*d^2+4*a*c*d^3,3*b^2*c^2*d+6*a*b*c*d^2+a^2*d^3,b^3*c^2+6*a*b^2*c*d+3*a^2*b*d^2,4*a*b^3*c+6*a^2*b^2*d,10*a^2*b^3],
  #[10*c^3*d^2,4*b*c^3*d+6*a*c^2*d^2,b^2*c^3+6*a*b*c^2*d+3*a^2*c*d^2,3*a*b^2*c^2+6*a^2*b*c*d+a^3*d^2,6*a^2*b^2*c+4*a^3*b*d,10*a^3*b^2],
  #[5*c^4*d,b*c^4+4*a*c^3*d,2*a*b*c^3+3*a^2*c^2*d,3*a^2*b*c^2+2*a^3*c*d,4*a^3*b*c+a^4*d,5*a^4*b],
  #[c^5,a*c^4,a^2*c^3,a^3*c^2,a^4*c,a^5]]
set_option maxHeartbeats 5000000 in
lemma lp (a b c d:ℤ) (j:Fin 6) (x y:ℝ) :
    mon 5 j ((a:ℝ)*x+b*y) ((c:ℝ)*x+d*y) = ∑ i:Fin 6,(aC (ai a b c d) i j:ℝ)*mon 5 i x y:=by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,ai,aC,mon] <;> ring
def mn (_a b _c d:ℤ):Array ℤ:=#[d^10,b*d^9,b^2*d^8,b^3*d^7,b^4*d^6,b^5*d^5,b^6*d^4,b^7*d^3,b^8*d^2,b^9*d,b^10]
def mm (a b c d:ℤ):Array ℤ:=#[10*c*d^9,9*b*c*d^8+a*d^9,8*b^2*c*d^7+2*a*b*d^8,7*b^3*c*d^6+3*a*b^2*d^7,6*b^4*c*d^5+4*a*b^3*d^6,5*b^5*c*d^4+5*a*b^4*d^5,4*b^6*c*d^3+6*a*b^5*d^4,3*b^7*c*d^2+7*a*b^6*d^3,2*b^8*c*d+8*a*b^7*d^2,b^9*c+9*a*b^8*d,10*a*b^9]
def ml (a b c d:ℤ):Array ℤ:=#[45*c^2*d^8,36*b*c^2*d^7+9*a*c*d^8,28*b^2*c^2*d^6+16*a*b*c*d^7+a^2*d^8,21*b^3*c^2*d^5+21*a*b^2*c*d^6+3*a^2*b*d^7,15*b^4*c^2*d^4+24*a*b^3*c*d^5+6*a^2*b^2*d^6,10*b^5*c^2*d^3+25*a*b^4*c*d^4+10*a^2*b^3*d^5,6*b^6*c^2*d^2+24*a*b^5*c*d^3+15*a^2*b^4*d^4,3*b^7*c^2*d+21*a*b^6*c*d^2+21*a^2*b^5*d^3,b^8*c^2+16*a*b^7*c*d+28*a^2*b^6*d^2,9*a*b^8*c+36*a^2*b^7*d,45*a^2*b^8]
def mk (a b c d:ℤ):Array ℤ:=#[120*c^3*d^7,84*b*c^3*d^6+36*a*c^2*d^7,56*b^2*c^3*d^5+56*a*b*c^2*d^6+8*a^2*c*d^7,35*b^3*c^3*d^4+63*a*b^2*c^2*d^5+21*a^2*b*c*d^6+a^3*d^7,20*b^4*c^3*d^3+60*a*b^3*c^2*d^4+36*a^2*b^2*c*d^5+4*a^3*b*d^6,10*b^5*c^3*d^2+50*a*b^4*c^2*d^3+50*a^2*b^3*c*d^4+10*a^3*b^2*d^5,4*b^6*c^3*d+36*a*b^5*c^2*d^2+60*a^2*b^4*c*d^3+20*a^3*b^3*d^4,b^7*c^3+21*a*b^6*c^2*d+63*a^2*b^5*c*d^2+35*a^3*b^4*d^3,8*a*b^7*c^2+56*a^2*b^6*c*d+56*a^3*b^5*d^2,36*a^2*b^7*c+84*a^3*b^6*d,120*a^3*b^7]
def mj (a b c d:ℤ):Array ℤ:=#[210*c^4*d^6,126*b*c^4*d^5+84*a*c^3*d^6,70*b^2*c^4*d^4+112*a*b*c^3*d^5+28*a^2*c^2*d^6,35*b^3*c^4*d^3+105*a*b^2*c^3*d^4+63*a^2*b*c^2*d^5+7*a^3*c*d^6,15*b^4*c^4*d^2+80*a*b^3*c^3*d^3+90*a^2*b^2*c^2*d^4+24*a^3*b*c*d^5+a^4*d^6,5*b^5*c^4*d+50*a*b^4*c^3*d^2+100*a^2*b^3*c^2*d^3+50*a^3*b^2*c*d^4+5*a^4*b*d^5,b^6*c^4+24*a*b^5*c^3*d+90*a^2*b^4*c^2*d^2+80*a^3*b^3*c*d^3+15*a^4*b^2*d^4,7*a*b^6*c^3+63*a^2*b^5*c^2*d+105*a^3*b^4*c*d^2+35*a^4*b^3*d^3,28*a^2*b^6*c^2+112*a^3*b^5*c*d+70*a^4*b^4*d^2,84*a^3*b^6*c+126*a^4*b^5*d,210*a^4*b^6]
def mi (a b c d:ℤ):Array ℤ:=#[252*c^5*d^5,126*b*c^5*d^4+126*a*c^4*d^5,56*b^2*c^5*d^3+140*a*b*c^4*d^4+56*a^2*c^3*d^5,21*b^3*c^5*d^2+105*a*b^2*c^4*d^3+105*a^2*b*c^3*d^4+21*a^3*c^2*d^5,6*b^4*c^5*d+60*a*b^3*c^4*d^2+120*a^2*b^2*c^3*d^3+60*a^3*b*c^2*d^4+6*a^4*c*d^5,b^5*c^5+25*a*b^4*c^4*d+100*a^2*b^3*c^3*d^2+100*a^3*b^2*c^2*d^3+25*a^4*b*c*d^4+a^5*d^5,6*a*b^5*c^4+60*a^2*b^4*c^3*d+120*a^3*b^3*c^2*d^2+60*a^4*b^2*c*d^3+6*a^5*b*d^4,21*a^2*b^5*c^3+105*a^3*b^4*c^2*d+105*a^4*b^3*c*d^2+21*a^5*b^2*d^3,56*a^3*b^5*c^2+140*a^4*b^4*c*d+56*a^5*b^3*d^2,126*a^4*b^5*c+126*a^5*b^4*d,252*a^5*b^5]
def mh (a b c d:ℤ):Array ℤ:=#[210*c^6*d^4,84*b*c^6*d^3+126*a*c^5*d^4,28*b^2*c^6*d^2+112*a*b*c^5*d^3+70*a^2*c^4*d^4,7*b^3*c^6*d+63*a*b^2*c^5*d^2+105*a^2*b*c^4*d^3+35*a^3*c^3*d^4,b^4*c^6+24*a*b^3*c^5*d+90*a^2*b^2*c^4*d^2+80*a^3*b*c^3*d^3+15*a^4*c^2*d^4,5*a*b^4*c^5+50*a^2*b^3*c^4*d+100*a^3*b^2*c^3*d^2+50*a^4*b*c^2*d^3+5*a^5*c*d^4,15*a^2*b^4*c^4+80*a^3*b^3*c^3*d+90*a^4*b^2*c^2*d^2+24*a^5*b*c*d^3+a^6*d^4,35*a^3*b^4*c^3+105*a^4*b^3*c^2*d+63*a^5*b^2*c*d^2+7*a^6*b*d^3,70*a^4*b^4*c^2+112*a^5*b^3*c*d+28*a^6*b^2*d^2,126*a^5*b^4*c+84*a^6*b^3*d,210*a^6*b^4]
def mg (a b c d:ℤ):Array ℤ:=#[120*c^7*d^3,36*b*c^7*d^2+84*a*c^6*d^3,8*b^2*c^7*d+56*a*b*c^6*d^2+56*a^2*c^5*d^3,b^3*c^7+21*a*b^2*c^6*d+63*a^2*b*c^5*d^2+35*a^3*c^4*d^3,4*a*b^3*c^6+36*a^2*b^2*c^5*d+60*a^3*b*c^4*d^2+20*a^4*c^3*d^3,10*a^2*b^3*c^5+50*a^3*b^2*c^4*d+50*a^4*b*c^3*d^2+10*a^5*c^2*d^3,20*a^3*b^3*c^4+60*a^4*b^2*c^3*d+36*a^5*b*c^2*d^2+4*a^6*c*d^3,35*a^4*b^3*c^3+63*a^5*b^2*c^2*d+21*a^6*b*c*d^2+a^7*d^3,56*a^5*b^3*c^2+56*a^6*b^2*c*d+8*a^7*b*d^2,84*a^6*b^3*c+36*a^7*b^2*d,120*a^7*b^3]
def mf (a b c d:ℤ):Array ℤ:=#[45*c^8*d^2,9*b*c^8*d+36*a*c^7*d^2,b^2*c^8+16*a*b*c^7*d+28*a^2*c^6*d^2,3*a*b^2*c^7+21*a^2*b*c^6*d+21*a^3*c^5*d^2,6*a^2*b^2*c^6+24*a^3*b*c^5*d+15*a^4*c^4*d^2,10*a^3*b^2*c^5+25*a^4*b*c^4*d+10*a^5*c^3*d^2,15*a^4*b^2*c^4+24*a^5*b*c^3*d+6*a^6*c^2*d^2,21*a^5*b^2*c^3+21*a^6*b*c^2*d+3*a^7*c*d^2,28*a^6*b^2*c^2+16*a^7*b*c*d+a^8*d^2,36*a^7*b^2*c+9*a^8*b*d,45*a^8*b^2]
def me (a b c d:ℤ):Array ℤ:=#[10*c^9*d,b*c^9+9*a*c^8*d,2*a*b*c^8+8*a^2*c^7*d,3*a^2*b*c^7+7*a^3*c^6*d,4*a^3*b*c^6+6*a^4*c^5*d,5*a^4*b*c^5+5*a^5*c^4*d,6*a^5*b*c^4+4*a^6*c^3*d,7*a^6*b*c^3+3*a^7*c^2*d,8*a^7*b*c^2+2*a^8*c*d,9*a^8*b*c+a^9*d,10*a^9*b]
def ly (a _b c _d:ℤ):Array ℤ:=#[c^10,a*c^9,a^2*c^8,a^3*c^7,a^4*c^6,a^5*c^5,a^6*c^4,a^7*c^3,a^8*c^2,a^9*c,a^10]
def af (a b c d:ℤ):aj:=#[mn a b c d,mm a b c d,ml a b c d,mk a b c d,mj a b c d,mi a b c d,mh a b c d,mg a b c d,mf a b c d,me a b c d,ly a b c d]
set_option maxHeartbeats 5000000 in
lemma ks (a b c d:ℤ) (j:Fin 11) (x y:ℝ) :
    mon 10 j ((a:ℝ)*x+b*y) ((c:ℝ)*x+d*y) = ∑ i:Fin 11,(aC (af a b c d) i j:ℝ)*mon 10 i x y:=by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,af,mn,mm,ml,mk,mj,mi,mh,mg,mf,me,ly,aC,mon] <;> ring
def cT (k:ℤ) (x y:ℝ):ℝ:=((k+1:ℤ):ℝ)*x+k*y
def cS (n k:ℤ) (x y:ℝ):ℝ:=((n-k-1:ℤ):ℝ)*x+((n-k:ℤ):ℝ)*y
def ag (n k m l:ℤ):Prop:=∀ x y v w:ℝ,0 ≤ x->0 ≤ y->0 ≤ v->0 ≤ w->
  ∃ ms:List Mark,(dR ms).1 ≤ 4/\List.Forall₂ Mark.fits ms
    (gJ.map (fun p => aM p (cT k x y) (cS n k x y) (cT l v w) (cS m l v w)))
lemma iQ (n k:ℤ) (x y:ℝ) :
    cT (2*k) x ((y-x)/2) = cT k x y/\cS (2*n) (2*k) x ((y-x)/2) = cS n k x y:=by
  unfold cT cS; push_cast; constructor <;> ring
lemma iP (n k:ℤ) (x y:ℝ) :
    cT (2*k+1) ((x-y)/2) y = cT k x y/\cS (2*n) (2*k+1) ((x-y)/2) y = cS n k x y:=by
  unfold cT cS; push_cast; constructor <;> ring
lemma aR (n k m l:ℤ) (hL:ag (2*n) (2*k) m l) (hR:ag (2*n) (2*k+1) m l):ag n k m l:=by
  intro x y v w hx hy hv hw; rcases le_total x y with h|h
  · obtain ⟨ms,hm,hs⟩:=hL x ((y-x)/2) v w hx (by linarith) hv hw
    exact ⟨ms,hm,by simpa only [(iQ n k x y).1,(iQ n k x y).2] using hs⟩
  · obtain ⟨ms,hm,hs⟩:=hR ((x-y)/2) y v w (by linarith) hy hv hw
    exact ⟨ms,hm,by simpa only [(iP n k x y).1,(iP n k x y).2] using hs⟩
lemma aI (n k m l:ℤ) (hL:ag n k (2*m) (2*l)) (hR:ag n k (2*m) (2*l+1)):ag n k m l:=by
  intro x y v w hx hy hv hw; rcases le_total v w with h|h
  · obtain ⟨ms,hm,hs⟩:=hL x y v ((w-v)/2) hx hy hv (by linarith)
    exact ⟨ms,hm,by simpa only [(iQ m l v w).1,(iQ m l v w).2] using hs⟩
  · obtain ⟨ms,hm,hs⟩:=hR x y ((v-w)/2) w hx hy (by linarith) hw
    exact ⟨ms,hm,by simpa only [(iP m l v w).1,(iP m l v w).2] using hs⟩
lemma nN (h:ag 1 0 1 0):sJ gJ:=by
  intro x y v w hx hy hv hw
  simpa [cT,cS] using h x y v w hx hy hv hw
def Pol (n k m l:ℤ) (p:aj) (s:Mark):Prop:=
  ∀ x y v w:ℝ,0 ≤ x->0 ≤ y->0 ≤ v->0 ≤ w->
  s.fits (aM p (cT k x y) (cS n k x y) (cT l v w) (cS m l v w))
lemma ae {n k m l:ℤ} {p:aj}:Pol n k m l p .both:=fun _ _ _ _ _ _ _ _ => trivial
lemma eU (n k r a:ℤ) (x y:ℝ) :
    cT k (cT a x y) (cS r a x y) = cT (k*r+a) x y/\
    cS n k (cT a x y) (cS r a x y) = cS (n*r) (k*r+a) x y:=by
  unfold cT cS; push_cast; constructor <;> ring
lemma lz {r a:ℤ} (ha:0 ≤ a) (hr:a < r) {x y:ℝ} (hx:0 ≤ x) (hy:0 ≤ y) :
    0 ≤ cT a x y/\0 ≤ cS r a x y:=by
  have h₁:0 ≤ a+1:=by omega
  have h₂:0 ≤ r-a-1:=by omega
  have h₃:0 ≤ r-a:=by omega
  unfold cT cS; constructor <;> positivity
lemma ab {n k m l:ℤ} {p:aj} {s:Mark} (h:Pol n k m l p s) (r a t b:ℤ)
    (h₀:0 ≤ a/\a < r/\0 ≤ b/\b < t:=by decide):Pol (n*r) (k*r+a) (m*t) (l*t+b) p s:=by
  intro x y v w hx hy hv hw
  have hp:=lz h₀.1 h₀.2.1 hx hy
  have hq:=lz h₀.2.2.1 h₀.2.2.2 hv hw
  have hh:=h _ _ _ _ hp.1 hp.2 hq.1 hq.2
  simpa only [(eU n k r a x y).1,(eU n k r a x y).2,
    (eU m l t b v w).1,(eU m l t b v w).2] using hh
lemma ah {n k m l:ℤ} {ms:List Mark}
    (hs:List.Forall₂ (fun s p => Pol n k m l p s) ms gJ) (h:(dR ms).1 ≤ 4):ag n k m l:=by
  intro x y v w hx hy hv hw
  refine ⟨ms,h,?_⟩
  generalize ht:gJ = ts at hs ⊢
  clear ht h
  induction hs with
  | nil => constructor
  | cons z _ ih => exact .cons (z _ _ _ _ hx hy hv hw) ih
def hZ (U p:aj) (i j:ℕ):ℤ:=
  aC U i 0 * aC p 0 j +
  aC U i 1 * aC p 1 j +
  aC U i 2 * aC p 2 j +
  aC U i 3 * aC p 3 j +
  aC U i 4 * aC p 4 j +
  aC U i 5 * aC p 5 j +
  aC U i 6 * aC p 6 j +
  aC U i 7 * aC p 7 j +
  aC U i 8 * aC p 8 j +
  aC U i 9 * aC p 9 j +
  aC U i 10 * aC p 10 j
def cy (U V p:aj) (i j:ℕ):ℤ:=
  aC V j 0 * hZ U p i 0 +
  aC V j 1 * hZ U p i 1 +
  aC V j 2 * hZ U p i 2 +
  aC V j 3 * hZ U p i 3 +
  aC V j 4 * hZ U p i 4 +
  aC V j 5 * hZ U p i 5
lemma gV (U V p:aj) (i:Fin 11) (j:Fin 6) :
    aC (ty V (tx U p)) i j = cy U V p i j:=by
  rw [lJ]; simp_rw [lK]
  simp [Fin.sum_univ_succ,cy,hZ,add_assoc]
def cY (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10:ℤ)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10:Array ℤ) (j:ℕ):ℤ:=
  u0 * p0.getD j 0+u1 * p1.getD j 0+u2 * p2.getD j 0 +
  u3 * p3.getD j 0+u4 * p4.getD j 0+u5 * p5.getD j 0 +
  u6 * p6.getD j 0+u7 * p7.getD j 0+u8 * p8.getD j 0 +
  u9 * p9.getD j 0+u10 * p10.getD j 0
lemma cx (U p:aj) (i j:ℕ) :
    cY ((U.getD i #[]).getD 0 0) ((U.getD i #[]).getD 1 0)
      ((U.getD i #[]).getD 2 0) ((U.getD i #[]).getD 3 0)
      ((U.getD i #[]).getD 4 0) ((U.getD i #[]).getD 5 0)
      ((U.getD i #[]).getD 6 0) ((U.getD i #[]).getD 7 0)
      ((U.getD i #[]).getD 8 0) ((U.getD i #[]).getD 9 0)
      ((U.getD i #[]).getD 10 0)
      (p.getD 0 #[]) (p.getD 1 #[]) (p.getD 2 #[]) (p.getD 3 #[])
      (p.getD 4 #[]) (p.getD 5 #[]) (p.getD 6 #[]) (p.getD 7 #[])
      (p.getD 8 #[]) (p.getD 9 #[]) (p.getD 10 #[]) j = hZ U p i j:=by
  simp only [cY,hZ,dJ]
def bV (vj:Array ℤ) (d0 d1 d2 d3 d4 d5:ℤ) (sg:Mark):Bool:=
  let val:=vj.getD 0 0 * d0+vj.getD 1 0 * d1+vj.getD 2 0 * d2 +
             vj.getD 3 0 * d3+vj.getD 4 0 * d4+vj.getD 5 0 * d5
  match sg with
  | .up => decide (0 ≤ val)
  | .down => decide (val ≤ 0)
  | .both => true
def iA (v0 v1 v2 v3 v4 v5:Array ℤ) (d0 d1 d2 d3 d4 d5:ℤ) (sg:Mark):Bool:=
  bV v0 d0 d1 d2 d3 d4 d5 sg &&
  bV v1 d0 d1 d2 d3 d4 d5 sg &&
  bV v2 d0 d1 d2 d3 d4 d5 sg &&
  bV v3 d0 d1 d2 d3 d4 d5 sg &&
  bV v4 d0 d1 d2 d3 d4 d5 sg &&
  bV v5 d0 d1 d2 d3 d4 d5 sg
def gQ (v0 v1 v2 v3 v4 v5 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 ui:Array ℤ) (sg:Mark):Bool:=
  let u0:=ui.getD 0 0; let u1:=ui.getD 1 0; let u2:=ui.getD 2 0
  let u3:=ui.getD 3 0; let u4:=ui.getD 4 0; let u5:=ui.getD 5 0
  let u6:=ui.getD 6 0; let u7:=ui.getD 7 0; let u8:=ui.getD 8 0
  let u9:=ui.getD 9 0; let u10:=ui.getD 10 0
  let d0:=cY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 0
  let d1:=cY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 1
  let d2:=cY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 2
  let d3:=cY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 3
  let d4:=cY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 4
  let d5:=cY u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 5
  iA v0 v1 v2 v3 v4 v5 d0 d1 d2 d3 d4 d5 sg
def ad (U V p:aj) (sg:Mark):Bool:=
  let v0:=V.getD 0 #[]; let v1:=V.getD 1 #[]; let v2:=V.getD 2 #[]
  let v3:=V.getD 3 #[]; let v4:=V.getD 4 #[]; let v5:=V.getD 5 #[]
  let p0:=p.getD 0 #[]; let p1:=p.getD 1 #[]; let p2:=p.getD 2 #[]
  let p3:=p.getD 3 #[]; let p4:=p.getD 4 #[]; let p5:=p.getD 5 #[]
  let p6:=p.getD 6 #[]; let p7:=p.getD 7 #[]; let p8:=p.getD 8 #[]
  let p9:=p.getD 9 #[]; let p10:=p.getD 10 #[]
  my fun i => gQ v0 v1 v2 v3 v4 v5 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 (U.getD i #[]) sg
lemma jx (V:aj) (d0 d1 d2 d3 d4 d5:ℤ) (sg:Mark)
    (h:iA (V.getD 0 #[]) (V.getD 1 #[]) (V.getD 2 #[]) (V.getD 3 #[]) (V.getD 4 #[]) (V.getD 5 #[])
           d0 d1 d2 d3 d4 d5 sg = true) (j:Fin 6) :
    bV (V.getD j #[]) d0 d1 d2 d3 d4 d5 sg = true:=by
  unfold iA at h
  simp only [Bool.and_eq_true] at h
  fin_cases j
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2
def hN (U V p:aj) (i j:ℕ):Mark->Bool
  | .up => decide (0 ≤ cy U V p i j)
  | .down => decide (cy U V p i j ≤ 0)
  | .both => true
lemma iN (U V p:aj) (i:Fin 11) (j:Fin 6) (sg:Mark)
    (h:gQ (V.getD 0 #[]) (V.getD 1 #[]) (V.getD 2 #[]) (V.getD 3 #[]) (V.getD 4 #[]) (V.getD 5 #[])
           (p.getD 0 #[]) (p.getD 1 #[]) (p.getD 2 #[]) (p.getD 3 #[]) (p.getD 4 #[]) (p.getD 5 #[])
           (p.getD 6 #[]) (p.getD 7 #[]) (p.getD 8 #[]) (p.getD 9 #[]) (p.getD 10 #[])
           (U.getD i #[]) sg = true) :
    hN U V p i j sg = true:=by
  unfold gQ at h
  dsimp only at h
  have H:=jx V _ _ _ _ _ _ sg h j
  rw [cx,cx,cx,cx,cx,cx] at H
  unfold bV at H
  dsimp only at H
  cases sg
  · simp only [dJ,decide_eq_true_eq] at H
    simp only [hN,cy]
    exact decide_eq_true H
  · simp only [dJ,decide_eq_true_eq] at H
    simp only [hN,cy]
    exact decide_eq_true H
  · rfl
lemma hQ (U V p:aj) (sg:Mark) (h:ad U V p sg = true)
    (i:Fin 11) (j:Fin 6) :
    hN U V p i j sg = true:=by
  unfold ad at h
  dsimp only at h
  exact iN U V p i j sg (lM _ h i)
lemma lr (U V p:aj) (sg:Mark) (h:ad U V p sg = true)
    (x y v w:ℝ) (hx:0 ≤ x) (hy:0 ≤ y) (hv:0 ≤ v) (hw:0 ≤ w) :
    sg.fits (aM (ty V (tx U p)) x y v w):=by
  cases sg with
  | up =>
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _
    have H:=hQ U V p .up h i j
    have Hp:0 ≤ cy U V p i j:=of_decide_eq_true H
    rw [gV]; have T:(0:ℝ) ≤ cy U V p i j:=by exact_mod_cast Hp
    unfold mon; positivity
  | down =>
    apply Finset.sum_nonpos; intro i _; apply Finset.sum_nonpos; intro j _
    have H:=hQ U V p .down h i j
    have Hp:cy U V p i j ≤ 0:=of_decide_eq_true H
    rw [gV]; apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold mon; positivity); exact_mod_cast Hp
  | both => trivial
lemma ac (n k m l:ℤ) (U V p:aj) (s:Mark)
    (hU:U = af (k+1) k (n-k-1) (n-k))
    (hV:V = ai (l+1) l (m-l-1) (m-l))
    (h:ad U V p s = true):Pol n k m l p s:=by
  intro x y v w hx hy hv hw
  have e1:aM p (cT k x y) (cS n k x y) (cT l v w) (cS m l v w) =
      aM (tx U p) x y (cT l v w) (cS m l v w):=
    nQ _ _ _ _ _ _ _ _ (fun j => hU ▸ ks _ _ _ _ j x y)
  have e2:aM (tx U p) x y (cT l v w) (cS m l v w) = aM (ty V (tx U p)) x y v w:=
    nP _ _ _ _ _ _ _ _ (fun j => hV ▸ lp _ _ _ _ j v w)
  rw [e1,e2]; exact lr U V p s h x y v w hx hy hv hw
def aB:aj:=#[
  #[1,0,0,0,0,0],
  #[0,1,0,0,0,0],
  #[0,0,1,0,0,0],
  #[0,0,0,1,0,0],
  #[0,0,0,0,1,0],
  #[0,0,0,0,0,1]]
def aG:aj:=#[
  #[32,0,0,0,0,0],
  #[80,16,0,0,0,0],
  #[80,32,8,0,0,0],
  #[40,24,12,4,0,0],
  #[10,8,6,4,2,0],
  #[1,1,1,1,1,1]]
def eG:aj:=#[
  #[1,1,1,1,1,1],
  #[0,2,4,6,8,10],
  #[0,0,4,12,24,40],
  #[0,0,0,8,32,80],
  #[0,0,0,0,16,80],
  #[0,0,0,0,0,32]]
def bz:aj:=#[
  #[32,32,32,32,32,32],
  #[80,112,144,176,208,240],
  #[80,144,240,368,528,720],
  #[40,88,184,360,648,1080],
  #[10,26,66,162,378,810],
  #[1,3,9,27,81,243]]
def bx:aj:=#[
  #[1,3,9,27,81,243],
  #[0,4,24,108,432,1620],
  #[0,0,16,144,864,4320],
  #[0,0,0,64,768,5760],
  #[0,0,0,0,256,3840],
  #[0,0,0,0,0,1024]]
def bq:aj:=#[
  #[32,96,288,864,2592,7776],
  #[80,304,1104,3888,13392,45360],
  #[80,368,1616,6768,27216,105840],
  #[40,216,1128,5656,27048,123480],
  #[10,62,378,2254,13034,72030],
  #[1,7,49,343,2401,16807]]
def bO:aj:=#[
  #[1,7,49,343,2401,16807],
  #[0,8,112,1176,10976,96040],
  #[0,0,64,1344,18816,219520],
  #[0,0,0,512,14336,250880],
  #[0,0,0,0,4096,143360],
  #[0,0,0,0,0,32768]]
def dE:aj:=#[
  #[1024,3072,9216,27648,82944,248832],
  #[3840,12544,40704,131328,421632,1347840],
  #[5760,20352,71296,247680,853632,2920320],
  #[4320,16416,61920,231712,859872,3163680],
  #[1620,6588,26676,107484,430612,1713660],
  #[243,1053,4563,19773,85683,371293]]
def aH:aj:=#[
  #[32,224,1568,10976,76832,537824],
  #[80,688,5712,46256,367696,2881200],
  #[80,816,8016,75824,693840,6174000],
  #[40,472,5416,60120,642600,6615000],
  #[10,134,1770,22950,290250,3543750],
  #[1,15,225,3375,50625,759375]]
def bE:aj:=#[
  #[1,15,225,3375,50625,759375],
  #[0,16,480,10800,216000,4050000],
  #[0,0,256,11520,345600,8640000],
  #[0,0,0,4096,245760,9216000],
  #[0,0,0,0,65536,4915200],
  #[0,0,0,0,0,1048576]]
def fi:aj:=#[
  #[32768,98304,294912,884736,2654208,7962624],
  #[143360,446464,1388544,4313088,13381632,41472000],
  #[250880,809984,2610176,8395776,26956800,86400000],
  #[219520,733824,2448768,8156800,27120000,90000000],
  #[96040,332024,1146600,3955000,13625000,46875000],
  #[16807,60025,214375,765625,2734375,9765625]]
def fh:aj:=#[
  #[16807,60025,214375,765625,2734375,9765625],
  #[72030,268226,997150,3701250,13718750,50781250],
  #[123480,478632,1850968,7141800,27495000,105625000],
  #[105840,426384,1714032,6875024,27513200,109850000],
  #[45360,189648,791856,3301584,13744432,57122000],
  #[7776,33696,146016,632736,2741856,11881376]]
def dC:aj:=#[
  #[7776,33696,146016,632736,2741856,11881376],
  #[32400,147312,668304,3025776,13674128,61691760],
  #[54000,257040,1219824,5771792,27231984,128129040],
  #[45000,223800,1109960,5489208,27066312,133057080],
  #[18750,97250,503550,2602530,13423806,69087330],
  #[3125,16875,91125,492075,2657205,14348907]]
def ek:aj:=#[
  #[3125,16875,91125,492075,2657205,14348907],
  #[12500,71500,407700,2318220,13148244,74401740],
  #[20000,120800,726560,4351968,25964064,154314720],
  #[16000,101760,644736,4068736,25570944,160030080],
  #[6400,42752,284928,1894144,12556544,82978560],
  #[1024,7168,50176,351232,2458624,17210368]]
def cC:aj:=#[
  #[1024,7168,50176,351232,2458624,17210368],
  #[3840,28928,216832,1618176,12029696,89125120],
  #[5760,46464,372352,2964864,23463552,184616320],
  #[4320,37152,317664,2699552,22794464,191209760],
  #[1620,14796,134676,1221132,11023828,99019340],
  #[243,2349,22707,219501,2121843,20511149]]
def cl:aj:=#[
  #[243,2349,22707,219501,2121843,20511149],
  #[810,8694,92394,973878,10194602,106092150],
  #[1080,12744,148536,1710536,19477560,219501000],
  #[720,9264,117968,1485360,18478800,227070000],
  #[240,3344,46320,637200,8694000,117450000],
  #[32,480,7200,108000,1620000,24300000]]
def cB:aj:=#[
  #[32,480,7200,108000,1620000,24300000],
  #[80,1456,25680,442800,7506000,125550000],
  #[80,1712,35408,707760,13726800,259470000],
  #[40,984,23592,548824,12339240,268119000],
  #[10,278,7626,205654,5421962,138528150],
  #[1,31,961,29791,923521,28629151]]
def aO:aj:=#[
  #[1,31,961,29791,923521,28629151],
  #[0,32,1984,92256,3813248,147763360],
  #[0,0,1024,95232,5904384,305059840],
  #[0,0,0,32768,4063232,314900480],
  #[0,0,0,0,1048576,162529280],
  #[0,0,0,0,0,33554432]]
def gu:aj:=#[
  #[537824,1920800,6860000,24500000,87500000,312500000],
  #[2497040,9093616,33104400,120470000,438250000,1593750000],
  #[4637360,17214288,63866544,236824400,877710000,3251250000],
  #[4306120,16287544,61574344,232656696,878617800,3316275000],
  #[1999270,7702682,29666598,114220314,439605414,1691300250],
  #[371293,1456611,5714397,22418019,87947613,345025251]]
def gt:aj:=#[
  #[371293,1456611,5714397,22418019,87947613,345025251],
  #[1713660,6863428,27477372,109959876,439870716,1758952260],
  #[3163680,12930528,52817440,215614944,879679008,3586883040],
  #[2920320,12175488,50732928,211269760,879275904,3657214080],
  #[1347840,5730048,24350976,103444224,439259392,1864462080],
  #[248832,1078272,4672512,20247552,87739392,380204032]]
def ej:aj:=#[
  #[248832,1078272,4672512,20247552,87739392,380204032],
  #[1140480,5052672,22374144,99031296,438134528,1937578240],
  #[2090880,9465984,42825600,193618048,874776448,3949678720],
  #[1916640,8863008,40957664,189146400,872902368,4025634080],
  #[878460,4147396,19572476,92326212,435316348,2051525060],
  #[161051,775973,3738779,18014117,86795291,418195493]]
def db:aj:=#[
  #[161051,775973,3738779,18014117,86795291,418195493],
  #[732050,3612334,17815314,87814958,432636562,2130429870],
  #[1331000,6722760,33929016,171101384,862183224,4341253320],
  #[1210000,6252400,32283280,166560624,858668688,4423163760],
  #[550000,2906000,15346800,81006480,427357296,2253309840],
  #[100000,540000,2916000,15746400,85030560,459165024]]
def ei:aj:=#[
  #[100000,540000,2916000,15746400,85030560,459165024],
  #[450000,2494000,13813200,76457520,422948304,2338340400],
  #[810000,4604400,26148880,148364784,841032720,4763286000],
  #[729000,4247640,24727464,143818840,835698600,4851495000],
  #[328050,1958094,11681010,69641550,414939250,2470668750],
  #[59049,360855,2205225,13476375,82355625,503284375]]
def da:aj:=#[
  #[59049,360855,2205225,13476375,82355625,503284375],
  #[262440,1650456,10371240,65122200,408617000,2562175000],
  #[466560,3017088,19488384,125741440,810409600,5217520000],
  #[414720,2755584,18289664,121261056,803066880,5312384000],
  #[184320,1257472,8572928,58404864,397594624,2704486400],
  #[32768,229376,1605632,11239424,78675968,550731776]]
def eh:aj:=#[
  #[32768,229376,1605632,11239424,78675968,550731776],
  #[143360,1036288,7483392,53989376,389165056,2802831360],
  #[250880,1870848,13931520,103599104,769348608,5705763840],
  #[219520,1687168,12949888,99262080,759798144,5807652480],
  #[96040,760088,6010536,47487384,374830632,2955680280],
  #[16807,136857,1114407,9074457,73892007,601692057]]
def eg:aj:=#[
  #[16807,136857,1114407,9074457,73892007,601692057],
  #[72030,608482,5133534,43257186,364089438,3061240290],
  #[123480,1080744,9441880,82341288,716833368,6229892520],
  #[105840,958608,8667504,78232720,704865648,6339188880],
  #[45360,424656,3971376,37098192,346128688,3225201360],
  #[7776,75168,726624,7024032,67898976,656356768]]
def gs:aj:=#[
  #[7776,75168,726624,7024032,67898976,656356768],
  #[32400,327024,3294864,33142128,332861072,3338366320],
  #[54000,568080,5961456,62408464,651795184,6791848720],
  #[45000,492600,5380040,58620984,637190088,6908949560],
  #[18750,213250,2421950,27465090,310943806,3514034690],
  #[3125,36875,435125,5134475,60586805,714924299]]
def fg:aj:=#[
  #[3125,36875,435125,5134475,60586805,714924299],
  #[12500,155500,1929300,23879660,294924244,3635208300],
  #[20000,261600,3409440,44279264,573111840,7393644000],
  #[16000,219520,3001984,40913280,555638400,7518960000],
  #[6400,91904,1317120,18835200,268704000,3823200000],
  #[1024,15360,230400,3456000,51840000,777600000]]
def bj:aj:=#[
  #[1024,15360,230400,3456000,51840000,777600000],
  #[3840,61696,986880,15724800,249696000,3952800000],
  #[5760,98688,1681024,28471680,479606400,8037360000],
  #[4320,78624,1423584,25635616,459022560,8171316000],
  #[1620,31212,599508,11475564,218809684,4153752300],
  #[243,4941,100467,2042829,41537523,844596301]]
def ck:aj:=#[
  #[243,4941,100467,2042829,41537523,844596301],
  #[810,18198,405162,8952726,196565546,4292210710],
  #[1080,26568,646200,15544264,370046008,8725149640],
  #[720,19248,509648,13354800,346098384,8868184880],
  #[240,6928,198896,5673744,160633072,4506782480],
  #[32,992,30752,953312,29552672,916132832]]
def fU:aj:=#[
  #[11881376,46611552,182860704,717376608,2814323616,11040808032],
  #[57122000,226343728,896789712,3552799536,14073740496,55745256240],
  #[109850000,439602800,1758967184,7037077104,28149104016,112583556720],
  #[105625000,426855000,1724773800,6968216152,28148053416,113687317080],
  #[50781250,207218750,845501250,3449516350,14072138306,57400949310],
  #[9765625,40234375,165765625,682954375,2813772025,11592740743]]
def eO:aj:=#[
  #[9765625,40234375,165765625,682954375,2813772025,11592740743],
  #[46875000,195125000,812155000,3380027400,14065581944,58526458120],
  #[90000000,378480000,1591388800,6690260352,28121827968,118189352320],
  #[86400000,367027200,1558895616,6620177408,28109659136,119336821760],
  #[41472000,177942528,763416576,3274911744,14047301632,60247715840],
  #[7962624,34504704,149520384,647921664,2807660544,12166529024]]
def fS:aj:=#[
  #[7962624,34504704,149520384,647921664,2807660544,12166529024],
  #[38154240,167104512,731787264,3204304896,14029303808,61417574400],
  #[73128960,323675136,1432378368,6337750016,28037667840,124016256000],
  #[70081920,313438848,1401617792,6266655360,28013731200,125208720000],
  #[33580920,151746824,685647480,3097672200,13993371000,63206325000],
  #[6436343,29383305,134141175,612383625,2795664375,12762815625]]
def eN:aj:=#[
  #[6436343,29383305,134141175,612383625,2795664375,12762815625],
  #[30782510,142086226,655764270,3026164050,13963272750,64421831250],
  #[58888280,274796456,1282084952,5980622760,27893338200,130070745000],
  #[56327920,265698576,1253082864,5908739344,27856965360,131309514000],
  #[26939440,128436176,612261936,2918348752,13908684848,66280040400],
  #[5153632,24831136,119640928,576451744,2777449312,13382255776]]
def fQ:aj:=#[
  #[5153632,24831136,119640928,576451744,2777449312,13382255776],
  #[24596880,119875184,584147344,2846168688,13865808272,67542517360],
  #[46957680,231454608,1140624496,5620019088,27685459056,136359421840],
  #[44823240,223417656,1113400008,5547582776,27635962568,137645831480],
  #[21392910,107816562,543311118,2737524594,13791534094,69472188530],
  #[4084101,20809467,106029189,540243963,2752671621,14025517307]]
def eM:aj:=#[
  #[4084101,20809467,106029189,540243963,2752671621,14025517307],
  #[19448100,100278108,516980772,2664915036,13735182116,70782984540],
  #[37044000,193263840,1008078624,5257144544,27410554656,142889015520],
  #[35280000,186211200,982643840,5184404352,27347227776,144224426880],
  #[16800000,89696000,478828800,2555815680,13640161536,72786159360],
  #[3200000,17280000,93312000,503884800,2720977920,14693280768]]
def fO:aj:=#[
  #[3200000,17280000,93312000,503884800,2720977920,14693280768],
  #[15200000,83104000,454291200,2483032320,13569617664,74146648320],
  #[28880000,159843200,884493440,4893270912,27065052288,149666382720],
  #[27436000,153699360,860853216,4820489248,26987168736,151052182560],
  #[13032100,73885148,418830756,2373871324,13452761252,76225406940],
  #[2476099,14204989,81491779,467505469,2682005059,15386239549]]
def eL:aj:=#[
  #[2476099,14204989,81491779,467505469,2682005059,15386239549],
  #[11728890,68164742,396087034,2301183366,13367289338,77636988550],
  #[22223160,130817736,769878328,4529737416,26645281080,156698509000],
  #[21053520,125508528,748030032,4457190320,26552094800,158136110000],
  #[9972720,60197904,363314160,2192374800,13227478000,79793450000],
  #[1889568,11547360,70567200,431244000,2635380000,16105100000]]
def fM:aj:=#[
  #[1889568,11547360,70567200,431244000,2635380000,16105100000],
  #[8922960,55275696,342357840,2120065200,13126322000,81257550000],
  #[16854480,105819696,664204752,4167951920,26147470800,163992510000],
  #[15918120,101272536,644138024,4095929304,26038215720,165483351000],
  #[7516890,48452006,312256986,2012043942,12962406618,83493872550],
  #[1419857,9270831,60533073,395245359,2580719697,16850581551]]
def eK:aj:=#[
  #[1419857,9270831,60533073,395245359,2580719697,16850581551],
  #[6681680,44256304,293073744,1940409648,12844790352,85011942960],
  #[12577280,84489728,567405056,3809392128,25567750656,171555632640],
  #[11837440,80633856,549101568,3738198016,25441640448,173101178880],
  #[5570560,38469632,265617408,1833631744,12655591424,87330324480],
  #[1048576,7340032,51380224,359661568,2517630976,17623416832]]
def fK:aj:=#[
  #[1048576,7340032,51380224,359661568,2517630976,17623416832],
  #[4915200,34930688,248184832,1762983936,12520718336,88903843840],
  #[9216000,66478080,479371264,3455606784,24902148096,179395256320],
  #[8640000,63244800,462804480,3385559552,24758375936,180996999680],
  #[4050000,30078000,223333200,1657926960,12305025616,91306522160],
  #[759375,5720625,43095375,324651825,2445710415,18424351793]]
def fJ:aj:=#[
  #[759375,5720625,43095375,324651825,2445710415,18424351793],
  #[3543750,27128250,207620550,1588591290,12152078534,92936995770],
  #[6615000,51445800,399953880,3108216872,24146587608,187518894120],
  #[6174000,48768720,385088816,3039649488,23984325936,189178353360],
  #[2881200,23109968,185321136,1485754704,11908650672,95426249040],
  #[537824,4379424,35661024,290382624,2364544224,19254145824]]
def fI:aj:=#[
  #[537824,4379424,35661024,290382624,2364544224,19254145824],
  #[2497040,20684272,171289104,1418071536,11736791568,97115209200],
  #[4637360,39065936,328960688,2768916816,23296889520,195934194000],
  #[4306120,36881208,315753672,2702177080,23115289800,197652915000],
  #[1999270,17404634,151476390,1317977050,11464355750,99693356250],
  #[371293,3284515,29055325,257027875,2273708125,20113571875]]
def fH:aj:=#[
  #[371293,3284515,29055325,257027875,2273708125,20113571875],
  #[1713660,15440516,139076860,1252301700,11272725500,101442362500],
  #[3163680,29024736,266155552,2439475680,22348768800,204648940000],
  #[2920320,27271296,254553984,2374926464,22146961280,206428496000],
  #[1347840,12807936,121671936,1155493632,10969977088,104111763200],
  #[248832,2405376,23251968,224769024,2172767232,21003416576]]
def fG:aj:=#[
  #[100000,1180000,13924000,164303200,1938777760,22877577568],
  #[450000,5438000,65678800,792832560,9565732304,115357276720],
  #[810000,10018800,123823120,1529141232,18869414928,232669761520],
  #[729000,9224280,116629416,1473495128,18601549736,234641539160],
  #[328050,4244238,54884466,709381134,9163894642,118315013390],
  #[59049,780759,10323369,136497879,1804805289,23863536599]]
def eJ:aj:=#[
  #[59049,780759,10323369,136497879,1804805289,23863536599],
  #[262440,3563352,48349224,655597656,8884158248,120320352600],
  #[466560,6500736,90488448,1258361216,17482604160,242662896000],
  #[414720,5925888,84595712,1206512640,17190835200,244702080000],
  #[184320,2699264,39505920,577843200,8446464000,123379200000],
  #[32768,491520,7372800,110592000,1658880000,24883200000]]
def cu:aj:=#[
  #[32768,491520,7372800,110592000,1658880000,24883200000],
  #[143360,2215936,34222080,528076800,8142336000,125452800000],
  #[250880,3992576,63460352,1007447040,15974323200,252996480000],
  #[219520,3593856,58767744,959837824,15657671040,255104784000],
  #[96040,1616216,27178536,456682072,7667316008,128615328600],
  #[16807,290521,5021863,86806489,1500512167,25937424601]]
def dc:aj:=#[
  #[16807,290521,5021863,86806489,1500512167,25937424601],
  #[72030,1288994,23040094,411382818,7337805662,130758917410],
  #[123480,2284968,42213976,778640808,14339629656,263679139240],
  #[105840,2023056,38610288,735729296,13997092208,265858305680],
  #[45360,894672,17629488,347035344,6823956784,134027740880],
  #[7776,158112,3214944,65370528,1329200736,27027081632]]
def eI:aj:=#[
  #[24300000,183060000,1379052000,10388858400,78262733280,589579257376],
  #[117450000,891702000,6769558800,51389606640,390090089744,2960940075760],
  #[227070000,1737320400,13291118640,101672802256,777696047152,5948083161040],
  #[219501000,1692327480,13046510024,100569464376,775174656456,5974402113080],
  #[106092150,824201866,6402638966,49734657162,386307863158,3000418760330],
  #[20511149,160552787,1256740781,9837246803,77001897389,602738989907]]
def fD:aj:=#[
  #[20511149,160552787,1256740781,9837246803,77001897389,602738989907],
  #[99019340,781326004,6164768844,48637810868,383711110732,3026971138740],
  #[191209760,1520824032,12095029536,96182079200,764787646752,6080611626720],
  #[184616320,1480022656,11863868800,95091956352,762114966912,6107398462080],
  #[89125120,720113408,5818020096,47002685184,379701948672,3067151650560],
  #[17210368,140141568,1141152768,9292243968,75665415168,616132666368]]
def fC:aj:=#[
  #[537824,9296672,160699616,2777807648,48016389344,829997587232],
  #[2497040,43865584,770390544,13526644208,237445863952,4167136646640],
  #[4637360,82769232,1476743856,26337895760,469567791792,8368712439120],
  #[4306120,78068536,1414845640,25632054072,464191747272,8403293895480],
  #[1999270,36808538,677523366,12467960154,229381627302,4219009125210],
  #[371293,6940323,129730653,2424965283,45328197213,847288609443]]
def eH:aj:=#[
  #[371293,6940323,129730653,2424965283,45328197213,847288609443],
  #[1713660,32594692,619783164,11781692676,223900344828,4253876969220],
  #[3163680,61213152,1183884832,22886984160,442266617376,8542765271520],
  #[2920320,57462912,1130221440,22220607616,436679413632,8577920684160],
  #[1347840,26963712,539267328,10782207744,215519367424,4306610384640],
  #[248832,5059584,102878208,2091856896,42534423552,864866612224]]
def bo:aj:=#[
  #[1,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,0],
  #[0,0,0,0,0,0,0,0,1,0,0],
  #[0,0,0,0,0,0,0,0,0,1,0],
  #[0,0,0,0,0,0,0,0,0,0,1]]
def aX:aj:=#[
  #[1024,0,0,0,0,0,0,0,0,0,0],
  #[5120,512,0,0,0,0,0,0,0,0,0],
  #[11520,2304,256,0,0,0,0,0,0,0,0],
  #[15360,4608,1024,128,0,0,0,0,0,0,0],
  #[13440,5376,1792,448,64,0,0,0,0,0,0],
  #[8064,4032,1792,672,192,32,0,0,0,0,0],
  #[3360,2016,1120,560,240,80,16,0,0,0,0],
  #[960,672,448,280,160,80,32,8,0,0,0],
  #[180,144,112,84,60,40,24,12,4,0,0],
  #[20,18,16,14,12,10,8,6,4,2,0],
  #[1,1,1,1,1,1,1,1,1,1,1]]
def ci:aj:=#[
  #[1,1,1,1,1,1,1,1,1,1,1],
  #[0,2,4,6,8,10,12,14,16,18,20],
  #[0,0,4,12,24,40,60,84,112,144,180],
  #[0,0,0,8,32,80,160,280,448,672,960],
  #[0,0,0,0,16,80,240,560,1120,2016,3360],
  #[0,0,0,0,0,32,192,672,1792,4032,8064],
  #[0,0,0,0,0,0,64,448,1792,5376,13440],
  #[0,0,0,0,0,0,0,128,1024,4608,15360],
  #[0,0,0,0,0,0,0,0,256,2304,11520],
  #[0,0,0,0,0,0,0,0,0,512,5120],
  #[0,0,0,0,0,0,0,0,0,0,1024]]
def bw:aj:=#[
  #[1048576,0,0,0,0,0,0,0,0,0,0],
  #[7864320,262144,0,0,0,0,0,0,0,0,0],
  #[26542080,1769472,65536,0,0,0,0,0,0,0,0],
  #[53084160,5308416,393216,16384,0,0,0,0,0,0,0],
  #[69672960,9289728,1032192,86016,4096,0,0,0,0,0,0],
  #[62705664,10450944,1548288,193536,18432,1024,0,0,0,0,0],
  #[39191040,7838208,1451520,241920,34560,3840,256,0,0,0,0],
  #[16796160,3919104,870912,181440,34560,5760,768,64,0,0,0],
  #[4723920,1259712,326592,81648,19440,4320,864,144,16,0,0],
  #[787320,236196,69984,20412,5832,1620,432,108,24,4,0],
  #[59049,19683,6561,2187,729,243,81,27,9,3,1]]
def dN:aj:=#[
  #[59049,19683,6561,2187,729,243,81,27,9,3,1],
  #[393660,157464,61236,23328,8748,3240,1188,432,156,56,20],
  #[1180980,551124,247860,107892,45684,18900,7668,3060,1204,468,180],
  #[2099520,1119744,575424,285120,136512,63360,28608,12608,5440,2304,960],
  #[2449440,1469664,852768,477792,258336,134880,68128,33376,15904,7392,3360],
  #[1959552,1306368,846720,532224,323712,190208,107904,59136,31360,16128,8064],
  #[1088640,798336,572544,400512,272512,179840,114816,70784,42112,24192,13440],
  #[414720,331776,261120,201728,152576,112640,80896,56320,37888,24576,15360],
  #[103680,89856,77056,65280,54528,44800,36096,28416,21760,16128,11520],
  #[15360,14336,13312,12288,11264,10240,9216,8192,7168,6144,5120],
  #[1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024]]
def eu:aj:=#[
  #[1024,1024,1024,1024,1024,1024,1024,1024,1024,1024,1024],
  #[5120,6144,7168,8192,9216,10240,11264,12288,13312,14336,15360],
  #[11520,16128,21760,28416,36096,44800,54528,65280,77056,89856,103680],
  #[15360,24576,37888,56320,80896,112640,152576,201728,261120,331776,414720],
  #[13440,24192,42112,70784,114816,179840,272512,400512,572544,798336,1088640],
  #[8064,16128,31360,59136,107904,190208,323712,532224,846720,1306368,1959552],
  #[3360,7392,15904,33376,68128,134880,258336,477792,852768,1469664,2449440],
  #[960,2304,5440,12608,28608,63360,136512,285120,575424,1119744,2099520],
  #[180,468,1204,3060,7668,18900,45684,107892,247860,551124,1180980],
  #[20,56,156,432,1188,3240,8748,23328,61236,157464,393660],
  #[1,3,9,27,81,243,729,2187,6561,19683,59049]]
def fj:aj:=#[
  #[1,3,9,27,81,243,729,2187,6561,19683,59049],
  #[0,4,24,108,432,1620,5832,20412,69984,236196,787320],
  #[0,0,16,144,864,4320,19440,81648,326592,1259712,4723920],
  #[0,0,0,64,768,5760,34560,181440,870912,3919104,16796160],
  #[0,0,0,0,256,3840,34560,241920,1451520,7838208,39191040],
  #[0,0,0,0,0,1024,18432,193536,1548288,10450944,62705664],
  #[0,0,0,0,0,0,4096,86016,1032192,9289728,69672960],
  #[0,0,0,0,0,0,0,16384,393216,5308416,53084160],
  #[0,0,0,0,0,0,0,0,65536,1769472,26542080],
  #[0,0,0,0,0,0,0,0,0,262144,7864320],
  #[0,0,0,0,0,0,0,0,0,0,1048576]]
def bk:aj:=#[
  #[1073741824,0,0,0,0,0,0,0,0,0,0],
  #[9395240960,134217728,0,0,0,0,0,0,0,0,0],
  #[36993761280,1056964608,16777216,0,0,0,0,0,0,0,0],
  #[86318776320,3699376128,117440512,2097152,0,0,0,0,0,0,0],
  #[132175626240,7552892928,359661568,12845056,262144,0,0,0,0,0,0],
  #[138784407552,9913171968,629407744,33718272,1376256,32768,0,0,0,0,0],
  #[101196963840,8674025472,688414720,49172480,3010560,143360,4096,0,0,0,0],
  #[50598481920,5059848192,481890304,43025920,3512320,250880,14336,512,0,0,0],
  #[16602626880,1897443072,210827008,22588608,2304960,219520,18816,1344,64,0,0],
  #[3228288560,415065672,52706752,6588344,806736,96040,10976,1176,112,8,0],
  #[282475249,40353607,5764801,823543,117649,16807,2401,343,49,7,1]]
def cv:aj:=#[
  #[282475249,40353607,5764801,823543,117649,16807,2401,343,49,7,1],
  #[2421216420,392006468,62589268,9882516,1546244,240100,37044,5684,868,132,20],
  #[9338977620,1689910236,299769652,52236156,8960532,1516060,253428,41916,6868,1116,180],
  #[21346234560,4269246912,835778496,160271552,30140096,5566400,1011136,180928,31936,5568,960],
  #[32019351840,7013762784,1505369376,316471008,65167648,13149920,2602272,505568,96544,18144,3360],
  #[32934190464,7841473920,1833826176,420819840,94679424,20873600,4508544,954240,198016,40320,8064],
  #[23524421760,6049137024,1532732544,382209408,93681792,22542720,5319808,1230208,278656,61824,13440],
  #[11522165760,3182312448,869170176,234482688,62401536,16358400,4217856,1068032,265216,64512,15360],
  #[3703553280,1093430016,320433408,93125376,26811648,7637760,2149632,596736,163072,43776,11520],
  #[705438720,221709312,69424128,21648384,6718464,2073600,635904,193536,58368,17408,5120],
  #[60466176,20155392,6718464,2239488,746496,248832,82944,27648,9216,3072,1024]]
def bv:aj:=#[
  #[60466176,20155392,6718464,2239488,746496,248832,82944,27648,9216,3072,1024],
  #[503884800,181398528,64945152,23141376,8211456,2903040,1022976,359424,125952,44032,15360],
  #[1889568000,730632960,280122624,106562304,40248576,15102720,5633280,2089728,771328,283392,103680],
  #[4199040000,1735603200,710415360,288064512,115762176,46126080,18232320,7152640,2786304,1078272,414720],
  #[6123600000,2694384000,1173916800,506459520,216383616,91570560,38392960,15953280,6572160,2685312,1088640],
  #[6123600000,2857680000,1321488000,605404800,274711680,123453568,54942336,24216192,10571904,4572288,1959552],
  #[4252500000,2097900000,1026900000,498540000,239956000,114463200,54095904,25322976,11739168,5388768,2449440],
  #[2025000000,1053000000,544200000,279400000,142440000,72072000,36175680,18004032,8880192,4339008,2099520],
  #[632812500,345937500,188312500,102037500,55012500,29497500,15722100,8325180,4376916,2283228,1180980],
  #[117187500,67187500,38437500,21937500,12487500,7087500,4009500,2259900,1268460,708588,393660],
  #[9765625,5859375,3515625,2109375,1265625,759375,455625,273375,164025,98415,59049]]
def ch:aj:=#[
  #[9765625,5859375,3515625,2109375,1265625,759375,455625,273375,164025,98415,59049],
  #[78125000,50000000,31875000,20250000,12825000,8100000,5103000,3207600,2012040,1259712,787320],
  #[281250000,191250000,129250000,86850000,58050000,38610000,25563600,16854480,11069136,7243344,4723920],
  #[600000000,432000000,308800000,219200000,154560000,108288000,75409920,52213248,35956224,24634368,16796160],
  #[840000000,638400000,481600000,360640000,268096000,197875200,145027584,105573888,76349952,54867456,39191040],
  #[806400000,645120000,512512000,404275200,316600320,246136832,189960192,145539072,110702592,83607552,62705664],
  #[537600000,451584000,377036800,312811520,257826816,211066880,171581440,138485760,110960640,88252416,69672960],
  #[245760000,216268800,189399040,165019648,142999552,123207680,105512960,89784320,75890688,63700992,53084160],
  #[73728000,67829760,62193664,56819712,51707904,46858240,42270720,37945344,33882112,30081024,26542080],
  #[13107200,12582912,12058624,11534336,11010048,10485760,9961472,9437184,8912896,8388608,7864320],
  #[1048576,1048576,1048576,1048576,1048576,1048576,1048576,1048576,1048576,1048576,1048576]]
def hG:aj:=#[
  #[1048576,1048576,1048576,1048576,1048576,1048576,1048576,1048576,1048576,1048576,1048576],
  #[7864320,8388608,8912896,9437184,9961472,10485760,11010048,11534336,12058624,12582912,13107200],
  #[26542080,30081024,33882112,37945344,42270720,46858240,51707904,56819712,62193664,67829760,73728000],
  #[53084160,63700992,75890688,89784320,105512960,123207680,142999552,165019648,189399040,216268800,245760000],
  #[69672960,88252416,110960640,138485760,171581440,211066880,257826816,312811520,377036800,451584000,537600000],
  #[62705664,83607552,110702592,145539072,189960192,246136832,316600320,404275200,512512000,645120000,806400000],
  #[39191040,54867456,76349952,105573888,145027584,197875200,268096000,360640000,481600000,638400000,840000000],
  #[16796160,24634368,35956224,52213248,75409920,108288000,154560000,219200000,308800000,432000000,600000000],
  #[4723920,7243344,11069136,16854480,25563600,38610000,58050000,86850000,129250000,191250000,281250000],
  #[787320,1259712,2012040,3207600,5103000,8100000,12825000,20250000,31875000,50000000,78125000],
  #[59049,98415,164025,273375,455625,759375,1265625,2109375,3515625,5859375,9765625]]
def hE:aj:=#[
  #[59049,98415,164025,273375,455625,759375,1265625,2109375,3515625,5859375,9765625],
  #[393660,708588,1268460,2259900,4009500,7087500,12487500,21937500,38437500,67187500,117187500],
  #[1180980,2283228,4376916,8325180,15722100,29497500,55012500,102037500,188312500,345937500,632812500],
  #[2099520,4339008,8880192,18004032,36175680,72072000,142440000,279400000,544200000,1053000000,2025000000],
  #[2449440,5388768,11739168,25322976,54095904,114463200,239956000,498540000,1026900000,2097900000,4252500000],
  #[1959552,4572288,10571904,24216192,54942336,123453568,274711680,605404800,1321488000,2857680000,6123600000],
  #[1088640,2685312,6572160,15953280,38392960,91570560,216383616,506459520,1173916800,2694384000,6123600000],
  #[414720,1078272,2786304,7152640,18232320,46126080,115762176,288064512,710415360,1735603200,4199040000],
  #[103680,283392,771328,2089728,5633280,15102720,40248576,106562304,280122624,730632960,1889568000],
  #[15360,44032,125952,359424,1022976,2903040,8211456,23141376,64945152,181398528,503884800],
  #[1024,3072,9216,27648,82944,248832,746496,2239488,6718464,20155392,60466176]]
def hB:aj:=#[
  #[1024,3072,9216,27648,82944,248832,746496,2239488,6718464,20155392,60466176],
  #[5120,17408,58368,193536,635904,2073600,6718464,21648384,69424128,221709312,705438720],
  #[11520,43776,163072,596736,2149632,7637760,26811648,93125376,320433408,1093430016,3703553280],
  #[15360,64512,265216,1068032,4217856,16358400,62401536,234482688,869170176,3182312448,11522165760],
  #[13440,61824,278656,1230208,5319808,22542720,93681792,382209408,1532732544,6049137024,23524421760],
  #[8064,40320,198016,954240,4508544,20873600,94679424,420819840,1833826176,7841473920,32934190464],
  #[3360,18144,96544,505568,2602272,13149920,65167648,316471008,1505369376,7013762784,32019351840],
  #[960,5568,31936,180928,1011136,5566400,30140096,160271552,835778496,4269246912,21346234560],
  #[180,1116,6868,41916,253428,1516060,8960532,52236156,299769652,1689910236,9338977620],
  #[20,132,868,5684,37044,240100,1546244,9882516,62589268,392006468,2421216420],
  #[1,7,49,343,2401,16807,117649,823543,5764801,40353607,282475249]]
def ho:aj:=#[
  #[1,7,49,343,2401,16807,117649,823543,5764801,40353607,282475249],
  #[0,8,112,1176,10976,96040,806736,6588344,52706752,415065672,3228288560],
  #[0,0,64,1344,18816,219520,2304960,22588608,210827008,1897443072,16602626880],
  #[0,0,0,512,14336,250880,3512320,43025920,481890304,5059848192,50598481920],
  #[0,0,0,0,4096,143360,3010560,49172480,688414720,8674025472,101196963840],
  #[0,0,0,0,0,32768,1376256,33718272,629407744,9913171968,138784407552],
  #[0,0,0,0,0,0,262144,12845056,359661568,7552892928,132175626240],
  #[0,0,0,0,0,0,0,2097152,117440512,3699376128,86318776320],
  #[0,0,0,0,0,0,0,0,16777216,1056964608,36993761280],
  #[0,0,0,0,0,0,0,0,0,134217728,9395240960],
  #[0,0,0,0,0,0,0,0,0,0,1073741824]]
def cn:aj:=#[
  #[1099511627776,0,0,0,0,0,0,0,0,0,0],
  #[10307921510400,68719476736,0,0,0,0,0,0,0,0,0],
  #[43486543872000,579820584960,4294967296,0,0,0,0,0,0,0,0],
  #[108716359680000,2174327193600,32212254720,268435456,0,0,0,0,0,0,0],
  #[178362777600000,4756340736000,105696460800,1761607680,16777216,0,0,0,0,0,0],
  #[200658124800000,6688604160000,198180864000,4954521600,94371840,1048576,0,0,0,0,0],
  #[156764160000000,6270566400000,232243200000,7741440000,221184000,4915200,65536,0,0,0,0],
  #[83980800000000,3919104000000,174182400000,7257600000,276480000,9216000,245760,4096,0,0,0],
  #[29524500000000,1574640000000,81648000000,4082400000,194400000,8640000,345600,11520,256,0,0],
  #[6150937500000,369056250000,21870000000,1275750000,72900000,4050000,216000,10800,480,16,0],
  #[576650390625,38443359375,2562890625,170859375,11390625,759375,50625,3375,225,15,1]]
def bt:aj:=#[
  #[576650390625,38443359375,2562890625,170859375,11390625,759375,50625,3375,225,15,1],
  #[5382070312500,399810937500,29387812500,2141437500,154912500,11137500,796500,56700,4020,284,20],
  #[22604695312500,1851432187500,149308312500,11873587500,932512500,72427500,5570100,424620,32116,2412,180],
  #[56260575000000,5036661000000,443280600000,38377800000,3271320000,274824000,22779840,1865024,150976,12096,960],
  #[91892272500000,8926677900000,852938100000,80147340000,7406964000,673471200,60280096,5315296,462112,39648,3360],
  #[102919345200000,10782026640000,1112949936000,113117558400,11314316160,1113309824,107755392,10260096,961408,88704,8064],
  #[80048379600000,8995913136000,998577820800,109388791680,11814898816,1257146240,131679360,13569920,1375360,137088,13440],
  #[42692469120000,5123096294400,608988871680,71646761984,8334384128,957608960,108559360,12129280,1334272,144384,15360],
  #[14942364192000,1906930287360,241818578176,30449443584,3804105984,471089920,57765120,7004928,838912,99072,11520],
  #[3099157017600,419124091904,56501638144,7589772288,1015411712,135224320,17912832,2358272,308224,39936,5120],
  #[289254654976,41322093568,5903156224,843308032,120472576,17210368,2458624,351232,50176,7168,1024]]
def ba:aj:=#[
  #[289254654976,41322093568,5903156224,843308032,120472576,17210368,2458624,351232,50176,7168,1024],
  #[2685936081920,407317779456,61561486336,9276388352,1394039808,208983040,31259648,4666368,695296,103424,15360],
  #[11223375770880,1800673475328,287357211904,45628988160,7211758848,1134918400,177886464,27777792,4322560,670464,103680],
  #[27791216194560,4703128894464,790902461440,132192836608,21965698048,3629480960,596513792,97541120,15873024,2571264,414720],
  #[45160726316160,8039601827712,1421918452864,249859815296,43624576128,7568785280,1305095296,223692672,38118528,6459264,1088640],
  #[50321952180864,9400804253568,1745391007360,322025698176,59036525184,10753755008,1946259072,349985664,62536320,11104128,1959552],
  #[38939605854240,7616758068192,1481846128672,286680800224,55140276256,10542236640,2003169312,378235872,70961184,13226976,2449440],
  #[20661831677760,4223187573696,859474977088,174116995520,35103771456,7041378240,1404876096,278728128,54976320,10777536,2099520],
  #[7194744959220,1533824749548,326002679860,69064953516,14580847476,3066792300,642452148,134004780,27821556,5747436,1180980],
  #[1484629912220,329555211284,73039273788,16160156532,3568868316,786569940,172974204,37945908,8301852,1810836,393660],
  #[137858491849,31813498119,7341576489,1694209959,390971529,90224199,20820969,4804839,1108809,255879,59049]]
def dg:aj:=#[
  #[137858491849,31813498119,7341576489,1694209959,390971529,90224199,20820969,4804839,1108809,255879,59049],
  #[1272539924760,306714751096,73792255992,17724042648,4250562264,1017914040,243445176,58150872,13874328,3306744,787320],
  #[5285935072080,1328260607856,332779519696,83139928560,20716093008,5148889200,1276690896,315849456,77973840,19210608,4723920],
  #[13011532485120,3403016188416,886825904640,230301280768,59605418496,15376458240,3954203136,1013783040,259158528,66064896,16796160],
  #[21018629399040,5712755682816,1546801611264,417237929472,112127222272,30021987840,8009335296,2129186304,564060672,148925952,39191040],
  #[23282174103552,6566767054848,1845361889280,516648996864,144105541632,40043204608,11085041664,3057094656,839946240,229920768,62705664],
  #[17909364695040,5235045064704,1525220057088,442870751232,128149364736,36950138880,10615595008,3038601216,866525184,246177792,69672960],
  #[9446697861120,2858231660544,862479581184,259528458240,77867384832,23292149760,6945374208,2064252928,611450880,180486144,53084160],
  #[3270010798080,1022926454784,319380848640,99516874752,30942756864,9599385600,2970943488,917176320,282394624,86704128,26542080],
  #[670771445760,216710774784,69943689216,22550151168,7261913088,2335703040,750256128,240648192,77070336,24641536,7864320],
  #[61917364224,20639121408,6879707136,2293235712,764411904,254803968,84934656,28311552,9437184,3145728,1048576]]
def aP:aj:=#[
  #[61917364224,20639121408,6879707136,2293235712,764411904,254803968,84934656,28311552,9437184,3145728,1048576],
  #[567575838720,196071653376,67650453504,23314563072,8026324992,2760376320,948436992,325582848,111673344,38273024,13107200],
  #[2341250334720,837174362112,298741727232,106396581888,37822464000,13421445120,4754571264,1681588224,593821696,209387520,73728000],
  #[5723056373760,2115796598784,780241600512,287026053120,105336668160,38568591360,14090108928,5136318464,1868431360,678297600,245760000],
  #[9180736266240,3505372028928,1334817792000,506932715520,192013148160,72540119040,27334352896,10274037760,3852083200,1440768000,537600000],
  #[10098809892864,3978319048704,1563095052288,612517441536,239382392832,93304500224,36270059520,14061465600,5436928000,2096640000,806400000],
  #[7714368668160,3132501216768,1268962877952,512802909696,206716043776,83118886400,33335616000,13334720000,5320000000,2116800000,840000000],
  #[4040859778560,1689814089216,705264231936,293753275904,122095930880,50638016000,20954560000,8651200000,3563200000,1464000000,600000000],
  #[1389045548880,597710508912,256833827536,110197536240,47208440400,20191270000,8621250000,3674550000,1563250000,663750000,281250000],
  #[282953722920,125185586504,55343565640,24447541800,10790417000,4758325000,2096325000,922625000,405625000,178125000,78125000],
  #[25937424601,11789738455,5358972025,2435896375,1107225625,503284375,228765625,103984375,47265625,21484375,9765625]]
def gw:aj:=#[
  #[25937424601,11789738455,5358972025,2435896375,1107225625,503284375,228765625,103984375,47265625,21484375,9765625],
  #[235794769100,110609182596,51835874860,24270385700,11354095500,5307362500,2478987500,1157062500,539687500,251562500,117187500],
  #[964614964500,466522873740,225264610516,108603131340,52281546900,25132607500,12065212500,5784487500,2769812500,1324687500,632812500],
  #[2338460520000,1164978513600,579216700480,287421804736,142355667520,70376504000,34729640000,17108600000,8413800000,4131000000,2025000000],
  #[3720278100000,1907488044000,975922208800,498244836320,253836212256,129050002400,65473876000,33151020000,16751700000,8448300000,4252500000],
  #[4058485200000,2139928560000,1125940816000,591162633600,309720005760,161919752576,84469092480,43970774400,22840272000,11838960000,6123600000],
  #[3074610000000,1665879600000,900869200000,486214960000,261895504000,140781820800,75521517696,40428581760,21596803200,11512368000,6123600000],
  #[1597200000000,888624000000,493609600000,273737600000,151547520000,83753856000,46204093440,25442159616,13983114240,7670246400,4199040000],
  #[544500000000,310860000000,177268000000,100965600000,57434400000,32628960000,18511545600,10487335680,5932590336,3350833920,1889568000],
  #[110000000000,64400000000,37680000000,22032000000,12873600000,7516800000,4385664000,2556748800,1489259520,866681856,503884800],
  #[10000000000,6000000000,3600000000,2160000000,1296000000,777600000,466560000,279936000,167961600,100776960,60466176]]
def cm:aj:=#[
  #[10000000000,6000000000,3600000000,2160000000,1296000000,777600000,466560000,279936000,167961600,100776960,60466176],
  #[90000000000,55600000000,34320000000,21168000000,13046400000,8035200000,4945536000,3041971200,1869972480,1148857344,705438720],
  #[364500000000,231660000000,147028000000,93189600000,58989600000,37294560000,23550393600,14854337280,9359006976,5890413312,3703553280],
  #[874800000000,571536000000,372758400000,242704000000,157764480000,102386304000,66342620160,42921944064,27728096256,17886790656,11522165760],
  #[1377810000000,924663600000,619390800000,414131760000,276383824000,184117756800,122432708736,81269709696,53851900032,35622695808,23524421760],
  #[1488034800000,1025090640000,704867184000,483775286400,331411962240,226609873024,154658915712,105355506816,71635390848,48617138304,32934190464],
  #[1116026100000,788658444000,556378048800,391836100320,275473594656,193323644640,135428073760,94698129120,66095880480,46046877408,32019351840],
  #[573956280000,415799438400,300800329920,217292341824,156734440128,112880900160,81169824960,58273230400,41766336192,29884728384,21346234560],
  #[193710244500,143776048140,106604938836,78960086604,58419695124,43173115020,31867656660,23493564108,17297697172,12718798092,9338977620],
  #[38742048900,29443957164,22365163044,16978477068,12881421252,9766835820,7400391012,5603386572,4239599364,3205229356,2421216420],
  #[3486784401,2711943423,2109289329,1640558367,1275989841,992436543,771895089,600362847,466948881,363182463,282475249]]
def fl:aj:=#[
  #[3486784401,2711943423,2109289329,1640558367,1275989841,992436543,771895089,600362847,466948881,363182463,282475249],
  #[30993639120,24794911296,19820623536,15832690272,12638375568,10081895040,8037510768,6403870368,5099378256,4058419904,3228288560],
  #[123974556480,101934635328,83704083264,68648005440,56232283968,46008648000,37601734464,30697918272,25035707200,20397513024,16602626880],
  #[293865615360,248153186304,209212968960,176104378368,148006268928,124203663360,104075661312,87084462080,72765435904,60718178304,50598481920],
  #[457124290560,396174385152,342749159424,296012537856,255208071168,219653038080,188732809216,161895473152,138646724608,118545014784,101196963840],
  #[487599243264,433421549568,384594739200,340672905216,301238452224,265901047808,234296573952,206086078464,180954726400,158610751488,138784407552],
  #[361184624640,329079324672,299352195072,271871115264,246508158976,223139594240,201645883392,181911683072,163825844224,147281412096,132175626240],
  #[183458856960,171228266496,159601655808,148562247680,138093264896,128177930240,118799466496,109941096448,101586042880,93717528576,86318776320],
  #[61152952320,58435043328,55784243200,53200551936,50683969536,48234496000,45852131328,43536875520,41288728576,39107690496,36993761280],
  #[12079595520,11811160064,11542724608,11274289152,11005853696,10737418240,10468982784,10200547328,9932111872,9663676416,9395240960],
  #[1073741824,1073741824,1073741824,1073741824,1073741824,1073741824,1073741824,1073741824,1073741824,1073741824,1073741824]]
def iy:aj:=#[
  #[282475249,363182463,466948881,600362847,771895089,992436543,1275989841,1640558367,2109289329,2711943423,3486784401],
  #[2421216420,3205229356,4239599364,5603386572,7400391012,9766835820,12881421252,16978477068,22365163044,29443957164,38742048900],
  #[9338977620,12718798092,17297697172,23493564108,31867656660,43173115020,58419695124,78960086604,106604938836,143776048140,193710244500],
  #[21346234560,29884728384,41766336192,58273230400,81169824960,112880900160,156734440128,217292341824,300800329920,415799438400,573956280000],
  #[32019351840,46046877408,66095880480,94698129120,135428073760,193323644640,275473594656,391836100320,556378048800,788658444000,1116026100000],
  #[32934190464,48617138304,71635390848,105355506816,154658915712,226609873024,331411962240,483775286400,704867184000,1025090640000,1488034800000],
  #[23524421760,35622695808,53851900032,81269709696,122432708736,184117756800,276383824000,414131760000,619390800000,924663600000,1377810000000],
  #[11522165760,17886790656,27728096256,42921944064,66342620160,102386304000,157764480000,242704000000,372758400000,571536000000,874800000000],
  #[3703553280,5890413312,9359006976,14854337280,23550393600,37294560000,58989600000,93189600000,147028000000,231660000000,364500000000],
  #[705438720,1148857344,1869972480,3041971200,4945536000,8035200000,13046400000,21168000000,34320000000,55600000000,90000000000],
  #[60466176,100776960,167961600,279936000,466560000,777600000,1296000000,2160000000,3600000000,6000000000,10000000000]]
def gP:aj:=#[
  #[60466176,100776960,167961600,279936000,466560000,777600000,1296000000,2160000000,3600000000,6000000000,10000000000],
  #[503884800,866681856,1489259520,2556748800,4385664000,7516800000,12873600000,22032000000,37680000000,64400000000,110000000000],
  #[1889568000,3350833920,5932590336,10487335680,18511545600,32628960000,57434400000,100965600000,177268000000,310860000000,544500000000],
  #[4199040000,7670246400,13983114240,25442159616,46204093440,83753856000,151547520000,273737600000,493609600000,888624000000,1597200000000],
  #[6123600000,11512368000,21596803200,40428581760,75521517696,140781820800,261895504000,486214960000,900869200000,1665879600000,3074610000000],
  #[6123600000,11838960000,22840272000,43970774400,84469092480,161919752576,309720005760,591162633600,1125940816000,2139928560000,4058485200000],
  #[4252500000,8448300000,16751700000,33151020000,65473876000,129050002400,253836212256,498244836320,975922208800,1907488044000,3720278100000],
  #[2025000000,4131000000,8413800000,17108600000,34729640000,70376504000,142355667520,287421804736,579216700480,1164978513600,2338460520000],
  #[632812500,1324687500,2769812500,5784487500,12065212500,25132607500,52281546900,108603131340,225264610516,466522873740,964614964500],
  #[117187500,251562500,539687500,1157062500,2478987500,5307362500,11354095500,24270385700,51835874860,110609182596,235794769100],
  #[9765625,21484375,47265625,103984375,228765625,503284375,1107225625,2435896375,5358972025,11789738455,25937424601]]
def gO:aj:=#[
  #[9765625,21484375,47265625,103984375,228765625,503284375,1107225625,2435896375,5358972025,11789738455,25937424601],
  #[78125000,178125000,405625000,922625000,2096325000,4758325000,10790417000,24447541800,55343565640,125185586504,282953722920],
  #[281250000,663750000,1563250000,3674550000,8621250000,20191270000,47208440400,110197536240,256833827536,597710508912,1389045548880],
  #[600000000,1464000000,3563200000,8651200000,20954560000,50638016000,122095930880,293753275904,705264231936,1689814089216,4040859778560],
  #[840000000,2116800000,5320000000,13334720000,33335616000,83118886400,206716043776,512802909696,1268962877952,3132501216768,7714368668160],
  #[806400000,2096640000,5436928000,14061465600,36270059520,93304500224,239382392832,612517441536,1563095052288,3978319048704,10098809892864],
  #[537600000,1440768000,3852083200,10274037760,27334352896,72540119040,192013148160,506932715520,1334817792000,3505372028928,9180736266240],
  #[245760000,678297600,1868431360,5136318464,14090108928,38568591360,105336668160,287026053120,780241600512,2115796598784,5723056373760],
  #[73728000,209387520,593821696,1681588224,4754571264,13421445120,37822464000,106396581888,298741727232,837174362112,2341250334720],
  #[13107200,38273024,111673344,325582848,948436992,2760376320,8026324992,23314563072,67650453504,196071653376,567575838720],
  #[1048576,3145728,9437184,28311552,84934656,254803968,764411904,2293235712,6879707136,20639121408,61917364224]]
def er:aj:=#[
  #[1125899906842624,0,0,0,0,0,0,0,0,0,0],
  #[10907155347537920,35184372088832,0,0,0,0,0,0,0,0,0],
  #[47548380343173120,306763744149504,1099511627776,0,0,0,0,0,0,0,0],
  #[122833315886530560,1188709508579328,8521215115264,34359738368,0,0,0,0,0,0,0],
  #[208240855838883840,2686978785017856,28892245000192,233001975808,1073741824,0,0,0,0,0,0],
  #[242079994912702464,3904516046979072,55978724687872,677161992192,6241124352,33554432,0,0,0,0,0],
  #[195429162559733760,3782499920510976,67786736926720,1093334466560,15115223040,162529280,1048576,0,0,0,0],
  #[108184000702709760,2442864531996672,52534721118208,1059167764480,19523829760,314900480,4063232,32768,0,0,0],
  #[39301219005281280,1014225006587904,25446505541632,615641263104,14185282560,305059840,5904384,95232,1024,0,0],
  #[8460679091414720,245632618783008,7043229212416,198800824544,5496796992,147763360,3813248,92256,1984,32,0],
  #[819628286980801,26439622160671,852891037441,27512614111,887503681,28629151,923521,29791,961,31,1]]
def eq:aj:=#[
  #[819628286980801,26439622160671,852891037441,27512614111,887503681,28629151,923521,29791,961,31,1],
  #[7931886648201300,283159824430412,10014591536404,351451457676,12253276628,424819660,14657172,503564,17236,588,20],
  #[34542087016360500,1351969857414540,52188766457524,1989496961292,74993599284,2798566540,103499700,3797004,138292,5004,180],
  #[89140869719640000,3795675742900800,159159756903360,6575883257408,267905458112,10772118080,427879360,16805440,653248,25152,960],
  #[150964376138100000,6947607848076000,314973116992800,14065036550880,618698042656,26817594080,1145982240,48308960,2010400,82656,3360],
  #[175313469063600000,8671418899920000,423143260848000,20359303171200,965433386880,45106504832,2076200832,94157952,4208512,185472,8064],
  #[141381829890000000,7479554871600000,391228866000000,20217299760000,1031384016000,51905020800,2575225984,125899648,6063232,287616,13440],
  #[78183500400000000,4405177872000000,246045859200000,13612406400000,745338240000,40353408000,2158279680,113927168,5929984,304128,15360],
  #[28373044500000000,1696280940000000,100814868000000,5952722400000,348948000000,20291040000,1169337600,66712320,3763456,209664,11520],
  #[6101730000000000,385786800000000,24319440000000,1527984000000,95644800000,5961600000,369792000,22809600,1397760,84992,5120],
  #[590490000000000,39366000000000,2624400000000,174960000000,11664000000,777600000,51840000,3456000,230400,15360,1024]]
def eo:aj:=#[
  #[590490000000000,39366000000000,2624400000000,174960000000,11664000000,777600000,51840000,3456000,230400,15360,1024],
  #[5708070000000000,401533200000000,28168560000000,1971216000000,137635200000,9590400000,667008000,46310400,3210240,222208,15360],
  #[24830104500000000,1837998540000000,135456948000000,9941810400000,726861600000,52950240000,3844281600,278219520,20075776,1444608,103680],
  #[64006491600000000,4973377968000000,384416668800000,29563056000000,2262418560000,172328832000,13067473920,986647552,74191872,5557248,414720],
  #[108277648290000000,8811560343600000,713172373200000,57408870960000,4596559056000,366094588800,29007297664,2286807936,179399808,14007168,1088640],
  #[125602072016400000,10683394631280000,903982382352000,76087487548800,6370045845120,530434192768,43931350656,3618905472,296521344,24167808,1959552],
  #[101179446902100000,8978222184876000,793037972512800,69716198438880,6098784333856,530837153760,45965590560,3959232480,339202080,28903392,2449440],
  #[55889599241160000,5164969860907200,475550169119040,43614816701632,3983782767936,362321369280,32805069120,2956305600,265114944,23654592,2099520],
  #[20259979724920500,1946821040233740,186586558624564,17833131341964,1699367083956,161425425420,15282265140,1441562508,135456948,12675852,1180980],
  #[4352143792760700,434213886450148,43262689782972,4304141550756,427534389756,42394423140,4195981116,414448164,40844412,4015332,393660],
  #[420707233300201,43521437927607,4502217716649,465746660343,48180689001,4984209207,515607849,53338743,5517801,570807,59049]]
def en:aj:=#[
  #[420707233300201,43521437927607,4502217716649,465746660343,48180689001,4984209207,515607849,53338743,5517801,570807,59049],
  #[4062000873243320,436214872101992,46781664550008,5010791656104,536079390264,57289761000,6116175864,652326696,69511608,7400808,787320],
  #[17648693449264080,1964829911100336,218257331527888,24192982290096,2676272088528,295483466160,32564017872,3582469296,393461712,43145136,4723920],
  #[45440314168220160,5237947544514048,602136448109056,69035695390208,7894599891456,900529344000,102473427456,11633352192,1317689856,148925952,16796160],
  #[76778461870440960,9152900380614144,1087954164580864,128945131560448,15238944113152,1795876216320,211051381248,24734965248,2891137536,337042944,39191040],
  #[88957114442993664,10955309660467200,1345338410192896,164736834662400,20113813622784,2448713216000,297248477184,35978342400,4342173696,522547200,62705664],
  #[71574689781719040,9096684711174144,1153166113447936,145800710709248,18384920322048,2311932600320,289920458752,36253851648,4520484864,562028544,69672960],
  #[39489484017500160,5174484112637952,676604827795456,88277897838592,11491681632256,1492434944000,193353875456,24987435008,3220832256,414056448,53084160],
  #[14297916627025920,1929866579214336,260089689997312,34996801437696,4701203791872,630419292160,84382384128,11272912896,1502937088,199950336,26542080],
  #[3067752226488320,426160654123008,59152998596608,8203700535296,1136710385664,157351936000,21759524864,3005743104,414711808,57147392,7864320],
  #[296196766695424,42313823813632,6044831973376,863547424768,123363917824,17623416832,2517630976,359661568,51380224,7340032,1048576]]
def df:aj:=#[
  #[296196766695424,42313823813632,6044831973376,863547424768,123363917824,17623416832,2517630976,359661568,51380224,7340032,1048576],
  #[2856183107420160,420115822149632,61743640870912,9067247960064,1330567970816,195116400640,28593094656,4187488256,612892672,89653248,13107200],
  #[12393794555412480,1875463091453952,283405470466048,42768728260608,6445922058240,970299473920,145884512256,21908619264,3286564864,492503040,73728000],
  #[31869757428203520,4957517822164992,769837108690944,119343575859200,18470644613120,2854075105280,440318427136,67827269632,10432675840,1602355200,245760000],
  #[53780215660093440,8593452449390592,1370564177633280,218184489492480,34669586882560,5498983669760,870632595456,137599508480,21709004800,3419136000,537600000],
  #[62231392406679552,10207265421201408,1671110397702144,273081473667072,44541767725056,7251515936768,1178353643520,191121100800,30940672000,4999680000,806400000],
  #[50007368898224640,8413938259066368,1413289264439808,236982473473536,39668197630464,6628239244800,1105535296000,184058560000,30587200000,5073600000,840000000],
  #[27555080821470720,4752886956507648,818658177910272,140805437501952,24181885048320,4146645312000,709940160000,121352000000,20708800000,3528000000,600000000],
  #[9964114047049680,1760854016780208,310860001645776,54820860127920,9657133275600,1699233390000,298634850000,52419150000,9189250000,1608750000,281250000],
  #[2135167295796360,386363605906008,69875159396040,12629907941400,2281476213000,411866775000,74303325000,13395375000,2413125000,434375000,78125000],
  #[205891132094649,38127987424935,7060738412025,1307544150375,242137805625,44840334375,8303765625,1537734375,284765625,52734375,9765625]]
def cE:aj:=#[
  #[205891132094649,38127987424935,7060738412025,1307544150375,242137805625,44840334375,8303765625,1537734375,284765625,52734375,9765625],
  #[1982655346096620,376196142592692,71339608844460,13520975066100,2561279899500,484939912500,91771987500,17359312500,3282187500,620312500,117187500],
  #[8591506499752020,1669346846960364,324040046681556,62840464250220,12175366454100,2356891627500,455852812500,88094587500,17010812500,3282187500,632812500],
  #[22062140147511360,4387285989448128,871387770936384,172863965343168,34251966089280,6778994328000,1340153640000,264645400000,52204200000,10287000000,2025000000],
  #[37178791730065440,7562865326286816,1536368908288032,311692891412448,63151745585184,12778395256800,2582294356000,521170860000,105052500000,21149100000,4252500000],
  #[42962159332520064,8935149946649472,1855827780573312,384938413921152,79737186402432,16494745512832,3407572068480,703006819200,144840528000,29801520000,6123600000],
  #[34475806871775360,7327336731152256,1555409668176000,329763565272960,69825239386240,14766145630080,3118604720256,657788100480,138560284800,29148336000,6123600000],
  #[18970814363304960,4118450297674752,893171129730048,193498554096640,41874738447360,9052049710080,1954570355712,421555166208,90812482560,19539532800,4199040000],
  #[6850571853415680,1518445841013504,336314134004992,74430927477504,16459361568000,3636738743040,802857878784,177084340992,39023265024,8591235840,1889568000],
  #[1465965993323520,331617378546688,74984979803136,16948355134464,3829034806272,864671708160,195166153728,44029080576,9927650304,2237248512,503884800],
  #[141167095653376,32577022073856,7517774324736,1734870998016,400354845696,92389579776,21320672256,4920155136,1135420416,262020096,60466176]]
def de:aj:=#[
  #[141167095653376,32577022073856,7517774324736,1734870998016,400354845696,92389579776,21320672256,4920155136,1135420416,262020096,60466176],
  #[1357375919744000,319923062930432,75370506691584,17749064825856,4178062107648,983119887360,231247291392,54374022144,12780758016,3003153408,705438720],
  #[5873261191200000,1413197000467200,339783876001024,81637314700032,19600607280384,4702772355840,1127588117760,270188815104,64701234432,15484379904,3703553280],
  #[15059644080000000,3697721838720000,907081274444800,222309304275968,54434686405632,13317040788480,3255074933760,794955617280,193981713408,47295747072,11522165760],
  #[25340747250000000,6346882542000000,1588012163920000,396919588374400,99108288462976,24721789073280,6160505639040,1533641074560,381422805120,94769813376,23524421760],
  #[29239323750000000,7467273450000000,1905058246000000,485517112080000,123608945366400,31437190946432,7987039546752,2027105764992,513944307072,130168467072,32934190464],
  #[23428945312500000,6098734687500000,1586033312500000,412064607500000,106953222900000,27732776204000,7183884814624,1859036215008,480590383392,124113106656,32019351840],
  #[12873046875000000,3414328125000000,904856875000000,239606125000000,63394555000000,16758480200000,4426276702400,1168036482368,307950492864,81115691328,21346234560],
  #[4641723632812500,1253979492187500,338567382812500,91355742187500,24635132812500,6638872187500,1787910652500,481172645100,129404958676,34776573804,9338977620],
  #[991821289062500,272827148437500,75024414062500,20624023437500,5667539062500,1556898437500,427528062500,117354877500,32200531300,8831675132,2421216420],
  #[95367431640625,26702880859375,7476806640625,2093505859375,586181640625,164130859375,45956640625,12867859375,3603000625,1008840175,282475249]]
def gv:aj:=#[
  #[95367431640625,26702880859375,7476806640625,2093505859375,586181640625,164130859375,45956640625,12867859375,3603000625,1008840175,282475249],
  #[915527343750000,261230468750000,74511718750000,21246093750000,6056093750000,1725718750000,491604750000,140002310000,39859481200,11345128368,3228288560],
  #[3955078125000000,1149609375000000,333953125000000,96954375000000,28132125000000,8158255000000,2364600840000,684999537600,198335507776,57397652928,16602626880],
  #[10125000000000000,2997000000000000,886440000000000,261992000000000,77376320000000,22835724800000,6734627737600,1984768479232,584532938752,172034838528,50598481920],
  #[17010000000000000,5125680000000000,1543248000000000,464257920000000,139548390400000,41911675904000,12577458561024,3771391533056,1129963921408,338286993408,101196963840],
  #[19595520000000000,6009292800000000,1841301504000000,563716177920000,172436609433600,52702526701568,16094083547136,4910594260992,1497046319104,456005910528,138784407552],
  #[15676416000000000,4891041792000000,1524815953920000,474997417574400,147849308798976,45983095848960,14289755176960,4437067694080,1376604651520,426738450432,132175626240],
  #[8599633920000000,2728950497280000,865416196915200,274260119519232,86856670642176,27487874580480,8693030584320,2747185233920,867533062144,273753833472,86318776320],
  #[3095868211200000,998933476147200,322165983412224,103849943629824,33458818646016,10774244229120,3467598888960,1115399651328,358579437568,115209142272,36993761280],
  #[660451885056000,216628218298368,71035269414912,23287044243456,7631888449536,2500476272640,818996576256,268167020544,87778394112,28722593792,9395240960],
  #[63403380965376,21134460321792,7044820107264,2348273369088,782757789696,260919263232,86973087744,28991029248,9663676416,3221225472,1073741824]]
def el:aj:=#[
  #[63403380965376,21134460321792,7044820107264,2348273369088,782757789696,260919263232,86973087744,28991029248,9663676416,3221225472,1073741824],
  #[607615734251520,206060988137472,69861132730368,23678423138304,8023267344384,2717908992000,920465178624,311653564416,105495134208,35701915648,12079595520],
  #[2620342853959680,903828404699136,311598753251328,107372353683456,36981228699648,12731138703360,4380816310272,1506778546176,518030098432,178023038976,61152952320],
  #[6696431737896960,2348603595030528,823188044906496,288347041824768,100939969069056,35313942528000,12347208892416,4314546307072,1506778546176,525915389952,183458856960],
  #[11230474060431360,4003908143284224,1426473852862464,507854219378688,180680743452672,64236874629120,22822278135808,8102855835648,2874910703616,1019343273984,361184624640],
  #[12915045169496064,4679364191846400,1694216175353856,612972793036800,221617217470464,80067346432000,28906593583104,10428648652800,3759664398336,1354442342400,487599243264],
  #[10314098572861440,3796784112328704,1396732441337856,513476286210048,188640392716288,69255380459520,25408229548032,9315260817408,3412818468864,1249473060864,457124290560],
  #[5648196837519360,2111934469681152,789236942401536,294772205350912,110030632759296,41047285248000,15303642771456,5702175387648,2123330236416,790171987968,293865615360],
  #[2029820738483520,770743526786496,292537865257792,110986445025216,42089035620672,15954184128960,6044802355008,2289215411136,866529430848,327843827136,123974556480],
  #[432276638751120,166645776677968,64228627232208,24749232066576,9534335103504,3672073602000,1413907992144,544272111504,209455778448,80583461712,30993639120],
  #[41426511213649,16210373953167,6343189807761,2482117750863,971263467729,380059617807,148718980881,58194383823,22771715409,8910671247,3486784401]]
def fk:aj:=#[
  #[41426511213649,16210373953167,6343189807761,2482117750863,971263467729,380059617807,148718980881,58194383823,22771715409,8910671247,3486784401],
  #[396253585521860,157561702385372,62635168923012,24893122950684,9890934251076,3929118754140,1560471625476,619615564956,245978529732,97629963228,38742048900],
  #[1705613259420180,688986858153132,278196740475028,112281462982188,45298427948820,18267590498220,7363875054996,2967306492204,1195234192404,481262340780,193710244500],
  #[4350549763158720,1784929112315712,731908795735744,299954538294080,122862611286720,50298295222080,20580665685696,8416695604032,3440355353280,1405555156800,573956280000],
  #[7282441994852640,3033871091926752,1263136410622240,525578948282080,218555585616160,90828864718560,37724699547936,15659202152160,6496172071200,2693342988000,1116026100000],
  #[8358976898439552,3535219478786688,1494203704115584,631150460045952,266431336507776,112400124387968,47388972896640,19967187139200,8407866096000,3538216080000,1488034800000],
  #[6662952600205440,2860065819692928,1226969811937408,526063270764416,225416723224704,96533092937600,41314855504000,17671535280000,7554027600000,3227137200000,1377810000000],
  #[3641862290795520,1586297329824768,690608621857792,300512337359872,130698949258240,56814336128000,24684049280000,10718748800000,4651977600000,2017872000000,874800000000],
  #[1306320169524480,577259268588288,254996392811776,112599231824640,49701720710400,21929981920000,9672352800000,4264312800000,1879252000000,827820000000,364500000000],
  #[277671920092160,124458481179648,55773842375680,24988930841600,11193688704000,5013078400000,2244598400000,1004784000000,449680000000,201200000000,90000000000],
  #[26559922791424,12072692177920,5487587353600,2494357888000,1133799040000,515363200000,234256000000,106480000000,48400000000,22000000000,10000000000]]
def bi:aj:=#[
  #[26559922791424,12072692177920,5487587353600,2494357888000,1133799040000,515363200000,234256000000,106480000000,48400000000,22000000000,10000000000],
  #[253526535736320,116995362378752,53977904696320,24898226918400,11482292096000,5294185600000,2440521600000,1124816000000,518320000000,238800000000,110000000000],
  #[1089011710321920,510091199380224,238832953697536,111782896515840,52299151238400,24459946720000,11435661600000,5344600800000,2497012000000,1166220000000,544500000000],
  #[2772029808092160,1317614168521728,625984220488704,297252903123968,141084487132160,66930756992000,31737185920000,15042160000000,7126134400000,3374448000000,1597200000000],
  #[4630549793063040,2233087649122176,1076316532486272,518485490210688,249630118486144,120122029385600,57771714384000,27770037680000,13341605200000,6406369200000,3074610000000],
  #[5304084308417664,2594638644377472,1268531972813952,619845740502912,302707514051712,147747446671232,72073217631360,35138647420800,17121962704000,8338342320000,4058485200000],
  #[4219157972604960,2093140708487136,1037875488360480,514356637908960,254773260433440,126128130854880,62407529621536,30862231560160,15253919111200,7535254188000,3720278100000],
  #[2301358894148160,1157653261904832,582077052583488,292541431896000,146959039402560,73791159583680,37034677872192,18578306445248,9315241376320,4668417547200,2338460520000],
  #[823781876882580,420093095657004,214159033330452,109139447359404,55600472590740,28315445821740,14414953560084,7335752583852,3731764901524,1897660711980,964614964500],
  #[174741610247820,90320988154068,46677010628556,24117776289684,12459170883852,6435115685460,3323047096908,1715643448596,885574998924,457013134292,235794769100],
  #[16679880978201,8737080512391,4576565982681,2397248848071,1255701777561,657748550151,344534954841,180470690631,94532266521,49516901511,25937424601]]
def bn:aj:=#[
  #[16679880978201,8737080512391,4576565982681,2397248848071,1255701777561,657748550151,344534954841,180470690631,94532266521,49516901511,25937424601],
  #[158856009316200,84420622093752,44854309025064,23827200671736,12654864667368,6719855317560,3567651999912,1893770364024,1005070331496,533324895928,282953722920],
  #[680811468498000,366989801114160,197754718899024,106524266797872,57361716642384,30878102510640,16616397687120,8938894822704,4807222894672,2584466566704,1389045548880],
  #[1729044999360000,945211266316800,516481293565440,282088834288128,154001621233152,84037923002880,45839353781760,24992941304320,13621173063168,7420487956992,4040859778560],
  #[2881741665600000,1597308237504000,884919044620800,490005158469120,271194777616896,150019216596480,82946637283840,45839353781760,25320225047040,13979371101696,7714368668160],
  #[3293419046400000,1850587845120000,1039323059712000,583403762995200,327314654392320,183543533228032,102870319951872,57626004344832,32264466296832,18055447990272,10098809892864],
  #[2613824640000000,1488635366400000,847408665600000,482156989440000,274203759616000,155864121139200,88553396772864,50286243667968,28541495549952,16191480324096,9180736266240],
  #[1422489600000000,820979712000000,473629900800000,273128243200000,157439016960000,90713899008000,52245447966720,30076943597568,17307209170944,9954649571328,5723056373760],
  #[508032000000000,297077760000000,173667328000000,101492121600000,59293900800000,34629672960000,20218296729600,11800369889280,6884914692096,4015599058944,2341250334720],
  #[107520000000000,63692800000000,37724160000000,22339584000000,13226803200000,7829913600000,4634247168000,2742327705600,1622464266240,959719145472,567575838720],
  #[10240000000000,6144000000000,3686400000000,2211840000000,1327104000000,796262400000,477757440000,286654464000,171992678400,103195607040,61917364224]]
def ev:aj:=#[
  #[6131066257801,4194940071127,2870222153929,1963836210583,1343677407241,919358226007,629034575689,430392078103,294478790281,201485488087,137858491849],
  #[58083785600220,40285011533252,27935279587228,19368036473604,13425894093404,9305245202500,6448241075484,4467713717636,3095007852508,2143740334788,1484629912220],
  #[247620349137780,174058280505036,122311198708468,85921833731916,60340539761268,42362901082060,29732779344372,20862245242956,14634054676852,10262394458316,7194744959220],
  #[625567197821760,445579442659008,317249847625536,225790094414528,160634062312256,114235691960000,81208135917376,57707592809152,40992481880896,29108206825152,20661831677760],
  #[1037124564809760,748427902324704,539851456325664,389228689448928,280506377000992,202064069373920,145494007515168,104715754209248,75334022641696,54173121990624,38939605854240],
  #[1179046873678464,861876369648000,629739853900416,459916951536000,335737222959744,244974733040000,178667177130624,130247675376000,94906733224576,69123560688000,50321952180864],
  #[930826479219840,689138200404864,509986758427776,377246351922048,278935257011328,206154435150720,152297091114112,112460237239168,83006807438464,61239929971584,45160726316160],
  #[503906063938560,377782206999552,283123254998016,212104347282432,158840569230336,118907429760000,88979528365056,66558361791488,49767341618176,37197473983488,27791216194560],
  #[179019259557120,135887133862656,103119213065472,78231425723136,59333639484672,44987976149760,34100852421888,25840735070976,19575498519808,14824722721536,11223375770880],
  #[37688265169920,28960456393728,22250524843008,17092639097856,13128355666944,10081895040000,7741103053824,5942791701504,4561453145088,3500571640832,2685936081920],
  #[3570467226624,2777030065152,2159912272896,1679931767808,1306613597184,1016255020032,790420571136,614771555328,478155654144,371898842112,289254654976]]
def fv:aj:=#[
  #[1099511627776,1099511627776,1099511627776,1099511627776,1099511627776,1099511627776,1099511627776,1099511627776,1099511627776,1099511627776,1099511627776],
  #[10307921510400,10445360463872,10582799417344,10720238370816,10857677324288,10995116277760,11132555231232,11269994184704,11407433138176,11544872091648,11682311045120],
  #[43486543872000,44646185041920,45823006081024,47017006989312,48228187766784,49456548413440,50702088929280,51964809314304,53244709568512,54541789691904,55856049684480],
  #[108716359680000,113065014067200,117542517473280,122151017381888,126892661276672,131769596641280,136783970959360,141937931714560,147233626390528,152673202470912,158258807439360],
  #[178362777600000,187875459072000,197810926387200,208183272407040,219006858428416,230296314183680,242066537840640,254332696002560,267110223708160,280414824431616,294262470082560],
  #[200658124800000,214035333120000,228205264896000,243207556300800,259083353456640,275875345989632,293627800584192,312386594537472,332199249313792,353114964099072,375184649355264],
  #[156764160000000,169305292800000,182775398400000,197236408320000,212753793024000,229396719206400,247238211272704,266355317014528,286829277478912,308745701031936,332194741616640],
  #[83980800000000,91819008000000,100353945600000,109643673600000,119750676480000,130742157312000,142690348400640,155672838176768,169772914868224,185079927472128,201689664552960],
  #[29524500000000,32673780000000,36149652000000,39984775200000,44214919200000,48879240480000,54020580998400,59685790383360,65926073257216,72797363299584,80360725720320],
  #[6150937500000,6889050000000,7714642500000,8637921000000,9670257900000,10824321600000,12114219924000,13555658750400,15166117354080,16965042096512,18974060239520],
  #[576650390625,653537109375,740675390625,839432109375,951356390625,1078203909375,1221964430625,1384893021375,1569545424225,1778818147455,2015993900449]]
def gN:aj:=#[
  #[576650390625,653537109375,740675390625,839432109375,951356390625,1078203909375,1221964430625,1384893021375,1569545424225,1778818147455,2015993900449],
  #[5382070312500,6181692187500,7098865312500,8150721187500,9356869912500,10739756587500,12325068688500,14142201677100,16224791130420,18611320852588,21345817769460],
  #[22604695312500,26307559687500,30607657312500,35599976887500,41394427312500,48118155367500,55918219878900,64964676723660,75454137244276,87613872104268,101706543489780],
  #[56260575000000,66333897000000,78180341400000,92106930600000,108473028120000,127699132968000,150277131917760,176782248419392,207886965515712,244377244980288,287171416912320],
  #[91892272500000,109745628300000,131010736500000,156328775820000,186459436404000,222302470898400,264923103456544,315581977027296,375770437586208,447252092568288,532111743102240],
  #[102919345200000,124483398480000,150499251504000,181871844739200,219687147711360,265247784919168,320115558093696,386162178095232,465629765860224,561202973347968,676094920647552],
  #[80048379600000,98040205872000,120026343427200,146881902599040,179671032102016,219687147711360,268501588421760,328022437034880,400565594217600,488940617354112,596554341747840],
  #[42692469120000,52938661708800,65620809784320,81312087442432,100719018925056,124712122106880,154363499781120,190992931292160,236224358636544,292055076652032,360940442065920],
  #[14942364192000,18756224766720,23537359654144,29529364402944,37036700257536,46439769035520,58213684972800,72951640167168,91393975012608,114464330502912,143314587290880],
  #[3099157017600,3937405201408,5001659937792,6352639405056,8067308368896,10243205360640,13003916276736,16505996258304,20947720614912,26580144909312,33721079362560],
  #[289254654976,371898842112,478155654144,614771555328,790420571136,1016255020032,1306613597184,1679931767808,2159912272896,2777030065152,3570467226624]]
def ix:aj:=#[
  #[1152921504606846976,0,0,0,0,0,0,0,0,0,0],
  #[11349071060973649920,18014398509481984,0,0,0,0,0,0,0,0,0],
  #[50272838215406714880,159596311794941952,281474976710656,0,0,0,0,0,0,0,0],
  #[131966200315442626560,628410477692583936,2216615441596416,4398046511104,0,0,0,0,0,0,0],
  #[227332399762149212160,1443380315950153728,7636932888625152,30305289240576,68719476736,0,0,0,0,0,0],
  #[268536397219038756864,2131241247770148864,15035211624480768,89495307288576,405874409472,1073741824,0,0,0,0,0],
  #[220283763343742730240,2097940603273740288,18500358053560320,146828238520320,998831554560,5284823040,16777216,0,0,0,0],
  #[123909616880855285760,1376773520898392064,14569031967178752,144534047293440,1310966415360,10404495360,66060288,262144,0,0,0],
  #[45740073418909470720,580826329129009152,7170695421345792,85365421682688,967861923840,10241925120,97542144,774144,4096,0,0],
  #[10005641060386446720,142937729434092096,2016758087253504,28010528989632,381095632512,5040947520,64012032,762048,8064,64,0],
  #[984930291881790849,15633814156853823,248155780267521,3938980639167,62523502209,992436543,15752961,250047,3969,63,1]]
def iw:aj:=#[
  #[984930291881790849,15633814156853823,248155780267521,3938980639167,62523502209,992436543,15752961,250047,3969,63,1],
  #[9692964777249370260,169738553702984364,2946357518096916,50769083793708,869374411668,14807783340,251047188,4238892,71316,1196,20],
  #[42925986870675782580,822033747549039564,15537090298936500,290192414919372,5362370936244,98143447500,1780858548,32065740,573364,10188,180],
  #[112652325332567133120,2341876297236162624,47978479266669504,969217938722880,19319615404992,380308944960,7399723968,142434368,2714560,51264,960],
  #[194012338072754507040,4351121560464233184,96193784768302368,2096178271441632,45028539583776,953787552480,19930516768,411095776,8375584,168672,3360],
  #[229119332581157703552,5513880507585464448,130985856712368000,3070005927295104,70961793904512,1617207060608,36334763904,804886656,17584000,379008,8064],
  #[187902098148568487040,4829843997469604736,122801299944027264,3086232474229632,76612906456192,1877296135040,45380236416,1081695104,25416832,588672,13440],
  #[105668300092619013120,2889240770581595136,78337272523668480,2104658079515648,55986076630016,1473325859840,38322912256,984417280,24951808,623616,15360],
  #[38996634557990350080,1130163602653483776,32567210275384576,932586577662720,26520095010048,748349920000,20936207616,580129536,15904000,430848,11520],
  #[8528364524146037760,261134766279535616,7972935468454912,242650606414848,7358378906624,222236093440,6680810496,199764992,5936128,175104,5120],
  #[839299365868340224,27074173092527104,873360422339584,28172916849664,908803769344,29316250624,945685504,30505984,984064,31744,1024]]
def iv:aj:=#[
  #[839299365868340224,27074173092527104,873360422339584,28172916849664,908803769344,29316250624,945685504,30505984,984064,31744,1024],
  #[8257622793220766720,280348695571006464,9494272978336768,320807730578432,10817696480256,364088919040,12232899584,410354688,13745152,459776,15360],
  #[36559958979662910720,1303088966276721408,46259247864321280,1636000695134976,57653953172736,2025025350400,70905009408,2475436800,86185216,2992896,103680],
  #[95920752591803765760,3581176696447036416,133061389870978048,4921040015027200,181180499547136,6641876003840,242477782016,8817241088,319411200,11529216,414720],
  #[165153876438307290240,6445455357560591232,250285419715042432,9670509163328384,371808514505856,14225872442240,541713357952,20532392832,774716544,29102976,1088640],
  #[194988125085227316864,7939759720551297408,321749595341399680,12975070820401536,520666931385984,20790019150208,826018399872,32656466304,1284716160,50295168,1959552],
  #[159869296104823472160,6780284266317737952,286340683523612704,12039529564950496,503928851234848,20994634330080,870519414816,35920154592,1474871328,60256224,2449440],
  #[89880433754785546560,3964055089978378944,174228730386606400,7630132385194688,332890218385728,14466037037760,626036980032,26975851200,1157177664,49408704,2099520],
  #[33161531002269667380,1518661335164755788,69379603010994484,3161408414273100,143659849396788,6509066042700,293999797044,13235219532,593712180,26532684,1180980],
  #[7250370577557167420,344306334143116676,16329691775965116,773423859907332,36577776603708,1727130206340,81410821308,3830203908,179832636,8424324,393660],
  #[713342911662882601,35082438278502423,1725365816975529,84854056572567,4173150323241,205236901143,10093618089,496407447,24413481,1200663,59049]]
def iu:aj:=#[
  #[713342911662882601,35082438278502423,1725365816975529,84854056572567,4173150323241,205236901143,10093618089,496407447,24413481,1200663,59049],
  #[7016487655700484600,357342431426931784,18177624563545464,923657271544008,46885229861112,2377607816520,120461540472,6097945032,308436984,15588936,787320],
  #[31056584705559522000,1635986210719091760,86010998099217616,4513509119003184,236426928713424,12363364534320,645456269520,33644889648,1751151312,91014192,4723920],
  #[81459894309664320000,4433554903411238400,240720486346836480,13039260726183424,704691851340288,37999695029760,2044674869760,109789447680,5883259392,314648064,16796160],
  #[140217850860897600000,7876718616666816000,441330266931724800,24664214796910080,1374888134672896,76450001763840,4240463823360,234634821120,12951912960,713276928,39191040],
  #[165503037081715200000,9586514716208640000,553878731137536000,31919743824998400,1834800042332160,105195943604224,6015737843712,343130812416,19521589248,1107800064,62705664],
  #[135658227116160000000,8095015519718400000,481940681241600000,28625448176640000,1696185529344000,100262297395200,5911908130816,347718475776,20399726592,1193730048,69672960],
  #[76248183859200000000,4683221784576000000,287103058329600000,17566311628800000,1072616325120000,65358249984000,3973925437440,241086889984,14592638976,881197056,53084160],
  #[28124330112000000000,1776597027840000000,112073683968000000,7059911270400000,444065587200000,27887984640000,1748547993600,109444792320,6838091776,426442752,26542080],
  #[6147394560000000000,399076761600000000,25888481280000000,1678123008000000,108689817600000,7033651200000,454754304000,29373235200,1895301120,122159104,7864320],
  #[604661760000000000,40310784000000000,2687385600000000,179159040000000,11943936000000,796262400000,53084160000,3538944000,235929600,15728640,1048576]]
def it:aj:=#[
  #[604661760000000000,40310784000000000,2687385600000000,179159040000000,11943936000000,796262400000,53084160000,3538944000,235929600,15728640,1048576],
  #[5945840640000000000,407138918400000000,27859230720000000,1905057792000000,130188902400000,8891596800000,606928896000,41405644800,2823290880,192413696,13107200],
  #[26310344832000000000,1849156439040000000,129810428928000000,9102324326400000,637557350400000,44609495040000,3118119321600,217736478720,15189999616,1058734080,73728000],
  #[68991570892800000000,4973629630464000000,358024756838400000,25735233945600000,1847277895680000,132415635456000,9479016284160,677670158336,48385884160,3450470400,245760000],
  #[118722994911360000000,8773428098534400000,647306664883200000,47682860682240000,3506970276864000,257529134899200,18882212601856,1382356541440,101050163200,7375872000,537600000],
  #[140093133995404800000,10605920878748160000,801662179659264000,60498221046681600,4558265687715840,342894919602176,25752913489920,1931061350400,144567808000,10805760000,806400000],
  #[114798540357345600000,8898508326004416000,688759484964364800,53232563273326080,4108061379191296,316546228313600,24353960256000,1870796480000,143483200000,10987200000,840000000],
  #[64505846486508480000,5116734941641689600,405377863061521920,32076460732361216,2534883965396480,200060254784000,15768141760000,1241089600000,97547200000,7656000000,600000000],
  #[23786530891900002000,1929799907388045360,156426340285513936,12668058220672560,1024939709768400,82843727230000,6689263650000,539557950000,43473250000,3498750000,281250000],
  #[5197797491192963400,431094164806286456,35737035322000840,2961073461598200,245219034557000,20296579675000,1678973325000,138804875000,11468125000,946875000,78125000],
  #[511116753300641401,43314979093274695,3670760940108025,311081435602375,26362833525625,2234138434375,189333765625,16045234375,1359765625,115234375,9765625]]
def is:aj:=#[
  #[511116753300641401,43314979093274695,3670760940108025,311081435602375,26362833525625,2234138434375,189333765625,16045234375,1359765625,115234375,9765625],
  #[5024537574819864620,435205417059207444,37678183480159660,3260555250449300,282037635955500,24386189012500,2107701987500,182099812500,15727187500,1357812500,117187500],
  #[22227191644542112980,1966801177664334252,173896673708943316,15363394320332460,1356307122354900,119650211267500,10547821612500,929212387500,81804812500,7197187500,632812500],
  #[58267892220720567360,5264883774005493696,475240997642284096,42856070506538944,3860930599289920,347504804696000,31248332840000,2807360600000,251989800000,22599000000,2025000000],
  #[100240526447510806560,9244859774060318688,851688536459018272,78376891165585376,7204862781497376,661603708997600,60688882516000,5561143980000,509058900000,46550700000,4252500000],
  #[118249841368589019264,11126957603940872064,1045864602532935808,98196517691776896,9209523629246592,862775927345024,80738079742080,7547073609600,704691792000,65726640000,6123600000],
  #[96871338974267840640,9296478000920385408,891254045446387840,85356946039093120,8166296031352960,780468104173440,74511651862656,7106041837440,676958083200,64420272000,6123600000],
  #[54416829641719464960,5324007762725796864,520443596326454272,50831176000732160,4960209939317760,483587726146560,47102905893888,4583627357184,445607101440,43278105600,4199040000],
  #[20060441435718616320,2000181945607011072,199308944363652352,19847425283635968,1975118744782080,196419749886720,19519602787584,1938390891264,192347571456,19072039680,1889568000],
  #[4382318656390507520,445147272051823616,45201851878124544,4588343374943232,465582735240192,47225095787520,4788254518272,485291824128,49163480064,4978381824,503884800],
  #[430804206899405824,44565952437869568,4610270941848576,476924580191232,49337025537024,5103830227968,527982437376,54618872832,5650228224,584506368,60466176]]
def ir:aj:=#[
  #[430804206899405824,44565952437869568,4610270941848576,476924580191232,49337025537024,5103830227968,527982437376,54618872832,5650228224,584506368,60466176],
  #[4233765481597608960,446171776705567744,47003566958846976,4950148228881408,521157775500288,54851508771840,5771394229248,607085632512,63841084416,6711745536,705438720],
  #[18723462862582529280,2009402487490708224,215524380090154240,23103668969079552,2475294107122944,265057466745600,28367860186368,3034535166720,324446010624,34672313088,3703553280],
  #[49068385432974904320,5361010531878564864,585292947216681984,63853779529200640,6961320618150912,758391497487360,82565227957248,8982722147328,976632007680,106113659904,11522165760],
  #[84389162878262874240,9383380603160747904,1042511368116613248,115731955276758912,12837464019488896,1422857122193280,157580434862208,17438345559936,1928294895744,213064048512,23524421760],
  #[99521012773675527552,11258577972581563008,1272620415085649280,143734148561291904,16220571193003392,1829014126369408,206068962524544,23198122797696,2609385287040,293271124608,32934190464],
  #[81504277702579095840,9378169158518175456,1078270639643068704,123881384059729632,14221634246314272,1631379286652640,186990409320736,21416072312544,2450833312032,280245565152,32019351840],
  #[45770875163024713920,5355164704494240576,626150790981685440,73164833310120768,8543543728257216,996966944043840,116258678268096,13547738155840,1577610971328,183577617216,21346234560],
  #[16868145803614711380,2006217462184302636,238497631355334996,28338721143567660,3365589095199828,399503876870700,47397365659476,5620239085356,666065107540,78892125228,9338977620],
  #[3683847934122753060,445270911819555996,53806598602644132,6500274239997468,785070948596004,94790144419740,11441692448676,1380656662812,166550042148,20084566684,2421216420],
  #[362033331456891249,44460233687688399,5460028698488049,670529840165199,82345769844849,10112638401999,1241902961649,152514398799,18729838449,2300155599,282475249]]
def iq:aj:=#[
  #[362033331456891249,44460233687688399,5460028698488049,670529840165199,82345769844849,10112638401999,1241902961649,152514398799,18729838449,2300155599,282475249],
  #[3556818695015071920,443933761934211984,55393975367116848,6910322563306512,861844448300976,107462623620240,13396366784304,1669631313168,208046726832,25918545296,3228288560],
  #[15724882651645581120,1994183113216206528,252784022235589440,32029156053349056,4056550592544576,513556189675200,64989434680128,8221010938560,1039535269696,131397932736,16602626880],
  #[41197353379749826560,5307127728619401216,683288662471446528,87923860985917440,11307604248170496,1453447155363840,186722302857216,23975350611968,3076869591040,394668158976,50598481920],
  #[70830537389745315840,9266551508132093952,1211556443639980032,158306459474386944,20672109935271936,2697764260208640,351850493059072,45861618245632,5974200623104,777770950656,101196963840],
  #[83505475659489214464,11092206039982276608,1472468307036733440,195343297680900096,25898536898002944,3431435775377408,454360296456192,60124129787904,7950993326080,1050796228608,138784407552],
  #[68367056095488245760,9218415082549542912,1242251380765753344,167303183360065536,22518431555780608,3029068643041280,407206843908096,54708403699712,7345548034048,985652527104,132175626240],
  #[38381505176414453760,5252205971509346304,718362897159290880,98203036106620928,13417799166722048,1832354431631360,250095559770112,34116720394240,4651466358784,633826443264,86318776320],
  #[14140554538679009280,1963375241711321088,272507933739188224,37808573534699520,5243641232621568,726947961241600,100738944466944,13954399076352,1932148080640,267412045824,36993761280],
  #[3087216585442590720,434841032836775936,61235874985148416,8621657488883712,1213618976718848,170796085411840,24031147327488,3380407697408,475399192576,66840428544,9395240960],
  #[303305489096114176,43329355585159168,6189907940737024,884272562962432,126324651851776,18046378835968,2578054119424,368293445632,52613349376,7516192768,1073741824]]
def ip:aj:=#[
  #[303305489096114176,43329355585159168,6189907940737024,884272562962432,126324651851776,18046378835968,2578054119424,368293445632,52613349376,7516192768,1073741824],
  #[2978893196479692800,431746078866407424,62562283829592064,9063793770364928,1312874060316672,190131491307520,27529935060992,3985461215232,576867794944,83483426816,12079595520],
  #[13165644038012928000,1935520655978004480,284445613339181056,41787800068030464,6136936985001984,900966614302720,132228034068480,19399880736768,2845365501952,417199030272,61152952320],
  #[34481448670986240000,5140870529128857600,766109667913891840,114117122493251584,16990993685413888,2528700331458560,376174291189760,55936664207360,8314234601472,1235289636864,183458856960],
  #[59264989903257600000,8959019252908032000,1353642090181427200,204422892777635840,30855939142189056,4655141751357440,701961624616960,105799019397120,15938200535040,2399871172608,361184624640],
  #[69848023814553600000,10703982870282240000,1639512879972352000,250993263368601600,38404919448698880,5873393063297024,897777337761792,137159415300096,20944026206208,3196483928064,487599243264],
  #[57167281395840000000,8879489422003200000,1378545585894400000,213916984314880000,33178654913536000,5143515997593600,796980570955776,123429870821376,19106290409472,2956070412288,457124290560],
  #[32083678334400000000,5050054304064000000,794568428684800000,124964706521600000,19645437335040000,3087107375616000,484903063941120,76132263481344,11947874512896,1874209591296,293865615360],
  #[11816533315125000000,1884506871555000000,300451430917000000,47886936550200000,7629978529800000,1215318903480000,193515162350400,30803113978560,4901467588416,779662210752,123974556480],
  #[2579005287031250000,416660074943750000,67303816841250000,10869855405750000,1755222376050000,283375822950000,45741835458000,7382140642800,1191150599760,192160562544,30993639120],
  #[253295162119140625,41448299255859375,6782448969140625,1109855285859375,181612683140625,29718439059375,4863017300625,795766467375,130216331025,21308126895,3486784401]]
def io:aj:=#[
  #[253295162119140625,41448299255859375,6782448969140625,1109855285859375,181612683140625,29718439059375,4863017300625,795766467375,130216331025,21308126895,3486784401],
  #[2486897955351562500,412305910173437500,68345162541562500,11327250311437500,1877031286762500,310992958237500,51518510554500,8533188704700,1413176020740,234001975356,38742048900],
  #[10987567330007812500,1845319388622187500,309823542219812500,52003490701387500,8726258726212500,1463873121067500,245505238218900,41162546535660,6899696377236,1156234926060,193710244500],
  #[28767449009475000000,4893372134541000000,832055851222200000,141428174278600000,24030372805560000,4081578072264000,693011836313280,117625116292416,19957598320320,3385066593600,573956280000],
  #[49427707843552500000,8514213916754700000,1466011466003700000,252318914458380000,43409306207476000,7465132145829600,1283260561348896,220503766099680,37874086336800,6502712076000,1116026100000],
  #[58234826695676400000,10156781221670160000,1770700927243248000,308567302263158400,53748951449973120,9358481622722176,1628756104544640,283349221545600,49272363504000,8564466960000,1488034800000],
  #[47646676387371600000,8412766699507632000,1484815680747907200,261958474126419840,46197380208560256,8143780522723200,1435018387024000,252761246640000,44502469200000,7832084400000,1377810000000],
  #[26731641817330560000,4777493426477798400,853546564963445760,152442150714971136,27216464844303360,4857415226496000,866609988480000,154555753600000,27554198400000,4910544000000,874800000000],
  #[9842104487289888000,1780194791438426880,321912234176322816,58196356702053120,10518174834105600,1900505449440000,343304762400000,61996946400000,11192788000000,2020140000000,364500000000],
  #[2147368251772339200,393033461839543296,71927062280340480,13161138915916800,2407861385856000,440458300800000,80558582400000,14731632000000,2693520000000,492400000000,90000000000],
  #[210832519264920576,39043059123133440,7230196133913600,1338925209984000,247949112960000,45916502400000,8503056000000,1574640000000,291600000000,54000000000,10000000000]]
def gM:aj:=#[
  #[210832519264920576,39043059123133440,7230196133913600,1338925209984000,247949112960000,45916502400000,8503056000000,1574640000000,291600000000,54000000000,10000000000],
  #[2069282133526072320,387827720623125504,72676860397931520,13617365283763200,2551120873344000,477871747200000,89502537600000,16761168000000,3138480000000,587600000000,110000000000],
  #[9139329423073486080,1733343120490666752,328660417234642176,62302394012670720,11807510221497600,2237226467040000,423800359200000,80262770400000,15197428000000,2876940000000,544500000000],
  #[23920220218414556160,4590141489850899456,880540502045746176,168863754210499584,32373441379722240,6204518953344000,1188764104320000,227694780800000,43599529600000,8346096000000,1597200000000],
  #[41085193060332408960,7975867667477528448,1547807156568715392,300263668796923776,58228622058508416,11288047615459200,2187512724304000,423772389040000,82066507600000,15887348400000,3074610000000],
  #[48389227382169281664,9502007613130376064,1865200762507678848,365998368538809216,71791982834320512,14077187914212224,2759300528223360,540661270934400,105899705296000,20735169840000,4058485200000],
  #[39577608815663147040,7860207145640437728,1560528051628361760,309714358727985120,61447232425699360,12186910666319840,2416208254142496,478876685043680,94876971296800,18790786476000,3720278100000],
  #[22196965790795204160,4458006965950064064,895080768985968192,179662134170156480,36051406836061760,7231988143117760,1450312246132288,290758313881024,58273096214080,11675295614400,2338460520000],
  #[8169716575778790420,1659063338170032492,336841282423976212,68374225408650348,13875947549017620,2815362575955820,571091597941524,115817778725484,23482317418516,4759936388460,964614964500],
  #[1781872339573151820,365837940857157236,75101632592059084,15415490480108532,3163817855524172,649247871644020,133215043723212,27329921150708,5606147301964,1149821037684,235794769100],
  #[174887470365513049,36297399509823463,7533422539774681,1563540527123047,324508411289689,67350802343143,13978468410841,2901191556967,602134096729,124971227623,25937424601]]
def et:aj:=#[
  #[174887470365513049,36297399509823463,7533422539774681,1563540527123047,324508411289689,67350802343143,13978468410841,2901191556967,602134096729,124971227623,25937424601],
  #[1715877067737109160,360110049339312024,75566818203434536,15855320062352408,3326350370269608,697768175218840,146354324493608,30693909988632,6436534632616,1349603514776,282953722920],
  #[7575759129254406480,1607512314509425584,341027952926355280,72332691648845232,15338740181726544,3252045308129200,689345124875088,146093678266800,30955803394384,6557978682288,1389045548880],
  #[19820854074024107520,4251846490770338304,911830294724836864,195493749270745600,41902057590840832,8978889804853760,1923516699196928,411961394713088,88207503859200,18881835692544,4040859778560],
  #[34032032466720637440,7379369594380353024,1599623549089366528,346644294615137792,75096325231919616,16263811297902080,3521240256168448,762148126096896,164912753263104,35673110871552,7714368668160],
  #[40067902375912599552,8781209374111469568,1923873843304591360,421369651800674304,92260165908099072,20194330948702208,4418846843203584,966613128155136,211378467041280,46209705873408,10098809892864],
  #[32759920181563760640,7255680434987851776,1606519951365382144,355603465868664832,78689534319665152,17407578473226240,3849722617798656,851117514153984,188112639762432,41563696914432,9180736266240],
  #[18366747702871326720,4110526118697762816,919715378387353600,205730723650469888,46007995584086016,10286194012323840,2299122635636736,513753012633600,114770491342848,25632355516416,5723056373760],
  #[6757576985018695680,1528055869761847296,345466571992662016,78089041561190400,17647780577476608,3987536692838400,900808579547136,203456780107776,45943305338880,10372448452608,2341250334720],
  #[1473350118326927360,336582450834046976,76883314201853952,17560097338687488,4010282630774784,915746563031040,209086912659456,47734083551232,10896309485568,2487014129664,567575838720],
  #[144555105949057024,33358870603628544,7698200908529664,1776507901968384,409963361992704,94606929690624,21832368390144,5038238859264,1162670505984,268308578304,61917364224]]
def ft:aj:=#[
  #[97656250000000000,27343750000000000,7656250000000000,2143750000000000,600250000000000,168070000000000,47059600000000,13176688000000,3689472640000,1033052339200,289254654976],
  #[957031250000000000,270468750000000000,76431250000000000,21596750000000000,6101970000000000,1723918000000000,486999632000000,137564622720000,38855417574400,10973967420416,3099157017600],
  #[4220507812500000000,1203792187500000000,343299812500000000,97888507500000000,27907876500000000,7955356780000000,2267415659040000,646162943865600,184116701875456,52454813725440,14942364192000],
  #[11029593750000000000,3174722250000000000,913626070000000000,262874506000000000,75621694960000000,21750187894400000,6254592298572800,1798270856324096,516930355092480,148569792537600,42692469120000],
  #[18915753281250000000,5494061238750000000,1595400273250000000,463182881630000000,134444297595600000,39015727678256000,11319959665630336,3283660956750720,952314576796800,276128791344000,80048379600000],
  #[22244925858750000000,6519125210850000000,1910081162878000000,559523583583440000,163866056248675200,47980371903618176,14045661964172160,4110785512041600,1202849945136000,351886142160000,102919345200000],
  #[18166689451312500000,5371408097359500000,1587852290895220000,469289878402290400,138669505903971616,40966514062168800,12099986783604000,3573125086860000,1054917731700000,311383529100000,91892272500000],
  #[10173346092735000000,3034563805947240000,905005049795761600,269853020377134656,80449693440392640,23979582153576000,7146250173720000,2129283498600000,634317528600000,188928369000000,56260575000000],
  #[3738704689080112500,1124968610934636300,338455404046023796,101813068102023180,30622865610122100,9209319892447500,2769159045712500,832541756287500,250265563312500,75219814687500,22604695312500],
  #[814206798955224500,247120071715553036,74997907395642420,22759228544604300,6906096125176500,2095433103487500,635741371912500,192864376687500,58504300312500,17745454687500,5382070312500],
  #[79792266297612001,24426203968656735,7477409378160225,2289002870865375,700715164550625,214504642209375,65664686390625,20101434609375,6153500390625,1883724609375,576650390625]]
def es:aj:=#[
  #[79792266297612001,24426203968656735,7477409378160225,2289002870865375,700715164550625,214504642209375,65664686390625,20101434609375,6153500390625,1883724609375,576650390625],
  #[781638526997015520,241404007657581664,74550280167562080,23020828872703200,7108207165836000,2194659740700000,677552355900000,209164315500000,64565707500000,19929037500000,6150937500000],
  #[3445590241456231680,1073524034412893952,334426758993300736,104167471054913280,32441864976057600,10102359627360000,3145457901600000,979241205600000,304818228000000,94872060000000,29524500000000],
  #[9000725528701992960,2828799451877769216,888895753001926656,279269914862977024,87724872264744960,27551625744384000,8651635937280000,2716291584000000,852672614400000,267618816000000,83980800000000],
  #[15429815192060559360,4891356380612395008,1550288587655872512,491259284682571776,155641102843641856,49300744146124800,15613441818624000,4943791964160000,1565086924800000,495374745600000,156764160000000],
  #[18137905205360984064,5799194181305892864,1853791073508261888,592470160007233536,189314857521119232,60480505904103424,19317842604195840,6168993752678400,1969620516864000,628728791040000,200658124800000],
  #[14806453228866109440,4774325735022133248,1539184110159790080,496119411187384320,159881644222709760,51514246944522240,16594803135348736,5344812827934720,1721108319436800,554113695744000,178362777600000],
  #[8288160407995023360,2695061683688177664,876210198530752512,284823816398438400,92570385760911360,30081188584488960,9773372028223488,3174824792817664,1031146485841920,334846387814400,108716359680000],
  #[3044630353957355520,998307367760166912,327296080121167872,107291044718051328,35166698298408960,11525093767249920,3776603398078464,1237375783010304,405363308363776,132778913955840,43486543872000],
  #[662776675691397120,219122084616339456,72439536889626624,23946126302380032,7915246769405952,2616150479339520,864628456292352,285735584268288,94420561035264,31198642438144,10307921510400],
  #[64925062108545024,21641687369515008,7213895789838336,2404631929946112,801543976648704,267181325549568,89060441849856,29686813949952,9895604649984,3298534883328,1099511627776]]
def bX:aj:=#[
  #[17080198121677824,8946770444688384,4686403566265344,2454782820424704,1285838620222464,673534515354624,352803793757184,184801987206144,96801040917504,50705307147264,26559922791424],
  #[166735267378283520,87957210735442944,46397424052159488,24473440846052352,12908483810804736,6808238499363840,3590656792740864,1893620362411008,998601214313472,526588882451456,277671920092160],
  #[732444210268888320,389105669891973888,206691576152382720,109784389377712896,58307092131568896,30964604192121600,16442710695468288,8730626349392640,4635342815124736,2460838706701056,1306320169524480],
  #[1906680166414248960,1019996381707785216,545595147210451968,291805702991631360,156051801050213376,83444142148899840,44614425837628416,23851048430916608,12749486097525760,6814456950445056,3641862290795520],
  #[3257245284291008640,1754599724569302912,945040706766076032,508941669334218624,274050572645275776,147549861767763840,79431446880303232,42755491427727232,23011095126726784,12383084239591296,6662952600205440],
  #[3815630190169467264,2069569452740001408,1122372682094401920,608607781404610176,329975145407908224,178882667555643008,96961337733101952,52549941900914304,28476669630048640,15429415856012928,8358976898439552],
  #[3103984876923574560,1695114621520864992,925603312395442464,505355369601951456,275876574805350688,150583895721862880,82184100300085536,44847937060136672,24470472005048608,13350184178706144,7282441994852640],
  #[1731474557195463360,952009355837784384,523383483695190720,287708158874032448,158138414977481408,86911110129316160,47760140765340352,26242666292234560,14417901395364544,7920407987790144,4350549763158720],
  #[633843364687624980,350859172601767788,194199860714407444,107480536830262380,59480582149804308,32914305630376300,18212011558657044,10076146997896812,5574347653932820,3083586975726444,1705613259420180],
  #[137500412445463620,76623342498645116,42697147988574916,23791239098553852,13256089026720068,7385733742569340,4114826141196228,2292390810515708,1277041070755396,711376990292604,396253585521860],
  #[13422659310152401,7529784491061103,4224025446205009,2369575250310127,1329273920905681,745690248312943,418314041736529,234663974632687,131640766257361,73847259119983,41426511213649]]
def dF:aj:=#[
  #[13422659310152401,7529784491061103,4224025446205009,2369575250310127,1329273920905681,745690248312943,418314041736529,234663974632687,131640766257361,73847259119983,41426511213649],
  #[130952773757584400,73972347322576944,41783360935525264,23600265907648688,13329389391393552,7528071223689520,4251454693534352,2400888682138032,1355774254391824,765568192107056,432276638751120],
  #[574914616496712000,327000216017154240,185975777236960576,105761778112115904,60140285431865664,34195342960457920,19441668529700160,11052627842497728,6282946306660672,3571307792056512,2029820738483520],
  #[1495712823406080000,856569197404262400,490489405737349120,280834240516132864,160777043641151488,92034759407144960,52678559907983360,30148824607232000,17252882485850112,9872065776881664,5648196837519360],
  #[2553656039961600000,1472400702065664000,848860991602892800,489321437168721920,282032514185895936,162536743838474240,93659437505781760,53963402832568320,31088164787527680,17907666797518848,10314098572861440],
  #[2989646095564800000,1735453099376640000,1007282889539584000,584568604173926400,339207117575946240,196806690028519424,114172151769464832,66225606769115136,38409366638297088,22273773553188864,12915045169496064],
  #[2430606581760000000,1420422773145600000,829982502092800000,484918115368960000,283279962210304000,165466886622412800,96639338590765056,56434442909515776,32952002045018112,19238290346999808,11230474060431360],
  #[1355041996800000000,797161291776000000,468916004454400000,275803013120000000,162202575175680000,95382996516864000,56083918419394560,32973086181556224,19383598297645056,11393638927958016,6696431737896960],
  #[495747072000000000,293578997760000000,173842628608000000,102932781465600000,60942031257600000,36078260060160000,21356955146649600,12641477150638080,7482051485761536,4427999663357952,2620342853959680],
  #[107479040000000000,64067993600000000,38189137920000000,22762487808000000,13566895718400000,8085779251200000,4818852642816000,2871742640947200,1711304217722880,1019737710526464,607615734251520],
  #[10485760000000000,6291456000000000,3774873600000000,2264924160000000,1358954496000000,815372697600000,489223618560000,293534171136000,176120502681600,105672301608960,63403380965376]]
def gL:aj:=#[
  #[10485760000000000,6291456000000000,3774873600000000,2264924160000000,1358954496000000,815372697600000,489223618560000,293534171136000,176120502681600,105672301608960,63403380965376],
  #[102236160000000000,61761126400000000,37308334080000000,22535995392000000,13612194201600000,8221674700800000,4965619728384000,2998940781772800,1811105835909120,1093708321652736,660451885056000],
  #[448561152000000000,272817192960000000,165915394048000000,100894349721600000,61349717606400000,37301319106560000,22677858916761600,13786260418068480,8380266049437696,5093735163494400,3095868211200000],
  #[1166258995200000000,714109353984000000,437208848793600000,267650439577600000,163833257656320000,100274741968896000,61367257179095040,37552412222816256,22977100696780800,14057534914560000,8599633920000000],
  #[1989929410560000000,1226612898201600000,756007457587200000,465900826460160000,287084594397184000,176878669253836800,108965839533244416,67120437539635200,41339846983680000,25458499584000000,15676416000000000],
  #[2328217410355200000,1444688752066560000,896339041468416000,556054780074393600,344913405044981760,213919212002738176,132659001940377600,82256624271360000,50997897216000000,31614105600000000,19595520000000000],
  #[1891676645913600000,1181570335755264000,737942106063052800,460823753983057920,287737920017473536,179642398460928000,112142419686400000,69997119360000000,43685712000000000,27261360000000000,17010000000000000],
  #[1053934131294720000,662627305111449600,416564289502433280,261849229857386496,164579912136806400,103432808793600000,64997325120000000,40840216000000000,25658760000000000,16119000000000000,10125000000000000],
  #[385344666754632000,243854009628315840,154304289206773056,97632255352132800,61769707538760000,39077281035000000,24719482125000000,15635806875000000,9889328125000000,6254296875000000,3955078125000000],
  #[83491344463503600,53177564012139216,33868612448377200,21569899254930000,13736634297750000,8747698781250000,5570424843750000,3547019531250000,2258496093750000,1437988281250000,915527343750000],
  #[8140406085191601,5218209028968975,3345005787800625,2144234479359375,1374509281640625,881095693359375,564804931640625,362054443359375,232086181640625,148773193359375,95367431640625]]
def gK:aj:=#[
  #[8140406085191601,5218209028968975,3345005787800625,2144234479359375,1374509281640625,881095693359375,564804931640625,362054443359375,232086181640625,148773193359375,95367431640625],
  #[79316777240328420,51186616567240284,33031503307635300,21314790332257500,13753551335062500,8874215085937500,5725673789062500,3694069335937500,2383227539062500,1537475585937500,991821289062500],
  #[347773561746055380,225935482624225452,146770306940095956,95336275048080300,61921960874572500,40215927777187500,26116722632812500,16959255117187500,11011911132812500,7149682617187500,4641723632812500],
  #[903616775818810560,590948299003772736,386429701528218816,252666463251818304,165188979982353600,107986928891400000,70585945755000000,46134147125000000,30149786875000000,19701703125000000,12873046875000000],
  #[1540782451075664160,1014296463744546528,667634325888190752,439402686753060576,289159332667803936,190266499958028000,125180941318900000,82350270047500000,54168017312500000,35626414687500000,23428945312500000],
  #[1801530250488468864,1193726522253492864,790891454613955968,523935301072450176,347046095923443072,229850462795997824,152213199966422400,100787800298640000,66728650534000000,44173870650000000,29239323750000000],
  #[1462780972618842240,975582127757397888,650578653774241920,433797505732456320,289218046823186560,192803386624135040,128515258963468416,85653545176035200,57080326073680000,38034512334000000,25340747250000000],
  #[814442153252981760,546698417041880064,366938638572260352,246261685759063040,165256192659983360,110885778004751360,74396222095756288,49909424839865344,33478856532659200,22455087757440000,15059644080000000],
  #[297584632919358720,201040306665898752,135807647281806592,91734659643065088,61959871788023040,41846108709733120,28259654005849344,19082948223615744,12885184697072896,8699655192134400,5873261191200000],
  #[64434279492510720,43808353587485696,29783749135688704,20248089520069632,13764827199398912,9357056807787520,6360471651935232,4323352896232448,2938550198232064,1997222045604864,1357375919744000],
  #[6278211847988224,4295618632834048,2939107485623296,2010968279636992,1375925665014784,941422823431168,644131405505536,440721487977472,301546281247744,206321139801088,141167095653376]]
def fZ:aj:=#[
  #[13744803133596058624,7710499318846569472,4325402056913929216,2426445056317570048,1361176495007417344,763586814272453632,428353578738205696,240295910023871488,134800144647537664,75619593338862592,42420747482776576],
  #[135771835831863505920,76426338423392242688,43020091083558581248,24215561426303978496,13630529843430585344,7672306537891302400,4318512696780616704,2430734555374029824,1368157141486302208,770068881053125632,433429376454456320],
  #[603522367813588389120,340887460868632670976,192539435708393819392,108747534731496911616,61420061797161798912,34689035557822984960,19591396518311202048,11064449239093998336,6248639763908693248,3528844334443328256,1992832893915598080],
  #[1589766237167501122560,901011144714444628992,510640597869637671936,289393544720080397312,164002587608950578176,92939634808471577600,52667131151514213376,29844674158093493248,16911515910159932416,9582675727818974208,5429747595016412160],
  #[2748162977054796147840,1562836675238087324544,888733200427930037376,505377538990624879488,287373826818140564608,163404966241084699520,92911629997748890752,52827701673317610368,30035867971707923584,17076761469789565824,9708624775871736960],
  #[3257578553289343726464,1858811008275611671680,1060624888807389123456,605166154231853612160,345281798231161582464,196996711140953398400,112390732878014354304,64119225448099167360,36579037116465214336,20867119792374602880,11903618203460129664],
  #[2681543321305252457760,1535286501394100277984,878983908044924906784,503221598185776730848,288087525716082453792,164921184114477585120,94409396704531901728,54043163809501336288,30935208839805365536,17707288389299622624,10135327093525835040],
  #[1513623756276832397760,869524661916573576768,499498822707880245696,286929756946659106368,164818223796038371776,94672391341475073600,54378835634405071296,31233802630805175872,17939411024870320576,10303382476605091392,5917520166406388160],
  #[560686848742790049780,323175780145573234956,186272443383378378228,107361789636907186956,61878838686726835188,35663651211509230860,20554203199901735412,11845861084357304076,6826902933094918132,3934339908369010956,2267310715932882420],
  #[123077600943539279220,71178211494176916492,41163310750249165428,23805026499277600524,13766456076543094644,7961056703230437900,4603777513384066164,2662275221684231436,1539524311970482548,890256385709920268,514800017627272820],
  #[12157665459056928801,7054447858958958687,4093321597173716769,2375137223051415903,1378166043005142561,799676592854835807,464009874866386209,269240297761977183,156225851787813921,90649568321324127,52599132235830049]]
def eT:aj:=#[
  #[12157665459056928801,7054447858958958687,4093321597173716769,2375137223051415903,1378166043005142561,799676592854835807,464009874866386209,269240297761977183,156225851787813921,90649568321324127,52599132235830049],
  #[120075708237599296800,69910745685002257248,40703121193225169952,23697717961750717536,13796864783559756576,8032475153866278240,4676419983943658016,2722530733555312224,1584992723785795872,922734980716562272,537182627089328160],
  #[533669814389330208000,311768587863001301760,182130737370162418944,106396012799165240064,62152517049876792576,36306417267231793920,21207985434938062080,12388160691197031168,7236118639432738048,4226647263428788992,2468754201091380480],
  #[1405550128432803840000,823895309851722547200,482932256677062082560,283066795477240676352,165912921454322221056,97243391918131937280,56993933508447928320,33403028647880458240,19576352697200246784,11472722103541727232,6723415696589291520],
  #[2429345900994969600000,1428815292881485824000,840329791409229004800,494208702204364062720,290641746545270194176,170919888444254453760,100511146768820469760,59104819934686740480,34755107361142210560,20436261816740216832,12016317415180861440],
  #[2879224771549593600000,1699098075062599680000,1002646423129817088000,591648341955497164800,349112963630817607680,205994099373840007168,121543031782580944896,71711999307527749632,42309712783054209024,24961737145668599808,14726380491796119552],
  #[2369732322263040000000,1403115582416486400000,830758347236966400000,491861768813936640000,291204771082141696000,172401463521391411200,102063493985719025664,60420861707289624576,35767647461229723648,21172921884085321728,12533089780252016640],
  #[1337415067238400000000,794523617722368000000,471993706296115200000,280384732816998400000,166556366159216640000,98936557280428032000,58768011387029422080,34907102591626248192,20733622059974787072,12314735360876740608,7314143579964702720],
  #[495338913792000000000,295246453800960000000,175978030563328000000,104887490288025600000,62514443531059200000,37258763446517760000,22205873092401561600,13234226846792417280,7887158288880500736,4700388513407827968,2801161371050311680],
  #[108716359680000000000,65015067443200000000,38880191447040000000,23250805456896000000,13904097627340800000,8314627188326400000,4972077480148992000,2973227188381286400,1777924733203906560,1063147892027424768,635724566479503360],
  #[10737418240000000000,6442450944000000000,3865470566400000000,2319282339840000000,1391569403904000000,834941642342400000,500964985405440000,300578991243264000,180347394745958400,108208436847575040,64925062108545024]]
def eS:aj:=#[
  #[10737418240000000000,6442450944000000000,3865470566400000000,2319282339840000000,1391569403904000000,834941642342400000,500964985405440000,300578991243264000,180347394745958400,108208436847575040,64925062108545024],
  #[106032005120000000000,63833951436800000000,38429219880960000000,23134841339904000000,13927290450739200000,8384205658521600000,5047222227959808000,3038352636483993600,1829023161715261440,1101020844924076032,662776675691397120],
  #[471179722752000000000,284616409743360000000,171919286468608000000,103843813235097600000,62723178941644800000,37884969678274560000,22882175822698905600,13820355879716782080,8347044145482694656,5041245089477689344,3044630353957355520],
  #[1240773269913600000000,752002837512192000000,455758958087372800000,276210172244787200000,167391299748495360000,101441319393558528000,61473186939163115520,37251643423680626688,22573247936870744064,13678283775371378688,8288160407995023360],
  #[2144211307069440000000,1303897610020454400000,792878332877209600000,482121816463114240000,293152911876161536000,178245615320511283200,108375405218437791744,65891572250415464448,40060492609593802752,24355104698910375936,14806453228866109440],
  #[2540890398877286400000,1550264775011205120000,945828797428006912000,577039963586769715200,352035090258009784320,214759667549949919232,131010527260575793152,79918324455353352192,48749846224617603072,29736293567972769792,18137905205360984064],
  #[2090941057409433600000,1279973538434433024000,783515360294866124800,479602390559638814720,293563760402895077376,179684577319192494080,109978147096041226240,67311490805065973760,41196395065133629440,25212527953285349376,15429815192060559360],
  #[1179888168109608960000,724660429325040844800,445058631594934435840,273330976459922833408,167860836695873585152,103085785161594798080,63304854447621570560,38874430594895544320,23871506348220776448,14658324432457531392,9000725528701992960],
  #[436927337253089568000,269235731360511394560,165900553077896598784,102224404444461503232,62987289511204472064,38809923335870391040,23912453645972747520,14733195324292510464,9077393415081010432,5592638310282019584,3445590241456231680],
  #[95881276786094655200,59276475420669151392,36645974546291828704,22655074099081029536,14005543789366872288,8658241805060851360,5352475150859037152,3308832565934876064,2045455678297590496,1264446542312178848,781638526997015520],
  #[9468276082626847201,5872728203148297631,3642578252585652961,2259320688312620191,1401350806674916321,869192272494568351,539119257623213281,334390425614398111,207406719684879841,128644674234925471,79792266297612001]]
def eR:aj:=#[
  #[9468276082626847201,5872728203148297631,3642578252585652961,2259320688312620191,1401350806674916321,869192272494568351,539119257623213281,334390425614398111,207406719684879841,128644674234925471,79792266297612001],
  #[93484244866442288820,58178088642296801228,36205590505421230516,22531339667171374284,14021472344131454132,8725603644830515660,5429910001605228468,3378975946353086156,2102678715400006324,1308446942386330572,814206798955224500],
  #[415354049976218270580,259350250355160243084,161937096710061215092,101110794557274605964,63130646504085708660,39416179893797369740,24609367302688469364,15364485748056401292,9592400749002752884,5988641910949385100,3738704689080112500],
  #[1093590410063967092160,685117886889149393472,429205005467614653888,268876685163908348480,168434264222488026560,105510749878354479680,66092469482525789632,41399613688984656448,25931621515707006400,16242473704629480000,10173346092735000000],
  #[1889558113591538076960,1187704720149747692256,746524496269888146720,469209736048359502560,294901755888746417440,185342541255206662880,116482397415010618656,73203684553430463200,46003731004331380000,28909505646031500000,18166689451312500000],
  #[2238767587748961569664,1411855054526527857792,890344594559949040512,561452538419745178752,354042078805864156032,223245967569854997632,140766487029270883200,88756839747053520000,55961751353662000000,35283176280450000000,22244925858750000000],
  #[1842023964603575975040,1165479232910811751296,737396921054179032192,466536466619140514688,295159894157819493504,186731054222502192000,118130810722939600000,74730387045790000000,47273599329250000000,29903875758750000000,18915753281250000000],
  #[1039261260318834908160,659716706566561932288,418773676266786806784,265821668272006898688,168729282683233459200,107097561139420800000,67976328741360000000,43144436138000000000,27382987030000000000,17379038250000000000,11029593750000000000],
  #[384789770434505329920,245061501962540200704,156069647793458171136,99392486455724716800,63296597476438560000,40308704324460000000,25668999076500000000,16345966747500000000,10408875812500000000,6628092187500000000,4220507812500000000],
  #[84426447521494840320,53944143002536430592,34467159207108326400,22022268952844160000,14070644282448000000,8990031726000000000,5743858770000000000,3669792750000000000,2344631250000000000,1497968750000000000,957031250000000000],
  #[8335775831236199424,5343446045664230400,3425285926707840000,2195696106864000000,1407497504400000000,902241990000000000,578360250000000000,370743750000000000,237656250000000000,152343750000000000,97656250000000000]]
def dO:aj:=#[
  #[9695514708609891533824,6013673680023856774144,3730000130647708632064,2313544384832123075584,1434983226035114312704,890052887034437991424,552058119806170399744,342415795829143665664,212384480957316957184,131732146416563682304,81707280688754689024],
  #[96341506914667909544960,59855549784975246099456,37187262992014213184512,23103767833752359011328,14353909970370876079104,8917773501325413975040,5540404519852728974336,3442114663678498440192,2138493907071388023808,1328585566584619664384,825410284508848389120],
  #[430792877438056190465280,268089809223041240967936,166836078752052908283136,103823944329186530077440,64610479078819847755008,40207427829639062137600,25021164521006111544576,15570646634977815472896,9689551762796135077120,6029740731647489649408,3752247772945836299520],
  #[1141510240637549736760320,711559483549556722953216,443547190739654019650560,276481248286437003947008,172341060792946688398336,107425919096573466045440,66961725296205742478336,41738942056431966940160,26016776655912299271168,16216711657769410292736,10108096041405110031360],
  #[1984999611488397406170240,1239396435643670659748736,773850193787089614826624,483170474008796965688192,301675971447637569301632,188355322292456770720640,117601244960235665190016,73424803212453448635264,45842734452082099416192,28621678069427632624512,17869669787484033805440],
  #[2366923587369709312167552,1480305270275484571029888,925795463235112745242240,578995950396087324610944,362103497141825057181312,226457457552526974439808,141624128407239647858304,88569580573529271570816,55389652564948546965120,34639324083676880523648,21662416028092889960064],
  #[1959952548613103175159840,1227802895445786426699744,769145682171185704718368,481820655068776271376352,301827685029659403505696,189073028570889665933280,118439600871586917830688,74192692706887009169376,46475296894667107029024,29112536825759572127712,18236217574670034915360],
  #[1112884448941255690777920,698309643822479766108864,438170630651010871399744,274938617043978326317760,172514447926975952500032,108246147019938270509760,67919841136916970493248,42616532675466503379648,26739716251359464781120,16777710782031761521344,10527029387127308784960],
  #[414690328679850815155380,260636699846078291095884,163811786779319383306420,102956232043789737979212,64708009513354582815924,40668798702209240148300,25560099805660949035188,16064293819375392744780,10096215681686938942644,6345319322221015638348,3987918020378585088180],
  #[91570156965874230632060,57647190165358313925764,36291186054517230405756,22846675276077966230148,14382807948064273724028,9054472939781973547140,5700087026130247998588,3588381516957351882372,2258991232627436406396,1422097213264533341316,895246902533968081020],
  #[9099059901039401398249,5737623759254144830743,3617992052013760116201,2281409000951351920407,1438595484676330191849,907139827916921585943,572018108049523802601,360699316540782525207,227447339729538025449,143422207854931621143,90438207500880449001]]
def eQ:aj:=#[
  #[9099059901039401398249,5737623759254144830743,3617992052013760116201,2281409000951351920407,1438595484676330191849,907139827916921585943,572018108049523802601,360699316540782525207,227447339729538025449,143422207854931621143,90438207500880449001],
  #[90411041054913797332920,57105285019724582689096,36068654985757971918264,22781504742949072177992,14389101745462330112952,9088323618556458171720,5740275134860228053432,3625604813858298621768,2289955561963324102584,1446346943834099081544,913517247483640899000],
  #[404258285481206915463120,255759553535374709965872,161809007160486056918992,102369697245629691509808,64764653689937090316240,40973454811179601769520,25921792784230769528784,16399303491483913399344,10374894645709928208336,6563566897347107300400,4152351124925640450000],
  #[1071155711848293483010560,678800978787154723628544,430159535900827794627072,272592496814728187799040,172741025054718940469760,109464763687050103580160,69366607718445352770048,43956573871832333673984,27854443297637220211200,17650719204146043840000,11184784174883880000000],
  #[1862582862003720515043840,1182282304664977977097728,750453238471459593208320,476346463029679502507520,302356366960986845954560,191916431206559080496640,121815364675648944554496,77319467202088769011200,49076378890182262080000,31149641044872504000000,19771083137421000000000],
  #[2220863132274499875262464,1412023546291789647949824,897757046801511314116608,570784861451373102084096,362896524463311715848192,230722479934670878388224,146687718119662991462400,93259768648953392640000,59291393054693184000000,37695170690654400000000,23964949257480000000000],
  #[1838931256023471234293760,1171113594600346844848128,745812109513232722501632,474959650544885140217856,302469004667543384825856,192620235914708978688000,122664760015005414400000,78115026396274560000000,49744631602512000000000,31677778384560000000000,20172516210000000000000],
  #[1044124753192580573429760,666036658667251543965696,424855411363237468962816,271007587205615922315264,172869754520431352217600,110269104213900902400000,70337339785390080000000,44865786767104000000000,28618171971840000000000,18254323296000000000000,11643588000000000000000],
  #[389052853896598493921280,248579548426306161672192,158825458523977192636416,101478203351091752140800,64837064631416463360000,41425889128565760000000,26467824449664000000000,16910737983360000000000,10804502608000000000000,6903111600000000000000,4410450000000000000000],
  #[85905513386934699294720,54977844971099512111104,35184649458783603916800,22517365770999889920000,14410557095141376000000,9222375232512000000000,5902060170240000000000,3777141888000000000000,2417251200000000000000,1546960000000000000000,990000000000000000000],
  #[8535834451185868210176,5471688750760171929600,3507492788948828160000,2248392813428736000000,1441277444505600000000,923895797760000000000,592240896000000000000,379641600000000000000,243360000000000000000,156000000000000000000,100000000000000000000]]
def ol:Bool:=((((decide (aB = ai 1 0 0 1) && decide (aG = ai 1 0 1 2)) && (decide (eG = ai 2 1 0 1) && decide (bz = ai 3 2 1 2))) && ((decide (bx = ai 4 3 0 1) && decide (bq = ai 7 6 1 2)) && (decide (bO = ai 8 7 0 1) && decide (dE = ai 13 12 3 4)))) && (((decide (aH = ai 15 14 1 2) && decide (bE = ai 16 15 0 1)) && (decide (fi = ai 25 24 7 8) && decide (fh = ai 26 25 6 7))) && ((decide (dC = ai 27 26 5 6) && decide (ek = ai 28 27 4 5)) && (decide (cC = ai 29 28 3 4) && decide (cl = ai 30 29 2 3)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
lemma cW:ol = true:=by decide +kernel
def ok:Bool:=((((decide (cB = ai 31 30 1 2) && decide (aO = ai 32 31 0 1)) && (decide (gu = ai 51 50 13 14) && decide (gt = ai 52 51 12 13))) && ((decide (ej = ai 53 52 11 12) && decide (db = ai 54 53 10 11)) && (decide (ei = ai 55 54 9 10) && decide (da = ai 56 55 8 9)))) && (((decide (eh = ai 57 56 7 8) && decide (eg = ai 58 57 6 7)) && (decide (gs = ai 59 58 5 6) && decide (fg = ai 60 59 4 5))) && ((decide (bj = ai 61 60 3 4) && decide (ck = ai 62 61 2 3)) && (decide (fU = ai 103 102 25 26) && decide (eO = ai 104 103 24 25)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
lemma cV:ok = true:=by decide +kernel
def oj:Bool:=((((decide (fS = ai 105 104 23 24) && decide (eN = ai 106 105 22 23)) && (decide (fQ = ai 107 106 21 22) && decide (eM = ai 108 107 20 21))) && ((decide (fO = ai 109 108 19 20) && decide (eL = ai 110 109 18 19)) && (decide (fM = ai 111 110 17 18) && decide (eK = ai 112 111 16 17)))) && (((decide (fK = ai 113 112 15 16) && decide (fJ = ai 114 113 14 15)) && (decide (fI = ai 115 114 13 14) && decide (fH = ai 116 115 12 13))) && ((decide (fG = ai 119 118 9 10) && decide (eJ = ai 120 119 8 9)) && (decide (cu = ai 121 120 7 8) && decide (dc = ai 122 121 6 7)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
lemma cU:oj = true:=by decide +kernel
def oi:Bool:=((decide (eI = ai 227 226 29 30) && decide (fD = ai 228 227 28 29)) && (decide (fC = ai 243 242 13 14) && decide (eH = ai 244 243 12 13)))
set_option maxRecDepth 10000 in set_option maxHeartbeats 2000000 in
lemma kJ:oi = true:=by decide +kernel
def ng:Bool:=((((decide (bo = af 1 0 0 1) && decide (aX = af 1 0 1 2)) && (decide (ci = af 2 1 0 1) && decide (bw = af 1 0 3 4))) && ((decide (dN = af 2 1 2 3) && decide (eu = af 3 2 1 2)) && (decide (fj = af 4 3 0 1) && decide (bk = af 1 0 7 8)))) && (((decide (cv = af 2 1 6 7) && decide (bv = af 3 2 5 6)) && (decide (ch = af 4 3 4 5) && decide (hG = af 5 4 3 4))) && ((decide (hE = af 6 5 2 3) && decide (hB = af 7 6 1 2)) && (decide (ho = af 8 7 0 1) && decide (cn = af 1 0 15 16)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
lemma cb:ng = true:=by decide +kernel
def nf:Bool:=((((decide (bt = af 2 1 14 15) && decide (ba = af 3 2 13 14)) && (decide (dg = af 4 3 12 13) && decide (aP = af 5 4 11 12))) && ((decide (gw = af 6 5 10 11) && decide (cm = af 7 6 9 10)) && (decide (fl = af 8 7 8 9) && decide (iy = af 10 9 6 7)))) && (((decide (gP = af 11 10 5 6) && decide (gO = af 12 11 4 5)) && (decide (er = af 1 0 31 32) && decide (eq = af 2 1 30 31))) && ((decide (eo = af 3 2 29 30) && decide (en = af 4 3 28 29)) && (decide (df = af 5 4 27 28) && decide (cE = af 6 5 26 27)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
lemma ca:nf = true:=by decide +kernel
def nd:Bool:=((((decide (de = af 7 6 25 26) && decide (gv = af 8 7 24 25)) && (decide (el = af 9 8 23 24) && decide (fk = af 10 9 22 23))) && ((decide (bi = af 11 10 21 22) && decide (bn = af 12 11 20 21)) && (decide (ev = af 14 13 18 19) && decide (fv = af 17 16 15 16)))) && (((decide (gN = af 18 17 14 15) && decide (ix = af 1 0 63 64)) && (decide (iw = af 2 1 62 63) && decide (iv = af 3 2 61 62))) && ((decide (iu = af 4 3 60 61) && decide (it = af 5 4 59 60)) && (decide (is = af 6 5 58 59) && decide (ir = af 7 6 57 58)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
lemma bZ:nd = true:=by decide +kernel
def nc:Bool:=((((decide (iq = af 8 7 56 57) && decide (ip = af 9 8 55 56)) && (decide (io = af 10 9 54 55) && decide (gM = af 11 10 53 54))) && ((decide (et = af 12 11 52 53) && decide (ft = af 15 14 49 50)) && (decide (es = af 16 15 48 49) && decide (bX = af 23 22 41 42)))) && (((decide (dF = af 24 23 40 41) && decide (gL = af 25 24 39 40)) && (decide (gK = af 26 25 38 39) && decide (fZ = af 47 46 81 82))) && ((decide (eT = af 48 47 80 81) && decide (eS = af 49 48 79 80)) && (decide (eR = af 50 49 78 79) && decide (dO = af 99 98 157 158)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
lemma bY:nc = true:=by decide +kernel
def nb:Bool:=decide (eQ = af 100 99 156 157)
set_option maxRecDepth 10000 in set_option maxHeartbeats 3000000 in
lemma om:nb = true:=by decide +kernel
lemma aq:aB = ai 1 0 0 1:=of_decide_eq_true (bL (bL (bL (bL (cW)))))
lemma as:aG = ai 1 0 1 2:=of_decide_eq_true (bR (bL (bL (bL (cW)))))
lemma dD:eG = ai 2 1 0 1:=of_decide_eq_true (bL (bR (bL (bL (cW)))))
lemma aW:bz = ai 3 2 1 2:=of_decide_eq_true (bR (bR (bL (bL (cW)))))
lemma aV:bx = ai 4 3 0 1:=of_decide_eq_true (bL (bL (bR (bL (cW)))))
lemma aK:bq = ai 7 6 1 2:=of_decide_eq_true (bR (bL (bR (bL (cW)))))
lemma bh:bO = ai 8 7 0 1:=of_decide_eq_true (bL (bR (bR (bL (cW)))))
lemma dn:dE = ai 13 12 3 4:=of_decide_eq_true (bR (bR (bR (bL (cW)))))
lemma aw:aH = ai 15 14 1 2:=of_decide_eq_true (bL (bL (bL (bR (cW)))))
lemma bm:bE = ai 16 15 0 1:=of_decide_eq_true (bR (bL (bL (bR (cW)))))
lemma fs:fi = ai 25 24 7 8:=of_decide_eq_true (bL (bR (bL (bR (cW)))))
lemma fr:fh = ai 26 25 6 7:=of_decide_eq_true (bR (bR (bL (bR (cW)))))
lemma dm:dC = ai 27 26 5 6:=of_decide_eq_true (bL (bL (bR (bR (cW)))))
lemma dZ:ek = ai 28 27 4 5:=of_decide_eq_true (bR (bL (bR (bR (cW)))))
lemma cf:cC = ai 29 28 3 4:=of_decide_eq_true (bL (bR (bR (bR (cW)))))
lemma bQ:cl = ai 30 29 2 3:=of_decide_eq_true (bR (bR (bR (bR (cW)))))
lemma ce:cB = ai 31 30 1 2:=of_decide_eq_true (bL (bL (bL (bL (cV)))))
lemma ay:aO = ai 32 31 0 1:=of_decide_eq_true (bR (bL (bL (bL (cV)))))
lemma gZ:gu = ai 51 50 13 14:=of_decide_eq_true (bL (bR (bL (bL (cV)))))
lemma gY:gt = ai 52 51 12 13:=of_decide_eq_true (bR (bR (bL (bL (cV)))))
lemma dY:ej = ai 53 52 11 12:=of_decide_eq_true (bL (bL (bR (bL (cV)))))
lemma cA:db = ai 54 53 10 11:=of_decide_eq_true (bR (bL (bR (bL (cV)))))
lemma dX:ei = ai 55 54 9 10:=of_decide_eq_true (bL (bR (bR (bL (cV)))))
lemma cz:da = ai 56 55 8 9:=of_decide_eq_true (bR (bR (bR (bL (cV)))))
lemma dW:eh = ai 57 56 7 8:=of_decide_eq_true (bL (bL (bL (bR (cV)))))
lemma dV:eg = ai 58 57 6 7:=of_decide_eq_true (bR (bL (bL (bR (cV)))))
lemma gX:gs = ai 59 58 5 6:=of_decide_eq_true (bL (bR (bL (bR (cV)))))
lemma fq:fg = ai 60 59 4 5:=of_decide_eq_true (bR (bR (bL (bR (cV)))))
lemma aQ:bj = ai 61 60 3 4:=of_decide_eq_true (bL (bL (bR (bR (cV)))))
lemma bP:ck = ai 62 61 2 3:=of_decide_eq_true (bR (bL (bR (bR (cV)))))
lemma jk:fU = ai 103 102 25 26:=of_decide_eq_true (bL (bR (bR (bR (cV)))))
lemma fT:eO = ai 104 103 24 25:=of_decide_eq_true (bR (bR (bR (bR (cV)))))
lemma jj:fS = ai 105 104 23 24:=of_decide_eq_true (bL (bL (bL (bL (cU)))))
lemma fR:eN = ai 106 105 22 23:=of_decide_eq_true (bR (bL (bL (bL (cU)))))
lemma ji:fQ = ai 107 106 21 22:=of_decide_eq_true (bL (bR (bL (bL (cU)))))
lemma fP:eM = ai 108 107 20 21:=of_decide_eq_true (bR (bR (bL (bL (cU)))))
lemma jh:fO = ai 109 108 19 20:=of_decide_eq_true (bL (bL (bR (bL (cU)))))
lemma fN:eL = ai 110 109 18 19:=of_decide_eq_true (bR (bL (bR (bL (cU)))))
lemma jg:fM = ai 111 110 17 18:=of_decide_eq_true (bL (bR (bR (bL (cU)))))
lemma fL:eK = ai 112 111 16 17:=of_decide_eq_true (bR (bR (bR (bL (cU)))))
lemma jf:fK = ai 113 112 15 16:=of_decide_eq_true (bL (bL (bL (bR (cU)))))
lemma je:fJ = ai 114 113 14 15:=of_decide_eq_true (bR (bL (bL (bR (cU)))))
lemma jd:fI = ai 115 114 13 14:=of_decide_eq_true (bL (bR (bL (bR (cU)))))
lemma jc:fH = ai 116 115 12 13:=of_decide_eq_true (bR (bR (bL (bR (cU)))))
lemma jb:fG = ai 119 118 9 10:=of_decide_eq_true (bL (bL (bR (bR (cU)))))
lemma fF:eJ = ai 120 119 8 9:=of_decide_eq_true (bR (bL (bR (bR (cU)))))
lemma ct:cu = ai 121 120 7 8:=of_decide_eq_true (bL (bR (bR (bR (cU)))))
lemma dp:dc = ai 122 121 6 7:=of_decide_eq_true (bR (bR (bR (bR (cU)))))
lemma fE:eI = ai 227 226 29 30:=of_decide_eq_true (bL (bL (kJ)))
lemma ja:fD = ai 228 227 28 29:=of_decide_eq_true (bR (bL (kJ)))
lemma iZ:fC = ai 243 242 13 14:=of_decide_eq_true (bL (bR (kJ)))
lemma fB:eH = ai 244 243 12 13:=of_decide_eq_true (bR (bR (kJ)))
lemma aN:bo = af 1 0 0 1:=of_decide_eq_true (bL (bL (bL (bL (cb)))))
lemma aA:aX = af 1 0 1 2:=of_decide_eq_true (bR (bL (bL (bL (cb)))))
lemma bD:ci = af 2 1 0 1:=of_decide_eq_true (bL (bR (bL (bL (cb)))))
lemma bf:bw = af 1 0 3 4:=of_decide_eq_true (bR (bR (bL (bL (cb)))))
lemma dd:dN = af 2 1 2 3:=of_decide_eq_true (bL (bL (bR (bL (cb)))))
lemma dL:eu = af 3 2 1 2:=of_decide_eq_true (bR (bL (bR (bL (cb)))))
lemma eP:fj = af 4 3 0 1:=of_decide_eq_true (bL (bR (bR (bL (cb)))))
lemma aJ:bk = af 1 0 7 8:=of_decide_eq_true (bR (bR (bR (bL (cb)))))
lemma bS:cv = af 2 1 6 7:=of_decide_eq_true (bL (bL (bL (bR (cb)))))
lemma be:bv = af 3 2 5 6:=of_decide_eq_true (bR (bL (bL (bR (cb)))))
lemma bB:ch = af 4 3 4 5:=of_decide_eq_true (bL (bR (bL (bR (cb)))))
lemma iG:hG = af 5 4 3 4:=of_decide_eq_true (bR (bR (bL (bR (cb)))))
lemma iF:hE = af 6 5 2 3:=of_decide_eq_true (bL (bL (bR (bR (cb)))))
lemma iE:hB = af 7 6 1 2:=of_decide_eq_true (bR (bL (bR (bR (cb)))))
lemma iD:ho = af 8 7 0 1:=of_decide_eq_true (bL (bR (bR (bR (cb)))))
lemma bU:cn = af 1 0 15 16:=of_decide_eq_true (bR (bR (bR (bR (cb)))))
lemma bg:bt = af 2 1 14 15:=of_decide_eq_true (bL (bL (bL (bL (ca)))))
lemma aD:ba = af 3 2 13 14:=of_decide_eq_true (bR (bL (bL (bL (ca)))))
lemma cG:dg = af 4 3 12 13:=of_decide_eq_true (bL (bR (bL (bL (ca)))))
lemma az:aP = af 5 4 11 12:=of_decide_eq_true (bR (bR (bL (bL (ca)))))
lemma hI:gw = af 6 5 10 11:=of_decide_eq_true (bL (bL (bR (bL (ca)))))
lemma bT:cm = af 7 6 9 10:=of_decide_eq_true (bR (bL (bR (bL (ca)))))
lemma fw:fl = af 8 7 8 9:=of_decide_eq_true (bL (bR (bR (bL (ca)))))
lemma kU:iy = af 10 9 6 7:=of_decide_eq_true (bR (bR (bR (bL (ca)))))
lemma kf:gP = af 11 10 5 6:=of_decide_eq_true (bL (bL (bL (bR (ca)))))
lemma ke:gO = af 12 11 4 5:=of_decide_eq_true (bR (bL (bL (bR (ca)))))
lemma ee:er = af 1 0 31 32:=of_decide_eq_true (bL (bR (bL (bR (ca)))))
lemma ed:eq = af 2 1 30 31:=of_decide_eq_true (bR (bR (bL (bR (ca)))))
lemma ec:eo = af 3 2 29 30:=of_decide_eq_true (bL (bL (bR (bR (ca)))))
lemma eb:en = af 4 3 28 29:=of_decide_eq_true (bR (bL (bR (bR (ca)))))
lemma cF:df = af 5 4 27 28:=of_decide_eq_true (bL (bR (bR (bR (ca)))))
lemma cg:cE = af 6 5 26 27:=of_decide_eq_true (bR (bR (bR (bR (ca)))))
lemma cD:de = af 7 6 25 26:=of_decide_eq_true (bL (bL (bL (bL (bZ)))))
lemma hH:gv = af 8 7 24 25:=of_decide_eq_true (bR (bL (bL (bL (bZ)))))
lemma ea:el = af 9 8 23 24:=of_decide_eq_true (bL (bR (bL (bL (bZ)))))
lemma fu:fk = af 10 9 22 23:=of_decide_eq_true (bR (bR (bL (bL (bZ)))))
lemma aS:bi = af 11 10 21 22:=of_decide_eq_true (bL (bL (bR (bL (bZ)))))
lemma aZ:bn = af 12 11 20 21:=of_decide_eq_true (bR (bL (bR (bL (bZ)))))
lemma eZ:ev = af 14 13 18 19:=of_decide_eq_true (bL (bR (bR (bL (bZ)))))
lemma gD:fv = af 17 16 15 16:=of_decide_eq_true (bR (bR (bR (bL (bZ)))))
lemma kd:gN = af 18 17 14 15:=of_decide_eq_true (bL (bL (bL (bR (bZ)))))
lemma kT:ix = af 1 0 63 64:=of_decide_eq_true (bR (bL (bL (bR (bZ)))))
lemma kS:iw = af 2 1 62 63:=of_decide_eq_true (bL (bR (bL (bR (bZ)))))
lemma kR:iv = af 3 2 61 62:=of_decide_eq_true (bR (bR (bL (bR (bZ)))))
lemma kQ:iu = af 4 3 60 61:=of_decide_eq_true (bL (bL (bR (bR (bZ)))))
lemma kP:it = af 5 4 59 60:=of_decide_eq_true (bR (bL (bR (bR (bZ)))))
lemma kO:is = af 6 5 58 59:=of_decide_eq_true (bL (bR (bR (bR (bZ)))))
lemma kN:ir = af 7 6 57 58:=of_decide_eq_true (bR (bR (bR (bR (bZ)))))
lemma kM:iq = af 8 7 56 57:=of_decide_eq_true (bL (bL (bL (bL (bY)))))
lemma kL:ip = af 9 8 55 56:=of_decide_eq_true (bR (bL (bL (bL (bY)))))
lemma kK:io = af 10 9 54 55:=of_decide_eq_true (bL (bR (bL (bL (bY)))))
lemma kc:gM = af 11 10 53 54:=of_decide_eq_true (bR (bR (bL (bL (bY)))))
lemma eY:et = af 12 11 52 53:=of_decide_eq_true (bL (bL (bR (bL (bY)))))
lemma gC:ft = af 15 14 49 50:=of_decide_eq_true (bR (bL (bR (bL (bY)))))
lemma eX:es = af 16 15 48 49:=of_decide_eq_true (bL (bR (bR (bL (bY)))))
lemma bC:bX = af 23 22 41 42:=of_decide_eq_true (bR (bR (bR (bL (bY)))))
lemma dH:dF = af 24 23 40 41:=of_decide_eq_true (bL (bL (bL (bR (bY)))))
lemma kb:gL = af 25 24 39 40:=of_decide_eq_true (bR (bL (bL (bR (bY)))))
lemma ka:gK = af 26 25 38 39:=of_decide_eq_true (bL (bR (bL (bR (bY)))))
lemma jl:fZ = af 47 46 81 82:=of_decide_eq_true (bR (bR (bL (bR (bY)))))
lemma fY:eT = af 48 47 80 81:=of_decide_eq_true (bL (bL (bR (bR (bY)))))
lemma fX:eS = af 49 48 79 80:=of_decide_eq_true (bR (bL (bR (bR (bY)))))
lemma fW:eR = af 50 49 78 79:=of_decide_eq_true (bL (bR (bR (bR (bY)))))
lemma ew:dO = af 99 98 157 158:=of_decide_eq_true (bR (bR (bR (bR (bY)))))
lemma fV:eQ = af 100 99 156 157:=of_decide_eq_true (om)
def qY:Bool:=((((ad bo aB ii .up && ad bo aB ig .up) && (ad bo aB ie .down && (ad bo aB ic .down && ad bo aB ib .down))) && ((ad bo aB gr .up && (ad bo aB gq .up && ad bo aB gp .up)) && (ad bo aB go .up && (ad bo aB gn .up && ad bo aB gm .up)))) && (((ad bo aB gl .up && ad bo aB gk .up) && (ad bo aB gj .up && (ad bo aB gi .up && ad bo aB gh .up))) && ((ad bo aB gg .up && (ad aX aB dj .up && ad aX aB dQ .up)) && (ad aX aG bF .down && (ad aX aG ax .up && ad aX aG ap .up)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cR:qY = true:=by decide +kernel
def qX:Bool:=((((ad aX aG ak .up && ad aX aG al .up) && (ad aX aG am .up && (ad aX aG au .up && ad aX aG bc .up))) && ((ad aX aG bs .up && (ad bw aG di .up && ad bw aG bH .up)) && (ad bw aG bd .up && (ad bw aG av .up && ad dN aG eV .down)))) && (((ad dN aG aL .down && ad bv aG di .up) && (ad bv aG bd .up && (ad bv aG av .up && ad ch aG bH .down))) && ((ad ch aG bp .down && (ad aX eG di .up && ad aX eG eV .down)) && (ad aX bz bF .down && (ad aX bz ap .up && ad aX bz ak .up)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cQ:qX = true:=by decide +kernel
def qW:Bool:=((((ad aX bz al .up && ad aX bz am .up) && (ad aX bz au .up && (ad aX bz bc .up && ad aX bz bs .up))) && ((ad bw bz bH .up && (ad bw bz bp .up && ad bw bz bd .up)) && (ad bw bz av .up && (ad bw bz ax .up && ad dN bz aL .down)))) && (((ad bv bz av .up && ad bv bz ax .up) && (ad ch bz bp .down && (ad bw bx bH .up && ad bw bx bp .up))) && ((ad bw bx bd .up && (ad bw bx av .up && ad bw bx ax .up)) && (ad bk bx aL .up && (ad bk bq bF .down && ad bk bq bc .up)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cP:qW = true:=by decide +kernel
def qV:Bool:=((((ad bk bq bs .up && ad bk dE ap .up) && (ad bk dE au .up && (ad bk fi ak .up && ad bk fi al .up))) && ((ad bk fi am .up && (ad cn gu ak .up && ad cn gu am .up)) && (ad er fU ak .up && (ad ix eO al .down && ad iw eO ak .up)))) && (((ad eq gt ak .up && ad eq gt am .up) && (ad bt fh ak .up && (ad bt fh al .up && ad bt fh am .up))) && ((ad bk dC ap .up && (ad cn ej au .up && ad er ej al .down)) && (ad eq fS ak .up && (ad iv eN al .down && ad iu eN ak .up)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cO:qV = true:=by decide +kernel
def qU:Bool:=((((ad cn db al .down && ad er db ak .down) && (ad er db am .down && (ad eq db au .up && ad bt dC au .up))) && ((ad bt ej ak .up && (ad bt ej am .up && ad eo fQ ak .up)) && (ad it eM al .down && (ad is eM ak .up && ad en db ak .up)))) && (((ad en db am .up && ad cn ek ak .down) && (ad cn ek al .down && (ad cn ek am .down && ad bt ek ap .up))) && ((ad bt ei au .up && (ad eo ei al .down && ad en fO ak .up)) && (ad ir eL al .down && (ad iq eL ak .up && ad bt da al .down)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cN:qU = true:=by decide +kernel
def qT:Bool:=((((ad eo da ak .down && ad eo da am .down) && (ad en da au .up && (ad bk bO ak .down && ad bk bO al .down))) && ((ad bk bO am .down && (ad bk aH bs .up && ad cn aH au .down)) && (ad bt aH bF .down && (ad bt cC bc .up && ad bt cl au .down)))) && (((ad bk bE ap .down && ad bk bE au .down) && (ad bk cB bs .up && (ad bk aO bc .down && ad cv bx bF .down))) && ((ad cv bx bs .up && (ad cv bq ap .up && ad cv bq au .up)) && (ad cv bq bc .up && (ad ba bq aL .up && ad ba dE ak .up)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cM:qT = true:=by decide +kernel
def qS:Bool:=((((ad ba dE al .up && ad ba dE am .up) && (ad ba dC ak .up && (ad ba dC al .up && ad ba dC am .up))) && ((ad ba ei ak .up && (ad ba ei am .up && ad df fM ak .up)) && (ad ip eK al .down && (ad io eK ak .up && ad cE da ak .up)))) && (((ad cE da am .up && ad dg bq ak .up) && (ad dg bq al .up && (ad dg bq am .up && ad cv aH bc .up))) && ((ad ba aH aL .up && (ad ba cC ap .up && ad ba eh au .up)) && (ad df eh al .down && (ad cE fK ak .up && ad gM fJ al .down)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cL:qS = true:=by decide +kernel
def qR:Bool:=((((ad et eI ak .up && ad et eI am .up) && (ad et fD al .down && (ad ba eg al .down && ad df eg ak .down))) && ((ad df eg am .down && (ad cE eg au .up && ad ba cl ak .down)) && (ad ba cl al .down && (ad ba cl am .down && ad dg aH ap .up)))) && (((ad dg aH au .up && ad de aH aL .up) && (ad de eh ak .up && (ad de eh am .up && ad de fI am .up))) && ((ad de fH al .down && (ad de cl al .down && ad gv cC ak .up)) && (ad gv cC am .up && (ad ft cl aL .up && ad ft cl al .down)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cK:qR = true:=by decide +kernel
def qQ:Bool:=((((ad es gs am .up && ad es fg ak .down) && (ad es fg al .down && (ad cv bE ak .down && ad cv bE al .down))) && ((ad cv bE am .down && (ad ba bE aL .up && ad df bE ap .down)) && (ad df bE au .down && (ad cE cB bc .up && ad cE aO ap .down)))) && (((ad cE aO au .down && ad dg bE bc .up) && (ad dN bx bF .down && (ad dN bx bc .up && ad dN bx bs .up))) && ((ad bv bx bH .up && (ad bv bq aL .down && ad bv bq av .up)) && (ad bv bq ax .up && (ad bv bq ap .up && ad bv bq ak .up)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cJ:qQ = true:=by decide +kernel
def qP:Bool:=((((ad bv bq al .up && ad bv bq am .up) && (ad bv bq au .up && (ad aP bO bd .up && ad aP bO av .up))) && ((ad aP bO ax .up && (ad aP aH aL .down && ad aP aH ap .up)) && (ad aP aH au .up && (ad aP cC ak .up && ad aP cC al .up)))) && (((ad aP cC am .up && ad aP cl bp .up) && (ad aP gs am .up && (ad el fG am .up && ad el eJ ak .down))) && ((ad el eJ al .down && (ad fk fg am .up && ad aP bE bp .up)) && (ad aP bE ak .down && (ad aP cB au .up && ad aP bj aL .down)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma cI:qP = true:=by decide +kernel
def nW:Bool:=((((ad aP bj ap .up && ad el bj al .down) && (ad fk cu am .up && (ad fk dc al .down && ad aP ck al .down))) && ((ad aP aO ap .down && (ad aP aO al .down && ad aP aO am .down)) && (ad gw bO aL .down && (ad gw bO au .up && ad bi bO bd .up)))) && (((ad bi bO av .up && ad bi bO ax .up) && (ad bi aH ap .up && (ad bi aH al .up && ad bi aH am .up))) && ((ad bi bj ap .up && (ad bi bj am .up && ad bi ck ak .down)) && (ad bi ck al .down && (ad bi aO ap .down && ad bi aO ak .down)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma bN:nW = true:=by decide +kernel
def nV:Bool:=((((ad bi aO al .down && ad bn bO bp .down) && (ad bn aH av .up && (ad bn aH ax .up && ad bn aH ap .up))) && ((ad bn aH ak .up && (ad bn aH al .up && ad bn aH am .up)) && (ad bn cB av .up && (ad bn cB am .up && ad bX cB bd .up)))) && (((ad bX cB ax .up && ad bX cu ap .up) && (ad bX cu al .up && (ad bX dc ak .down && ad bX ck ak .down))) && ((ad dF bj ax .up && (ad dF bj al .up && ad dF ck ap .down)) && (ad dF ck ak .down && (ad bn aO ap .down && ad bn aO ak .down)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma bM:nV = true:=by decide +kernel
def nU:Bool:=((((ad bn aO al .down && ad bX aO bd .up) && (ad bX aO av .up && (ad fZ aO av .up && ad eT aO bd .down))) && ((ad eT aO am .up && (ad ch bx aL .down && ad ch bx bp .down)) && (ad ch bx bd .down && (ad ch bx am .up && ad ch bx au .up)))) && (((ad ch bq ak .up && ad ch bq al .up) && (ad cm aH ak .up && (ad cm aH al .up && ad cm bj al .up))) && ((ad gL bj bH .up && (ad eS bj av .up && ad eS bj ax .up)) && (ad eR cu ax .up && (ad eR cu ak .up && ad dO fC ax .up)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma bK:nU = true:=by decide +kernel
def nT:Bool:=((((ad dO eH ap .down && ad dO eH ak .down) && (ad eQ dc av .down && (ad eQ dc ap .down && ad gK bj av .down))) && ((ad ev bj bH .down && (ad ev bj av .down && ad ev bj ax .down)) && (ad cm ck ap .down && (ad cm ck ak .down && ad cm aO ax .down)))) && (((ad cm aO ap .down && ad cm aO ak .down) && (ad fl bO bH .down && (ad fl bO av .down && ad fl bO ax .down))) && ((ad ci aB bH .down && (ad ci aB eV .down && ad ci aB bF .down)) && (ad ci aB aL .down && (ad ci aB bp .down && ad ci aB bd .down)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma bJ:nT = true:=by decide +kernel
def nS:Bool:=((((ad ci aB am .up && ad ci aB au .up) && (ad ci aB bc .up && (ad ci aB bs .up && ad eu aB al .up))) && ((ad eu aG ak .up && (ad hG aG dj .up && ad hG aG ap .up)) && (ad fv aG dQ .up && (ad fv aG ax .up && ad gN aG av .down)))) && (((ad iy aG av .down && ad hE aG di .down) && (ad hE aG av .down && (ad gP aG dj .up && ad gO aG ax .down))) && ((ad eu eG dj .up && (ad eu eG dQ .up && ad eu eG av .down)) && (ad fj aB di .down && (ad fj aB av .down && ad fj aB ax .down)))))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma bI:nS = true:=by decide +kernel
def nR:Bool:=((ad fj aB ap .down && ad hB aG al .up) && (ad hB eG dj .up && (ad ho aB dQ .down && ad ho aB ak .down)))
set_option maxRecDepth 10000 in set_option maxHeartbeats 4000000 in
lemma iT:nR = true:=by decide +kernel
lemma s0:Pol 1 0 1 0 ii .up:=ac _ _ _ _ _ _ _ _ aN aq (bL (bL (bL (bL (cR)))))
lemma s1:Pol 1 0 1 0 ig .up:=ac _ _ _ _ _ _ _ _ aN aq (bR (bL (bL (bL (cR)))))
lemma s2:Pol 1 0 1 0 ie .down:=ac _ _ _ _ _ _ _ _ aN aq (bL (bR (bL (bL (cR)))))
lemma s3:Pol 1 0 1 0 ic .down:=ac _ _ _ _ _ _ _ _ aN aq (bL (bR (bR (bL (bL (cR))))))
lemma s4:Pol 1 0 1 0 ib .down:=ac _ _ _ _ _ _ _ _ aN aq (bR (bR (bR (bL (bL (cR))))))
lemma s5:Pol 1 0 1 0 gr .up:=ac _ _ _ _ _ _ _ _ aN aq (bL (bL (bR (bL (cR)))))
lemma s6:Pol 1 0 1 0 gq .up:=ac _ _ _ _ _ _ _ _ aN aq (bL (bR (bL (bR (bL (cR))))))
lemma s7:Pol 1 0 1 0 gp .up:=ac _ _ _ _ _ _ _ _ aN aq (bR (bR (bL (bR (bL (cR))))))
lemma s8:Pol 1 0 1 0 go .up:=ac _ _ _ _ _ _ _ _ aN aq (bL (bR (bR (bL (cR)))))
lemma s9:Pol 1 0 1 0 gn .up:=ac _ _ _ _ _ _ _ _ aN aq (bL (bR (bR (bR (bL (cR))))))
lemma s10:Pol 1 0 1 0 gm .up:=ac _ _ _ _ _ _ _ _ aN aq (bR (bR (bR (bR (bL (cR))))))
lemma s11:Pol 1 0 1 0 gl .up:=ac _ _ _ _ _ _ _ _ aN aq (bL (bL (bL (bR (cR)))))
lemma s12:Pol 1 0 1 0 gk .up:=ac _ _ _ _ _ _ _ _ aN aq (bR (bL (bL (bR (cR)))))
lemma s13:Pol 1 0 1 0 gj .up:=ac _ _ _ _ _ _ _ _ aN aq (bL (bR (bL (bR (cR)))))
lemma s14:Pol 1 0 1 0 gi .up:=ac _ _ _ _ _ _ _ _ aN aq (bL (bR (bR (bL (bR (cR))))))
lemma s15:Pol 1 0 1 0 gh .up:=ac _ _ _ _ _ _ _ _ aN aq (bR (bR (bR (bL (bR (cR))))))
lemma s16:Pol 1 0 1 0 gg .up:=ac _ _ _ _ _ _ _ _ aN aq (bL (bL (bR (bR (cR)))))
lemma s17:Pol 2 0 1 0 dj .up:=ac _ _ _ _ _ _ _ _ aA aq (bL (bR (bL (bR (bR (cR))))))
lemma s18:Pol 2 0 1 0 dQ .up:=ac _ _ _ _ _ _ _ _ aA aq (bR (bR (bL (bR (bR (cR))))))
lemma s19:Pol 2 0 2 0 bF .down:=ac _ _ _ _ _ _ _ _ aA as (bL (bR (bR (bR (cR)))))
lemma s20:Pol 2 0 2 0 ax .up:=ac _ _ _ _ _ _ _ _ aA as (bL (bR (bR (bR (bR (cR))))))
lemma s21:Pol 2 0 2 0 ap .up:=ac _ _ _ _ _ _ _ _ aA as (bR (bR (bR (bR (bR (cR))))))
lemma s22:Pol 2 0 2 0 ak .up:=ac _ _ _ _ _ _ _ _ aA as (bL (bL (bL (bL (cQ)))))
lemma s23:Pol 2 0 2 0 al .up:=ac _ _ _ _ _ _ _ _ aA as (bR (bL (bL (bL (cQ)))))
lemma s24:Pol 2 0 2 0 am .up:=ac _ _ _ _ _ _ _ _ aA as (bL (bR (bL (bL (cQ)))))
lemma s25:Pol 2 0 2 0 au .up:=ac _ _ _ _ _ _ _ _ aA as (bL (bR (bR (bL (bL (cQ))))))
lemma s26:Pol 2 0 2 0 bc .up:=ac _ _ _ _ _ _ _ _ aA as (bR (bR (bR (bL (bL (cQ))))))
lemma s27:Pol 2 0 2 0 bs .up:=ac _ _ _ _ _ _ _ _ aA as (bL (bL (bR (bL (cQ)))))
lemma s28:Pol 4 0 2 0 di .up:=ac _ _ _ _ _ _ _ _ bf as (bL (bR (bL (bR (bL (cQ))))))
lemma s29:Pol 4 0 2 0 bH .up:=ac _ _ _ _ _ _ _ _ bf as (bR (bR (bL (bR (bL (cQ))))))
lemma s30:Pol 4 0 2 0 bd .up:=ac _ _ _ _ _ _ _ _ bf as (bL (bR (bR (bL (cQ)))))
lemma s31:Pol 4 0 2 0 av .up:=ac _ _ _ _ _ _ _ _ bf as (bL (bR (bR (bR (bL (cQ))))))
lemma s32:Pol 4 1 2 0 eV .down:=ac _ _ _ _ _ _ _ _ dd as (bR (bR (bR (bR (bL (cQ))))))
lemma s33:Pol 4 1 2 0 aL .down:=ac _ _ _ _ _ _ _ _ dd as (bL (bL (bL (bR (cQ)))))
lemma s34:Pol 8 2 2 0 di .up:=ac _ _ _ _ _ _ _ _ be as (bR (bL (bL (bR (cQ)))))
lemma s35:Pol 8 2 2 0 bd .up:=ac _ _ _ _ _ _ _ _ be as (bL (bR (bL (bR (cQ)))))
lemma s36:Pol 8 2 2 0 av .up:=ac _ _ _ _ _ _ _ _ be as (bL (bR (bR (bL (bR (cQ))))))
lemma s37:Pol 8 3 2 0 bH .down:=ac _ _ _ _ _ _ _ _ bB as (bR (bR (bR (bL (bR (cQ))))))
lemma s38:Pol 8 3 2 0 bp .down:=ac _ _ _ _ _ _ _ _ bB as (bL (bL (bR (bR (cQ)))))
lemma s39:Pol 2 0 2 1 di .up:=ac _ _ _ _ _ _ _ _ aA dD (bL (bR (bL (bR (bR (cQ))))))
lemma s40:Pol 2 0 2 1 eV .down:=ac _ _ _ _ _ _ _ _ aA dD (bR (bR (bL (bR (bR (cQ))))))
lemma s41:Pol 2 0 4 2 bF .down:=ac _ _ _ _ _ _ _ _ aA aW (bL (bR (bR (bR (cQ)))))
lemma s42:Pol 2 0 4 2 ap .up:=ac _ _ _ _ _ _ _ _ aA aW (bL (bR (bR (bR (bR (cQ))))))
lemma s43:Pol 2 0 4 2 ak .up:=ac _ _ _ _ _ _ _ _ aA aW (bR (bR (bR (bR (bR (cQ))))))
lemma s44:Pol 2 0 4 2 al .up:=ac _ _ _ _ _ _ _ _ aA aW (bL (bL (bL (bL (cP)))))
lemma s45:Pol 2 0 4 2 am .up:=ac _ _ _ _ _ _ _ _ aA aW (bR (bL (bL (bL (cP)))))
lemma s46:Pol 2 0 4 2 au .up:=ac _ _ _ _ _ _ _ _ aA aW (bL (bR (bL (bL (cP)))))
lemma s47:Pol 2 0 4 2 bc .up:=ac _ _ _ _ _ _ _ _ aA aW (bL (bR (bR (bL (bL (cP))))))
lemma s48:Pol 2 0 4 2 bs .up:=ac _ _ _ _ _ _ _ _ aA aW (bR (bR (bR (bL (bL (cP))))))
lemma s49:Pol 4 0 4 2 bH .up:=ac _ _ _ _ _ _ _ _ bf aW (bL (bL (bR (bL (cP)))))
lemma s50:Pol 4 0 4 2 bp .up:=ac _ _ _ _ _ _ _ _ bf aW (bL (bR (bL (bR (bL (cP))))))
lemma s51:Pol 4 0 4 2 bd .up:=ac _ _ _ _ _ _ _ _ bf aW (bR (bR (bL (bR (bL (cP))))))
lemma s52:Pol 4 0 4 2 av .up:=ac _ _ _ _ _ _ _ _ bf aW (bL (bR (bR (bL (cP)))))
lemma s53:Pol 4 0 4 2 ax .up:=ac _ _ _ _ _ _ _ _ bf aW (bL (bR (bR (bR (bL (cP))))))
lemma s54:Pol 4 1 4 2 aL .down:=ac _ _ _ _ _ _ _ _ dd aW (bR (bR (bR (bR (bL (cP))))))
lemma s55:Pol 8 2 4 2 av .up:=ac _ _ _ _ _ _ _ _ be aW (bL (bL (bL (bR (cP)))))
lemma s56:Pol 8 2 4 2 ax .up:=ac _ _ _ _ _ _ _ _ be aW (bR (bL (bL (bR (cP)))))
lemma s57:Pol 8 3 4 2 bp .down:=ac _ _ _ _ _ _ _ _ bB aW (bL (bR (bL (bR (cP)))))
lemma s58:Pol 4 0 4 3 bH .up:=ac _ _ _ _ _ _ _ _ bf aV (bL (bR (bR (bL (bR (cP))))))
lemma s59:Pol 4 0 4 3 bp .up:=ac _ _ _ _ _ _ _ _ bf aV (bR (bR (bR (bL (bR (cP))))))
lemma s60:Pol 4 0 4 3 bd .up:=ac _ _ _ _ _ _ _ _ bf aV (bL (bL (bR (bR (cP)))))
lemma s61:Pol 4 0 4 3 av .up:=ac _ _ _ _ _ _ _ _ bf aV (bL (bR (bL (bR (bR (cP))))))
lemma s62:Pol 4 0 4 3 ax .up:=ac _ _ _ _ _ _ _ _ bf aV (bR (bR (bL (bR (bR (cP))))))
lemma s63:Pol 8 0 4 3 aL .up:=ac _ _ _ _ _ _ _ _ aJ aV (bL (bR (bR (bR (cP)))))
lemma s64:Pol 8 0 8 6 bF .down:=ac _ _ _ _ _ _ _ _ aJ aK (bL (bR (bR (bR (bR (cP))))))
lemma s65:Pol 8 0 8 6 bc .up:=ac _ _ _ _ _ _ _ _ aJ aK (bR (bR (bR (bR (bR (cP))))))
lemma s66:Pol 8 0 8 6 bs .up:=ac _ _ _ _ _ _ _ _ aJ aK (bL (bL (bL (bL (cO)))))
lemma s67:Pol 8 0 16 12 ap .up:=ac _ _ _ _ _ _ _ _ aJ dn (bR (bL (bL (bL (cO)))))
lemma s68:Pol 8 0 16 12 au .up:=ac _ _ _ _ _ _ _ _ aJ dn (bL (bR (bL (bL (cO)))))
lemma s69:Pol 8 0 32 24 ak .up:=ac _ _ _ _ _ _ _ _ aJ fs (bL (bR (bR (bL (bL (cO))))))
lemma s70:Pol 8 0 32 24 al .up:=ac _ _ _ _ _ _ _ _ aJ fs (bR (bR (bR (bL (bL (cO))))))
lemma s71:Pol 8 0 32 24 am .up:=ac _ _ _ _ _ _ _ _ aJ fs (bL (bL (bR (bL (cO)))))
lemma s72:Pol 16 0 64 50 ak .up:=ac _ _ _ _ _ _ _ _ bU gZ (bL (bR (bL (bR (bL (cO))))))
lemma s73:Pol 16 0 64 50 am .up:=ac _ _ _ _ _ _ _ _ bU gZ (bR (bR (bL (bR (bL (cO))))))
lemma s74:Pol 32 0 128 102 ak .up:=ac _ _ _ _ _ _ _ _ ee jk (bL (bR (bR (bL (cO)))))
lemma s75:Pol 64 0 128 103 al .down:=ac _ _ _ _ _ _ _ _ kT fT (bL (bR (bR (bR (bL (cO))))))
lemma s76:Pol 64 1 128 103 ak .up:=ac _ _ _ _ _ _ _ _ kS fT (bR (bR (bR (bR (bL (cO))))))
lemma s77:Pol 32 1 64 51 ak .up:=ac _ _ _ _ _ _ _ _ ed gY (bL (bL (bL (bR (cO)))))
lemma s78:Pol 32 1 64 51 am .up:=ac _ _ _ _ _ _ _ _ ed gY (bR (bL (bL (bR (cO)))))
lemma s79:Pol 16 1 32 25 ak .up:=ac _ _ _ _ _ _ _ _ bg fr (bL (bR (bL (bR (cO)))))
lemma s80:Pol 16 1 32 25 al .up:=ac _ _ _ _ _ _ _ _ bg fr (bL (bR (bR (bL (bR (cO))))))
lemma s81:Pol 16 1 32 25 am .up:=ac _ _ _ _ _ _ _ _ bg fr (bR (bR (bR (bL (bR (cO))))))
lemma s82:Pol 8 0 32 26 ap .up:=ac _ _ _ _ _ _ _ _ aJ dm (bL (bL (bR (bR (cO)))))
lemma s83:Pol 16 0 64 52 au .up:=ac _ _ _ _ _ _ _ _ bU dY (bL (bR (bL (bR (bR (cO))))))
lemma s84:Pol 32 0 64 52 al .down:=ac _ _ _ _ _ _ _ _ ee dY (bR (bR (bL (bR (bR (cO))))))
lemma s85:Pol 32 1 128 104 ak .up:=ac _ _ _ _ _ _ _ _ ed jj (bL (bR (bR (bR (cO)))))
lemma s86:Pol 64 2 128 105 al .down:=ac _ _ _ _ _ _ _ _ kR fR (bL (bR (bR (bR (bR (cO))))))
lemma s87:Pol 64 3 128 105 ak .up:=ac _ _ _ _ _ _ _ _ kQ fR (bR (bR (bR (bR (bR (cO))))))
lemma s88:Pol 16 0 64 53 al .down:=ac _ _ _ _ _ _ _ _ bU cA (bL (bL (bL (bL (cN)))))
lemma s89:Pol 32 0 64 53 ak .down:=ac _ _ _ _ _ _ _ _ ee cA (bR (bL (bL (bL (cN)))))
lemma s90:Pol 32 0 64 53 am .down:=ac _ _ _ _ _ _ _ _ ee cA (bL (bR (bL (bL (cN)))))
lemma s91:Pol 32 1 64 53 au .up:=ac _ _ _ _ _ _ _ _ ed cA (bL (bR (bR (bL (bL (cN))))))
lemma s92:Pol 16 1 32 26 au .up:=ac _ _ _ _ _ _ _ _ bg dm (bR (bR (bR (bL (bL (cN))))))
lemma s93:Pol 16 1 64 52 ak .up:=ac _ _ _ _ _ _ _ _ bg dY (bL (bL (bR (bL (cN)))))
lemma s94:Pol 16 1 64 52 am .up:=ac _ _ _ _ _ _ _ _ bg dY (bL (bR (bL (bR (bL (cN))))))
lemma s95:Pol 32 2 128 106 ak .up:=ac _ _ _ _ _ _ _ _ ec ji (bR (bR (bL (bR (bL (cN))))))
lemma s96:Pol 64 4 128 107 al .down:=ac _ _ _ _ _ _ _ _ kP fP (bL (bR (bR (bL (cN)))))
lemma s97:Pol 64 5 128 107 ak .up:=ac _ _ _ _ _ _ _ _ kO fP (bL (bR (bR (bR (bL (cN))))))
lemma s98:Pol 32 3 64 53 ak .up:=ac _ _ _ _ _ _ _ _ eb cA (bR (bR (bR (bR (bL (cN))))))
lemma s99:Pol 32 3 64 53 am .up:=ac _ _ _ _ _ _ _ _ eb cA (bL (bL (bL (bR (cN)))))
lemma wZ:Pol 16 0 32 27 ak .down:=ac _ _ _ _ _ _ _ _ bU dZ (bR (bL (bL (bR (cN)))))
lemma wY:Pol 16 0 32 27 al .down:=ac _ _ _ _ _ _ _ _ bU dZ (bL (bR (bL (bR (cN)))))
lemma wX:Pol 16 0 32 27 am .down:=ac _ _ _ _ _ _ _ _ bU dZ (bL (bR (bR (bL (bR (cN))))))
lemma mA:Pol 16 1 32 27 ap .up:=ac _ _ _ _ _ _ _ _ bg dZ (bR (bR (bR (bL (bR (cN))))))
lemma oh:Pol 16 1 64 54 au .up:=ac _ _ _ _ _ _ _ _ bg dX (bL (bL (bR (bR (cN)))))
lemma wW:Pol 32 2 64 54 al .down:=ac _ _ _ _ _ _ _ _ ec dX (bL (bR (bL (bR (bR (cN))))))
lemma wV:Pol 32 3 128 108 ak .up:=ac _ _ _ _ _ _ _ _ eb jh (bR (bR (bL (bR (bR (cN))))))
lemma wU:Pol 64 6 128 109 al .down:=ac _ _ _ _ _ _ _ _ kN fN (bL (bR (bR (bR (cN)))))
lemma wT:Pol 64 7 128 109 ak .up:=ac _ _ _ _ _ _ _ _ kM fN (bL (bR (bR (bR (bR (cN))))))
lemma sQ:Pol 16 1 64 55 al .down:=ac _ _ _ _ _ _ _ _ bg cz (bR (bR (bR (bR (bR (cN))))))
lemma wS:Pol 32 2 64 55 ak .down:=ac _ _ _ _ _ _ _ _ ec cz (bL (bL (bL (bL (cM)))))
lemma wR:Pol 32 2 64 55 am .down:=ac _ _ _ _ _ _ _ _ ec cz (bR (bL (bL (bL (cM)))))
lemma wQ:Pol 32 3 64 55 au .up:=ac _ _ _ _ _ _ _ _ eb cz (bL (bR (bL (bL (cM)))))
lemma na:Pol 8 0 8 7 ak .down:=ac _ _ _ _ _ _ _ _ aJ bh (bL (bR (bR (bL (bL (cM))))))
lemma mZ:Pol 8 0 8 7 al .down:=ac _ _ _ _ _ _ _ _ aJ bh (bR (bR (bR (bL (bL (cM))))))
lemma mY:Pol 8 0 8 7 am .down:=ac _ _ _ _ _ _ _ _ aJ bh (bL (bL (bR (bL (cM)))))
lemma rs:Pol 8 0 16 14 bs .up:=ac _ _ _ _ _ _ _ _ aJ aw (bL (bR (bL (bR (bL (cM))))))
lemma wP:Pol 16 0 16 14 au .down:=ac _ _ _ _ _ _ _ _ bU aw (bR (bR (bL (bR (bL (cM))))))
lemma sP:Pol 16 1 16 14 bF .down:=ac _ _ _ _ _ _ _ _ bg aw (bL (bR (bR (bL (cM)))))
lemma wO:Pol 16 1 32 28 bc .up:=ac _ _ _ _ _ _ _ _ bg cf (bL (bR (bR (bR (bL (cM))))))
lemma wN:Pol 16 1 32 29 au .down:=ac _ _ _ _ _ _ _ _ bg bQ (bR (bR (bR (bR (bL (cM))))))
lemma sO:Pol 8 0 16 15 ap .down:=ac _ _ _ _ _ _ _ _ aJ bm (bL (bL (bL (bR (cM)))))
lemma sN:Pol 8 0 16 15 au .down:=ac _ _ _ _ _ _ _ _ aJ bm (bR (bL (bL (bR (cM)))))
lemma wM:Pol 8 0 32 30 bs .up:=ac _ _ _ _ _ _ _ _ aJ ce (bL (bR (bL (bR (cM)))))
lemma wL:Pol 8 0 32 31 bc .down:=ac _ _ _ _ _ _ _ _ aJ ay (bL (bR (bR (bL (bR (cM))))))
lemma dz:Pol 8 1 4 3 bF .down:=ac _ _ _ _ _ _ _ _ bS aV (bR (bR (bR (bL (bR (cM))))))
lemma dy:Pol 8 1 4 3 bs .up:=ac _ _ _ _ _ _ _ _ bS aV (bL (bL (bR (bR (cM)))))
lemma lx:Pol 8 1 8 6 ap .up:=ac _ _ _ _ _ _ _ _ bS aK (bL (bR (bL (bR (bR (cM))))))
lemma lw:Pol 8 1 8 6 au .up:=ac _ _ _ _ _ _ _ _ bS aK (bR (bR (bL (bR (bR (cM))))))
lemma lv:Pol 8 1 8 6 bc .up:=ac _ _ _ _ _ _ _ _ bS aK (bL (bR (bR (bR (cM)))))
lemma lT:Pol 16 2 8 6 aL .up:=ac _ _ _ _ _ _ _ _ aD aK (bL (bR (bR (bR (bR (cM))))))
lemma wK:Pol 16 2 16 12 ak .up:=ac _ _ _ _ _ _ _ _ aD dn (bR (bR (bR (bR (bR (cM))))))
lemma wJ:Pol 16 2 16 12 al .up:=ac _ _ _ _ _ _ _ _ aD dn (bL (bL (bL (bL (cL)))))
lemma wI:Pol 16 2 16 12 am .up:=ac _ _ _ _ _ _ _ _ aD dn (bR (bL (bL (bL (cL)))))
lemma wH:Pol 16 2 32 26 ak .up:=ac _ _ _ _ _ _ _ _ aD dm (bL (bR (bL (bL (cL)))))
lemma wG:Pol 16 2 32 26 al .up:=ac _ _ _ _ _ _ _ _ aD dm (bL (bR (bR (bL (bL (cL))))))
lemma wF:Pol 16 2 32 26 am .up:=ac _ _ _ _ _ _ _ _ aD dm (bR (bR (bR (bL (bL (cL))))))
lemma wE:Pol 16 2 64 54 ak .up:=ac _ _ _ _ _ _ _ _ aD dX (bL (bL (bR (bL (cL)))))
lemma wD:Pol 16 2 64 54 am .up:=ac _ _ _ _ _ _ _ _ aD dX (bL (bR (bL (bR (bL (cL))))))
lemma wC:Pol 32 4 128 110 ak .up:=ac _ _ _ _ _ _ _ _ cF jg (bR (bR (bL (bR (bL (cL))))))
lemma wB:Pol 64 8 128 111 al .down:=ac _ _ _ _ _ _ _ _ kL fL (bL (bR (bR (bL (cL)))))
lemma wA:Pol 64 9 128 111 ak .up:=ac _ _ _ _ _ _ _ _ kK fL (bL (bR (bR (bR (bL (cL))))))
lemma wz:Pol 32 5 64 55 ak .up:=ac _ _ _ _ _ _ _ _ cg cz (bR (bR (bR (bR (bL (cL))))))
lemma wy:Pol 32 5 64 55 am .up:=ac _ _ _ _ _ _ _ _ cg cz (bL (bL (bL (bR (cL)))))
lemma wx:Pol 16 3 8 6 ak .up:=ac _ _ _ _ _ _ _ _ cG aK (bR (bL (bL (bR (cL)))))
lemma ww:Pol 16 3 8 6 al .up:=ac _ _ _ _ _ _ _ _ cG aK (bL (bR (bL (bR (cL)))))
lemma wv:Pol 16 3 8 6 am .up:=ac _ _ _ _ _ _ _ _ cG aK (bL (bR (bR (bL (bR (cL))))))
lemma gy:Pol 8 1 16 14 bc .up:=ac _ _ _ _ _ _ _ _ bS aw (bR (bR (bR (bL (bR (cL))))))
lemma lu:Pol 16 2 16 14 aL .up:=ac _ _ _ _ _ _ _ _ aD aw (bL (bL (bR (bR (cL)))))
lemma lS:Pol 16 2 32 28 ap .up:=ac _ _ _ _ _ _ _ _ aD cf (bL (bR (bL (bR (bR (cL))))))
lemma mX:Pol 16 2 64 56 au .up:=ac _ _ _ _ _ _ _ _ aD dW (bR (bR (bL (bR (bR (cL))))))
lemma wu:Pol 32 4 64 56 al .down:=ac _ _ _ _ _ _ _ _ cF dW (bL (bR (bR (bR (cL)))))
lemma wt:Pol 32 5 128 112 ak .up:=ac _ _ _ _ _ _ _ _ cg jf (bL (bR (bR (bR (bR (cL))))))
lemma ws:Pol 64 10 128 113 al .down:=ac _ _ _ _ _ _ _ _ kc je (bR (bR (bR (bR (bR (cL))))))
lemma wr:Pol 64 11 256 226 ak .up:=ac _ _ _ _ _ _ _ _ eY fE (bL (bL (bL (bL (cK)))))
lemma wq:Pol 64 11 256 226 am .up:=ac _ _ _ _ _ _ _ _ eY fE (bR (bL (bL (bL (cK)))))
lemma wp:Pol 64 11 256 227 al .down:=ac _ _ _ _ _ _ _ _ eY ja (bL (bR (bL (bL (cK)))))
lemma sM:Pol 16 2 64 57 al .down:=ac _ _ _ _ _ _ _ _ aD dV (bL (bR (bR (bL (bL (cK))))))
lemma wo:Pol 32 4 64 57 ak .down:=ac _ _ _ _ _ _ _ _ cF dV (bR (bR (bR (bL (bL (cK))))))
lemma wn:Pol 32 4 64 57 am .down:=ac _ _ _ _ _ _ _ _ cF dV (bL (bL (bR (bL (cK)))))
lemma wm:Pol 32 5 64 57 au .up:=ac _ _ _ _ _ _ _ _ cg dV (bL (bR (bL (bR (bL (cK))))))
lemma wl:Pol 16 2 32 29 ak .down:=ac _ _ _ _ _ _ _ _ aD bQ (bR (bR (bL (bR (bL (cK))))))
lemma wk:Pol 16 2 32 29 al .down:=ac _ _ _ _ _ _ _ _ aD bQ (bL (bR (bR (bL (cK)))))
lemma wj:Pol 16 2 32 29 am .down:=ac _ _ _ _ _ _ _ _ aD bQ (bL (bR (bR (bR (bL (cK))))))
lemma lt:Pol 16 3 16 14 ap .up:=ac _ _ _ _ _ _ _ _ cG aw (bR (bR (bR (bR (bL (cK))))))
lemma ls:Pol 16 3 16 14 au .up:=ac _ _ _ _ _ _ _ _ cG aw (bL (bL (bL (bR (cK)))))
lemma og:Pol 32 6 16 14 aL .up:=ac _ _ _ _ _ _ _ _ cD aw (bR (bL (bL (bR (cK)))))
lemma wi:Pol 32 6 64 56 ak .up:=ac _ _ _ _ _ _ _ _ cD dW (bL (bR (bL (bR (cK)))))
lemma wh:Pol 32 6 64 56 am .up:=ac _ _ _ _ _ _ _ _ cD dW (bL (bR (bR (bL (bR (cK))))))
lemma wg:Pol 32 6 128 114 am .up:=ac _ _ _ _ _ _ _ _ cD jd (bR (bR (bR (bL (bR (cK))))))
lemma wf:Pol 32 6 128 115 al .down:=ac _ _ _ _ _ _ _ _ cD jc (bL (bL (bR (bR (cK)))))
lemma we:Pol 32 6 32 29 al .down:=ac _ _ _ _ _ _ _ _ cD bQ (bL (bR (bL (bR (bR (cK))))))
lemma wd:Pol 32 7 32 28 ak .up:=ac _ _ _ _ _ _ _ _ hH cf (bR (bR (bL (bR (bR (cK))))))
lemma wc:Pol 32 7 32 28 am .up:=ac _ _ _ _ _ _ _ _ hH cf (bL (bR (bR (bR (cK)))))
lemma wb:Pol 64 14 32 29 aL .up:=ac _ _ _ _ _ _ _ _ gC bQ (bL (bR (bR (bR (bR (cK))))))
lemma wa:Pol 64 14 32 29 al .down:=ac _ _ _ _ _ _ _ _ gC bQ (bR (bR (bR (bR (bR (cK))))))
lemma vZ:Pol 64 15 64 58 am .up:=ac _ _ _ _ _ _ _ _ eX gX (bL (bL (bL (bL (cJ)))))
lemma vY:Pol 64 15 64 59 ak .down:=ac _ _ _ _ _ _ _ _ eX fq (bR (bL (bL (bL (cJ)))))
lemma vX:Pol 64 15 64 59 al .down:=ac _ _ _ _ _ _ _ _ eX fq (bL (bR (bL (bL (cJ)))))
lemma oe:Pol 8 1 16 15 ak .down:=ac _ _ _ _ _ _ _ _ bS bm (bL (bR (bR (bL (bL (cJ))))))
lemma od:Pol 8 1 16 15 al .down:=ac _ _ _ _ _ _ _ _ bS bm (bR (bR (bR (bL (bL (cJ))))))
lemma oc:Pol 8 1 16 15 am .down:=ac _ _ _ _ _ _ _ _ bS bm (bL (bL (bR (bL (cJ)))))
lemma rr:Pol 16 2 16 15 aL .up:=ac _ _ _ _ _ _ _ _ aD bm (bL (bR (bL (bR (bL (cJ))))))
lemma vW:Pol 32 4 16 15 ap .down:=ac _ _ _ _ _ _ _ _ cF bm (bR (bR (bL (bR (bL (cJ))))))
lemma vV:Pol 32 4 16 15 au .down:=ac _ _ _ _ _ _ _ _ cF bm (bL (bR (bR (bL (cJ)))))
lemma vU:Pol 32 5 32 30 bc .up:=ac _ _ _ _ _ _ _ _ cg ce (bL (bR (bR (bR (bL (cJ))))))
lemma vT:Pol 32 5 32 31 ap .down:=ac _ _ _ _ _ _ _ _ cg ay (bR (bR (bR (bR (bL (cJ))))))
lemma vS:Pol 32 5 32 31 au .down:=ac _ _ _ _ _ _ _ _ cg ay (bL (bL (bL (bR (cJ)))))
lemma vR:Pol 16 3 16 15 bc .up:=ac _ _ _ _ _ _ _ _ cG bm (bR (bL (bL (bR (cJ)))))
lemma cr:Pol 4 1 4 3 bF .down:=ac _ _ _ _ _ _ _ _ dd aV (bL (bR (bL (bR (cJ)))))
lemma cq:Pol 4 1 4 3 bc .up:=ac _ _ _ _ _ _ _ _ dd aV (bL (bR (bR (bL (bR (cJ))))))
lemma cp:Pol 4 1 4 3 bs .up:=ac _ _ _ _ _ _ _ _ dd aV (bR (bR (bR (bL (bR (cJ))))))
lemma dU:Pol 8 2 4 3 bH .up:=ac _ _ _ _ _ _ _ _ be aV (bL (bL (bR (bR (cJ)))))
lemma vQ:Pol 8 2 8 6 aL .down:=ac _ _ _ _ _ _ _ _ be aK (bL (bR (bL (bR (bR (cJ))))))
lemma vP:Pol 8 2 8 6 av .up:=ac _ _ _ _ _ _ _ _ be aK (bR (bR (bL (bR (bR (cJ))))))
lemma vO:Pol 8 2 8 6 ax .up:=ac _ _ _ _ _ _ _ _ be aK (bL (bR (bR (bR (cJ)))))
lemma vN:Pol 8 2 8 6 ap .up:=ac _ _ _ _ _ _ _ _ be aK (bL (bR (bR (bR (bR (cJ))))))
lemma vM:Pol 8 2 8 6 ak .up:=ac _ _ _ _ _ _ _ _ be aK (bR (bR (bR (bR (bR (cJ))))))
lemma vL:Pol 8 2 8 6 al .up:=ac _ _ _ _ _ _ _ _ be aK (bL (bL (bL (bL (cI)))))
lemma vK:Pol 8 2 8 6 am .up:=ac _ _ _ _ _ _ _ _ be aK (bR (bL (bL (bL (cI)))))
lemma vJ:Pol 8 2 8 6 au .up:=ac _ _ _ _ _ _ _ _ be aK (bL (bR (bL (bL (cI)))))
lemma jZ:Pol 16 4 8 7 bd .up:=ac _ _ _ _ _ _ _ _ az bh (bL (bR (bR (bL (bL (cI))))))
lemma jY:Pol 16 4 8 7 av .up:=ac _ _ _ _ _ _ _ _ az bh (bR (bR (bR (bL (bL (cI))))))
lemma jX:Pol 16 4 8 7 ax .up:=ac _ _ _ _ _ _ _ _ az bh (bL (bL (bR (bL (cI)))))
lemma mW:Pol 16 4 16 14 aL .down:=ac _ _ _ _ _ _ _ _ az aw (bL (bR (bL (bR (bL (cI))))))
lemma mV:Pol 16 4 16 14 ap .up:=ac _ _ _ _ _ _ _ _ az aw (bR (bR (bL (bR (bL (cI))))))
lemma mU:Pol 16 4 16 14 au .up:=ac _ _ _ _ _ _ _ _ az aw (bL (bR (bR (bL (cI)))))
lemma vI:Pol 16 4 32 28 ak .up:=ac _ _ _ _ _ _ _ _ az cf (bL (bR (bR (bR (bL (cI))))))
lemma vH:Pol 16 4 32 28 al .up:=ac _ _ _ _ _ _ _ _ az cf (bR (bR (bR (bR (bL (cI))))))
lemma vG:Pol 16 4 32 28 am .up:=ac _ _ _ _ _ _ _ _ az cf (bL (bL (bL (bR (cI)))))
lemma ob:Pol 16 4 32 29 bp .up:=ac _ _ _ _ _ _ _ _ az bQ (bR (bL (bL (bR (cI)))))
lemma vF:Pol 16 4 64 58 am .up:=ac _ _ _ _ _ _ _ _ az gX (bL (bR (bL (bR (cI)))))
lemma vE:Pol 32 8 128 118 am .up:=ac _ _ _ _ _ _ _ _ ea jb (bL (bR (bR (bL (bR (cI))))))
lemma vD:Pol 32 8 128 119 ak .down:=ac _ _ _ _ _ _ _ _ ea fF (bR (bR (bR (bL (bR (cI))))))
lemma vC:Pol 32 8 128 119 al .down:=ac _ _ _ _ _ _ _ _ ea fF (bL (bL (bR (bR (cI)))))
lemma vB:Pol 32 9 64 59 am .up:=ac _ _ _ _ _ _ _ _ fu fq (bL (bR (bL (bR (bR (cI))))))
lemma mT:Pol 16 4 16 15 bp .up:=ac _ _ _ _ _ _ _ _ az bm (bR (bR (bL (bR (bR (cI))))))
lemma mS:Pol 16 4 16 15 ak .down:=ac _ _ _ _ _ _ _ _ az bm (bL (bR (bR (bR (cI)))))
lemma oa:Pol 16 4 32 30 au .up:=ac _ _ _ _ _ _ _ _ az ce (bL (bR (bR (bR (bR (cI))))))
lemma rq:Pol 16 4 64 60 aL .down:=ac _ _ _ _ _ _ _ _ az aQ (bR (bR (bR (bR (bR (cI))))))
lemma ro:Pol 16 4 64 60 ap .up:=ac _ _ _ _ _ _ _ _ az aQ (bL (bL (bL (bL (bN)))))
lemma vA:Pol 32 8 64 60 al .down:=ac _ _ _ _ _ _ _ _ ea aQ (bR (bL (bL (bL (bN)))))
lemma vz:Pol 32 9 128 120 am .up:=ac _ _ _ _ _ _ _ _ fu ct (bL (bR (bL (bL (bN)))))
lemma vy:Pol 32 9 128 121 al .down:=ac _ _ _ _ _ _ _ _ fu dp (bL (bR (bR (bL (bL (bN))))))
lemma vx:Pol 16 4 64 61 al .down:=ac _ _ _ _ _ _ _ _ az bP (bR (bR (bR (bL (bL (bN))))))
lemma vw:Pol 16 4 32 31 ap .down:=ac _ _ _ _ _ _ _ _ az ay (bL (bL (bR (bL (bN)))))
lemma vv:Pol 16 4 32 31 al .down:=ac _ _ _ _ _ _ _ _ az ay (bL (bR (bL (bR (bL (bN))))))
lemma vu:Pol 16 4 32 31 am .down:=ac _ _ _ _ _ _ _ _ az ay (bR (bR (bL (bR (bL (bN))))))
lemma il:Pol 16 5 8 7 aL .down:=ac _ _ _ _ _ _ _ _ hI bh (bL (bR (bR (bL (bN)))))
lemma ik:Pol 16 5 8 7 au .up:=ac _ _ _ _ _ _ _ _ hI bh (bL (bR (bR (bR (bL (bN))))))
lemma nZ:Pol 32 10 8 7 bd .up:=ac _ _ _ _ _ _ _ _ aS bh (bR (bR (bR (bR (bL (bN))))))
lemma nY:Pol 32 10 8 7 av .up:=ac _ _ _ _ _ _ _ _ aS bh (bL (bL (bL (bR (bN)))))
lemma nX:Pol 32 10 8 7 ax .up:=ac _ _ _ _ _ _ _ _ aS bh (bR (bL (bL (bR (bN)))))
lemma vt:Pol 32 10 16 14 ap .up:=ac _ _ _ _ _ _ _ _ aS aw (bL (bR (bL (bR (bN)))))
lemma vs:Pol 32 10 16 14 al .up:=ac _ _ _ _ _ _ _ _ aS aw (bL (bR (bR (bL (bR (bN))))))
lemma vr:Pol 32 10 16 14 am .up:=ac _ _ _ _ _ _ _ _ aS aw (bR (bR (bR (bL (bR (bN))))))
lemma vq:Pol 32 10 64 60 ap .up:=ac _ _ _ _ _ _ _ _ aS aQ (bL (bL (bR (bR (bN)))))
lemma vp:Pol 32 10 64 60 am .up:=ac _ _ _ _ _ _ _ _ aS aQ (bL (bR (bL (bR (bR (bN))))))
lemma vo:Pol 32 10 64 61 ak .down:=ac _ _ _ _ _ _ _ _ aS bP (bR (bR (bL (bR (bR (bN))))))
lemma vn:Pol 32 10 64 61 al .down:=ac _ _ _ _ _ _ _ _ aS bP (bL (bR (bR (bR (bN)))))
lemma vm:Pol 32 10 32 31 ap .down:=ac _ _ _ _ _ _ _ _ aS ay (bL (bR (bR (bR (bR (bN))))))
lemma vl:Pol 32 10 32 31 ak .down:=ac _ _ _ _ _ _ _ _ aS ay (bR (bR (bR (bR (bR (bN))))))
lemma vk:Pol 32 10 32 31 al .down:=ac _ _ _ _ _ _ _ _ aS ay (bL (bL (bL (bL (bM)))))
lemma kI:Pol 32 11 8 7 bp .down:=ac _ _ _ _ _ _ _ _ aZ bh (bR (bL (bL (bL (bM)))))
lemma vi:Pol 32 11 16 14 av .up:=ac _ _ _ _ _ _ _ _ aZ aw (bL (bR (bL (bL (bM)))))
lemma vh:Pol 32 11 16 14 ax .up:=ac _ _ _ _ _ _ _ _ aZ aw (bL (bR (bR (bL (bL (bM))))))
lemma vg:Pol 32 11 16 14 ap .up:=ac _ _ _ _ _ _ _ _ aZ aw (bR (bR (bR (bL (bL (bM))))))
lemma vf:Pol 32 11 16 14 ak .up:=ac _ _ _ _ _ _ _ _ aZ aw (bL (bL (bR (bL (bM)))))
lemma ve:Pol 32 11 16 14 al .up:=ac _ _ _ _ _ _ _ _ aZ aw (bL (bR (bL (bR (bL (bM))))))
lemma vd:Pol 32 11 16 14 am .up:=ac _ _ _ _ _ _ _ _ aZ aw (bR (bR (bL (bR (bL (bM))))))
lemma mR:Pol 32 11 32 30 av .up:=ac _ _ _ _ _ _ _ _ aZ ce (bL (bR (bR (bL (bM)))))
lemma mQ:Pol 32 11 32 30 am .up:=ac _ _ _ _ _ _ _ _ aZ ce (bL (bR (bR (bR (bL (bM))))))
lemma rn:Pol 64 22 32 30 bd .up:=ac _ _ _ _ _ _ _ _ bC ce (bR (bR (bR (bR (bL (bM))))))
lemma rm:Pol 64 22 32 30 ax .up:=ac _ _ _ _ _ _ _ _ bC ce (bL (bL (bL (bR (bM)))))
lemma vc:Pol 64 22 128 120 ap .up:=ac _ _ _ _ _ _ _ _ bC ct (bR (bL (bL (bR (bM)))))
lemma vb:Pol 64 22 128 120 al .up:=ac _ _ _ _ _ _ _ _ bC ct (bL (bR (bL (bR (bM)))))
lemma va:Pol 64 22 128 121 ak .down:=ac _ _ _ _ _ _ _ _ bC dp (bL (bR (bR (bL (bR (bM))))))
lemma uZ:Pol 64 22 64 61 ak .down:=ac _ _ _ _ _ _ _ _ bC bP (bR (bR (bR (bL (bR (bM))))))
lemma uY:Pol 64 23 64 60 ax .up:=ac _ _ _ _ _ _ _ _ dH aQ (bL (bL (bR (bR (bM)))))
lemma uX:Pol 64 23 64 60 al .up:=ac _ _ _ _ _ _ _ _ dH aQ (bL (bR (bL (bR (bR (bM))))))
lemma uW:Pol 64 23 64 61 ap .down:=ac _ _ _ _ _ _ _ _ dH bP (bR (bR (bL (bR (bR (bM))))))
lemma uV:Pol 64 23 64 61 ak .down:=ac _ _ _ _ _ _ _ _ dH bP (bL (bR (bR (bR (bM)))))
lemma rl:Pol 32 11 32 31 ap .down:=ac _ _ _ _ _ _ _ _ aZ ay (bL (bR (bR (bR (bR (bM))))))
lemma rk:Pol 32 11 32 31 ak .down:=ac _ _ _ _ _ _ _ _ aZ ay (bR (bR (bR (bR (bR (bM))))))
lemma rj:Pol 32 11 32 31 al .down:=ac _ _ _ _ _ _ _ _ aZ ay (bL (bL (bL (bL (bK)))))
lemma uU:Pol 64 22 32 31 bd .up:=ac _ _ _ _ _ _ _ _ bC ay (bR (bL (bL (bL (bK)))))
lemma uT:Pol 64 22 32 31 av .up:=ac _ _ _ _ _ _ _ _ bC ay (bL (bR (bL (bL (bK)))))
lemma uS:Pol 128 46 32 31 av .up:=ac _ _ _ _ _ _ _ _ jl ay (bL (bR (bR (bL (bL (bK))))))
lemma uR:Pol 128 47 32 31 bd .down:=ac _ _ _ _ _ _ _ _ fY ay (bR (bR (bR (bL (bL (bK))))))
lemma uQ:Pol 128 47 32 31 am .up:=ac _ _ _ _ _ _ _ _ fY ay (bL (bL (bR (bL (bK)))))
lemma iL:Pol 8 3 4 3 aL .down:=ac _ _ _ _ _ _ _ _ bB aV (bL (bR (bL (bR (bL (bK))))))
lemma iK:Pol 8 3 4 3 bp .down:=ac _ _ _ _ _ _ _ _ bB aV (bR (bR (bL (bR (bL (bK))))))
lemma iJ:Pol 8 3 4 3 bd .down:=ac _ _ _ _ _ _ _ _ bB aV (bL (bR (bR (bL (bK)))))
lemma iI:Pol 8 3 4 3 am .up:=ac _ _ _ _ _ _ _ _ bB aV (bL (bR (bR (bR (bL (bK))))))
lemma iH:Pol 8 3 4 3 au .up:=ac _ _ _ _ _ _ _ _ bB aV (bR (bR (bR (bR (bL (bK))))))
lemma uP:Pol 8 3 8 6 ak .up:=ac _ _ _ _ _ _ _ _ bB aK (bL (bL (bL (bR (bK)))))
lemma uO:Pol 8 3 8 6 al .up:=ac _ _ _ _ _ _ _ _ bB aK (bR (bL (bL (bR (bK)))))
lemma uN:Pol 16 6 16 14 ak .up:=ac _ _ _ _ _ _ _ _ bT aw (bL (bR (bL (bR (bK)))))
lemma uM:Pol 16 6 16 14 al .up:=ac _ _ _ _ _ _ _ _ bT aw (bL (bR (bR (bL (bR (bK))))))
lemma lR:Pol 16 6 64 60 al .up:=ac _ _ _ _ _ _ _ _ bT aQ (bR (bR (bR (bL (bR (bK))))))
lemma mP:Pol 64 24 64 60 bH .up:=ac _ _ _ _ _ _ _ _ kb aQ (bL (bL (bR (bR (bK)))))
lemma uL:Pol 128 48 64 60 av .up:=ac _ _ _ _ _ _ _ _ fX aQ (bL (bR (bL (bR (bR (bK))))))
lemma uK:Pol 128 48 64 60 ax .up:=ac _ _ _ _ _ _ _ _ fX aQ (bR (bR (bL (bR (bR (bK))))))
lemma uJ:Pol 128 49 128 120 ax .up:=ac _ _ _ _ _ _ _ _ fW ct (bL (bR (bR (bR (bK)))))
lemma uI:Pol 128 49 128 120 ak .up:=ac _ _ _ _ _ _ _ _ fW ct (bL (bR (bR (bR (bR (bK))))))
lemma uH:Pol 256 98 256 242 ax .up:=ac _ _ _ _ _ _ _ _ ew iZ (bR (bR (bR (bR (bR (bK))))))
lemma uG:Pol 256 98 256 243 ap .down:=ac _ _ _ _ _ _ _ _ ew fB (bL (bL (bL (bL (bJ)))))
lemma uF:Pol 256 98 256 243 ak .down:=ac _ _ _ _ _ _ _ _ ew fB (bR (bL (bL (bL (bJ)))))
lemma uE:Pol 256 99 128 121 av .down:=ac _ _ _ _ _ _ _ _ fV dp (bL (bR (bL (bL (bJ)))))
lemma uD:Pol 256 99 128 121 ap .down:=ac _ _ _ _ _ _ _ _ fV dp (bL (bR (bR (bL (bL (bJ))))))
lemma uC:Pol 64 25 64 60 av .down:=ac _ _ _ _ _ _ _ _ ka aQ (bR (bR (bR (bL (bL (bJ))))))
lemma uB:Pol 32 13 64 60 bH .down:=ac _ _ _ _ _ _ _ _ eZ aQ (bL (bL (bR (bL (bJ)))))
lemma uA:Pol 32 13 64 60 av .down:=ac _ _ _ _ _ _ _ _ eZ aQ (bL (bR (bL (bR (bL (bJ))))))
lemma uz:Pol 32 13 64 60 ax .down:=ac _ _ _ _ _ _ _ _ eZ aQ (bR (bR (bL (bR (bL (bJ))))))
lemma uy:Pol 16 6 64 61 ap .down:=ac _ _ _ _ _ _ _ _ bT bP (bL (bR (bR (bL (bJ)))))
lemma ux:Pol 16 6 64 61 ak .down:=ac _ _ _ _ _ _ _ _ bT bP (bL (bR (bR (bR (bL (bJ))))))
lemma uw:Pol 16 6 32 31 ax .down:=ac _ _ _ _ _ _ _ _ bT ay (bR (bR (bR (bR (bL (bJ))))))
lemma uv:Pol 16 6 32 31 ap .down:=ac _ _ _ _ _ _ _ _ bT ay (bL (bL (bL (bR (bJ)))))
lemma uu:Pol 16 6 32 31 ak .down:=ac _ _ _ _ _ _ _ _ bT ay (bR (bL (bL (bR (bJ)))))
lemma ut:Pol 16 7 8 7 bH .down:=ac _ _ _ _ _ _ _ _ fw bh (bL (bR (bL (bR (bJ)))))
lemma us:Pol 16 7 8 7 av .down:=ac _ _ _ _ _ _ _ _ fw bh (bL (bR (bR (bL (bR (bJ))))))
lemma ur:Pol 16 7 8 7 ax .down:=ac _ _ _ _ _ _ _ _ fw bh (bR (bR (bR (bL (bR (bJ))))))
lemma kH:Pol 2 1 1 0 bH .down:=ac _ _ _ _ _ _ _ _ bD aq (bL (bL (bR (bR (bJ)))))
lemma kG:Pol 2 1 1 0 eV .down:=ac _ _ _ _ _ _ _ _ bD aq (bL (bR (bL (bR (bR (bJ))))))
lemma kF:Pol 2 1 1 0 bF .down:=ac _ _ _ _ _ _ _ _ bD aq (bR (bR (bL (bR (bR (bJ))))))
lemma kE:Pol 2 1 1 0 aL .down:=ac _ _ _ _ _ _ _ _ bD aq (bL (bR (bR (bR (bJ)))))
lemma kD:Pol 2 1 1 0 bp .down:=ac _ _ _ _ _ _ _ _ bD aq (bL (bR (bR (bR (bR (bJ))))))
lemma kC:Pol 2 1 1 0 bd .down:=ac _ _ _ _ _ _ _ _ bD aq (bR (bR (bR (bR (bR (bJ))))))
lemma kB:Pol 2 1 1 0 am .up:=ac _ _ _ _ _ _ _ _ bD aq (bL (bL (bL (bL (bI)))))
lemma kA:Pol 2 1 1 0 au .up:=ac _ _ _ _ _ _ _ _ bD aq (bR (bL (bL (bL (bI)))))
lemma kz:Pol 2 1 1 0 bc .up:=ac _ _ _ _ _ _ _ _ bD aq (bL (bR (bL (bL (bI)))))
lemma ky:Pol 2 1 1 0 bs .up:=ac _ _ _ _ _ _ _ _ bD aq (bL (bR (bR (bL (bL (bI))))))
lemma mz:Pol 4 2 1 0 al .up:=ac _ _ _ _ _ _ _ _ dL aq (bR (bR (bR (bL (bL (bI))))))
lemma mO:Pol 4 2 2 0 ak .up:=ac _ _ _ _ _ _ _ _ dL as (bL (bL (bR (bL (bI)))))
lemma ri:Pol 8 4 2 0 dj .up:=ac _ _ _ _ _ _ _ _ iG as (bL (bR (bL (bR (bL (bI))))))
lemma rh:Pol 8 4 2 0 ap .up:=ac _ _ _ _ _ _ _ _ iG as (bR (bR (bL (bR (bL (bI))))))
lemma uq:Pol 32 16 2 0 dQ .up:=ac _ _ _ _ _ _ _ _ gD as (bL (bR (bR (bL (bI)))))
lemma uo:Pol 32 16 2 0 ax .up:=ac _ _ _ _ _ _ _ _ gD as (bL (bR (bR (bR (bL (bI))))))
lemma un:Pol 32 17 2 0 av .down:=ac _ _ _ _ _ _ _ _ kd as (bR (bR (bR (bR (bL (bI))))))
lemma um:Pol 16 9 2 0 av .down:=ac _ _ _ _ _ _ _ _ kU as (bL (bL (bL (bR (bI)))))
lemma sL:Pol 8 5 2 0 di .down:=ac _ _ _ _ _ _ _ _ iF as (bR (bL (bL (bR (bI)))))
lemma sK:Pol 8 5 2 0 av .down:=ac _ _ _ _ _ _ _ _ iF as (bL (bR (bL (bR (bI)))))
lemma ul:Pol 16 10 2 0 dj .up:=ac _ _ _ _ _ _ _ _ kf as (bL (bR (bR (bL (bR (bI))))))
lemma uk:Pol 16 11 2 0 ax .down:=ac _ _ _ _ _ _ _ _ ke as (bR (bR (bR (bL (bR (bI))))))
lemma uj:Pol 4 2 2 1 dj .up:=ac _ _ _ _ _ _ _ _ dL dD (bL (bL (bR (bR (bI)))))
lemma uh:Pol 4 2 2 1 dQ .up:=ac _ _ _ _ _ _ _ _ dL dD (bL (bR (bL (bR (bR (bI))))))
lemma ug:Pol 4 2 2 1 av .down:=ac _ _ _ _ _ _ _ _ dL dD (bR (bR (bL (bR (bR (bI))))))
lemma rg:Pol 4 3 1 0 di .down:=ac _ _ _ _ _ _ _ _ eP aq (bL (bR (bR (bR (bI)))))
lemma rf:Pol 4 3 1 0 av .down:=ac _ _ _ _ _ _ _ _ eP aq (bL (bR (bR (bR (bR (bI))))))
lemma rd:Pol 4 3 1 0 ax .down:=ac _ _ _ _ _ _ _ _ eP aq (bR (bR (bR (bR (bR (bI))))))
lemma qZ:Pol 4 3 1 0 ap .down:=ac _ _ _ _ _ _ _ _ eP aq (bL (bL (iT)))
lemma uf:Pol 8 6 2 0 al .up:=ac _ _ _ _ _ _ _ _ iE as (bR (bL (iT)))
lemma ue:Pol 8 6 2 1 dj .up:=ac _ _ _ _ _ _ _ _ iE dD (bL (bR (iT)))
lemma ud:Pol 8 7 1 0 dQ .down:=ac _ _ _ _ _ _ _ _ iD aq (bL (bR (bR (iT))))
lemma uc:Pol 8 7 1 0 ak .down:=ac _ _ _ _ _ _ _ _ iD aq (bR (bR (bR (iT))))
lemma sf:ag 4 0 2 0:=by
  apply ah (ms:=u 22 ++ [.both,.both] ++ d 4 ++ [.both] ++ u 6)
  · exact .cons (ab s16 4 0 2 0) <| .cons (ab s15 4 0 2 0) <| .cons (ab s14 4 0 2 0) <| .cons (ab s13 4 0 2 0) <|
    .cons (ab s12 4 0 2 0) <| .cons (ab s11 4 0 2 0) <| .cons (ab s10 4 0 2 0) <| .cons (ab s9 4 0 2 0) <|
    .cons (ab s8 4 0 2 0) <| .cons (ab s7 4 0 2 0) <| .cons (ab s6 4 0 2 0) <| .cons (ab s5 4 0 2 0) <|
    .cons (ab s27 2 0 1 0) <| .cons (ab s26 2 0 1 0) <| .cons (ab s25 2 0 1 0) <| .cons (ab s24 2 0 1 0) <|
    .cons (ab s23 2 0 1 0) <| .cons (ab s22 2 0 1 0) <| .cons (ab s21 2 0 1 0) <| .cons (ab s20 2 0 1 0) <|
    .cons s31 <| .cons s30 <| .cons ae <| .cons ae <|
    .cons (ab s19 2 0 1 0) <| .cons (ab s4 4 0 2 0) <| .cons (ab s3 4 0 2 0) <| .cons (ab s2 4 0 2 0) <|
    .cons ae <| .cons s29 <| .cons s28 <| .cons (ab s18 2 0 2 0) <|
    .cons (ab s17 2 0 2 0) <| .cons (ab s1 4 0 2 0) <| .cons (ab s0 4 0 2 0) <| .nil
  · decide
lemma se:ag 8 2 2 0:=by
  apply ah (ms:=u 22 ++ [.both] ++ d 6 ++ [.both] ++ u 5)
  · exact .cons (ab s16 8 2 2 0) <| .cons (ab s15 8 2 2 0) <| .cons (ab s14 8 2 2 0) <| .cons (ab s13 8 2 2 0) <|
    .cons (ab s12 8 2 2 0) <| .cons (ab s11 8 2 2 0) <| .cons (ab s10 8 2 2 0) <| .cons (ab s9 8 2 2 0) <|
    .cons (ab s8 8 2 2 0) <| .cons (ab s7 8 2 2 0) <| .cons (ab s6 8 2 2 0) <| .cons (ab s5 8 2 2 0) <|
    .cons (ab s27 4 2 1 0) <| .cons (ab s26 4 2 1 0) <| .cons (ab s25 4 2 1 0) <| .cons (ab s24 4 2 1 0) <|
    .cons (ab s23 4 2 1 0) <| .cons (ab s22 4 2 1 0) <| .cons (ab s21 4 2 1 0) <| .cons (ab s20 4 2 1 0) <|
    .cons s36 <| .cons s35 <| .cons ae <| .cons (ab s33 2 0 1 0) <|
    .cons (ab s19 4 2 1 0) <| .cons (ab s4 8 2 2 0) <| .cons (ab s3 8 2 2 0) <| .cons (ab s2 8 2 2 0) <|
    .cons (ab s32 2 0 1 0) <| .cons ae <| .cons s34 <| .cons (ab s18 4 2 2 0) <|
    .cons (ab s17 4 2 2 0) <| .cons (ab s1 8 2 2 0) <| .cons (ab s0 8 2 2 0) <| .nil
  · decide
lemma sd:ag 8 3 2 0:=by
  apply ah (ms:=u 20 ++ [.both,.both] ++ d 8 ++ [.both] ++ u 4)
  · exact .cons (ab s16 8 3 2 0) <| .cons (ab s15 8 3 2 0) <| .cons (ab s14 8 3 2 0) <| .cons (ab s13 8 3 2 0) <|
    .cons (ab s12 8 3 2 0) <| .cons (ab s11 8 3 2 0) <| .cons (ab s10 8 3 2 0) <| .cons (ab s9 8 3 2 0) <|
    .cons (ab s8 8 3 2 0) <| .cons (ab s7 8 3 2 0) <| .cons (ab s6 8 3 2 0) <| .cons (ab s5 8 3 2 0) <|
    .cons (ab s27 4 3 1 0) <| .cons (ab s26 4 3 1 0) <| .cons (ab s25 4 3 1 0) <| .cons (ab s24 4 3 1 0) <|
    .cons (ab s23 4 3 1 0) <| .cons (ab s22 4 3 1 0) <| .cons (ab s21 4 3 1 0) <| .cons (ab s20 4 3 1 0) <|
    .cons ae <| .cons ae <| .cons s38 <| .cons (ab s33 2 1 1 0) <|
    .cons (ab s19 4 3 1 0) <| .cons (ab s4 8 3 2 0) <| .cons (ab s3 8 3 2 0) <| .cons (ab s2 8 3 2 0) <|
    .cons (ab s32 2 1 1 0) <| .cons s37 <| .cons ae <| .cons (ab s18 4 3 2 0) <|
    .cons (ab s17 4 3 2 0) <| .cons (ab s1 8 3 2 0) <| .cons (ab s0 8 3 2 0) <| .nil
  · decide
lemma sc:ag 4 0 4 2:=by
  apply ah (ms:=u 23 ++ [.both] ++ d 5 ++ u 6)
  · exact .cons (ab s16 4 0 4 2) <| .cons (ab s15 4 0 4 2) <| .cons (ab s14 4 0 4 2) <| .cons (ab s13 4 0 4 2) <|
    .cons (ab s12 4 0 4 2) <| .cons (ab s11 4 0 4 2) <| .cons (ab s10 4 0 4 2) <| .cons (ab s9 4 0 4 2) <|
    .cons (ab s8 4 0 4 2) <| .cons (ab s7 4 0 4 2) <| .cons (ab s6 4 0 4 2) <| .cons (ab s5 4 0 4 2) <|
    .cons (ab s48 2 0 1 0) <| .cons (ab s47 2 0 1 0) <| .cons (ab s46 2 0 1 0) <| .cons (ab s45 2 0 1 0) <|
    .cons (ab s44 2 0 1 0) <| .cons (ab s43 2 0 1 0) <| .cons (ab s42 2 0 1 0) <| .cons s53 <|
    .cons s52 <| .cons s51 <| .cons s50 <| .cons ae <|
    .cons (ab s41 2 0 1 0) <| .cons (ab s4 4 0 4 2) <| .cons (ab s3 4 0 4 2) <| .cons (ab s2 4 0 4 2) <|
    .cons (ab s40 2 0 2 0) <| .cons s49 <| .cons (ab s39 2 0 2 0) <| .cons (ab s18 2 0 4 2) <|
    .cons (ab s17 2 0 4 2) <| .cons (ab s1 4 0 4 2) <| .cons (ab s0 4 0 4 2) <| .nil
  · decide
lemma sb:ag 8 2 4 2:=by
  apply ah (ms:=u 21 ++ [.both,.both] ++ d 6 ++ [.both] ++ u 5)
  · exact .cons (ab s16 8 2 4 2) <| .cons (ab s15 8 2 4 2) <| .cons (ab s14 8 2 4 2) <| .cons (ab s13 8 2 4 2) <|
    .cons (ab s12 8 2 4 2) <| .cons (ab s11 8 2 4 2) <| .cons (ab s10 8 2 4 2) <| .cons (ab s9 8 2 4 2) <|
    .cons (ab s8 8 2 4 2) <| .cons (ab s7 8 2 4 2) <| .cons (ab s6 8 2 4 2) <| .cons (ab s5 8 2 4 2) <|
    .cons (ab s48 4 2 1 0) <| .cons (ab s47 4 2 1 0) <| .cons (ab s46 4 2 1 0) <| .cons (ab s45 4 2 1 0) <|
    .cons (ab s44 4 2 1 0) <| .cons (ab s43 4 2 1 0) <| .cons (ab s42 4 2 1 0) <| .cons s56 <|
    .cons s55 <| .cons ae <| .cons ae <| .cons (ab s54 2 0 1 0) <|
    .cons (ab s41 4 2 1 0) <| .cons (ab s4 8 2 4 2) <| .cons (ab s3 8 2 4 2) <| .cons (ab s2 8 2 4 2) <|
    .cons (ab s40 4 2 2 0) <| .cons ae <| .cons (ab s39 4 2 2 0) <| .cons (ab s18 4 2 4 2) <|
    .cons (ab s17 4 2 4 2) <| .cons (ab s1 8 2 4 2) <| .cons (ab s0 8 2 4 2) <| .nil
  · decide
lemma sa:ag 8 3 4 2:=by
  apply ah (ms:=u 19 ++ [.both,.both,.both] ++ d 7 ++ [.both] ++ u 5)
  · exact .cons (ab s16 8 3 4 2) <| .cons (ab s15 8 3 4 2) <| .cons (ab s14 8 3 4 2) <| .cons (ab s13 8 3 4 2) <|
    .cons (ab s12 8 3 4 2) <| .cons (ab s11 8 3 4 2) <| .cons (ab s10 8 3 4 2) <| .cons (ab s9 8 3 4 2) <|
    .cons (ab s8 8 3 4 2) <| .cons (ab s7 8 3 4 2) <| .cons (ab s6 8 3 4 2) <| .cons (ab s5 8 3 4 2) <|
    .cons (ab s48 4 3 1 0) <| .cons (ab s47 4 3 1 0) <| .cons (ab s46 4 3 1 0) <| .cons (ab s45 4 3 1 0) <|
    .cons (ab s44 4 3 1 0) <| .cons (ab s43 4 3 1 0) <| .cons (ab s42 4 3 1 0) <| .cons ae <|
    .cons ae <| .cons ae <| .cons s57 <| .cons (ab s54 2 1 1 0) <|
    .cons (ab s41 4 3 1 0) <| .cons (ab s4 8 3 4 2) <| .cons (ab s3 8 3 4 2) <| .cons (ab s2 8 3 4 2) <|
    .cons (ab s40 4 3 2 0) <| .cons ae <| .cons (ab s39 4 3 2 0) <| .cons (ab s18 4 3 4 2) <|
    .cons (ab s17 4 3 4 2) <| .cons (ab s1 8 3 4 2) <| .cons (ab s0 8 3 4 2) <| .nil
  · decide
lemma rZ:ag 8 0 32 24:=by
  apply ah (ms:=u 24 ++ d 5 ++ u 6)
  · exact .cons (ab s16 8 0 32 24) <| .cons (ab s15 8 0 32 24) <| .cons (ab s14 8 0 32 24) <| .cons (ab s13 8 0 32 24) <|
    .cons (ab s12 8 0 32 24) <| .cons (ab s11 8 0 32 24) <| .cons (ab s10 8 0 32 24) <| .cons (ab s9 8 0 32 24) <|
    .cons (ab s8 8 0 32 24) <| .cons (ab s7 8 0 32 24) <| .cons (ab s6 8 0 32 24) <| .cons (ab s5 8 0 32 24) <|
    .cons (ab s66 1 0 4 0) <| .cons (ab s65 1 0 4 0) <| .cons (ab s68 1 0 2 0) <| .cons s71 <|
    .cons s70 <| .cons s69 <| .cons (ab s67 1 0 2 0) <| .cons (ab s62 2 0 8 0) <|
    .cons (ab s61 2 0 8 0) <| .cons (ab s60 2 0 8 0) <| .cons (ab s59 2 0 8 0) <| .cons (ab s63 1 0 8 0) <|
    .cons (ab s64 1 0 4 0) <| .cons (ab s4 8 0 32 24) <| .cons (ab s3 8 0 32 24) <| .cons (ab s2 8 0 32 24) <|
    .cons (ab s40 4 0 16 8) <| .cons (ab s58 2 0 8 0) <| .cons (ab s39 4 0 16 8) <| .cons (ab s18 4 0 32 24) <|
    .cons (ab s17 4 0 32 24) <| .cons (ab s1 8 0 32 24) <| .cons (ab s0 8 0 32 24) <| .nil
  · decide
lemma rY:ag 16 0 64 50:=by
  apply ah (ms:=u 16 ++ [.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 0 64 50) <| .cons (ab s15 16 0 64 50) <| .cons (ab s14 16 0 64 50) <| .cons (ab s13 16 0 64 50) <|
    .cons (ab s12 16 0 64 50) <| .cons (ab s11 16 0 64 50) <| .cons (ab s10 16 0 64 50) <| .cons (ab s9 16 0 64 50) <|
    .cons (ab s8 16 0 64 50) <| .cons (ab s7 16 0 64 50) <| .cons (ab s6 16 0 64 50) <| .cons (ab s5 16 0 64 50) <|
    .cons (ab s66 2 0 8 2) <| .cons (ab s65 2 0 8 2) <| .cons (ab s68 2 0 4 2) <| .cons s73 <|
    .cons ae <| .cons s72 <| .cons (ab s67 2 0 4 2) <| .cons (ab s62 4 0 16 2) <|
    .cons (ab s61 4 0 16 2) <| .cons (ab s60 4 0 16 2) <| .cons (ab s59 4 0 16 2) <| .cons (ab s63 2 0 16 2) <|
    .cons (ab s64 2 0 8 2) <| .cons (ab s4 16 0 64 50) <| .cons (ab s3 16 0 64 50) <| .cons (ab s2 16 0 64 50) <|
    .cons (ab s40 8 0 32 18) <| .cons (ab s58 4 0 16 2) <| .cons (ab s39 8 0 32 18) <| .cons (ab s18 8 0 64 50) <|
    .cons (ab s17 8 0 64 50) <| .cons (ab s1 16 0 64 50) <| .cons (ab s0 16 0 64 50) <| .nil
  · decide
lemma rX:ag 32 0 128 102:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 0 128 102) <| .cons (ab s15 32 0 128 102) <| .cons (ab s14 32 0 128 102) <| .cons (ab s13 32 0 128 102) <|
    .cons (ab s12 32 0 128 102) <| .cons (ab s11 32 0 128 102) <| .cons (ab s10 32 0 128 102) <| .cons (ab s9 32 0 128 102) <|
    .cons (ab s8 32 0 128 102) <| .cons (ab s7 32 0 128 102) <| .cons (ab s6 32 0 128 102) <| .cons (ab s5 32 0 128 102) <|
    .cons (ab s66 4 0 16 6) <| .cons (ab s65 4 0 16 6) <| .cons (ab s68 4 0 8 6) <| .cons ae <|
    .cons ae <| .cons s74 <| .cons (ab s67 4 0 8 6) <| .cons (ab s62 8 0 32 6) <|
    .cons (ab s61 8 0 32 6) <| .cons (ab s60 8 0 32 6) <| .cons (ab s59 8 0 32 6) <| .cons (ab s63 4 0 32 6) <|
    .cons (ab s64 4 0 16 6) <| .cons (ab s4 32 0 128 102) <| .cons (ab s3 32 0 128 102) <| .cons (ab s2 32 0 128 102) <|
    .cons (ab s40 16 0 64 38) <| .cons (ab s58 8 0 32 6) <| .cons (ab s39 16 0 64 38) <| .cons (ab s18 16 0 128 102) <|
    .cons (ab s17 16 0 128 102) <| .cons (ab s1 32 0 128 102) <| .cons (ab s0 32 0 128 102) <| .nil
  · decide
lemma rW:ag 64 0 128 103:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 0 128 103) <| .cons (ab s15 64 0 128 103) <| .cons (ab s14 64 0 128 103) <| .cons (ab s13 64 0 128 103) <|
    .cons (ab s12 64 0 128 103) <| .cons (ab s11 64 0 128 103) <| .cons (ab s10 64 0 128 103) <| .cons (ab s9 64 0 128 103) <|
    .cons (ab s8 64 0 128 103) <| .cons (ab s7 64 0 128 103) <| .cons (ab s6 64 0 128 103) <| .cons (ab s5 64 0 128 103) <|
    .cons (ab s66 8 0 16 7) <| .cons (ab s65 8 0 16 7) <| .cons (ab s68 8 0 8 7) <| .cons ae <|
    .cons s75 <| .cons ae <| .cons (ab s67 8 0 8 7) <| .cons (ab s62 16 0 32 7) <|
    .cons (ab s61 16 0 32 7) <| .cons (ab s60 16 0 32 7) <| .cons (ab s59 16 0 32 7) <| .cons (ab s63 8 0 32 7) <|
    .cons (ab s64 8 0 16 7) <| .cons (ab s4 64 0 128 103) <| .cons (ab s3 64 0 128 103) <| .cons (ab s2 64 0 128 103) <|
    .cons (ab s40 32 0 64 39) <| .cons (ab s58 16 0 32 7) <| .cons (ab s39 32 0 64 39) <| .cons (ab s18 32 0 128 103) <|
    .cons (ab s17 32 0 128 103) <| .cons (ab s1 64 0 128 103) <| .cons (ab s0 64 0 128 103) <| .nil
  · decide
lemma qi:ag 64 1 128 103:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 1 128 103) <| .cons (ab s15 64 1 128 103) <| .cons (ab s14 64 1 128 103) <| .cons (ab s13 64 1 128 103) <|
    .cons (ab s12 64 1 128 103) <| .cons (ab s11 64 1 128 103) <| .cons (ab s10 64 1 128 103) <| .cons (ab s9 64 1 128 103) <|
    .cons (ab s8 64 1 128 103) <| .cons (ab s7 64 1 128 103) <| .cons (ab s6 64 1 128 103) <| .cons (ab s5 64 1 128 103) <|
    .cons (ab s66 8 1 16 7) <| .cons (ab s65 8 1 16 7) <| .cons (ab s68 8 1 8 7) <| .cons ae <|
    .cons ae <| .cons s76 <| .cons (ab s67 8 1 8 7) <| .cons (ab s62 16 1 32 7) <|
    .cons (ab s61 16 1 32 7) <| .cons (ab s60 16 1 32 7) <| .cons (ab s59 16 1 32 7) <| .cons (ab s63 8 1 32 7) <|
    .cons (ab s64 8 1 16 7) <| .cons (ab s4 64 1 128 103) <| .cons (ab s3 64 1 128 103) <| .cons (ab s2 64 1 128 103) <|
    .cons (ab s40 32 1 64 39) <| .cons (ab s58 16 1 32 7) <| .cons (ab s39 32 1 64 39) <| .cons (ab s18 32 1 128 103) <|
    .cons (ab s17 32 1 128 103) <| .cons (ab s1 64 1 128 103) <| .cons (ab s0 64 1 128 103) <| .nil
  · decide
lemma qh:ag 32 1 64 51:=by
  apply ah (ms:=u 16 ++ [.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 1 64 51) <| .cons (ab s15 32 1 64 51) <| .cons (ab s14 32 1 64 51) <| .cons (ab s13 32 1 64 51) <|
    .cons (ab s12 32 1 64 51) <| .cons (ab s11 32 1 64 51) <| .cons (ab s10 32 1 64 51) <| .cons (ab s9 32 1 64 51) <|
    .cons (ab s8 32 1 64 51) <| .cons (ab s7 32 1 64 51) <| .cons (ab s6 32 1 64 51) <| .cons (ab s5 32 1 64 51) <|
    .cons (ab s66 4 1 8 3) <| .cons (ab s65 4 1 8 3) <| .cons (ab s68 4 1 4 3) <| .cons s78 <|
    .cons ae <| .cons s77 <| .cons (ab s67 4 1 4 3) <| .cons (ab s62 8 1 16 3) <|
    .cons (ab s61 8 1 16 3) <| .cons (ab s60 8 1 16 3) <| .cons (ab s59 8 1 16 3) <| .cons (ab s63 4 1 16 3) <|
    .cons (ab s64 4 1 8 3) <| .cons (ab s4 32 1 64 51) <| .cons (ab s3 32 1 64 51) <| .cons (ab s2 32 1 64 51) <|
    .cons (ab s40 16 1 32 19) <| .cons (ab s58 8 1 16 3) <| .cons (ab s39 16 1 32 19) <| .cons (ab s18 16 1 64 51) <|
    .cons (ab s17 16 1 64 51) <| .cons (ab s1 32 1 64 51) <| .cons (ab s0 32 1 64 51) <| .nil
  · decide
lemma qg:ag 16 1 32 25:=by
  apply ah (ms:=u 24 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 1 32 25) <| .cons (ab s15 16 1 32 25) <| .cons (ab s14 16 1 32 25) <| .cons (ab s13 16 1 32 25) <|
    .cons (ab s12 16 1 32 25) <| .cons (ab s11 16 1 32 25) <| .cons (ab s10 16 1 32 25) <| .cons (ab s9 16 1 32 25) <|
    .cons (ab s8 16 1 32 25) <| .cons (ab s7 16 1 32 25) <| .cons (ab s6 16 1 32 25) <| .cons (ab s5 16 1 32 25) <|
    .cons (ab s66 2 1 4 1) <| .cons (ab s65 2 1 4 1) <| .cons (ab s68 2 1 2 1) <| .cons s81 <|
    .cons s80 <| .cons s79 <| .cons (ab s67 2 1 2 1) <| .cons (ab s62 4 1 8 1) <|
    .cons (ab s61 4 1 8 1) <| .cons (ab s60 4 1 8 1) <| .cons (ab s59 4 1 8 1) <| .cons (ab s63 2 1 8 1) <|
    .cons (ab s64 2 1 4 1) <| .cons (ab s4 16 1 32 25) <| .cons (ab s3 16 1 32 25) <| .cons (ab s2 16 1 32 25) <|
    .cons (ab s40 8 1 16 9) <| .cons (ab s58 4 1 8 1) <| .cons (ab s39 8 1 16 9) <| .cons (ab s18 8 1 32 25) <|
    .cons (ab s17 8 1 32 25) <| .cons (ab s1 16 1 32 25) <| .cons (ab s0 16 1 32 25) <| .nil
  · decide
lemma qf:ag 32 0 64 52:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 0 64 52) <| .cons (ab s15 32 0 64 52) <| .cons (ab s14 32 0 64 52) <| .cons (ab s13 32 0 64 52) <|
    .cons (ab s12 32 0 64 52) <| .cons (ab s11 32 0 64 52) <| .cons (ab s10 32 0 64 52) <| .cons (ab s9 32 0 64 52) <|
    .cons (ab s8 32 0 64 52) <| .cons (ab s7 32 0 64 52) <| .cons (ab s6 32 0 64 52) <| .cons (ab s5 32 0 64 52) <|
    .cons (ab s66 4 0 8 4) <| .cons (ab s65 4 0 8 4) <| .cons (ab s83 2 0 1 0) <| .cons ae <|
    .cons s84 <| .cons ae <| .cons (ab s82 4 0 2 0) <| .cons (ab s62 8 0 16 4) <|
    .cons (ab s61 8 0 16 4) <| .cons (ab s60 8 0 16 4) <| .cons (ab s59 8 0 16 4) <| .cons (ab s63 4 0 16 4) <|
    .cons (ab s64 4 0 8 4) <| .cons (ab s4 32 0 64 52) <| .cons (ab s3 32 0 64 52) <| .cons (ab s2 32 0 64 52) <|
    .cons (ab s40 16 0 32 20) <| .cons (ab s58 8 0 16 4) <| .cons (ab s39 16 0 32 20) <| .cons (ab s18 16 0 64 52) <|
    .cons (ab s17 16 0 64 52) <| .cons (ab s1 32 0 64 52) <| .cons (ab s0 32 0 64 52) <| .nil
  · decide
lemma qe:ag 32 1 128 104:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 1 128 104) <| .cons (ab s15 32 1 128 104) <| .cons (ab s14 32 1 128 104) <| .cons (ab s13 32 1 128 104) <|
    .cons (ab s12 32 1 128 104) <| .cons (ab s11 32 1 128 104) <| .cons (ab s10 32 1 128 104) <| .cons (ab s9 32 1 128 104) <|
    .cons (ab s8 32 1 128 104) <| .cons (ab s7 32 1 128 104) <| .cons (ab s6 32 1 128 104) <| .cons (ab s5 32 1 128 104) <|
    .cons (ab s66 4 1 16 8) <| .cons (ab s65 4 1 16 8) <| .cons (ab s83 2 1 2 0) <| .cons ae <|
    .cons ae <| .cons s85 <| .cons (ab s82 4 1 4 0) <| .cons (ab s62 8 1 32 8) <|
    .cons (ab s61 8 1 32 8) <| .cons (ab s60 8 1 32 8) <| .cons (ab s59 8 1 32 8) <| .cons (ab s63 4 1 32 8) <|
    .cons (ab s64 4 1 16 8) <| .cons (ab s4 32 1 128 104) <| .cons (ab s3 32 1 128 104) <| .cons (ab s2 32 1 128 104) <|
    .cons (ab s40 16 1 64 40) <| .cons (ab s58 8 1 32 8) <| .cons (ab s39 16 1 64 40) <| .cons (ab s18 16 1 128 104) <|
    .cons (ab s17 16 1 128 104) <| .cons (ab s1 32 1 128 104) <| .cons (ab s0 32 1 128 104) <| .nil
  · decide
lemma qd:ag 64 2 128 105:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 2 128 105) <| .cons (ab s15 64 2 128 105) <| .cons (ab s14 64 2 128 105) <| .cons (ab s13 64 2 128 105) <|
    .cons (ab s12 64 2 128 105) <| .cons (ab s11 64 2 128 105) <| .cons (ab s10 64 2 128 105) <| .cons (ab s9 64 2 128 105) <|
    .cons (ab s8 64 2 128 105) <| .cons (ab s7 64 2 128 105) <| .cons (ab s6 64 2 128 105) <| .cons (ab s5 64 2 128 105) <|
    .cons (ab s66 8 2 16 9) <| .cons (ab s65 8 2 16 9) <| .cons (ab s83 4 2 2 1) <| .cons ae <|
    .cons s86 <| .cons ae <| .cons (ab s82 8 2 4 1) <| .cons (ab s62 16 2 32 9) <|
    .cons (ab s61 16 2 32 9) <| .cons (ab s60 16 2 32 9) <| .cons (ab s59 16 2 32 9) <| .cons (ab s63 8 2 32 9) <|
    .cons (ab s64 8 2 16 9) <| .cons (ab s4 64 2 128 105) <| .cons (ab s3 64 2 128 105) <| .cons (ab s2 64 2 128 105) <|
    .cons (ab s40 32 2 64 41) <| .cons (ab s58 16 2 32 9) <| .cons (ab s39 32 2 64 41) <| .cons (ab s18 32 2 128 105) <|
    .cons (ab s17 32 2 128 105) <| .cons (ab s1 64 2 128 105) <| .cons (ab s0 64 2 128 105) <| .nil
  · decide
lemma qc:ag 64 3 128 105:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 3 128 105) <| .cons (ab s15 64 3 128 105) <| .cons (ab s14 64 3 128 105) <| .cons (ab s13 64 3 128 105) <|
    .cons (ab s12 64 3 128 105) <| .cons (ab s11 64 3 128 105) <| .cons (ab s10 64 3 128 105) <| .cons (ab s9 64 3 128 105) <|
    .cons (ab s8 64 3 128 105) <| .cons (ab s7 64 3 128 105) <| .cons (ab s6 64 3 128 105) <| .cons (ab s5 64 3 128 105) <|
    .cons (ab s66 8 3 16 9) <| .cons (ab s65 8 3 16 9) <| .cons (ab s83 4 3 2 1) <| .cons ae <|
    .cons ae <| .cons s87 <| .cons (ab s82 8 3 4 1) <| .cons (ab s62 16 3 32 9) <|
    .cons (ab s61 16 3 32 9) <| .cons (ab s60 16 3 32 9) <| .cons (ab s59 16 3 32 9) <| .cons (ab s63 8 3 32 9) <|
    .cons (ab s64 8 3 16 9) <| .cons (ab s4 64 3 128 105) <| .cons (ab s3 64 3 128 105) <| .cons (ab s2 64 3 128 105) <|
    .cons (ab s40 32 3 64 41) <| .cons (ab s58 16 3 32 9) <| .cons (ab s39 32 3 64 41) <| .cons (ab s18 32 3 128 105) <|
    .cons (ab s17 32 3 128 105) <| .cons (ab s1 64 3 128 105) <| .cons (ab s0 64 3 128 105) <| .nil
  · decide
lemma qb:ag 32 0 64 53:=by
  apply ah (ms:=u 14 ++ [.both,.down,.down,.down] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 0 64 53) <| .cons (ab s15 32 0 64 53) <| .cons (ab s14 32 0 64 53) <| .cons (ab s13 32 0 64 53) <|
    .cons (ab s12 32 0 64 53) <| .cons (ab s11 32 0 64 53) <| .cons (ab s10 32 0 64 53) <| .cons (ab s9 32 0 64 53) <|
    .cons (ab s8 32 0 64 53) <| .cons (ab s7 32 0 64 53) <| .cons (ab s6 32 0 64 53) <| .cons (ab s5 32 0 64 53) <|
    .cons (ab s66 4 0 8 5) <| .cons (ab s65 4 0 8 5) <| .cons ae <| .cons s90 <|
    .cons (ab s88 2 0 1 0) <| .cons s89 <| .cons (ab s82 4 0 2 1) <| .cons (ab s62 8 0 16 5) <|
    .cons (ab s61 8 0 16 5) <| .cons (ab s60 8 0 16 5) <| .cons (ab s59 8 0 16 5) <| .cons (ab s63 4 0 16 5) <|
    .cons (ab s64 4 0 8 5) <| .cons (ab s4 32 0 64 53) <| .cons (ab s3 32 0 64 53) <| .cons (ab s2 32 0 64 53) <|
    .cons (ab s40 16 0 32 21) <| .cons (ab s58 8 0 16 5) <| .cons (ab s39 16 0 32 21) <| .cons (ab s18 16 0 64 53) <|
    .cons (ab s17 16 0 64 53) <| .cons (ab s1 32 0 64 53) <| .cons (ab s0 32 0 64 53) <| .nil
  · decide
lemma qa:ag 32 1 64 53:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 1 64 53) <| .cons (ab s15 32 1 64 53) <| .cons (ab s14 32 1 64 53) <| .cons (ab s13 32 1 64 53) <|
    .cons (ab s12 32 1 64 53) <| .cons (ab s11 32 1 64 53) <| .cons (ab s10 32 1 64 53) <| .cons (ab s9 32 1 64 53) <|
    .cons (ab s8 32 1 64 53) <| .cons (ab s7 32 1 64 53) <| .cons (ab s6 32 1 64 53) <| .cons (ab s5 32 1 64 53) <|
    .cons (ab s66 4 1 8 5) <| .cons (ab s65 4 1 8 5) <| .cons s91 <| .cons ae <|
    .cons (ab s88 2 1 1 0) <| .cons ae <| .cons (ab s82 4 1 2 1) <| .cons (ab s62 8 1 16 5) <|
    .cons (ab s61 8 1 16 5) <| .cons (ab s60 8 1 16 5) <| .cons (ab s59 8 1 16 5) <| .cons (ab s63 4 1 16 5) <|
    .cons (ab s64 4 1 8 5) <| .cons (ab s4 32 1 64 53) <| .cons (ab s3 32 1 64 53) <| .cons (ab s2 32 1 64 53) <|
    .cons (ab s40 16 1 32 21) <| .cons (ab s58 8 1 16 5) <| .cons (ab s39 16 1 32 21) <| .cons (ab s18 16 1 64 53) <|
    .cons (ab s17 16 1 64 53) <| .cons (ab s1 32 1 64 53) <| .cons (ab s0 32 1 64 53) <| .nil
  · decide
lemma pZ:ag 16 1 64 52:=by
  apply ah (ms:=u 16 ++ [.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 1 64 52) <| .cons (ab s15 16 1 64 52) <| .cons (ab s14 16 1 64 52) <| .cons (ab s13 16 1 64 52) <|
    .cons (ab s12 16 1 64 52) <| .cons (ab s11 16 1 64 52) <| .cons (ab s10 16 1 64 52) <| .cons (ab s9 16 1 64 52) <|
    .cons (ab s8 16 1 64 52) <| .cons (ab s7 16 1 64 52) <| .cons (ab s6 16 1 64 52) <| .cons (ab s5 16 1 64 52) <|
    .cons (ab s66 2 1 8 4) <| .cons (ab s65 2 1 8 4) <| .cons (ab s92 1 0 2 0) <| .cons s94 <|
    .cons ae <| .cons s93 <| .cons (ab s82 2 1 2 0) <| .cons (ab s62 4 1 16 4) <|
    .cons (ab s61 4 1 16 4) <| .cons (ab s60 4 1 16 4) <| .cons (ab s59 4 1 16 4) <| .cons (ab s63 2 1 16 4) <|
    .cons (ab s64 2 1 8 4) <| .cons (ab s4 16 1 64 52) <| .cons (ab s3 16 1 64 52) <| .cons (ab s2 16 1 64 52) <|
    .cons (ab s40 8 1 32 20) <| .cons (ab s58 4 1 16 4) <| .cons (ab s39 8 1 32 20) <| .cons (ab s18 8 1 64 52) <|
    .cons (ab s17 8 1 64 52) <| .cons (ab s1 16 1 64 52) <| .cons (ab s0 16 1 64 52) <| .nil
  · decide
lemma pY:ag 32 2 128 106:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 2 128 106) <| .cons (ab s15 32 2 128 106) <| .cons (ab s14 32 2 128 106) <| .cons (ab s13 32 2 128 106) <|
    .cons (ab s12 32 2 128 106) <| .cons (ab s11 32 2 128 106) <| .cons (ab s10 32 2 128 106) <| .cons (ab s9 32 2 128 106) <|
    .cons (ab s8 32 2 128 106) <| .cons (ab s7 32 2 128 106) <| .cons (ab s6 32 2 128 106) <| .cons (ab s5 32 2 128 106) <|
    .cons (ab s66 4 2 16 10) <| .cons (ab s65 4 2 16 10) <| .cons (ab s92 2 0 4 2) <| .cons ae <|
    .cons ae <| .cons s95 <| .cons (ab s82 4 2 4 2) <| .cons (ab s62 8 2 32 10) <|
    .cons (ab s61 8 2 32 10) <| .cons (ab s60 8 2 32 10) <| .cons (ab s59 8 2 32 10) <| .cons (ab s63 4 2 32 10) <|
    .cons (ab s64 4 2 16 10) <| .cons (ab s4 32 2 128 106) <| .cons (ab s3 32 2 128 106) <| .cons (ab s2 32 2 128 106) <|
    .cons (ab s40 16 2 64 42) <| .cons (ab s58 8 2 32 10) <| .cons (ab s39 16 2 64 42) <| .cons (ab s18 16 2 128 106) <|
    .cons (ab s17 16 2 128 106) <| .cons (ab s1 32 2 128 106) <| .cons (ab s0 32 2 128 106) <| .nil
  · decide
lemma pX:ag 64 4 128 107:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 4 128 107) <| .cons (ab s15 64 4 128 107) <| .cons (ab s14 64 4 128 107) <| .cons (ab s13 64 4 128 107) <|
    .cons (ab s12 64 4 128 107) <| .cons (ab s11 64 4 128 107) <| .cons (ab s10 64 4 128 107) <| .cons (ab s9 64 4 128 107) <|
    .cons (ab s8 64 4 128 107) <| .cons (ab s7 64 4 128 107) <| .cons (ab s6 64 4 128 107) <| .cons (ab s5 64 4 128 107) <|
    .cons (ab s66 8 4 16 11) <| .cons (ab s65 8 4 16 11) <| .cons (ab s92 4 0 4 3) <| .cons ae <|
    .cons s96 <| .cons ae <| .cons (ab s82 8 4 4 3) <| .cons (ab s62 16 4 32 11) <|
    .cons (ab s61 16 4 32 11) <| .cons (ab s60 16 4 32 11) <| .cons (ab s59 16 4 32 11) <| .cons (ab s63 8 4 32 11) <|
    .cons (ab s64 8 4 16 11) <| .cons (ab s4 64 4 128 107) <| .cons (ab s3 64 4 128 107) <| .cons (ab s2 64 4 128 107) <|
    .cons (ab s40 32 4 64 43) <| .cons (ab s58 16 4 32 11) <| .cons (ab s39 32 4 64 43) <| .cons (ab s18 32 4 128 107) <|
    .cons (ab s17 32 4 128 107) <| .cons (ab s1 64 4 128 107) <| .cons (ab s0 64 4 128 107) <| .nil
  · decide
lemma pW:ag 64 5 128 107:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 5 128 107) <| .cons (ab s15 64 5 128 107) <| .cons (ab s14 64 5 128 107) <| .cons (ab s13 64 5 128 107) <|
    .cons (ab s12 64 5 128 107) <| .cons (ab s11 64 5 128 107) <| .cons (ab s10 64 5 128 107) <| .cons (ab s9 64 5 128 107) <|
    .cons (ab s8 64 5 128 107) <| .cons (ab s7 64 5 128 107) <| .cons (ab s6 64 5 128 107) <| .cons (ab s5 64 5 128 107) <|
    .cons (ab s66 8 5 16 11) <| .cons (ab s65 8 5 16 11) <| .cons (ab s92 4 1 4 3) <| .cons ae <|
    .cons ae <| .cons s97 <| .cons (ab s82 8 5 4 3) <| .cons (ab s62 16 5 32 11) <|
    .cons (ab s61 16 5 32 11) <| .cons (ab s60 16 5 32 11) <| .cons (ab s59 16 5 32 11) <| .cons (ab s63 8 5 32 11) <|
    .cons (ab s64 8 5 16 11) <| .cons (ab s4 64 5 128 107) <| .cons (ab s3 64 5 128 107) <| .cons (ab s2 64 5 128 107) <|
    .cons (ab s40 32 5 64 43) <| .cons (ab s58 16 5 32 11) <| .cons (ab s39 32 5 64 43) <| .cons (ab s18 32 5 128 107) <|
    .cons (ab s17 32 5 128 107) <| .cons (ab s1 64 5 128 107) <| .cons (ab s0 64 5 128 107) <| .nil
  · decide
lemma pV:ag 32 3 64 53:=by
  apply ah (ms:=u 16 ++ [.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 3 64 53) <| .cons (ab s15 32 3 64 53) <| .cons (ab s14 32 3 64 53) <| .cons (ab s13 32 3 64 53) <|
    .cons (ab s12 32 3 64 53) <| .cons (ab s11 32 3 64 53) <| .cons (ab s10 32 3 64 53) <| .cons (ab s9 32 3 64 53) <|
    .cons (ab s8 32 3 64 53) <| .cons (ab s7 32 3 64 53) <| .cons (ab s6 32 3 64 53) <| .cons (ab s5 32 3 64 53) <|
    .cons (ab s66 4 3 8 5) <| .cons (ab s65 4 3 8 5) <| .cons (ab s92 2 1 2 1) <| .cons s99 <|
    .cons ae <| .cons s98 <| .cons (ab s82 4 3 2 1) <| .cons (ab s62 8 3 16 5) <|
    .cons (ab s61 8 3 16 5) <| .cons (ab s60 8 3 16 5) <| .cons (ab s59 8 3 16 5) <| .cons (ab s63 4 3 16 5) <|
    .cons (ab s64 4 3 8 5) <| .cons (ab s4 32 3 64 53) <| .cons (ab s3 32 3 64 53) <| .cons (ab s2 32 3 64 53) <|
    .cons (ab s40 16 3 32 21) <| .cons (ab s58 8 3 16 5) <| .cons (ab s39 16 3 32 21) <| .cons (ab s18 16 3 64 53) <|
    .cons (ab s17 16 3 64 53) <| .cons (ab s1 32 3 64 53) <| .cons (ab s0 32 3 64 53) <| .nil
  · decide
lemma pU:ag 16 0 32 27:=by
  apply ah (ms:=u 14 ++ [.both,.down,.down,.down,.both] ++ u 5 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 0 32 27) <| .cons (ab s15 16 0 32 27) <| .cons (ab s14 16 0 32 27) <| .cons (ab s13 16 0 32 27) <|
    .cons (ab s12 16 0 32 27) <| .cons (ab s11 16 0 32 27) <| .cons (ab s10 16 0 32 27) <| .cons (ab s9 16 0 32 27) <|
    .cons (ab s8 16 0 32 27) <| .cons (ab s7 16 0 32 27) <| .cons (ab s6 16 0 32 27) <| .cons (ab s5 16 0 32 27) <|
    .cons (ab s66 2 0 4 3) <| .cons (ab s65 2 0 4 3) <| .cons ae <| .cons wX <|
    .cons wY <| .cons wZ <| .cons ae <| .cons (ab s62 4 0 8 3) <|
    .cons (ab s61 4 0 8 3) <| .cons (ab s60 4 0 8 3) <| .cons (ab s59 4 0 8 3) <| .cons (ab s63 2 0 8 3) <|
    .cons (ab s64 2 0 4 3) <| .cons (ab s4 16 0 32 27) <| .cons (ab s3 16 0 32 27) <| .cons (ab s2 16 0 32 27) <|
    .cons (ab s40 8 0 16 11) <| .cons (ab s58 4 0 8 3) <| .cons (ab s39 8 0 16 11) <| .cons (ab s18 8 0 32 27) <|
    .cons (ab s17 8 0 32 27) <| .cons (ab s1 16 0 32 27) <| .cons (ab s0 16 0 32 27) <| .nil
  · decide
lemma pT:ag 32 2 64 54:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 2 64 54) <| .cons (ab s15 32 2 64 54) <| .cons (ab s14 32 2 64 54) <| .cons (ab s13 32 2 64 54) <|
    .cons (ab s12 32 2 64 54) <| .cons (ab s11 32 2 64 54) <| .cons (ab s10 32 2 64 54) <| .cons (ab s9 32 2 64 54) <|
    .cons (ab s8 32 2 64 54) <| .cons (ab s7 32 2 64 54) <| .cons (ab s6 32 2 64 54) <| .cons (ab s5 32 2 64 54) <|
    .cons (ab s66 4 2 8 6) <| .cons (ab s65 4 2 8 6) <| .cons (ab oh 2 0 1 0) <| .cons ae <|
    .cons wW <| .cons ae <| .cons (ab mA 2 0 2 0) <| .cons (ab s62 8 2 16 6) <|
    .cons (ab s61 8 2 16 6) <| .cons (ab s60 8 2 16 6) <| .cons (ab s59 8 2 16 6) <| .cons (ab s63 4 2 16 6) <|
    .cons (ab s64 4 2 8 6) <| .cons (ab s4 32 2 64 54) <| .cons (ab s3 32 2 64 54) <| .cons (ab s2 32 2 64 54) <|
    .cons (ab s40 16 2 32 22) <| .cons (ab s58 8 2 16 6) <| .cons (ab s39 16 2 32 22) <| .cons (ab s18 16 2 64 54) <|
    .cons (ab s17 16 2 64 54) <| .cons (ab s1 32 2 64 54) <| .cons (ab s0 32 2 64 54) <| .nil
  · decide
lemma pS:ag 32 3 128 108:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 3 128 108) <| .cons (ab s15 32 3 128 108) <| .cons (ab s14 32 3 128 108) <| .cons (ab s13 32 3 128 108) <|
    .cons (ab s12 32 3 128 108) <| .cons (ab s11 32 3 128 108) <| .cons (ab s10 32 3 128 108) <| .cons (ab s9 32 3 128 108) <|
    .cons (ab s8 32 3 128 108) <| .cons (ab s7 32 3 128 108) <| .cons (ab s6 32 3 128 108) <| .cons (ab s5 32 3 128 108) <|
    .cons (ab s66 4 3 16 12) <| .cons (ab s65 4 3 16 12) <| .cons (ab oh 2 1 2 0) <| .cons ae <|
    .cons ae <| .cons wV <| .cons (ab mA 2 1 4 0) <| .cons (ab s62 8 3 32 12) <|
    .cons (ab s61 8 3 32 12) <| .cons (ab s60 8 3 32 12) <| .cons (ab s59 8 3 32 12) <| .cons (ab s63 4 3 32 12) <|
    .cons (ab s64 4 3 16 12) <| .cons (ab s4 32 3 128 108) <| .cons (ab s3 32 3 128 108) <| .cons (ab s2 32 3 128 108) <|
    .cons (ab s40 16 3 64 44) <| .cons (ab s58 8 3 32 12) <| .cons (ab s39 16 3 64 44) <| .cons (ab s18 16 3 128 108) <|
    .cons (ab s17 16 3 128 108) <| .cons (ab s1 32 3 128 108) <| .cons (ab s0 32 3 128 108) <| .nil
  · decide
lemma pR:ag 64 6 128 109:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 6 128 109) <| .cons (ab s15 64 6 128 109) <| .cons (ab s14 64 6 128 109) <| .cons (ab s13 64 6 128 109) <|
    .cons (ab s12 64 6 128 109) <| .cons (ab s11 64 6 128 109) <| .cons (ab s10 64 6 128 109) <| .cons (ab s9 64 6 128 109) <|
    .cons (ab s8 64 6 128 109) <| .cons (ab s7 64 6 128 109) <| .cons (ab s6 64 6 128 109) <| .cons (ab s5 64 6 128 109) <|
    .cons (ab s66 8 6 16 13) <| .cons (ab s65 8 6 16 13) <| .cons (ab oh 4 2 2 1) <| .cons ae <|
    .cons wU <| .cons ae <| .cons (ab mA 4 2 4 1) <| .cons (ab s62 16 6 32 13) <|
    .cons (ab s61 16 6 32 13) <| .cons (ab s60 16 6 32 13) <| .cons (ab s59 16 6 32 13) <| .cons (ab s63 8 6 32 13) <|
    .cons (ab s64 8 6 16 13) <| .cons (ab s4 64 6 128 109) <| .cons (ab s3 64 6 128 109) <| .cons (ab s2 64 6 128 109) <|
    .cons (ab s40 32 6 64 45) <| .cons (ab s58 16 6 32 13) <| .cons (ab s39 32 6 64 45) <| .cons (ab s18 32 6 128 109) <|
    .cons (ab s17 32 6 128 109) <| .cons (ab s1 64 6 128 109) <| .cons (ab s0 64 6 128 109) <| .nil
  · decide
lemma pQ:ag 64 7 128 109:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 7 128 109) <| .cons (ab s15 64 7 128 109) <| .cons (ab s14 64 7 128 109) <| .cons (ab s13 64 7 128 109) <|
    .cons (ab s12 64 7 128 109) <| .cons (ab s11 64 7 128 109) <| .cons (ab s10 64 7 128 109) <| .cons (ab s9 64 7 128 109) <|
    .cons (ab s8 64 7 128 109) <| .cons (ab s7 64 7 128 109) <| .cons (ab s6 64 7 128 109) <| .cons (ab s5 64 7 128 109) <|
    .cons (ab s66 8 7 16 13) <| .cons (ab s65 8 7 16 13) <| .cons (ab oh 4 3 2 1) <| .cons ae <|
    .cons ae <| .cons wT <| .cons (ab mA 4 3 4 1) <| .cons (ab s62 16 7 32 13) <|
    .cons (ab s61 16 7 32 13) <| .cons (ab s60 16 7 32 13) <| .cons (ab s59 16 7 32 13) <| .cons (ab s63 8 7 32 13) <|
    .cons (ab s64 8 7 16 13) <| .cons (ab s4 64 7 128 109) <| .cons (ab s3 64 7 128 109) <| .cons (ab s2 64 7 128 109) <|
    .cons (ab s40 32 7 64 45) <| .cons (ab s58 16 7 32 13) <| .cons (ab s39 32 7 64 45) <| .cons (ab s18 32 7 128 109) <|
    .cons (ab s17 32 7 128 109) <| .cons (ab s1 64 7 128 109) <| .cons (ab s0 64 7 128 109) <| .nil
  · decide
lemma pP:ag 32 2 64 55:=by
  apply ah (ms:=u 14 ++ [.both,.down,.down,.down] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 2 64 55) <| .cons (ab s15 32 2 64 55) <| .cons (ab s14 32 2 64 55) <| .cons (ab s13 32 2 64 55) <|
    .cons (ab s12 32 2 64 55) <| .cons (ab s11 32 2 64 55) <| .cons (ab s10 32 2 64 55) <| .cons (ab s9 32 2 64 55) <|
    .cons (ab s8 32 2 64 55) <| .cons (ab s7 32 2 64 55) <| .cons (ab s6 32 2 64 55) <| .cons (ab s5 32 2 64 55) <|
    .cons (ab s66 4 2 8 7) <| .cons (ab s65 4 2 8 7) <| .cons ae <| .cons wR <|
    .cons (ab sQ 2 0 1 0) <| .cons wS <| .cons (ab mA 2 0 2 1) <| .cons (ab s62 8 2 16 7) <|
    .cons (ab s61 8 2 16 7) <| .cons (ab s60 8 2 16 7) <| .cons (ab s59 8 2 16 7) <| .cons (ab s63 4 2 16 7) <|
    .cons (ab s64 4 2 8 7) <| .cons (ab s4 32 2 64 55) <| .cons (ab s3 32 2 64 55) <| .cons (ab s2 32 2 64 55) <|
    .cons (ab s40 16 2 32 23) <| .cons (ab s58 8 2 16 7) <| .cons (ab s39 16 2 32 23) <| .cons (ab s18 16 2 64 55) <|
    .cons (ab s17 16 2 64 55) <| .cons (ab s1 32 2 64 55) <| .cons (ab s0 32 2 64 55) <| .nil
  · decide
lemma pO:ag 32 3 64 55:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 3 64 55) <| .cons (ab s15 32 3 64 55) <| .cons (ab s14 32 3 64 55) <| .cons (ab s13 32 3 64 55) <|
    .cons (ab s12 32 3 64 55) <| .cons (ab s11 32 3 64 55) <| .cons (ab s10 32 3 64 55) <| .cons (ab s9 32 3 64 55) <|
    .cons (ab s8 32 3 64 55) <| .cons (ab s7 32 3 64 55) <| .cons (ab s6 32 3 64 55) <| .cons (ab s5 32 3 64 55) <|
    .cons (ab s66 4 3 8 7) <| .cons (ab s65 4 3 8 7) <| .cons wQ <| .cons ae <|
    .cons (ab sQ 2 1 1 0) <| .cons ae <| .cons (ab mA 2 1 2 1) <| .cons (ab s62 8 3 16 7) <|
    .cons (ab s61 8 3 16 7) <| .cons (ab s60 8 3 16 7) <| .cons (ab s59 8 3 16 7) <| .cons (ab s63 4 3 16 7) <|
    .cons (ab s64 4 3 8 7) <| .cons (ab s4 32 3 64 55) <| .cons (ab s3 32 3 64 55) <| .cons (ab s2 32 3 64 55) <|
    .cons (ab s40 16 3 32 23) <| .cons (ab s58 8 3 16 7) <| .cons (ab s39 16 3 32 23) <| .cons (ab s18 16 3 64 55) <|
    .cons (ab s17 16 3 64 55) <| .cons (ab s1 32 3 64 55) <| .cons (ab s0 32 3 64 55) <| .nil
  · decide
lemma pN:ag 16 0 16 14:=by
  apply ah (ms:=u 13 ++ [.both] ++ d 4 ++ [.both] ++ u 5 ++ [.both] ++ d 4 ++ u 6)
  · exact .cons (ab s16 16 0 16 14) <| .cons (ab s15 16 0 16 14) <| .cons (ab s14 16 0 16 14) <| .cons (ab s13 16 0 16 14) <|
    .cons (ab s12 16 0 16 14) <| .cons (ab s11 16 0 16 14) <| .cons (ab s10 16 0 16 14) <| .cons (ab s9 16 0 16 14) <|
    .cons (ab s8 16 0 16 14) <| .cons (ab s7 16 0 16 14) <| .cons (ab s6 16 0 16 14) <| .cons (ab s5 16 0 16 14) <|
    .cons (ab rs 2 0 1 0) <| .cons ae <| .cons wP <| .cons (ab mY 2 0 2 0) <|
    .cons (ab mZ 2 0 2 0) <| .cons (ab na 2 0 2 0) <| .cons ae <| .cons (ab s62 4 0 4 2) <|
    .cons (ab s61 4 0 4 2) <| .cons (ab s60 4 0 4 2) <| .cons (ab s59 4 0 4 2) <| .cons (ab s63 2 0 4 2) <|
    .cons ae <| .cons (ab s4 16 0 16 14) <| .cons (ab s3 16 0 16 14) <| .cons (ab s2 16 0 16 14) <|
    .cons (ab s40 8 0 8 6) <| .cons (ab s58 4 0 4 2) <| .cons (ab s39 8 0 8 6) <| .cons (ab s18 8 0 16 14) <|
    .cons (ab s17 8 0 16 14) <| .cons (ab s1 16 0 16 14) <| .cons (ab s0 16 0 16 14) <| .nil
  · decide
lemma pM:ag 16 1 32 28:=by
  apply ah (ms:=u 14 ++ [.both,.down,.down,.down,.both] ++ u 5 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 1 32 28) <| .cons (ab s15 16 1 32 28) <| .cons (ab s14 16 1 32 28) <| .cons (ab s13 16 1 32 28) <|
    .cons (ab s12 16 1 32 28) <| .cons (ab s11 16 1 32 28) <| .cons (ab s10 16 1 32 28) <| .cons (ab s9 16 1 32 28) <|
    .cons (ab s8 16 1 32 28) <| .cons (ab s7 16 1 32 28) <| .cons (ab s6 16 1 32 28) <| .cons (ab s5 16 1 32 28) <|
    .cons (ab rs 2 1 2 0) <| .cons wO <| .cons ae <| .cons (ab mY 2 1 4 0) <|
    .cons (ab mZ 2 1 4 0) <| .cons (ab na 2 1 4 0) <| .cons ae <| .cons (ab s62 4 1 8 4) <|
    .cons (ab s61 4 1 8 4) <| .cons (ab s60 4 1 8 4) <| .cons (ab s59 4 1 8 4) <| .cons (ab s63 2 1 8 4) <|
    .cons (ab sP 1 0 2 0) <| .cons (ab s4 16 1 32 28) <| .cons (ab s3 16 1 32 28) <| .cons (ab s2 16 1 32 28) <|
    .cons (ab s40 8 1 16 12) <| .cons (ab s58 4 1 8 4) <| .cons (ab s39 8 1 16 12) <| .cons (ab s18 8 1 32 28) <|
    .cons (ab s17 8 1 32 28) <| .cons (ab s1 16 1 32 28) <| .cons (ab s0 16 1 32 28) <| .nil
  · decide
lemma pL:ag 16 1 32 29:=by
  apply ah (ms:=u 13 ++ [.both] ++ d 4 ++ [.both] ++ u 5 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 1 32 29) <| .cons (ab s15 16 1 32 29) <| .cons (ab s14 16 1 32 29) <| .cons (ab s13 16 1 32 29) <|
    .cons (ab s12 16 1 32 29) <| .cons (ab s11 16 1 32 29) <| .cons (ab s10 16 1 32 29) <| .cons (ab s9 16 1 32 29) <|
    .cons (ab s8 16 1 32 29) <| .cons (ab s7 16 1 32 29) <| .cons (ab s6 16 1 32 29) <| .cons (ab s5 16 1 32 29) <|
    .cons (ab rs 2 1 2 1) <| .cons ae <| .cons wN <| .cons (ab mY 2 1 4 1) <|
    .cons (ab mZ 2 1 4 1) <| .cons (ab na 2 1 4 1) <| .cons ae <| .cons (ab s62 4 1 8 5) <|
    .cons (ab s61 4 1 8 5) <| .cons (ab s60 4 1 8 5) <| .cons (ab s59 4 1 8 5) <| .cons (ab s63 2 1 8 5) <|
    .cons (ab sP 1 0 2 1) <| .cons (ab s4 16 1 32 29) <| .cons (ab s3 16 1 32 29) <| .cons (ab s2 16 1 32 29) <|
    .cons (ab s40 8 1 16 13) <| .cons (ab s58 4 1 8 5) <| .cons (ab s39 8 1 16 13) <| .cons (ab s18 8 1 32 29) <|
    .cons (ab s17 8 1 32 29) <| .cons (ab s1 16 1 32 29) <| .cons (ab s0 16 1 32 29) <| .nil
  · decide
lemma pK:ag 8 0 32 30:=by
  apply ah (ms:=u 13 ++ [.both] ++ d 5 ++ u 5 ++ [.both] ++ d 4 ++ u 6)
  · exact .cons (ab s16 8 0 32 30) <| .cons (ab s15 8 0 32 30) <| .cons (ab s14 8 0 32 30) <| .cons (ab s13 8 0 32 30) <|
    .cons (ab s12 8 0 32 30) <| .cons (ab s11 8 0 32 30) <| .cons (ab s10 8 0 32 30) <| .cons (ab s9 8 0 32 30) <|
    .cons (ab s8 8 0 32 30) <| .cons (ab s7 8 0 32 30) <| .cons (ab s6 8 0 32 30) <| .cons (ab s5 8 0 32 30) <|
    .cons wM <| .cons ae <| .cons (ab sN 1 0 2 0) <| .cons (ab mY 1 0 4 2) <|
    .cons (ab mZ 1 0 4 2) <| .cons (ab na 1 0 4 2) <| .cons (ab sO 1 0 2 0) <| .cons (ab s62 2 0 8 6) <|
    .cons (ab s61 2 0 8 6) <| .cons (ab s60 2 0 8 6) <| .cons (ab s59 2 0 8 6) <| .cons (ab s63 1 0 8 6) <|
    .cons ae <| .cons (ab s4 8 0 32 30) <| .cons (ab s3 8 0 32 30) <| .cons (ab s2 8 0 32 30) <|
    .cons (ab s40 4 0 16 14) <| .cons (ab s58 2 0 8 6) <| .cons (ab s39 4 0 16 14) <| .cons (ab s18 4 0 32 30) <|
    .cons (ab s17 4 0 32 30) <| .cons (ab s1 8 0 32 30) <| .cons (ab s0 8 0 32 30) <| .nil
  · decide
lemma pJ:ag 8 0 32 31:=by
  apply ah (ms:=u 12 ++ [.both] ++ d 6 ++ u 5 ++ [.both] ++ d 4 ++ u 6)
  · exact .cons (ab s16 8 0 32 31) <| .cons (ab s15 8 0 32 31) <| .cons (ab s14 8 0 32 31) <| .cons (ab s13 8 0 32 31) <|
    .cons (ab s12 8 0 32 31) <| .cons (ab s11 8 0 32 31) <| .cons (ab s10 8 0 32 31) <| .cons (ab s9 8 0 32 31) <|
    .cons (ab s8 8 0 32 31) <| .cons (ab s7 8 0 32 31) <| .cons (ab s6 8 0 32 31) <| .cons (ab s5 8 0 32 31) <|
    .cons ae <| .cons wL <| .cons (ab sN 1 0 2 1) <| .cons (ab mY 1 0 4 3) <|
    .cons (ab mZ 1 0 4 3) <| .cons (ab na 1 0 4 3) <| .cons (ab sO 1 0 2 1) <| .cons (ab s62 2 0 8 7) <|
    .cons (ab s61 2 0 8 7) <| .cons (ab s60 2 0 8 7) <| .cons (ab s59 2 0 8 7) <| .cons (ab s63 1 0 8 7) <|
    .cons ae <| .cons (ab s4 8 0 32 31) <| .cons (ab s3 8 0 32 31) <| .cons (ab s2 8 0 32 31) <|
    .cons (ab s40 4 0 16 15) <| .cons (ab s58 2 0 8 7) <| .cons (ab s39 4 0 16 15) <| .cons (ab s18 4 0 32 31) <|
    .cons (ab s17 4 0 32 31) <| .cons (ab s1 8 0 32 31) <| .cons (ab s0 8 0 32 31) <| .nil
  · decide
lemma pI:ag 16 2 16 12:=by
  apply ah (ms:=u 24 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 2 16 12) <| .cons (ab s15 16 2 16 12) <| .cons (ab s14 16 2 16 12) <| .cons (ab s13 16 2 16 12) <|
    .cons (ab s12 16 2 16 12) <| .cons (ab s11 16 2 16 12) <| .cons (ab s10 16 2 16 12) <| .cons (ab s9 16 2 16 12) <|
    .cons (ab s8 16 2 16 12) <| .cons (ab s7 16 2 16 12) <| .cons (ab s6 16 2 16 12) <| .cons (ab s5 16 2 16 12) <|
    .cons (ab dy 2 0 4 0) <| .cons (ab lv 2 0 2 0) <| .cons (ab lw 2 0 2 0) <| .cons wI <|
    .cons wJ <| .cons wK <| .cons (ab lx 2 0 2 0) <| .cons (ab s62 4 2 4 0) <|
    .cons (ab s61 4 2 4 0) <| .cons (ab s60 4 2 4 0) <| .cons (ab s59 4 2 4 0) <| .cons (ab lT 1 0 2 0) <|
    .cons (ab dz 2 0 4 0) <| .cons (ab s4 16 2 16 12) <| .cons (ab s3 16 2 16 12) <| .cons (ab s2 16 2 16 12) <|
    .cons (ab s40 8 2 8 4) <| .cons (ab s58 4 2 4 0) <| .cons (ab s39 8 2 8 4) <| .cons (ab s18 8 2 16 12) <|
    .cons (ab s17 8 2 16 12) <| .cons (ab s1 16 2 16 12) <| .cons (ab s0 16 2 16 12) <| .nil
  · decide
lemma pH:ag 16 2 32 26:=by
  apply ah (ms:=u 24 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 2 32 26) <| .cons (ab s15 16 2 32 26) <| .cons (ab s14 16 2 32 26) <| .cons (ab s13 16 2 32 26) <|
    .cons (ab s12 16 2 32 26) <| .cons (ab s11 16 2 32 26) <| .cons (ab s10 16 2 32 26) <| .cons (ab s9 16 2 32 26) <|
    .cons (ab s8 16 2 32 26) <| .cons (ab s7 16 2 32 26) <| .cons (ab s6 16 2 32 26) <| .cons (ab s5 16 2 32 26) <|
    .cons (ab dy 2 0 8 2) <| .cons (ab lv 2 0 4 2) <| .cons (ab lw 2 0 4 2) <| .cons wF <|
    .cons wG <| .cons wH <| .cons (ab lx 2 0 4 2) <| .cons (ab s62 4 2 8 2) <|
    .cons (ab s61 4 2 8 2) <| .cons (ab s60 4 2 8 2) <| .cons (ab s59 4 2 8 2) <| .cons (ab lT 1 0 4 2) <|
    .cons (ab dz 2 0 8 2) <| .cons (ab s4 16 2 32 26) <| .cons (ab s3 16 2 32 26) <| .cons (ab s2 16 2 32 26) <|
    .cons (ab s40 8 2 16 10) <| .cons (ab s58 4 2 8 2) <| .cons (ab s39 8 2 16 10) <| .cons (ab s18 8 2 32 26) <|
    .cons (ab s17 8 2 32 26) <| .cons (ab s1 16 2 32 26) <| .cons (ab s0 16 2 32 26) <| .nil
  · decide
lemma pG:ag 16 2 64 54:=by
  apply ah (ms:=u 16 ++ [.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 2 64 54) <| .cons (ab s15 16 2 64 54) <| .cons (ab s14 16 2 64 54) <| .cons (ab s13 16 2 64 54) <|
    .cons (ab s12 16 2 64 54) <| .cons (ab s11 16 2 64 54) <| .cons (ab s10 16 2 64 54) <| .cons (ab s9 16 2 64 54) <|
    .cons (ab s8 16 2 64 54) <| .cons (ab s7 16 2 64 54) <| .cons (ab s6 16 2 64 54) <| .cons (ab s5 16 2 64 54) <|
    .cons (ab dy 2 0 16 6) <| .cons (ab lv 2 0 8 6) <| .cons (ab lw 2 0 8 6) <| .cons wD <|
    .cons ae <| .cons wE <| .cons (ab lx 2 0 8 6) <| .cons (ab s62 4 2 16 6) <|
    .cons (ab s61 4 2 16 6) <| .cons (ab s60 4 2 16 6) <| .cons (ab s59 4 2 16 6) <| .cons (ab lT 1 0 8 6) <|
    .cons (ab dz 2 0 16 6) <| .cons (ab s4 16 2 64 54) <| .cons (ab s3 16 2 64 54) <| .cons (ab s2 16 2 64 54) <|
    .cons (ab s40 8 2 32 22) <| .cons (ab s58 4 2 16 6) <| .cons (ab s39 8 2 32 22) <| .cons (ab s18 8 2 64 54) <|
    .cons (ab s17 8 2 64 54) <| .cons (ab s1 16 2 64 54) <| .cons (ab s0 16 2 64 54) <| .nil
  · decide
lemma pF:ag 32 4 128 110:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 4 128 110) <| .cons (ab s15 32 4 128 110) <| .cons (ab s14 32 4 128 110) <| .cons (ab s13 32 4 128 110) <|
    .cons (ab s12 32 4 128 110) <| .cons (ab s11 32 4 128 110) <| .cons (ab s10 32 4 128 110) <| .cons (ab s9 32 4 128 110) <|
    .cons (ab s8 32 4 128 110) <| .cons (ab s7 32 4 128 110) <| .cons (ab s6 32 4 128 110) <| .cons (ab s5 32 4 128 110) <|
    .cons (ab dy 4 0 32 14) <| .cons (ab lv 4 0 16 14) <| .cons (ab lw 4 0 16 14) <| .cons ae <|
    .cons ae <| .cons wC <| .cons (ab lx 4 0 16 14) <| .cons (ab s62 8 4 32 14) <|
    .cons (ab s61 8 4 32 14) <| .cons (ab s60 8 4 32 14) <| .cons (ab s59 8 4 32 14) <| .cons (ab lT 2 0 16 14) <|
    .cons (ab dz 4 0 32 14) <| .cons (ab s4 32 4 128 110) <| .cons (ab s3 32 4 128 110) <| .cons (ab s2 32 4 128 110) <|
    .cons (ab s40 16 4 64 46) <| .cons (ab s58 8 4 32 14) <| .cons (ab s39 16 4 64 46) <| .cons (ab s18 16 4 128 110) <|
    .cons (ab s17 16 4 128 110) <| .cons (ab s1 32 4 128 110) <| .cons (ab s0 32 4 128 110) <| .nil
  · decide
lemma pE:ag 64 8 128 111:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 8 128 111) <| .cons (ab s15 64 8 128 111) <| .cons (ab s14 64 8 128 111) <| .cons (ab s13 64 8 128 111) <|
    .cons (ab s12 64 8 128 111) <| .cons (ab s11 64 8 128 111) <| .cons (ab s10 64 8 128 111) <| .cons (ab s9 64 8 128 111) <|
    .cons (ab s8 64 8 128 111) <| .cons (ab s7 64 8 128 111) <| .cons (ab s6 64 8 128 111) <| .cons (ab s5 64 8 128 111) <|
    .cons (ab dy 8 0 32 15) <| .cons (ab lv 8 0 16 15) <| .cons (ab lw 8 0 16 15) <| .cons ae <|
    .cons wB <| .cons ae <| .cons (ab lx 8 0 16 15) <| .cons (ab s62 16 8 32 15) <|
    .cons (ab s61 16 8 32 15) <| .cons (ab s60 16 8 32 15) <| .cons (ab s59 16 8 32 15) <| .cons (ab lT 4 0 16 15) <|
    .cons (ab dz 8 0 32 15) <| .cons (ab s4 64 8 128 111) <| .cons (ab s3 64 8 128 111) <| .cons (ab s2 64 8 128 111) <|
    .cons (ab s40 32 8 64 47) <| .cons (ab s58 16 8 32 15) <| .cons (ab s39 32 8 64 47) <| .cons (ab s18 32 8 128 111) <|
    .cons (ab s17 32 8 128 111) <| .cons (ab s1 64 8 128 111) <| .cons (ab s0 64 8 128 111) <| .nil
  · decide
lemma pD:ag 64 9 128 111:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 9 128 111) <| .cons (ab s15 64 9 128 111) <| .cons (ab s14 64 9 128 111) <| .cons (ab s13 64 9 128 111) <|
    .cons (ab s12 64 9 128 111) <| .cons (ab s11 64 9 128 111) <| .cons (ab s10 64 9 128 111) <| .cons (ab s9 64 9 128 111) <|
    .cons (ab s8 64 9 128 111) <| .cons (ab s7 64 9 128 111) <| .cons (ab s6 64 9 128 111) <| .cons (ab s5 64 9 128 111) <|
    .cons (ab dy 8 1 32 15) <| .cons (ab lv 8 1 16 15) <| .cons (ab lw 8 1 16 15) <| .cons ae <|
    .cons ae <| .cons wA <| .cons (ab lx 8 1 16 15) <| .cons (ab s62 16 9 32 15) <|
    .cons (ab s61 16 9 32 15) <| .cons (ab s60 16 9 32 15) <| .cons (ab s59 16 9 32 15) <| .cons (ab lT 4 1 16 15) <|
    .cons (ab dz 8 1 32 15) <| .cons (ab s4 64 9 128 111) <| .cons (ab s3 64 9 128 111) <| .cons (ab s2 64 9 128 111) <|
    .cons (ab s40 32 9 64 47) <| .cons (ab s58 16 9 32 15) <| .cons (ab s39 32 9 64 47) <| .cons (ab s18 32 9 128 111) <|
    .cons (ab s17 32 9 128 111) <| .cons (ab s1 64 9 128 111) <| .cons (ab s0 64 9 128 111) <| .nil
  · decide
lemma pC:ag 32 5 64 55:=by
  apply ah (ms:=u 16 ++ [.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 5 64 55) <| .cons (ab s15 32 5 64 55) <| .cons (ab s14 32 5 64 55) <| .cons (ab s13 32 5 64 55) <|
    .cons (ab s12 32 5 64 55) <| .cons (ab s11 32 5 64 55) <| .cons (ab s10 32 5 64 55) <| .cons (ab s9 32 5 64 55) <|
    .cons (ab s8 32 5 64 55) <| .cons (ab s7 32 5 64 55) <| .cons (ab s6 32 5 64 55) <| .cons (ab s5 32 5 64 55) <|
    .cons (ab dy 4 1 16 7) <| .cons (ab lv 4 1 8 7) <| .cons (ab lw 4 1 8 7) <| .cons wy <|
    .cons ae <| .cons wz <| .cons (ab lx 4 1 8 7) <| .cons (ab s62 8 5 16 7) <|
    .cons (ab s61 8 5 16 7) <| .cons (ab s60 8 5 16 7) <| .cons (ab s59 8 5 16 7) <| .cons (ab lT 2 1 8 7) <|
    .cons (ab dz 4 1 16 7) <| .cons (ab s4 32 5 64 55) <| .cons (ab s3 32 5 64 55) <| .cons (ab s2 32 5 64 55) <|
    .cons (ab s40 16 5 32 23) <| .cons (ab s58 8 5 16 7) <| .cons (ab s39 16 5 32 23) <| .cons (ab s18 16 5 64 55) <|
    .cons (ab s17 16 5 64 55) <| .cons (ab s1 32 5 64 55) <| .cons (ab s0 32 5 64 55) <| .nil
  · decide
lemma pB:ag 16 3 8 6:=by
  apply ah (ms:=u 23 ++ [.both] ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 3 8 6) <| .cons (ab s15 16 3 8 6) <| .cons (ab s14 16 3 8 6) <| .cons (ab s13 16 3 8 6) <|
    .cons (ab s12 16 3 8 6) <| .cons (ab s11 16 3 8 6) <| .cons (ab s10 16 3 8 6) <| .cons (ab s9 16 3 8 6) <|
    .cons (ab s8 16 3 8 6) <| .cons (ab s7 16 3 8 6) <| .cons (ab s6 16 3 8 6) <| .cons (ab s5 16 3 8 6) <|
    .cons (ab dy 2 1 2 0) <| .cons (ab lv 2 1 1 0) <| .cons (ab lw 2 1 1 0) <| .cons wv <|
    .cons ww <| .cons wx <| .cons (ab lx 2 1 1 0) <| .cons (ab s62 4 3 2 0) <|
    .cons (ab s61 4 3 2 0) <| .cons (ab s60 4 3 2 0) <| .cons (ab s59 4 3 2 0) <| .cons ae <|
    .cons (ab dz 2 1 2 0) <| .cons (ab s4 16 3 8 6) <| .cons (ab s3 16 3 8 6) <| .cons (ab s2 16 3 8 6) <|
    .cons (ab s40 8 3 4 2) <| .cons (ab s58 4 3 2 0) <| .cons (ab s39 8 3 4 2) <| .cons (ab s18 8 3 8 6) <|
    .cons (ab s17 8 3 8 6) <| .cons (ab s1 16 3 8 6) <| .cons (ab s0 16 3 8 6) <| .nil
  · decide
lemma pA:ag 32 4 64 56:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 4 64 56) <| .cons (ab s15 32 4 64 56) <| .cons (ab s14 32 4 64 56) <| .cons (ab s13 32 4 64 56) <|
    .cons (ab s12 32 4 64 56) <| .cons (ab s11 32 4 64 56) <| .cons (ab s10 32 4 64 56) <| .cons (ab s9 32 4 64 56) <|
    .cons (ab s8 32 4 64 56) <| .cons (ab s7 32 4 64 56) <| .cons (ab s6 32 4 64 56) <| .cons (ab s5 32 4 64 56) <|
    .cons (ab dy 4 0 16 8) <| .cons (ab gy 4 0 4 0) <| .cons (ab mX 2 0 1 0) <| .cons ae <|
    .cons wu <| .cons ae <| .cons (ab lS 2 0 2 0) <| .cons (ab s62 8 4 16 8) <|
    .cons (ab s61 8 4 16 8) <| .cons (ab s60 8 4 16 8) <| .cons (ab s59 8 4 16 8) <| .cons (ab lu 2 0 4 0) <|
    .cons (ab dz 4 0 16 8) <| .cons (ab s4 32 4 64 56) <| .cons (ab s3 32 4 64 56) <| .cons (ab s2 32 4 64 56) <|
    .cons (ab s40 16 4 32 24) <| .cons (ab s58 8 4 16 8) <| .cons (ab s39 16 4 32 24) <| .cons (ab s18 16 4 64 56) <|
    .cons (ab s17 16 4 64 56) <| .cons (ab s1 32 4 64 56) <| .cons (ab s0 32 4 64 56) <| .nil
  · decide
lemma pz:ag 32 5 128 112:=by
  apply ah (ms:=u 15 ++ [.both,.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 5 128 112) <| .cons (ab s15 32 5 128 112) <| .cons (ab s14 32 5 128 112) <| .cons (ab s13 32 5 128 112) <|
    .cons (ab s12 32 5 128 112) <| .cons (ab s11 32 5 128 112) <| .cons (ab s10 32 5 128 112) <| .cons (ab s9 32 5 128 112) <|
    .cons (ab s8 32 5 128 112) <| .cons (ab s7 32 5 128 112) <| .cons (ab s6 32 5 128 112) <| .cons (ab s5 32 5 128 112) <|
    .cons (ab dy 4 1 32 16) <| .cons (ab gy 4 1 8 0) <| .cons (ab mX 2 1 2 0) <| .cons ae <|
    .cons ae <| .cons wt <| .cons (ab lS 2 1 4 0) <| .cons (ab s62 8 5 32 16) <|
    .cons (ab s61 8 5 32 16) <| .cons (ab s60 8 5 32 16) <| .cons (ab s59 8 5 32 16) <| .cons (ab lu 2 1 8 0) <|
    .cons (ab dz 4 1 32 16) <| .cons (ab s4 32 5 128 112) <| .cons (ab s3 32 5 128 112) <| .cons (ab s2 32 5 128 112) <|
    .cons (ab s40 16 5 64 48) <| .cons (ab s58 8 5 32 16) <| .cons (ab s39 16 5 64 48) <| .cons (ab s18 16 5 128 112) <|
    .cons (ab s17 16 5 128 112) <| .cons (ab s1 32 5 128 112) <| .cons (ab s0 32 5 128 112) <| .nil
  · decide
lemma py:ag 64 10 128 113:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 10 128 113) <| .cons (ab s15 64 10 128 113) <| .cons (ab s14 64 10 128 113) <| .cons (ab s13 64 10 128 113) <|
    .cons (ab s12 64 10 128 113) <| .cons (ab s11 64 10 128 113) <| .cons (ab s10 64 10 128 113) <| .cons (ab s9 64 10 128 113) <|
    .cons (ab s8 64 10 128 113) <| .cons (ab s7 64 10 128 113) <| .cons (ab s6 64 10 128 113) <| .cons (ab s5 64 10 128 113) <|
    .cons (ab dy 8 2 32 17) <| .cons (ab gy 8 2 8 1) <| .cons (ab mX 4 2 2 1) <| .cons ae <|
    .cons ws <| .cons ae <| .cons (ab lS 4 2 4 1) <| .cons (ab s62 16 10 32 17) <|
    .cons (ab s61 16 10 32 17) <| .cons (ab s60 16 10 32 17) <| .cons (ab s59 16 10 32 17) <| .cons (ab lu 4 2 8 1) <|
    .cons (ab dz 8 2 32 17) <| .cons (ab s4 64 10 128 113) <| .cons (ab s3 64 10 128 113) <| .cons (ab s2 64 10 128 113) <|
    .cons (ab s40 32 10 64 49) <| .cons (ab s58 16 10 32 17) <| .cons (ab s39 32 10 64 49) <| .cons (ab s18 32 10 128 113) <|
    .cons (ab s17 32 10 128 113) <| .cons (ab s1 64 10 128 113) <| .cons (ab s0 64 10 128 113) <| .nil
  · decide
lemma px:ag 64 11 256 226:=by
  apply ah (ms:=u 16 ++ [.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 11 256 226) <| .cons (ab s15 64 11 256 226) <| .cons (ab s14 64 11 256 226) <| .cons (ab s13 64 11 256 226) <|
    .cons (ab s12 64 11 256 226) <| .cons (ab s11 64 11 256 226) <| .cons (ab s10 64 11 256 226) <| .cons (ab s9 64 11 256 226) <|
    .cons (ab s8 64 11 256 226) <| .cons (ab s7 64 11 256 226) <| .cons (ab s6 64 11 256 226) <| .cons (ab s5 64 11 256 226) <|
    .cons (ab dy 8 3 64 34) <| .cons (ab gy 8 3 16 2) <| .cons (ab mX 4 3 4 2) <| .cons wq <|
    .cons ae <| .cons wr <| .cons (ab lS 4 3 8 2) <| .cons (ab s62 16 11 64 34) <|
    .cons (ab s61 16 11 64 34) <| .cons (ab s60 16 11 64 34) <| .cons (ab s59 16 11 64 34) <| .cons (ab lu 4 3 16 2) <|
    .cons (ab dz 8 3 64 34) <| .cons (ab s4 64 11 256 226) <| .cons (ab s3 64 11 256 226) <| .cons (ab s2 64 11 256 226) <|
    .cons (ab s40 32 11 128 98) <| .cons (ab s58 16 11 64 34) <| .cons (ab s39 32 11 128 98) <| .cons (ab s18 32 11 256 226) <|
    .cons (ab s17 32 11 256 226) <| .cons (ab s1 64 11 256 226) <| .cons (ab s0 64 11 256 226) <| .nil
  · decide
lemma pw:ag 64 11 256 227:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 11 256 227) <| .cons (ab s15 64 11 256 227) <| .cons (ab s14 64 11 256 227) <| .cons (ab s13 64 11 256 227) <|
    .cons (ab s12 64 11 256 227) <| .cons (ab s11 64 11 256 227) <| .cons (ab s10 64 11 256 227) <| .cons (ab s9 64 11 256 227) <|
    .cons (ab s8 64 11 256 227) <| .cons (ab s7 64 11 256 227) <| .cons (ab s6 64 11 256 227) <| .cons (ab s5 64 11 256 227) <|
    .cons (ab dy 8 3 64 35) <| .cons (ab gy 8 3 16 3) <| .cons (ab mX 4 3 4 3) <| .cons ae <|
    .cons wp <| .cons ae <| .cons (ab lS 4 3 8 3) <| .cons (ab s62 16 11 64 35) <|
    .cons (ab s61 16 11 64 35) <| .cons (ab s60 16 11 64 35) <| .cons (ab s59 16 11 64 35) <| .cons (ab lu 4 3 16 3) <|
    .cons (ab dz 8 3 64 35) <| .cons (ab s4 64 11 256 227) <| .cons (ab s3 64 11 256 227) <| .cons (ab s2 64 11 256 227) <|
    .cons (ab s40 32 11 128 99) <| .cons (ab s58 16 11 64 35) <| .cons (ab s39 32 11 128 99) <| .cons (ab s18 32 11 256 227) <|
    .cons (ab s17 32 11 256 227) <| .cons (ab s1 64 11 256 227) <| .cons (ab s0 64 11 256 227) <| .nil
  · decide
lemma pv:ag 32 4 64 57:=by
  apply ah (ms:=u 14 ++ [.both,.down,.down,.down] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 4 64 57) <| .cons (ab s15 32 4 64 57) <| .cons (ab s14 32 4 64 57) <| .cons (ab s13 32 4 64 57) <|
    .cons (ab s12 32 4 64 57) <| .cons (ab s11 32 4 64 57) <| .cons (ab s10 32 4 64 57) <| .cons (ab s9 32 4 64 57) <|
    .cons (ab s8 32 4 64 57) <| .cons (ab s7 32 4 64 57) <| .cons (ab s6 32 4 64 57) <| .cons (ab s5 32 4 64 57) <|
    .cons (ab dy 4 0 16 9) <| .cons (ab gy 4 0 4 1) <| .cons ae <| .cons wn <|
    .cons (ab sM 2 0 1 0) <| .cons wo <| .cons (ab lS 2 0 2 1) <| .cons (ab s62 8 4 16 9) <|
    .cons (ab s61 8 4 16 9) <| .cons (ab s60 8 4 16 9) <| .cons (ab s59 8 4 16 9) <| .cons (ab lu 2 0 4 1) <|
    .cons (ab dz 4 0 16 9) <| .cons (ab s4 32 4 64 57) <| .cons (ab s3 32 4 64 57) <| .cons (ab s2 32 4 64 57) <|
    .cons (ab s40 16 4 32 25) <| .cons (ab s58 8 4 16 9) <| .cons (ab s39 16 4 32 25) <| .cons (ab s18 16 4 64 57) <|
    .cons (ab s17 16 4 64 57) <| .cons (ab s1 32 4 64 57) <| .cons (ab s0 32 4 64 57) <| .nil
  · decide
lemma pu:ag 32 5 64 57:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 5 64 57) <| .cons (ab s15 32 5 64 57) <| .cons (ab s14 32 5 64 57) <| .cons (ab s13 32 5 64 57) <|
    .cons (ab s12 32 5 64 57) <| .cons (ab s11 32 5 64 57) <| .cons (ab s10 32 5 64 57) <| .cons (ab s9 32 5 64 57) <|
    .cons (ab s8 32 5 64 57) <| .cons (ab s7 32 5 64 57) <| .cons (ab s6 32 5 64 57) <| .cons (ab s5 32 5 64 57) <|
    .cons (ab dy 4 1 16 9) <| .cons (ab gy 4 1 4 1) <| .cons wm <| .cons ae <|
    .cons (ab sM 2 1 1 0) <| .cons ae <| .cons (ab lS 2 1 2 1) <| .cons (ab s62 8 5 16 9) <|
    .cons (ab s61 8 5 16 9) <| .cons (ab s60 8 5 16 9) <| .cons (ab s59 8 5 16 9) <| .cons (ab lu 2 1 4 1) <|
    .cons (ab dz 4 1 16 9) <| .cons (ab s4 32 5 64 57) <| .cons (ab s3 32 5 64 57) <| .cons (ab s2 32 5 64 57) <|
    .cons (ab s40 16 5 32 25) <| .cons (ab s58 8 5 16 9) <| .cons (ab s39 16 5 32 25) <| .cons (ab s18 16 5 64 57) <|
    .cons (ab s17 16 5 64 57) <| .cons (ab s1 32 5 64 57) <| .cons (ab s0 32 5 64 57) <| .nil
  · decide
lemma pt:ag 16 2 32 29:=by
  apply ah (ms:=u 14 ++ [.both,.down,.down,.down,.both] ++ u 5 ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 2 32 29) <| .cons (ab s15 16 2 32 29) <| .cons (ab s14 16 2 32 29) <| .cons (ab s13 16 2 32 29) <|
    .cons (ab s12 16 2 32 29) <| .cons (ab s11 16 2 32 29) <| .cons (ab s10 16 2 32 29) <| .cons (ab s9 16 2 32 29) <|
    .cons (ab s8 16 2 32 29) <| .cons (ab s7 16 2 32 29) <| .cons (ab s6 16 2 32 29) <| .cons (ab s5 16 2 32 29) <|
    .cons (ab dy 2 0 8 5) <| .cons (ab gy 2 0 2 1) <| .cons ae <| .cons wj <|
    .cons wk <| .cons wl <| .cons ae <| .cons (ab s62 4 2 8 5) <|
    .cons (ab s61 4 2 8 5) <| .cons (ab s60 4 2 8 5) <| .cons (ab s59 4 2 8 5) <| .cons (ab lu 1 0 2 1) <|
    .cons (ab dz 2 0 8 5) <| .cons (ab s4 16 2 32 29) <| .cons (ab s3 16 2 32 29) <| .cons (ab s2 16 2 32 29) <|
    .cons (ab s40 8 2 16 13) <| .cons (ab s58 4 2 8 5) <| .cons (ab s39 8 2 16 13) <| .cons (ab s18 8 2 32 29) <|
    .cons (ab s17 8 2 32 29) <| .cons (ab s1 16 2 32 29) <| .cons (ab s0 16 2 32 29) <| .nil
  · decide
lemma ps:ag 32 6 64 56:=by
  apply ah (ms:=u 16 ++ [.both] ++ u 7 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 6 64 56) <| .cons (ab s15 32 6 64 56) <| .cons (ab s14 32 6 64 56) <| .cons (ab s13 32 6 64 56) <|
    .cons (ab s12 32 6 64 56) <| .cons (ab s11 32 6 64 56) <| .cons (ab s10 32 6 64 56) <| .cons (ab s9 32 6 64 56) <|
    .cons (ab s8 32 6 64 56) <| .cons (ab s7 32 6 64 56) <| .cons (ab s6 32 6 64 56) <| .cons (ab s5 32 6 64 56) <|
    .cons (ab dy 4 2 16 8) <| .cons (ab gy 4 2 4 0) <| .cons (ab ls 2 0 4 0) <| .cons wh <|
    .cons ae <| .cons wi <| .cons (ab lt 2 0 4 0) <| .cons (ab s62 8 6 16 8) <|
    .cons (ab s61 8 6 16 8) <| .cons (ab s60 8 6 16 8) <| .cons (ab s59 8 6 16 8) <| .cons (ab og 1 0 4 0) <|
    .cons (ab dz 4 2 16 8) <| .cons (ab s4 32 6 64 56) <| .cons (ab s3 32 6 64 56) <| .cons (ab s2 32 6 64 56) <|
    .cons (ab s40 16 6 32 24) <| .cons (ab s58 8 6 16 8) <| .cons (ab s39 16 6 32 24) <| .cons (ab s18 16 6 64 56) <|
    .cons (ab s17 16 6 64 56) <| .cons (ab s1 32 6 64 56) <| .cons (ab s0 32 6 64 56) <| .nil
  · decide
lemma pr:ag 32 6 128 114:=by
  apply ah (ms:=u 16 ++ [.both,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 6 128 114) <| .cons (ab s15 32 6 128 114) <| .cons (ab s14 32 6 128 114) <| .cons (ab s13 32 6 128 114) <|
    .cons (ab s12 32 6 128 114) <| .cons (ab s11 32 6 128 114) <| .cons (ab s10 32 6 128 114) <| .cons (ab s9 32 6 128 114) <|
    .cons (ab s8 32 6 128 114) <| .cons (ab s7 32 6 128 114) <| .cons (ab s6 32 6 128 114) <| .cons (ab s5 32 6 128 114) <|
    .cons (ab dy 4 2 32 18) <| .cons (ab gy 4 2 8 2) <| .cons (ab ls 2 0 8 2) <| .cons wg <|
    .cons ae <| .cons ae <| .cons (ab lt 2 0 8 2) <| .cons (ab s62 8 6 32 18) <|
    .cons (ab s61 8 6 32 18) <| .cons (ab s60 8 6 32 18) <| .cons (ab s59 8 6 32 18) <| .cons (ab og 1 0 8 2) <|
    .cons (ab dz 4 2 32 18) <| .cons (ab s4 32 6 128 114) <| .cons (ab s3 32 6 128 114) <| .cons (ab s2 32 6 128 114) <|
    .cons (ab s40 16 6 64 50) <| .cons (ab s58 8 6 32 18) <| .cons (ab s39 16 6 64 50) <| .cons (ab s18 16 6 128 114) <|
    .cons (ab s17 16 6 128 114) <| .cons (ab s1 32 6 128 114) <| .cons (ab s0 32 6 128 114) <| .nil
  · decide
lemma pq:ag 32 6 128 115:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 6 128 115) <| .cons (ab s15 32 6 128 115) <| .cons (ab s14 32 6 128 115) <| .cons (ab s13 32 6 128 115) <|
    .cons (ab s12 32 6 128 115) <| .cons (ab s11 32 6 128 115) <| .cons (ab s10 32 6 128 115) <| .cons (ab s9 32 6 128 115) <|
    .cons (ab s8 32 6 128 115) <| .cons (ab s7 32 6 128 115) <| .cons (ab s6 32 6 128 115) <| .cons (ab s5 32 6 128 115) <|
    .cons (ab dy 4 2 32 19) <| .cons (ab gy 4 2 8 3) <| .cons (ab ls 2 0 8 3) <| .cons ae <|
    .cons wf <| .cons ae <| .cons (ab lt 2 0 8 3) <| .cons (ab s62 8 6 32 19) <|
    .cons (ab s61 8 6 32 19) <| .cons (ab s60 8 6 32 19) <| .cons (ab s59 8 6 32 19) <| .cons (ab og 1 0 8 3) <|
    .cons (ab dz 4 2 32 19) <| .cons (ab s4 32 6 128 115) <| .cons (ab s3 32 6 128 115) <| .cons (ab s2 32 6 128 115) <|
    .cons (ab s40 16 6 64 51) <| .cons (ab s58 8 6 32 19) <| .cons (ab s39 16 6 64 51) <| .cons (ab s18 16 6 128 115) <|
    .cons (ab s17 16 6 128 115) <| .cons (ab s1 32 6 128 115) <| .cons (ab s0 32 6 128 115) <| .nil
  · decide
lemma pp:ag 32 6 32 29:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 6 32 29) <| .cons (ab s15 32 6 32 29) <| .cons (ab s14 32 6 32 29) <| .cons (ab s13 32 6 32 29) <|
    .cons (ab s12 32 6 32 29) <| .cons (ab s11 32 6 32 29) <| .cons (ab s10 32 6 32 29) <| .cons (ab s9 32 6 32 29) <|
    .cons (ab s8 32 6 32 29) <| .cons (ab s7 32 6 32 29) <| .cons (ab s6 32 6 32 29) <| .cons (ab s5 32 6 32 29) <|
    .cons (ab dy 4 2 8 5) <| .cons (ab gy 4 2 2 1) <| .cons (ab ls 2 0 2 1) <| .cons ae <|
    .cons we <| .cons ae <| .cons (ab lt 2 0 2 1) <| .cons (ab s62 8 6 8 5) <|
    .cons (ab s61 8 6 8 5) <| .cons (ab s60 8 6 8 5) <| .cons (ab s59 8 6 8 5) <| .cons (ab og 1 0 2 1) <|
    .cons (ab dz 4 2 8 5) <| .cons (ab s4 32 6 32 29) <| .cons (ab s3 32 6 32 29) <| .cons (ab s2 32 6 32 29) <|
    .cons (ab s40 16 6 16 13) <| .cons (ab s58 8 6 8 5) <| .cons (ab s39 16 6 16 13) <| .cons (ab s18 16 6 32 29) <|
    .cons (ab s17 16 6 32 29) <| .cons (ab s1 32 6 32 29) <| .cons (ab s0 32 6 32 29) <| .nil
  · decide
lemma po:ag 32 7 32 28:=by
  apply ah (ms:=u 16 ++ [.both] ++ u 6 ++ [.both] ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 7 32 28) <| .cons (ab s15 32 7 32 28) <| .cons (ab s14 32 7 32 28) <| .cons (ab s13 32 7 32 28) <|
    .cons (ab s12 32 7 32 28) <| .cons (ab s11 32 7 32 28) <| .cons (ab s10 32 7 32 28) <| .cons (ab s9 32 7 32 28) <|
    .cons (ab s8 32 7 32 28) <| .cons (ab s7 32 7 32 28) <| .cons (ab s6 32 7 32 28) <| .cons (ab s5 32 7 32 28) <|
    .cons (ab dy 4 3 8 4) <| .cons (ab gy 4 3 2 0) <| .cons (ab ls 2 1 2 0) <| .cons wc <|
    .cons ae <| .cons wd <| .cons (ab lt 2 1 2 0) <| .cons (ab s62 8 7 8 4) <|
    .cons (ab s61 8 7 8 4) <| .cons (ab s60 8 7 8 4) <| .cons (ab s59 8 7 8 4) <| .cons ae <|
    .cons (ab dz 4 3 8 4) <| .cons (ab s4 32 7 32 28) <| .cons (ab s3 32 7 32 28) <| .cons (ab s2 32 7 32 28) <|
    .cons (ab s40 16 7 16 12) <| .cons (ab s58 8 7 8 4) <| .cons (ab s39 16 7 16 12) <| .cons (ab s18 16 7 32 28) <|
    .cons (ab s17 16 7 32 28) <| .cons (ab s1 32 7 32 28) <| .cons (ab s0 32 7 32 28) <| .nil
  · decide
lemma pn:ag 64 14 32 29:=by
  apply ah (ms:=u 15 ++ [.both,.down,.both] ++ u 6 ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 14 32 29) <| .cons (ab s15 64 14 32 29) <| .cons (ab s14 64 14 32 29) <| .cons (ab s13 64 14 32 29) <|
    .cons (ab s12 64 14 32 29) <| .cons (ab s11 64 14 32 29) <| .cons (ab s10 64 14 32 29) <| .cons (ab s9 64 14 32 29) <|
    .cons (ab s8 64 14 32 29) <| .cons (ab s7 64 14 32 29) <| .cons (ab s6 64 14 32 29) <| .cons (ab s5 64 14 32 29) <|
    .cons (ab dy 8 6 8 5) <| .cons (ab gy 8 6 2 1) <| .cons (ab ls 4 2 2 1) <| .cons ae <|
    .cons wa <| .cons ae <| .cons (ab lt 4 2 2 1) <| .cons (ab s62 16 14 8 5) <|
    .cons (ab s61 16 14 8 5) <| .cons (ab s60 16 14 8 5) <| .cons (ab s59 16 14 8 5) <| .cons wb <|
    .cons (ab dz 8 6 8 5) <| .cons (ab s4 64 14 32 29) <| .cons (ab s3 64 14 32 29) <| .cons (ab s2 64 14 32 29) <|
    .cons (ab s40 32 14 16 13) <| .cons (ab s58 16 14 8 5) <| .cons (ab s39 32 14 16 13) <| .cons (ab s18 32 14 32 29) <|
    .cons (ab s17 32 14 32 29) <| .cons (ab s1 64 14 32 29) <| .cons (ab s0 64 14 32 29) <| .nil
  · decide
lemma pm:ag 64 15 64 58:=by
  apply ah (ms:=u 16 ++ [.both,.both] ++ u 5 ++ [.both] ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 15 64 58) <| .cons (ab s15 64 15 64 58) <| .cons (ab s14 64 15 64 58) <| .cons (ab s13 64 15 64 58) <|
    .cons (ab s12 64 15 64 58) <| .cons (ab s11 64 15 64 58) <| .cons (ab s10 64 15 64 58) <| .cons (ab s9 64 15 64 58) <|
    .cons (ab s8 64 15 64 58) <| .cons (ab s7 64 15 64 58) <| .cons (ab s6 64 15 64 58) <| .cons (ab s5 64 15 64 58) <|
    .cons (ab dy 8 7 16 10) <| .cons (ab gy 8 7 4 2) <| .cons (ab ls 4 3 4 2) <| .cons vZ <|
    .cons ae <| .cons ae <| .cons (ab lt 4 3 4 2) <| .cons (ab s62 16 15 16 10) <|
    .cons (ab s61 16 15 16 10) <| .cons (ab s60 16 15 16 10) <| .cons (ab s59 16 15 16 10) <| .cons ae <|
    .cons (ab dz 8 7 16 10) <| .cons (ab s4 64 15 64 58) <| .cons (ab s3 64 15 64 58) <| .cons (ab s2 64 15 64 58) <|
    .cons (ab s40 32 15 32 26) <| .cons (ab s58 16 15 16 10) <| .cons (ab s39 32 15 32 26) <| .cons (ab s18 32 15 64 58) <|
    .cons (ab s17 32 15 64 58) <| .cons (ab s1 64 15 64 58) <| .cons (ab s0 64 15 64 58) <| .nil
  · decide
lemma pl:ag 64 15 64 59:=by
  apply ah (ms:=u 15 ++ [.both,.down,.down] ++ u 5 ++ [.both] ++ d 5 ++ u 6)
  · exact .cons (ab s16 64 15 64 59) <| .cons (ab s15 64 15 64 59) <| .cons (ab s14 64 15 64 59) <| .cons (ab s13 64 15 64 59) <|
    .cons (ab s12 64 15 64 59) <| .cons (ab s11 64 15 64 59) <| .cons (ab s10 64 15 64 59) <| .cons (ab s9 64 15 64 59) <|
    .cons (ab s8 64 15 64 59) <| .cons (ab s7 64 15 64 59) <| .cons (ab s6 64 15 64 59) <| .cons (ab s5 64 15 64 59) <|
    .cons (ab dy 8 7 16 11) <| .cons (ab gy 8 7 4 3) <| .cons (ab ls 4 3 4 3) <| .cons ae <|
    .cons vX <| .cons vY <| .cons (ab lt 4 3 4 3) <| .cons (ab s62 16 15 16 11) <|
    .cons (ab s61 16 15 16 11) <| .cons (ab s60 16 15 16 11) <| .cons (ab s59 16 15 16 11) <| .cons ae <|
    .cons (ab dz 8 7 16 11) <| .cons (ab s4 64 15 64 59) <| .cons (ab s3 64 15 64 59) <| .cons (ab s2 64 15 64 59) <|
    .cons (ab s40 32 15 32 27) <| .cons (ab s58 16 15 16 11) <| .cons (ab s39 32 15 32 27) <| .cons (ab s18 32 15 64 59) <|
    .cons (ab s17 32 15 64 59) <| .cons (ab s1 64 15 64 59) <| .cons (ab s0 64 15 64 59) <| .nil
  · decide
lemma pk:ag 32 4 16 15:=by
  apply ah (ms:=u 13 ++ [.both] ++ d 5 ++ u 5 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 4 16 15) <| .cons (ab s15 32 4 16 15) <| .cons (ab s14 32 4 16 15) <| .cons (ab s13 32 4 16 15) <|
    .cons (ab s12 32 4 16 15) <| .cons (ab s11 32 4 16 15) <| .cons (ab s10 32 4 16 15) <| .cons (ab s9 32 4 16 15) <|
    .cons (ab s8 32 4 16 15) <| .cons (ab s7 32 4 16 15) <| .cons (ab s6 32 4 16 15) <| .cons (ab s5 32 4 16 15) <|
    .cons (ab dy 4 0 4 3) <| .cons ae <| .cons vV <| .cons (ab oc 4 0 1 0) <|
    .cons (ab od 4 0 1 0) <| .cons (ab oe 4 0 1 0) <| .cons vW <| .cons (ab s62 8 4 4 3) <|
    .cons (ab s61 8 4 4 3) <| .cons (ab s60 8 4 4 3) <| .cons (ab s59 8 4 4 3) <| .cons (ab rr 2 0 1 0) <|
    .cons (ab dz 4 0 4 3) <| .cons (ab s4 32 4 16 15) <| .cons (ab s3 32 4 16 15) <| .cons (ab s2 32 4 16 15) <|
    .cons (ab s40 16 4 8 7) <| .cons (ab s58 8 4 4 3) <| .cons (ab s39 16 4 8 7) <| .cons (ab s18 16 4 16 15) <|
    .cons (ab s17 16 4 16 15) <| .cons (ab s1 32 4 16 15) <| .cons (ab s0 32 4 16 15) <| .nil
  · decide
lemma pj:ag 32 5 32 30:=by
  apply ah (ms:=u 14 ++ [.both,.down,.down,.down,.both] ++ u 5 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 5 32 30) <| .cons (ab s15 32 5 32 30) <| .cons (ab s14 32 5 32 30) <| .cons (ab s13 32 5 32 30) <|
    .cons (ab s12 32 5 32 30) <| .cons (ab s11 32 5 32 30) <| .cons (ab s10 32 5 32 30) <| .cons (ab s9 32 5 32 30) <|
    .cons (ab s8 32 5 32 30) <| .cons (ab s7 32 5 32 30) <| .cons (ab s6 32 5 32 30) <| .cons (ab s5 32 5 32 30) <|
    .cons (ab dy 4 1 8 6) <| .cons vU <| .cons ae <| .cons (ab oc 4 1 2 0) <|
    .cons (ab od 4 1 2 0) <| .cons (ab oe 4 1 2 0) <| .cons ae <| .cons (ab s62 8 5 8 6) <|
    .cons (ab s61 8 5 8 6) <| .cons (ab s60 8 5 8 6) <| .cons (ab s59 8 5 8 6) <| .cons (ab rr 2 1 2 0) <|
    .cons (ab dz 4 1 8 6) <| .cons (ab s4 32 5 32 30) <| .cons (ab s3 32 5 32 30) <| .cons (ab s2 32 5 32 30) <|
    .cons (ab s40 16 5 16 14) <| .cons (ab s58 8 5 8 6) <| .cons (ab s39 16 5 16 14) <| .cons (ab s18 16 5 32 30) <|
    .cons (ab s17 16 5 32 30) <| .cons (ab s1 32 5 32 30) <| .cons (ab s0 32 5 32 30) <| .nil
  · decide
lemma pi:ag 32 5 32 31:=by
  apply ah (ms:=u 13 ++ [.both] ++ d 5 ++ u 5 ++ d 5 ++ u 6)
  · exact .cons (ab s16 32 5 32 31) <| .cons (ab s15 32 5 32 31) <| .cons (ab s14 32 5 32 31) <| .cons (ab s13 32 5 32 31) <|
    .cons (ab s12 32 5 32 31) <| .cons (ab s11 32 5 32 31) <| .cons (ab s10 32 5 32 31) <| .cons (ab s9 32 5 32 31) <|
    .cons (ab s8 32 5 32 31) <| .cons (ab s7 32 5 32 31) <| .cons (ab s6 32 5 32 31) <| .cons (ab s5 32 5 32 31) <|
    .cons (ab dy 4 1 8 7) <| .cons ae <| .cons vS <| .cons (ab oc 4 1 2 1) <|
    .cons (ab od 4 1 2 1) <| .cons (ab oe 4 1 2 1) <| .cons vT <| .cons (ab s62 8 5 8 7) <|
    .cons (ab s61 8 5 8 7) <| .cons (ab s60 8 5 8 7) <| .cons (ab s59 8 5 8 7) <| .cons (ab rr 2 1 2 1) <|
    .cons (ab dz 4 1 8 7) <| .cons (ab s4 32 5 32 31) <| .cons (ab s3 32 5 32 31) <| .cons (ab s2 32 5 32 31) <|
    .cons (ab s40 16 5 16 15) <| .cons (ab s58 8 5 8 7) <| .cons (ab s39 16 5 16 15) <| .cons (ab s18 16 5 32 31) <|
    .cons (ab s17 16 5 32 31) <| .cons (ab s1 32 5 32 31) <| .cons (ab s0 32 5 32 31) <| .nil
  · decide
lemma ph:ag 16 3 16 15:=by
  apply ah (ms:=u 14 ++ [.both,.down,.down,.down,.both] ++ u 4 ++ [.both] ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 3 16 15) <| .cons (ab s15 16 3 16 15) <| .cons (ab s14 16 3 16 15) <| .cons (ab s13 16 3 16 15) <|
    .cons (ab s12 16 3 16 15) <| .cons (ab s11 16 3 16 15) <| .cons (ab s10 16 3 16 15) <| .cons (ab s9 16 3 16 15) <|
    .cons (ab s8 16 3 16 15) <| .cons (ab s7 16 3 16 15) <| .cons (ab s6 16 3 16 15) <| .cons (ab s5 16 3 16 15) <|
    .cons (ab dy 2 1 4 3) <| .cons vR <| .cons ae <| .cons (ab oc 2 1 1 0) <|
    .cons (ab od 2 1 1 0) <| .cons (ab oe 2 1 1 0) <| .cons ae <| .cons (ab s62 4 3 4 3) <|
    .cons (ab s61 4 3 4 3) <| .cons (ab s60 4 3 4 3) <| .cons (ab s59 4 3 4 3) <| .cons ae <|
    .cons (ab dz 2 1 4 3) <| .cons (ab s4 16 3 16 15) <| .cons (ab s3 16 3 16 15) <| .cons (ab s2 16 3 16 15) <|
    .cons (ab s40 8 3 8 7) <| .cons (ab s58 4 3 4 3) <| .cons (ab s39 8 3 8 7) <| .cons (ab s18 8 3 16 15) <|
    .cons (ab s17 8 3 16 15) <| .cons (ab s1 16 3 16 15) <| .cons (ab s0 16 3 16 15) <| .nil
  · decide
lemma pg:ag 8 2 8 6:=by
  apply ah (ms:=u 21 ++ [.both,.both] ++ d 6 ++ u 6)
  · exact .cons (ab s16 8 2 8 6) <| .cons (ab s15 8 2 8 6) <| .cons (ab s14 8 2 8 6) <| .cons (ab s13 8 2 8 6) <|
    .cons (ab s12 8 2 8 6) <| .cons (ab s11 8 2 8 6) <| .cons (ab s10 8 2 8 6) <| .cons (ab s9 8 2 8 6) <|
    .cons (ab s8 8 2 8 6) <| .cons (ab s7 8 2 8 6) <| .cons (ab s6 8 2 8 6) <| .cons (ab s5 8 2 8 6) <|
    .cons (ab cp 2 0 2 0) <| .cons (ab cq 2 0 2 0) <| .cons vJ <| .cons vK <|
    .cons vL <| .cons vM <| .cons vN <| .cons vO <|
    .cons vP <| .cons ae <| .cons ae <| .cons vQ <|
    .cons (ab cr 2 0 2 0) <| .cons (ab s4 8 2 8 6) <| .cons (ab s3 8 2 8 6) <| .cons (ab s2 8 2 8 6) <|
    .cons (ab s40 4 2 4 2) <| .cons (ab dU 1 0 2 0) <| .cons (ab s39 4 2 4 2) <| .cons (ab s18 4 2 8 6) <|
    .cons (ab s17 4 2 8 6) <| .cons (ab s1 8 2 8 6) <| .cons (ab s0 8 2 8 6) <| .nil
  · decide
lemma pf:ag 16 4 32 28:=by
  apply ah (ms:=u 22 ++ [.both] ++ d 6 ++ u 6)
  · exact .cons (ab s16 16 4 32 28) <| .cons (ab s15 16 4 32 28) <| .cons (ab s14 16 4 32 28) <| .cons (ab s13 16 4 32 28) <|
    .cons (ab s12 16 4 32 28) <| .cons (ab s11 16 4 32 28) <| .cons (ab s10 16 4 32 28) <| .cons (ab s9 16 4 32 28) <|
    .cons (ab s8 16 4 32 28) <| .cons (ab s7 16 4 32 28) <| .cons (ab s6 16 4 32 28) <| .cons (ab s5 16 4 32 28) <|
    .cons (ab cp 4 0 8 4) <| .cons (ab cq 4 0 8 4) <| .cons (ab mU 1 0 2 0) <| .cons vG <|
    .cons vH <| .cons vI <| .cons (ab mV 1 0 2 0) <| .cons (ab jX 1 0 4 0) <|
    .cons (ab jY 1 0 4 0) <| .cons (ab jZ 1 0 4 0) <| .cons ae <| .cons (ab mW 1 0 2 0) <|
    .cons (ab cr 4 0 8 4) <| .cons (ab s4 16 4 32 28) <| .cons (ab s3 16 4 32 28) <| .cons (ab s2 16 4 32 28) <|
    .cons (ab s40 8 4 16 12) <| .cons (ab dU 2 0 8 4) <| .cons (ab s39 8 4 16 12) <| .cons (ab s18 8 4 32 28) <|
    .cons (ab s17 8 4 32 28) <| .cons (ab s1 16 4 32 28) <| .cons (ab s0 16 4 32 28) <| .nil
  · decide
lemma pe:ag 16 4 64 58:=by
  apply ah (ms:=u 16 ++ [.both,.both] ++ u 5 ++ d 6 ++ u 6)
  · exact .cons (ab s16 16 4 64 58) <| .cons (ab s15 16 4 64 58) <| .cons (ab s14 16 4 64 58) <| .cons (ab s13 16 4 64 58) <|
    .cons (ab s12 16 4 64 58) <| .cons (ab s11 16 4 64 58) <| .cons (ab s10 16 4 64 58) <| .cons (ab s9 16 4 64 58) <|
    .cons (ab s8 16 4 64 58) <| .cons (ab s7 16 4 64 58) <| .cons (ab s6 16 4 64 58) <| .cons (ab s5 16 4 64 58) <|
    .cons (ab cp 4 0 16 10) <| .cons (ab cq 4 0 16 10) <| .cons (ab mU 1 0 4 2) <| .cons vF <|
    .cons ae <| .cons ae <| .cons (ab mV 1 0 4 2) <| .cons (ab jX 1 0 8 2) <|
    .cons (ab jY 1 0 8 2) <| .cons (ab jZ 1 0 8 2) <| .cons (ab ob 1 0 2 0) <| .cons (ab mW 1 0 4 2) <|
    .cons (ab cr 4 0 16 10) <| .cons (ab s4 16 4 64 58) <| .cons (ab s3 16 4 64 58) <| .cons (ab s2 16 4 64 58) <|
    .cons (ab s40 8 4 32 26) <| .cons (ab dU 2 0 16 10) <| .cons (ab s39 8 4 32 26) <| .cons (ab s18 8 4 64 58) <|
    .cons (ab s17 8 4 64 58) <| .cons (ab s1 16 4 64 58) <| .cons (ab s0 16 4 64 58) <| .nil
  · decide
lemma pd:ag 32 8 128 118:=by
  apply ah (ms:=u 16 ++ [.both,.both] ++ u 5 ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 8 128 118) <| .cons (ab s15 32 8 128 118) <| .cons (ab s14 32 8 128 118) <| .cons (ab s13 32 8 128 118) <|
    .cons (ab s12 32 8 128 118) <| .cons (ab s11 32 8 128 118) <| .cons (ab s10 32 8 128 118) <| .cons (ab s9 32 8 128 118) <|
    .cons (ab s8 32 8 128 118) <| .cons (ab s7 32 8 128 118) <| .cons (ab s6 32 8 128 118) <| .cons (ab s5 32 8 128 118) <|
    .cons (ab cp 8 0 32 22) <| .cons (ab cq 8 0 32 22) <| .cons (ab mU 2 0 8 6) <| .cons vE <|
    .cons ae <| .cons ae <| .cons (ab mV 2 0 8 6) <| .cons (ab jX 2 0 16 6) <|
    .cons (ab jY 2 0 16 6) <| .cons (ab jZ 2 0 16 6) <| .cons (ab ob 2 0 4 2) <| .cons (ab mW 2 0 8 6) <|
    .cons (ab cr 8 0 32 22) <| .cons (ab s4 32 8 128 118) <| .cons (ab s3 32 8 128 118) <| .cons (ab s2 32 8 128 118) <|
    .cons (ab s40 16 8 64 54) <| .cons (ab dU 4 0 32 22) <| .cons (ab s39 16 8 64 54) <| .cons (ab s18 16 8 128 118) <|
    .cons (ab s17 16 8 128 118) <| .cons (ab s1 32 8 128 118) <| .cons (ab s0 32 8 128 118) <| .nil
  · decide
lemma oZ:ag 32 8 128 119:=by
  apply ah (ms:=u 15 ++ [.both,.down,.down] ++ u 5 ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 8 128 119) <| .cons (ab s15 32 8 128 119) <| .cons (ab s14 32 8 128 119) <| .cons (ab s13 32 8 128 119) <|
    .cons (ab s12 32 8 128 119) <| .cons (ab s11 32 8 128 119) <| .cons (ab s10 32 8 128 119) <| .cons (ab s9 32 8 128 119) <|
    .cons (ab s8 32 8 128 119) <| .cons (ab s7 32 8 128 119) <| .cons (ab s6 32 8 128 119) <| .cons (ab s5 32 8 128 119) <|
    .cons (ab cp 8 0 32 23) <| .cons (ab cq 8 0 32 23) <| .cons (ab mU 2 0 8 7) <| .cons ae <|
    .cons vC <| .cons vD <| .cons (ab mV 2 0 8 7) <| .cons (ab jX 2 0 16 7) <|
    .cons (ab jY 2 0 16 7) <| .cons (ab jZ 2 0 16 7) <| .cons (ab ob 2 0 4 3) <| .cons (ab mW 2 0 8 7) <|
    .cons (ab cr 8 0 32 23) <| .cons (ab s4 32 8 128 119) <| .cons (ab s3 32 8 128 119) <| .cons (ab s2 32 8 128 119) <|
    .cons (ab s40 16 8 64 55) <| .cons (ab dU 4 0 32 23) <| .cons (ab s39 16 8 64 55) <| .cons (ab s18 16 8 128 119) <|
    .cons (ab s17 16 8 128 119) <| .cons (ab s1 32 8 128 119) <| .cons (ab s0 32 8 128 119) <| .nil
  · decide
lemma oY:ag 32 9 64 59:=by
  apply ah (ms:=u 16 ++ [.both,.both] ++ u 5 ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 9 64 59) <| .cons (ab s15 32 9 64 59) <| .cons (ab s14 32 9 64 59) <| .cons (ab s13 32 9 64 59) <|
    .cons (ab s12 32 9 64 59) <| .cons (ab s11 32 9 64 59) <| .cons (ab s10 32 9 64 59) <| .cons (ab s9 32 9 64 59) <|
    .cons (ab s8 32 9 64 59) <| .cons (ab s7 32 9 64 59) <| .cons (ab s6 32 9 64 59) <| .cons (ab s5 32 9 64 59) <|
    .cons (ab cp 8 1 16 11) <| .cons (ab cq 8 1 16 11) <| .cons (ab mU 2 1 4 3) <| .cons vB <|
    .cons ae <| .cons ae <| .cons (ab mV 2 1 4 3) <| .cons (ab jX 2 1 8 3) <|
    .cons (ab jY 2 1 8 3) <| .cons (ab jZ 2 1 8 3) <| .cons (ab ob 2 1 2 1) <| .cons (ab mW 2 1 4 3) <|
    .cons (ab cr 8 1 16 11) <| .cons (ab s4 32 9 64 59) <| .cons (ab s3 32 9 64 59) <| .cons (ab s2 32 9 64 59) <|
    .cons (ab s40 16 9 32 27) <| .cons (ab dU 4 1 16 11) <| .cons (ab s39 16 9 32 27) <| .cons (ab s18 16 9 64 59) <|
    .cons (ab s17 16 9 64 59) <| .cons (ab s1 32 9 64 59) <| .cons (ab s0 32 9 64 59) <| .nil
  · decide
lemma oX:ag 32 8 64 60:=by
  apply ah (ms:=u 15 ++ [.both,.down,.down] ++ u 5 ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 8 64 60) <| .cons (ab s15 32 8 64 60) <| .cons (ab s14 32 8 64 60) <| .cons (ab s13 32 8 64 60) <|
    .cons (ab s12 32 8 64 60) <| .cons (ab s11 32 8 64 60) <| .cons (ab s10 32 8 64 60) <| .cons (ab s9 32 8 64 60) <|
    .cons (ab s8 32 8 64 60) <| .cons (ab s7 32 8 64 60) <| .cons (ab s6 32 8 64 60) <| .cons (ab s5 32 8 64 60) <|
    .cons (ab cp 8 0 16 12) <| .cons (ab cq 8 0 16 12) <| .cons (ab oa 2 0 2 0) <| .cons ae <|
    .cons vA <| .cons (ab mS 2 0 4 0) <| .cons (ab ro 2 0 1 0) <| .cons (ab jX 2 0 8 4) <|
    .cons (ab jY 2 0 8 4) <| .cons (ab jZ 2 0 8 4) <| .cons (ab mT 2 0 4 0) <| .cons (ab rq 2 0 1 0) <|
    .cons (ab cr 8 0 16 12) <| .cons (ab s4 32 8 64 60) <| .cons (ab s3 32 8 64 60) <| .cons (ab s2 32 8 64 60) <|
    .cons (ab s40 16 8 32 28) <| .cons (ab dU 4 0 16 12) <| .cons (ab s39 16 8 32 28) <| .cons (ab s18 16 8 64 60) <|
    .cons (ab s17 16 8 64 60) <| .cons (ab s1 32 8 64 60) <| .cons (ab s0 32 8 64 60) <| .nil
  · decide
lemma oW:ag 32 9 128 120:=by
  apply ah (ms:=u 16 ++ [.both,.down] ++ u 5 ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 9 128 120) <| .cons (ab s15 32 9 128 120) <| .cons (ab s14 32 9 128 120) <| .cons (ab s13 32 9 128 120) <|
    .cons (ab s12 32 9 128 120) <| .cons (ab s11 32 9 128 120) <| .cons (ab s10 32 9 128 120) <| .cons (ab s9 32 9 128 120) <|
    .cons (ab s8 32 9 128 120) <| .cons (ab s7 32 9 128 120) <| .cons (ab s6 32 9 128 120) <| .cons (ab s5 32 9 128 120) <|
    .cons (ab cp 8 1 32 24) <| .cons (ab cq 8 1 32 24) <| .cons (ab oa 2 1 4 0) <| .cons vz <|
    .cons ae <| .cons (ab mS 2 1 8 0) <| .cons (ab ro 2 1 2 0) <| .cons (ab jX 2 1 16 8) <|
    .cons (ab jY 2 1 16 8) <| .cons (ab jZ 2 1 16 8) <| .cons (ab mT 2 1 8 0) <| .cons (ab rq 2 1 2 0) <|
    .cons (ab cr 8 1 32 24) <| .cons (ab s4 32 9 128 120) <| .cons (ab s3 32 9 128 120) <| .cons (ab s2 32 9 128 120) <|
    .cons (ab s40 16 9 64 56) <| .cons (ab dU 4 1 32 24) <| .cons (ab s39 16 9 64 56) <| .cons (ab s18 16 9 128 120) <|
    .cons (ab s17 16 9 128 120) <| .cons (ab s1 32 9 128 120) <| .cons (ab s0 32 9 128 120) <| .nil
  · decide
lemma oV:ag 32 9 128 121:=by
  apply ah (ms:=u 15 ++ [.both,.down,.down] ++ u 5 ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 9 128 121) <| .cons (ab s15 32 9 128 121) <| .cons (ab s14 32 9 128 121) <| .cons (ab s13 32 9 128 121) <|
    .cons (ab s12 32 9 128 121) <| .cons (ab s11 32 9 128 121) <| .cons (ab s10 32 9 128 121) <| .cons (ab s9 32 9 128 121) <|
    .cons (ab s8 32 9 128 121) <| .cons (ab s7 32 9 128 121) <| .cons (ab s6 32 9 128 121) <| .cons (ab s5 32 9 128 121) <|
    .cons (ab cp 8 1 32 25) <| .cons (ab cq 8 1 32 25) <| .cons (ab oa 2 1 4 1) <| .cons ae <|
    .cons vy <| .cons (ab mS 2 1 8 1) <| .cons (ab ro 2 1 2 1) <| .cons (ab jX 2 1 16 9) <|
    .cons (ab jY 2 1 16 9) <| .cons (ab jZ 2 1 16 9) <| .cons (ab mT 2 1 8 1) <| .cons (ab rq 2 1 2 1) <|
    .cons (ab cr 8 1 32 25) <| .cons (ab s4 32 9 128 121) <| .cons (ab s3 32 9 128 121) <| .cons (ab s2 32 9 128 121) <|
    .cons (ab s40 16 9 64 57) <| .cons (ab dU 4 1 32 25) <| .cons (ab s39 16 9 64 57) <| .cons (ab s18 16 9 128 121) <|
    .cons (ab s17 16 9 128 121) <| .cons (ab s1 32 9 128 121) <| .cons (ab s0 32 9 128 121) <| .nil
  · decide
lemma oU:ag 16 4 64 61:=by
  apply ah (ms:=u 15 ++ [.both,.down,.down,.both] ++ u 4 ++ [.both] ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 4 64 61) <| .cons (ab s15 16 4 64 61) <| .cons (ab s14 16 4 64 61) <| .cons (ab s13 16 4 64 61) <|
    .cons (ab s12 16 4 64 61) <| .cons (ab s11 16 4 64 61) <| .cons (ab s10 16 4 64 61) <| .cons (ab s9 16 4 64 61) <|
    .cons (ab s8 16 4 64 61) <| .cons (ab s7 16 4 64 61) <| .cons (ab s6 16 4 64 61) <| .cons (ab s5 16 4 64 61) <|
    .cons (ab cp 4 0 16 13) <| .cons (ab cq 4 0 16 13) <| .cons (ab oa 1 0 2 1) <| .cons ae <|
    .cons vx <| .cons (ab mS 1 0 4 1) <| .cons ae <| .cons (ab jX 1 0 8 5) <|
    .cons (ab jY 1 0 8 5) <| .cons (ab jZ 1 0 8 5) <| .cons (ab mT 1 0 4 1) <| .cons ae <|
    .cons (ab cr 4 0 16 13) <| .cons (ab s4 16 4 64 61) <| .cons (ab s3 16 4 64 61) <| .cons (ab s2 16 4 64 61) <|
    .cons (ab s40 8 4 32 29) <| .cons (ab dU 2 0 16 13) <| .cons (ab s39 8 4 32 29) <| .cons (ab s18 8 4 64 61) <|
    .cons (ab s17 8 4 64 61) <| .cons (ab s1 16 4 64 61) <| .cons (ab s0 16 4 64 61) <| .nil
  · decide
lemma oT:ag 16 4 32 31:=by
  apply ah (ms:=u 14 ++ [.both] ++ d 4 ++ u 4 ++ [.both] ++ d 5 ++ u 6)
  · exact .cons (ab s16 16 4 32 31) <| .cons (ab s15 16 4 32 31) <| .cons (ab s14 16 4 32 31) <| .cons (ab s13 16 4 32 31) <|
    .cons (ab s12 16 4 32 31) <| .cons (ab s11 16 4 32 31) <| .cons (ab s10 16 4 32 31) <| .cons (ab s9 16 4 32 31) <|
    .cons (ab s8 16 4 32 31) <| .cons (ab s7 16 4 32 31) <| .cons (ab s6 16 4 32 31) <| .cons (ab s5 16 4 32 31) <|
    .cons (ab cp 4 0 8 7) <| .cons (ab cq 4 0 8 7) <| .cons ae <| .cons vu <|
    .cons vv <| .cons (ab mS 1 0 2 1) <| .cons vw <| .cons (ab jX 1 0 4 3) <|
    .cons (ab jY 1 0 4 3) <| .cons (ab jZ 1 0 4 3) <| .cons (ab mT 1 0 2 1) <| .cons ae <|
    .cons (ab cr 4 0 8 7) <| .cons (ab s4 16 4 32 31) <| .cons (ab s3 16 4 32 31) <| .cons (ab s2 16 4 32 31) <|
    .cons (ab s40 8 4 16 15) <| .cons (ab dU 2 0 8 7) <| .cons (ab s39 8 4 16 15) <| .cons (ab s18 8 4 32 31) <|
    .cons (ab s17 8 4 32 31) <| .cons (ab s1 16 4 32 31) <| .cons (ab s0 16 4 32 31) <| .nil
  · decide
lemma oS:ag 32 10 16 14:=by
  apply ah (ms:=u 17 ++ [.both] ++ u 4 ++ [.both] ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 10 16 14) <| .cons (ab s15 32 10 16 14) <| .cons (ab s14 32 10 16 14) <| .cons (ab s13 32 10 16 14) <|
    .cons (ab s12 32 10 16 14) <| .cons (ab s11 32 10 16 14) <| .cons (ab s10 32 10 16 14) <| .cons (ab s9 32 10 16 14) <|
    .cons (ab s8 32 10 16 14) <| .cons (ab s7 32 10 16 14) <| .cons (ab s6 32 10 16 14) <| .cons (ab s5 32 10 16 14) <|
    .cons (ab cp 8 2 4 2) <| .cons (ab cq 8 2 4 2) <| .cons (ab ik 2 0 2 0) <| .cons vr <|
    .cons vs <| .cons ae <| .cons vt <| .cons (ab nX 1 0 2 0) <|
    .cons (ab nY 1 0 2 0) <| .cons (ab nZ 1 0 2 0) <| .cons ae <| .cons (ab il 2 0 2 0) <|
    .cons (ab cr 8 2 4 2) <| .cons (ab s4 32 10 16 14) <| .cons (ab s3 32 10 16 14) <| .cons (ab s2 32 10 16 14) <|
    .cons (ab s40 16 10 8 6) <| .cons (ab dU 4 2 4 2) <| .cons (ab s39 16 10 8 6) <| .cons (ab s18 16 10 16 14) <|
    .cons (ab s17 16 10 16 14) <| .cons (ab s1 32 10 16 14) <| .cons (ab s0 32 10 16 14) <| .nil
  · decide
lemma oR:ag 32 10 64 60:=by
  apply ah (ms:=u 16 ++ [.both,.both] ++ u 4 ++ [.both] ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 10 64 60) <| .cons (ab s15 32 10 64 60) <| .cons (ab s14 32 10 64 60) <| .cons (ab s13 32 10 64 60) <|
    .cons (ab s12 32 10 64 60) <| .cons (ab s11 32 10 64 60) <| .cons (ab s10 32 10 64 60) <| .cons (ab s9 32 10 64 60) <|
    .cons (ab s8 32 10 64 60) <| .cons (ab s7 32 10 64 60) <| .cons (ab s6 32 10 64 60) <| .cons (ab s5 32 10 64 60) <|
    .cons (ab cp 8 2 16 12) <| .cons (ab cq 8 2 16 12) <| .cons (ab ik 2 0 8 4) <| .cons vp <|
    .cons ae <| .cons ae <| .cons vq <| .cons (ab nX 1 0 8 4) <|
    .cons (ab nY 1 0 8 4) <| .cons (ab nZ 1 0 8 4) <| .cons ae <| .cons (ab il 2 0 8 4) <|
    .cons (ab cr 8 2 16 12) <| .cons (ab s4 32 10 64 60) <| .cons (ab s3 32 10 64 60) <| .cons (ab s2 32 10 64 60) <|
    .cons (ab s40 16 10 32 28) <| .cons (ab dU 4 2 16 12) <| .cons (ab s39 16 10 32 28) <| .cons (ab s18 16 10 64 60) <|
    .cons (ab s17 16 10 64 60) <| .cons (ab s1 32 10 64 60) <| .cons (ab s0 32 10 64 60) <| .nil
  · decide
lemma oQ:ag 32 10 64 61:=by
  apply ah (ms:=u 15 ++ [.both,.down,.down,.both,.up,.up,.up,.both] ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 10 64 61) <| .cons (ab s15 32 10 64 61) <| .cons (ab s14 32 10 64 61) <| .cons (ab s13 32 10 64 61) <|
    .cons (ab s12 32 10 64 61) <| .cons (ab s11 32 10 64 61) <| .cons (ab s10 32 10 64 61) <| .cons (ab s9 32 10 64 61) <|
    .cons (ab s8 32 10 64 61) <| .cons (ab s7 32 10 64 61) <| .cons (ab s6 32 10 64 61) <| .cons (ab s5 32 10 64 61) <|
    .cons (ab cp 8 2 16 13) <| .cons (ab cq 8 2 16 13) <| .cons (ab ik 2 0 8 5) <| .cons ae <|
    .cons vn <| .cons vo <| .cons ae <| .cons (ab nX 1 0 8 5) <|
    .cons (ab nY 1 0 8 5) <| .cons (ab nZ 1 0 8 5) <| .cons ae <| .cons (ab il 2 0 8 5) <|
    .cons (ab cr 8 2 16 13) <| .cons (ab s4 32 10 64 61) <| .cons (ab s3 32 10 64 61) <| .cons (ab s2 32 10 64 61) <|
    .cons (ab s40 16 10 32 29) <| .cons (ab dU 4 2 16 13) <| .cons (ab s39 16 10 32 29) <| .cons (ab s18 16 10 64 61) <|
    .cons (ab s17 16 10 64 61) <| .cons (ab s1 32 10 64 61) <| .cons (ab s0 32 10 64 61) <| .nil
  · decide
lemma oP:ag 32 10 32 31:=by
  apply ah (ms:=u 15 ++ [.both,.down,.down,.down,.up,.up,.up,.both] ++ d 6 ++ u 6)
  · exact .cons (ab s16 32 10 32 31) <| .cons (ab s15 32 10 32 31) <| .cons (ab s14 32 10 32 31) <| .cons (ab s13 32 10 32 31) <|
    .cons (ab s12 32 10 32 31) <| .cons (ab s11 32 10 32 31) <| .cons (ab s10 32 10 32 31) <| .cons (ab s9 32 10 32 31) <|
    .cons (ab s8 32 10 32 31) <| .cons (ab s7 32 10 32 31) <| .cons (ab s6 32 10 32 31) <| .cons (ab s5 32 10 32 31) <|
    .cons (ab cp 8 2 8 7) <| .cons (ab cq 8 2 8 7) <| .cons (ab ik 2 0 4 3) <| .cons ae <|
    .cons vk <| .cons vl <| .cons vm <| .cons (ab nX 1 0 4 3) <|
    .cons (ab nY 1 0 4 3) <| .cons (ab nZ 1 0 4 3) <| .cons ae <| .cons (ab il 2 0 4 3) <|
    .cons (ab cr 8 2 8 7) <| .cons (ab s4 32 10 32 31) <| .cons (ab s3 32 10 32 31) <| .cons (ab s2 32 10 32 31) <|
    .cons (ab s40 16 10 16 15) <| .cons (ab dU 4 2 8 7) <| .cons (ab s39 16 10 16 15) <| .cons (ab s18 16 10 32 31) <|
    .cons (ab s17 16 10 32 31) <| .cons (ab s1 32 10 32 31) <| .cons (ab s0 32 10 32 31) <| .nil
  · decide
lemma oO:ag 32 11 16 14:=by
  apply ah (ms:=u 21 ++ [.both] ++ d 7 ++ u 6)
  · exact .cons (ab s16 32 11 16 14) <| .cons (ab s15 32 11 16 14) <| .cons (ab s14 32 11 16 14) <| .cons (ab s13 32 11 16 14) <|
    .cons (ab s12 32 11 16 14) <| .cons (ab s11 32 11 16 14) <| .cons (ab s10 32 11 16 14) <| .cons (ab s9 32 11 16 14) <|
    .cons (ab s8 32 11 16 14) <| .cons (ab s7 32 11 16 14) <| .cons (ab s6 32 11 16 14) <| .cons (ab s5 32 11 16 14) <|
    .cons (ab cp 8 3 4 2) <| .cons (ab cq 8 3 4 2) <| .cons (ab ik 2 1 2 0) <| .cons vd <|
    .cons ve <| .cons vf <| .cons vg <| .cons vh <|
    .cons vi <| .cons ae <| .cons (ab kI 1 0 2 0) <| .cons (ab il 2 1 2 0) <|
    .cons (ab cr 8 3 4 2) <| .cons (ab s4 32 11 16 14) <| .cons (ab s3 32 11 16 14) <| .cons (ab s2 32 11 16 14) <|
    .cons (ab s40 16 11 8 6) <| .cons (ab dU 4 3 4 2) <| .cons (ab s39 16 11 8 6) <| .cons (ab s18 16 11 16 14) <|
    .cons (ab s17 16 11 16 14) <| .cons (ab s1 32 11 16 14) <| .cons (ab s0 32 11 16 14) <| .nil
  · decide
lemma oN:ag 64 22 128 120:=by
  apply ah (ms:=u 17 ++ [.both] ++ u 4 ++ d 7 ++ u 6)
  · exact .cons (ab s16 64 22 128 120) <| .cons (ab s15 64 22 128 120) <| .cons (ab s14 64 22 128 120) <| .cons (ab s13 64 22 128 120) <|
    .cons (ab s12 64 22 128 120) <| .cons (ab s11 64 22 128 120) <| .cons (ab s10 64 22 128 120) <| .cons (ab s9 64 22 128 120) <|
    .cons (ab s8 64 22 128 120) <| .cons (ab s7 64 22 128 120) <| .cons (ab s6 64 22 128 120) <| .cons (ab s5 64 22 128 120) <|
    .cons (ab cp 16 6 32 24) <| .cons (ab cq 16 6 32 24) <| .cons (ab ik 4 2 16 8) <| .cons (ab mQ 2 0 4 0) <|
    .cons vb <| .cons ae <| .cons vc <| .cons (ab rm 1 0 4 0) <|
    .cons (ab mR 2 0 4 0) <| .cons (ab rn 1 0 4 0) <| .cons (ab kI 2 0 16 8) <| .cons (ab il 4 2 16 8) <|
    .cons (ab cr 16 6 32 24) <| .cons (ab s4 64 22 128 120) <| .cons (ab s3 64 22 128 120) <| .cons (ab s2 64 22 128 120) <|
    .cons (ab s40 32 22 64 56) <| .cons (ab dU 8 6 32 24) <| .cons (ab s39 32 22 64 56) <| .cons (ab s18 32 22 128 120) <|
    .cons (ab s17 32 22 128 120) <| .cons (ab s1 64 22 128 120) <| .cons (ab s0 64 22 128 120) <| .nil
  · decide
lemma oM:ag 64 22 128 121:=by
  apply ah (ms:=u 16 ++ [.both,.down,.both,.up,.up,.up] ++ d 7 ++ u 6)
  · exact .cons (ab s16 64 22 128 121) <| .cons (ab s15 64 22 128 121) <| .cons (ab s14 64 22 128 121) <| .cons (ab s13 64 22 128 121) <|
    .cons (ab s12 64 22 128 121) <| .cons (ab s11 64 22 128 121) <| .cons (ab s10 64 22 128 121) <| .cons (ab s9 64 22 128 121) <|
    .cons (ab s8 64 22 128 121) <| .cons (ab s7 64 22 128 121) <| .cons (ab s6 64 22 128 121) <| .cons (ab s5 64 22 128 121) <|
    .cons (ab cp 16 6 32 25) <| .cons (ab cq 16 6 32 25) <| .cons (ab ik 4 2 16 9) <| .cons (ab mQ 2 0 4 1) <|
    .cons ae <| .cons va <| .cons ae <| .cons (ab rm 1 0 4 1) <|
    .cons (ab mR 2 0 4 1) <| .cons (ab rn 1 0 4 1) <| .cons (ab kI 2 0 16 9) <| .cons (ab il 4 2 16 9) <|
    .cons (ab cr 16 6 32 25) <| .cons (ab s4 64 22 128 121) <| .cons (ab s3 64 22 128 121) <| .cons (ab s2 64 22 128 121) <|
    .cons (ab s40 32 22 64 57) <| .cons (ab dU 8 6 32 25) <| .cons (ab s39 32 22 64 57) <| .cons (ab s18 32 22 128 121) <|
    .cons (ab s17 32 22 128 121) <| .cons (ab s1 64 22 128 121) <| .cons (ab s0 64 22 128 121) <| .nil
  · decide
lemma oL:ag 64 22 64 61:=by
  apply ah (ms:=u 16 ++ [.both,.down,.both,.up,.up,.up] ++ d 7 ++ u 6)
  · exact .cons (ab s16 64 22 64 61) <| .cons (ab s15 64 22 64 61) <| .cons (ab s14 64 22 64 61) <| .cons (ab s13 64 22 64 61) <|
    .cons (ab s12 64 22 64 61) <| .cons (ab s11 64 22 64 61) <| .cons (ab s10 64 22 64 61) <| .cons (ab s9 64 22 64 61) <|
    .cons (ab s8 64 22 64 61) <| .cons (ab s7 64 22 64 61) <| .cons (ab s6 64 22 64 61) <| .cons (ab s5 64 22 64 61) <|
    .cons (ab cp 16 6 16 13) <| .cons (ab cq 16 6 16 13) <| .cons (ab ik 4 2 8 5) <| .cons (ab mQ 2 0 2 1) <|
    .cons ae <| .cons uZ <| .cons ae <| .cons (ab rm 1 0 2 1) <|
    .cons (ab mR 2 0 2 1) <| .cons (ab rn 1 0 2 1) <| .cons (ab kI 2 0 8 5) <| .cons (ab il 4 2 8 5) <|
    .cons (ab cr 16 6 16 13) <| .cons (ab s4 64 22 64 61) <| .cons (ab s3 64 22 64 61) <| .cons (ab s2 64 22 64 61) <|
    .cons (ab s40 32 22 32 29) <| .cons (ab dU 8 6 16 13) <| .cons (ab s39 32 22 32 29) <| .cons (ab s18 32 22 64 61) <|
    .cons (ab s17 32 22 64 61) <| .cons (ab s1 64 22 64 61) <| .cons (ab s0 64 22 64 61) <| .nil
  · decide
lemma oK:ag 64 23 64 60:=by
  apply ah (ms:=u 17 ++ [.both,.both,.up,.up,.both] ++ d 7 ++ u 6)
  · exact .cons (ab s16 64 23 64 60) <| .cons (ab s15 64 23 64 60) <| .cons (ab s14 64 23 64 60) <| .cons (ab s13 64 23 64 60) <|
    .cons (ab s12 64 23 64 60) <| .cons (ab s11 64 23 64 60) <| .cons (ab s10 64 23 64 60) <| .cons (ab s9 64 23 64 60) <|
    .cons (ab s8 64 23 64 60) <| .cons (ab s7 64 23 64 60) <| .cons (ab s6 64 23 64 60) <| .cons (ab s5 64 23 64 60) <|
    .cons (ab cp 16 7 16 12) <| .cons (ab cq 16 7 16 12) <| .cons (ab ik 4 3 8 4) <| .cons (ab mQ 2 1 2 0) <|
    .cons uX <| .cons ae <| .cons ae <| .cons uY <|
    .cons (ab mR 2 1 2 0) <| .cons ae <| .cons (ab kI 2 1 8 4) <| .cons (ab il 4 3 8 4) <|
    .cons (ab cr 16 7 16 12) <| .cons (ab s4 64 23 64 60) <| .cons (ab s3 64 23 64 60) <| .cons (ab s2 64 23 64 60) <|
    .cons (ab s40 32 23 32 28) <| .cons (ab dU 8 7 16 12) <| .cons (ab s39 32 23 32 28) <| .cons (ab s18 32 23 64 60) <|
    .cons (ab s17 32 23 64 60) <| .cons (ab s1 64 23 64 60) <| .cons (ab s0 64 23 64 60) <| .nil
  · decide
lemma oJ:ag 64 23 64 61:=by
  apply ah (ms:=u 16 ++ [.both,.down,.down,.both,.up,.both] ++ d 7 ++ u 6)
  · exact .cons (ab s16 64 23 64 61) <| .cons (ab s15 64 23 64 61) <| .cons (ab s14 64 23 64 61) <| .cons (ab s13 64 23 64 61) <|
    .cons (ab s12 64 23 64 61) <| .cons (ab s11 64 23 64 61) <| .cons (ab s10 64 23 64 61) <| .cons (ab s9 64 23 64 61) <|
    .cons (ab s8 64 23 64 61) <| .cons (ab s7 64 23 64 61) <| .cons (ab s6 64 23 64 61) <| .cons (ab s5 64 23 64 61) <|
    .cons (ab cp 16 7 16 13) <| .cons (ab cq 16 7 16 13) <| .cons (ab ik 4 3 8 5) <| .cons (ab mQ 2 1 2 1) <|
    .cons ae <| .cons uV <| .cons uW <| .cons ae <|
    .cons (ab mR 2 1 2 1) <| .cons ae <| .cons (ab kI 2 1 8 5) <| .cons (ab il 4 3 8 5) <|
    .cons (ab cr 16 7 16 13) <| .cons (ab s4 64 23 64 61) <| .cons (ab s3 64 23 64 61) <| .cons (ab s2 64 23 64 61) <|
    .cons (ab s40 32 23 32 29) <| .cons (ab dU 8 7 16 13) <| .cons (ab s39 32 23 32 29) <| .cons (ab s18 32 23 64 61) <|
    .cons (ab s17 32 23 64 61) <| .cons (ab s1 64 23 64 61) <| .cons (ab s0 64 23 64 61) <| .nil
  · decide
lemma oI:ag 64 22 32 31:=by
  apply ah (ms:=u 15 ++ [.both,.down,.down,.down,.both,.up,.up] ++ d 7 ++ u 6)
  · exact .cons (ab s16 64 22 32 31) <| .cons (ab s15 64 22 32 31) <| .cons (ab s14 64 22 32 31) <| .cons (ab s13 64 22 32 31) <|
    .cons (ab s12 64 22 32 31) <| .cons (ab s11 64 22 32 31) <| .cons (ab s10 64 22 32 31) <| .cons (ab s9 64 22 32 31) <|
    .cons (ab s8 64 22 32 31) <| .cons (ab s7 64 22 32 31) <| .cons (ab s6 64 22 32 31) <| .cons (ab s5 64 22 32 31) <|
    .cons (ab cp 16 6 8 7) <| .cons (ab cq 16 6 8 7) <| .cons (ab ik 4 2 4 3) <| .cons ae <|
    .cons (ab rj 2 0 1 0) <| .cons (ab rk 2 0 1 0) <| .cons (ab rl 2 0 1 0) <| .cons ae <|
    .cons uT <| .cons uU <| .cons (ab kI 2 0 4 3) <| .cons (ab il 4 2 4 3) <|
    .cons (ab cr 16 6 8 7) <| .cons (ab s4 64 22 32 31) <| .cons (ab s3 64 22 32 31) <| .cons (ab s2 64 22 32 31) <|
    .cons (ab s40 32 22 16 15) <| .cons (ab dU 8 6 8 7) <| .cons (ab s39 32 22 16 15) <| .cons (ab s18 32 22 32 31) <|
    .cons (ab s17 32 22 32 31) <| .cons (ab s1 64 22 32 31) <| .cons (ab s0 64 22 32 31) <| .nil
  · decide
lemma oH:ag 128 46 32 31:=by
  apply ah (ms:=u 15 ++ [.both,.down,.down,.down,.both,.up,.both] ++ d 7 ++ u 6)
  · exact .cons (ab s16 128 46 32 31) <| .cons (ab s15 128 46 32 31) <| .cons (ab s14 128 46 32 31) <| .cons (ab s13 128 46 32 31) <|
    .cons (ab s12 128 46 32 31) <| .cons (ab s11 128 46 32 31) <| .cons (ab s10 128 46 32 31) <| .cons (ab s9 128 46 32 31) <|
    .cons (ab s8 128 46 32 31) <| .cons (ab s7 128 46 32 31) <| .cons (ab s6 128 46 32 31) <| .cons (ab s5 128 46 32 31) <|
    .cons (ab cp 32 14 8 7) <| .cons (ab cq 32 14 8 7) <| .cons (ab ik 8 6 4 3) <| .cons ae <|
    .cons (ab rj 4 2 1 0) <| .cons (ab rk 4 2 1 0) <| .cons (ab rl 4 2 1 0) <| .cons ae <|
    .cons uS <| .cons ae <| .cons (ab kI 4 2 4 3) <| .cons (ab il 8 6 4 3) <|
    .cons (ab cr 32 14 8 7) <| .cons (ab s4 128 46 32 31) <| .cons (ab s3 128 46 32 31) <| .cons (ab s2 128 46 32 31) <|
    .cons (ab s40 64 46 16 15) <| .cons (ab dU 16 14 8 7) <| .cons (ab s39 64 46 16 15) <| .cons (ab s18 64 46 32 31) <|
    .cons (ab s17 64 46 32 31) <| .cons (ab s1 128 46 32 31) <| .cons (ab s0 128 46 32 31) <| .nil
  · decide
lemma oG:ag 128 47 32 31:=by
  apply ah (ms:=u 16 ++ [.down,.down,.down,.both,.both] ++ d 8 ++ u 6)
  · exact .cons (ab s16 128 47 32 31) <| .cons (ab s15 128 47 32 31) <| .cons (ab s14 128 47 32 31) <| .cons (ab s13 128 47 32 31) <|
    .cons (ab s12 128 47 32 31) <| .cons (ab s11 128 47 32 31) <| .cons (ab s10 128 47 32 31) <| .cons (ab s9 128 47 32 31) <|
    .cons (ab s8 128 47 32 31) <| .cons (ab s7 128 47 32 31) <| .cons (ab s6 128 47 32 31) <| .cons (ab s5 128 47 32 31) <|
    .cons (ab cp 32 15 8 7) <| .cons (ab cq 32 15 8 7) <| .cons (ab ik 8 7 4 3) <| .cons uQ <|
    .cons (ab rj 4 3 1 0) <| .cons (ab rk 4 3 1 0) <| .cons (ab rl 4 3 1 0) <| .cons ae <|
    .cons ae <| .cons uR <| .cons (ab kI 4 3 4 3) <| .cons (ab il 8 7 4 3) <|
    .cons (ab cr 32 15 8 7) <| .cons (ab s4 128 47 32 31) <| .cons (ab s3 128 47 32 31) <| .cons (ab s2 128 47 32 31) <|
    .cons (ab s40 64 47 16 15) <| .cons (ab dU 16 15 8 7) <| .cons (ab s39 64 47 16 15) <| .cons (ab s18 64 47 32 31) <|
    .cons (ab s17 64 47 32 31) <| .cons (ab s1 128 47 32 31) <| .cons (ab s0 128 47 32 31) <| .nil
  · decide
lemma oF:ag 8 3 8 6:=by
  apply ah (ms:=u 18 ++ [.both,.both,.both] ++ d 8 ++ [.both] ++ u 5)
  · exact .cons (ab s16 8 3 8 6) <| .cons (ab s15 8 3 8 6) <| .cons (ab s14 8 3 8 6) <| .cons (ab s13 8 3 8 6) <|
    .cons (ab s12 8 3 8 6) <| .cons (ab s11 8 3 8 6) <| .cons (ab s10 8 3 8 6) <| .cons (ab s9 8 3 8 6) <|
    .cons (ab s8 8 3 8 6) <| .cons (ab s7 8 3 8 6) <| .cons (ab s6 8 3 8 6) <| .cons (ab s5 8 3 8 6) <|
    .cons (ab cp 2 1 2 0) <| .cons (ab cq 2 1 2 0) <| .cons (ab iH 1 0 2 0) <| .cons (ab iI 1 0 2 0) <|
    .cons uO <| .cons uP <| .cons ae <| .cons ae <|
    .cons ae <| .cons (ab iJ 1 0 2 0) <| .cons (ab iK 1 0 2 0) <| .cons (ab iL 1 0 2 0) <|
    .cons (ab cr 2 1 2 0) <| .cons (ab s4 8 3 8 6) <| .cons (ab s3 8 3 8 6) <| .cons (ab s2 8 3 8 6) <|
    .cons (ab s40 4 3 4 2) <| .cons ae <| .cons (ab s39 4 3 4 2) <| .cons (ab s18 4 3 8 6) <|
    .cons (ab s17 4 3 8 6) <| .cons (ab s1 8 3 8 6) <| .cons (ab s0 8 3 8 6) <| .nil
  · decide
lemma oE:ag 16 6 16 14:=by
  apply ah (ms:=u 18 ++ [.both,.both,.both] ++ d 8 ++ [.both] ++ u 5)
  · exact .cons (ab s16 16 6 16 14) <| .cons (ab s15 16 6 16 14) <| .cons (ab s14 16 6 16 14) <| .cons (ab s13 16 6 16 14) <|
    .cons (ab s12 16 6 16 14) <| .cons (ab s11 16 6 16 14) <| .cons (ab s10 16 6 16 14) <| .cons (ab s9 16 6 16 14) <|
    .cons (ab s8 16 6 16 14) <| .cons (ab s7 16 6 16 14) <| .cons (ab s6 16 6 16 14) <| .cons (ab s5 16 6 16 14) <|
    .cons (ab cp 4 2 4 2) <| .cons (ab cq 4 2 4 2) <| .cons (ab iH 2 0 4 2) <| .cons (ab iI 2 0 4 2) <|
    .cons uM <| .cons uN <| .cons ae <| .cons ae <|
    .cons ae <| .cons (ab iJ 2 0 4 2) <| .cons (ab iK 2 0 4 2) <| .cons (ab iL 2 0 4 2) <|
    .cons (ab cr 4 2 4 2) <| .cons (ab s4 16 6 16 14) <| .cons (ab s3 16 6 16 14) <| .cons (ab s2 16 6 16 14) <|
    .cons (ab s40 8 6 8 6) <| .cons ae <| .cons (ab s39 8 6 8 6) <| .cons (ab s18 8 6 16 14) <|
    .cons (ab s17 8 6 16 14) <| .cons (ab s1 16 6 16 14) <| .cons (ab s0 16 6 16 14) <| .nil
  · decide
lemma oD:ag 128 48 64 60:=by
  apply ah (ms:=u 17 ++ [.both,.both,.up,.up] ++ d 8 ++ u 6)
  · exact .cons (ab s16 128 48 64 60) <| .cons (ab s15 128 48 64 60) <| .cons (ab s14 128 48 64 60) <| .cons (ab s13 128 48 64 60) <|
    .cons (ab s12 128 48 64 60) <| .cons (ab s11 128 48 64 60) <| .cons (ab s10 128 48 64 60) <| .cons (ab s9 128 48 64 60) <|
    .cons (ab s8 128 48 64 60) <| .cons (ab s7 128 48 64 60) <| .cons (ab s6 128 48 64 60) <| .cons (ab s5 128 48 64 60) <|
    .cons (ab cp 32 16 16 12) <| .cons (ab cq 32 16 16 12) <| .cons (ab iH 16 0 16 12) <| .cons (ab iI 16 0 16 12) <|
    .cons (ab lR 8 0 1 0) <| .cons ae <| .cons ae <| .cons uK <|
    .cons uL <| .cons (ab iJ 16 0 16 12) <| .cons (ab iK 16 0 16 12) <| .cons (ab iL 16 0 16 12) <|
    .cons (ab cr 32 16 16 12) <| .cons (ab s4 128 48 64 60) <| .cons (ab s3 128 48 64 60) <| .cons (ab s2 128 48 64 60) <|
    .cons (ab s40 64 48 32 28) <| .cons (ab mP 2 0 1 0) <| .cons (ab s39 64 48 32 28) <| .cons (ab s18 64 48 64 60) <|
    .cons (ab s17 64 48 64 60) <| .cons (ab s1 128 48 64 60) <| .cons (ab s0 128 48 64 60) <| .nil
  · decide
lemma oC:ag 128 49 128 120:=by
  apply ah (ms:=u 18 ++ [.both,.up,.both] ++ d 8 ++ u 6)
  · exact .cons (ab s16 128 49 128 120) <| .cons (ab s15 128 49 128 120) <| .cons (ab s14 128 49 128 120) <| .cons (ab s13 128 49 128 120) <|
    .cons (ab s12 128 49 128 120) <| .cons (ab s11 128 49 128 120) <| .cons (ab s10 128 49 128 120) <| .cons (ab s9 128 49 128 120) <|
    .cons (ab s8 128 49 128 120) <| .cons (ab s7 128 49 128 120) <| .cons (ab s6 128 49 128 120) <| .cons (ab s5 128 49 128 120) <|
    .cons (ab cp 32 17 32 24) <| .cons (ab cq 32 17 32 24) <| .cons (ab iH 16 1 32 24) <| .cons (ab iI 16 1 32 24) <|
    .cons (ab lR 8 1 2 0) <| .cons uI <| .cons ae <| .cons uJ <|
    .cons ae <| .cons (ab iJ 16 1 32 24) <| .cons (ab iK 16 1 32 24) <| .cons (ab iL 16 1 32 24) <|
    .cons (ab cr 32 17 32 24) <| .cons (ab s4 128 49 128 120) <| .cons (ab s3 128 49 128 120) <| .cons (ab s2 128 49 128 120) <|
    .cons (ab s40 64 49 64 56) <| .cons (ab mP 2 1 2 0) <| .cons (ab s39 64 49 64 56) <| .cons (ab s18 64 49 128 120) <|
    .cons (ab s17 64 49 128 120) <| .cons (ab s1 128 49 128 120) <| .cons (ab s0 128 49 128 120) <| .nil
  · decide
lemma oB:ag 256 98 256 242:=by
  apply ah (ms:=u 17 ++ [.both,.both,.up,.both] ++ d 8 ++ u 6)
  · exact .cons (ab s16 256 98 256 242) <| .cons (ab s15 256 98 256 242) <| .cons (ab s14 256 98 256 242) <| .cons (ab s13 256 98 256 242) <|
    .cons (ab s12 256 98 256 242) <| .cons (ab s11 256 98 256 242) <| .cons (ab s10 256 98 256 242) <| .cons (ab s9 256 98 256 242) <|
    .cons (ab s8 256 98 256 242) <| .cons (ab s7 256 98 256 242) <| .cons (ab s6 256 98 256 242) <| .cons (ab s5 256 98 256 242) <|
    .cons (ab cp 64 34 64 50) <| .cons (ab cq 64 34 64 50) <| .cons (ab iH 32 2 64 50) <| .cons (ab iI 32 2 64 50) <|
    .cons (ab lR 16 2 4 2) <| .cons ae <| .cons ae <| .cons uH <|
    .cons ae <| .cons (ab iJ 32 2 64 50) <| .cons (ab iK 32 2 64 50) <| .cons (ab iL 32 2 64 50) <|
    .cons (ab cr 64 34 64 50) <| .cons (ab s4 256 98 256 242) <| .cons (ab s3 256 98 256 242) <| .cons (ab s2 256 98 256 242) <|
    .cons (ab s40 128 98 128 114) <| .cons (ab mP 4 2 4 2) <| .cons (ab s39 128 98 128 114) <| .cons (ab s18 128 98 256 242) <|
    .cons (ab s17 128 98 256 242) <| .cons (ab s1 256 98 256 242) <| .cons (ab s0 256 98 256 242) <| .nil
  · decide
lemma oA:ag 256 98 256 243:=by
  apply ah (ms:=u 17 ++ [.down,.down,.both,.both] ++ d 8 ++ u 6)
  · exact .cons (ab s16 256 98 256 243) <| .cons (ab s15 256 98 256 243) <| .cons (ab s14 256 98 256 243) <| .cons (ab s13 256 98 256 243) <|
    .cons (ab s12 256 98 256 243) <| .cons (ab s11 256 98 256 243) <| .cons (ab s10 256 98 256 243) <| .cons (ab s9 256 98 256 243) <|
    .cons (ab s8 256 98 256 243) <| .cons (ab s7 256 98 256 243) <| .cons (ab s6 256 98 256 243) <| .cons (ab s5 256 98 256 243) <|
    .cons (ab cp 64 34 64 51) <| .cons (ab cq 64 34 64 51) <| .cons (ab iH 32 2 64 51) <| .cons (ab iI 32 2 64 51) <|
    .cons (ab lR 16 2 4 3) <| .cons uF <| .cons uG <| .cons ae <|
    .cons ae <| .cons (ab iJ 32 2 64 51) <| .cons (ab iK 32 2 64 51) <| .cons (ab iL 32 2 64 51) <|
    .cons (ab cr 64 34 64 51) <| .cons (ab s4 256 98 256 243) <| .cons (ab s3 256 98 256 243) <| .cons (ab s2 256 98 256 243) <|
    .cons (ab s40 128 98 128 115) <| .cons (ab mP 4 2 4 3) <| .cons (ab s39 128 98 128 115) <| .cons (ab s18 128 98 256 243) <|
    .cons (ab s17 128 98 256 243) <| .cons (ab s1 256 98 256 243) <| .cons (ab s0 256 98 256 243) <| .nil
  · decide
lemma oz:ag 256 99 128 121:=by
  apply ah (ms:=u 17 ++ [.both,.down,.both] ++ d 9 ++ u 6)
  · exact .cons (ab s16 256 99 128 121) <| .cons (ab s15 256 99 128 121) <| .cons (ab s14 256 99 128 121) <| .cons (ab s13 256 99 128 121) <|
    .cons (ab s12 256 99 128 121) <| .cons (ab s11 256 99 128 121) <| .cons (ab s10 256 99 128 121) <| .cons (ab s9 256 99 128 121) <|
    .cons (ab s8 256 99 128 121) <| .cons (ab s7 256 99 128 121) <| .cons (ab s6 256 99 128 121) <| .cons (ab s5 256 99 128 121) <|
    .cons (ab cp 64 35 32 25) <| .cons (ab cq 64 35 32 25) <| .cons (ab iH 32 3 32 25) <| .cons (ab iI 32 3 32 25) <|
    .cons (ab lR 16 3 2 1) <| .cons ae <| .cons uD <| .cons ae <|
    .cons uE <| .cons (ab iJ 32 3 32 25) <| .cons (ab iK 32 3 32 25) <| .cons (ab iL 32 3 32 25) <|
    .cons (ab cr 64 35 32 25) <| .cons (ab s4 256 99 128 121) <| .cons (ab s3 256 99 128 121) <| .cons (ab s2 256 99 128 121) <|
    .cons (ab s40 128 99 64 57) <| .cons (ab mP 4 3 2 1) <| .cons (ab s39 128 99 64 57) <| .cons (ab s18 128 99 128 121) <|
    .cons (ab s17 128 99 128 121) <| .cons (ab s1 256 99 128 121) <| .cons (ab s0 256 99 128 121) <| .nil
  · decide
lemma oy:ag 64 25 64 60:=by
  apply ah (ms:=u 17 ++ [.both,.both,.both] ++ d 9 ++ [.both] ++ u 5)
  · exact .cons (ab s16 64 25 64 60) <| .cons (ab s15 64 25 64 60) <| .cons (ab s14 64 25 64 60) <| .cons (ab s13 64 25 64 60) <|
    .cons (ab s12 64 25 64 60) <| .cons (ab s11 64 25 64 60) <| .cons (ab s10 64 25 64 60) <| .cons (ab s9 64 25 64 60) <|
    .cons (ab s8 64 25 64 60) <| .cons (ab s7 64 25 64 60) <| .cons (ab s6 64 25 64 60) <| .cons (ab s5 64 25 64 60) <|
    .cons (ab cp 16 9 16 12) <| .cons (ab cq 16 9 16 12) <| .cons (ab iH 8 1 16 12) <| .cons (ab iI 8 1 16 12) <|
    .cons (ab lR 4 1 1 0) <| .cons ae <| .cons ae <| .cons ae <|
    .cons uC <| .cons (ab iJ 8 1 16 12) <| .cons (ab iK 8 1 16 12) <| .cons (ab iL 8 1 16 12) <|
    .cons (ab cr 16 9 16 12) <| .cons (ab s4 64 25 64 60) <| .cons (ab s3 64 25 64 60) <| .cons (ab s2 64 25 64 60) <|
    .cons (ab s40 32 25 32 28) <| .cons ae <| .cons (ab s39 32 25 32 28) <| .cons (ab s18 32 25 64 60) <|
    .cons (ab s17 32 25 64 60) <| .cons (ab s1 64 25 64 60) <| .cons (ab s0 64 25 64 60) <| .nil
  · decide
lemma ox:ag 32 13 64 60:=by
  apply ah (ms:=u 17 ++ [.both,.both] ++ d 11 ++ u 5)
  · exact .cons (ab s16 32 13 64 60) <| .cons (ab s15 32 13 64 60) <| .cons (ab s14 32 13 64 60) <| .cons (ab s13 32 13 64 60) <|
    .cons (ab s12 32 13 64 60) <| .cons (ab s11 32 13 64 60) <| .cons (ab s10 32 13 64 60) <| .cons (ab s9 32 13 64 60) <|
    .cons (ab s8 32 13 64 60) <| .cons (ab s7 32 13 64 60) <| .cons (ab s6 32 13 64 60) <| .cons (ab s5 32 13 64 60) <|
    .cons (ab cp 8 5 16 12) <| .cons (ab cq 8 5 16 12) <| .cons (ab iH 4 1 16 12) <| .cons (ab iI 4 1 16 12) <|
    .cons (ab lR 2 1 1 0) <| .cons ae <| .cons ae <| .cons uz <|
    .cons uA <| .cons (ab iJ 4 1 16 12) <| .cons (ab iK 4 1 16 12) <| .cons (ab iL 4 1 16 12) <|
    .cons (ab cr 8 5 16 12) <| .cons (ab s4 32 13 64 60) <| .cons (ab s3 32 13 64 60) <| .cons (ab s2 32 13 64 60) <|
    .cons (ab s40 16 13 32 28) <| .cons uB <| .cons (ab s39 16 13 32 28) <| .cons (ab s18 16 13 64 60) <|
    .cons (ab s17 16 13 64 60) <| .cons (ab s1 32 13 64 60) <| .cons (ab s0 32 13 64 60) <| .nil
  · decide
lemma ow:ag 16 6 64 61:=by
  apply ah (ms:=u 16 ++ [.both,.down,.down,.both,.both] ++ d 8 ++ [.both] ++ u 5)
  · exact .cons (ab s16 16 6 64 61) <| .cons (ab s15 16 6 64 61) <| .cons (ab s14 16 6 64 61) <| .cons (ab s13 16 6 64 61) <|
    .cons (ab s12 16 6 64 61) <| .cons (ab s11 16 6 64 61) <| .cons (ab s10 16 6 64 61) <| .cons (ab s9 16 6 64 61) <|
    .cons (ab s8 16 6 64 61) <| .cons (ab s7 16 6 64 61) <| .cons (ab s6 16 6 64 61) <| .cons (ab s5 16 6 64 61) <|
    .cons (ab cp 4 2 16 13) <| .cons (ab cq 4 2 16 13) <| .cons (ab iH 2 0 16 13) <| .cons (ab iI 2 0 16 13) <|
    .cons ae <| .cons ux <| .cons uy <| .cons ae <|
    .cons ae <| .cons (ab iJ 2 0 16 13) <| .cons (ab iK 2 0 16 13) <| .cons (ab iL 2 0 16 13) <|
    .cons (ab cr 4 2 16 13) <| .cons (ab s4 16 6 64 61) <| .cons (ab s3 16 6 64 61) <| .cons (ab s2 16 6 64 61) <|
    .cons (ab s40 8 6 32 29) <| .cons ae <| .cons (ab s39 8 6 32 29) <| .cons (ab s18 8 6 64 61) <|
    .cons (ab s17 8 6 64 61) <| .cons (ab s1 16 6 64 61) <| .cons (ab s0 16 6 64 61) <| .nil
  · decide
lemma ov:ag 16 6 32 31:=by
  apply ah (ms:=u 16 ++ [.both,.down,.down,.down,.both] ++ d 8 ++ [.both] ++ u 5)
  · exact .cons (ab s16 16 6 32 31) <| .cons (ab s15 16 6 32 31) <| .cons (ab s14 16 6 32 31) <| .cons (ab s13 16 6 32 31) <|
    .cons (ab s12 16 6 32 31) <| .cons (ab s11 16 6 32 31) <| .cons (ab s10 16 6 32 31) <| .cons (ab s9 16 6 32 31) <|
    .cons (ab s8 16 6 32 31) <| .cons (ab s7 16 6 32 31) <| .cons (ab s6 16 6 32 31) <| .cons (ab s5 16 6 32 31) <|
    .cons (ab cp 4 2 8 7) <| .cons (ab cq 4 2 8 7) <| .cons (ab iH 2 0 8 7) <| .cons (ab iI 2 0 8 7) <|
    .cons ae <| .cons uu <| .cons uv <| .cons uw <|
    .cons ae <| .cons (ab iJ 2 0 8 7) <| .cons (ab iK 2 0 8 7) <| .cons (ab iL 2 0 8 7) <|
    .cons (ab cr 4 2 8 7) <| .cons (ab s4 16 6 32 31) <| .cons (ab s3 16 6 32 31) <| .cons (ab s2 16 6 32 31) <|
    .cons (ab s40 8 6 16 15) <| .cons ae <| .cons (ab s39 8 6 16 15) <| .cons (ab s18 8 6 32 31) <|
    .cons (ab s17 8 6 32 31) <| .cons (ab s1 16 6 32 31) <| .cons (ab s0 16 6 32 31) <| .nil
  · decide
lemma ou:ag 16 7 8 7:=by
  apply ah (ms:=u 16 ++ [.both,.both,.both] ++ d 11 ++ u 5)
  · exact .cons (ab s16 16 7 8 7) <| .cons (ab s15 16 7 8 7) <| .cons (ab s14 16 7 8 7) <| .cons (ab s13 16 7 8 7) <|
    .cons (ab s12 16 7 8 7) <| .cons (ab s11 16 7 8 7) <| .cons (ab s10 16 7 8 7) <| .cons (ab s9 16 7 8 7) <|
    .cons (ab s8 16 7 8 7) <| .cons (ab s7 16 7 8 7) <| .cons (ab s6 16 7 8 7) <| .cons (ab s5 16 7 8 7) <|
    .cons (ab cp 4 3 2 1) <| .cons (ab cq 4 3 2 1) <| .cons (ab iH 2 1 2 1) <| .cons (ab iI 2 1 2 1) <|
    .cons ae <| .cons ae <| .cons ae <| .cons ur <|
    .cons us <| .cons (ab iJ 2 1 2 1) <| .cons (ab iK 2 1 2 1) <| .cons (ab iL 2 1 2 1) <|
    .cons (ab cr 4 3 2 1) <| .cons (ab s4 16 7 8 7) <| .cons (ab s3 16 7 8 7) <| .cons (ab s2 16 7 8 7) <|
    .cons (ab s40 8 7 4 3) <| .cons ut <| .cons (ab s39 8 7 4 3) <| .cons (ab s18 8 7 8 7) <|
    .cons (ab s17 8 7 8 7) <| .cons (ab s1 16 7 8 7) <| .cons (ab s0 16 7 8 7) <| .nil
  · decide
lemma nM:ag 32 16 2 0:=by
  apply ah (ms:=u 20 ++ [.both] ++ d 9 ++ [.both] ++ u 4)
  · exact .cons (ab s16 32 16 2 0) <| .cons (ab s15 32 16 2 0) <| .cons (ab s14 32 16 2 0) <| .cons (ab s13 32 16 2 0) <|
    .cons (ab s12 32 16 2 0) <| .cons (ab s11 32 16 2 0) <| .cons (ab s10 32 16 2 0) <| .cons (ab s9 32 16 2 0) <|
    .cons (ab s8 32 16 2 0) <| .cons (ab s7 32 16 2 0) <| .cons (ab s6 32 16 2 0) <| .cons (ab s5 32 16 2 0) <|
    .cons (ab ky 16 0 2 0) <| .cons (ab kz 16 0 2 0) <| .cons (ab kA 16 0 2 0) <| .cons (ab kB 16 0 2 0) <|
    .cons (ab mz 8 0 2 0) <| .cons (ab mO 8 0 1 0) <| .cons (ab rh 4 0 1 0) <| .cons uo <|
    .cons ae <| .cons (ab kC 16 0 2 0) <| .cons (ab kD 16 0 2 0) <| .cons (ab kE 16 0 2 0) <|
    .cons (ab kF 16 0 2 0) <| .cons (ab s4 32 16 2 0) <| .cons (ab s3 32 16 2 0) <| .cons (ab s2 32 16 2 0) <|
    .cons (ab kG 16 0 2 0) <| .cons (ab kH 16 0 2 0) <| .cons ae <| .cons uq <|
    .cons (ab ri 4 0 1 0) <| .cons (ab s1 32 16 2 0) <| .cons (ab s0 32 16 2 0) <| .nil
  · decide
lemma nL:ag 32 17 2 0:=by
  apply ah (ms:=u 19 ++ [.both] ++ d 10 ++ [.both,.both,.up,.up,.up])
  · exact .cons (ab s16 32 17 2 0) <| .cons (ab s15 32 17 2 0) <| .cons (ab s14 32 17 2 0) <| .cons (ab s13 32 17 2 0) <|
    .cons (ab s12 32 17 2 0) <| .cons (ab s11 32 17 2 0) <| .cons (ab s10 32 17 2 0) <| .cons (ab s9 32 17 2 0) <|
    .cons (ab s8 32 17 2 0) <| .cons (ab s7 32 17 2 0) <| .cons (ab s6 32 17 2 0) <| .cons (ab s5 32 17 2 0) <|
    .cons (ab ky 16 1 2 0) <| .cons (ab kz 16 1 2 0) <| .cons (ab kA 16 1 2 0) <| .cons (ab kB 16 1 2 0) <|
    .cons (ab mz 8 1 2 0) <| .cons (ab mO 8 1 1 0) <| .cons (ab rh 4 1 1 0) <| .cons ae <|
    .cons un <| .cons (ab kC 16 1 2 0) <| .cons (ab kD 16 1 2 0) <| .cons (ab kE 16 1 2 0) <|
    .cons (ab kF 16 1 2 0) <| .cons (ab s4 32 17 2 0) <| .cons (ab s3 32 17 2 0) <| .cons (ab s2 32 17 2 0) <|
    .cons (ab kG 16 1 2 0) <| .cons (ab kH 16 1 2 0) <| .cons ae <| .cons ae <|
    .cons (ab ri 4 1 1 0) <| .cons (ab s1 32 17 2 0) <| .cons (ab s0 32 17 2 0) <| .nil
  · decide
lemma nK:ag 16 9 2 0:=by
  apply ah (ms:=u 19 ++ [.both] ++ d 10 ++ [.both,.both,.up,.up,.up])
  · exact .cons (ab s16 16 9 2 0) <| .cons (ab s15 16 9 2 0) <| .cons (ab s14 16 9 2 0) <| .cons (ab s13 16 9 2 0) <|
    .cons (ab s12 16 9 2 0) <| .cons (ab s11 16 9 2 0) <| .cons (ab s10 16 9 2 0) <| .cons (ab s9 16 9 2 0) <|
    .cons (ab s8 16 9 2 0) <| .cons (ab s7 16 9 2 0) <| .cons (ab s6 16 9 2 0) <| .cons (ab s5 16 9 2 0) <|
    .cons (ab ky 8 1 2 0) <| .cons (ab kz 8 1 2 0) <| .cons (ab kA 8 1 2 0) <| .cons (ab kB 8 1 2 0) <|
    .cons (ab mz 4 1 2 0) <| .cons (ab mO 4 1 1 0) <| .cons (ab rh 2 1 1 0) <| .cons ae <|
    .cons um <| .cons (ab kC 8 1 2 0) <| .cons (ab kD 8 1 2 0) <| .cons (ab kE 8 1 2 0) <|
    .cons (ab kF 8 1 2 0) <| .cons (ab s4 16 9 2 0) <| .cons (ab s3 16 9 2 0) <| .cons (ab s2 16 9 2 0) <|
    .cons (ab kG 8 1 2 0) <| .cons (ab kH 8 1 2 0) <| .cons ae <| .cons ae <|
    .cons (ab ri 2 1 1 0) <| .cons (ab s1 16 9 2 0) <| .cons (ab s0 16 9 2 0) <| .nil
  · decide
lemma nJ:ag 16 10 2 0:=by
  apply ah (ms:=u 18 ++ [.both,.both] ++ d 11 ++ [.both,.up,.up,.up])
  · exact .cons (ab s16 16 10 2 0) <| .cons (ab s15 16 10 2 0) <| .cons (ab s14 16 10 2 0) <| .cons (ab s13 16 10 2 0) <|
    .cons (ab s12 16 10 2 0) <| .cons (ab s11 16 10 2 0) <| .cons (ab s10 16 10 2 0) <| .cons (ab s9 16 10 2 0) <|
    .cons (ab s8 16 10 2 0) <| .cons (ab s7 16 10 2 0) <| .cons (ab s6 16 10 2 0) <| .cons (ab s5 16 10 2 0) <|
    .cons (ab ky 8 2 2 0) <| .cons (ab kz 8 2 2 0) <| .cons (ab kA 8 2 2 0) <| .cons (ab kB 8 2 2 0) <|
    .cons (ab mz 4 2 2 0) <| .cons (ab mO 4 2 1 0) <| .cons ae <| .cons ae <|
    .cons (ab sK 2 0 1 0) <| .cons (ab kC 8 2 2 0) <| .cons (ab kD 8 2 2 0) <| .cons (ab kE 8 2 2 0) <|
    .cons (ab kF 8 2 2 0) <| .cons (ab s4 16 10 2 0) <| .cons (ab s3 16 10 2 0) <| .cons (ab s2 16 10 2 0) <|
    .cons (ab kG 8 2 2 0) <| .cons (ab kH 8 2 2 0) <| .cons (ab sL 2 0 1 0) <| .cons ae <|
    .cons ul <| .cons (ab s1 16 10 2 0) <| .cons (ab s0 16 10 2 0) <| .nil
  · decide
lemma nI:ag 16 11 2 0:=by
  apply ah (ms:=u 18 ++ [.both] ++ d 12 ++ [.both,.both,.up,.up])
  · exact .cons (ab s16 16 11 2 0) <| .cons (ab s15 16 11 2 0) <| .cons (ab s14 16 11 2 0) <| .cons (ab s13 16 11 2 0) <|
    .cons (ab s12 16 11 2 0) <| .cons (ab s11 16 11 2 0) <| .cons (ab s10 16 11 2 0) <| .cons (ab s9 16 11 2 0) <|
    .cons (ab s8 16 11 2 0) <| .cons (ab s7 16 11 2 0) <| .cons (ab s6 16 11 2 0) <| .cons (ab s5 16 11 2 0) <|
    .cons (ab ky 8 3 2 0) <| .cons (ab kz 8 3 2 0) <| .cons (ab kA 8 3 2 0) <| .cons (ab kB 8 3 2 0) <|
    .cons (ab mz 4 3 2 0) <| .cons (ab mO 4 3 1 0) <| .cons ae <| .cons uk <|
    .cons (ab sK 2 1 1 0) <| .cons (ab kC 8 3 2 0) <| .cons (ab kD 8 3 2 0) <| .cons (ab kE 8 3 2 0) <|
    .cons (ab kF 8 3 2 0) <| .cons (ab s4 16 11 2 0) <| .cons (ab s3 16 11 2 0) <| .cons (ab s2 16 11 2 0) <|
    .cons (ab kG 8 3 2 0) <| .cons (ab kH 8 3 2 0) <| .cons (ab sL 2 1 1 0) <| .cons ae <|
    .cons ae <| .cons (ab s1 16 11 2 0) <| .cons (ab s0 16 11 2 0) <| .nil
  · decide
lemma nH:ag 4 2 2 1:=by
  apply ah (ms:=u 17 ++ [.both,.both,.both] ++ d 10 ++ [.both] ++ u 4)
  · exact .cons (ab s16 4 2 2 1) <| .cons (ab s15 4 2 2 1) <| .cons (ab s14 4 2 2 1) <| .cons (ab s13 4 2 2 1) <|
    .cons (ab s12 4 2 2 1) <| .cons (ab s11 4 2 2 1) <| .cons (ab s10 4 2 2 1) <| .cons (ab s9 4 2 2 1) <|
    .cons (ab s8 4 2 2 1) <| .cons (ab s7 4 2 2 1) <| .cons (ab s6 4 2 2 1) <| .cons (ab s5 4 2 2 1) <|
    .cons (ab ky 2 0 2 1) <| .cons (ab kz 2 0 2 1) <| .cons (ab kA 2 0 2 1) <| .cons (ab kB 2 0 2 1) <|
    .cons (ab mz 1 0 2 1) <| .cons ae <| .cons ae <| .cons ae <|
    .cons ug <| .cons (ab kC 2 0 2 1) <| .cons (ab kD 2 0 2 1) <| .cons (ab kE 2 0 2 1) <|
    .cons (ab kF 2 0 2 1) <| .cons (ab s4 4 2 2 1) <| .cons (ab s3 4 2 2 1) <| .cons (ab s2 4 2 2 1) <|
    .cons (ab kG 2 0 2 1) <| .cons (ab kH 2 0 2 1) <| .cons ae <| .cons uh <|
    .cons uj <| .cons (ab s1 4 2 2 1) <| .cons (ab s0 4 2 2 1) <| .nil
  · decide
lemma nG:ag 8 6 2 0:=by
  apply ah (ms:=u 17 ++ [.both] ++ d 13 ++ [.both,.both,.up,.up])
  · exact .cons (ab s16 8 6 2 0) <| .cons (ab s15 8 6 2 0) <| .cons (ab s14 8 6 2 0) <| .cons (ab s13 8 6 2 0) <|
    .cons (ab s12 8 6 2 0) <| .cons (ab s11 8 6 2 0) <| .cons (ab s10 8 6 2 0) <| .cons (ab s9 8 6 2 0) <|
    .cons (ab s8 8 6 2 0) <| .cons (ab s7 8 6 2 0) <| .cons (ab s6 8 6 2 0) <| .cons (ab s5 8 6 2 0) <|
    .cons (ab ky 4 2 2 0) <| .cons (ab kz 4 2 2 0) <| .cons (ab kA 4 2 2 0) <| .cons (ab kB 4 2 2 0) <|
    .cons uf <| .cons ae <| .cons (ab qZ 2 0 2 0) <| .cons (ab rd 2 0 2 0) <|
    .cons (ab rf 2 0 2 0) <| .cons (ab kC 4 2 2 0) <| .cons (ab kD 4 2 2 0) <| .cons (ab kE 4 2 2 0) <|
    .cons (ab kF 4 2 2 0) <| .cons (ab s4 8 6 2 0) <| .cons (ab s3 8 6 2 0) <| .cons (ab s2 8 6 2 0) <|
    .cons (ab kG 4 2 2 0) <| .cons (ab kH 4 2 2 0) <| .cons (ab rg 2 0 2 0) <| .cons ae <|
    .cons ae <| .cons (ab s1 8 6 2 0) <| .cons (ab s0 8 6 2 0) <| .nil
  · decide
lemma nF:ag 8 6 2 1:=by
  apply ah (ms:=u 16 ++ [.both,.both] ++ d 13 ++ [.both,.up,.up,.up])
  · exact .cons (ab s16 8 6 2 1) <| .cons (ab s15 8 6 2 1) <| .cons (ab s14 8 6 2 1) <| .cons (ab s13 8 6 2 1) <|
    .cons (ab s12 8 6 2 1) <| .cons (ab s11 8 6 2 1) <| .cons (ab s10 8 6 2 1) <| .cons (ab s9 8 6 2 1) <|
    .cons (ab s8 8 6 2 1) <| .cons (ab s7 8 6 2 1) <| .cons (ab s6 8 6 2 1) <| .cons (ab s5 8 6 2 1) <|
    .cons (ab ky 4 2 2 1) <| .cons (ab kz 4 2 2 1) <| .cons (ab kA 4 2 2 1) <| .cons (ab kB 4 2 2 1) <|
    .cons ae <| .cons ae <| .cons (ab qZ 2 0 2 1) <| .cons (ab rd 2 0 2 1) <|
    .cons (ab rf 2 0 2 1) <| .cons (ab kC 4 2 2 1) <| .cons (ab kD 4 2 2 1) <| .cons (ab kE 4 2 2 1) <|
    .cons (ab kF 4 2 2 1) <| .cons (ab s4 8 6 2 1) <| .cons (ab s3 8 6 2 1) <| .cons (ab s2 8 6 2 1) <|
    .cons (ab kG 4 2 2 1) <| .cons (ab kH 4 2 2 1) <| .cons (ab rg 2 0 2 1) <| .cons ae <|
    .cons ue <| .cons (ab s1 8 6 2 1) <| .cons (ab s0 8 6 2 1) <| .nil
  · decide
lemma nE:ag 8 7 1 0:=by
  apply ah (ms:=u 16 ++ [.both] ++ d 15 ++ [.both,.up,.up])
  · exact .cons (ab s16 8 7 1 0) <| .cons (ab s15 8 7 1 0) <| .cons (ab s14 8 7 1 0) <| .cons (ab s13 8 7 1 0) <|
    .cons (ab s12 8 7 1 0) <| .cons (ab s11 8 7 1 0) <| .cons (ab s10 8 7 1 0) <| .cons (ab s9 8 7 1 0) <|
    .cons (ab s8 8 7 1 0) <| .cons (ab s7 8 7 1 0) <| .cons (ab s6 8 7 1 0) <| .cons (ab s5 8 7 1 0) <|
    .cons (ab ky 4 3 1 0) <| .cons (ab kz 4 3 1 0) <| .cons (ab kA 4 3 1 0) <| .cons (ab kB 4 3 1 0) <|
    .cons ae <| .cons uc <| .cons (ab qZ 2 1 1 0) <| .cons (ab rd 2 1 1 0) <|
    .cons (ab rf 2 1 1 0) <| .cons (ab kC 4 3 1 0) <| .cons (ab kD 4 3 1 0) <| .cons (ab kE 4 3 1 0) <|
    .cons (ab kF 4 3 1 0) <| .cons (ab s4 8 7 1 0) <| .cons (ab s3 8 7 1 0) <| .cons (ab s2 8 7 1 0) <|
    .cons (ab kG 4 3 1 0) <| .cons (ab kH 4 3 1 0) <| .cons (ab rg 2 1 1 0) <| .cons ud <|
    .cons ae <| .cons (ab s1 8 7 1 0) <| .cons (ab s0 8 7 1 0) <| .nil
  · decide
lemma gd0:ag 4 1 2 0:=aR _ _ _ _ se sd
lemma gd1:ag 2 0 2 0:=aR _ _ _ _ sf gd0
lemma gd2:ag 4 1 4 2:=aR _ _ _ _ sb sa
lemma gd3:ag 2 0 4 2:=aR _ _ _ _ sc gd2
lemma gd4:ag 32 0 128 103:=aR _ _ _ _ rW qi
lemma gd5:ag 32 0 64 51:=aI _ _ _ _ rX gd4
lemma gd6:ag 16 0 64 51:=aR _ _ _ _ gd5 qh
lemma gd7:ag 16 0 32 25:=aI _ _ _ _ rY gd6
lemma gd8:ag 8 0 32 25:=aR _ _ _ _ gd7 qg
lemma gd9:ag 8 0 16 12:=aI _ _ _ _ rZ gd8
lemma zh:ag 32 1 128 105:=aR _ _ _ _ qd qc
lemma zg:ag 32 1 64 52:=aI _ _ _ _ qe zh
lemma zf:ag 16 0 64 52:=aR _ _ _ _ qf zg
lemma ze:ag 16 0 64 53:=aR _ _ _ _ qb qa
lemma zd:ag 16 0 32 26:=aI _ _ _ _ zf ze
lemma zc:ag 32 2 128 107:=aR _ _ _ _ pX pW
lemma zb:ag 32 2 64 53:=aI _ _ _ _ pY zc
lemma za:ag 16 1 64 53:=aR _ _ _ _ zb pV
lemma yZ:ag 16 1 32 26:=aI _ _ _ _ pZ za
lemma yY:ag 8 0 32 26:=aR _ _ _ _ zd yZ
lemma yX:ag 32 3 128 109:=aR _ _ _ _ pR pQ
lemma yW:ag 32 3 64 54:=aI _ _ _ _ pS yX
lemma yV:ag 16 1 64 54:=aR _ _ _ _ pT yW
lemma yU:ag 16 1 64 55:=aR _ _ _ _ pP pO
lemma yT:ag 16 1 32 27:=aI _ _ _ _ yV yU
lemma yS:ag 8 0 32 27:=aR _ _ _ _ pU yT
lemma yR:ag 8 0 16 13:=aI _ _ _ _ yY yS
lemma yQ:ag 8 0 8 6:=aI _ _ _ _ gd9 yR
lemma yP:ag 16 1 16 14:=aI _ _ _ _ pM pL
lemma yO:ag 8 0 16 14:=aR _ _ _ _ pN yP
lemma yN:ag 8 0 16 15:=aI _ _ _ _ pK pJ
lemma yM:ag 8 0 8 7:=aI _ _ _ _ yO yN
lemma yL:ag 8 0 4 3:=aI _ _ _ _ yQ yM
lemma yK:ag 32 4 128 111:=aR _ _ _ _ pE pD
lemma yJ:ag 32 4 64 55:=aI _ _ _ _ pF yK
lemma yI:ag 16 2 64 55:=aR _ _ _ _ yJ pC
lemma yH:ag 16 2 32 27:=aI _ _ _ _ pG yI
lemma yG:ag 16 2 16 13:=aI _ _ _ _ pH yH
lemma yF:ag 16 2 8 6:=aI _ _ _ _ pI yG
lemma yE:ag 8 1 8 6:=aR _ _ _ _ yF pB
lemma yD:ag 64 11 128 113:=aI _ _ _ _ px pw
lemma yC:ag 32 5 128 113:=aR _ _ _ _ py yD
lemma yB:ag 32 5 64 56:=aI _ _ _ _ pz yC
lemma yA:ag 16 2 64 56:=aR _ _ _ _ pA yB
lemma yz:ag 16 2 64 57:=aR _ _ _ _ pv pu
lemma yy:ag 16 2 32 28:=aI _ _ _ _ yA yz
lemma yx:ag 16 2 16 14:=aI _ _ _ _ yy pt
lemma yw:ag 32 6 64 57:=aI _ _ _ _ pr pq
lemma yv:ag 32 6 32 28:=aI _ _ _ _ ps yw
lemma yu:ag 32 6 16 14:=aI _ _ _ _ yv pp
lemma yt:ag 64 15 32 29:=aI _ _ _ _ pm pl
lemma ys:ag 32 7 32 29:=aR _ _ _ _ pn yt
lemma yr:ag 32 7 16 14:=aI _ _ _ _ po ys
lemma yq:ag 16 3 16 14:=aR _ _ _ _ yu yr
lemma yp:ag 8 1 16 14:=aR _ _ _ _ yx yq
lemma yo:ag 32 5 16 15:=aI _ _ _ _ pj pi
lemma yn:ag 16 2 16 15:=aR _ _ _ _ pk yo
lemma ym:ag 8 1 16 15:=aR _ _ _ _ yn ph
lemma yl:ag 8 1 8 7:=aI _ _ _ _ yp ym
lemma yk:ag 8 1 4 3:=aI _ _ _ _ yE yl
lemma yj:ag 4 0 4 3:=aR _ _ _ _ yL yk
lemma yi:ag 32 8 64 59:=aI _ _ _ _ pd oZ
lemma yh:ag 16 4 64 59:=aR _ _ _ _ yi oY
lemma yg:ag 16 4 32 29:=aI _ _ _ _ pe yh
lemma yf:ag 16 4 16 14:=aI _ _ _ _ pf yg
lemma ye:ag 32 9 64 60:=aI _ _ _ _ oW oV
lemma yd:ag 16 4 64 60:=aR _ _ _ _ oX ye
lemma yc:ag 16 4 32 30:=aI _ _ _ _ yd oU
lemma yb:ag 16 4 16 15:=aI _ _ _ _ yc oT
lemma ya:ag 16 4 8 7:=aI _ _ _ _ yf yb
lemma xZ:ag 32 10 32 30:=aI _ _ _ _ oR oQ
lemma xY:ag 32 10 16 15:=aI _ _ _ _ xZ oP
lemma xX:ag 32 10 8 7:=aI _ _ _ _ oS xY
lemma xW:ag 64 22 64 60:=aI _ _ _ _ oN oM
lemma xV:ag 64 22 32 30:=aI _ _ _ _ xW oL
lemma xU:ag 64 23 32 30:=aI _ _ _ _ oK oJ
lemma xT:ag 32 11 32 30:=aR _ _ _ _ xV xU
lemma xS:ag 64 23 32 31:=aR _ _ _ _ oH oG
lemma xR:ag 32 11 32 31:=aR _ _ _ _ oI xS
lemma xQ:ag 32 11 16 15:=aI _ _ _ _ xT xR
lemma xP:ag 32 11 8 7:=aI _ _ _ _ oO xQ
lemma xO:ag 16 5 8 7:=aR _ _ _ _ xX xP
lemma xN:ag 8 2 8 7:=aR _ _ _ _ ya xO
lemma xM:ag 8 2 4 3:=aI _ _ _ _ pg xN
lemma xL:ag 256 98 128 121:=aI _ _ _ _ oB oA
lemma xK:ag 128 49 128 121:=aR _ _ _ _ xL oz
lemma xJ:ag 128 49 64 60:=aI _ _ _ _ oC xK
lemma xI:ag 64 24 64 60:=aR _ _ _ _ oD xJ
lemma xH:ag 32 12 64 60:=aR _ _ _ _ xI oy
lemma xG:ag 16 6 64 60:=aR _ _ _ _ xH ox
lemma xF:ag 16 6 32 30:=aI _ _ _ _ xG ow
lemma xE:ag 16 6 16 15:=aI _ _ _ _ xF ov
lemma xD:ag 16 6 8 7:=aI _ _ _ _ oE xE
lemma xC:ag 8 3 8 7:=aR _ _ _ _ xD ou
lemma xB:ag 8 3 4 3:=aI _ _ _ _ oF xC
lemma xA:ag 4 1 4 3:=aR _ _ _ _ xM xB
lemma xz:ag 2 0 4 3:=aR _ _ _ _ yj xA
lemma xy:ag 2 0 2 1:=aI _ _ _ _ gd3 xz
lemma xx:ag 2 0 1 0:=aI _ _ _ _ gd1 xy
lemma xw:ag 16 8 2 0:=aR _ _ _ _ nM nL
lemma tO:ag 8 4 2 0:=aR _ _ _ _ xw nK
lemma tN:ag 8 5 2 0:=aR _ _ _ _ nJ nI
lemma tM:ag 4 2 2 0:=aR _ _ _ _ tO tN
lemma tL:ag 4 2 1 0:=aI _ _ _ _ tM nH
lemma tK:ag 8 6 1 0:=aI _ _ _ _ nG nF
lemma tJ:ag 4 3 1 0:=aR _ _ _ _ tK nE
lemma tI:ag 2 1 1 0:=aR _ _ _ _ tL tJ
lemma tH:ag 1 0 1 0:=aR _ _ _ _ xx tI
lemma lE:sJ gJ:=nN tH
open Polynomial
noncomputable def pack (f:Fin 35->ℝ):Polynomial ℝ:=
  ∑ i:Fin 35,Polynomial.monomial (i:ℕ) (f i)
lemma iX (f:Fin 35->ℝ) (i:Fin 35):(pack f).coeff i = f i:=by
  classical
  simp only [pack,finsetSum_coeff,coeff_monomial]
  simp [← Fin.ext_iff]
lemma iC (f:Fin 35->ℝ) (hf:f 34 ≠ 0):(pack f).degree = 34:=by
  apply le_antisymm
  · apply (degree_le_iff_coeff_zero _ _).mpr; intro n hn
    have hn':34 < n:=by exact_mod_cast hn
    simp only [pack,finsetSum_coeff,coeff_monomial]
    apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
  · apply le_degree_of_ne_zero
    change (pack f).coeff ((34:Fin 35):ℕ) ≠ 0
    simpa only [iX] using hf
lemma mB (f:Fin 35->ℝ) (x:ℝ):(pack f).eval x = ∑ i,f i*x^(i:ℕ):=by
  simp [pack,eval_finsetSum,eval_monomial]
lemma iW (f:Fin 35->ℝ) (hf:f 34 ≠ 0) :
    (pack f).coeffList = (List.ofFn f).reverse:=by
  rw [coeffList,iC f hf,List.map_reverse]; congr 1
  apply List.ext_getElem
  · simp
  · intro n hn₁ hn₂; simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    apply iX f ⟨n,by simpa using hn₂⟩
lemma cH {α:Type*} (s:Set α) (P:Polynomial ℝ) (f:α->ℝ)
    (hP:P ≠ 0) (hm:∀ x ∈ s,0 < f x/\P.eval (f x) = 0) (hi:Set.InjOn f s) :
    s.encard ≤ (P.roots.countP (0 < ·):ℕ):=by
  classical
  let m:=P.roots.filter (0 < ·)
  have xa:Set.MapsTo f s (m.toFinset:Set ℝ):=by
    intro x hx; obtain ⟨hp,he⟩:=hm x hx
    simp [m,Polynomial.mem_roots hP,Polynomial.IsRoot,he,hp]
  calc s.encard ≤ (m.toFinset:Set ℝ).encard:=Set.encard_le_encard_of_injOn xa hi
    _ = ↑m.toFinset.card:=Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (m.card:ℕ):=by exact_mod_cast m.toFinset_card_le
    _ = _:=by rw [Multiset.countP_eq_card_filter]
noncomputable def eliminant (L M:ℝ):Polynomial ℝ:=pack (lb L M)
lemma jm (L M:ℝ):lb L M 34 ≠ 0:=by change 32*(4:ℝ) ≠ 0; norm_num
lemma hY (L M:ℝ):eliminant L M ≠ 0:=by
  have hd:=iC _ (jm L M)
  intro hz; change pack _ = 0 at hz; rw [hz] at hd; simp at hd
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
lemma gd (L M t:ℝ):(eliminant L M).eval t = 32*mb (t+1) L M:=by
  rw [eliminant,mB]
  norm_num [Fin.sum_univ_succ,lb,cf0,cf1,cf2,cf3,cf4,cf5,cf6,cf7,cf8,cf9,qH,qG,qF,qE,qD,qC,qB,qA,qz,qy,qx,qw,qv,qu,qt,qs,qr,qq,qp,qo,qn,qm,ql,qk,qj,mb,b50,b40,b31,b30,b22,b21,b20,b12,b11,b10,b03,b02,b01,b00]; grobner
def fn {R:Type*} [CommRing R] (L u:R):R:= -8*L*u^4+32*L+u^6+4*u^4+8*u^3
def cZ {R:Type*} [CommRing R] (L u:R):R:= -54*L^2*u^6+4*L*u^12+12*L*u^9-27*L*u^8+18*L*u^6+12*L*u^5+6*L*u^4+2*L*u^3-3*L*u^2+L+2*u^14-4*u^12-2*u^11-4*u^10+8*u^8+4*u^7+2*u^6-4*u^4-2*u^3
lemma kl (u L:ℝ) (h:L * den u 0 = num u 0):fn L u = 0:=by
  unfold den num at h; unfold fn; linear_combination -h
set_option maxHeartbeats 1000000 in
lemma iU (u q L:ℝ) (hd:den u q ≠ 0) (h:L * den u q = num u q)
    (hz:dif u q = 0):cZ L u = 0:=by
  let d:=den u q
  have hd':d ≠ 0:=hd
  suffices H:2*(cZ L u*d^2) = 0 by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by norm_num))).resolve_right (pow_ne_zero 2 hd')
  calc 2*(cZ L u*d^2) = 2*((-54*u^6)*(L*d)^2+(4*u^12+12*u^9-27*u^8+18*u^6+12*u^5+6*u^4+2*u^3-3*u^2+1)*(L*d)*d+(2*u^14-4*u^12-2*u^11-4*u^10+8*u^8+4*u^7+2*u^6-4*u^4-2*u^3)*d^2):=by unfold cZ; ring
       _ = dif u q*(144*q^4*u^6+72*q^4*u^5+9*q^4*u^4+960*q^3*u^8-24*q^3*u^7-66*q^3*u^6+192*q^3*u^5+120*q^3*u^4+42*q^3*u^3+6*q^3*u^2+64*q^2*u^13+16*q^2*u^12+2032*q^2*u^10-808*q^2*u^9+112*q^2*u^8+640*q^2*u^7-848*q^2*u^6-166*q^2*u^5+38*q^2*u^4+8*q^2*u^3+40*q^2*u^2+40*q^2*u+8*q^2+192*q*u^15-64*q*u^14+1280*q*u^12-824*q*u^11-30*q*u^10+384*q*u^9-2504*q*u^8+1454*q*u^7+98*q*u^6-704*q*u^5-464*q*u^4-192*q*u^3-112*q*u^2+32*q*u+32*q-80*u^16+64*u^14-272*u^13+359*u^12-64*u^11-992*u^10+398*u^9-398*u^8-648*u^7+424*u^6+216*u^5+104*u^4+160*u^3-288*u^2-192*u):=by change L*d=num u q at h; rw [h]; dsimp [d,den,num,dif]; grobner
       _ = 0:=by rw [hz,zero_mul]
noncomputable def diagPoly (L:ℝ):Polynomial ℝ:=fn (Polynomial.C L) (Polynomial.X+1)
noncomputable def reflPoly (L:ℝ):Polynomial ℝ:=cZ (Polynomial.C L) (Polynomial.X+1)
lemma gG (L t:ℝ):(diagPoly L).eval t = fn L (t+1):=by simp [diagPoly,fn]
lemma gB (L t:ℝ):(reflPoly L).eval t = cZ L (t+1):=by simp [reflPoly,cZ]
set_option maxHeartbeats 1000000 in
lemma ij (L:ℝ):eliminant L 0 = Polynomial.C 32 * diagPoly L * (reflPoly L)^2:=by
  apply Polynomial.funext
  intro t
  rw [gd]; simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,gG,gB]
  unfold mb fn cZ b50 b40 b31 b30 b22 b21 b20 b12 b11 b10 b03 b02 b01 b00; grobner
lemma lL {α:Type*} (s:Set α) (f z:α->ℝ) (D R:Polynomial ℝ)
    (hD:D ≠ 0) (hR:R ≠ 0)
    (hp:∀ x ∈ s,0 < f x)
    (h0:∀ x ∈ s,z x = 0->D.eval (f x) = 0)
    (h1:∀ x ∈ s,z x ≠ 0->R.eval (f x) = 0)
    (hi:∀ x ∈ s,∀ y ∈ s,f x=f y->z x=z y->x=y)
    (hs:∀ x ∈ s,∀ y ∈ s,f x=f y->(z x)^2=(z y)^2) :
    s.encard ≤ ((D.roots.countP (0 < ·)+R.roots.countP (0 < ·)+R.roots.countP (0 < ·):ℕ):ℕ∞):=by
  let s₀:={x ∈ s | z x=0}
  let mM:={x ∈ s | 0 < z x}
  let mN:={x ∈ s | z x < 0}
  have e0:s₀.encard ≤ (D.roots.countP (0 < ·):ℕ):=by
    refine cH _ _ _ hD (fun x hx => ⟨hp x hx.1,h0 x hx.1 hx.2⟩) ?_
    intro x hx y hy h; exact hi x hx.1 y hy.1 h (hx.2.trans hy.2.symm)
  have ep:mM.encard ≤ (R.roots.countP (0 < ·):ℕ):=by
    refine cH _ _ _ hR (fun x hx => ⟨hp x hx.1,h1 x hx.1 hx.2.ne'⟩) ?_
    intro x hx y hy h; apply hi x hx.1 y hy.1 h
    have hz:=hs x hx.1 y hy.1 h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hz).resolve_right (by linarith [hx.2,hy.2])
  have em:mN.encard ≤ (R.roots.countP (0 < ·):ℕ):=by
    refine cH _ _ _ hR (fun x hx => ⟨hp x hx.1,h1 x hx.1 hx.2.ne⟩) ?_
    intro x hx y hy h; apply hi x hx.1 y hy.1 h
    have hz:=hs x hx.1 y hy.1 h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hz).resolve_right (by linarith [hx.2,hy.2])
  have sub:s ⊆ s₀ ∪ mM ∪ mN:=by
    intro x hx; rcases lt_trichotomy (z x) 0 with h|h|h
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl (Or.inl ⟨hx,h⟩)
    · exact Or.inl (Or.inr ⟨hx,h⟩)
  calc s.encard ≤ (s₀ ∪ mM ∪ mN).encard:=Set.encard_le_encard sub
    _ ≤ (s₀ ∪ mM).encard+mN.encard:=Set.encard_union_le _ _
    _ ≤ s₀.encard+mM.encard+mN.encard:=add_le_add_left (Set.encard_union_le _ _) _
    _ ≤ _:=by push_cast; exact add_le_add (add_le_add e0 ep) em
lemma iO (A B C:Plane) (hc:0 < ds A B) (ha:0 < ds B C) (hb:0 < ds A C)
    (h₁:ds B C ≤ ds A B) (h₂:ds A C ≤ ds A B) :
    (eliminant (shapeL A B C) ((shapeJ A B C)^2)).roots.countP (0 < ·) ≤ 4:=by
  obtain ⟨x,v,hx0,hx1,hv0,hv1,hL,hM⟩:=lc hc ha hb h₁ h₂
  obtain ⟨ms,hm,hs⟩:=lE x (1-x) v (1-v) hx0 (by linarith) hv0 (by linarith)
  apply (Polynomial.roots_countP_pos_le_signVariations _).trans
  refine (kr _ ms ?_).trans hm
  rw [eliminant,iW _ (jm _ _),hL,hM,← kx]
  exact hs
lemma dI (A B C:Plane) (hc:0 < ds A B) (ha:0 < ds B C) (hb:0 < ds A C)
    (h₁:ds B C ≤ ds A B) (h₂:ds A C ≤ ds A B):{p | Equil p A B C}.encard ≤ 4:=by
  classical
  let s:={p | Equil p A B C}
  let a (p:Plane):=ratioA p A C
  let b (p:Plane):=ratioA p B C
  let f (p:Plane):=a p+b p-1
  let z (p:Plane):=a p-b p
  let L:=shapeL A B C
  let J:=shapeJ A B C
  let P:=eliminant L (J^2)
  have he (p:Plane) (hp:p ∈ s):Balance p A B C (a p) (b p):=kk hp
  have hf (p:Plane) (hp:p ∈ s):0 < f p:=sub_pos.mpr ((he p hp).sum_gt_one hc)
  have iz (p:Plane):f p+1 = a p+b p:=by simp [f]
  have rM:P.roots.countP (0 < ·) ≤ 4:=iO A B C hc ha hb h₁ h₂
  change s.encard ≤ 4
  suffices HS:s.encard ≤ (P.roots.countP (0 < ·):ℕ) by exact HS.trans (by exact_mod_cast rM)
  by_cases hJ:J=0
  · have hsP:P = Polynomial.C 32 * diagPoly L * reflPoly L ^ 2:=by
      dsimp only [P]; rw [hJ,zero_pow (by decide),ij]
    have hPn:P ≠ 0:=hY _ _
    have hd:diagPoly L ≠ 0:=by intro e; simp [hsP,e] at hPn
    have hr:reflPoly L ≠ 0:=by intro e; simp [hsP,e] at hPn
    have nw:(Polynomial.C 32:Polynomial ℝ) ≠ 0:=by simp
    have hnr:P.roots.countP (0 < ·) = (diagPoly L).roots.countP (0 < ·) +
        (reflPoly L).roots.countP (0 < ·)+(reflPoly L).roots.countP (0 < ·):=by
      rw [hsP,pow_two,Polynomial.roots_mul (mul_ne_zero (mul_ne_zero nw hd) (mul_ne_zero hr hr)),
        Polynomial.roots_mul (mul_ne_zero nw hd),Polynomial.roots_mul (mul_ne_zero hr hr)]
      simp [Multiset.countP_add,add_assoc]
    rw [hnr]
    apply lL s f z (diagPoly L) (reflPoly L) hd hr hf
    · intro p hp hz
      obtain ⟨_,hx,_⟩:=(he p hp).shape hc
      change L * den (a p+b p) (z p ^ 2) = _ at hx
      change L * den (a p+b p) (z p ^ 2) = num (a p+b p) (z p ^ 2) at hx
      rw [hz] at hx; norm_num only [zero_pow] at hx
      rw [gG,iz]; exact kl _ _ hx
    · intro p hp hz
      obtain ⟨hd',hl,hz'⟩:=(he p hp).shape hc
      change J * den (a p+b p) (z p^2) = z p * dif (a p+b p) (z p^2) at hz'
      rw [hJ,zero_mul] at hz'
      rw [gB,iz]
      exact iU _ _ _ hd'.ne' hl ((mul_eq_zero.mp hz'.symm).resolve_left hz)
    · intro p hp p' hp' H K
      have Hs:a p+b p = a p'+b p':=sub_left_inj.mp H
      change a p-b p=a p'-b p' at K
      have aa:a p = a p':=by linarith
      have bb:b p = b p':=by linarith
      exact (he p hp).unique_point (aa ▸ bb ▸ he p' hp')
    · intro p hp p' hp' H
      obtain ⟨_,hL,_⟩:=(he p hp).shape hc
      obtain ⟨_,hL',_⟩:=(he p' hp').shape hc
      have Hs:a p+b p = a p'+b p':=sub_left_inj.mp H
      have hp'b:=(he p' hp').diff_sq_bound
      rw [← Hs] at hL' hp'b
      exact gU ((he p hp).sum_gt_one hc) (sq_nonneg _) (sq_nonneg _) (he p hp).diff_sq_bound hp'b hL hL'
  · apply cH s P f (hY _ _)
    · intro p hp; refine ⟨hf p hp,?_⟩
      change (eliminant L (J^2)).eval (f p) = 0
      rw [gd,iz,(he p hp).eliminant hc,mul_zero]
    · intro p hp p' hp' h
      exact lQ hc (he p hp) (he p' hp') (sub_left_inj.mp h) hJ
lemma dw (A B:Plane):ds A B = ds B A:=by unfold ds; ring
lemma dP {p A B C:Plane} (h:Equil p A B C):Equil p B C A:=by
  obtain ⟨ha,hb,hc,hx,hy⟩:=h; exact ⟨hb,hc,ha,by linarith,by linarith⟩
lemma triangle_bound (A B C:Plane) (hab:0 < ds A B) (hbc:0 < ds B C)
    (hac:0 < ds A C):{p | Equil p A B C}.encard ≤ 4:=by
  have hca:0 < ds C A:=dw A C ▸ hac
  have hba:0 < ds B A:=dw A B ▸ hab
  have hcb:0 < ds C B:=dw B C ▸ hbc
  by_cases h:ds B C ≤ ds A B
  · by_cases k:ds A C ≤ ds A B
    · exact dI A B C hab hbc hac h k
    · refine (Set.encard_le_encard (t:={p | Equil p C A B}) (fun p hp => dP (dP hp))).trans ?_
      exact dI C A B hca hab hcb (by rw [dw C A]; linarith) (by rw [dw C B,dw C A]; linarith)
  · by_cases k:ds A C ≤ ds B C
    · refine (Set.encard_le_encard (t:={p | Equil p B C A}) (fun p hp => dP hp)).trans ?_
      exact dI B C A hbc hca hba (by rwa [dw C A]) (by rw [dw B A]; linarith)
    · refine (Set.encard_le_encard (t:={p | Equil p C A B}) (fun p hp => dP (dP hp))).trans ?_
      exact dI C A B hca hab hcb (by rw [dw C A]; linarith) (by rw [dw C B,dw C A]; linarith)
end OMA.MaxwellH1Astra
theorem aU :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1.H1:=by
  intro q u w hw hq heq _
  let A:OMA.MaxwellH1Astra.Plane:=(0,0)
  let B:OMA.MaxwellH1Astra.Plane:=(1,0)
  let C:OMA.MaxwellH1Astra.Plane:=(u,w)
  have hab:0 < OMA.MaxwellH1Astra.ds A B:=by norm_num [OMA.MaxwellH1Astra.ds,A,B]
  have hbc:0 < OMA.MaxwellH1Astra.ds B C:=by
    dsimp [OMA.MaxwellH1Astra.ds,B,C]; nlinarith [sq_pos_of_ne_zero hw,sq_nonneg (1-u)]
  have hac:0 < OMA.MaxwellH1Astra.ds A C:=by
    dsimp [OMA.MaxwellH1Astra.ds,A,C]; nlinarith [sq_pos_of_ne_zero hw,sq_nonneg u]
  refine (Set.encard_le_encard (t:={p | OMA.MaxwellH1Astra.Equil p A B C}) ?_).trans
    (OMA.MaxwellH1Astra.triangle_bound A B C hab hbc hac)
  rintro p ⟨hn,hx,hy⟩
  have ef (i:Fin 3):=heq i 0
  have key {x y z r s t:ℝ} (h:q 0*x/r+q 0*y/s+q 0*z/t=0):x/r+y/s+z/t=0:=by
    apply (mul_eq_zero.mp _).resolve_left (hq 0)
    linear_combination h
  refine ⟨hn 0,hn 1,hn 2,?_,?_⟩
  · apply key; simpa [Fin.sum_univ_three,ef 1,ef 2,OMA.MaxwellH1Astra.rad,OMA.MaxwellH1Astra.ds,A,B,C] using hx
  · apply key; simpa [Fin.sum_univ_three,ef 1,ef 2,OMA.MaxwellH1Astra.rad,OMA.MaxwellH1Astra.ds,A,B,C] using hy
end OMACombCase1
namespace OMACombCase2
namespace OMA.MaxwellH2
open Complex Real Topology Filter Set Metric
open scoped RealInnerProductSpace
def U:Set ℂ:={(-1:ℂ),(1:ℂ),(0:ℂ)}ᶜ
def V:Set ℂ:={(-1:ℂ),(1:ℂ)}ᶜ
noncomputable def F (z:ℂ):ℂ:=
  ((‖z+1‖ ^ 3)⁻¹:ℝ) • (z+1)+((‖z-1‖ ^ 3)⁻¹:ℝ) • (z-1)
noncomputable def Phi (z:ℂ):ℂ:=
  z-((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z
lemma co {z:ℂ}:z ∈ U ↔ z ≠ -1/\z ≠ 1/\z ≠ 0:=by
  simp [U]
lemma fm {z:ℂ}:z ∈ V ↔ z ≠ -1/\z ≠ 1:=by
  simp [V]
lemma nh:IsOpen U:=
  (Set.toFinite {(-1:ℂ),(1:ℂ),(0:ℂ)}).isClosed.isOpen_compl
lemma lC:IsOpen V:=
  (Set.toFinite {(-1:ℂ),(1:ℂ)}).isClosed.isOpen_compl
lemma kh:IsConnected V:=by
  have tf:1 < Module.rank ℝ ℂ:=by
    rw [Complex.rank_real_complex]
    norm_num
  exact (Set.toFinite {(-1:ℂ),(1:ℂ)}).countable.isConnected_compl_of_one_lt_rank tf
lemma ub (z:ℂ):F (-z) = -F z:=by
  have h1:‖-z+1‖ = ‖z-1‖:=by
    rw [show (-z+1:ℂ) = -(z-1) by ring,norm_neg]
  have h2:‖-z-1‖ = ‖z+1‖:=by
    rw [show (-z-1:ℂ) = -(z+1) by ring,norm_neg]
  simp only [F,h1,h2]
  rw [show (-z+1:ℂ) = -(z-1) by ring,show (-z-1:ℂ) = -(z+1) by ring]
  simp only [smul_neg]
  abel
lemma qJ (z:ℂ):Phi (-z) = -Phi z:=by
  simp only [Phi,ub,norm_neg,smul_neg]
  abel
lemma fp {z:ℂ} (hz:z ∈ U):F z ≠ 0:=by
  rw [co] at hz
  obtain ⟨hm1,h1,h0⟩:=hz
  have hz1:z+1 ≠ 0:=fun h => hm1 (eq_neg_of_add_eq_zero_left h)
  have hz2:z-1 ≠ 0:=sub_ne_zero.mpr h1
  have hr1:0 < ‖z+1‖:=norm_pos_iff.mpr hz1
  have hr2:0 < ‖z-1‖:=norm_pos_iff.mpr hz2
  intro hF
  simp only [F] at hF
  have heq:((‖z+1‖ ^ 3)⁻¹:ℝ) • (z+1) = -(((‖z-1‖ ^ 3)⁻¹:ℝ) • (z-1)):=
    eq_neg_of_add_eq_zero_left hF
  have gE:‖((‖z+1‖ ^ 3)⁻¹:ℝ) • (z+1)‖ = ‖((‖z-1‖ ^ 3)⁻¹:ℝ) • (z-1)‖:=by
    rw [heq,norm_neg]
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hr1 3)),abs_of_pos (inv_pos.mpr (pow_pos hr2 3))] at gE
  have hsq:‖z+1‖ ^ 2 = ‖z-1‖ ^ 2:=by
    have h1':(‖z+1‖ ^ 3)⁻¹ * ‖z+1‖ = (‖z+1‖ ^ 2)⁻¹:=by field_simp
    have h2':(‖z-1‖ ^ 3)⁻¹ * ‖z-1‖ = (‖z-1‖ ^ 2)⁻¹:=by field_simp
    rw [h1',h2'] at gE
    exact inv_injective gE
  have xe:‖z+1‖ = ‖z-1‖:=by nlinarith
  rw [xe,← smul_add] at hF
  have iz:(z+1)+(z-1) = 0:=
    (smul_eq_zero.mp hF).resolve_left (inv_ne_zero (pow_ne_zero 3 hr2.ne'))
  apply h0
  have:(2:ℂ) * z = 0:=by linear_combination iz
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero
lemma lF {w v:ℂ} (hw:w ≠ 0) :
    v = ((Real.sqrt ‖w‖ ^ 3)⁻¹:ℝ) • w ↔ v ≠ 0/\((‖v‖ ^ 3)⁻¹:ℝ) • v = w:=by
  have hwn:0 < ‖w‖:=norm_pos_iff.mpr hw
  have hs:0 < Real.sqrt ‖w‖:=Real.sqrt_pos.mpr hwn
  constructor
  · intro hv
    have hnv:‖v‖ = (Real.sqrt ‖w‖)⁻¹:=by
      rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hs 3))]
      have hsq:Real.sqrt ‖w‖ ^ 2 = ‖w‖:=Real.sq_sqrt hwn.le
      field_simp [hs.ne']
      linarith
    refine ⟨norm_pos_iff.mp (by rw [hnv]; positivity),?_⟩
    rw [hnv,hv,smul_smul,inv_pow,inv_inv,mul_inv_cancel₀ (pow_ne_zero 3 hs.ne'),one_smul]
  · rintro ⟨hv0,hvw⟩
    have hvn:0 < ‖v‖:=norm_pos_iff.mpr hv0
    have hnw:‖w‖ = (‖v‖ ^ 2)⁻¹:=by
      rw [← hvw,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hvn 3))]
      field_simp [hvn.ne']
    have hsq:Real.sqrt ‖w‖ = ‖v‖⁻¹:=by
      rw [hnw,Real.sqrt_inv,Real.sqrt_sq hvn.le]
    rw [hsq,← hvw,smul_smul,inv_pow,inv_inv,mul_inv_cancel₀ (pow_ne_zero 3 hvn.ne'),one_smul]
lemma fx {z C:ℂ} (hz:z ∈ U) :
    Phi z = C ↔ z ≠ C/\F z = ((‖z-C‖ ^ 3)⁻¹:ℝ) • (z-C):=by
  have jn:Phi z = C ↔ z-C = ((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z:=by
    simp only [Phi]
    constructor
    · intro h
      calc z-C = z-(z-((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z):=by rw [← h]
        _ = ((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z:=by abel
    · intro h
      calc z-((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z = z-(z-C):=by rw [← h]
        _ = C:=by abel
  rw [jn,lF (fp hz),sub_ne_zero,eq_comm]
lemma Phi_mapsTo:Set.MapsTo Phi U V:=by
  intro z hz
  rw [fm]
  have hz':=co.mp hz
  constructor
  · intro h
    obtain ⟨_,hF⟩:=(fx hz).mp h
    simp only [F,sub_neg_eq_add] at hF
    have h0:((‖z-1‖ ^ 3)⁻¹:ℝ) • (z-1) = 0:=by linear_combination hF
    have hz2:z-1 ≠ 0:=sub_ne_zero.mpr hz'.2.1
    exact hz2 ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz2))))
  · intro h
    obtain ⟨_,hF⟩:=(fx hz).mp h
    simp only [F] at hF
    have h0:((‖z+1‖ ^ 3)⁻¹:ℝ) • (z+1) = 0:=by linear_combination hF
    have hz1:z+1 ≠ 0:=fun e => hz'.1 (eq_neg_of_add_eq_zero_left e)
    exact hz1 ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz1))))
lemma eE {t₁ t₂:ℝ} (h1:0 < t₁) (h2:0 < t₂)
    (e1:4 * t₁ ^ 3 = (t₁+1) ^ 3) (e2:4 * t₂ ^ 3 = (t₂+1) ^ 3):t₁ = t₂:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm:t₁ * (t₂+1) < t₂ * (t₁+1):=by nlinarith
    have hm0:0 ≤ t₁ * (t₂+1):=by positivity
    have kv:(t₁ * (t₂+1)) ^ 3 < (t₂ * (t₁+1)) ^ 3:=
      pow_lt_pow_left₀ hm hm0 (by norm_num)
    rw [mul_pow,mul_pow,← e2,← e1] at kv
    linarith
  · have hm:t₂ * (t₁+1) < t₁ * (t₂+1):=by nlinarith
    have hm0:0 ≤ t₂ * (t₁+1):=by positivity
    have kv:(t₂ * (t₁+1)) ^ 3 < (t₁ * (t₂+1)) ^ 3:=
      pow_lt_pow_left₀ hm hm0 (by norm_num)
    rw [mul_pow,mul_pow,← e1,← e2] at kv
    linarith
lemma fy {z:ℂ} (hz:z ∈ U) (hPhi:Phi z = 0) :
    z.re = 0/\z.im ≠ 0/\4 * (z.im ^ 2) ^ 3 = (z.im ^ 2+1) ^ 3:=by
  obtain ⟨_,hF⟩:=(fx hz).mp hPhi
  rw [sub_zero] at hF
  have hz':=co.mp hz
  set a:ℝ:=(‖z+1‖ ^ 3)⁻¹
  set b:ℝ:=(‖z-1‖ ^ 3)⁻¹
  set c:ℝ:=(‖z‖ ^ 3)⁻¹
  have ha:0 < a:=inv_pos.mpr (pow_pos (norm_pos_iff.mpr (fun e => hz'.1 (eq_neg_of_add_eq_zero_left e))) 3)
  have hb:0 < b:=inv_pos.mpr (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz'.2.1)) 3)
  have hc:0 < c:=inv_pos.mpr (pow_pos (norm_pos_iff.mpr hz'.2.2) 3)
  have hre:a * (z.re+1)+b * (z.re-1) = c * z.re:=by
    have:=congrArg Complex.re hF
    simpa only [F,a,b,c,Complex.add_re,Complex.smul_re,Complex.sub_re,
      Complex.one_re,smul_eq_mul] using this
  have him:(a+b) * z.im = c * z.im:=by
    have:=congrArg Complex.im hF
    simp only [F,a,b,c,Complex.add_im,Complex.smul_im,Complex.sub_im,
      Complex.one_im,add_zero,sub_zero,smul_eq_mul] at this
    linarith
  have hy0:z.im ≠ 0:=by
    intro hy
    have mD:z = (z.re:ℂ):=Complex.ext rfl hy
    set x:=z.re
    have hx0:x ≠ 0:=fun h => hz'.2.2 (by rw [mD,h]; simp)
    have hx1:x ≠ 1:=fun h => hz'.2.1 (by rw [mD,h]; simp)
    have xb:x ≠ -1:=fun h => hz'.1 (by rw [mD,h]; simp)
    have hn1:‖z+1‖ = |x+1|:=by
      rw [mD,show ((x:ℂ)+1) = ((x+1:ℝ):ℂ) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs]
    have hn2:‖z-1‖ = |x-1|:=by
      rw [mD,show ((x:ℂ)-1) = ((x-1:ℝ):ℂ) by push_cast; ring,Complex.norm_real,Real.norm_eq_abs]
    have hn0:‖z‖ = |x|:=by
      rw [mD,Complex.norm_real,Real.norm_eq_abs]
    have hre':(|x+1| ^ 3)⁻¹ * (x+1)+(|x-1| ^ 3)⁻¹ * (x-1) = (|x| ^ 3)⁻¹ * x:=by
      simpa only [a,b,c,hn1,hn2,hn0] using hre
    have fc:∀ t:ℝ,0 < t->(|t| ^ 3)⁻¹ * t = (t ^ 2)⁻¹:=by
      intro t ht; rw [abs_of_pos ht]; field_simp [ht.ne']
    have fd:∀ t:ℝ,t < 0->(|t| ^ 3)⁻¹ * t = -((t ^ 2)⁻¹):=by
      intro t ht; rw [abs_of_neg ht]; field_simp [ht.ne']
    rcases lt_or_gt_of_ne hx0 with hxn | hxp
    · rcases lt_or_gt_of_ne xb with hxlt | hxgt
      · rw [fd (x+1) (by linarith),fd (x-1) (by linarith),fd x hxn] at hre'
        have h1:(x ^ 2)⁻¹ < ((x+1) ^ 2)⁻¹:=
          inv_strictAnti₀ (sq_pos_of_ne_zero (by linarith)) (by nlinarith)
        have h2:0 < ((x-1) ^ 2)⁻¹:=inv_pos.mpr (sq_pos_of_ne_zero (by linarith))
        linarith
      · rw [fc (x+1) (by linarith),fd (x-1) (by linarith),fd x hxn] at hre'
        have h1:((x-1) ^ 2)⁻¹ < ((x+1) ^ 2)⁻¹:=
          inv_strictAnti₀ (sq_pos_of_ne_zero (by linarith)) (by nlinarith)
        have h2:0 < (x ^ 2)⁻¹:=inv_pos.mpr (sq_pos_of_ne_zero hx0)
        linarith
    · rcases lt_or_gt_of_ne hx1 with hxlt | hxgt
      · rw [fc (x+1) (by linarith),fd (x-1) (by linarith),fc x hxp] at hre'
        have h1:((x+1) ^ 2)⁻¹ < ((x-1) ^ 2)⁻¹:=
          inv_strictAnti₀ (sq_pos_of_ne_zero (by linarith)) (by nlinarith)
        have h2:0 < (x ^ 2)⁻¹:=inv_pos.mpr (sq_pos_of_ne_zero hx0)
        linarith
      · rw [fc (x+1) (by linarith),fc (x-1) (by linarith),fc x hxp] at hre'
        have h1:(x ^ 2)⁻¹ < ((x-1) ^ 2)⁻¹:=
          inv_strictAnti₀ (sq_pos_of_ne_zero (by linarith)) (by nlinarith)
        have h2:0 < ((x+1) ^ 2)⁻¹:=inv_pos.mpr (sq_pos_of_ne_zero (by linarith))
        linarith
  have xn:a+b = c:=mul_right_cancel₀ hy0 him
  have hab:a = b:=by
    have:a-b = 0:=by linear_combination hre-z.re * xn
    linarith
  have ns:‖z+1‖ = ‖z-1‖:=by
    have kv:‖z+1‖ ^ 3 = ‖z-1‖ ^ 3:=inv_injective hab
    have h1:0 ≤ ‖z+1‖:=norm_nonneg _
    have h2:0 ≤ ‖z-1‖:=norm_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd kv (ne_of_lt (pow_lt_pow_left₀ h h1 (by norm_num)))
    · exact absurd kv (ne_of_gt (pow_lt_pow_left₀ h h2 (by norm_num)))
  have hsq:Complex.normSq (z+1) = Complex.normSq (z-1):=by
    rw [← Complex.sq_norm,← Complex.sq_norm,ns]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,
    Complex.sub_re,Complex.sub_im,add_zero,sub_zero] at hsq
  have hx0:z.re = 0:=by nlinarith
  refine ⟨hx0,hy0,?_⟩
  have h2a:2 * a = c:=by linarith
  have hnz:‖z‖ = |z.im|:=by
    rw [← Real.sqrt_sq (norm_nonneg z),Complex.sq_norm,Complex.normSq_apply,hx0]
    simp [← sq,Real.sqrt_sq_eq_abs]
  have xj:‖z+1‖ = Real.sqrt (z.im ^ 2+1):=by
    rw [← Real.sqrt_sq (norm_nonneg (z+1)),Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,hx0]
    congr 1; ring
  have ti:0 < Real.sqrt (z.im ^ 2+1):=Real.sqrt_pos.mpr (by positivity)
  have th:0 < |z.im|:=abs_pos.mpr hy0
  have h2a':2 * (Real.sqrt (z.im ^ 2+1) ^ 3)⁻¹ = (|z.im| ^ 3)⁻¹:=by
    simpa only [a,c,hnz,xj] using h2a
  have hEq:2 * |z.im| ^ 3 = Real.sqrt (z.im ^ 2+1) ^ 3:=by
    field_simp [ti.ne',th.ne'] at h2a'
    linarith
  have hSq:=congrArg (fun t:ℝ => t ^ 2) hEq
  have h1:(2 * |z.im| ^ 3) ^ 2 = 4 * (z.im ^ 2) ^ 3:=by
    rw [mul_pow,← pow_mul,show 3 * 2 = 2 * 3 by norm_num,pow_mul,sq_abs]
    ring
  have h2:(Real.sqrt (z.im ^ 2+1) ^ 3) ^ 2 = (z.im ^ 2+1) ^ 3:=by
    rw [← pow_mul,show 3 * 2 = 2 * 3 by norm_num,pow_mul,Real.sq_sqrt (by positivity)]
  linarith
lemma fa:(Phi ⁻¹' {0} ∩ U).encard ≤ 2:=by
  by_cases hne:(Phi ⁻¹' {0} ∩ U).Nonempty
  · obtain ⟨z₀,hz₀Phi,hz₀U⟩:=hne
    obtain ⟨hx₀,hy₀,he₀⟩:=fy hz₀U hz₀Phi
    have jn:Phi ⁻¹' {0} ∩ U ⊆ {z₀,-z₀}:=by
      rintro z ⟨hzPhi,hzU⟩
      obtain ⟨hx,hy,he⟩:=fy hzU hzPhi
      have hsq:z.im ^ 2 = z₀.im ^ 2:=
        eE (sq_pos_of_ne_zero hy) (sq_pos_of_ne_zero hy₀) he he₀
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; exact Complex.ext (by linarith) h
      · right; exact Complex.ext (by simp [hx,hx₀]) (by simp [h])
    calc (Phi ⁻¹' {0} ∩ U).encard ≤ ({z₀,-z₀}:Set ℂ).encard:=Set.encard_le_encard jn
      _ ≤ ({-z₀}:Set ℂ).encard+1:=Set.encard_insert_le _ _
      _ = 2:=by rw [Set.encard_singleton]; norm_num
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,Set.encard_empty]
    exact bot_le
lemma ge {z:ℂ} (hz1:z ≠ -1) (hz2:z ≠ 1):ContinuousAt F z:=by
  have h1:ContinuousAt (fun y:ℂ => ((‖y+1‖ ^ 3)⁻¹:ℝ) • (y+1)) z:=
    ContinuousAt.smul
      (((continuousAt_id.add continuousAt_const).norm.pow 3).inv₀
        (pow_ne_zero 3 (norm_ne_zero_iff.mpr (fun e => hz1 (eq_neg_of_add_eq_zero_left e)))))
      (continuousAt_id.add continuousAt_const)
  have h2:ContinuousAt (fun y:ℂ => ((‖y-1‖ ^ 3)⁻¹:ℝ) • (y-1)) z:=
    ContinuousAt.smul
      (((continuousAt_id.sub continuousAt_const).norm.pow 3).inv₀
        (pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz2))))
      (continuousAt_id.sub continuousAt_const)
  exact h1.add h2
lemma fo:ContinuousOn Phi U:=by
  intro z hz
  have hz':=co.mp hz
  have hFc:ContinuousAt F z:=ge hz'.1 hz'.2.1
  have hF0:F z ≠ 0:=fp hz
  have hgs:ContinuousAt (fun y:ℂ => ((Real.sqrt ‖F y‖ ^ 3)⁻¹:ℝ) • F y) z:=
    ContinuousAt.smul
      (((hFc.norm.sqrt).pow 3).inv₀
        (pow_ne_zero 3 (Real.sqrt_pos.mpr (norm_pos_iff.mpr hF0)).ne'))
      hFc
  exact (continuousAt_id.sub hgs).continuousWithinAt
lemma kg {t:ℝ} (ht:10 ≤ t):(5 / 4:ℝ) / t ^ 2 ≤ 2 * (t-1) / (t+1) ^ 3:=by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hid:2 * (t-1) * t ^ 2-5 / 4 * (t+1) ^ 3 =
      ((t-10) * (3 * t ^ 2+7 * t+55)+545) / 4:=by ring
  have h1:0 ≤ (t-10) * (3 * t ^ 2+7 * t+55):=by
    have:0 ≤ t-10:=by linarith
    have:0 ≤ 3 * t ^ 2+7 * t+55:=by positivity
    positivity
  linarith
lemma gW {z:ℂ} (hz:10 ≤ ‖z‖):(1 / 10:ℝ) * ‖z‖ ≤ ‖Phi z‖:=by
  set t:ℝ:=‖z‖
  have td:0 < t:=by linarith
  have hz1:‖z+1‖ ≤ t+1:=by simpa [t] using norm_add_le z (1:ℂ)
  have hz2:‖z-1‖ ≤ t+1:=by
    calc ‖z-1‖ = ‖z+(-1:ℂ)‖:=by ring_nf
      _ ≤ ‖z‖+‖(-1:ℂ)‖:=norm_add_le z (-1)
      _ = t+1:=by simp [t]
  have rD:0 < ‖z+1‖:=by
    have:=norm_sub_norm_le z (-1:ℂ)
    simp at this
    linarith
  have rC:0 < ‖z-1‖:=by
    have:=norm_sub_norm_le z (1:ℂ)
    simp at this
    linarith
  have tl:⟪z,(1:ℂ)⟫ = z.re:=by simp [Complex.inner]
  have mr: |z.re| ≤ t:=Complex.abs_re_le_norm z
  have xg:t ^ 2-t ≤ ⟪z,z+1⟫:=by
    rw [inner_add_right,real_inner_self_eq_norm_sq,tl]
    linarith [(abs_le.mp mr).1]
  have xf:t ^ 2-t ≤ ⟪z,z-1⟫:=by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,tl]
    linarith [(abs_le.mp mr).2]
  have rK:2 * (t ^ 2-t) / (t+1) ^ 3 ≤ ⟪z,F z⟫:=by
    have hnn:0 ≤ t ^ 2-t:=by nlinarith
    have hc1:((t+1) ^ 3)⁻¹ ≤ (‖z+1‖ ^ 3)⁻¹:=
      inv_anti₀ (pow_pos rD 3) (pow_le_pow_left₀ rD.le hz1 3)
    have hc2:((t+1) ^ 3)⁻¹ ≤ (‖z-1‖ ^ 3)⁻¹:=
      inv_anti₀ (pow_pos rC 3) (pow_le_pow_left₀ rC.le hz2 3)
    have tF:⟪z,F z⟫ = (‖z+1‖ ^ 3)⁻¹ * ⟪z,z+1⟫+(‖z-1‖ ^ 3)⁻¹ * ⟪z,z-1⟫:=by
      simp only [F,inner_add_right,real_inner_smul_right]
    rw [tF]
    have t1:((t+1) ^ 3)⁻¹ * (t ^ 2-t) ≤ (‖z+1‖ ^ 3)⁻¹ * ⟪z,z+1⟫:=
      mul_le_mul hc1 xg hnn (inv_nonneg.mpr (pow_nonneg rD.le 3))
    have t2:((t+1) ^ 3)⁻¹ * (t ^ 2-t) ≤ (‖z-1‖ ^ 3)⁻¹ * ⟪z,z-1⟫:=
      mul_le_mul hc2 xf hnn (inv_nonneg.mpr (pow_nonneg rC.le 3))
    rw [div_eq_inv_mul]
    linarith
  have hCS:⟪z,F z⟫ ≤ t * ‖F z‖:=real_inner_le_norm z (F z)
  have lD:(5 / 4:ℝ) / t ^ 2 ≤ ‖F z‖:=by
    have h1:2 * (t-1) / (t+1) ^ 3 ≤ ‖F z‖:=by
      have oo:2 * (t ^ 2-t) / (t+1) ^ 3 ≤ t * ‖F z‖:=rK.trans hCS
      have lZ:2 * (t ^ 2-t) / (t+1) ^ 3 = t * (2 * (t-1) / (t+1) ^ 3):=by ring
      rw [lZ] at oo
      exact le_of_mul_le_mul_left oo td
    exact (kg hz).trans h1
  have hT:0 < ‖F z‖:=lt_of_lt_of_le (by positivity) lD
  have jo:(10 / 9:ℝ) / t ≤ Real.sqrt ‖F z‖:=by
    rw [← Real.sqrt_sq (by positivity:(0:ℝ) ≤ (10 / 9:ℝ) / t)]
    refine Real.sqrt_le_sqrt (le_trans ?_ lD)
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)
  have kt:‖((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z‖ ≤ (9 / 10:ℝ) * t:=by
    have hs:0 < Real.sqrt ‖F z‖:=Real.sqrt_pos.mpr hT
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hs 3))]
    have nk:(Real.sqrt ‖F z‖ ^ 3)⁻¹ * ‖F z‖ = (Real.sqrt ‖F z‖)⁻¹:=by
      have hsq:Real.sqrt ‖F z‖ ^ 2 = ‖F z‖:=Real.sq_sqrt hT.le
      field_simp [hs.ne']
      linarith
    rw [nk]
    have:=inv_anti₀ (by positivity) jo
    rw [inv_div] at this
    linarith
  have te:t-‖((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z‖ ≤ ‖Phi z‖:=
    norm_sub_norm_le z (((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z)
  linarith only [te,kt]
lemma dS {z:ℂ} (hz:z ∈ U) (hsmall:‖z-1‖ ≤ 1 / 2) :
    ‖Phi z-1‖ ≤ 3 * ‖z-1‖:=by
  have hz':=co.mp hz
  have hr2:0 < ‖z-1‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hz'.2.1)
  have hr1:3 / 2 ≤ ‖z+1‖:=by
    have h:‖(2:ℂ)‖-‖-(z-1)‖ ≤ ‖(2:ℂ)-(-(z-1))‖:=norm_sub_norm_le (2:ℂ) (-(z-1))
    rw [norm_neg,show (2:ℂ) - -(z-1) = z+1 by ring] at h
    have h2:‖(2:ℂ)‖ = 2:=by norm_num
    linarith
  have lD:(1 / 2:ℝ) / ‖z-1‖ ^ 2 ≤ ‖F z‖:=by
    have h1:‖((‖z-1‖ ^ 3)⁻¹:ℝ) • (z-1)‖-‖((‖z+1‖ ^ 3)⁻¹:ℝ) • (z+1)‖ ≤ ‖F z‖:=by
      have:=norm_sub_norm_le (((‖z-1‖ ^ 3)⁻¹:ℝ) • (z-1)) (-(((‖z+1‖ ^ 3)⁻¹:ℝ) • (z+1)))
      simp only [sub_neg_eq_add,norm_neg] at this
      simpa [F,add_comm] using this
    have hn2:‖((‖z-1‖ ^ 3)⁻¹:ℝ) • (z-1)‖ = (‖z-1‖ ^ 2)⁻¹:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hr2 3))]
      field_simp [hr2.ne']
    have hn1:‖((‖z+1‖ ^ 3)⁻¹:ℝ) • (z+1)‖ = (‖z+1‖ ^ 2)⁻¹:=by
      have tg:0 < ‖z+1‖:=by linarith
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos tg 3))]
      field_simp [tg.ne']
    rw [hn2,hn1] at h1
    have hb1:(‖z+1‖ ^ 2)⁻¹ ≤ 4 / 9:=by
      have:(9 / 4:ℝ) ≤ ‖z+1‖ ^ 2:=by nlinarith
      calc (‖z+1‖ ^ 2)⁻¹ ≤ (9 / 4:ℝ)⁻¹:=inv_anti₀ (by norm_num) this
        _ = 4 / 9:=by norm_num
    have hb2:4 ≤ (‖z-1‖ ^ 2)⁻¹:=by
      have:‖z-1‖ ^ 2 ≤ 1 / 4:=by nlinarith
      calc (4:ℝ) = (1 / 4:ℝ)⁻¹:=by norm_num
        _ ≤ (‖z-1‖ ^ 2)⁻¹:=inv_anti₀ (pow_pos hr2 2) this
    rw [div_eq_mul_inv]
    linarith
  have hT:0 < ‖F z‖:=lt_of_lt_of_le (by positivity) lD
  have jo:(1 / 2:ℝ) / ‖z-1‖ ≤ Real.sqrt ‖F z‖:=by
    rw [← Real.sqrt_sq (by positivity:(0:ℝ) ≤ (1 / 2:ℝ) / ‖z-1‖)]
    refine Real.sqrt_le_sqrt (le_trans ?_ lD)
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have kt:‖((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z‖ ≤ 2 * ‖z-1‖:=by
    have hs:0 < Real.sqrt ‖F z‖:=Real.sqrt_pos.mpr hT
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hs 3))]
    have nk:(Real.sqrt ‖F z‖ ^ 3)⁻¹ * ‖F z‖ = (Real.sqrt ‖F z‖)⁻¹:=by
      have hsq:Real.sqrt ‖F z‖ ^ 2 = ‖F z‖:=Real.sq_sqrt hT.le
      field_simp [hs.ne']
      linarith
    rw [nk]
    have:=inv_anti₀ (by positivity) jo
    rw [inv_div] at this
    linarith
  calc ‖Phi z-1‖ = ‖(z-1)-((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z‖:=by simp [Phi]; ring_nf
    _ ≤ ‖z-1‖+‖((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z‖:=norm_sub_le _ _
    _ ≤ 3 * ‖z-1‖:=by linarith
lemma iB {C:ℂ} (hC:C ∈ V) :
    ∃ δ > 0,∃ K:Set ℂ,IsCompact K/\K ⊆ U/\
      Phi ⁻¹' Metric.closedBall C δ ∩ U ⊆ K:=by
  rw [fm] at hC
  set δ:ℝ:=(1 / 4:ℝ) * min ‖C-1‖ ‖C+1‖
  have hδ:0 < δ:=by
    have h1:0 < ‖C-1‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hC.2)
    have h2:0 < ‖C+1‖:=norm_pos_iff.mpr (fun e => hC.1 (eq_neg_of_add_eq_zero_left e))
    positivity
  set M:ℝ:=‖C‖+δ+2
  have hM:0 < M:=by positivity
  have hF0:F 0 = 0:=by simp [F]
  have xt:ContinuousAt F 0:=ge (by norm_num) (by norm_num)
  have rN:=Metric.continuousAt_iff.mp xt (1 / M ^ 2) (by positivity)
  obtain ⟨ε₀',hε₀'pos,hε₀'⟩:=rN
  set ε₀:ℝ:=min (1 / 2) ε₀'
  have hε₀:0 < ε₀:=lt_min (by norm_num) hε₀'pos
  set ε₁:ℝ:=min (1 / 2) (δ / 3)
  have hε₁:0 < ε₁:=lt_min (by norm_num) (by positivity)
  set R:ℝ:=max 10 (10 * (‖C‖+δ+1))
  set K:Set ℂ:={z:ℂ | ‖z‖ ≤ R/\ε₀ ≤ ‖z‖/\ε₁ ≤ ‖z-1‖/\ε₁ ≤ ‖z+1‖}
  refine ⟨δ,hδ,K,?_,?_,?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hc1:IsClosed {z:ℂ | ‖z‖ ≤ R}:=isClosed_le continuous_norm continuous_const
      have hc2:IsClosed {z:ℂ | ε₀ ≤ ‖z‖}:=isClosed_le continuous_const continuous_norm
      have hc3:IsClosed {z:ℂ | ε₁ ≤ ‖z-1‖}:=
        isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      have hc4:IsClosed {z:ℂ | ε₁ ≤ ‖z+1‖}:=
        isClosed_le continuous_const (continuous_id.add continuous_const).norm
      exact hc1.inter (hc2.inter (hc3.inter hc4))
    · rw [Metric.isBounded_iff_subset_closedBall (0:ℂ)]
      exact ⟨R,fun z hz => by simpa [Metric.mem_closedBall,dist_zero_right] using hz.1⟩
  · intro z ⟨_,h0,h1,hm1⟩
    rw [co]
    refine ⟨?_,?_,?_⟩
    · intro e; rw [e] at hm1; simp at hm1; linarith
    · intro e; rw [e] at h1; simp at h1; linarith
    · intro e; rw [e] at h0; simp at h0; linarith
  · rintro z ⟨hPhi,hzU⟩
    change Phi z ∈ Metric.closedBall C δ at hPhi
    rw [Metric.mem_closedBall,dist_eq_norm] at hPhi
    have hPhi_ub:‖Phi z‖ ≤ ‖C‖+δ:=by
      have:=norm_add_le (Phi z-C) C
      simpa using this.trans (by linarith)
    refine ⟨?_,?_,?_,?_⟩
    · by_contra hgt
      push Not at hgt
      have h10:10 ≤ ‖z‖:=le_trans (le_max_left _ _) hgt.le
      have hbig:=gW h10
      have hR2:10 * (‖C‖+δ+1) < ‖z‖:=lt_of_le_of_lt (le_max_right _ _) hgt
      linarith
    · by_contra hlt
      push Not at hlt
      have hlt':dist z 0 < ε₀':=by
        simpa [dist_zero_right] using lt_of_lt_of_le hlt (min_le_right _ _)
      have xr:‖F z‖ < 1 / M ^ 2:=by
        simpa [dist_eq_norm,hF0] using hε₀' hlt'
      have hT:0 < ‖F z‖:=norm_pos_iff.mpr (fp hzU)
      have rE:Real.sqrt ‖F z‖ < 1 / M:=by
        rw [← Real.sqrt_sq (by positivity:(0:ℝ) ≤ 1 / M)]
        refine Real.sqrt_lt_sqrt hT.le ?_
        simpa [div_pow] using xr
      have hterm_gt:M < ‖((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z‖:=by
        have hs:0 < Real.sqrt ‖F z‖:=Real.sqrt_pos.mpr hT
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hs 3))]
        have nk:(Real.sqrt ‖F z‖ ^ 3)⁻¹ * ‖F z‖ = (Real.sqrt ‖F z‖)⁻¹:=by
          have hsq:Real.sqrt ‖F z‖ ^ 2 = ‖F z‖:=Real.sq_sqrt hT.le
          field_simp [hs.ne']
          linarith
        rw [nk]
        have:=inv_strictAnti₀ hs rE
        simpa [one_div] using this
      have te:‖((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z‖-‖z‖ ≤ ‖Phi z‖:=by
        have:=norm_sub_norm_le (((Real.sqrt ‖F z‖ ^ 3)⁻¹:ℝ) • F z) z
        rw [norm_sub_rev] at this
        simpa [Phi] using this
      have hO:‖z‖ < 1 / 2:=lt_of_lt_of_le hlt (min_le_left _ _)
      linarith
    · by_contra hlt
      push Not at hlt
      have hO:‖z-1‖ ≤ 1 / 2:=(lt_of_lt_of_le hlt (min_le_left _ _)).le
      have h3:=dS hzU hO
      have tk:‖Phi z-1‖ < δ:=by
        have:‖z-1‖ < δ / 3:=lt_of_lt_of_le hlt (min_le_right _ _)
        linarith
      have hC1:4 * δ ≤ ‖C-1‖:=by
        have:δ ≤ (1 / 4) * ‖C-1‖:=mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
        linarith
      have xd:‖C-1‖ ≤ ‖Phi z-C‖+‖Phi z-1‖:=by
        calc ‖C-1‖ = ‖-(Phi z-C)+(Phi z-1)‖:=by ring_nf
          _ ≤ ‖-(Phi z-C)‖+‖Phi z-1‖:=norm_add_le _ _
          _ = ‖Phi z-C‖+‖Phi z-1‖:=by rw [norm_neg]
      linarith
    · by_contra hlt
      push Not at hlt
      have xi: -z ∈ U:=by
        rw [co] at hzU ⊢
        refine ⟨?_,?_,?_⟩
        · intro e; exact hzU.2.1 (by linear_combination -e)
        · intro e; exact hzU.1 (by linear_combination -e)
        · intro e; exact hzU.2.2 (neg_eq_zero.mp e)
      have mE:‖-z-1‖ = ‖z+1‖:=by
        rw [show (-z-1:ℂ) = -(z+1) by ring,norm_neg]
      have hO:‖-z-1‖ ≤ 1 / 2:=by
        rw [mE]; exact (lt_of_lt_of_le hlt (min_le_left _ _)).le
      have h3:=dS xi hO
      rw [qJ,show (-Phi z-1:ℂ) = -(Phi z+1) by ring,norm_neg,mE] at h3
      have tk:‖Phi z+1‖ < δ:=by
        have:‖z+1‖ < δ / 3:=lt_of_lt_of_le hlt (min_le_right _ _)
        linarith
      have hCm1:4 * δ ≤ ‖C+1‖:=by
        have:δ ≤ (1 / 4) * ‖C+1‖:=mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        linarith
      have xd:‖C+1‖ ≤ ‖Phi z-C‖+‖Phi z+1‖:=by
        calc ‖C+1‖ = ‖-(Phi z-C)+(Phi z+1)‖:=by ring_nf
          _ ≤ ‖-(Phi z-C)‖+‖Phi z+1‖:=norm_add_le _ _
          _ = ‖Phi z-C‖+‖Phi z+1‖:=by rw [norm_neg]
      linarith
noncomputable def L_term (d:ℂ):ℂ →L[ℝ] ℂ:=
  ((‖d‖ ^ 3)⁻¹:ℝ) • ContinuousLinearMap.id ℝ ℂ +
    (((-3:ℝ) * (‖d‖ ^ 5)⁻¹) • innerSL ℝ d).smulRight d
noncomputable def DF (z:ℂ):ℂ →L[ℝ] ℂ:=
  L_term (z+1)+L_term (z-1)
noncomputable def Dg (w:ℂ):ℂ →L[ℝ] ℂ:=
  ((Real.sqrt ‖w‖ ^ 3)⁻¹:ℝ) • ContinuousLinearMap.id ℝ ℂ +
    (((-3 / 2:ℝ) * (Real.sqrt ‖w‖ ^ 7)⁻¹) • innerSL ℝ w).smulRight w
noncomputable def DPhi (z:ℂ):ℂ →L[ℝ] ℂ:=
  ContinuousLinearMap.id ℝ ℂ-(Dg (F z)).comp (DF z)
lemma cw (p z:ℂ) (h:z ≠ p) :
    HasStrictFDerivAt (fun y:ℂ => ‖y-p‖) (‖z-p‖⁻¹ • innerSL ℝ (z-p)) z:=by
  have hd:z-p ≠ 0:=sub_ne_zero.mpr h
  have hn:0 < ‖z-p‖:=norm_pos_iff.mpr hd
  have hsq:HasStrictFDerivAt (fun y:ℂ => ‖y-p‖ ^ 2) ((2:ℝ) • innerSL ℝ (z-p)) z:=by
    have h1:=(hasStrictFDerivAt_norm_sq (z-p)).comp z ((hasStrictFDerivAt_id z).sub_const p)
    refine h1.congr_fderiv ?_
    ext v
    simp [Nat.cast_smul_eq_nsmul]
  have ni:=hsq.sqrt (pow_ne_zero 2 hn.ne')
  have rL:(fun y:ℂ => ‖y-p‖) = (fun y:ℂ => Real.sqrt (‖y-p‖ ^ 2)):=by
    funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
  rw [rL]
  refine ni.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply,innerSL_apply_apply,smul_eq_mul,
    Real.sqrt_sq (norm_nonneg _)]
  field_simp [hn.ne']
lemma dt (p z:ℂ) (h:z ≠ p) :
    HasStrictFDerivAt (fun y:ℂ => ((‖y-p‖ ^ 3)⁻¹:ℝ) • (y-p)) (L_term (z-p)) z:=by
  have hd:z-p ≠ 0:=sub_ne_zero.mpr h
  have hn:0 < ‖z-p‖:=norm_pos_iff.mpr hd
  have gE:=cw p z h
  have rH:HasStrictFDerivAt (fun y:ℂ => ‖y-p‖ ^ 3)
      (((3:ℝ) * ‖z-p‖ ^ 2) • (‖z-p‖⁻¹ • innerSL ℝ (z-p))) z:=by
    simpa [Nat.cast_ofNat] using gE.pow 3
  have rJ:HasStrictFDerivAt (fun y:ℂ => (‖y-p‖ ^ 3)⁻¹)
      (((-3:ℝ) * (‖z-p‖ ^ 5)⁻¹) • innerSL ℝ (z-p)) z:=by
    have hi:=(hasStrictDerivAt_inv (pow_ne_zero 3 hn.ne')).comp_hasStrictFDerivAt z rH
    refine hi.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply,innerSL_apply_apply,smul_eq_mul]
    field_simp [hn.ne']
  have nj:=rJ.smul ((hasStrictFDerivAt_id z).sub_const p)
  refine nj.congr_fderiv ?_
  ext v
  simp [L_term,add_comm]
lemma gA {z:ℂ} (hz:z ∈ U):HasStrictFDerivAt F (DF z) z:=by
  rw [co] at hz
  have h1:=dt (-1) z hz.1
  have h2:=dt 1 z hz.2.1
  have xs:F = (fun y:ℂ => ((‖y-(-1)‖ ^ 3)⁻¹:ℝ) • (y-(-1))) +
      (fun y:ℂ => ((‖y-1‖ ^ 3)⁻¹:ℝ) • (y-1)):=by
    funext y; simp [F,sub_neg_eq_add]
  have tG:DF z = L_term (z-(-1))+L_term (z-1):=by
    simp [DF,sub_neg_eq_add]
  rw [xs,tG]
  exact h1.add h2
lemma gz {w:ℂ} (hw:w ≠ 0) :
    HasStrictFDerivAt (fun y:ℂ => ((Real.sqrt ‖y‖ ^ 3)⁻¹:ℝ) • y) (Dg w) w:=by
  have hn:0 < ‖w‖:=norm_pos_iff.mpr hw
  set s:ℝ:=Real.sqrt ‖w‖
  have hs:0 < s:=Real.sqrt_pos.mpr hn
  have hsq:s ^ 2 = ‖w‖:=Real.sq_sqrt hn.le
  have gE:HasStrictFDerivAt (fun y:ℂ => ‖y‖) (‖w‖⁻¹ • innerSL ℝ w) w:=by
    simpa using cw 0 w hw
  have ni:HasStrictFDerivAt (fun y:ℂ => Real.sqrt ‖y‖)
      (((2 * s)⁻¹ * ‖w‖⁻¹) • innerSL ℝ w) w:=by
    have:=gE.sqrt hn.ne'
    refine this.congr_fderiv ?_
    ext v
    simp [s,smul_smul]
  have rH:HasStrictFDerivAt (fun y:ℂ => Real.sqrt ‖y‖ ^ 3)
      (((3:ℝ) * s ^ 2) • (((2 * s)⁻¹ * ‖w‖⁻¹) • innerSL ℝ w)) w:=by
    simpa [Nat.cast_ofNat,s] using ni.pow 3
  have rJ:HasStrictFDerivAt (fun y:ℂ => (Real.sqrt ‖y‖ ^ 3)⁻¹)
      (((-3 / 2:ℝ) * (s ^ 7)⁻¹) • innerSL ℝ w) w:=by
    have hi:=(hasStrictDerivAt_inv (pow_ne_zero 3 hs.ne')).comp_hasStrictFDerivAt w rH
    change HasStrictFDerivAt (fun y:ℂ => (Real.sqrt ‖y‖ ^ 3)⁻¹) _ w at hi
    refine hi.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smul_apply,innerSL_apply_apply,smul_eq_mul]
    rw [← hsq]
    field_simp [hs.ne']
  have nj:=rJ.smul (hasStrictFDerivAt_id w)
  refine nj.congr_fderiv ?_
  ext v
  simp [Dg,s,add_comm]
lemma fz {z:ℂ} (hz:z ∈ U):HasStrictFDerivAt Phi (DPhi z) z:=by
  have hF:=gA hz
  have hg:=(gz (fp hz)).comp z hF
  exact (hasStrictFDerivAt_id z).sub hg
noncomputable def det2 (L:ℂ →L[ℝ] ℂ):ℝ:=
  (L 1).re * (L I).im-(L 1).im * (L I).re
lemma jt (L:ℂ →L[ℝ] ℂ) (u:ℂ) (hu:‖u‖ = 1) :
    det2 L =
      (starRingEnd ℂ u * L u).re * (starRingEnd ℂ u * L (u * I)).im -
      (starRingEnd ℂ u * L u).im * (starRingEnd ℂ u * L (u * I)).re:=by
  have hu2:u.re ^ 2+u.im ^ 2 = 1:=by
    have:=congrArg (fun t:ℝ => t ^ 2) hu
    rw [Complex.sq_norm,Complex.normSq_apply] at this
    simpa [sq] using this
  have hLu:L u = u.re • L 1+u.im • L I:=by
    have tc:u = u.re • (1:ℂ)+u.im • I:=by
      apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im]
    conv_lhs => rw [tc]
    rw [map_add,map_smul,map_smul]
  have xp:L (u * I) = (-u.im) • L 1+u.re • L I:=by
    have hui:u * I = (-u.im) • (1:ℂ)+u.re • I:=by
      apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im]
    rw [hui,map_add,map_smul,map_smul]
  rw [hLu,xp]
  simp only [det2,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  linear_combination
    ((L 1).re * (L I).im-(L 1).im * (L I).re) * (-(u.re ^ 2+u.im ^ 2+1)) * (hu2-1)
def P1 (q r:ℝ):ℝ:=
  -72 * q ^ 3 * r+144 * q ^ 3-36 * q ^ 2 * r ^ 5+84 * q ^ 2 * r ^ 4+132 * q ^ 2 * r
    - 180 * q ^ 2+8 * q * r ^ 7+72 * q * r ^ 5-88 * q * r ^ 4-64 * q * r
    + 72 * q+9 * r ^ 9-9 * r ^ 8-18 * r ^ 5+18 * r ^ 4+9 * r-9
lemma mL {q r:ℝ} (hr0:0 < r) (hr1:r < 1) (hhalf:(1 / 2:ℝ) ≤ r)
    (hqlo:(1-r ^ 4) / 4 ≤ q) (hqhi:q ≤ (1-r ^ 2) / 2) :
    0 < P1 q r:=by
  set u:ℝ:=(1-r ^ 2) / 2-q
  set v:ℝ:=q-(1-r ^ 4) / 4
  have hu:0 ≤ u:=by dsimp only [u]; linarith
  have hv:0 ≤ v:=by dsimp only [v]; linarith
  have huv:0 < u+v:=by
    have:u+v = (1-r ^ 2) ^ 2 / 4:=by dsimp only [u,v]; ring
    rw [this]
    have:0 < 1-r ^ 2:=by nlinarith
    positivity
  set c0:=2 * r * (1-r) ^ 5 * (1+r) * (r ^ 2+1) * (3 * r ^ 2+2 * r+1) ^ 2
  set c1:=4 * (1-r) ^ 5 * (1+r) *
      (9 * r ^ 7+15 * r ^ 6+40 * r ^ 5+55 * r ^ 4+57 * r ^ 3+41 * r ^ 2+26 * r+9)
  set c2:=8 * r * (1-r) ^ 5 * (1+r) *
      (22 * r ^ 4+46 * r ^ 3+45 * r ^ 2+14 * r-1)
  set c3:=16 * r * (1-r) ^ 5 * (1+r) * (2 * r+1) ^ 2
  have hid:16 * (u+v) ^ 3 * P1 q r =
      c0 * u ^ 3+c1 * u ^ 2 * v+c2 * u * v ^ 2+c3 * v ^ 3:=by
    simp only [P1,u,v,c0,c1,c2,c3]; ring
  have h1r:0 < 1-r:=by linarith
  have hc0:0 < c0:=by dsimp only [c0]; positivity
  have hc1:0 < c1:=by dsimp only [c1]; positivity
  have hc2:0 < c2:=by
    have h2:0 < 22 * r ^ 4+46 * r ^ 3+45 * r ^ 2+14 * r-1:=by
      have:0 ≤ 22 * r ^ 4+46 * r ^ 3+45 * r ^ 2:=by positivity
      linarith
    dsimp only [c2]; positivity
  have hc3:0 < c3:=by dsimp only [c3]; positivity
  have nl:0 < 16 * (u+v) ^ 3 * P1 q r:=by
    rw [hid]
    rcases eq_or_lt_of_le hu with hu0 | hup
    · have hvp:0 < v:=by linarith
      have t0:0 ≤ c0 * u ^ 3:=by positivity
      have t1:0 ≤ c1 * u ^ 2 * v:=by positivity
      have t2:0 ≤ c2 * u * v ^ 2:=by positivity
      have t3:0 < c3 * v ^ 3:=by positivity
      linarith
    · have t0:0 < c0 * u ^ 3:=by positivity
      have t1:0 ≤ c1 * u ^ 2 * v:=by positivity
      have t2:0 ≤ c2 * u * v ^ 2:=by positivity
      have t3:0 ≤ c3 * v ^ 3:=by positivity
      linarith
  have lZ:0 < 16 * (u+v) ^ 3:=by positivity
  nlinarith
lemma mK {q r:ℝ} (hr0:0 < r) (hr1:r < 1) (hhalf:r < 1 / 2)
    (hqlo:(1-r ^ 4) / 4 ≤ q) (hq4:q ≤ 1 / 4) :
    0 < P1 q r:=by
  set u:ℝ:=1 / 4-q
  set v:ℝ:=q-(1-r ^ 4) / 4
  have hu:0 ≤ u:=by dsimp only [u]; linarith
  have hv:0 ≤ v:=by dsimp only [v]; linarith
  have huv:0 < u+v:=by
    have:u+v = r ^ 4 / 4:=by dsimp only [u,v]; ring
    rw [this]; positivity
  set d0:=8 * r * (1-r) ^ 5 * (1+r) * (r ^ 2+1) * (3 * r ^ 2+2 * r+1) ^ 2
  set d1:=8 * r * (1-r) ^ 3 *
      (18 * r ^ 9+12 * r ^ 8+14 * r ^ 7+24 * r ^ 6+3 * r ^ 5+19 * r ^ 4+24 * r ^ 3+18 * r ^ 2+9 * r+3)
  set d2:=8 * r * (1-r) *
      (16 * r ^ 9+16 * r ^ 8-92 * r ^ 7+32 * r ^ 6-16 * r ^ 5-16 * r ^ 4+15 * r ^ 3+3 * r ^ 2+3 * r+3)
  set d3:=8 * r * (1-6 * r ^ 4+2 * r ^ 3) * (1-12 * r ^ 4+8 * r ^ 3)
  have hid:64 * (u+v) ^ 3 * P1 q r =
      d0 * u ^ 3+d1 * u ^ 2 * v+d2 * u * v ^ 2+d3 * v ^ 3:=by
    simp only [P1,u,v,d0,d1,d2,d3]; ring
  have hr2:r ^ 2 < 1 / 4:=by nlinarith
  have hr4:r ^ 4 < 1 / 16:=by nlinarith
  have hr5:r ^ 5 < 1 / 32:=by nlinarith
  have hr7:r ^ 7 < 1 / 128:=by nlinarith
  have h1r:0 < 1-r:=by linarith
  have hd0:0 < d0:=by dsimp only [d0]; positivity
  have hd1:0 < d1:=by dsimp only [d1]; positivity
  have hd2:0 < d2:=by
    have h2:0 < 16 * r ^ 9+16 * r ^ 8-92 * r ^ 7+32 * r ^ 6-16 * r ^ 5-16 * r ^ 4+15 * r ^ 3+3 * r ^ 2+3 * r+3:=by
      have lY:0 ≤ 16 * r ^ 9+16 * r ^ 8+32 * r ^ 6+15 * r ^ 3+3 * r ^ 2+3 * r:=by positivity
      linarith
    dsimp only [d2]; positivity
  have hd3:0 < d3:=by
    have h1:0 < 1-6 * r ^ 4+2 * r ^ 3:=by
      have:0 ≤ 2 * r ^ 3:=by positivity
      linarith
    have h2:0 < 1-12 * r ^ 4+8 * r ^ 3:=by
      have:0 ≤ 8 * r ^ 3:=by positivity
      linarith
    dsimp only [d3]; positivity
  have nl:0 < 64 * (u+v) ^ 3 * P1 q r:=by
    rw [hid]
    rcases eq_or_lt_of_le hu with hu0 | hup
    · have hvp:0 < v:=by linarith
      have t0:0 ≤ d0 * u ^ 3:=by positivity
      have t1:0 ≤ d1 * u ^ 2 * v:=by positivity
      have t2:0 ≤ d2 * u * v ^ 2:=by positivity
      have t3:0 < d3 * v ^ 3:=by positivity
      linarith
    · have t0:0 < d0 * u ^ 3:=by positivity
      have t1:0 ≤ d1 * u ^ 2 * v:=by positivity
      have t2:0 ≤ d2 * u * v ^ 2:=by positivity
      have t3:0 ≤ d3 * v ^ 3:=by positivity
      linarith
  have lZ:0 < 64 * (u+v) ^ 3:=by positivity
  nlinarith
lemma sI {q r:ℝ} (hr0:0 < r) (hr1:r < 1)
    (hqlo:(1-r ^ 4) / 4 ≤ q) (hqhi:q ≤ (1-r ^ 2) / 2) (hq4:q ≤ 1 / 4) :
    0 < P1 q r:=by
  by_cases hhalf:(1 / 2:ℝ) ≤ r
  · exact mL hr0 hr1 hhalf hqlo hqhi
  · exact mK hr0 hr1 (lt_of_not_ge hhalf) hqlo hq4
lemma kn {a b c s r:ℝ} (ha:0 < a) (hb:0 < b) (hr:0 < r)
    (hcs:c ^ 2+s ^ 2 = 1) (hr4:r ^ 4 = a ^ 4+2 * a ^ 2 * b ^ 2 * c+b ^ 4) :
    let Fx:ℝ:=a ^ 2+b ^ 2 * c
    let Fy:ℝ:=b ^ 2 * s
    let m11:ℝ:= -2 * a ^ 3+b ^ 3 * (1-3 * c ^ 2)
    let m12:ℝ:= -3 * b ^ 3 * c * s
    let m22:ℝ:=a ^ 3+b ^ 3 * (1-3 * s ^ 2)
    let A11:ℝ:=r ^ 4 * m11-3 / 2 * (Fx * m11+Fy * m12) * Fx
    let A21:ℝ:=r ^ 4 * m12-3 / 2 * (Fx * m11+Fy * m12) * Fy
    let A12:ℝ:=r ^ 4 * m12-3 / 2 * (Fx * m12+Fy * m22) * Fx
    let A22:ℝ:=r ^ 4 * m22-3 / 2 * (Fx * m12+Fy * m22) * Fy
    0 < ((r ^ 7-A11) * (r ^ 7-A22)-A21 * A12) / r ^ 14:=by
  intro Fx Fy m11 m12 m22 A11 A21 A12 A22
  have hs2:s ^ 2 = 1-c ^ 2:=by linarith
  have htr:A11+A22 =
      (a+b) * (4 * a ^ 6-4 * a ^ 5 * b+8 * a ^ 4 * b ^ 2 * c+4 * a ^ 4 * b ^ 2 +
        9 * a ^ 3 * b ^ 3 * c ^ 2-8 * a ^ 3 * b ^ 3 * c-9 * a ^ 3 * b ^ 3 +
        8 * a ^ 2 * b ^ 4 * c+4 * a ^ 2 * b ^ 4-4 * a * b ^ 5+4 * b ^ 6) / 2:=by
    simp only [A11,A22,m11,m12,m22,Fx,Fy]
    linear_combination
      (-a ^ 3-3 * b ^ 3 * c ^ 2-3 * b ^ 3 * s ^ 2+2 * b ^ 3) * hr4 +
      (3 * b ^ 3 * (-2 * a ^ 4-a ^ 3 * b+2 * a ^ 2 * b ^ 2 * c+3 * b ^ 4 * c ^ 2+3 * b ^ 4 * s ^ 2) / 2) * hs2
  have tt:A11 * A22-A21 * A12 =
      r ^ 8 * ((2 * a ^ 6+9 * a ^ 3 * b ^ 3 * c ^ 2-5 * a ^ 3 * b ^ 3+2 * b ^ 6) / 2):=by
    have lZ:A11 * A22-A21 * A12 =
        r ^ 4 * (r ^ 4-3 / 2 * (Fx ^ 2+Fy ^ 2)) * (m11 * m22-m12 ^ 2):=by
      simp only [A11,A22,A21,A12]; ring
    have hF2:Fx ^ 2+Fy ^ 2 = r ^ 4:=by
      simp only [Fx,Fy]; linear_combination b ^ 4 * hs2-hr4
    have rQ:m11 * m22-m12 ^ 2 =
        -(2 * a ^ 6+9 * a ^ 3 * b ^ 3 * c ^ 2-5 * a ^ 3 * b ^ 3+2 * b ^ 6):=by
      simp only [m11,m12,m22]
      linear_combination (3 * b ^ 3 * (2 * a ^ 3-b ^ 3)) * hs2
    rw [lZ,hF2,rQ]; ring
  set S:ℝ:=a+b
  have hS:0 < S:=by positivity
  set q:ℝ:=a * b / S ^ 2
  set r1:ℝ:=r / S
  have tj:8 * a * b * r ^ 7 * (((r ^ 7-A11) * (r ^ 7-A22)-A21 * A12) / r ^ 14) = S ^ 9 * P1 q r1:=by
    have oo:8 * a * b * r ^ 7 * (((r ^ 7-A11) * (r ^ 7-A22)-A21 * A12) / r ^ 14) =
        8 * a * b * (r ^ 7-(A11+A22)+(A11 * A22-A21 * A12) / r ^ 7):=by
      field_simp [hr.ne']; ring
    rw [oo,htr,tt]
    have tq:r ^ 8 * ((2 * a ^ 6+9 * a ^ 3 * b ^ 3 * c ^ 2-5 * a ^ 3 * b ^ 3+2 * b ^ 6) / 2) / r ^ 7 =
        r * (2 * a ^ 6+9 * a ^ 3 * b ^ 3 * c ^ 2-5 * a ^ 3 * b ^ 3+2 * b ^ 6) / 2:=by
      field_simp [hr.ne']
    rw [tq]
    have rP:S ^ 9 * P1 q r1 =
        -72 * (a * b) ^ 3 * r * (a+b) ^ 2+144 * (a * b) ^ 3 * (a+b) ^ 3 -
        36 * (a * b) ^ 2 * r ^ 5+84 * (a * b) ^ 2 * r ^ 4 * (a+b) +
        132 * (a * b) ^ 2 * r * (a+b) ^ 4-180 * (a * b) ^ 2 * (a+b) ^ 5 +
        8 * (a * b) * r ^ 7+72 * (a * b) * r ^ 5 * (a+b) ^ 2 -
        88 * (a * b) * r ^ 4 * (a+b) ^ 3-64 * (a * b) * r * (a+b) ^ 6 +
        72 * (a * b) * (a+b) ^ 7+9 * r ^ 9-9 * r ^ 8 * (a+b) -
        18 * r ^ 5 * (a+b) ^ 4+18 * r ^ 4 * (a+b) ^ 5 +
        9 * r * (a+b) ^ 8-9 * (a+b) ^ 9:=by
      simp only [P1,q,r1,S]; field_simp [hS.ne']
    rw [rP]
    have tz:2 * a ^ 2 * b ^ 2 * c = r ^ 4-a ^ 4-b ^ 4:=by linarith only [hr4]
    dsimp only [S]
    linear_combination
      (9 * a ^ 5-7 * a ^ 4 * b-9 * a ^ 4 * r-18 * a ^ 3 * b ^ 2 * c -
        18 * a ^ 2 * b ^ 3 * c+18 * a ^ 2 * b ^ 2 * c * r-7 * a * b ^ 4 -
        9 * a * r ^ 4+9 * b ^ 5-9 * b ^ 4 * r-9 * b * r ^ 4+9 * r ^ 5) * tz
  have mq:0 < r1:=div_pos hr hS
  have tv: -1 ≤ c:=by nlinarith only [hcs,sq_nonneg s]
  have tw:c ≤ 1:=by nlinarith only [hcs,sq_nonneg s]
  have rG:0 < q:=by positivity
  have hq4:q ≤ 1 / 4:=by
    rw [show q = a * b / (a+b) ^ 2 from rfl,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg (a-b)]
  have nm:1-4 * q ≤ r1 ^ 4:=by
    have h1:(a ^ 2-b ^ 2) ^ 2 ≤ r ^ 4:=by
      have:r ^ 4-(a ^ 2-b ^ 2) ^ 2 = 2 * a ^ 2 * b ^ 2 * (c+1):=by linarith only [hr4]
      have lY:0 ≤ 2 * a ^ 2 * b ^ 2 * (c+1):=by
        have:0 ≤ c+1:=by linarith only [tv]
        positivity
      linarith only [this,lY]
    have h2:(1-4 * q) * S ^ 4 = (a ^ 2-b ^ 2) ^ 2:=by
      simp only [q,S]; field_simp [hS.ne']; ring
    have h3:r1 ^ 4 * S ^ 4 = r ^ 4:=by
      simp only [r1]; field_simp [hS.ne']
    have hS4:0 < S ^ 4:=pow_pos hS 4
    nlinarith only [h1,h2,h3,hS4]
  have nn:r1 ^ 4 ≤ (1-2 * q) ^ 2:=by
    have h1:r ^ 4 ≤ (a ^ 2+b ^ 2) ^ 2:=by
      have:(a ^ 2+b ^ 2) ^ 2-r ^ 4 = 2 * a ^ 2 * b ^ 2 * (1-c):=by linarith only [hr4]
      have lY:0 ≤ 2 * a ^ 2 * b ^ 2 * (1-c):=by
        have:0 ≤ 1-c:=by linarith only [tw]
        positivity
      linarith only [this,lY]
    have h2:(1-2 * q) ^ 2 * S ^ 4 = (a ^ 2+b ^ 2) ^ 2:=by
      simp only [q,S]; field_simp [hS.ne']; ring
    have h3:r1 ^ 4 * S ^ 4 = r ^ 4:=by
      simp only [r1]; field_simp [hS.ne']
    have hS4:0 < S ^ 4:=pow_pos hS 4
    nlinarith only [h1,h2,h3,hS4]
  have ku:r1 ^ 2 ≤ 1-2 * q:=by
    have hnn:0 ≤ 1-2 * q:=by linarith only [hq4]
    nlinarith only [nn,hnn,sq_nonneg r1]
  have lW:r1 < 1:=by nlinarith only [ku,rG,mq]
  have hP1:0 < P1 q r1:=sI mq lW (by linarith only [nm]) (by linarith only [ku]) hq4
  have no:0 < 8 * a * b * r ^ 7 * (((r ^ 7-A11) * (r ^ 7-A22)-A21 * A12) / r ^ 14):=by
    rw [tj]; positivity
  have lZ:0 < 8 * a * b * r ^ 7:=by positivity
  nlinarith only [no,lZ]
lemma bW (u x y:ℂ) (hu:‖u‖ = 1) :
    ⟪u * x,u * y⟫ = ⟪x,y⟫:=by
  have hu2:u.re ^ 2+u.im ^ 2 = 1:=by
    have:=congrArg (fun t:ℝ => t ^ 2) hu
    rw [Complex.sq_norm,Complex.normSq_apply] at this
    simpa [sq] using this
  simp only [Complex.inner,RCLike.re_to_complex,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  linear_combination (x.re * y.re+x.im * y.im) * hu2
lemma cX (u:ℂ) (hu:‖u‖ = 1) (w:ℂ) :
    u * (starRingEnd ℂ u * w) = w:=by
  have h:u * starRingEnd ℂ u = 1:=by
    rw [Complex.mul_conj,← Complex.sq_norm,hu]; norm_num
  rw [← mul_assoc,h,one_mul]
lemma aY (u:ℂ) (hu:‖u‖ = 1) (w:ℂ) :
    starRingEnd ℂ u * (u * w) = w:=by
  have h:starRingEnd ℂ u * u = 1:=by
    rw [Complex.conj_mul',hu]; norm_num
  rw [← mul_assoc,h,one_mul]
lemma km {z:ℂ} (hz:z ∈ U):0 < det2 (DPhi z):=by
  have hz':=co.mp hz
  have hz1:z+1 ≠ 0:=fun e => hz'.1 (eq_neg_of_add_eq_zero_left e)
  have hz2:z-1 ≠ 0:=sub_ne_zero.mpr hz'.2.1
  have hr1:0 < ‖z+1‖:=norm_pos_iff.mpr hz1
  have hr2:0 < ‖z-1‖:=norm_pos_iff.mpr hz2
  have hF0:F z ≠ 0:=fp hz
  have hFn:0 < ‖F z‖:=norm_pos_iff.mpr hF0
  set a:ℝ:=‖z+1‖⁻¹
  set b:ℝ:=‖z-1‖⁻¹
  have ha:0 < a:=inv_pos.mpr hr1
  have hb:0 < b:=inv_pos.mpr hr2
  set u:ℂ:=a • (z+1)
  have hu:‖u‖ = 1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,inv_mul_cancel₀ hr1.ne']
  set v:ℂ:=starRingEnd ℂ u * (b • (z-1))
  have hv:‖v‖ = 1:=by
    rw [norm_mul,Complex.norm_conj,hu,one_mul,norm_smul,Real.norm_eq_abs,
      abs_of_pos hb,inv_mul_cancel₀ hr2.ne']
  set c:ℝ:=v.re
  set s:ℝ:=v.im
  have hcs:c ^ 2+s ^ 2 = 1:=by
    have:=congrArg (fun t:ℝ => t ^ 2) hv
    rw [Complex.sq_norm,Complex.normSq_apply] at this
    simpa [c,s,sq] using this
  have rB:z+1 = u * ((‖z+1‖:ℝ):ℂ):=by
    simp only [u,Complex.real_smul]
    have:(a:ℂ) * (‖z+1‖:ℂ) = 1:=by
      exact_mod_cast inv_mul_cancel₀ hr1.ne'
    calc z+1 = ((a:ℂ) * (‖z+1‖:ℂ)) * (z+1):=by rw [this,one_mul]
      _ = (a:ℂ) * (z+1) * (‖z+1‖:ℂ):=by ring
  have mE:z-1 = u * ((‖z-1‖:ℝ) • v):=by
    rw [Complex.real_smul,mul_comm ((‖z-1‖:ℝ):ℂ) v,← mul_assoc,
      cX u hu]
    simp only [Complex.real_smul]
    have:(b:ℂ) * (‖z-1‖:ℂ) = 1:=by
      exact_mod_cast inv_mul_cancel₀ hr2.ne'
    calc z-1 = ((b:ℂ) * (‖z-1‖:ℂ)) * (z-1):=by rw [this,one_mul]
      _ = (b:ℂ) * (z-1) * (‖z-1‖:ℂ):=by ring
  have ma:starRingEnd ℂ u * F z = ((a ^ 2:ℝ):ℂ)+(b ^ 2:ℝ) • v:=by
    simp only [F,mul_add]
    have t1:starRingEnd ℂ u * (((‖z+1‖ ^ 3)⁻¹:ℝ) • (z+1)) = ((a ^ 2:ℝ):ℂ):=by
      conv_lhs => rhs; rhs; rw [rB]
      rw [show ((‖z+1‖ ^ 3)⁻¹:ℝ) • (u * ((‖z+1‖:ℝ):ℂ)) =
        u * (((‖z+1‖ ^ 3)⁻¹ * ‖z+1‖:ℝ):ℂ) by simp [Complex.real_smul]; ring]
      rw [aY u hu]
      exact_mod_cast (show (‖z+1‖ ^ 3)⁻¹ * ‖z+1‖ = a ^ 2 by simp [a]; field_simp [hr1.ne'])
    have t2:starRingEnd ℂ u * (((‖z-1‖ ^ 3)⁻¹:ℝ) • (z-1)) = (b ^ 2:ℝ) • v:=by
      conv_lhs => rhs; rhs; rw [mE]
      rw [show ((‖z-1‖ ^ 3)⁻¹:ℝ) • (u * ((‖z-1‖:ℝ) • v)) =
        u * ((((‖z-1‖ ^ 3)⁻¹ * ‖z-1‖:ℝ)) • v) by simp [Complex.real_smul]; ring]
      rw [aY u hu]
      congr 1
      simp [b]; field_simp [hr2.ne']
    rw [t1,t2]
  set r:ℝ:=Real.sqrt ‖F z‖
  have hr:0 < r:=Real.sqrt_pos.mpr hFn
  have hr4:r ^ 4 = a ^ 4+2 * a ^ 2 * b ^ 2 * c+b ^ 4:=by
    have rI:‖F z‖ = ‖starRingEnd ℂ u * F z‖:=by
      rw [norm_mul,Complex.norm_conj,hu,one_mul]
    have hr4':r ^ 4 = ‖starRingEnd ℂ u * F z‖ ^ 2:=by
      rw [← rI,show r ^ 4 = (r ^ 2) ^ 2 by ring,Real.sq_sqrt hFn.le]
    rw [hr4',Complex.sq_norm,Complex.normSq_apply,ma]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.smul_re,Complex.add_im,
      Complex.ofReal_im,Complex.smul_im,zero_add,smul_eq_mul]
    change (a ^ 2+b ^ 2 * c) * (a ^ 2+b ^ 2 * c)+b ^ 2 * s * (b ^ 2 * s) = _
    linear_combination b ^ 4 * hcs
  have iR:∀ w:ℂ,
      starRingEnd ℂ u * DF z (u * w) =
        ((a ^ 3:ℝ) • w-(3 * a ^ 3 * w.re) • (1:ℂ)) +
        ((b ^ 3:ℝ) • w-(3 * b ^ 3 * (c * w.re+s * w.im)) • v):=by
    intro w
    simp only [DF,ContinuousLinearMap.add_apply,mul_add]
    have h1:starRingEnd ℂ u * L_term (z+1) (u * w) =
        (a ^ 3:ℝ) • w-(3 * a ^ 3 * w.re) • (1:ℂ):=by
      simp only [L_term,ContinuousLinearMap.add_apply,ContinuousLinearMap.coe_smul',
        Pi.smul_apply,ContinuousLinearMap.coe_id',id_eq,ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply,smul_eq_mul]
      have hin:⟪z+1,u * w⟫ = ‖z+1‖ * w.re:=by
        conv_lhs => rw [rB]
        rw [bW u ((‖z+1‖:ℝ):ℂ) w hu]
        simp [Complex.inner]; ring
      rw [hin,mul_add]
      have p1:starRingEnd ℂ u * (((‖z+1‖ ^ 3)⁻¹:ℝ) • (u * w)) = (a ^ 3:ℝ) • w:=by
        rw [show ((‖z+1‖ ^ 3)⁻¹:ℝ) • (u * w) = u * (((‖z+1‖ ^ 3)⁻¹:ℝ) • w) by
          simp [Complex.real_smul]; ring]
        rw [aY u hu]; simp [a]
      have p2:starRingEnd ℂ u * ((-3 * (‖z+1‖ ^ 5)⁻¹ * (‖z+1‖ * w.re)) • (z+1)) =
          -((3 * a ^ 3 * w.re) • (1:ℂ)):=by
        conv_lhs => rhs; rhs; rw [rB]
        rw [show (-3 * (‖z+1‖ ^ 5)⁻¹ * (‖z+1‖ * w.re)) • (u * ((‖z+1‖:ℝ):ℂ)) =
          u * (((-3 * (‖z+1‖ ^ 5)⁻¹ * (‖z+1‖ * w.re) * ‖z+1‖:ℝ)) • (1:ℂ)) by
            simp [Complex.real_smul]; ring]
        rw [aY u hu,← neg_smul]
        congr 1; simp [a]; field_simp [hr1.ne']
      rw [p1,p2]; abel
    have h2:starRingEnd ℂ u * L_term (z-1) (u * w) =
        (b ^ 3:ℝ) • w-(3 * b ^ 3 * (c * w.re+s * w.im)) • v:=by
      simp only [L_term,ContinuousLinearMap.add_apply,ContinuousLinearMap.coe_smul',
        Pi.smul_apply,ContinuousLinearMap.coe_id',id_eq,ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply,smul_eq_mul]
      have hin:⟪z-1,u * w⟫ = ‖z-1‖ * (c * w.re+s * w.im):=by
        conv_lhs => rw [mE]
        rw [bW u ((‖z-1‖:ℝ) • v) w hu]
        simp only [Complex.inner,RCLike.re_to_complex,Complex.mul_re,Complex.conj_re,
          Complex.conj_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
        change w.re * (‖z-1‖ * c)-w.im * -(‖z-1‖ * s) = _
        ring
      rw [hin,mul_add]
      have p1:starRingEnd ℂ u * (((‖z-1‖ ^ 3)⁻¹:ℝ) • (u * w)) = (b ^ 3:ℝ) • w:=by
        rw [show ((‖z-1‖ ^ 3)⁻¹:ℝ) • (u * w) = u * (((‖z-1‖ ^ 3)⁻¹:ℝ) • w) by
          simp [Complex.real_smul]; ring]
        rw [aY u hu]; simp [b]
      have p2:starRingEnd ℂ u * ((-3 * (‖z-1‖ ^ 5)⁻¹ * (‖z-1‖ * (c * w.re+s * w.im))) • (z-1)) =
          -((3 * b ^ 3 * (c * w.re+s * w.im)) • v):=by
        conv_lhs => rhs; rhs; rw [mE]
        rw [show (-3 * (‖z-1‖ ^ 5)⁻¹ * (‖z-1‖ * (c * w.re+s * w.im))) • (u * ((‖z-1‖:ℝ) • v)) =
          u * (((-3 * (‖z-1‖ ^ 5)⁻¹ * (‖z-1‖ * (c * w.re+s * w.im)) * ‖z-1‖:ℝ)) • v) by
            simp [Complex.real_smul]; ring]
        rw [aY u hu,← neg_smul]
        congr 1; simp [b]; field_simp [hr2.ne']
      rw [p1,p2]; abel
    rw [h1,h2]
    congr 1; congr 1; congr 1; ring
  set Fx:ℝ:=a ^ 2+b ^ 2 * c
  set Fy:ℝ:=b ^ 2 * s
  have nC:(starRingEnd ℂ u * F z).re = Fx:=by
    rw [ma]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.smul_re,smul_eq_mul]
    rfl
  have nD:(starRingEnd ℂ u * F z).im = Fy:=by
    rw [ma]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.smul_im,smul_eq_mul,zero_add]
    rfl
  have ot:∀ y:ℂ,
      starRingEnd ℂ u * Dg (F z) (u * y) =
        (r ^ 3)⁻¹ • y-((3 / 2:ℝ) * (r ^ 7)⁻¹ * (Fx * y.re+Fy * y.im)) • (starRingEnd ℂ u * F z):=by
    intro y
    simp only [Dg,ContinuousLinearMap.add_apply,ContinuousLinearMap.coe_smul',
      Pi.smul_apply,ContinuousLinearMap.coe_id',id_eq,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,smul_eq_mul]
    have hFu:F z = u * (starRingEnd ℂ u * F z):=(cX u hu (F z)).symm
    have hin:⟪F z,u * y⟫ = Fx * y.re+Fy * y.im:=by
      conv_lhs => rw [hFu]
      rw [bW u (starRingEnd ℂ u * F z) y hu]
      simp only [Complex.inner,RCLike.re_to_complex,Complex.mul_re,Complex.conj_re,
        Complex.conj_im,nC,nD]
      ring
    rw [hin,mul_add]
    have p1:starRingEnd ℂ u * (((r ^ 3)⁻¹:ℝ) • (u * y)) = ((r ^ 3)⁻¹:ℝ) • y:=by
      rw [show ((r ^ 3)⁻¹:ℝ) • (u * y) = u * (((r ^ 3)⁻¹:ℝ) • y) by
        simp [Complex.real_smul]; ring]
      rw [aY u hu]
    have p2:starRingEnd ℂ u * (((-3 / 2:ℝ) * (r ^ 7)⁻¹ * (Fx * y.re+Fy * y.im)) • F z) =
        -(((3 / 2:ℝ) * (r ^ 7)⁻¹ * (Fx * y.re+Fy * y.im)) • (starRingEnd ℂ u * F z)):=by
      simp [Complex.real_smul]; ring
    change starRingEnd ℂ u * (((r ^ 3)⁻¹:ℝ) • (u * y)) +
        starRingEnd ℂ u * (((-3 / 2:ℝ) * (r ^ 7)⁻¹ * (Fx * y.re+Fy * y.im)) • F z) = _
    rw [p1,p2]; abel
  have gx:∀ w:ℂ,
      starRingEnd ℂ u * DPhi z (u * w) =
        w-((r ^ 3)⁻¹ • (starRingEnd ℂ u * DF z (u * w)) -
          ((3 / 2:ℝ) * (r ^ 7)⁻¹ * (Fx * (starRingEnd ℂ u * DF z (u * w)).re +
            Fy * (starRingEnd ℂ u * DF z (u * w)).im)) • (starRingEnd ℂ u * F z)):=by
    intro w
    simp only [DPhi,ContinuousLinearMap.sub_apply,ContinuousLinearMap.coe_id',id_eq,
      ContinuousLinearMap.comp_apply,mul_sub]
    rw [aY u hu w]
    have xu:DF z (u * w) = u * (starRingEnd ℂ u * DF z (u * w)):=
      (cX u hu _).symm
    conv_lhs => rhs; rw [xu]
    rw [ot]
  set m11:ℝ:= -2 * a ^ 3+b ^ 3 * (1-3 * c ^ 2)
  set m12:ℝ:= -3 * b ^ 3 * c * s
  set m22:ℝ:=a ^ 3+b ^ 3 * (1-3 * s ^ 2)
  have mw:(starRingEnd ℂ u * DF z (u * 1)).re = m11:=by
    rw [iR 1]; simp only [Complex.add_re,Complex.sub_re,Complex.smul_re,Complex.one_re,
      Complex.one_im,smul_eq_mul,mul_zero,add_zero,mul_one]; change _ = _; simp only [m11,c]; ring
  have mx:(starRingEnd ℂ u * DF z (u * 1)).im = m12:=by
    rw [iR 1]; simp only [Complex.add_im,Complex.sub_im,Complex.smul_im,Complex.one_re,
      Complex.one_im,smul_eq_mul,mul_zero,add_zero,mul_one]; change _ = _; simp only [m12,s]; ring
  have mu:(starRingEnd ℂ u * DF z (u * I)).re = m12:=by
    rw [iR I]; simp only [Complex.add_re,Complex.sub_re,Complex.smul_re,Complex.I_re,
      Complex.I_im,Complex.one_re,smul_eq_mul,mul_zero,zero_add,mul_one]; change _ = _; simp only [m12,c]; ring
  have mv:(starRingEnd ℂ u * DF z (u * I)).im = m22:=by
    rw [iR I]; simp only [Complex.add_im,Complex.sub_im,Complex.smul_im,Complex.I_re,
      Complex.I_im,Complex.one_im,smul_eq_mul,mul_zero,zero_add,mul_one]; change _ = _; simp only [m22,s]; ring
  set A11:ℝ:=r ^ 4 * m11-3 / 2 * (Fx * m11+Fy * m12) * Fx
  set A21:ℝ:=r ^ 4 * m12-3 / 2 * (Fx * m11+Fy * m12) * Fy
  set A12:ℝ:=r ^ 4 * m12-3 / 2 * (Fx * m12+Fy * m22) * Fx
  set A22:ℝ:=r ^ 4 * m22-3 / 2 * (Fx * m12+Fy * m22) * Fy
  have h11:(starRingEnd ℂ u * DPhi z u).re = (r ^ 7-A11) / r ^ 7:=by
    rw [show DPhi z u = DPhi z (u * 1) by rw [mul_one],gx 1]
    simp only [Complex.sub_re,Complex.one_re,Complex.smul_re,mw,mx,nC,smul_eq_mul]
    simp only [A11]; field_simp [hr.ne']
  have h21:(starRingEnd ℂ u * DPhi z u).im = -A21 / r ^ 7:=by
    rw [show DPhi z u = DPhi z (u * 1) by rw [mul_one],gx 1]
    simp only [Complex.sub_im,Complex.one_im,Complex.smul_im,mw,mx,nD,smul_eq_mul]
    simp only [A21]; field_simp [hr.ne']; ring
  have h12:(starRingEnd ℂ u * DPhi z (u * I)).re = -A12 / r ^ 7:=by
    rw [gx I]
    simp only [Complex.sub_re,Complex.I_re,Complex.smul_re,mu,mv,nC,smul_eq_mul]
    simp only [A12]; field_simp [hr.ne']; ring
  have h22:(starRingEnd ℂ u * DPhi z (u * I)).im = (r ^ 7-A22) / r ^ 7:=by
    rw [gx I]
    simp only [Complex.sub_im,Complex.I_im,Complex.smul_im,mu,mv,nD,smul_eq_mul]
    simp only [A22]; field_simp [hr.ne']
  have op:det2 (DPhi z) =
      ((r ^ 7-A11) * (r ^ 7-A22)-A21 * A12) / r ^ 14:=by
    rw [jt (DPhi z) u hu,h11,h21,h12,h22]
    field_simp [hr.ne']
  rw [op]
  exact kn ha hb hr hcs hr4
noncomputable def equivOfDet2NeZero (L:ℂ →L[ℝ] ℂ) (hd:det2 L ≠ 0):ℂ ≃L[ℝ] ℂ:=by
  set a11:=(L 1).re
  set a21:=(L 1).im
  set a12:=(L I).re
  set a22:=(L I).im
  set d:=det2 L
  let M:ℂ →L[ℝ] ℂ:=
    ((d⁻¹ * a22) • Complex.reCLM-(d⁻¹ * a12) • Complex.imCLM).smulRight (1:ℂ) +
    ((-(d⁻¹ * a21)) • Complex.reCLM+(d⁻¹ * a11) • Complex.imCLM).smulRight I
  have jr:∀ w:ℂ,L w = (a11 * w.re+a12 * w.im) • (1:ℂ)+(a21 * w.re+a22 * w.im) • I:=by
    intro w
    have hw:w = w.re • (1:ℂ)+w.im • I:=by
      apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im]
    conv_lhs => rw [hw]
    rw [map_add,map_smul,map_smul]
    apply Complex.ext <;> simp [a11,a21,a12,a22,Complex.smul_re,Complex.smul_im] <;> ring
  have nz:∀ w:ℂ,(M w).re = d⁻¹ * (a22 * w.re-a12 * w.im):=by
    intro w
    simp [M,Complex.smul_re]
    ring
  have nA:∀ w:ℂ,(M w).im = d⁻¹ * (-a21 * w.re+a11 * w.im):=by
    intro w
    simp [M,Complex.smul_im]
    ring
  have hLM:∀ w:ℂ,L (M w) = w:=by
    intro w
    rw [jr]
    have hd':a11 * a22-a21 * a12 = d:=rfl
    apply Complex.ext
    · simp only [Complex.add_re,Complex.smul_re,Complex.one_re,Complex.I_re,
        nz,nA,smul_eq_mul,mul_one,mul_zero,add_zero]
      field_simp [hd]
      linear_combination w.re * hd'
    · simp only [Complex.add_im,Complex.smul_im,Complex.one_im,Complex.I_im,
        nz,nA,smul_eq_mul,mul_one,mul_zero,zero_add]
      field_simp [hd]
      linear_combination w.im * hd'
  have hML:∀ w:ℂ,M (L w) = w:=by
    intro w
    have hd':a11 * a22-a21 * a12 = d:=rfl
    apply Complex.ext
    · rw [nz,jr]
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
        smul_eq_mul,mul_one,mul_zero,add_zero,zero_add]
      field_simp [hd]
      linear_combination w.re * hd'
    · rw [nA,jr]
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
        Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
        smul_eq_mul,mul_one,mul_zero,add_zero,zero_add]
      field_simp [hd]
      linear_combination w.im * hd'
  exact ContinuousLinearEquiv.equivOfInverse L M hML hLM
lemma fA (L:ℂ →L[ℝ] ℂ) (hd:det2 L ≠ 0) :
    ((equivOfDet2NeZero L hd:ℂ ≃L[ℝ] ℂ):ℂ →L[ℝ] ℂ) = L:=by
  ext w; rfl
lemma cd (C₀:ℂ) (hC₀:C₀ ∈ V) :
    ∃ N:Set ℂ,IsOpen N/\C₀ ∈ N/\
      ∀ C ∈ N,(Phi ⁻¹' {C} ∩ U).encard = (Phi ⁻¹' {C₀} ∩ U).encard:=by
  classical
  obtain ⟨δ,hδ,K,hKcomp,hKU,hKsub⟩:=iB hC₀
  set S:Set ℂ:=Phi ⁻¹' {C₀} ∩ U
  have hSK:S ⊆ K:=by
    rintro z ⟨hzPhi,hzU⟩
    exact hKsub ⟨by simpa [Metric.mem_closedBall,show Phi z = C₀ from hzPhi] using hδ.le,hzU⟩
  have tE:∀ z ∈ U,∃ e:OpenPartialHomeomorph ℂ ℂ,
      (∀ y,e y = Phi y)/\z ∈ e.source:=by
    intro z hz
    let L:=equivOfDet2NeZero (DPhi z) (km hz).ne'
    have hsf:HasStrictFDerivAt Phi (L:ℂ →L[ℝ] ℂ) z:=by
      rw [fA]; exact fz hz
    exact ⟨hsf.toOpenPartialHomeomorph Phi,fun _ => rfl,hsf.mem_toOpenPartialHomeomorph_source⟩
  have or:IsCompact S:=by
    haveI:CompactSpace K:=isCompact_iff_compactSpace.mp hKcomp
    have tu:Continuous (K.restrict Phi):=
      continuousOn_iff_continuous_restrict.mp (fo.mono hKU)
    have hcl:IsClosed ((K.restrict Phi) ⁻¹' {C₀}):=isClosed_singleton.preimage tu
    have jn:((Subtype.val:K->ℂ) '' ((K.restrict Phi) ⁻¹' {C₀})) = S:=by
      ext z; constructor
      · rintro ⟨⟨y,hyK⟩,hyPhi,rfl⟩
        exact ⟨hyPhi,hKU hyK⟩
      · intro hz
        exact ⟨⟨z,hSK hz⟩,hz.1,rfl⟩
    rw [← jn]
    exact hcl.isCompact.image continuous_subtype_val
  have ny:S.Finite:=by
    have xm:∀ z ∈ S,∃ W:Set ℂ,IsOpen W/\z ∈ W/\S ∩ W = {z}:=by
      intro z hz
      obtain ⟨e,he,hzs⟩:=tE z hz.2
      refine ⟨e.source,e.open_source,hzs,?_⟩
      ext y; constructor
      · rintro ⟨hyS,hys⟩
        have heq:e y = e z:=by rw [he,he]; exact hyS.1.trans hz.1.symm
        exact e.injOn hys hzs heq
      · rintro rfl; exact ⟨hz,hzs⟩
    choose W₀ hW₀open hW₀mem hW₀cap using xm
    let W':ℂ->Set ℂ:=fun z => if hz:z ∈ S then W₀ z hz else ∅
    have hW'open:∀ z ∈ S,IsOpen (W' z):=fun z hz => by simpa [W',hz] using hW₀open z hz
    have hW'cov:S ⊆ ⋃ z ∈ S,W' z:=fun z hz => Set.mem_biUnion hz (by simpa [W',hz] using hW₀mem z hz)
    obtain ⟨t,htS,htfin,htsub⟩:=or.elim_finite_subcover_image hW'open hW'cov
    have jn:S ⊆ t:=by
      intro y hy
      obtain ⟨z,hzt,hyW⟩:=Set.mem_iUnion₂.mp (htsub hy)
      have hzS:z ∈ S:=htS hzt
      simp only [W',dif_pos hzS] at hyW
      have hyz:y = z:=by
        have:y ∈ S ∩ W₀ z hzS:=⟨hy,hyW⟩
        rw [hW₀cap z hzS] at this
        exact this
      rwa [hyz]
    exact htfin.subset jn
  set F₀:Fs ℂ:=ny.toFinset
  have hF₀_coe:(F₀:Set ℂ) = S:=ny.coe_toFinset
  choose e he_eq he_src using fun (z:ℂ) (hz:z ∈ F₀) =>
    tE z ((hF₀_coe ▸ hz:z ∈ S).2)
  have xh:∃ ρ > 0,∀ z ∈ F₀,∀ z' ∈ F₀,z ≠ z'->2 * ρ ≤ dist z z':=by
    by_cases hpair:∃ p ∈ (F₀ ×ˢ F₀).filter (fun p => p.1 ≠ p.2),True
    · set P:=(F₀ ×ˢ F₀).filter (fun p => p.1 ≠ p.2)
      have xo:P.Nonempty:=by obtain ⟨p,hp,_⟩:=hpair; exact ⟨p,hp⟩
      obtain ⟨p₀,hp₀,hmin⟩:=Finset.exists_min_image P (fun p => dist p.1 p.2) xo
      have lY:0 < dist p₀.1 p₀.2:=dist_pos.mpr (Finset.mem_filter.mp hp₀).2
      refine ⟨dist p₀.1 p₀.2 / 2,by positivity,fun z hz z' hz' hne => ?_⟩
      have ki:(z,z') ∈ P:=Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz,hz'⟩,hne⟩
      have:=hmin (z,z') ki
      linarith
    · refine ⟨1,by norm_num,fun z hz z' hz' hne => ?_⟩
      exfalso; exact hpair ⟨(z,z'),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz,hz'⟩,hne⟩,trivial⟩
  obtain ⟨ρ,hρ,hρdist⟩:=xh
  let W:ℂ->Set ℂ:=fun z => if hz:z ∈ F₀ then (e z hz).source ∩ U ∩ Metric.ball z ρ else ∅
  have ga:∀ z (hz:z ∈ F₀),W z = (e z hz).source ∩ U ∩ Metric.ball z ρ:=fun z hz => dif_pos hz
  have nx:∀ z ∈ (F₀:Set ℂ),IsOpen (W z):=by
    intro z hz
    have hz':z ∈ F₀:=hz
    rw [ga z hz']
    exact ((e z hz').open_source.inter nh).inter Metric.isOpen_ball
  have qN:∀ z (hz:z ∈ F₀),z ∈ W z:=by
    intro z hz
    rw [ga z hz]
    exact ⟨⟨he_src z hz,(hF₀_coe ▸ hz:z ∈ S).2⟩,Metric.mem_ball_self hρ⟩
  have rO:∀ z (hz:z ∈ F₀) z' (hz':z' ∈ F₀),z ≠ z'->Disjoint (W z) (W z'):=by
    intro z hz z' hz' hne
    rw [ga z hz,ga z' hz',Set.disjoint_left]
    intro y hy hy'
    have h1:dist y z < ρ:=hy.2
    have h2:dist y z' < ρ:=hy'.2
    have h3:dist z z' ≤ dist z y+dist y z':=dist_triangle z y z'
    rw [dist_comm z y] at h3
    have h4:=hρdist z hz z' hz' hne
    linarith
  have nB:∀ z ∈ (F₀:Set ℂ),IsOpen (Phi '' W z):=by
    intro z hz
    have hz':z ∈ F₀:=hz
    have heq:Phi '' W z = (e z hz') '' W z:=by
      ext y; simp [he_eq z hz']
    rw [heq]
    refine (e z hz').isOpen_image_of_subset_source (nx z hz) ?_
    rw [ga z hz']; exact fun y hy => hy.1.1
  have os:∀ z ∈ (F₀:Set ℂ),C₀ ∈ Phi '' W z:=by
    intro z hz
    have hz':z ∈ F₀:=hz
    exact ⟨z,qN z hz',(hF₀_coe ▸ hz':z ∈ S).1⟩
  set U_union:Set ℂ:=⋃ z ∈ (F₀:Set ℂ),W z
  have oq:IsOpen U_union:=isOpen_biUnion nx
  set K':Set ℂ:=K \ U_union
  have hK'comp:IsCompact K':=hKcomp.diff oq
  have tC'_closed:IsClosed (Phi '' K'):=
    (hK'comp.image_of_continuousOn (fo.mono (diff_subset.trans hKU))).isClosed
  have hC₀_not_K':C₀ ∉ Phi '' K':=by
    rintro ⟨y,⟨hyK,hyU⟩,hyPhi⟩
    have hyS:y ∈ S:=⟨hyPhi,hKU hyK⟩
    have hyF:y ∈ F₀:=by rwa [← hF₀_coe] at hyS
    exact hyU (Set.mem_biUnion hyF (qN y hyF))
  set N:Set ℂ:=Metric.ball C₀ δ ∩ (Phi '' K')ᶜ ∩ ⋂ z ∈ (F₀:Set ℂ),Phi '' W z
  have jq:IsOpen N:=
    (Metric.isOpen_ball.inter tC'_closed.isOpen_compl).inter
      (F₀.finite_toSet.isOpen_biInter nB)
  have tD:C₀ ∈ N:=
    ⟨⟨Metric.mem_ball_self hδ,hC₀_not_K'⟩,Set.mem_biInter os⟩
  refine ⟨N,jq,tD,?_⟩
  intro C hC
  have rT:C ∈ Metric.closedBall C₀ δ:=Metric.ball_subset_closedBall hC.1.1
  have rR':C ∉ Phi '' K':=hC.1.2
  have rS:∀ z ∈ (F₀:Set ℂ),C ∈ Phi '' W z:=Set.mem_iInter₂.mp hC.2
  have hex:∀ z (hz:z ∈ F₀),∃ y ∈ W z,Phi y = C:=fun z hz => rS z hz
  choose f hfW hfPhi using hex
  let g:ℂ->ℂ:=fun z => if hz:z ∈ F₀ then f z hz else 0
  have hIm:g '' (F₀:Set ℂ) = Phi ⁻¹' {C} ∩ U:=by
    ext y; constructor
    · rintro ⟨z,hz,rfl⟩
      have hz':z ∈ F₀:=hz
      have hW':=hfW z hz'
      rw [ga z hz'] at hW'
      simp only [g,dif_pos hz']
      exact ⟨hfPhi z hz',hW'.1.2⟩
    · rintro ⟨hyPhi,hyU⟩
      have hyK:y ∈ K:=hKsub ⟨by simpa [show Phi y = C from hyPhi] using rT,hyU⟩
      have mF:y ∈ U_union:=by
        by_contra hnot
        exact rR' ⟨y,⟨hyK,hnot⟩,hyPhi⟩
      obtain ⟨z,hz,hyW⟩:=Set.mem_iUnion₂.mp mF
      have hz':z ∈ F₀:=hz
      refine ⟨z,hz,?_⟩
      simp only [g,dif_pos hz']
      have h1:(e z hz') (f z hz') = (e z hz') y:=by
        rw [he_eq z hz',he_eq z hz',hfPhi z hz',show Phi y = C from hyPhi]
      have tn:f z hz' ∈ (e z hz').source:=by
        have:=hfW z hz'; rw [ga z hz'] at this; exact this.1.1
      have tb:y ∈ (e z hz').source:=by
        rw [ga z hz'] at hyW; exact hyW.1.1
      exact (e z hz').injOn tn tb h1
  have xq:Set.InjOn g (F₀:Set ℂ):=by
    intro z hz z' hz' heq
    have hz1:z ∈ F₀:=hz
    have hz2:z' ∈ F₀:=hz'
    simp only [g,dif_pos hz1,dif_pos hz2] at heq
    by_contra hne
    exact Set.disjoint_left.mp (rO z hz1 z' hz2 hne) (hfW z hz1) (heq ▸ hfW z' hz2)
  rw [← hIm,xq.encard_image,hF₀_coe]
lemma ez {C:ℂ} (hC:C ∈ V) :
    (Phi ⁻¹' {C} ∩ U).encard = (Phi ⁻¹' {0} ∩ U).encard:=by
  set k:ℕ∞:=(Phi ⁻¹' {0} ∩ U).encard
  set A:Set ℂ:={x:ℂ | x ∈ V/\(Phi ⁻¹' {x} ∩ U).encard = k}
  set B:Set ℂ:={x:ℂ | x ∈ V/\(Phi ⁻¹' {x} ∩ U).encard ≠ k}
  have rV:IsOpen A:=by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨N,jq,hxN,hNconst⟩:=cd x hx.1
    refine ⟨N ∩ V,?_,jq.inter lC,hxN,hx.1⟩
    intro y ⟨hyN,hyV⟩
    exact ⟨hyV,(hNconst y hyN).trans hx.2⟩
  have rU:IsOpen B:=by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨N,jq,hxN,hNconst⟩:=cd x hx.1
    refine ⟨N ∩ V,?_,jq.inter lC,hxN,hx.1⟩
    intro y ⟨hyN,hyV⟩
    exact ⟨hyV,fun h => hx.2 ((hNconst y hyN).symm.trans h)⟩
  have tB:V ⊆ A ∪ B:=by
    intro x hx
    by_cases h:(Phi ⁻¹' {x} ∩ U).encard = k
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  have tr:Disjoint A B:=Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha.2)
  have h0A:(0:ℂ) ∈ V ∩ A:=⟨by simp [fm],by simp [fm],rfl⟩
  have hVA:V ⊆ A:=
    kh.isPreconnected.subset_left_of_subset_union rV rU tr tB ⟨0,h0A⟩
  exact (hVA hC).2
lemma gc {C:ℂ} (hC:C ∈ V):(Phi ⁻¹' {C} ∩ U).encard ≤ 4:=by
  rw [ez hC]
  exact fa.trans (by norm_num)
lemma fb (a b c:ℂ) (hab:a ≠ b) (hac:a ≠ c) (hbc:b ≠ c) :
    {z:ℂ | z ≠ a/\z ≠ b/\z ≠ c/\
      ((‖z-a‖ ^ 3)⁻¹:ℝ) • (z-a)+((‖z-b‖ ^ 3)⁻¹:ℝ) • (z-b) -
        ((‖z-c‖ ^ 3)⁻¹:ℝ) • (z-c) = 0}.encard ≤ 4:=by
  set m:ℂ:=((2:ℂ)⁻¹) * (a+b)
  set d:ℂ:=((2:ℂ)⁻¹) * (b-a)
  have hd:d ≠ 0:=mul_ne_zero (inv_ne_zero two_ne_zero) (sub_ne_zero.mpr hab.symm)
  have hdn:0 < ‖d‖:=norm_pos_iff.mpr hd
  let T:ℂ->ℂ:=fun z => (z-m) / d
  have hTa:T a = -1:=by
    simp only [T,m,d]
    field_simp [hd,sub_ne_zero.mpr hab.symm]
    ring
  have hTb:T b = 1:=by
    simp only [T,m,d]
    field_simp [hd,sub_ne_zero.mpr hab.symm]
    ring
  set C:ℂ:=T c
  have kw:Function.Injective T:=by
    intro z₁ z₂ h
    simp only [T] at h
    have h1:=(div_left_inj' hd).mp h
    linear_combination h1
  have hCV:C ∈ V:=by
    rw [fm]
    exact ⟨fun h => hac (kw (hTa.trans h.symm)),fun h => hbc (kw (hTb.trans h.symm))⟩
  have kV:∀ z w:ℂ,z-w = d * (T z-T w):=by
    intro z w; simp only [T]; field_simp [hd]; ring
  have jp:Set.MapsTo T
      {z:ℂ | z ≠ a/\z ≠ b/\z ≠ c/\
        ((‖z-a‖ ^ 3)⁻¹:ℝ) • (z-a)+((‖z-b‖ ^ 3)⁻¹:ℝ) • (z-b) -
          ((‖z-c‖ ^ 3)⁻¹:ℝ) • (z-c) = 0}
      (Phi ⁻¹' {C} ∩ U):=by
    rintro z ⟨hza,hzb,hzc,heq⟩
    set w:=T z
    have xc:w ≠ -1:=fun h => hza (kw (h.trans hTa.symm))
    have hw1:w ≠ 1:=fun h => hzb (kw (h.trans hTb.symm))
    have hwC:w ≠ C:=fun h => hzc (kw h)
    have hza':z-a = d * (w+1):=by rw [kV z a,hTa]; ring
    have hzb':z-b = d * (w-1):=by rw [kV z b,hTb]
    have hzc':z-c = d * (w-C):=by rw [kV z c]
    have kt:∀ u:ℂ,
        ((‖d * u‖ ^ 3)⁻¹:ℝ) • (d * u) = (((‖d‖ ^ 3)⁻¹:ℝ) • d) * (((‖u‖ ^ 3)⁻¹:ℝ) • u):=by
      intro u
      rw [norm_mul,mul_pow,mul_inv]
      simp [Complex.real_smul]; ring
    rw [hza',hzb',hzc',kt,kt,kt,← mul_add,← mul_sub] at heq
    have tp:(((‖d‖ ^ 3)⁻¹:ℝ) • d) ≠ 0:=
      smul_ne_zero (inv_ne_zero (pow_ne_zero 3 hdn.ne')) hd
    have hFw:F w = ((‖w-C‖ ^ 3)⁻¹:ℝ) • (w-C):=
      sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left tp)
    have hw0:w ≠ 0:=by
      intro h0
      rw [h0] at hFw
      have hF0:F 0 = 0:=by simp [F]
      rw [hF0] at hFw
      have hne:w-C ≠ 0:=sub_ne_zero.mpr hwC
      rw [h0] at hne
      have:=(smul_eq_zero.mp hFw.symm).resolve_left (inv_ne_zero (pow_ne_zero 3 (norm_ne_zero_iff.mpr hne)))
      exact hne this
    have hwU:w ∈ U:=co.mpr ⟨xc,hw1,hw0⟩
    exact ⟨(fx hwU).mpr ⟨hwC,hFw⟩,hwU⟩
  calc {z:ℂ | z ≠ a/\z ≠ b/\z ≠ c/\
          ((‖z-a‖ ^ 3)⁻¹:ℝ) • (z-a)+((‖z-b‖ ^ 3)⁻¹:ℝ) • (z-b) -
            ((‖z-c‖ ^ 3)⁻¹:ℝ) • (z-c) = 0}.encard
      ≤ (Phi ⁻¹' {C} ∩ U).encard:=Set.encard_le_encard_of_injOn jp kw.injOn
    _ ≤ 4:=gc hCV
lemma ff (p a:ℂ) :
    ‖p-a‖ = Real.sqrt ((p.re-a.re) ^ 2+(p.im-a.im) ^ 2):=by
  rw [← Real.sqrt_sq (norm_nonneg _),Complex.sq_norm,Complex.normSq_apply]
  simp [sq]
lemma H2_proof :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1.H2:=by
  intro q u w hw hq hqabs hqne _
  set m:ℝ:=|q 0|
  have hm:0 < m:=abs_pos.mpr (hq 0)
  have lX:∀ j:Fin 3,q j = m\/q j = -m:=fun j =>
    (abs_eq hm.le).mp (hqabs j 0)
  let P:Fin 3->ℂ:=fun j => ⟨![0,1,u] j,![0,0,w] j⟩
  have mI:P 0 ≠ P 1:=by
    intro h; have:=congrArg Complex.re h; simp [P] at this
  have mH:P 0 ≠ P 2:=by
    intro h; have:=congrArg Complex.im h; simp [P] at this; exact hw this.symm
  have mG:P 1 ≠ P 2:=by
    intro h; have:=congrArg Complex.im h; simp [P] at this; exact hw this.symm
  have rF:∃ (a b c:ℂ) (s:ℝ),a ≠ b/\a ≠ c/\b ≠ c/\s ≠ 0/\
      ({a,b,c}:Set ℂ) = {P 0,P 1,P 2}/\
      ∀ p:ℂ,
        (∑ j:Fin 3,q j • (((‖p-P j‖ ^ 3)⁻¹:ℝ) • (p-P j))) =
        s • (((‖p-a‖ ^ 3)⁻¹:ℝ) • (p-a)+((‖p-b‖ ^ 3)⁻¹:ℝ) • (p-b) -
          ((‖p-c‖ ^ 3)⁻¹:ℝ) • (p-c)):=by
    rcases lX 0 with h0 | h0 <;> rcases lX 1 with h1 | h1 <;> rcases lX 2 with h2 | h2
    · exfalso
      obtain ⟨i,j,hij⟩:=hqne
      fin_cases i <;> fin_cases j <;> simp [h0,h1,h2] at hij
    · refine ⟨P 0,P 1,P 2,m,mI,mH,mG,hm.ne',rfl,fun p => ?_⟩
      simp [Fin.sum_univ_three,h0,h1,h2,smul_add,sub_eq_add_neg]; abel
    · refine ⟨P 0,P 2,P 1,m,mH,mI,mG.symm,hm.ne',by ext; simp; tauto,fun p => ?_⟩
      simp [Fin.sum_univ_three,h0,h1,h2,smul_add,sub_eq_add_neg]; abel
    · refine ⟨P 1,P 2,P 0,-m,mG,mI.symm,mH.symm,neg_ne_zero.mpr hm.ne',by ext; simp; tauto,fun p => ?_⟩
      simp [Fin.sum_univ_three,h0,h1,h2,smul_add,sub_eq_add_neg]; abel
    · refine ⟨P 1,P 2,P 0,m,mG,mI.symm,mH.symm,hm.ne',by ext; simp; tauto,fun p => ?_⟩
      simp [Fin.sum_univ_three,h0,h1,h2,smul_add,sub_eq_add_neg]; abel
    · refine ⟨P 0,P 2,P 1,-m,mH,mI,mG.symm,neg_ne_zero.mpr hm.ne',by ext; simp; tauto,fun p => ?_⟩
      simp [Fin.sum_univ_three,h0,h1,h2,smul_add,sub_eq_add_neg]; abel
    · refine ⟨P 0,P 1,P 2,-m,mI,mH,mG,neg_ne_zero.mpr hm.ne',rfl,fun p => ?_⟩
      simp [Fin.sum_univ_three,h0,h1,h2,smul_add,sub_eq_add_neg]; abel
    · exfalso
      obtain ⟨i,j,hij⟩:=hqne
      fin_cases i <;> fin_cases j <;> simp [h0,h1,h2] at hij
  obtain ⟨a,b,c,s,hab,hac,hbc,hs0,hset,hsum_eq⟩:=rF
  let eD:ℝ × ℝ->ℂ:=fun p => ⟨p.1,p.2⟩
  have nu:Function.Injective eD:=fun p₁ p₂ h =>
    Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  have jp:Set.MapsTo eD
      {p:ℝ × ℝ | (∀ j,(p.1-![0,1,u] j) ^ 2+(p.2-![0,0,w] j) ^ 2 ≠ 0)/\
        ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j) ^ 2+(p.2-![0,0,w] j) ^ 2) ^ 3 = 0/\
        ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j) ^ 2+(p.2-![0,0,w] j) ^ 2) ^ 3 = 0}
      {z:ℂ | z ≠ a/\z ≠ b/\z ≠ c/\
        ((‖z-a‖ ^ 3)⁻¹:ℝ) • (z-a)+((‖z-b‖ ^ 3)⁻¹:ℝ) • (z-b) -
          ((‖z-c‖ ^ 3)⁻¹:ℝ) • (z-c) = 0}:=by
    rintro p ⟨hneq,hre0,him0⟩
    have nr:∀ j:Fin 3,eD p ≠ P j:=by
      intro j heq
      apply hneq j
      have hr:=congrArg Complex.re heq
      have hi:=congrArg Complex.im heq
      simp only [eD,P] at hr hi
      rw [hr,hi]; ring
    have kW:eD p ≠ a/\eD p ≠ b/\eD p ≠ c:=by
      have ki:∀ z ∈ ({a,b,c}:Set ℂ),eD p ≠ z:=by
        intro z hz
        rw [hset] at hz
        rcases hz with rfl | rfl | rfl
        · exact nr 0
        · exact nr 1
        · exact nr 2
      exact ⟨ki a (by simp),ki b (by simp),ki c (by simp)⟩
    refine ⟨kW.1,kW.2.1,kW.2.2,?_⟩
    have qK:(∑ j:Fin 3,q j • (((‖eD p-P j‖ ^ 3)⁻¹:ℝ) • (eD p-P j))) = 0:=by
      apply Complex.ext
      · simp only [Complex.re_sum,Complex.smul_re,Complex.sub_re,smul_eq_mul,Complex.zero_re]
        convert hre0 using 1
        apply Finset.sum_congr rfl
        intro j _
        rw [ff (eD p) (P j)]
        simp only [eD,P]
        ring
      · simp only [Complex.im_sum,Complex.smul_im,Complex.sub_im,smul_eq_mul,Complex.zero_im]
        convert him0 using 1
        apply Finset.sum_congr rfl
        intro j _
        rw [ff (eD p) (P j)]
        simp only [eD,P]
        ring
    rw [hsum_eq (eD p)] at qK
    exact (smul_eq_zero.mp qK).resolve_left hs0
  calc {p:ℝ × ℝ | (∀ j,(p.1-![0,1,u] j) ^ 2+(p.2-![0,0,w] j) ^ 2 ≠ 0)/\
          ∑ j,q j * (p.1-![0,1,u] j) / Real.sqrt ((p.1-![0,1,u] j) ^ 2+(p.2-![0,0,w] j) ^ 2) ^ 3 = 0/\
          ∑ j,q j * (p.2-![0,0,w] j) / Real.sqrt ((p.1-![0,1,u] j) ^ 2+(p.2-![0,0,w] j) ^ 2) ^ 3 = 0}.encard
      ≤ {z:ℂ | z ≠ a/\z ≠ b/\z ≠ c/\
          ((‖z-a‖ ^ 3)⁻¹:ℝ) • (z-a)+((‖z-b‖ ^ 3)⁻¹:ℝ) • (z-b) -
            ((‖z-c‖ ^ 3)⁻¹:ℝ) • (z-c) = 0}.encard:=
        Set.encard_le_encard_of_injOn jp nu.injOn
    _ ≤ 4:=fb a b c hab hac hbc
end OMA.MaxwellH2
theorem aT :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1.H2:=
  OMA.MaxwellH2.H2_proof
end OMACombCase2
theorem OMA.solution:type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.three_equal_magnitudes:=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_equal_magnitudes_R1.main OMACombCase1.aU OMACombCase2.aT
