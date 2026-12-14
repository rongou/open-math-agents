import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1
import Mathlib

open Polynomial Complex Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology Pointwise

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1

/-! Short-arc reduction. The three analytical premises are the reversed
Möbius flow, the certified quartic line deficit, and the full target-circle
perturbation bound. The algebraic and geometric normalization is proved
below. See Zhang, QuarticMovedArcComparison and QuarticShortArcFamily. -/

def H1 : Prop :=
  ∀ G : ℂ[X], G.Monic → G.natDegree = 4 → G.coeff 3 = 0 →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1/72 →
    (∀ ζ, G.derivative.IsRoot ζ → ∃ r : ℝ, |r| ≤ 1 ∧
      G.eval ζ = (r:ℂ)/(1-(τ:ℂ)*I*(r:ℂ))) →
    (∃ ζ, G.derivative.IsRoot ζ ∧ G.eval ζ = (-1:ℂ)/(1-(τ:ℂ)*I*(-1))) →
    (∃ ζ, G.derivative.IsRoot ζ ∧ G.eval ζ = (1:ℂ)/(1-(τ:ℂ)*I*1)) →
    ∃ F : ℂ → ℂ[X],
      F ((τ:ℂ)*I) = G ∧
      (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ (F β).coeff 3 = 0) ∧
      (∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        (((F β)^2 % (F β).derivative).coeff j) β) ∧
      (∀ ζ, (F 0).derivative.IsRoot ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ)) ∧
      diam {v : ℂ | ∃ ζ, (F 0).derivative.IsRoot ζ ∧ (F 0).eval ζ = v} = 2

def H2 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 4 →
    (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
    ∀ w₀ u : ℂ, ‖u‖ = 1 →
    (∀ z, p.derivative.IsRoot z → ∃ t : ℝ, p.eval z = w₀ + u * (t : ℂ)) →
    ∃ D : ℝ, Tendsto (fun R : ℝ => 8 * R -
        (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)
        atTop (𝓝 D) ∧
      (29 / 20 : ℝ) *
        (diam {v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v} / 2) ^ ((4 : ℝ)⁻¹) ≤ D

def H3 : Prop :=
  ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ (F β).coeff 3 = 0) →
    (∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      (((F β)^2 % (F β).derivative).coeff j) β) →
    (∀ ζ, (F 0).derivative.IsRoot ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ)) →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1/72 →
    let T := sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))
    let L := μH[1] ((F ((τ:ℂ)*I)).eval ⁻¹' T)
    let M := μH[1] ((fun z : ℂ => z^4) ⁻¹' T)
    L ≠ ⊤ ∧ M ≠ ⊤ ∧
    limUnder atTop (fun R : ℝ => 8*R -
      (μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-(R^4)) (R^4)))).toReal)
      - (281/200:ℝ) ≤ M.toReal - L.toReal

theorem compact_diameter_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    simpa only [Set.mem_setOf_eq, dist_eq_norm] using! hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)


theorem unit_norm_coordinates (z : ℂ) (hz : ‖z‖ = 1) :
    z.re^2+z.im^2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using
    (Complex.sq_norm z).symm.trans (congrArg (fun x : ℝ => x^2) hz)

/-- Points on the unit circle within the endpoint chord length of both
endpoints lie in the short arc between them. -/
theorem unit_circle_between_endpoints_of_chord (A B : ℝ) (hA : 7/8 ≤ A)
    (hB : 0 < B) (hBs : B ≤ 2/5) (hAB : A^2+B^2=1)
    (w : ℂ) (hw : ‖w‖=1)
    (hm : ‖w-((A:ℂ)-(B:ℂ)*I)‖ ≤ 2*B)
    (hp : ‖w-((A:ℂ)+(B:ℂ)*I)‖ ≤ 2*B) : A ≤ w.re := by
  have hwq := unit_norm_coordinates w hw
  have hx : 0 < w.re := by
    have hh := abs_re_le_norm (w-((A:ℂ)+(B:ℂ)*I))
    simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at hh
    have hl := (abs_le.mp (hh.trans hp)).1
    linarith
  have hmp : (w.re-A)^2+(w.im+B)^2 ≤ (2*B)^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [Complex.sq_norm] at hh
    simpa [Complex.normSq_apply, pow_two] using hh
  have hpp : (w.re-A)^2+(w.im-B)^2 ≤ (2*B)^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [Complex.sq_norm] at hh
    simpa [Complex.normSq_apply, pow_two] using hh
  by_contra h
  have hlt : w.re < A := lt_of_not_ge h
  have hy : B < |w.im| := by
    by_contra hh
    have hh' := sq_le_sq₀ (abs_nonneg w.im) hB.le |>.mpr (le_of_not_gt hh)
    rw [sq_abs] at hh'
    nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0<A+w.re)]
  have hgap : 0 < A*(A-w.re) := mul_pos (by linarith) (sub_pos.mpr hlt)
  rcases le_total 0 w.im with him | him
  · rw [abs_of_nonneg him] at hy
    nlinarith [mul_pos hB (sub_pos.mpr hy)]
  · rw [abs_of_nonpos him] at hy
    nlinarith [mul_pos hB (sub_pos.mpr hy)]

theorem unit_circle_between_endpoints (A B : ℝ) (hA : 7/8 ≤ A)
    (hB : 0 < B) (hBs : B ≤ 1/9) (hAB : A^2+B^2=1)
    (w : ℂ) (hw : ‖w‖=1)
    (hm : ‖w-((A:ℂ)-(B:ℂ)*I)‖ ≤ 2*B)
    (hp : ‖w-((A:ℂ)+(B:ℂ)*I)‖ ≤ 2*B) : A ≤ w.re :=
  unit_circle_between_endpoints_of_chord A B hA hB (by linarith) hAB w hw hm hp

/-- A finite small-diameter unit-circle set has a genuine two-ended
short-arc normalization, including all intermediate points. -/
theorem compact_unit_circle_arc_coordinates_of_chord (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0 < diam S) (hsmall : diam S ≤ 4/5) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∃ A B : ℝ,
      7/8 ≤ A ∧ 0 < B ∧ B = diam S/2 ∧ A^2+B^2=1 ∧
      ((A:ℂ)-(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ((A:ℂ)+(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ∀ w∈S, A ≤ (u*w).re := by
  obtain ⟨a, ha, b, hb, hab⟩ := compact_diameter_pair S hS hne
  have hsum : a+b ≠ 0 := by
    intro he
    have heb : b = -a := by linear_combination he
    rw [heb, sub_neg_eq_add, ← two_mul, norm_mul, hunit a ha] at hab
    norm_num at hab
    linarith
  let s : ℝ := ‖a+b‖
  have hs : 0<s := norm_pos_iff.mpr hsum
  let u : ℂ := (s:ℂ)/(a+b)
  have hu : ‖u‖=1 := by simp [u, s, norm_div, abs_of_nonneg (norm_nonneg (a+b)), hsum]
  have he : u*a+u*b = (s:ℂ) := by
    dsimp only [u]
    field_simp
  have hre : (u*a).re+(u*b).re=s := by simpa only [add_re, ofReal_re] using congrArg re he
  have him : (u*a).im+(u*b).im=0 := by simpa only [add_im, ofReal_im] using congrArg im he
  have hua : ‖u*a‖=1 := by rw [norm_mul, hu, hunit a ha, mul_one]
  have hub : ‖u*b‖=1 := by rw [norm_mul, hu, hunit b hb, mul_one]
  have haq := unit_norm_coordinates _ hua
  have hbq := unit_norm_coordinates _ hub
  have hrea : (u*a).re=s/2 := by
    have him' : (u*b).im = -(u*a).im := by linarith
    have hsq : (u*a).re^2=(u*b).re^2 := by rw [him', neg_sq] at hbq; linarith
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with hh | hh
    · linarith
    · linarith
  have hreb : (u*b).re=s/2 := by linarith
  have hae : u*a=((s/2:ℝ):ℂ)+((u*a).im:ℂ)*I := by
    rw [← hrea]
    exact (re_add_im _).symm
  have hbe : u*b=((s/2:ℝ):ℂ)-((u*a).im:ℂ)*I := by
    have hh := re_add_im (u*b)
    rw [hreb, show (u*b).im = -(u*a).im by linarith] at hh
    simpa only [ofReal_neg, neg_mul, sub_eq_add_neg] using hh.symm
  have hdist : ‖u*a-u*b‖=diam S := by rw [← mul_sub, norm_mul, hu, one_mul, hab]
  have hid : u*a-u*b = ((2*(u*a).im:ℝ):ℂ)*I := by
    conv_lhs => rw [hae, hbe]
    push_cast
    ring
  have hBdiam : 2*|(u*a).im| = diam S := by
    rw [hid, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hdist
    exact hdist
  let A : ℝ := s/2
  let B : ℝ := |(u*a).im|
  have hA0 : 0<A := by dsimp only [A]; positivity
  have hB : 0<B := by dsimp only [B]; linarith
  have hBs : B≤2/5 := by dsimp only [B]; linarith
  have hAB : A^2+B^2=1 := by dsimp only [A,B]; rw [sq_abs, ← hrea]; exact haq
  have hA : 7/8≤A := by
    by_contra! hlt
    have hBsq := (sq_le_sq₀ hB.le (by norm_num : (0:ℝ)≤2/5)).mpr hBs
    nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0<7/8+A)]
  have hpoints :
      ((A:ℂ)-(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ((A:ℂ)+(B:ℂ)*I) ∈ (fun w => u*w) '' S := by
    by_cases hi : 0≤(u*a).im
    · have hea : u*a=(A:ℂ)+(B:ℂ)*I := by simpa only [A,B,abs_of_nonneg hi] using hae
      have heb : u*b=(A:ℂ)-(B:ℂ)*I := by simpa only [A,B,abs_of_nonneg hi] using hbe
      exact ⟨⟨b,hb,heb⟩,⟨a,ha,hea⟩⟩
    · have hi' : (u*a).im≤0 := (lt_of_not_ge hi).le
      have hea : u*a=(A:ℂ)-(B:ℂ)*I := by
        simpa only [A,B,abs_of_nonpos hi',ofReal_neg,neg_mul,sub_neg_eq_add] using hae
      have heb : u*b=(A:ℂ)+(B:ℂ)*I := by
        simpa only [A,B,abs_of_nonpos hi',ofReal_neg,neg_mul,sub_eq_add_neg] using hbe
      exact ⟨⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩
  refine ⟨u,hu,A,B,hA,hB,by dsimp only [B]; linarith,hAB,hpoints.1,hpoints.2,?_⟩
  intro w hw
  apply unit_circle_between_endpoints_of_chord A B hA hB hBs hAB (u*w)
    (by rw [norm_mul, hu, hunit w hw, mul_one])
  · obtain ⟨v,hv,hev⟩ := hpoints.1
    dsimp only at hev
    rw [← hev, ← mul_sub, norm_mul, hu, one_mul]
    have hh := dist_le_diam_of_mem hS.isBounded hw hv
    rw [dist_eq_norm] at hh
    exact hh.trans_eq hBdiam.symm
  · obtain ⟨v,hv,hev⟩ := hpoints.2
    dsimp only at hev
    rw [← hev, ← mul_sub, norm_mul, hu, one_mul]
    have hh := dist_le_diam_of_mem hS.isBounded hw hv
    rw [dist_eq_norm] at hh
    exact hh.trans_eq hBdiam.symm

theorem compact_unit_circle_arc_coordinates (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0 < diam S) (hsmall : diam S ≤ 2/9) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∃ A B : ℝ,
      7/8 ≤ A ∧ 0 < B ∧ B = diam S/2 ∧ A^2+B^2=1 ∧
      ((A:ℂ)-(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ((A:ℂ)+(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ∀ w∈S, A ≤ (u*w).re :=
  compact_unit_circle_arc_coordinates_of_chord S hS hne hunit hpos (by linarith)

theorem compact_unit_circle_short_arc (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0 < diam S) (hsmall : diam S ≤ 32/625) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∃ A B : ℝ,
      7/8 ≤ A ∧ 0 < B ∧ B ≤ 16/625 ∧ A^2+B^2=1 ∧
      ((A:ℂ)-(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ((A:ℂ)+(B:ℂ)*I) ∈ (fun w => u*w) '' S ∧
      ∀ w∈S, A ≤ (u*w).re := by
  obtain ⟨u,hu,A,B,hA,hB,hD,hr,hm,hp,hw⟩ :=
    compact_unit_circle_arc_coordinates S hS hne hunit hpos (by linarith)
  exact ⟨u,hu,A,B,hA,hB,by linarith,hr,hm,hp,hw⟩



theorem imaginary_mobius_real_no_pole (τ t : ℝ) :
    1 - (τ : ℂ) * I * (t : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [Complex.mul_re, Complex.mul_im] at hr

theorem unit_circle_cayley_identity (w : ℂ) (hw : ‖w‖=1) (hx : 0<w.re)
    (τ r : ℝ) (htr : τ*r=w.im/(1+w.re)) :
    w = 1+((2*τ:ℝ):ℂ)*I*((r:ℂ)/(1-(τ:ℂ)*I*(r:ℂ))) := by
  have hden : 1-((τ:ℂ)*I)*(r:ℂ) ≠ 0 := imaginary_mobius_real_no_pole τ r
  have hxp : (1+w.re) ≠ 0 := by positivity
  have hwq := unit_norm_coordinates w hw
  have he : w*(1-(τ:ℂ)*I*(r:ℂ))=1+(τ:ℂ)*I*(r:ℂ) := by
    apply Complex.ext
    · simp only [mul_re, mul_im, sub_re, sub_im, add_re, one_re, one_im,
        ofReal_re, ofReal_im, I_re, I_im]
      simp only [mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
      have hh : w.re+w.im*(τ*r)=1 := by rw [htr]; field_simp; nlinarith
      nlinarith [hh]
    · simp only [mul_re, mul_im, sub_re, sub_im, add_im, one_re, one_im,
        ofReal_re, ofReal_im, I_re, I_im]
      simp only [mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
      have hh : w.im-w.re*(τ*r)=τ*r := by rw [htr]; field_simp; ring
      nlinarith [hh]
  change w = 1 + ((2*τ:ℝ):ℂ)*I*((r:ℂ)/(1-(τ:ℂ)*I*(r:ℂ)))
  push_cast
  field_simp [hden]
  linear_combination he

theorem unit_circle_arc_parameter (A B : ℝ) (hA : 7/8≤A) (hB : 0<B)
    (hAB : A^2+B^2=1) (w : ℂ) (hw : ‖w‖=1) (hx : A≤w.re) :
    ∃ r : ℝ, |r|≤1 ∧
      w = 1+((2*(B/(1+A)):ℝ):ℂ)*I*((r:ℂ)/(1-((B/(1+A):ℝ):ℂ)*I*(r:ℂ))) := by
  let τ := B/(1+A)
  have hτ : 0<τ := div_pos hB (by linarith)
  have hden : 0<τ*(1+w.re) := mul_pos hτ (by linarith)
  have htA : τ*(1+A)=B := div_mul_cancel₀ B (by linarith : (1+A:ℝ)≠0)
  let r := w.im/(τ*(1+w.re))
  have hwq := unit_norm_coordinates w hw
  have hy : |w.im|≤B := by
    apply (sq_le_sq₀ (abs_nonneg _) hB.le).mp
    rw [sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0≤w.re+A)]
  have hr : |r|≤1 := by
    dsimp only [r]
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    exact hy.trans (by nlinarith)
  refine ⟨r,hr,unit_circle_cayley_identity w hw (by linarith) τ r ?_⟩
  dsimp only [r]
  field_simp

/-- Explicit Möbius coordinates for every point of a small critical-value
cluster, with both endpoints attained and tau at most 1/72. -/
theorem compact_unit_circle_mobius_arc (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hunit : ∀ w∈S, ‖w‖=1)
    (hpos : 0<diam S) (hsmall : diam S≤32/625) :
    ∃ u : ℂ, ‖u‖=1 ∧ ∃ τ : ℝ, 0<τ ∧ τ≤1/72 ∧
      (∀ w∈S, ∃ r : ℝ, |r|≤1 ∧
        u*w=1+((2*τ:ℝ):ℂ)*I*((r:ℂ)/(1-(τ:ℂ)*I*(r:ℂ)))) ∧
      (1+((2*τ:ℝ):ℂ)*I*((-1:ℂ)/(1-(τ:ℂ)*I*(-1:ℂ)))) ∈ (fun w => u*w) '' S ∧
      (1+((2*τ:ℝ):ℂ)*I*((1:ℂ)/(1-(τ:ℂ)*I*(1:ℂ)))) ∈ (fun w => u*w) '' S := by
  obtain ⟨u,hu,A,B,hA,hB,hBs,hAB,hm,hp,hall⟩ :=
    compact_unit_circle_short_arc S hS hne hunit hpos hsmall
  let τ := B/(1+A)
  have hτ : 0<τ := div_pos hB (by linarith)
  have hτs : τ≤1/72 := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)<1+A)).mpr
    linarith
  have htA : τ*(1+A)=B := div_mul_cancel₀ B (by linarith : (1+A:ℝ)≠0)
  have hnorm (e : ℝ) (he : e=1 ∨ e= -1) : ‖(A:ℂ)+(e*B:ℝ)*I‖=1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1), one_pow, Complex.sq_norm]
    rcases he with rfl | rfl <;> simp [Complex.normSq_apply] <;> nlinarith
  have heq (e : ℝ) (he : e=1 ∨ e= -1) :
      (A:ℂ)+((e*B:ℝ):ℂ)*I =
        1+((2*τ:ℝ):ℂ)*I*((e:ℂ)/(1-(τ:ℂ)*I*(e:ℂ))) := by
    apply unit_circle_cayley_identity _ (hnorm e he)
    · simpa using (show (0:ℝ)<A by linarith)
    · simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
        mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
      dsimp only [τ]
      field_simp [show (1+A:ℝ)≠0 by linarith]
  refine ⟨u,hu,τ,hτ,hτs,?_,?_,?_⟩
  · intro w hw
    exact unit_circle_arc_parameter A B hA hB hAB (u*w)
      (by rw [norm_mul,hu,hunit w hw,mul_one]) (hall w hw)
  · have he := heq (-1) (Or.inr rfl)
    simp only [neg_one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg, ofReal_neg, ofReal_one, one_mul] at he
    rwa [← he]
  · have he := heq 1 (Or.inl rfl)
    simp only [one_mul, ofReal_one] at he
    rwa [← he]



theorem normalize_quartic (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = 4)
    (hc : p.coeff 3 = 0) (a : ℂ) (ha : a ≠ 0) :
    let q := C (a^4)⁻¹ * p.comp (C a * X)
    q.Monic ∧ q.natDegree = 4 ∧ q.coeff 3 = 0 ∧
      (∀ z : ℂ, q.eval z = (a^4)⁻¹ * p.eval (a*z)) ∧
      (∀ z : ℂ, q.derivative.IsRoot z ↔ p.derivative.IsRoot (a*z)) := by
  dsimp only
  have hpow : a^4 ≠ 0 := pow_ne_zero _ ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X a ha]; decide),
      hp.leadingCoeff, leadingCoeff_C_mul_X, hd, one_mul, inv_mul_cancel₀ hpow]
  · simp [natDegree_C_mul (inv_ne_zero hpow), natDegree_comp, natDegree_C_mul_X a ha, hd]
  · simp [coeff_C_mul, comp_C_mul_X_coeff, hc]
  · intro z
    simp [eval_comp]
  · intro z
    simp only [IsRoot, derivative_C_mul, derivative_comp, derivative_C_mul_X,
      eval_mul, eval_C, eval_comp, eval_X, mul_eq_zero, inv_eq_zero, hpow, ha, false_or,
      derivative_X, eval_one, one_ne_zero, or_false]

theorem quartic_unit_rotate_length (p : ℂ[X]) (a : ℂ) (ha : ‖a‖ = 1) :
    Erdos114.lemniscateLength (C (a^4)⁻¹ * p.comp (C a * X)) =
      Erdos114.lemniscateLength p := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hset : Erdos114.lemniscate (C (a^4)⁻¹ * p.comp (C a * X)) =
      (fun z : ℂ => a*z) ⁻¹' Erdos114.lemniscate p := by
    ext z
    simp [Erdos114.lemniscate, eval_comp, norm_mul, norm_inv, norm_pow, ha]
  have hi : Isometry (fun z : ℂ => a*z) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]
  have hs : Function.Surjective (fun z : ℂ => a*z) := mul_left_surjective₀ ha0
  unfold Erdos114.lemniscateLength
  rw [hset, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]

theorem imaginary_moved_circle_equation (τ : ℝ) (hτ : 0 < τ) (w : ℂ) :
    w ∈ sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)) ↔ w.im = τ*‖w‖^2 := by
  have he : 4*τ^2*‖w-(((1/(2*τ):ℝ):ℂ)*I)‖^2-1 =
      4*τ*(τ*‖w‖^2-w.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re,
      mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
      zero_add, add_zero, mul_one]
    field_simp
    ring
  have hr : 0 ≤ (1/(2*τ):ℝ) := by positivity
  rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hr]
  have hd : (4*τ^2:ℝ) > 0 := by positivity
  have hcancel : 4*τ^2*(1/(2*τ))^2 = (1:ℝ) := by field_simp; ring
  constructor
  · intro hh
    rw [hh, hcancel, sub_self] at he
    have hv : τ*‖w‖^2-w.im = 0 := (mul_eq_zero.mp he.symm).resolve_left (by positivity)
    linarith
  · intro hh
    rw [← hh, sub_self, mul_zero] at he
    nlinarith

theorem circle_equation (τ : ℝ) (hτ : 0 < τ) (w : ℂ) :
    ‖((2*τ:ℝ):ℂ)*I*w+1‖ = 1 ↔
      w ∈ sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ)) := by
  rw [imaginary_moved_circle_equation τ hτ w]
  have he : ‖((2*τ:ℝ):ℂ)*I*w+1‖^2-1 = 4*τ*(τ*‖w‖^2-w.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re,
      mul_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1), one_pow]
  constructor
  · intro hh
    rw [hh, sub_self] at he
    have hv := (mul_eq_zero.mp he.symm).resolve_left (by positivity : (4*τ:ℝ) ≠ 0)
    linarith
  · intro hh
    rw [← hh, sub_self, mul_zero] at he
    linarith

theorem circle_scale_length (p G : ℂ[X]) (τ : ℝ) (hτ : 0 < τ)
    (σ : ℂ) (hσ : σ ≠ 0)
    (he : ∀ z : ℂ, p.eval (σ*z) = ((2*τ:ℝ):ℂ)*I*G.eval z+1) :
    Erdos114.lemniscateLength p =
      ENNReal.ofReal ‖σ‖ * μH[1] (G.eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))) := by
  have hs : Erdos114.lemniscate p =
      σ • (G.eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))) := by
    change _ = (fun z : ℂ => σ*z) '' _
    ext z
    constructor
    · intro hz
      have hmul : σ*(σ⁻¹*z)=z := by rw [← mul_assoc, mul_inv_cancel₀ hσ, one_mul]
      refine ⟨σ⁻¹*z, ?_, hmul⟩
      apply (circle_equation τ hτ _).mp
      rw [← he, hmul]
      exact hz
    · rintro ⟨w, hw, rfl⟩
      change ‖p.eval (σ*w)‖ = 1
      rw [he]
      exact (circle_equation τ hτ _).mpr hw
  rw [Erdos114.lemniscateLength, hs,
    Measure.hausdorffMeasure_smul₀ zero_le_one hσ, NNReal.rpow_one]
  change (‖σ‖₊:ℝ≥0∞)*_ = _
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]

theorem quartic_plus_model_length :
    Erdos114.lemniscateLength (X^4+1) = Erdos114.lemniscateLength (X^4-1) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ) (by norm_num : 0<(4:ℕ))
  have han : ‖a‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num : (4:ℕ)≠0)).mp
    rw [← norm_pow,ha,norm_neg,norm_one]
  have he : C (a^4)⁻¹ * (X^4-1 : ℂ[X]).comp (C a * X) = X^4+1 := by
    simp only [ha, inv_neg, inv_one, map_neg, map_one, sub_comp, pow_comp,
      X_comp, one_comp, mul_pow, ← map_pow, ha]
    ring
  rw [← he]
  exact quartic_unit_rotate_length _ a han

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1.H1 := by
  intro hflow hline herror p hp hd hc hcv hpos hsmall
  have hc3 : p.coeff 3 = 0 := by simpa [hd] using hc
  let S : Set ℂ := {v | ∃ ζ, p.derivative.IsRoot ζ ∧ p.eval ζ = v}
  have hS : S.Finite := by
    change (p.eval '' {ζ | p.derivative.IsRoot ζ}).Finite
    exact (finite_setOfPred_isRoot (derivative_ne_zero.mpr (by omega) : p.derivative ≠ 0)).image _
  have hne : S.Nonempty := by
    have hdeg : 0 < p.derivative.natDegree := by rw [natDegree_derivative]; omega
    obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_root p.derivative
      (natDegree_pos_iff_degree_pos.mp hdeg).ne'
    exact ⟨p.eval ζ, ζ, hζ, rfl⟩
  obtain ⟨u,hu,τ,hτ,hτs,hvals,hm,hplus⟩ := compact_unit_circle_mobius_arc S
    hS.isCompact hne (by rintro v ⟨ζ,hζ,rfl⟩; exact hcv ζ hζ) hpos hsmall
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by norm_num : 0<(4:ℕ))
  have han : ‖a‖=1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by norm_num : (4:ℕ)≠0)).mp
    rw [← norm_pow,ha,norm_inv,hu,inv_one]
  have ha0 : a≠0 := by intro he; simp [he] at han
  let q : ℂ[X] := C (a^4)⁻¹ * p.comp (C a * X)
  obtain ⟨hq,hdq,hcq,heq,hcritq⟩ := normalize_quartic p hp hd hc3 a ha0
  change q.Monic at hq
  change q.natDegree = 4 at hdq
  change q.coeff 3 = 0 at hcq
  change ∀ z, q.eval z = (a^4)⁻¹ * p.eval (a*z) at heq
  change ∀ z, q.derivative.IsRoot z ↔ p.derivative.IsRoot (a*z) at hcritq
  have hlq : Erdos114.lemniscateLength q = Erdos114.lemniscateLength p :=
    quartic_unit_rotate_length p a han
  have hqimage : {v : ℂ | ∃ ζ, q.derivative.IsRoot ζ ∧ q.eval ζ = v} =
      (fun w => u*w) '' S := by
    ext v
    constructor
    · rintro ⟨ζ,hζ,rfl⟩
      exact ⟨p.eval (a*ζ), ⟨a*ζ,(hcritq ζ).mp hζ,rfl⟩, by rw [heq,ha,inv_inv]⟩
    · rintro ⟨w,⟨ζ,hζ,rfl⟩,rfl⟩
      have hmul : a*(a⁻¹*ζ)=ζ := by rw [← mul_assoc,mul_inv_cancel₀ ha0,one_mul]
      exact ⟨a⁻¹*ζ, (hcritq _).mpr (by rwa [hmul]), by rw [heq,ha,inv_inv,hmul]⟩
  obtain ⟨σ,hpow⟩ := IsAlgClosed.exists_pow_nat_eq (((2*τ:ℝ):ℂ)*I)
    (by norm_num : 0<(4:ℕ))
  have hτC : ((2*τ:ℝ):ℂ)*I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*τ:ℝ)≠0)) I_ne_zero
  have hσ : σ≠0 := by intro he; rw [he,zero_pow (by norm_num : (4:ℕ)≠0)] at hpow; exact hτC hpow.symm
  have hsub : (q-1).Monic := by
    change (q-C 1).Monic
    exact hq.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hdsub : (q-1).natDegree = 4 := by
    change (q-C 1).natDegree = 4
    rwa [natDegree_sub_C]
  have hcsub : (q-1).coeff 3 = 0 := by rw [coeff_sub, hcq, coeff_one]; norm_num
  let G : ℂ[X] := C (σ^4)⁻¹ * (q-1).comp (C σ * X)
  obtain ⟨hG,hdG,hcG,heG,hcritG⟩ := normalize_quartic (q-1) hsub hdsub hcsub σ hσ
  change G.Monic at hG
  change G.natDegree = 4 at hdG
  change G.coeff 3 = 0 at hcG
  change ∀ z, G.eval z = (σ^4)⁻¹ * (q-1).eval (σ*z) at heG
  change ∀ z, G.derivative.IsRoot z ↔ (q-1).derivative.IsRoot (σ*z) at hcritG
  simp only [eval_sub,eval_one] at heG
  simp only [derivative_sub,derivative_one,sub_zero] at hcritG
  have hcancel (v : ℂ) :
      (σ^4)⁻¹*((1+((2*τ:ℝ):ℂ)*I*v)-1)=v := by
    rw [hpow]
    have he : (1+((2*τ:ℝ):ℂ)*I*v)-1=(((2*τ:ℝ):ℂ)*I)*v := by ring
    rw [he,inv_mul_cancel_left₀ hτC]
  have hGcv (ζ : ℂ) (hζ : G.derivative.IsRoot ζ) : ∃ r : ℝ, |r|≤1 ∧
      G.eval ζ=((r:ℂ)/(1-(τ:ℂ)*I*(r:ℂ))) := by
    have hh : q.eval (σ*ζ) ∈ {v : ℂ | ∃ z, q.derivative.IsRoot z ∧ q.eval z=v} :=
      ⟨σ*ζ,(hcritG ζ).mp hζ,rfl⟩
    rw [hqimage] at hh
    obtain ⟨w,hw,hew⟩ := hh
    obtain ⟨r,hr,her⟩ := hvals w hw
    have hqv : q.eval (σ*ζ)=1+((2*τ:ℝ):ℂ)*I*((r:ℂ)/(1-(τ:ℂ)*I*(r:ℂ))) :=
      hew.symm.trans her
    exact ⟨r,hr,by rw [heG,hqv,hcancel]⟩
  have hendpoint (r : ℂ) (hr : 1+((2*τ:ℝ):ℂ)*I*(r/(1-(τ:ℂ)*I*r)) ∈
      (fun w => u*w) '' S) :
      ∃ ζ, G.derivative.IsRoot ζ ∧ G.eval ζ=(r/(1-(τ:ℂ)*I*r)) := by
    rw [← hqimage] at hr
    obtain ⟨ζ,hζ,heζ⟩ := hr
    have hmul : σ*(σ⁻¹*ζ)=ζ := by rw [← mul_assoc,mul_inv_cancel₀ hσ,one_mul]
    exact ⟨σ⁻¹*ζ,(hcritG _).mpr (by rwa [hmul]),by rw [heG,hmul,heζ,hcancel]⟩
  obtain ⟨F,hFG,hF,hdF,hreal,hdiam⟩ :=
    hflow G hG hdG hcG τ hτ hτs hGcv (hendpoint (-1) hm) (hendpoint 1 hplus)
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hpair : ∃ x y : ℂ, (F 0).derivative.IsRoot x ∧ (F 0).derivative.IsRoot y ∧
      (F 0).eval x ≠ (F 0).eval y := by
    by_contra! h
    have hz : diam {v : ℂ | ∃ ζ, (F 0).derivative.IsRoot ζ ∧ (F 0).eval ζ = v} = 0 :=
      diam_subsingleton (by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        exact h x y hx hy)
    linarith
  obtain ⟨D,hlim,hD⟩ := hline (F 0) (hF 0 h0).1 (hF 0 h0).2.1 hpair 0 1 (by simp)
    (by
      intro z hz
      obtain ⟨r,_,hr⟩ := hreal z hz
      exact ⟨r,by simpa only [zero_add,one_mul] using hr⟩)
  rw [hdiam,show (2:ℝ)/2=1 by norm_num,Real.one_rpow,mul_one] at hD
  have hlim' : Tendsto (fun R : ℝ => 8*R -
      (μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-(R^4)) (R^4)))).toReal) atTop (𝓝 D) := by
    simpa only [zero_add,one_mul] using hlim
  have hD' := hlim'.limUnder_eq
  obtain ⟨hfinG,hfinM,herr⟩ := herror F hF hdF hreal τ hτ hτs
  rw [hFG] at hfinG herr
  rw [hD'] at herr
  have hlt : μH[1] (G.eval ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))) <
      μH[1] ((fun z : ℂ => z^4) ⁻¹' sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))) :=
    (ENNReal.toReal_lt_toReal hfinG hfinM).mp (by linarith)
  have hqeval (z : ℂ) : q.eval (σ*z) = ((2*τ:ℝ):ℂ)*I*G.eval z+1 := by
    rw [← hpow, heG, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hσ), one_mul, sub_add_cancel]
  have hqLen := circle_scale_length q G τ hτ σ hσ hqeval
  have hmeval (z : ℂ) :
      (X^4+1 : ℂ[X]).eval (σ*z) = ((2*τ:ℝ):ℂ)*I*(X^4 : ℂ[X]).eval z+1 := by
    simp [mul_pow,hpow]
  have hmLen := circle_scale_length (X^4+1) (X^4) τ hτ σ hσ hmeval
  simp only [eval_pow,eval_X] at hmLen
  rw [← hlq, ← quartic_plus_model_length, hqLen, hmLen]
  gcongr <;> exact hlt.le

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1
