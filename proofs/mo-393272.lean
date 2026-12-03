import OMAStatements.S_mo_393272

/-!
# The weighted homogeneous negative Sobolev norm on the real line

Source: Titouan Vayer, https://mathoverflow.net/questions/393272 (CC BY-SA 4.0).
Related weighted CDF formulas: Y. Mroueh, C.-L. Li, T. Sercu, A. Raj and
Y. Cheng, https://arxiv.org/abs/1711.04894. For the negative Sobolev
interpretation see Y. Mroueh, https://arxiv.org/abs/1805.06441.
Formalization: @thomasharvey94.

We use the ordinary signed-measure pairing and all locally absolutely continuous
potentials on ℝ of weighted derivative energy at most one. The tail formula
below applies to compactly supported equal-mass measures. Translation of dipoles
rules out a scalar ordinary Fourier multiplier for every positive continuous
nonconstant density. These statements concern dimension one.
-/

section
namespace WeightedSobolev
open MeasureTheory Set
open scoped Interval

def LocallyIntegrableSlope (u : ℝ → ℝ) : Prop := ∀ x y, IntervalIntegrable u volume x y

def IsPrimitive (h u : ℝ → ℝ) : Prop := ∀ x y, h y-h x=∫ t in x..y, u t

def squaredActions (ρ : ℝ → ℝ) (L : (ℝ → ℝ) → ℝ) : Set ℝ :=
  {z | ∃ h u : ℝ → ℝ, LocallyIntegrableSlope u ∧ IsPrimitive h u ∧
    Integrable (fun x => ρ x*(u x)^2) ∧ (∫ x, ρ x*(u x)^2)≤1 ∧ z=(L h)^2}

theorem primitive_exists (u : ℝ → ℝ) (hu : LocallyIntegrableSlope u) :
    IsPrimitive (fun x => ∫ t in (0:ℝ)..x, u t) u := by
  intro x y
  linarith only [intervalIntegral.integral_add_adjacent_intervals (hu 0 x) (hu x y)]

theorem weighted_cauchy (ρ u g : ℝ → ℝ) (hρ : ∀ x, 0≤ρ x)
    (hU : Integrable (fun x => ρ x*(u x)^2)) (hG : Integrable (fun x => ρ x*(g x)^2))
    (hP : Integrable (fun x => ρ x*g x*u x)) (hgpos : 0<∫ x, ρ x*(g x)^2) :
    (∫ x, ρ x*g x*u x)^2 ≤ (∫ x, ρ x*(g x)^2)*(∫ x, ρ x*(u x)^2) := by
  let D := ∫ x, ρ x*g x*u x
  let C := ∫ x, ρ x*(g x)^2
  have hh : 0≤ ∫ t, C^2*(ρ t*(u t)^2)-(2*C*D)*(ρ t*g t*u t)+D^2*(ρ t*(g t)^2) := by
    apply integral_nonneg
    intro t
    calc
      0 ≤ ρ t*(C*u t-D*g t)^2 := mul_nonneg (hρ t) (sq_nonneg _)
      _ = _ := by ring
  have hiD : Integrable (fun t => C^2*(ρ t*(u t)^2)-(2*C*D)*(ρ t*g t*u t)) := 
    (hU.const_mul _).sub (hP.const_mul _)
  rw [integral_add hiD (hG.const_mul (D^2)),
    integral_sub (hU.const_mul _) (hP.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at hh
  change 0≤C^2*(∫ x, ρ x*(u x)^2)-(2*C*D)*D+D^2*C at hh
  change D^2≤C*_
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right _ hgpos
  change 0≤C*(C*(∫ x, ρ x*(u x)^2)-D^2)
  nlinarith only [hh]

theorem representer_optimum (ρ g : ℝ → ℝ) (L : (ℝ → ℝ) → ℝ)
    (hρ : ∀ x, 0≤ρ x) (hg : LocallyIntegrableSlope g)
    (hG : Integrable (fun x => ρ x*(g x)^2)) (hC : 0<∫ x, ρ x*(g x)^2)
    (hr : ∀ h u : ℝ → ℝ, LocallyIntegrableSlope u → IsPrimitive h u →
      Integrable (fun x => ρ x*(u x)^2) →
      Integrable (fun x => ρ x*g x*u x) ∧ L h=∫ x, ρ x*g x*u x) :
    IsGreatest (squaredActions ρ L) (∫ x, ρ x*(g x)^2) := by
  let C := ∫ x, ρ x*(g x)^2
  let k := (Real.sqrt C)⁻¹
  have hp : 0<Real.sqrt C := Real.sqrt_pos.mpr hC
  have hsq : (Real.sqrt C)^2=C := Real.sq_sqrt hC.le
  have hkn : k^2*C=1 := by dsimp [k];rw [inv_pow,hsq,inv_mul_cancel₀ hC.ne']
  refine ⟨?_,?_⟩
  · let v t := k*g t
    let f x := ∫ t in (0:ℝ)..x, v t
    have hv : LocallyIntegrableSlope v := fun x y => (hg x y).const_mul k
    have hf := primitive_exists v hv
    have heq : (fun t => ρ t*(v t)^2)=fun t => k^2*(ρ t*(g t)^2) := by funext t;dsimp [v];ring
    have hi : Integrable (fun t => ρ t*(v t)^2) := heq ▸ hG.const_mul _
    have cost : (∫ t, ρ t*(v t)^2)=1 := by rw [heq,integral_const_mul];exact hkn
    have action := (hr f v hv hf hi).2
    have heq' : (fun t => ρ t*g t*v t)=fun t => k*(ρ t*(g t)^2) := by funext t;dsimp [v];ring
    rw [heq',integral_const_mul] at action
    refine ⟨f,v,hv,hf,hi,cost.le,?_⟩
    change C=(L f)^2
    rw [action]
    change C=(k*C)^2
    calc C= (k^2*C)*C := by rw [hkn,one_mul]
         _= _ := by ring
  · rintro z ⟨h,u,hu,hp',hI,hE,rfl⟩
    obtain ⟨hP,ha⟩ := hr h u hu hp' hI
    rw [ha]
    exact (weighted_cauchy ρ u g hρ hI hG hP hC).trans (by simpa using mul_le_mul_of_nonneg_left hE hC.le)

end WeightedSobolev
end

section
namespace WeightedSobolev
open MeasureTheory Set Filter
open scoped Interval Topology

def sobolevValues (ρ : ℝ → ℝ) (L : (ℝ → ℝ) → ℝ) : Set ℝ :=
  {z | ∃ h : ℝ → ℝ, (∀ a b, AbsolutelyContinuousOnInterval h a b) ∧
    Integrable (fun x => ρ x*(deriv h x)^2) ∧ (∫ x, ρ x*(deriv h x)^2)≤1 ∧ z=(L h)^2}

noncomputable def squaredDual (ρ : ℝ → ℝ) (L : (ℝ → ℝ) → ℝ) : ℝ := sSup (sobolevValues ρ L)

theorem primitive_regular {h u : ℝ → ℝ} (hu : LocallyIntegrableSlope u) (hf : IsPrimitive h u) :
    (∀ a b, AbsolutelyContinuousOnInterval h a b) ∧ deriv h=ᵐ[volume]u := by
  have heq (a:ℝ) : h=fun x => h a+∫ t in a..x, u t := by funext x;linarith only [hf a x]
  constructor
  · intro a b
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => h a) a b := by
      simpa [AbsolutelyContinuousOnInterval] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=AbsolutelyContinuousOnInterval.totalLengthFilter ⊓ Filter.principal (AbsolutelyContinuousOnInterval.disjWithin a b)))
    nth_rw 1 [heq a]
    exact hconst.add ((hu a b).absolutelyContinuousOnInterval_intervalIntegral (by simp))
  · have hloc : LocallyIntegrable u volume := by
      intro x
      refine ⟨Ioc (x-1) (x+1),Ioc_mem_nhds (by linarith) (by linarith),?_⟩
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hu (x-1) (x+1))
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
    have hh := (hx 0).const_add (h 0)
    rw [←heq 0] at hh
    exact hh.deriv

theorem sobolev_values_eq (ρ : ℝ → ℝ) (L : (ℝ → ℝ) → ℝ) :
    sobolevValues ρ L=squaredActions ρ L := by
  ext z
  constructor
  · rintro ⟨h,hac,hI,hE,hz⟩
    exact ⟨h,deriv h,fun x y => (hac x y).intervalIntegrable_deriv,
      fun x y => (hac x y).integral_deriv_eq_sub.symm,hI,hE,hz⟩
  · rintro ⟨h,u,hu,hf,hI,hE,hz⟩
    obtain ⟨hac,hae⟩ := primitive_regular hu hf
    have heq : (fun x => ρ x*(deriv h x)^2)=ᵐ[volume]fun x => ρ x*(u x)^2 := by
      filter_upwards [hae] with x hx using by rw [hx]
    exact ⟨h,hac,hI.congr heq.symm,(integral_congr_ae heq).le.trans hE,hz⟩

end WeightedSobolev
end

section
namespace WeightedSobolev
open MeasureTheory Set Filter
open scoped Interval Topology

theorem dipole_optimum (ρ k : ℝ → ℝ) {a b:ℝ} (hab:a<b) (hρ : ∀ x,0≤ρ x)
    (hk : IntervalIntegrable k volume a b) (hrec : ∀ x ∈ Ioc a b, ρ x*k x=1) :
    IsGreatest (sobolevValues ρ (fun h => h b-h a)) (∫ x in a..b, k x) := by
  let g := (Ioc a b).indicator k
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hk)
  have hG : (fun x => ρ x*(g x)^2)=g := by
    funext x
    by_cases hx:x∈Ioc a b
    · simp only [g,indicator_of_mem hx,pow_two,←mul_assoc,hrec x hx,one_mul]
    · simp [g,hx]
  have hgval : (∫ x, g x)=∫ x in a..b, k x := by
    rw [intervalIntegral.integral_of_le hab.le,←integral_indicator measurableSet_Ioc]
  have hpos : 0<∫ x in a..b, k x := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hk _ hab
    intro x hx
    have hp := hrec x (Ioo_subset_Ioc_self hx)
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (hρ x) h]
  rw [sobolev_values_eq,←hgval,←hG]
  refine representer_optimum ρ g _ hρ (fun _ _ => hg.intervalIntegrable) (by rw [hG];exact hg)
    (by rwa [hG,hgval]) ?_
  intro f u hu hf _
  have eq : (fun x => ρ x*g x*u x)=(Ioc a b).indicator u := by
    funext x
    by_cases hx:x∈Ioc a b
    · simp [g,hx,hrec x hx]
    · simp [g,hx]
  rw [eq]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (hu a b)),?_⟩
  rw [hf a b,intervalIntegral.integral_of_le hab.le,integral_indicator measurableSet_Ioc]

theorem dipole_formula (ρ k : ℝ → ℝ) {a b:ℝ} (hab:a<b) (hρ : ∀ x,0≤ρ x)
    (hk : IntervalIntegrable k volume a b) (hrec : ∀ x ∈ Ioc a b, ρ x*k x=1) :
    squaredDual ρ (fun h => h b-h a)=∫ x in a..b, k x :=
  (dipole_optimum ρ k hab hρ hk hrec).csSup_eq

theorem continuous_dipole (ρ : ℝ → ℝ) (hc : Continuous ρ) (hp : ∀ x,0<ρ x) {a b:ℝ}
    (hab:a<b) : squaredDual ρ (fun h => h b-h a)=∫ x in a..b, (ρ x)⁻¹ :=
  dipole_formula ρ _ hab (fun x => (hp x).le) ((hc.inv₀ (fun x => (hp x).ne')).intervalIntegrable _ _)
    (fun x _ => mul_inv_cancel₀ (hp x).ne')

theorem interval_weight (l r a b:ℝ) (hl:l≤a) (hab:a<b) (hr:b≤r) :
    squaredDual ((Icc l r).indicator (fun _ => (1:ℝ))) (fun h => h b-h a)=b-a := by
  rw [dipole_formula _ (fun _ => (1:ℝ)) hab (fun x => by by_cases h:x∈Icc l r <;> simp [h])
    (intervalIntegrable_const) (fun x hx => by simp [show x∈Icc l r from
      ⟨hl.trans hx.1.le,hx.2.trans hr⟩])]
  simp

end WeightedSobolev
end

section
namespace WeightedSobolev
open MeasureTheory Set Filter
open scoped Interval Topology

def DipoleInvariant (ρ : ℝ → ℝ) : Prop :=
  ∀ a b c : ℝ, a<b → squaredDual ρ (fun h => h (b+c)-h (a+c))=squaredDual ρ (fun h => h b-h a)

theorem translation_rigidity (ρ : ℝ → ℝ) (hc : Continuous ρ) (hp : ∀ x,0<ρ x) :
    DipoleInvariant ρ ↔ ∀ x, ρ x=ρ 1 := by
  constructor
  · intro hi x
    let k (t:ℝ) := (ρ t)⁻¹
    let c := x-1
    have hk : Continuous k := hc.inv₀ (fun t => (hp t).ne')
    have hk' : Continuous (fun t => k (t+c)) := hk.comp (continuous_id.add continuous_const)
    have ht (f : ℝ→ℝ) (hf:Continuous f) :
        HasDerivAt (fun b => ∫ t in (0:ℝ)..b, f t) (f 1) 1 :=
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have he : (fun b => ∫ t in (0:ℝ)..b, k (t+c)) =ᶠ[𝓝 1] (fun b => ∫ t in (0:ℝ)..b, k t) := by
      filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with b hb
      rw [intervalIntegral.integral_comp_add_right k c]
      exact (continuous_dipole ρ hc hp (add_lt_add_left hb c)).symm.trans
        ((hi 0 b c hb).trans (continuous_dipole ρ hc hp hb))
    have h1 := (ht k hk).congr_of_eventuallyEq he
    have h2 := ht _ hk'
    have H : k (1+c)=k 1 := h2.unique h1
    simpa [k,c] using H
  · intro hr a b c hab
    rw [continuous_dipole ρ hc hp (add_lt_add_left hab c),continuous_dipole ρ hc hp hab]
    simp only [hr,intervalIntegral.integral_const,smul_eq_mul]
    ring

noncomputable def character (x ξ : ℝ) : ℂ :=
  Complex.exp ((-(2*Real.pi*x*ξ):ℝ) * Complex.I)

theorem character_add (x c ξ : ℝ) : character (x+c) ξ=character c ξ*character x ξ := by
  unfold character
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem character_norm (x ξ : ℝ) : ‖character x ξ‖=1 := by simp [character,Complex.norm_exp]

theorem dipole_translation_modulus (a b c ξ : ℝ) :
    ‖character (b+c) ξ-character (a+c) ξ‖=‖character b ξ-character a ξ‖ := by
  rw [character_add,character_add,←mul_sub,norm_mul,character_norm,one_mul]

theorem fourier_diagonal_requires_constant (ρ w : ℝ→ℝ) (hc : Continuous ρ) (hp : ∀ x,0<ρ x)
    (hw : ∀ a b : ℝ, a<b → squaredDual ρ (fun h => h b-h a)=
      ∫ ξ, w ξ*‖character b ξ-character a ξ‖^2) : ∀ x, ρ x=ρ 1 := by
  apply (translation_rigidity ρ hc hp).mp
  intro a b c hab
  rw [hw _ _ (add_lt_add_left hab c),hw _ _ hab]
  simp only [dipole_translation_modulus]

noncomputable def gaussianWeight (c x : ℝ) : ℝ := c*Real.exp (-x^2/2)

theorem gaussian_example {c:ℝ} (hc:0<c) :
    (∀ a b:ℝ, a<b → squaredDual (gaussianWeight c) (fun h => h b-h a)=
      ∫ x in a..b, Real.exp (x^2/2)/c) ∧
    ¬∃ w : ℝ→ℝ, ∀ a b : ℝ, a<b → squaredDual (gaussianWeight c) (fun h => h b-h a)=
      ∫ ξ, w ξ*‖character b ξ-character a ξ‖^2 := by
  have hcont : Continuous (gaussianWeight c) := by unfold gaussianWeight;fun_prop
  have hpos (x:ℝ) : 0<gaussianWeight c x := mul_pos hc (Real.exp_pos _)
  constructor
  · intro a b hab
    rw [continuous_dipole _ hcont hpos hab]
    apply intervalIntegral.integral_congr
    intro x _
    simp [gaussianWeight,mul_inv_rev,←Real.exp_neg,div_eq_mul_inv]
  · rintro ⟨w,hw⟩
    have h := fourier_diagonal_requires_constant _ w hcont hpos hw 0
    have hlt : Real.exp (-(1:ℝ)^2/2)<1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hlt' := mul_lt_mul_of_pos_left hlt hc
    have hzero : gaussianWeight c 0=c := by simp [gaussianWeight]
    have hf : gaussianWeight c 1<c := by simpa [gaussianWeight] using hlt'
    linarith

end WeightedSobolev
end

section
namespace WeightedSobolev
open MeasureTheory Set Filter
open scoped Interval Topology

theorem tail_identity (μ : Measure ℝ) [IsFiniteMeasure μ] {a b:ℝ} (hab:a≤b)
    (hs : ∀ᵐ x ∂μ,x∈Icc a b) (h u : ℝ → ℝ) (hu : LocallyIntegrableSlope u) (hf : IsPrimitive h u) :
    IntegrableOn (fun t => μ.real (Ici t)*u t) (Ioc a b) ∧
    (∫ x, h x ∂μ)-μ.real univ*h a=∫ t in Ioc a b, μ.real (Ici t)*u t := by
  let m := volume.restrict (Ioc a b)
  let S := {z : ℝ×ℝ | z.1≤z.2}
  let F := S.indicator (fun z : ℝ×ℝ => u z.1)
  have meas : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have hiu : Integrable u m := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hu a b)
  have hi : Integrable F (m.prod μ) := (hiu.comp_fst μ).indicator meas
  have overX (t:ℝ) : (∫ x, F (t,x) ∂μ)=μ.real (Ici t)*u t := by
    have eq : (fun x => F (t,x))=(Ici t).indicator (fun _ => u t) := by
      funext x
      by_cases h:t≤x <;> simp [F,S,h]
    rw [eq,integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul]
  have overT (x:ℝ) (hx:x∈Icc a b) : (∫ t, F (t,x) ∂m)=h x-h a := by
    have eq : (fun t => F (t,x))=(Iic x).indicator u := by
      funext t
      by_cases h:t≤x <;> simp [F,S,h]
    have hsets : Iic x ∩ Ioc a b=Ioc a x := by ext y;simp only [mem_inter_iff,mem_Iic,mem_Ioc];constructor <;> rintro ⟨h₁,h₂⟩ <;> grind
    rw [eq,integral_indicator measurableSet_Iic,hf a x,intervalIntegral.integral_of_le hx.1]
    dsimp [m]
    rw [Measure.restrict_restrict measurableSet_Iic,hsets]
  have hh : Integrable h μ := by
    have hac := (primitive_regular hu hf).1 a b
    have hcc : ContinuousOn h (Icc a b) := by simpa only [uIcc_of_le hab] using hac.continuousOn
    have htemp := hcc.integrableOn_compact (μ:=μ) isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at htemp
  have htail : Integrable (fun t => μ.real (Ici t)*u t) m := by
    simpa only [overX] using hi.integral_prod_left
  refine ⟨htail,?_⟩
  calc
    _ = ∫ x, h x-h a ∂μ := by rw [integral_sub hh (integrable_const _),integral_const,smul_eq_mul]
    _ = ∫ x, ∫ t, F (t,x) ∂m ∂μ := integral_congr_ae (hs.mono (fun x hx => (overT x hx).symm))
    _ = ∫ t, ∫ x, F (t,x) ∂μ ∂m := (integral_integral_swap (f:=fun t x => F (t,x)) hi).symm
    _ = _ := by simp_rw [overX];rfl

theorem representer_optimum_zero_allowed (ρ g : ℝ → ℝ) (L : (ℝ → ℝ) → ℝ)
    (hρ : ∀ x, 0≤ρ x) (hg : LocallyIntegrableSlope g) (hG : Integrable (fun x => ρ x*(g x)^2))
    (hr : ∀ h u : ℝ → ℝ, LocallyIntegrableSlope u → IsPrimitive h u →
      Integrable (fun x => ρ x*(u x)^2) →
      Integrable (fun x => ρ x*g x*u x) ∧ L h=∫ x, ρ x*g x*u x) :
    IsGreatest (sobolevValues ρ L) (∫ x, ρ x*(g x)^2) := by
  rw [sobolev_values_eq]
  have nn (x:ℝ) := mul_nonneg (hρ x) (sq_nonneg (g x))
  have hnon : 0≤∫ x, ρ x*(g x)^2 := integral_nonneg (f:=fun x => ρ x*(g x)^2) nn
  rcases hnon.eq_or_lt with hz|hp
  · have hae := (integral_eq_zero_iff_of_nonneg (f:=fun x => ρ x*(g x)^2) nn hG).mp hz.symm
    have hpair (u : ℝ→ℝ) : (∫ x, ρ x*g x*u x)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      rcases mul_eq_zero.mp hx with h|h
      · simp [h]
      · have hg0 : g x=0 := by simpa using h
        simp [hg0]
    rw [←hz]
    have hli : LocallyIntegrableSlope (fun _=>0) := fun _ _ => intervalIntegrable_const
    have hpr : IsPrimitive (fun _=>0) (fun _=>0) := by intro x y;simp
    have hcost : Integrable (fun x => ρ x*(0:ℝ)^2) := by simp
    have hzero := (hr _ _ hli hpr hcost).2.trans (hpair _)
    refine ⟨⟨_,_,hli,hpr,hcost,by simp,by simp [hzero]⟩,?_⟩
    rintro z ⟨f,u,hu,hf,hI,_,rfl⟩
    rw [(hr f u hu hf hI).2,hpair]
    norm_num
  · exact representer_optimum ρ g L hρ hg hG hp hr

end WeightedSobolev
end

section
namespace WeightedSobolev
open MeasureTheory Set Filter
open scoped Interval

noncomputable def tailDiff (μ ν : Measure ℝ) (t : ℝ) : ℝ := μ.real (Ici t)-ν.real (Ici t)

theorem tail_measurable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun t : ℝ => μ.real (Ici t)) := by
  apply Antitone.measurable
  intro s t hst
  exact measureReal_mono (Ici_subset_Ici.mpr hst)

theorem measure_pair_optimum (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b:ℝ} (hab:a≤b) (hμ : ∀ᵐ x ∂μ,x∈Icc a b) (hν : ∀ᵐ x ∂ν,x∈Icc a b)
    (hm : μ.real univ=ν.real univ) (ρ k : ℝ→ℝ) (hρ : ∀ x,0≤ρ x)
    (hk : IntervalIntegrable k volume a b) (hrec : ∀ x ∈ Ioc a b, ρ x*k x=1) :
    IsGreatest (sobolevValues ρ (fun h => (∫ x,h x ∂μ)-∫ x,h x ∂ν))
      (∫ t in a..b, (tailDiff μ ν t)^2*k t) := by
  let S := Ioc a b
  let J := tailDiff μ ν
  let g := S.indicator (fun t => J t*k t)
  let C := μ.real univ+ν.real univ
  have hJ : Measurable J := (tail_measurable μ).sub (tail_measurable ν)
  have hbound (t:ℝ) : ‖J t‖≤C := by
    change |μ.real (Ici t)-ν.real (Ici t)|≤_
    have h1 : μ.real (Ici t)≤μ.real univ := measureReal_mono (subset_univ _)
    have h2 : ν.real (Ici t)≤ν.real univ := measureReal_mono (subset_univ _)
    exact abs_le.mpr ⟨by dsimp [C];linarith [measureReal_nonneg (μ:=μ) (s:=Ici t),measureReal_nonneg (μ:=μ) (s:=univ)],
      by dsimp [C];linarith [measureReal_nonneg (μ:=ν) (s:=Ici t),measureReal_nonneg (μ:=ν) (s:=univ)]⟩
  have hkI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hk
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).mpr
    (hkI.bdd_mul hJ.aestronglyMeasurable (Eventually.of_forall hbound))
  have hJ2 : IntegrableOn (fun t => (J t)^2*k t) S := by
    apply hkI.bdd_mul ((hJ.pow_const 2).aestronglyMeasurable) (c:=C^2)
    filter_upwards with x
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
  have he (t:ℝ) : ρ t*(g t)^2=S.indicator (fun t => (J t)^2*k t) t := by
    by_cases ht:t∈S
    · simp only [g,indicator_of_mem ht]
      calc ρ t*(J t*k t)^2 = (ρ t*k t)*((J t)^2*k t) := by ring
           _ = _ := by rw [hrec t ht,one_mul]
    · simp [g,ht]
  have hei : Integrable (fun t => ρ t*(g t)^2) := (funext he) ▸ (integrable_indicator_iff measurableSet_Ioc).mpr hJ2
  have hvalue : (∫ t, ρ t*(g t)^2)=∫ t in a..b, (J t)^2*k t := by
    simp_rw [he]
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le hab]
  rw [←hvalue]
  apply representer_optimum_zero_allowed ρ g _ hρ (fun _ _ => hg.intervalIntegrable) hei
  intro h u hu hf _
  obtain ⟨hmu,hEqMu⟩ := tail_identity μ hab hμ h u hu hf
  obtain ⟨hnu,hEqNu⟩ := tail_identity ν hab hν h u hu hf
  have pair : (fun t => ρ t*g t*u t)=S.indicator (fun t => μ.real (Ici t)*u t-ν.real (Ici t)*u t) := by
    funext t
    by_cases ht:t∈S
    · simp only [g,indicator_of_mem ht]
      calc ρ t*(J t*k t)*u t=(ρ t*k t)*(J t*u t) := by ring
           _=_ := by rw [hrec t ht,one_mul];dsimp [J,tailDiff];ring
    · simp [g,ht]
  rw [pair]
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr (hmu.sub hnu),?_⟩
  rw [integral_indicator measurableSet_Ioc,integral_sub hmu hnu]
  linarith only [hEqMu,hEqNu,congrArg (fun z:ℝ => z*h a) hm]

end WeightedSobolev
end

theorem OMA.solution : type_of% @OMA.S_mo_393272.main := by
  exact ⟨fun μ ν _ _ {_ _} => WeightedSobolev.measure_pair_optimum μ ν,
    WeightedSobolev.interval_weight, WeightedSobolev.translation_rigidity,
    WeightedSobolev.fourier_diagonal_requires_constant, fun {_} => WeightedSobolev.gaussian_example⟩
