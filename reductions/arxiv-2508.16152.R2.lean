import OMAStatements.S_arxiv_2508_16152
import Mathlib

/-!
# Reduction R2 for the optimal magnetic rectangle problem

Establishes the complete symmetry, duality, diamagnetic Poincaré lower bound, and smooth
trial-function upper bound for the magnetic Dirichlet ground-state eigenvalue `lowestEigenvalue a B`
on area-one rectangles `Ω_{a, a⁻¹}`:

1. **Field-reversal symmetry (`lowestEigenvalue_neg_B`)**: complex conjugation `u ↦ conj ∘ u`
   preserves the admissible class and mass while negating `B`, giving
   `lowestEigenvalue a (-B) = lowestEigenvalue a B`.
2. **Aspect-ratio duality (`lowestEigenvalue_inv_a`)**: quarter-turn rotation `(x, y) ↦ (-y, x)`
   exchanges `magneticX` and `magneticY`, giving `lowestEigenvalue a⁻¹ B = lowestEigenvalue a B`.
3. **Gauge-removed 1D Picône-Poincaré lower bound (`pi_sq_bound_le_lowestEigenvalue`)**:
   removing the 1D magnetic phase `exp(i α x)` along slices and applying the elementary
   `cos(π x)` Picône identity with the fundamental theorem of calculus proves
   `π^2 * (a⁻¹^2 + a^2) ≤ lowestEigenvalue a B` for all `a > 0` and `B ∈ ℝ`.
4. **Smooth cosine-cutoff upper bound (`lowestEigenvalue_one_le`)**: constructing real product
   test functions `u_δ(x, y) = f_δ(x) f_δ(y)` using `Real.smoothTransition` collars around
   `cos(π x)` proves `lowestEigenvalue 1 B ≤ 2 * π^2 + B^2 / 8` for all `B ∈ ℝ`.

Combining (1)–(4) resolves the zero-field case `B = 0`, the square case `a = 1`, and the entire
far-from-square regime `a^2 + a⁻¹^2 ≥ 2 + B^2 / (8 * π^2)` unconditionally, reducing the problem
to the bounded-aspect-ratio region `1 < a`, `a^2 + a⁻¹^2 < 2 + B^2 / (8 * π^2)` split into
weak magnetic fields `0 < B ≤ 1` (`H1`) and stronger magnetic fields `1 < B` (`H2`).
-/

namespace OMA.R_arxiv_2508_16152_R2

open MeasureTheory Set Filter
open scoped ContDiff Real

open OMA.S_arxiv_2508_16152

/-- H1: Weak magnetic field regime (`0 < B ≤ 1`) in the bounded aspect-ratio window. -/
def H1 : Prop :=
  ∀ a B : ℝ, 1 < a → 0 < B → B ≤ 1 →
    a ^ 2 + a⁻¹ ^ 2 < 2 + B ^ 2 / (8 * Real.pi ^ 2) →
    lowestEigenvalue 1 B ≤ lowestEigenvalue a B

/-- H2: Moderate and strong magnetic field regime (`1 < B`) in the bounded aspect-ratio window. -/
def H2 : Prop :=
  ∀ a B : ℝ, 1 < a → 1 < B →
    a ^ 2 + a⁻¹ ^ 2 < 2 + B ^ 2 / (8 * Real.pi ^ 2) →
    lowestEigenvalue 1 B ≤ lowestEigenvalue a B

/-! ## Section 1: Basic integrability, positivity, and symmetries -/

lemma integrableOn_unitSquare_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : Continuous f) :
    IntegrableOn f unitSquare volume := by
  have hsub : unitSquare ⊆ Icc (-(1 : ℝ) / 2) (1 / 2) ×ˢ Icc (-(1 : ℝ) / 2) (1 / 2) :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcomp : IsCompact (Icc (-(1 : ℝ) / 2) (1 / 2) ×ˢ Icc (-(1 : ℝ) / 2) (1 / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set hsub

lemma continuous_magneticX (B : ℝ) {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) :
    Continuous (magneticX B u) := by
  have hf : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have h1 : Continuous fun p : Plane => fderiv ℝ u p (1, 0) :=
    (ContinuousLinearMap.apply ℝ ℂ ((1, 0) : Plane)).continuous.comp hf
  have h2 : Continuous fun p : Plane =>
      Complex.I * ((B * p.2 / 2 : ℝ) : ℂ) * u p := by
    refine (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).mul hu.continuous
    exact (continuous_const.mul continuous_snd).div_const 2
  exact h1.add h2

lemma continuous_magneticY (B : ℝ) {u : Plane → ℂ} (hu : ContDiff ℝ ∞ u) :
    Continuous (magneticY B u) := by
  have hf : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have h1 : Continuous fun p : Plane => fderiv ℝ u p (0, 1) :=
    (ContinuousLinearMap.apply ℝ ℂ ((0, 1) : Plane)).continuous.comp hf
  have h2 : Continuous fun p : Plane =>
      Complex.I * ((B * p.1 / 2 : ℝ) : ℂ) * u p := by
    refine (continuous_const.mul (Complex.continuous_ofReal.comp ?_)).mul hu.continuous
    exact (continuous_const.mul continuous_fst).div_const 2
  exact h1.sub h2

lemma integral_Ioo_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f x = ∫ x in (-(1 : ℝ) / 2)..(1 / 2), f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-(1 : ℝ) / 2) ≤ 1 / 2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

lemma setIntegral_unitSquare_rot {f : Plane → ℝ} (hf : Continuous f) :
    ∫ p in unitSquare, f (-p.2, p.1) = ∫ p in unitSquare, f p := by
  have hcont_rot : Continuous fun p : Plane => f (-p.2, p.1) :=
    hf.comp (continuous_snd.neg.prodMk continuous_fst)
  have hint_rot : IntegrableOn (fun p : Plane => f (-p.2, p.1)) unitSquare volume :=
    integrableOn_unitSquare_of_continuous hcont_rot
  have hint_orig : IntegrableOn f unitSquare volume :=
    integrableOn_unitSquare_of_continuous hf
  have hvol : (volume : Measure Plane) = volume.prod volume := rfl
  rw [unitSquare, hvol, MeasureTheory.setIntegral_prod _ hint_rot]
  have hswap_int : Integrable (Function.uncurry fun x y : ℝ => f (-y, x))
      ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
        (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
    rw [Measure.prod_restrict]
    exact hint_rot
  rw [MeasureTheory.integral_integral_swap hswap_int]
  rw [integral_Ioo_eq_intervalIntegral (fun y => ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f (-y, x))]
  have hneg := intervalIntegral.integral_comp_neg
    (a := (-(1 : ℝ) / 2)) (b := (1 / 2 : ℝ))
    (fun y => ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f (y, x))
  have hbounds : (-((1 : ℝ) / 2) = -(1 : ℝ) / 2) ∧ (-(-(1 : ℝ) / 2) = 1 / 2) := by
    constructor <;> ring
  rw [hbounds.1, hbounds.2] at hneg
  rw [hneg, ← integral_Ioo_eq_intervalIntegral]
  rw [← MeasureTheory.setIntegral_prod f hint_orig]

lemma lowestEigenvalue_neg_B (a B : ℝ) :
    lowestEigenvalue a (-B) = lowestEigenvalue a B := by
  have hstep : ∀ B' : ℝ,
      {r | ∃ u : Plane → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
        0 < mass u ∧ r = quadraticForm a B' u / mass u} ⊆
      {r | ∃ u : Plane → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
        0 < mass u ∧ r = quadraticForm a (-B') u / mass u} := by
    rintro B' r ⟨u, hu_cd, hu_cs, hu_supp, hu_mass, rfl⟩
    let v : Plane → ℂ := fun p => Complex.conjCLE (u p)
    have hv_cd : ContDiff ℝ ∞ v := Complex.conjCLE.contDiff.comp hu_cd
    have hv_cs : HasCompactSupport v := hu_cs.comp_left (map_zero Complex.conjCLE)
    have hv_supp : tsupport v ⊆ unitSquare :=
      (tsupport_comp_subset (map_zero Complex.conjCLE) u).trans hu_supp
    have hv_mass : mass v = mass u := by
      unfold mass
      refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ => ?_
      simp [v]
    have hv_fderiv : ∀ p w, fderiv ℝ v p w = Complex.conjCLE (fderiv ℝ u p w) := fun p w => by
      have h1 : HasFDerivAt u (fderiv ℝ u p) p :=
        (hu_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt v (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u p)) p :=
        Complex.conjCLE.hasFDerivAt.comp p h1
      rw [h2.fderiv]
      rfl
    have hv_mX : ∀ p, ‖magneticX (-B') v p‖ = ‖magneticX B' u p‖ := fun p => by
      have heq : magneticX (-B') v p = Complex.conjCLE (magneticX B' u p) := by
        rw [magneticX, magneticX, hv_fderiv p (1, 0)]
        simp only [v, Complex.conjCLE_apply, map_add, map_mul,
          Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring
      rw [heq, Complex.conjCLE_apply, Complex.norm_conj]
    have hv_mY : ∀ p, ‖magneticY (-B') v p‖ = ‖magneticY B' u p‖ := fun p => by
      have heq : magneticY (-B') v p = Complex.conjCLE (magneticY B' u p) := by
        rw [magneticY, magneticY, hv_fderiv p (0, 1)]
        simp only [v, Complex.conjCLE_apply, map_sub, map_mul,
          Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring
      rw [heq, Complex.conjCLE_apply, Complex.norm_conj]
    refine ⟨v, hv_cd, hv_cs, hv_supp, by rwa [hv_mass], ?_⟩
    rw [hv_mass]
    congr 1
    unfold quadraticForm
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p _ => ?_
    rw [hv_mX, hv_mY]
  unfold lowestEigenvalue
  congr 1
  apply Set.Subset.antisymm
  · simpa [neg_neg] using hstep (-B)
  · exact hstep B

lemma lowestEigenvalue_inv_a (a B : ℝ) :
    lowestEigenvalue a⁻¹ B = lowestEigenvalue a B := by
  let rot : Plane ≃L[ℝ] Plane :=
    { toFun := fun p => (-p.2, p.1)
      invFun := fun p => (p.2, -p.1)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by ext <;> simp [add_comm]
      map_smul' := fun c ⟨x, y⟩ => by ext <;> simp
      continuous_toFun := continuous_snd.neg.prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk continuous_fst.neg }
  have hrot_sq : ∀ p : Plane, rot p ∈ unitSquare ↔ p ∈ unitSquare := fun ⟨x, y⟩ => by
    simp only [rot, unitSquare, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, mem_prod, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> constructor <;> linarith
  have hstep : ∀ a' : ℝ,
      {r | ∃ u : Plane → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
        0 < mass u ∧ r = quadraticForm a' B u / mass u} ⊆
      {r | ∃ u : Plane → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
        0 < mass u ∧ r = quadraticForm a'⁻¹ B u / mass u} := by
    rintro a' r ⟨u, hu_cd, hu_cs, hu_supp, hu_mass, rfl⟩
    let v : Plane → ℂ := fun p => u (rot p)
    have hv_cd : ContDiff ℝ ∞ v := hu_cd.comp rot.contDiff
    have hv_cs : HasCompactSupport v :=
      hu_cs.comp_homeomorph rot.toHomeomorph
    have hv_supp : tsupport v ⊆ unitSquare := by
      have hts : tsupport v = rot ⁻¹' tsupport u := by
        exact tsupport_comp_eq_preimage u rot.toHomeomorph
      rw [hts]
      intro p hp
      exact (hrot_sq p).mp (hu_supp hp)
    have hv_mass : mass v = mass u := by
      unfold mass
      have hcont : Continuous fun p : Plane => ‖u p‖ ^ 2 :=
        (continuous_norm.comp hu_cd.continuous).pow 2
      exact setIntegral_unitSquare_rot hcont
    have hv_fderiv : ∀ p w, fderiv ℝ v p w = fderiv ℝ u (rot p) (rot w) := fun p w => by
      have h1 : HasFDerivAt u (fderiv ℝ u (rot p)) (rot p) :=
        (hu_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt v ((fderiv ℝ u (rot p)).comp rot.toContinuousLinearMap) p :=
        h1.comp p rot.hasFDerivAt
      rw [h2.fderiv]
      rfl
    have hv_mX : ∀ p, magneticX B v p = magneticY B u (rot p) := fun p => by
      have h10 : rot (1, 0) = (0, 1) := by ext <;> simp [rot]
      simp only [magneticX, magneticY, hv_fderiv, h10, v]
      have hp1 : (rot p).1 = -p.2 := rfl
      rw [hp1]
      push_cast
      ring
    have hv_mY : ∀ p, magneticY B v p = -magneticX B u (rot p) := fun p => by
      have h01 : rot (0, 1) = (-1, 0) := by ext <;> simp [rot]
      have hneg : fderiv ℝ u (rot p) (-1, 0) = -fderiv ℝ u (rot p) (1, 0) := by
        have : ((-1, 0) : Plane) = -((1, 0) : Plane) := by ext <;> simp
        rw [this, map_neg]
      simp only [magneticX, magneticY, hv_fderiv, h01, hneg, v]
      have hp2 : (rot p).2 = p.1 := rfl
      rw [hp2]
      push_cast
      ring
    have hv_qf : quadraticForm a'⁻¹ B v = quadraticForm a' B u := by
      unfold quadraticForm
      have heq : (fun p : Plane => (a'⁻¹)⁻¹ ^ 2 * ‖magneticX B v p‖ ^ 2 +
          (a'⁻¹) ^ 2 * ‖magneticY B v p‖ ^ 2) =
          (fun p : Plane => a'⁻¹ ^ 2 * ‖magneticX B u (rot p)‖ ^ 2 +
            a' ^ 2 * ‖magneticY B u (rot p)‖ ^ 2) := by
        ext p
        rw [inv_inv, hv_mX, hv_mY, norm_neg]
        ring
      rw [heq]
      have hcont : Continuous fun p : Plane =>
          a'⁻¹ ^ 2 * ‖magneticX B u p‖ ^ 2 + a' ^ 2 * ‖magneticY B u p‖ ^ 2 :=
        (continuous_const.mul ((continuous_norm.comp (continuous_magneticX B hu_cd)).pow 2)).add
          (continuous_const.mul ((continuous_norm.comp (continuous_magneticY B hu_cd)).pow 2))
      exact setIntegral_unitSquare_rot hcont
    exact ⟨v, hv_cd, hv_cs, hv_supp, by rwa [hv_mass], by rw [hv_qf, hv_mass]⟩
  unfold lowestEigenvalue
  congr 1
  apply Set.Subset.antisymm
  · simpa [inv_inv] using hstep a⁻¹
  · exact hstep a

/-! ## Section 2: Gauge-removed 1D Picône-Poincaré inequality -/

lemma cos_pi_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)) :
    0 < Real.cos (Real.pi * x) := by
  apply Real.cos_pos_of_mem_Ioo
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> nlinarith [hx.1, hx.2]

lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * ((starRingEnd ℂ (f x)) * f').re) x := by
  have heq : (fun t => ‖f t‖ ^ 2) = fun t => (f t).re ^ 2 + (f t).im ^ 2 := by
    ext t
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [heq]
  have hre : HasDerivAt (fun t => (f t).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun t => (f t).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hsum : HasDerivAt (fun t => (f t).re ^ 2 + (f t).im ^ 2)
      (((2 : ℕ) : ℝ) * (f x).re ^ (2 - 1) * f'.re + ((2 : ℕ) : ℝ) * (f x).im ^ (2 - 1) * f'.im) x :=
    (hre.pow 2).add (him.pow 2)
  have heq' : ((2 : ℕ) : ℝ) * (f x).re ^ (2 - 1) * f'.re +
      ((2 : ℕ) : ℝ) * (f x).im ^ (2 - 1) * f'.im =
      2 * ((starRingEnd ℂ (f x)) * f').re := by
    simp [Complex.mul_re]
    ring
  rwa [heq'] at hsum

/-- 1D magnetic Poincaré inequality via phase removal and the `cos(π x)` Picône identity. -/
lemma poincare_1d_magnetic (α : ℝ) (g : ℝ → ℂ)
    (hg_cd : ContDiff ℝ ∞ g) (_hg_cs : HasCompactSupport g)
    (hg_supp : tsupport g ⊆ Ioo (-(1 : ℝ) / 2) (1 / 2)) :
    Real.pi ^ 2 * ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), ‖g x‖ ^ 2 ≤
      ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2),
        ‖deriv g x + Complex.I * (α : ℂ) * g x‖ ^ 2 := by
  let v : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((α * x : ℝ) : ℂ)) * g x
  let v' : ℝ → ℂ := fun x =>
    Complex.exp (Complex.I * ((α * x : ℝ) : ℂ)) * (deriv g x + Complex.I * (α : ℂ) * g x)
  have hv_deriv : ∀ x, HasDerivAt v (v' x) x := fun x => by
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((α * t : ℝ) : ℂ)) (Complex.I * (α : ℂ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => α * t) α x := by simpa using (hasDerivAt_id x).const_mul α
      have h2 : HasDerivAt (fun t : ℝ => ((α * t : ℝ) : ℂ)) (α : ℂ) x :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1
      simpa using h2.const_mul Complex.I
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((α * x : ℝ) : ℂ)) * (Complex.I * (α : ℂ))) x :=
      hlin.cexp
    have hg' : HasDerivAt g (deriv g x) x :=
      (hg_cd.differentiable (by simp)).differentiableAt.hasDerivAt
    have hmul : HasDerivAt v
        (Complex.exp (Complex.I * ((α * x : ℝ) : ℂ)) * (Complex.I * (α : ℂ)) * g x +
          Complex.exp (Complex.I * ((α * x : ℝ) : ℂ)) * deriv g x) x := hexp.mul hg'
    have heq' : Complex.exp (Complex.I * ((α * x : ℝ) : ℂ)) * (Complex.I * (α : ℂ)) * g x +
        Complex.exp (Complex.I * ((α * x : ℝ) : ℂ)) * deriv g x = v' x := by
      dsimp [v']; ring
    rwa [heq'] at hmul
  have hv_norm : ∀ x, ‖v x‖ = ‖g x‖ := fun x => by
    dsimp [v]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hv'_norm : ∀ x, ‖v' x‖ = ‖deriv g x + Complex.I * (α : ℂ) * g x‖ := fun x => by
    dsimp [v']
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  let φ : ℝ → ℝ := fun x => Real.cos (Real.pi * x)
  let φ' : ℝ → ℝ := fun x => -Real.pi * Real.sin (Real.pi * x)
  have hφ_deriv : ∀ x, HasDerivAt φ (φ' x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    convert h1.cos using 1
    dsimp [φ']; ring
  have hφ'_deriv : ∀ x, HasDerivAt φ' (-(Real.pi ^ 2) * φ x) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hder : HasDerivAt φ' (-Real.pi * (Real.cos (Real.pi * x) * Real.pi)) x :=
      h1.sin.const_mul (-Real.pi)
    have heq' : -Real.pi * (Real.cos (Real.pi * x) * Real.pi) = -(Real.pi ^ 2) * φ x := by
      dsimp [φ]; ring
    rwa [heq'] at hder
  let w : ℝ → ℂ := fun x =>
    if x ∈ Ioo (-(1 : ℝ) / 2) (1 / 2) then ((φ x : ℝ) : ℂ)⁻¹ * v x else 0
  let w' : ℝ → ℂ := fun x =>
    if x ∈ Ioo (-(1 : ℝ) / 2) (1 / 2) then
      ((φ x : ℝ) : ℂ)⁻¹ * v' x - ((φ' x / φ x ^ 2 : ℝ) : ℂ) * v x
    else 0
  have hw_deriv : ∀ x, HasDerivAt w (w' x) x := fun x => by
    by_cases hx : x ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)
    · have hφ_pos : 0 < φ x := cos_pi_pos_of_mem_Ioo hx
      have hφc_ne : ((φ x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ_pos.ne'
      have hφ_c : HasDerivAt (fun t : ℝ => ((φ t : ℝ) : ℂ)) ((φ' x : ℝ) : ℂ) x :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hφ_deriv x)
      have hinv : HasDerivAt (fun t : ℝ => ((φ t : ℝ) : ℂ)⁻¹)
          (-((φ' x : ℝ) : ℂ) / ((φ x : ℝ) : ℂ) ^ 2) x := hφ_c.inv hφc_ne
      have hmul := hinv.mul (hv_deriv x)
      have hloc : w =ᶠ[nhds x] fun t => ((φ t : ℝ) : ℂ)⁻¹ * v t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        simp only [w, if_pos ht]
      have hder : HasDerivAt w
          (-((φ' x : ℝ) : ℂ) / ((φ x : ℝ) : ℂ) ^ 2 * v x + ((φ x : ℝ) : ℂ)⁻¹ * v' x) x :=
        hmul.congr_of_eventuallyEq hloc
      have heq' : -((φ' x : ℝ) : ℂ) / ((φ x : ℝ) : ℂ) ^ 2 * v x + ((φ x : ℝ) : ℂ)⁻¹ * v' x =
          w' x := by
        simp only [w', if_pos hx]
        push_cast
        ring
      rwa [heq'] at hder
    · have hx_not : x ∉ tsupport g := fun hmem => hx (hg_supp hmem)
      have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
      have hloc : w =ᶠ[nhds x] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hx_not] with t ht
        have hgt : g t = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [w, v, hgt]
      have hder := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hloc
      have hw'0 : w' x = 0 := by simp only [w', if_neg hx]
      rwa [hw'0]
  let F : ℝ → ℝ := fun x => φ x * φ' x * ‖w x‖ ^ 2
  let F' : ℝ → ℝ := fun x =>
    (φ' x ^ 2 - Real.pi ^ 2 * φ x ^ 2) * ‖w x‖ ^ 2 +
      φ x * φ' x * (2 * ((starRingEnd ℂ (w x)) * w' x).re)
  have hF_deriv : ∀ x, HasDerivAt F (F' x) x := fun x => by
    have h1 := (hφ_deriv x).mul (hφ'_deriv x)
    have h2 := hasDerivAt_norm_sq_complex (hw_deriv x)
    have hder : HasDerivAt F
        ((φ' x * φ' x + φ x * (-(Real.pi ^ 2) * φ x)) * ‖w x‖ ^ 2 +
          φ x * φ' x * (2 * ((starRingEnd ℂ (w x)) * w' x).re)) x :=
      h1.mul h2
    have heq' : (φ' x * φ' x + φ x * (-(Real.pi ^ 2) * φ x)) * ‖w x‖ ^ 2 +
        φ x * φ' x * (2 * ((starRingEnd ℂ (w x)) * w' x).re) = F' x := by
      dsimp [F']; ring
    rwa [heq'] at hder
  have hF_endpoints : F (1 / 2) = 0 ∧ F (-(1 : ℝ) / 2) = 0 := by
    have h1 : (1 / 2 : ℝ) ∉ Ioo (-(1 : ℝ) / 2) (1 / 2) := by simp
    have h2 : (-(1 : ℝ) / 2) ∉ Ioo (-(1 : ℝ) / 2) (1 / 2) := by simp
    constructor
    · dsimp only [F, w]; rw [if_neg h1]; simp
    · dsimp only [F, w]; rw [if_neg h2]; simp
  have hpointwise : ∀ x, F' x ≤ ‖v' x‖ ^ 2 - Real.pi ^ 2 * ‖v x‖ ^ 2 := fun x => by
    by_cases hx : x ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)
    · have hφ_pos : 0 < φ x := cos_pi_pos_of_mem_Ioo hx
      have hv_eq : v x = ((φ x : ℝ) : ℂ) * w x := by
        simp only [w, if_pos hx]
        rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hφ_pos.ne'), one_mul]
      have hv'_eq : v' x = ((φ' x : ℝ) : ℂ) * w x + ((φ x : ℝ) : ℂ) * w' x := by
        have hloc : v =ᶠ[nhds x] fun t => ((φ t : ℝ) : ℂ) * w t := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
          have hφt : 0 < φ t := cos_pi_pos_of_mem_Ioo ht
          simp only [w, if_pos ht]
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hφt.ne'), one_mul]
        have hφ_c : HasDerivAt (fun t : ℝ => ((φ t : ℝ) : ℂ)) ((φ' x : ℝ) : ℂ) x :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hφ_deriv x)
        have h1 : HasDerivAt (fun t => ((φ t : ℝ) : ℂ) * w t)
            (((φ' x : ℝ) : ℂ) * w x + ((φ x : ℝ) : ℂ) * w' x) x :=
          hφ_c.mul (hw_deriv x)
        exact (hv_deriv x).unique (h1.congr_of_eventuallyEq hloc)
      have hnorm_v : ‖v x‖ ^ 2 = φ x ^ 2 * ‖w x‖ ^ 2 := by
        rw [hv_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hnorm_v' : ‖v' x‖ ^ 2 =
          φ' x ^ 2 * ‖w x‖ ^ 2 + φ x ^ 2 * ‖w' x‖ ^ 2 +
            φ x * φ' x * (2 * ((starRingEnd ℂ (w x)) * w' x).re) := by
        rw [hv'_eq, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]
        ring
      have hnonneg : 0 ≤ φ x ^ 2 * ‖w' x‖ ^ 2 := by positivity
      have hexp : (φ' x ^ 2 - Real.pi ^ 2 * φ x ^ 2) * ‖w x‖ ^ 2 =
          φ' x ^ 2 * ‖w x‖ ^ 2 - Real.pi ^ 2 * (φ x ^ 2 * ‖w x‖ ^ 2) := by ring
      dsimp only [F']
      rw [hnorm_v, hnorm_v', hexp]
      linarith
    · have hx_not : x ∉ tsupport g := fun hmem => hx (hg_supp hmem)
      have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
      have hgv : g =ᶠ[nhds x] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hx_not] with t ht
        exact image_eq_zero_of_notMem_tsupport ht
      have hgx : g x = 0 := hgv.self_of_nhds
      have hdgx : deriv g x = 0 := by
        rw [hgv.deriv_eq, deriv_const]
      have hwx : w x = 0 := by simp only [w, if_neg hx]
      have hw'x : w' x = 0 := by simp only [w', if_neg hx]
      simp [F', v, v', hgx, hdgx, hwx, hw'x]
  have hF'_cont : Continuous F' := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ioo (-(1 : ℝ) / 2) (1 / 2)
    · have hφ_pos : 0 < φ x := cos_pi_pos_of_mem_Ioo hx
      have hv_cd : ContDiff ℝ ∞ v := by
        refine (ContDiff.cexp ?_).mul hg_cd
        exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
      have hv'_cont : Continuous v' := by
        have hdg : Continuous (deriv g) := hg_cd.continuous_deriv (by simp)
        refine (Complex.continuous_exp.comp ?_).mul (hdg.add (continuous_const.mul hg_cd.continuous))
        exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      have hφ_cont : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hφ'_cont : Continuous φ' :=
        continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      have hw_contAt : ContinuousAt w x := by
        have hloc : w =ᶠ[nhds x] fun t => ((φ t : ℝ) : ℂ)⁻¹ * v t := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; simp only [w, if_pos ht]
        refine ContinuousAt.congr ?_ hloc.symm
        exact ((Complex.continuous_ofReal.comp hφ_cont).continuousAt.inv₀
          (Complex.ofReal_ne_zero.mpr hφ_pos.ne')).mul hv_cd.continuous.continuousAt
      have hw'_contAt : ContinuousAt w' x := by
        have hloc : w' =ᶠ[nhds x] fun t =>
            ((φ t : ℝ) : ℂ)⁻¹ * v' t - ((φ' t / φ t ^ 2 : ℝ) : ℂ) * v t := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; simp only [w', if_pos ht]
        refine ContinuousAt.congr ?_ hloc.symm
        have h1 := ((Complex.continuous_ofReal.comp hφ_cont).continuousAt.inv₀
          (Complex.ofReal_ne_zero.mpr hφ_pos.ne')).mul hv'_cont.continuousAt
        have h2 := (Complex.continuous_ofReal.continuousAt.comp
          (hφ'_cont.continuousAt.div (hφ_cont.continuousAt.pow 2) (pow_ne_zero 2 hφ_pos.ne'))).mul
          hv_cd.continuous.continuousAt
        exact h1.sub h2
      have hF'_eq : F' = fun t =>
          (φ' t ^ 2 - Real.pi ^ 2 * φ t ^ 2) * ‖w t‖ ^ 2 +
            φ t * φ' t * (2 * ((starRingEnd ℂ (w t)) * w' t).re) := rfl
      rw [hF'_eq]
      refine (((hφ'_cont.continuousAt.pow 2).sub
        (continuousAt_const.mul (hφ_cont.continuousAt.pow 2))).mul
        (continuous_norm.continuousAt.comp hw_contAt |>.pow 2)).add ?_
      refine (hφ_cont.continuousAt.mul hφ'_cont.continuousAt).mul ?_
      have hre_cont : ContinuousAt (fun t => ((starRingEnd ℂ (w t)) * w' t).re) x :=
        Complex.reCLM.continuous.continuousAt.comp
          ((Complex.conjCLE.continuous.continuousAt.comp hw_contAt).mul hw'_contAt)
      exact continuousAt_const.mul hre_cont
    · have hx_not : x ∉ tsupport g := fun hmem => hx (hg_supp hmem)
      have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
      have hloc : F' =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hx_not] with t ht
        have hgt : g t = 0 := image_eq_zero_of_notMem_tsupport ht
        have hgt_loc : g =ᶠ[nhds t] fun _ => (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds ht] with s hs
          exact image_eq_zero_of_notMem_tsupport hs
        have hdg_t : deriv g t = 0 := by rw [hgt_loc.deriv_eq, deriv_const]
        have hwt : w t = 0 := by simp [w, v, hgt]
        have hw't : w' t = 0 := by simp [w', v, v', hgt, hdg_t]
        simp [F', hwt, hw't]
      exact continuousAt_const.congr hloc.symm
  have hFTC : ∫ x in (-(1 : ℝ) / 2)..(1 / 2), F' x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
      (hF'_cont.intervalIntegrable _ _), hF_endpoints.1, hF_endpoints.2, sub_self]
  have hcont_rhs : Continuous fun x => ‖v' x‖ ^ 2 - Real.pi ^ 2 * ‖v x‖ ^ 2 := by
    have hdg : Continuous (deriv g) := hg_cd.continuous_deriv (by simp)
    have h1 : Continuous fun x => ‖v' x‖ ^ 2 := by
      simp_rw [hv'_norm]
      exact (continuous_norm.comp (hdg.add (continuous_const.mul hg_cd.continuous))).pow 2
    have h2 : Continuous fun x => ‖v x‖ ^ 2 := by
      simp_rw [hv_norm]
      exact (continuous_norm.comp hg_cd.continuous).pow 2
    exact h1.sub (continuous_const.mul h2)
  have hineq_int : 0 ≤ ∫ x in (-(1 : ℝ) / 2)..(1 / 2), (‖v' x‖ ^ 2 - Real.pi ^ 2 * ‖v x‖ ^ 2) := by
    rw [← hFTC]
    exact intervalIntegral.integral_mono_on (by norm_num : (-(1 : ℝ) / 2) ≤ 1 / 2)
      (hF'_cont.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _)
      (fun x _ => hpointwise x)
  have hcont_v' : Continuous fun x => ‖deriv g x + Complex.I * (α : ℂ) * g x‖ ^ 2 := by
    have hdg : Continuous (deriv g) := hg_cd.continuous_deriv (by simp)
    exact (continuous_norm.comp (hdg.add (continuous_const.mul hg_cd.continuous))).pow 2
  have hcont_v : Continuous fun x => Real.pi ^ 2 * ‖g x‖ ^ 2 :=
    continuous_const.mul ((continuous_norm.comp hg_cd.continuous).pow 2)
  simp_rw [hv'_norm, hv_norm] at hineq_int
  rw [intervalIntegral.integral_sub (hcont_v'.intervalIntegrable _ _)
    (hcont_v.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hineq_int
  rw [integral_Ioo_eq_intervalIntegral, integral_Ioo_eq_intervalIntegral]
  linarith

lemma magneticX_integral_ge (B : ℝ) {u : Plane → ℂ}
    (hu_cd : ContDiff ℝ ∞ u) (_hu_cs : HasCompactSupport u) (hu_supp : tsupport u ⊆ unitSquare) :
    Real.pi ^ 2 * mass u ≤
      ∫ p in unitSquare, ‖magneticX B u p‖ ^ 2 := by
  have hcont_u : Continuous fun p : Plane => ‖u p‖ ^ 2 :=
    (continuous_norm.comp hu_cd.continuous).pow 2
  have hcont_mX : Continuous fun p : Plane => ‖magneticX B u p‖ ^ 2 :=
    (continuous_norm.comp (continuous_magneticX B hu_cd)).pow 2
  have hint_u : IntegrableOn (fun p : Plane => ‖u p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous hcont_u
  have hint_mX : IntegrableOn (fun p : Plane => ‖magneticX B u p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous hcont_mX
  unfold mass
  have hvol : (volume : Measure Plane) = volume.prod volume := rfl
  rw [unitSquare, hvol, MeasureTheory.setIntegral_prod _ hint_u,
    MeasureTheory.setIntegral_prod _ hint_mX]
  have hswap_u : Integrable (Function.uncurry fun x y : ℝ => ‖u (x, y)‖ ^ 2)
      ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
        (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
    rw [Measure.prod_restrict]; exact hint_u
  have hswap_mX : Integrable (Function.uncurry fun x y : ℝ => ‖magneticX B u (x, y)‖ ^ 2)
      ((volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2))).prod
        (volume.restrict (Ioo (-(1 : ℝ) / 2) (1 / 2)))) := by
    rw [Measure.prod_restrict]; exact hint_mX
  rw [MeasureTheory.integral_integral_swap hswap_u,
    MeasureTheory.integral_integral_swap hswap_mX, ← MeasureTheory.integral_const_mul]
  have hint_y1 : IntegrableOn
      (fun y => Real.pi ^ 2 * ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), ‖u (x, y)‖ ^ 2)
      (Ioo (-(1 : ℝ) / 2) (1 / 2)) volume :=
    (hswap_u.integral_prod_right).const_mul (Real.pi ^ 2)
  have hint_y2 : IntegrableOn
      (fun y => ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), ‖magneticX B u (x, y)‖ ^ 2)
      (Ioo (-(1 : ℝ) / 2) (1 / 2)) volume :=
    hswap_mX.integral_prod_right
  refine setIntegral_mono_on hint_y1 hint_y2 measurableSet_Ioo fun y _ => ?_
  let g : ℝ → ℂ := fun x => u (x, y)
  have hg_cd : ContDiff ℝ ∞ g :=
    hu_cd.comp (contDiff_id.prodMk contDiff_const)
  have hg_pre : tsupport g ⊆ (fun x : ℝ => (x, y)) ⁻¹' tsupport u :=
    closure_minimal (fun x hx => subset_tsupport u hx)
      ((isClosed_tsupport u).preimage (continuous_id.prodMk continuous_const))
  have hg_supp : tsupport g ⊆ Ioo (-(1 : ℝ) / 2) (1 / 2) := fun x hx =>
    (hu_supp (hg_pre hx)).1
  have hg_cs : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) (hg_supp.trans Ioo_subset_Icc_self)
  have hdg : ∀ x, deriv g x = fderiv ℝ u (x, y) (1, 0) := fun x => by
    have h1 : HasFDerivAt u (fderiv ℝ u (x, y)) (x, y) :=
      (hu_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact (h1.comp_hasDerivAt x h2).deriv
  have hpoinc := poincare_1d_magnetic (B * y / 2) g hg_cd hg_cs hg_supp
  have heq_int : ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2),
      ‖deriv g x + Complex.I * ((B * y / 2 : ℝ) : ℂ) * g x‖ ^ 2 =
      ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), ‖magneticX B u (x, y)‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    rw [hdg x]; rfl
  rwa [heq_int] at hpoinc

lemma magneticY_integral_ge (B : ℝ) {u : Plane → ℂ}
    (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) (hu_supp : tsupport u ⊆ unitSquare) :
    Real.pi ^ 2 * mass u ≤
      ∫ p in unitSquare, ‖magneticY B u p‖ ^ 2 := by
  let rot : Plane ≃L[ℝ] Plane :=
    { toFun := fun p => (-p.2, p.1)
      invFun := fun p => (p.2, -p.1)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by ext <;> simp [add_comm]
      map_smul' := fun c ⟨x, y⟩ => by ext <;> simp
      continuous_toFun := continuous_snd.neg.prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk continuous_fst.neg }
  have hrot_sq : ∀ p : Plane, rot p ∈ unitSquare ↔ p ∈ unitSquare := fun ⟨x, y⟩ => by
    simp only [rot, unitSquare, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, mem_prod, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> constructor <;> linarith
  let v : Plane → ℂ := fun p => u (rot p)
  have hv_cd : ContDiff ℝ ∞ v := hu_cd.comp rot.contDiff
  have hv_cs : HasCompactSupport v := hu_cs.comp_homeomorph rot.toHomeomorph
  have hv_supp : tsupport v ⊆ unitSquare := by
    have hts : tsupport v = rot ⁻¹' tsupport u :=
      tsupport_comp_eq_preimage u rot.toHomeomorph
    rw [hts]
    intro p hp; exact (hrot_sq p).mp (hu_supp hp)
  have hv_mass : mass v = mass u :=
    setIntegral_unitSquare_rot ((continuous_norm.comp hu_cd.continuous).pow 2)
  have hv_mX : ∀ p, magneticX B v p = magneticY B u (rot p) := fun p => by
    have h1 : HasFDerivAt u (fderiv ℝ u (rot p)) (rot p) :=
      (hu_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt v ((fderiv ℝ u (rot p)).comp rot.toContinuousLinearMap) p :=
      h1.comp p rot.hasFDerivAt
    have h10 : rot (1, 0) = (0, 1) := by ext <;> simp [rot]
    have hfd : fderiv ℝ v p (1, 0) = fderiv ℝ u (rot p) (0, 1) := by
      rw [h2.fderiv]; exact congr_arg (fderiv ℝ u (rot p)) h10
    simp only [magneticX, magneticY, hfd, v]
    have hp1 : (rot p).1 = -p.2 := rfl
    rw [hp1]; push_cast; ring
  have hbound := magneticX_integral_ge B hv_cd hv_cs hv_supp
  rw [hv_mass] at hbound
  have hrot_int : ∫ p in unitSquare, ‖magneticX B v p‖ ^ 2 =
      ∫ p in unitSquare, ‖magneticY B u p‖ ^ 2 := by
    simp_rw [hv_mX]
    exact setIntegral_unitSquare_rot
      ((continuous_norm.comp (continuous_magneticY B hu_cd)).pow 2)
  rwa [hrot_int] at hbound

lemma quadraticForm_ge_pi_sq (a B : ℝ) {u : Plane → ℂ}
    (hu_cd : ContDiff ℝ ∞ u) (hu_cs : HasCompactSupport u) (hu_supp : tsupport u ⊆ unitSquare) :
    Real.pi ^ 2 * (a⁻¹ ^ 2 + a ^ 2) * mass u ≤ quadraticForm a B u := by
  have hX := magneticX_integral_ge B hu_cd hu_cs hu_supp
  have hY := magneticY_integral_ge B hu_cd hu_cs hu_supp
  have hintX : IntegrableOn (fun p => a⁻¹ ^ 2 * ‖magneticX B u p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous
      (continuous_const.mul ((continuous_norm.comp (continuous_magneticX B hu_cd)).pow 2))
  have hintY : IntegrableOn (fun p => a ^ 2 * ‖magneticY B u p‖ ^ 2) unitSquare volume :=
    integrableOn_unitSquare_of_continuous
      (continuous_const.mul ((continuous_norm.comp (continuous_magneticY B hu_cd)).pow 2))
  unfold quadraticForm
  rw [integral_add hintX hintY, integral_const_mul, integral_const_mul]
  have h1 : a⁻¹ ^ 2 * (Real.pi ^ 2 * mass u) ≤ a⁻¹ ^ 2 * ∫ p in unitSquare, ‖magneticX B u p‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hX (sq_nonneg _)
  have h2 : a ^ 2 * (Real.pi ^ 2 * mass u) ≤ a ^ 2 * ∫ p in unitSquare, ‖magneticY B u p‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hY (sq_nonneg _)
  linarith

/-! ## Section 3: Smooth cosine-cutoff trial functions and upper bound -/

lemma integral_cos_pi_sq :
    ∫ x in (-(1 : ℝ) / 2)..(1 / 2), Real.cos (Real.pi * x) ^ 2 = 1 / 2 := by
  let F : ℝ → ℝ := fun x => x / 2 + Real.sin (2 * Real.pi * x) / (4 * Real.pi)
  have hF : ∀ x, HasDerivAt F (Real.cos (Real.pi * x) ^ 2) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h3 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t) / (4 * Real.pi))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (4 * Real.pi)) x :=
      h2.sin.div_const (4 * Real.pi)
    have hder : HasDerivAt F (1 / 2 + Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (4 * Real.pi)) x :=
      h1.add h3
    have hcos : Real.cos (2 * Real.pi * x) = 2 * Real.cos (Real.pi * x) ^ 2 - 1 := by
      have : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
      rw [this, Real.cos_two_mul]
    have heq : 1 / 2 + Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (4 * Real.pi) =
        Real.cos (Real.pi * x) ^ 2 := by
      rw [hcos]
      field_simp [Real.pi_pos.ne']
      ring
    rwa [heq] at hder
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _)]
  dsimp [F]
  have hsin1 : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
    have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hsin2 : Real.sin (2 * Real.pi * (-(1 : ℝ) / 2)) = 0 := by
    have : 2 * Real.pi * (-(1 : ℝ) / 2) = -Real.pi := by ring
    rw [this, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hsin1, hsin2]
  ring

lemma integral_sin_pi_sq :
    ∫ x in (-(1 : ℝ) / 2)..(1 / 2), Real.sin (Real.pi * x) ^ 2 = 1 / 2 := by
  have hsum : ∫ x in (-(1 : ℝ) / 2)..(1 / 2),
      (Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2) = 1 := by
    simp_rw [Real.sin_sq_add_cos_sq]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hs_cont : Continuous fun x : ℝ => Real.sin (Real.pi * x) ^ 2 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  have hc_cont : Continuous fun x : ℝ => Real.cos (Real.pi * x) ^ 2 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_add (hs_cont.intervalIntegrable _ _) (hc_cont.intervalIntegrable _ _),
    integral_cos_pi_sq] at hsum
  linarith

lemma abs_cos_pi_le_of_collar {x δ : ℝ}
    (hx1 : -(1 : ℝ) / 2 < x) (hx2 : x < 1 / 2)
    (hcol : x < -(1 : ℝ) / 2 + 2 * δ ∨ 1 / 2 - 2 * δ < x) :
    |Real.cos (Real.pi * x)| ≤ 2 * Real.pi * δ := by
  rcases hcol with hL | hR
  · have heq : Real.cos (Real.pi * x) = Real.sin (Real.pi * (x + 1 / 2)) := by
      have : Real.pi * (x + 1 / 2) = Real.pi * x + Real.pi / 2 := by ring
      rw [this, Real.sin_add_pi_div_two]
    rw [heq]
    have hle := Real.abs_sin_le_abs (x := Real.pi * (x + 1 / 2))
    have hpos : 0 ≤ Real.pi * (x + 1 / 2) := mul_nonneg Real.pi_pos.le (by linarith)
    rw [abs_of_nonneg hpos] at hle
    nlinarith [Real.pi_pos]
  · have heq : Real.cos (Real.pi * x) = Real.sin (Real.pi * (1 / 2 - x)) := by
      have : Real.pi * (1 / 2 - x) = Real.pi / 2 - Real.pi * x := by ring
      rw [this, Real.sin_pi_div_two_sub]
    rw [heq]
    have hle := Real.abs_sin_le_abs (x := Real.pi * (1 / 2 - x))
    have hpos : 0 ≤ Real.pi * (1 / 2 - x) := mul_nonneg Real.pi_pos.le (by linarith)
    rw [abs_of_nonneg hpos] at hle
    nlinarith [Real.pi_pos]

lemma exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous fun t => |deriv Real.smoothTransition t| :=
    continuous_abs.comp ((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).continuous_deriv (by decide))
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hcont.continuousOn
  refine ⟨|deriv Real.smoothTransition t₀|, abs_nonneg _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hmax ht
  · have hzero : deriv Real.smoothTransition t = 0 := by
      by_cases hneg : t < 0
      · have hloc : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        rw [hloc.deriv_eq, deriv_const]
      · have hgt : 1 < t := by
          push Not at hneg
          by_contra hle; push Not at hle; exact ht ⟨hneg, hle⟩
        have hloc : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [hloc.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact abs_nonneg _

lemma exists_smooth_trial_1d (ε : ℝ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Ioo (-(1 : ℝ) / 2) (1 / 2) ∧
      0 < ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f x ^ 2 ∧
      ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), deriv f x ^ 2 ≤
        (Real.pi ^ 2 + ε) * ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f x ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  set Ccol : ℝ := ((4 * M + 1) * Real.pi) ^ 2
  have hCcol0 : 0 ≤ Ccol := sq_nonneg _
  set denom : ℝ := 16 * (Ccol + Real.pi ^ 2 + ε + 1)
  have hdenom_pos : 0 < denom := by positivity
  let δ : ℝ := min (1 / 16 : ℝ) (ε / denom)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hdenom_pos)
  have hδ_le16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / denom := min_le_right _ _
  let ηL : ℝ → ℝ := fun x => Real.smoothTransition ((x + 1 / 2 - δ) / δ)
  let ηR : ℝ → ℝ := fun x => Real.smoothTransition ((1 / 2 - δ - x) / δ)
  let η : ℝ → ℝ := fun x => ηL x * ηR x
  let f : ℝ → ℝ := fun x => η x * Real.cos (Real.pi * x)
  have hηL_cd : ContDiff ℝ ∞ ηL :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_id.add contDiff_const).sub contDiff_const).div_const δ)
  have hηR_cd : ContDiff ℝ ∞ ηR :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const δ)
  have hη_cd : ContDiff ℝ ∞ η := hηL_cd.mul hηR_cd
  have hf_cd : ContDiff ℝ ∞ f :=
    hη_cd.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hf_supp : tsupport f ⊆ Icc (-(1 : ℝ) / 2 + δ) (1 / 2 - δ) := by
    apply closure_minimal
    intro x hx
    rw [Function.mem_support] at hx
    constructor
    · by_contra hlt; push Not at hlt
      have harg : (x + 1 / 2 - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
      have h0 : ηL x = 0 := Real.smoothTransition.zero_of_nonpos harg
      exact hx (by simp [f, η, h0])
    · by_contra hgt; push Not at hgt
      have harg : (1 / 2 - δ - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
      have h0 : ηR x = 0 := Real.smoothTransition.zero_of_nonpos harg
      exact hx (by simp [f, η, h0])
    exact isClosed_Icc
  have hf_cs : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) hf_supp
  have hf_supp_Ioo : tsupport f ⊆ Ioo (-(1 : ℝ) / 2) (1 / 2) :=
    hf_supp.trans (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hη_one : ∀ x ∈ Icc (-(1 : ℝ) / 2 + 2 * δ) (1 / 2 - 2 * δ), η x = 1 := fun x hx => by
    have hL : 1 ≤ (x + 1 / 2 - δ) / δ := by
      rw [one_le_div hδ_pos]; linarith [hx.1]
    have hR : 1 ≤ (1 / 2 - δ - x) / δ := by
      rw [one_le_div hδ_pos]; linarith [hx.2]
    dsimp only [η, ηL, ηR]
    rw [Real.smoothTransition.one_of_one_le hL, Real.smoothTransition.one_of_one_le hR, one_mul]
  have hη_bounds : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x => by
    have hL0 := Real.smoothTransition.nonneg ((x + 1 / 2 - δ) / δ)
    have hL1 := Real.smoothTransition.le_one ((x + 1 / 2 - δ) / δ)
    have hR0 := Real.smoothTransition.nonneg ((1 / 2 - δ - x) / δ)
    have hR1 := Real.smoothTransition.le_one ((1 / 2 - δ - x) / δ)
    exact ⟨mul_nonneg hL0 hR0, by nlinarith⟩
  have hderiv_η : ∀ x, |deriv η x| ≤ 2 * M / δ := fun x => by
    have hst_diff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by decide)
    have hL_d : HasDerivAt ηL (deriv Real.smoothTransition ((x + 1 / 2 - δ) / δ) * (1 / δ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => (t + 1 / 2 - δ) / δ) (1 / δ) x := by
        simpa using (((hasDerivAt_id x).add_const (1 / 2 : ℝ)).sub_const δ).div_const δ
      exact (hst_diff _).hasDerivAt.comp x h1
    have hR_d : HasDerivAt ηR (deriv Real.smoothTransition ((1 / 2 - δ - x) / δ) * (-1 / δ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => (1 / 2 - δ - t) / δ) (-1 / δ) x := by
        simpa using ((hasDerivAt_const x (1 / 2 - δ)).sub (hasDerivAt_id x)).div_const δ
      exact (hst_diff _).hasDerivAt.comp x h1
    have hprod := hL_d.mul hR_d
    have hη_eq : η = ηL * ηR := rfl
    rw [hη_eq, hprod.deriv]
    have hL_b : |ηL x| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have hR_b : |ηR x| ≤ 1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have ht1 : |deriv Real.smoothTransition ((x + 1 / 2 - δ) / δ) * (1 / δ) * ηR x| ≤ M / δ := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hδ_pos)]
      have h1 := hM ((x + 1 / 2 - δ) / δ)
      calc
        |deriv Real.smoothTransition ((x + 1 / 2 - δ) / δ)| * (1 / δ) * |ηR x|
            ≤ M * (1 / δ) * 1 := by
              gcongr
        _ = M / δ := by ring
    have ht2 : |ηL x * (deriv Real.smoothTransition ((1 / 2 - δ - x) / δ) * (-1 / δ))| ≤ M / δ := by
      rw [abs_mul, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hδ_pos]
      have h1 := hM ((1 / 2 - δ - x) / δ)
      calc
        |ηL x| * (|deriv Real.smoothTransition ((1 / 2 - δ - x) / δ)| * (1 / δ))
            ≤ 1 * (M * (1 / δ)) := by
              gcongr
        _ = M / δ := by ring
    calc
      |deriv Real.smoothTransition ((x + 1 / 2 - δ) / δ) * (1 / δ) * ηR x +
          ηL x * (deriv Real.smoothTransition ((1 / 2 - δ - x) / δ) * (-1 / δ))|
          ≤ |deriv Real.smoothTransition ((x + 1 / 2 - δ) / δ) * (1 / δ) * ηR x| +
            |ηL x * (deriv Real.smoothTransition ((1 / 2 - δ - x) / δ) * (-1 / δ))| :=
            abs_add_le _ _
      _ ≤ M / δ + M / δ := add_le_add ht1 ht2
      _ = 2 * M / δ := by ring
  -- Lower bound on `∫ f^2`: at least `1/2 - 4 * δ`.
  have hf2_ge : 1 / 2 - 4 * δ ≤ ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f x ^ 2 := by
    rw [integral_Ioo_eq_intervalIntegral]
    have hcont_f2 : Continuous fun x => f x ^ 2 := hf_cd.continuous.pow 2
    have hcont_c2 : Continuous fun x => Real.cos (Real.pi * x) ^ 2 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
    have hsplit_f : ∫ x in (-(1 : ℝ) / 2)..(1 / 2), f x ^ 2 =
        (∫ x in (-(1 : ℝ) / 2)..(-(1 : ℝ) / 2 + 2 * δ), f x ^ 2) +
        (∫ x in (-(1 : ℝ) / 2 + 2 * δ)..(1 / 2 - 2 * δ), f x ^ 2) +
        (∫ x in (1 / 2 - 2 * δ)..(1 / 2), f x ^ 2) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_f2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 2 * δ))
        (hcont_f2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2 + 2 * δ) (1 / 2 - 2 * δ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_f2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2) (1 / 2 - 2 * δ))
        (hcont_f2.intervalIntegrable (μ := volume) (1 / 2 - 2 * δ) (1 / 2))
      linarith
    have hsplit_c : ∫ x in (-(1 : ℝ) / 2)..(1 / 2), Real.cos (Real.pi * x) ^ 2 =
        (∫ x in (-(1 : ℝ) / 2)..(-(1 : ℝ) / 2 + 2 * δ), Real.cos (Real.pi * x) ^ 2) +
        (∫ x in (-(1 : ℝ) / 2 + 2 * δ)..(1 / 2 - 2 * δ), Real.cos (Real.pi * x) ^ 2) +
        (∫ x in (1 / 2 - 2 * δ)..(1 / 2), Real.cos (Real.pi * x) ^ 2) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_c2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 2 * δ))
        (hcont_c2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2 + 2 * δ) (1 / 2 - 2 * δ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_c2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2) (1 / 2 - 2 * δ))
        (hcont_c2.intervalIntegrable (μ := volume) (1 / 2 - 2 * δ) (1 / 2))
      linarith
    have hmid : ∫ x in (-(1 : ℝ) / 2 + 2 * δ)..(1 / 2 - 2 * δ), f x ^ 2 =
        ∫ x in (-(1 : ℝ) / 2 + 2 * δ)..(1 / 2 - 2 * δ), Real.cos (Real.pi * x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith : -(1 : ℝ) / 2 + 2 * δ ≤ 1 / 2 - 2 * δ)] at hx
      simp [f, hη_one x hx]
    have hL_nonneg : 0 ≤ ∫ x in (-(1 : ℝ) / 2)..(-(1 : ℝ) / 2 + 2 * δ), f x ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
    have hR_nonneg : 0 ≤ ∫ x in (1 / 2 - 2 * δ)..(1 / 2), f x ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
    have hcL_le : ∫ x in (-(1 : ℝ) / 2)..(-(1 : ℝ) / 2 + 2 * δ), Real.cos (Real.pi * x) ^ 2 ≤
        2 * δ := by
      have hle := intervalIntegral.integral_mono_on (by linarith : -(1 : ℝ) / 2 ≤ -(1 : ℝ) / 2 + 2 * δ)
        (hcont_c2.intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _)
        (fun x _ => (Real.cos_sq_le_one (Real.pi * x) : Real.cos (Real.pi * x) ^ 2 ≤ 1))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have hcR_le : ∫ x in (1 / 2 - 2 * δ)..(1 / 2), Real.cos (Real.pi * x) ^ 2 ≤ 2 * δ := by
      have hle := intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) / 2 - 2 * δ ≤ 1 / 2)
        (hcont_c2.intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _)
        (fun x _ => (Real.cos_sq_le_one (Real.pi * x) : Real.cos (Real.pi * x) ^ 2 ≤ 1))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    linarith [integral_cos_pi_sq]
  -- Upper bound on `∫ (deriv f)^2`: at most `π^2 / 2 + 4 * δ * Ccol`.
  have hdf2_le : ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), deriv f x ^ 2 ≤
      Real.pi ^ 2 / 2 + 4 * δ * Ccol := by
    rw [integral_Ioo_eq_intervalIntegral]
    have hcont_df2 : Continuous fun x => deriv f x ^ 2 :=
      (hf_cd.continuous_deriv (by simp)).pow 2
    have hcont_s2 : Continuous fun x => Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 :=
      continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
    have hsplit_df : ∫ x in (-(1 : ℝ) / 2)..(1 / 2), deriv f x ^ 2 =
        (∫ x in (-(1 : ℝ) / 2)..(-(1 : ℝ) / 2 + 2 * δ), deriv f x ^ 2) +
        (∫ x in (-(1 : ℝ) / 2 + 2 * δ)..(1 / 2 - 2 * δ), deriv f x ^ 2) +
        (∫ x in (1 / 2 - 2 * δ)..(1 / 2), deriv f x ^ 2) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_df2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 2 * δ))
        (hcont_df2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2 + 2 * δ) (1 / 2 - 2 * δ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_df2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2) (1 / 2 - 2 * δ))
        (hcont_df2.intervalIntegrable (μ := volume) (1 / 2 - 2 * δ) (1 / 2))
      linarith
    have hderiv_f_formula : ∀ x,
        deriv f x = deriv η x * Real.cos (Real.pi * x) -
          Real.pi * η x * Real.sin (Real.pi * x) := fun x => by
      have h1 : HasDerivAt η (deriv η x) x :=
        (hη_cd.differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun t => Real.cos (Real.pi * t)) (-Real.sin (Real.pi * x) * Real.pi) x := by
        have := (hasDerivAt_id x).const_mul Real.pi
        simpa using this.cos
      have h3 := h1.mul h2
      have hf_eq : f = η * fun t => Real.cos (Real.pi * t) := rfl
      rw [hf_eq, h3.deriv]; ring
    have hmid_eq : ∫ x in (-(1 : ℝ) / 2 + 2 * δ)..(1 / 2 - 2 * δ), deriv f x ^ 2 =
        ∫ x in (-(1 : ℝ) / 2 + 2 * δ)..(1 / 2 - 2 * δ),
          Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hloc : f =ᶠ[nhds x] fun t => Real.cos (Real.pi * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        simp [f, hη_one t ⟨ht.1.le, ht.2.le⟩]
      have hder_cos : HasDerivAt (fun t => Real.cos (Real.pi * t))
          (-Real.sin (Real.pi * x) * Real.pi) x := by
        have := (hasDerivAt_id x).const_mul Real.pi
        simpa using this.cos
      rw [(hder_cos.congr_of_eventuallyEq hloc).deriv]
      ring
    have hmid_le : ∫ x in (-(1 : ℝ) / 2 + 2 * δ)..(1 / 2 - 2 * δ),
        Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 ≤ Real.pi ^ 2 / 2 := by
      have hsplit_s : ∫ x in (-(1 : ℝ) / 2)..(1 / 2), Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 =
          (∫ x in (-(1 : ℝ) / 2)..(-(1 : ℝ) / 2 + 2 * δ), Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) +
          (∫ x in (-(1 : ℝ) / 2 + 2 * δ)..(1 / 2 - 2 * δ), Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) +
          (∫ x in (1 / 2 - 2 * δ)..(1 / 2), Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_s2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 2 * δ))
          (hcont_s2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2 + 2 * δ) (1 / 2 - 2 * δ))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hcont_s2.intervalIntegrable (μ := volume) (-(1 : ℝ) / 2) (1 / 2 - 2 * δ))
          (hcont_s2.intervalIntegrable (μ := volume) (1 / 2 - 2 * δ) (1 / 2))
        linarith
      have htot : ∫ x in (-(1 : ℝ) / 2)..(1 / 2), Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 =
          Real.pi ^ 2 / 2 := by
        rw [intervalIntegral.integral_const_mul, integral_sin_pi_sq]; ring
      have h1 : 0 ≤ ∫ x in (-(1 : ℝ) / 2)..(-(1 : ℝ) / 2 + 2 * δ),
          Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
      have h2 : 0 ≤ ∫ x in (1 / 2 - 2 * δ)..(1 / 2),
          Real.pi ^ 2 * Real.sin (Real.pi * x) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
      linarith
    have hcol_pt : ∀ x, -(1 : ℝ) / 2 < x → x < 1 / 2 →
        (x < -(1 : ℝ) / 2 + 2 * δ ∨ 1 / 2 - 2 * δ < x) → deriv f x ^ 2 ≤ Ccol := by
      intro x hx1 hx2 hcol
      have hcos := abs_cos_pi_le_of_collar hx1 hx2 hcol
      have hηd := hderiv_η x
      have hηb := hη_bounds x
      have hsin : |Real.sin (Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
      have habs : |deriv f x| ≤ (4 * M + 1) * Real.pi := by
        rw [hderiv_f_formula x]
        calc
          |deriv η x * Real.cos (Real.pi * x) - Real.pi * η x * Real.sin (Real.pi * x)|
              ≤ |deriv η x * Real.cos (Real.pi * x)| + |Real.pi * η x * Real.sin (Real.pi * x)| :=
                abs_sub _ _
          _ = |deriv η x| * |Real.cos (Real.pi * x)| +
              Real.pi * η x * |Real.sin (Real.pi * x)| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hηb.1]
          _ ≤ (2 * M / δ) * (2 * Real.pi * δ) + Real.pi * 1 * 1 := by
                have h1 : |deriv η x| * |Real.cos (Real.pi * x)| ≤
                    (2 * M / δ) * (2 * Real.pi * δ) :=
                  mul_le_mul hηd hcos (abs_nonneg _) (by positivity)
                have h2 : Real.pi * η x * |Real.sin (Real.pi * x)| ≤ Real.pi * 1 * 1 := by
                  have ha : Real.pi * η x ≤ Real.pi * 1 :=
                    mul_le_mul_of_nonneg_left hηb.2 Real.pi_pos.le
                  exact mul_le_mul ha hsin (abs_nonneg _) (by positivity)
                linarith
          _ = (4 * M + 1) * Real.pi := by field_simp [hδ_pos.ne']; ring
      have hnonneg : 0 ≤ (4 * M + 1) * Real.pi := by positivity
      calc
        deriv f x ^ 2 = |deriv f x| ^ 2 := (sq_abs _).symm
        _ ≤ ((4 * M + 1) * Real.pi) ^ 2 := by nlinarith [abs_nonneg (deriv f x)]
        _ = Ccol := rfl
    have hL_le : ∫ x in (-(1 : ℝ) / 2)..(-(1 : ℝ) / 2 + 2 * δ), deriv f x ^ 2 ≤ 2 * δ * Ccol := by
      have hle : ∫ x in Ioo (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 2 * δ), deriv f x ^ 2 ≤
          ∫ _ in Ioo (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 2 * δ), Ccol := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun x hx =>
          hcol_pt x hx.1 (by linarith [hx.2]) (Or.inl hx.2)
        · exact (hcont_df2.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        · exact (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)] at hle
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have hR_le : ∫ x in (1 / 2 - 2 * δ)..(1 / 2), deriv f x ^ 2 ≤ 2 * δ * Ccol := by
      have hle : ∫ x in Ioo (1 / 2 - 2 * δ) (1 / 2), deriv f x ^ 2 ≤
          ∫ _ in Ioo (1 / 2 - 2 * δ) (1 / 2), Ccol := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun x hx =>
          hcol_pt x (by linarith [hx.1]) hx.2 (Or.inr hx.1)
        · exact (hcont_df2.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        · exact (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)] at hle
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    linarith
  have hf2_pos : 0 < ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f x ^ 2 := by linarith
  have hmul_δ : δ * denom ≤ ε := (le_div_iff₀ hdenom_pos).mp hδ_le_eps
  have hfinal : Real.pi ^ 2 / 2 + 4 * δ * Ccol ≤ (Real.pi ^ 2 + ε) * (1 / 2 - 4 * δ) := by
    have : 4 * δ * (Ccol + Real.pi ^ 2 + ε) ≤ ε / 2 := by
      dsimp [denom] at hmul_δ
      linarith
    linarith
  have hfinal2 : (Real.pi ^ 2 + ε) * (1 / 2 - 4 * δ) ≤
      (Real.pi ^ 2 + ε) * ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f x ^ 2 :=
    mul_le_mul_of_nonneg_left hf2_ge (by positivity)
  exact ⟨f, hf_cd, hf_cs, hf_supp_Ioo, hf2_pos, hdf2_le.trans (hfinal.trans hfinal2)⟩

lemma admissible_nonempty (a B : ℝ) :
    {r | ∃ u : Plane → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
      0 < mass u ∧ r = quadraticForm a B u / mass u}.Nonempty := by
  obtain ⟨f, hf_cd, hf_cs, hf_supp, hf_pos, _⟩ := exists_smooth_trial_1d 1 zero_lt_one
  let u : Plane → ℂ := fun p => ((f p.1 * f p.2 : ℝ) : ℂ)
  have hu_cd : ContDiff ℝ ∞ u :=
    Complex.ofRealCLM.contDiff.comp ((hf_cd.comp contDiff_fst).mul (hf_cd.comp contDiff_snd))
  have hu_supp : tsupport u ⊆ unitSquare := by
    have hsub : tsupport u ⊆ tsupport f ×ˢ tsupport f := by
      apply closure_minimal
      · intro p hp
        rw [Function.mem_support] at hp
        have h1 : f p.1 ≠ 0 := fun h => hp (by simp [u, h])
        have h2 : f p.2 ≠ 0 := fun h => hp (by simp [u, h])
        exact ⟨subset_tsupport f h1, subset_tsupport f h2⟩
      · exact (isClosed_tsupport f).prod (isClosed_tsupport f)
    exact hsub.trans (Set.prod_mono hf_supp hf_supp)
  have hu_cs : HasCompactSupport u := by
    have hsub : tsupport u ⊆ tsupport f ×ˢ tsupport f := by
      apply closure_minimal
      · intro p hp
        rw [Function.mem_support] at hp
        have h1 : f p.1 ≠ 0 := fun h => hp (by simp [u, h])
        have h2 : f p.2 ≠ 0 := fun h => hp (by simp [u, h])
        exact ⟨subset_tsupport f h1, subset_tsupport f h2⟩
      · exact (isClosed_tsupport f).prod (isClosed_tsupport f)
    exact (hf_cs.prod hf_cs).of_isClosed_subset (isClosed_tsupport u) hsub
  have hu_mass : mass u = (∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f x ^ 2) ^ 2 := by
    unfold mass
    have hfn : (fun p : Plane => ‖u p‖ ^ 2) = fun p : Plane => f p.1 ^ 2 * f p.2 ^ 2 := by
      ext p
      dsimp [u]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hfn, unitSquare]
    have hvol : (volume : Measure Plane) = volume.prod volume := rfl
    rw [hvol, MeasureTheory.setIntegral_prod_mul (fun x => f x ^ 2) (fun y => f y ^ 2), sq]
  exact ⟨quadraticForm a B u / mass u, u, hu_cd, hu_cs, hu_supp, by rw [hu_mass]; positivity, rfl⟩

lemma pi_sq_bound_le_lowestEigenvalue (a B : ℝ) :
    Real.pi ^ 2 * (a⁻¹ ^ 2 + a ^ 2) ≤ lowestEigenvalue a B := by
  apply le_csInf (admissible_nonempty a B)
  rintro r ⟨u, hu_cd, hu_cs, hu_supp, hu_mass, rfl⟩
  rw [le_div_iff₀ hu_mass]
  exact quadraticForm_ge_pi_sq a B hu_cd hu_cs hu_supp

lemma lowestEigenvalue_bddBelow (a B : ℝ) :
    BddBelow {r | ∃ u : Plane → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ unitSquare ∧
      0 < mass u ∧ r = quadraticForm a B u / mass u} := by
  refine ⟨Real.pi ^ 2 * (a⁻¹ ^ 2 + a ^ 2), ?_⟩
  rintro r ⟨u, hu_cd, hu_cs, hu_supp, hu_mass, rfl⟩
  rw [le_div_iff₀ hu_mass]
  exact quadraticForm_ge_pi_sq a B hu_cd hu_cs hu_supp

lemma lowestEigenvalue_one_le (B : ℝ) :
    lowestEigenvalue 1 B ≤ 2 * Real.pi ^ 2 + B ^ 2 / 8 := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (lowestEigenvalue 1 B - (2 * Real.pi ^ 2 + B ^ 2 / 8)) / 4
  have hε_def : ε = (lowestEigenvalue 1 B - (2 * Real.pi ^ 2 + B ^ 2 / 8)) / 4 := rfl
  have hε : 0 < ε := by linarith [hε_def]
  obtain ⟨f, hf_cd, hf_cs, hf_supp, hf_pos, hf_ratio⟩ := exists_smooth_trial_1d ε hε
  let u : Plane → ℂ := fun p => ((f p.1 * f p.2 : ℝ) : ℂ)
  have hu_cd : ContDiff ℝ ∞ u :=
    Complex.ofRealCLM.contDiff.comp ((hf_cd.comp contDiff_fst).mul (hf_cd.comp contDiff_snd))
  have hu_sub : tsupport u ⊆ tsupport f ×ˢ tsupport f := by
    apply closure_minimal
    · intro p hp
      rw [Function.mem_support] at hp
      have h1 : f p.1 ≠ 0 := fun h => hp (by simp [u, h])
      have h2 : f p.2 ≠ 0 := fun h => hp (by simp [u, h])
      exact ⟨subset_tsupport f h1, subset_tsupport f h2⟩
    · exact (isClosed_tsupport f).prod (isClosed_tsupport f)
  have hu_cs : HasCompactSupport u :=
    (hf_cs.prod hf_cs).of_isClosed_subset (isClosed_tsupport u) hu_sub
  have hu_supp : tsupport u ⊆ unitSquare :=
    hu_sub.trans (Set.prod_mono hf_supp hf_supp)
  set I0 : ℝ := ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), f x ^ 2
  set I1 : ℝ := ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), deriv f x ^ 2
  set I2 : ℝ := ∫ x in Ioo (-(1 : ℝ) / 2) (1 / 2), x ^ 2 * f x ^ 2
  have hI0_pos : 0 < I0 := hf_pos
  have hu_mass : mass u = I0 ^ 2 := by
    unfold mass
    have hfn : (fun p : Plane => ‖u p‖ ^ 2) = fun p : Plane => f p.1 ^ 2 * f p.2 ^ 2 := by
      ext p; dsimp [u]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hfn, unitSquare]
    have hvol : (volume : Measure Plane) = volume.prod volume := rfl
    rw [hvol, MeasureTheory.setIntegral_prod_mul (fun x => f x ^ 2) (fun y => f y ^ 2), sq]
  have hfd_x : ∀ p : Plane, fderiv ℝ u p (1, 0) = ((deriv f p.1 * f p.2 : ℝ) : ℂ) := fun p => by
    have h1 : HasFDerivAt u (fderiv ℝ u p) p :=
      (hu_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h3 : HasDerivAt (u ∘ fun t : ℝ => (t, p.2)) ((deriv f p.1 * f p.2 : ℝ) : ℂ) p.1 := by
      have hf' : HasDerivAt f (deriv f p.1) p.1 :=
        (hf_cd.differentiable (by simp)).differentiableAt.hasDerivAt
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 (hf'.mul_const (f p.2))
    exact (h1.comp_hasDerivAt p.1 h2).unique h3
  have hfd_y : ∀ p : Plane, fderiv ℝ u p (0, 1) = ((f p.1 * deriv f p.2 : ℝ) : ℂ) := fun p => by
    have h1 : HasFDerivAt u (fderiv ℝ u p) p :=
      (hu_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h3 : HasDerivAt (u ∘ fun t : ℝ => (p.1, t)) ((f p.1 * deriv f p.2 : ℝ) : ℂ) p.2 := by
      have hf' : HasDerivAt f (deriv f p.2) p.2 :=
        (hf_cd.differentiable (by simp)).differentiableAt.hasDerivAt
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.2 (hf'.const_mul (f p.1))
    exact (h1.comp_hasDerivAt p.2 h2).unique h3
  have hmX_sq : ∀ p : Plane,
      ‖magneticX B u p‖ ^ 2 =
        deriv f p.1 ^ 2 * f p.2 ^ 2 + (B ^ 2 / 4) * (f p.1 ^ 2 * (p.2 ^ 2 * f p.2 ^ 2)) := fun p => by
    dsimp [magneticX]
    rw [hfd_x p]
    have hre_im : ((deriv f p.1 * f p.2 : ℝ) : ℂ) +
        Complex.I * ((B * p.2 / 2 : ℝ) : ℂ) * ((f p.1 * f p.2 : ℝ) : ℂ) =
        ((deriv f p.1 * f p.2 : ℝ) : ℂ) +
          Complex.I * (((B * p.2 / 2) * (f p.1 * f p.2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hre_im, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hmY_sq : ∀ p : Plane,
      ‖magneticY B u p‖ ^ 2 =
        f p.1 ^ 2 * deriv f p.2 ^ 2 + (B ^ 2 / 4) * ((p.1 ^ 2 * f p.1 ^ 2) * f p.2 ^ 2) := fun p => by
    dsimp [magneticY]
    rw [hfd_y p]
    have hre_im : ((f p.1 * deriv f p.2 : ℝ) : ℂ) -
        Complex.I * ((B * p.1 / 2 : ℝ) : ℂ) * ((f p.1 * f p.2 : ℝ) : ℂ) =
        ((f p.1 * deriv f p.2 : ℝ) : ℂ) -
          Complex.I * (((B * p.1 / 2) * (f p.1 * f p.2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hre_im, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hqf_eq : quadraticForm 1 B u = 2 * (I1 * I0) + (B ^ 2 / 2) * (I0 * I2) := by
    unfold quadraticForm
    have hvol : (volume : Measure Plane) = volume.prod volume := rfl
    have h1 : IntegrableOn (fun p : Plane => ‖magneticX B u p‖ ^ 2) unitSquare volume :=
      integrableOn_unitSquare_of_continuous
        ((continuous_norm.comp (continuous_magneticX B hu_cd)).pow 2)
    have h2 : IntegrableOn (fun p : Plane => ‖magneticY B u p‖ ^ 2) unitSquare volume :=
      integrableOn_unitSquare_of_continuous
        ((continuous_norm.comp (continuous_magneticY B hu_cd)).pow 2)
    have hsimp : (fun p : Plane => (1 : ℝ)⁻¹ ^ 2 * ‖magneticX B u p‖ ^ 2 +
        (1 : ℝ) ^ 2 * ‖magneticY B u p‖ ^ 2) =
        fun p : Plane => ‖magneticX B u p‖ ^ 2 + ‖magneticY B u p‖ ^ 2 := by
      ext p; ring
    rw [hsimp, integral_add h1 h2]
    have hX_int : ∫ p in unitSquare, ‖magneticX B u p‖ ^ 2 =
        I1 * I0 + (B ^ 2 / 4) * (I0 * I2) := by
      simp_rw [hmX_sq]
      have ha : IntegrableOn (fun p : Plane => deriv f p.1 ^ 2 * f p.2 ^ 2) unitSquare volume :=
        integrableOn_unitSquare_of_continuous
          (((hf_cd.continuous_deriv (by simp)).comp continuous_fst |>.pow 2).mul
            ((hf_cd.continuous.comp continuous_snd).pow 2))
      have hb : IntegrableOn
          (fun p : Plane => (B ^ 2 / 4) * (f p.1 ^ 2 * (p.2 ^ 2 * f p.2 ^ 2)))
          unitSquare volume :=
        integrableOn_unitSquare_of_continuous
          (continuous_const.mul (((hf_cd.continuous.comp continuous_fst).pow 2).mul
            ((continuous_snd.pow 2).mul ((hf_cd.continuous.comp continuous_snd).pow 2))))
      rw [integral_add ha hb, integral_const_mul, unitSquare, hvol,
        MeasureTheory.setIntegral_prod_mul (fun x => deriv f x ^ 2) (fun y => f y ^ 2),
        MeasureTheory.setIntegral_prod_mul (fun x => f x ^ 2) (fun y => y ^ 2 * f y ^ 2)]
    have hY_int : ∫ p in unitSquare, ‖magneticY B u p‖ ^ 2 =
        I0 * I1 + (B ^ 2 / 4) * (I2 * I0) := by
      simp_rw [hmY_sq]
      have ha : IntegrableOn (fun p : Plane => f p.1 ^ 2 * deriv f p.2 ^ 2) unitSquare volume :=
        integrableOn_unitSquare_of_continuous
          (((hf_cd.continuous.comp continuous_fst).pow 2).mul
            ((hf_cd.continuous_deriv (by simp)).comp continuous_snd |>.pow 2))
      have hb : IntegrableOn
          (fun p : Plane => (B ^ 2 / 4) * ((p.1 ^ 2 * f p.1 ^ 2) * f p.2 ^ 2))
          unitSquare volume :=
        integrableOn_unitSquare_of_continuous
          (continuous_const.mul (((continuous_fst.pow 2).mul
            ((hf_cd.continuous.comp continuous_fst).pow 2)).mul
            ((hf_cd.continuous.comp continuous_snd).pow 2)))
      rw [integral_add ha hb, integral_const_mul, unitSquare, hvol,
        MeasureTheory.setIntegral_prod_mul (fun x => f x ^ 2) (fun y => deriv f y ^ 2),
        MeasureTheory.setIntegral_prod_mul (fun x => x ^ 2 * f x ^ 2) (fun y => f y ^ 2)]
    rw [hX_int, hY_int]
    ring
  have hI2_le : I2 ≤ (1 / 4 : ℝ) * I0 := by
    rw [← integral_const_mul]
    have hcont1 : Continuous fun x : ℝ => x ^ 2 * f x ^ 2 :=
      (continuous_id.pow 2).mul (hf_cd.continuous.pow 2)
    have hcont2 : Continuous fun x : ℝ => (1 / 4 : ℝ) * f x ^ 2 :=
      continuous_const.mul (hf_cd.continuous.pow 2)
    refine setIntegral_mono_on
      ((hcont1.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      ((hcont2.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun x hx => ?_
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    exact mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
  have hray_le : quadraticForm 1 B u / mass u ≤ 2 * (Real.pi ^ 2 + ε) + B ^ 2 / 8 := by
    rw [hqf_eq, hu_mass, div_le_iff₀ (sq_pos_of_pos hI0_pos)]
    have h1 : 2 * (I1 * I0) ≤ 2 * ((Real.pi ^ 2 + ε) * I0 * I0) := by
      have := mul_le_mul_of_nonneg_right hf_ratio hI0_pos.le
      linarith
    have h2 : (B ^ 2 / 2) * (I0 * I2) ≤ (B ^ 2 / 2) * (I0 * ((1 / 4 : ℝ) * I0)) := by
      have hB0 : 0 ≤ B ^ 2 / 2 := by positivity
      have := mul_le_mul_of_nonneg_left hI2_le hI0_pos.le
      exact mul_le_mul_of_nonneg_left this hB0
    nlinarith
  have hle_eig : lowestEigenvalue 1 B ≤ quadraticForm 1 B u / mass u :=
    csInf_le (lowestEigenvalue_bddBelow 1 B)
      ⟨u, hu_cd, hu_cs, hu_supp, by rw [hu_mass]; positivity, rfl⟩
  linarith [hε_def]

/-! ## Section 4: Main reduction -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2508_16152.main := by
  intro h1 h2 a B ha
  -- First reduce to `0 ≤ B` using field-reversal symmetry.
  wlog hB0 : 0 ≤ B generalizing B
  · push Not at hB0
    rw [← lowestEigenvalue_neg_B 1 B, ← lowestEigenvalue_neg_B a B]
    exact this (-B) (by linarith)
  -- Next reduce to `1 ≤ a` using aspect-ratio duality.
  wlog ha1 : 1 ≤ a generalizing a
  · push Not at ha1
    rw [← lowestEigenvalue_inv_a a B]
    have hinv_pos : 0 < a⁻¹ := inv_pos.mpr ha
    have hinv_ge : 1 ≤ a⁻¹ := one_le_inv₀ ha |>.mpr ha1.le
    exact this a⁻¹ hinv_pos hinv_ge
  -- Handle the square `a = 1`.
  rcases eq_or_lt_of_le ha1 with rfl | ha_gt
  · exact le_rfl
  -- Handle the far-from-square regime (including `B = 0`).
  by_cases hfar : 2 + B ^ 2 / (8 * Real.pi ^ 2) ≤ a ^ 2 + a⁻¹ ^ 2
  · have hup := lowestEigenvalue_one_le B
    have hlow := pi_sq_bound_le_lowestEigenvalue a B
    have hmid : 2 * Real.pi ^ 2 + B ^ 2 / 8 ≤ Real.pi ^ 2 * (a⁻¹ ^ 2 + a ^ 2) := by
      have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      have hmul := mul_le_mul_of_nonneg_left hfar hpi2.le
      have halg : Real.pi ^ 2 * (2 + B ^ 2 / (8 * Real.pi ^ 2)) =
          2 * Real.pi ^ 2 + B ^ 2 / 8 := by
        field_simp [hpi2.ne']
      linarith
    exact hup.trans (hmid.trans hlow)
  · push Not at hfar
    have hB_pos : 0 < B := by
      rcases eq_or_lt_of_le hB0 with rfl | hpos
      · exfalso
        have hsq : 0 ≤ (a - a⁻¹) ^ 2 := sq_nonneg _
        have h2 : 2 ≤ a ^ 2 + a⁻¹ ^ 2 := by
          have : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
          nlinarith
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero] at hfar
        linarith
      · exact hpos
    by_cases hB1 : B ≤ 1
    · exact h1 a B ha_gt hB_pos hB1 hfar
    · push Not at hB1
      exact h2 a B ha_gt hB1 hfar

end OMA.R_arxiv_2508_16152_R2
