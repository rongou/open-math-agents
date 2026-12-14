import OMAStatements.S_mo_461100

/-!
Proof of continuity of the Leray projection on C^infty(T^3, R^3)
with respect to the Frechet topology induced by C^m supremum seminorms.
-/

namespace Proof461100

open OMA.S_mo_461100 MeasureTheory AddCircle Complex
open scoped ContDiff BigOperators Topology

noncomputable section

private abbrev aC := AddCircle (1 : ℝ)
private abbrev fT := fourier (T := (1 : ℝ))
private abbrev T3 := Torus3
private abbrev TC := T3 → ℂ
private abbrev K3 := Fin 3 → ℤ
private abbrev V3 := Vec3
private abbrev SF := SmoothField

-- Section 1: Measures, Fubini, periodicity, and quotient continuity on T3

def mu1 : Measure (aC) :=
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  AddCircle.haarAddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance : IsProbabilityMeasure mu1 := by
  unfold mu1
  infer_instance

local instance : IsProbabilityMeasure torusMeasure := by
  unfold torusMeasure
  change IsProbabilityMeasure (Measure.pi fun _ : Fin 3 => mu1)
  infer_instance

noncomputable def eTorus :
    T3 ≃ᵐ aC × (aC × aC) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => aC) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => aC)))

private lemma eTorus_symm_apply
    (p : aC × (aC × aC)) :
    eTorus.symm p = ![p.1, p.2.1, p.2.2] := by
  ext i
  fin_cases i <;> rfl

private lemma eTorus_mp :
    MeasurePreserving eTorus torusMeasure (mu1.prod (mu1.prod mu1)) := by
  have h0 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => aC) 0)
      torusMeasure (mu1.prod (Measure.pi fun _ : Fin 2 => mu1)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => mu1) 0
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => aC))
      (Measure.pi fun _ : Fin 2 => mu1) (mu1.prod mu1) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => mu1)
  exact h0.trans ((MeasurePreserving.id mu1).prod h1)

private lemma integrable_of_continuous_torus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : T3 → E} (hF : Continuous F) : Integrable F torusMeasure :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

private lemma integral_torusMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : T3 → E} (hF : Continuous F) :
    ∫ t : T3, F t ∂torusMeasure =
      ∫ t0, ∫ t1, ∫ t2, F ![t0, t1, t2] ∂mu1 ∂mu1 ∂mu1 := by
  have hF_int : Integrable F torusMeasure := integrable_of_continuous_torus hF
  rw [← eTorus_mp.symm.integral_comp']
  have hF' : Integrable (fun p => F (eTorus.symm p)) (mu1.prod (mu1.prod mu1)) :=
    (eTorus_mp.symm.integrable_comp_emb eTorus.symm.measurableEmbedding).2 hF_int
  rw [integral_prod _ hF']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t0 => ?_)
  have hF0_cont : Continuous (fun q : aC × aC =>
      F ![t0, q.1, q.2]) := by
    refine hF.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_snd
  have hF0 : Integrable (fun q : aC × aC =>
      F (eTorus.symm (t0, q))) (mu1.prod mu1) := by
    have hEq : (fun q => F (eTorus.symm (t0, q))) = (fun q => F ![t0, q.1, q.2]) := by
      ext q; rw [eTorus_symm_apply]
    rw [hEq]
    exact hF0_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ q : aC × aC,
    F (eTorus.symm (t0, q)) ∂mu1.prod mu1) = _
  rw [integral_prod _ hF0]
  dsimp only
  simp_rw [eTorus_symm_apply]

def q3 (x : V3) : T3 :=
  fun i => (x i : aC)

private lemma continuous_quot3 : Continuous q3 :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

private lemma continuous_of_comp_quot3 {E : Type*} [TopologicalSpace E] {u : T3 → E}
    (hu : Continuous (u ∘ q3)) : Continuous u := by
  let q1 : ℝ → aC := fun x => (x : aC)
  have hq1 : IsOpenQuotientMap q1 := QuotientAddGroup.isOpenQuotientMap_mk
  have hq3 : IsOpenQuotientMap (fun p : ℝ × ℝ × ℝ => (q1 p.1, q1 p.2.1, q1 p.2.2)) :=
    hq1.prodMap (hq1.prodMap hq1)
  let eT : (aC × aC × aC) ≃ₜ T3 :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun t => (t 0, t 1, t 2)
      left_inv := fun _ => rfl
      right_inv := fun t => by ext i; fin_cases i <;> rfl
      continuous_toFun := continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd
      continuous_invFun :=
        (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2)) }
  have hcomp : Continuous (u ∘ eT) := by
    rw [← hq3.continuous_comp_iff]
    let eR : (ℝ × ℝ × ℝ) → V3 := fun p => ![p.1, p.2.1, p.2.2]
    have heR : Continuous eR := continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
    convert hu.comp heR using 1
    ext p
    simp only [Function.comp_apply, eT, Homeomorph.homeomorph_mk_coe, q1]
    congr 1
    ext i
    fin_cases i <;> rfl
  simpa using hcomp.comp eT.symm.continuous

private lemma quot3_add_int (x : V3) (z : K3) :
    q3 (x + fun i => (z i : ℝ)) = q3 x := by
  ext i
  have hper : Function.Periodic (fun y : ℝ => (y : aC)) 1 :=
    fun y => AddCircle.coe_add_period 1 y
  have h := hper.int_mul (z i) (x i)
  rw [mul_one] at h
  exact h

private lemma exists_quot3_rep (t : T3) : ∃ x : V3, q3 x = t := by
  choose x hx using fun i : Fin 3 => Quotient.exists_rep (t i)
  exact ⟨x, funext hx⟩

private lemma mem_unitCube_sub_floor (x : V3) :
    (x + fun i => -(Int.floor (x i) : ℝ)) ∈ unitCube := by
  intro i _
  have h0 : 0 ≤ x i - (Int.floor (x i) : ℝ) := sub_nonneg.mpr (Int.floor_le (x i))
  have h1 : x i - (Int.floor (x i) : ℝ) ≤ 1 := by
    linarith [Int.lt_floor_add_one (x i)]
  simpa [Pi.add_apply, sub_eq_add_neg] using And.intro h0 h1

private lemma norm_iteratedFDeriv_le_frechetSeminorm
    (f : SF) (r : ℕ) (x : V3) :
    ‖iteratedFDeriv ℝ r (lift f.toFun) x‖ ≤ frechetSeminorm r f := by
  let z : K3 := fun i => -Int.floor (x i)
  let zr : V3 := fun i => (z i : ℝ)
  have hy_mem : x + zr ∈ unitCube := by
    simpa [zr, z, Int.cast_neg] using mem_unitCube_sub_floor x
  have hper : (fun u : V3 => OMA.S_mo_461100.lift f.toFun (u + zr)) =
      OMA.S_mo_461100.lift f.toFun := by
    ext u i
    change f.toFun (q3 (u + fun j => (z j : ℝ))) i = f.toFun (q3 u) i
    rw [quot3_add_int u z]
  have hder : iteratedFDeriv ℝ r (OMA.S_mo_461100.lift f.toFun) (x + zr) =
      iteratedFDeriv ℝ r (OMA.S_mo_461100.lift f.toFun) x := by
    have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := OMA.S_mo_461100.lift f.toFun) r zr x
    change iteratedFDeriv ℝ r (fun u => OMA.S_mo_461100.lift f.toFun (u + zr)) x = _ at h
    rw [hper] at h
    exact h.symm
  rw [← hder]
  have hbdd : BddAbove
      (Set.range fun u : unitCube => ‖iteratedFDeriv ℝ r (lift f.toFun) u.1‖) := by
    have hc : CompactSpace unitCube :=
      isCompact_iff_compactSpace.mp (isCompact_univ_pi fun _ => isCompact_Icc)
    exact (isCompact_range
      ((f.smooth'.continuous_iteratedFDeriv
        (mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).comp continuous_subtype_val).norm).bddAbove
  exact le_ciSup hbdd ⟨x + zr, hy_mem⟩

-- Section 2: Complex scalar lifts, smoothness, and partial derivatives on T3

def lC (u : TC) (x : V3) : ℂ :=
  u (q3 x)

def smC (u : TC) : Prop :=
  ContDiff ℝ ∞ (lC u)

private lemma smC.continuous {u : TC} (hu : smC u) : Continuous u :=
  continuous_of_comp_quot3 (ContDiff.continuous hu)

private lemma smC.add {u v : TC} (hu : smC u) (hv : smC v) :
    smC (u + v) := by
  change ContDiff ℝ ∞ (lC u + lC v)
  exact ContDiff.add hu hv

private lemma smC.sub {u v : TC} (hu : smC u) (hv : smC v) :
    smC (u - v) := by
  change ContDiff ℝ ∞ (lC u - lC v)
  exact ContDiff.sub hu hv

private lemma smC.const_smul {u : TC} (hu : smC u) (c : ℂ) :
    smC (c • u) := by
  change ContDiff ℝ ∞ (fun x => c * lC u x)
  exact contDiff_const.mul hu

private lemma isSmoothC_comp_smoothField (f : SF) (i : Fin 3) :
    smC (fun t => (f t i : ℂ)) := by
  have hcomp : lC (fun t => (f t i : ℂ)) =
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)) ∘ (lift f.toFun) := rfl
  rw [smC, hcomp]
  exact (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)).contDiff.comp f.smooth'

private lemma norm_iteratedFDeriv_comp_smoothField (f : SF) (i : Fin 3) (r : ℕ) (x : V3) :
    ‖iteratedFDeriv ℝ r (lC (fun t => (f t i : ℂ))) x‖ ≤
      ‖iteratedFDeriv ℝ r (lift f.toFun) x‖ := by
  let L : V3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hcomp : lC (fun t => (f t i : ℂ)) = L ∘ lift f.toFun := rfl
  rw [hcomp, L.iteratedFDeriv_comp_left
    (f.smooth'.contDiffAt.of_le (mod_cast (le_top : (r : ℕ∞) ≤ ⊤))) le_rfl]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simpa [L, Complex.norm_real] using norm_le_pi_norm v i
  calc ‖L‖ * ‖iteratedFDeriv ℝ r (lift f.toFun) x‖
      ≤ 1 * ‖iteratedFDeriv ℝ r (lift f.toFun) x‖ := by gcongr
    _ = ‖iteratedFDeriv ℝ r (lift f.toFun) x‖ := one_mul _

def pC (j : Fin 3) (u : TC) (t : T3) : ℂ :=
  deriv (fun s : ℝ => u (Function.update t j (t j + (s : aC)))) 0

private lemma liftC_partialC {u : TC} (hu : smC u) (j : Fin 3) (x : V3) :
    lC (pC j u) x = fderiv ℝ (lC u) x (Pi.single j 1) := by
  have hfun : (fun s : ℝ => u (Function.update (q3 x) j (q3 x j + (s : aC)))) =
      fun s : ℝ => lC u (x + s • Pi.single j 1) := by
    ext s
    simp only [lC]
    congr 1
    ext i
    by_cases hi : i = j
    · subst hi
      simp [q3, Function.update_self]
    · simp [q3, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  change deriv (fun s : ℝ => u (Function.update (q3 x) j (q3 x j + (s : aC)))) 0 = _
  rw [hfun]
  have hdiff : HasFDerivAt (lC u) (fderiv ℝ (lC u) x) (x + (0 : ℝ) • Pi.single j 1) := by
    rw [zero_smul, add_zero]
    exact (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x + s • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ)) |>.const_add x
  exact (hdiff.comp_hasDerivAt 0 hline).deriv

private lemma smC.partialC {u : TC} (hu : smC u) (j : Fin 3) :
    smC (Proof461100.pC j u) := by
  have hEq : lC (Proof461100.pC j u) =
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ) : V3)) ∘ fderiv ℝ (lC u) := by
    ext x
    exact liftC_partialC hu j x
  rw [smC, hEq]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ) : V3)).contDiff.comp
    (ContDiff.fderiv_right (m := ∞) hu (by simp))

private lemma norm_iteratedFDeriv_partialC {u : TC} (hu : smC u)
    (j : Fin 3) (r : ℕ) (x : V3) :
    ‖iteratedFDeriv ℝ r (lC (pC j u)) x‖ ≤
      ‖iteratedFDeriv ℝ (r + 1) (lC u) x‖ := by
  let ev : (V3 →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ) : V3)
  have hEq : lC (pC j u) = ev ∘ fderiv ℝ (lC u) := by
    ext y
    exact liftC_partialC hu j y
  rw [hEq]
  have hfd : ContDiffAt ℝ r (fderiv ℝ (lC u)) x :=
    ((ContDiff.fderiv_right (m := ∞) hu (by simp)).of_le
      (mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).contDiffAt
  rw [ev.iteratedFDeriv_comp_left hfd le_rfl]
  refine (ev.norm_compContinuousMultilinearMap_le _).trans ?_
  have hev : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    have hp : ‖(Pi.single j (1 : ℝ) : V3)‖ ≤ 1 := by simp [Pi.norm_single]
    exact (L.le_opNorm (Pi.single j (1 : ℝ) : V3)).trans (by nlinarith [norm_nonneg L])
  calc ‖ev‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ (lC u)) x‖
      ≤ 1 * ‖iteratedFDeriv ℝ r (fderiv ℝ (lC u)) x‖ := by gcongr
    _ = ‖iteratedFDeriv ℝ (r + 1) (lC u) x‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]

private lemma hasDerivAt_partialC {u : TC} (hu : smC u)
    (t : T3) (j : Fin 3) (s : ℝ) :
    HasDerivAt (fun y : ℝ => u (Function.update t j (y : aC)))
      (pC j u (Function.update t j (s : aC))) s := by
  obtain ⟨x, rfl⟩ := exists_quot3_rep t
  have hfun : (fun y : ℝ => u (Function.update (q3 x) j (y : aC))) =
      fun y : ℝ => lC u (Function.update x j y) := by
    ext y
    simp only [lC]
    congr 1
    ext i
    by_cases hi : i = j <;> simp [q3, hi]
  have hpt : pC j u (Function.update (q3 x) j (s : aC)) =
      lC (pC j u) (Function.update x j s) := by
    simp only [lC]
    congr 1
    ext i
    by_cases hi : i = j <;> simp [q3, hi]
  rw [hfun, hpt, liftC_partialC hu j (Function.update x j s)]
  have hdiff : HasFDerivAt (lC u) (fderiv ℝ (lC u) (Function.update x j s))
      (Function.update x j s) :=
    (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun y : ℝ => Function.update x j y) (Pi.single j 1) s := by
    have hsum : (fun y : ℝ => Function.update x j y) =
        fun y : ℝ => Function.update x j 0 + y • Pi.single j 1 := by
      ext y i
      by_cases hi : i = j <;> simp [hi]
    rw [hsum]
    simpa using (hasDerivAt_id s).smul_const (Pi.single j (1 : ℝ)) |>.const_add (Function.update x j 0)
  exact hdiff.comp_hasDerivAt s hline

-- Section 3: 3D Fourier basis, 3D IBP, Helmholtz operator, and rapid decay

def fourier3 (k : K3) (t : T3) : ℂ :=
  ∏ i : Fin 3, fT (k i) (t i)

private lemma continuous_fourier3 (k : K3) : Continuous (fourier3 k) :=
  continuous_finsetProd Finset.univ fun i _ =>
    (map_continuous (fT (k i))).comp (continuous_apply i)

private lemma norm_fourier3 (k : K3) (t : T3) : ‖fourier3 k t‖ = 1 := by
  simp only [fourier3, norm_prod]
  exact Finset.prod_eq_one fun i _ => by rw [fourier_apply, Circle.norm_coe]

private lemma fourier3_zero (t : T3) : fourier3 0 t = 1 := by
  simp [fourier3]

private lemma fourier_integral_unit (n : ℤ) :
    ∫ s : aC, fT n s ∂mu1 =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · rw [if_neg hn]
    have hcoeff : fourierCoeff (T := (1 : ℝ)) (fT (0 : ℤ)) (-n) =
        ∫ s : aC, fT n s ∂mu1 := by
      simp [fourierCoeff, mu1]
    rw [← hcoeff, fourierCoeff_fourier (T := (1 : ℝ)) 0]
    simp [hn]

private lemma integral_fourier3 (k : K3) :
    ∫ t : T3, fourier3 k t ∂torusMeasure = if k = 0 then 1 else 0 := by
  rw [integral_torusMeasure (continuous_fourier3 k)]
  have hprod : (∫ t0, ∫ t1, ∫ t2, fourier3 k ![t0, t1, t2] ∂mu1 ∂mu1 ∂mu1) =
      (∫ t0, fT (k 0) t0 ∂mu1) *
      (∫ t1, fT (k 1) t1 ∂mu1) *
      (∫ t2, fT (k 2) t2 ∂mu1) := by
    have hfun : ∀ t0 t1 t2 : aC,
        fourier3 k ![t0, t1, t2] =
        fT (k 0) t0 * (fT (k 1) t1 *
        fT (k 2) t2) := by
      intro t0 t1 t2
      simp [fourier3, Fin.prod_univ_three, mul_assoc]
    simp_rw [hfun, integral_const_mul, integral_mul_const]
    ring
  rw [hprod, fourier_integral_unit (k 0), fourier_integral_unit (k 1), fourier_integral_unit (k 2)]
  by_cases hk : k = 0
  · subst hk; simp
  · have hnot : k 0 ≠ 0 ∨ k 1 ≠ 0 ∨ k 2 ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      exact hk (funext fun i => by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])
    rcases hnot with h0 | h1 | h2
    · simp [hk, h0]
    · simp [hk, h1]
    · simp [hk, h2]

def fC (u : TC) (k : K3) : ℂ :=
  ∫ t : T3, fourier3 (-k) t * u t ∂torusMeasure

private lemma fourierCoeff3_zero (u : TC) :
    fC u 0 = ∫ t : T3, u t ∂torusMeasure := by
  simp [fC, neg_zero, fourier3_zero]

private lemma fourierCoeff3_add {u v : TC} (hu : Continuous u) (hv : Continuous v)
    (k : K3) :
    fC (u + v) k = fC u k + fC v k := by
  have h1 : Integrable (fun t => fourier3 (-k) t * u t) torusMeasure :=
    integrable_of_continuous_torus ((continuous_fourier3 (-k)).mul hu)
  have h2 : Integrable (fun t => fourier3 (-k) t * v t) torusMeasure :=
    integrable_of_continuous_torus ((continuous_fourier3 (-k)).mul hv)
  simp only [fC, Pi.add_apply, mul_add]
  exact integral_add h1 h2

private lemma fourierCoeff3_sub {u v : TC} (hu : Continuous u) (hv : Continuous v)
    (k : K3) :
    fC (u - v) k = fC u k - fC v k := by
  have h1 : Integrable (fun t => fourier3 (-k) t * u t) torusMeasure :=
    integrable_of_continuous_torus ((continuous_fourier3 (-k)).mul hu)
  have h2 : Integrable (fun t => fourier3 (-k) t * v t) torusMeasure :=
    integrable_of_continuous_torus ((continuous_fourier3 (-k)).mul hv)
  simp only [fC, Pi.sub_apply, mul_sub]
  exact integral_sub h1 h2

private lemma fourierCoeff3_smul (c : ℂ) (u : TC) (k : K3) :
    fC (c • u) k = c * fC u k := by
  simp only [fC, Pi.smul_apply, smul_eq_mul]
  have h : (fun t => fourier3 (-k) t * (c * u t)) =
      fun t => c * (fourier3 (-k) t * u t) := funext fun _ => by ring
  rw [h, integral_const_mul]

private lemma fourierCoeff_deriv_unit {w w' : aC → ℂ}
    (hw' : Continuous w')
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => w (y : aC))
      (w' (x : aC)) x)
    (n : ℤ) :
    fourierCoeff (T := (1 : ℝ)) w' n =
      (2 * Real.pi * Complex.I * n) * fourierCoeff (T := (1 : ℝ)) w n := by
  have hw'_int : IntervalIntegrable (fun x : ℝ => w' (x : aC)) volume 0 1 :=
    (hw'.comp (AddCircle.continuous_mk' _)).intervalIntegrable 0 1
  have h10 : ((1 : ℝ) : aC) = ((0 : ℝ) : aC) := by
    simp
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul]
    rw [fourierCoeff_eq_intervalIntegral w' 0 0, div_one, one_smul, zero_add]
    simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hw'_int, h10, sub_self]
  · have h := fourierCoeffOn_of_hasDerivAt zero_lt_one hn (fun x _ => hd x) hw'_int
    have heq1 : fourierCoeffOn zero_lt_one (fun y : ℝ => w (y : aC)) n =
        fourierCoeff w n := by
      rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral w n 0]
      simp
    have heq2 : fourierCoeffOn zero_lt_one (fun y : ℝ => w' (y : aC)) n =
        fourierCoeff w' n := by
      rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral w' n 0]
      simp
    rw [heq1, heq2, h10, sub_self, mul_zero, zero_sub] at h
    rw [h]
    have hne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp [hne, hpi, Complex.I_ne_zero]
    simp only [Complex.ofReal_one, Complex.ofReal_zero]
    ring

private lemma fourierCoeff3_swap {u : TC} (_hu : Continuous u) (σ : Equiv.Perm (Fin 3))
    (k : K3) :
    fC u k =
      ∫ t : T3, fourier3 (-(k ∘ σ)) t * u (t ∘ σ.symm) ∂torusMeasure := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => aC) σ
  have hmp : MeasurePreserving E torusMeasure torusMeasure := by
    unfold torusMeasure
    change MeasurePreserving E (Measure.pi fun _ : Fin 3 => mu1) (Measure.pi fun _ : Fin 3 => mu1)
    exact measurePreserving_piCongrLeft (fun _ : Fin 3 => mu1) σ
  have hE : ∀ t : T3, E t = t ∘ σ.symm := fun t => by
    ext i
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => aC) σ) t i = _
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp
  have hfun_eq : (fun t : T3 => fourier3 (-k) (E t) * u (E t)) =
      fun t : T3 => fourier3 (-(k ∘ σ)) t * u (t ∘ σ.symm) := by
    ext t
    rw [hE t]
    congr 1
    simp only [fourier3, Pi.neg_apply]
    refine Fintype.prod_equiv σ.symm _ _ fun i => ?_
    simp [Function.comp_apply]
  rw [fC, ← hmp.integral_comp']
  exact congrArg (fun F : TC => ∫ t : T3, F t ∂torusMeasure) hfun_eq

private lemma fourierCoeff3_partialC {u : TC} (hu : smC u)
    (j : Fin 3) (k : K3) :
    fC (pC j u) k =
      (2 * Real.pi * Complex.I * (k j : ℂ)) * fC u k := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 2 j
  have hσ2 : σ 2 = j := Equiv.swap_apply_left 2 j
  have hσs : σ.symm = σ := Equiv.symm_swap 2 j
  have hu' : smC (pC j u) := hu.partialC j
  rw [fourierCoeff3_swap hu'.continuous σ k, fourierCoeff3_swap hu.continuous σ k]
  have hcont1 : Continuous (fun t : T3 => fourier3 (-(k ∘ σ)) t * pC j u (t ∘ σ.symm)) :=
    (continuous_fourier3 _).mul (hu'.continuous.comp (continuous_pi fun i => continuous_apply _))
  have hcont2 : Continuous (fun t : T3 => fourier3 (-(k ∘ σ)) t * u (t ∘ σ.symm)) :=
    (continuous_fourier3 _).mul (hu.continuous.comp (continuous_pi fun i => continuous_apply _))
  rw [integral_torusMeasure hcont1, integral_torusMeasure hcont2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t0 => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t1 => ?_)
  let base : T3 := fun i => ![t0, t1, 0] (σ.symm i)
  have hupd : ∀ s : aC,
      (![t0, t1, s] : T3) ∘ σ.symm = Function.update base j s := by
    intro s
    ext i
    rw [Function.comp_apply]
    by_cases hi : i = j
    · subst hi
      have hsj : σ.symm (σ 2) = 2 := σ.symm_apply_apply 2
      rw [hσ2] at hsj
      simp [hsj, Function.update_self]
    · have hne2 : σ.symm i ≠ 2 := by
        intro h2
        apply hi
        calc i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
          _ = σ 2 := by rw [h2]
          _ = j := hσ2
      rw [Function.update_of_ne hi]
      change ![t0, t1, s] (σ.symm i) = ![t0, t1, 0] (σ.symm i)
      generalize hidx : σ.symm i = idx
      fin_cases idx
      · rfl
      · rfl
      · exact absurd hidx hne2
  have hfactor : ∀ (F : TC) (t2 : aC),
      fourier3 (-(k ∘ σ)) ![t0, t1, t2] * F (![t0, t1, t2] ∘ σ.symm) =
      (fT (-(k (σ 0))) t0 * fT (-(k (σ 1))) t1) *
        (fT (-k j) t2 * F (Function.update base j t2)) := by
    intro F t2
    rw [hupd t2]
    simp only [fourier3, Pi.neg_apply, Function.comp_apply, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hσ2]
    ring
  simp_rw [hfactor, integral_const_mul]
  have h1d : (∫ s : aC,
      fT (-k j) s * pC j u (Function.update base j s) ∂mu1) =
      (2 * Real.pi * Complex.I * (k j : ℂ)) *
        (∫ s : aC,
          fT (-k j) s * u (Function.update base j s) ∂mu1) := by
    let w : aC → ℂ := fun s => u (Function.update base j s)
    let w' : aC → ℂ := fun s => pC j u (Function.update base j s)
    have hw' : Continuous w' := hu'.continuous.comp (continuous_pi fun i => by
      by_cases hi : i = j
      · subst hi; simp [Function.update_self]; exact continuous_id
      · simp [Function.update_of_ne hi]; exact continuous_const)
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => w (y : aC))
        (w' (x : aC)) x := fun x => hasDerivAt_partialC hu base j x
    simpa [w, w', fourierCoeff, mu1, smul_eq_mul] using fourierCoeff_deriv_unit hw' hd (k j)
  rw [h1d]
  ring

def helmOp (u : TC) : TC :=
  u - (1 / (4 * Real.pi ^ 2 : ℂ)) •
    (pC 0 (pC 0 u) + pC 1 (pC 1 u) + pC 2 (pC 2 u))

private lemma smC.helmOp {u : TC} (hu : smC u) : smC (helmOp u) :=
  hu.sub ((((hu.partialC 0).partialC 0).add ((hu.partialC 1).partialC 1)).add
    ((hu.partialC 2).partialC 2) |>.const_smul _)

private lemma fourierCoeff3_helmOp {u : TC} (hu : smC u) (k : K3) :
    fC (helmOp u) k =
      ((1 + ∑ j : Fin 3, (k j : ℝ) ^ 2 : ℝ) : ℂ) * fC u k := by
  have hu0 : smC (pC 0 (pC 0 u)) := (hu.partialC 0).partialC 0
  have hu1 : smC (pC 1 (pC 1 u)) := (hu.partialC 1).partialC 1
  have hu2 : smC (pC 2 (pC 2 u)) := (hu.partialC 2).partialC 2
  unfold helmOp
  rw [fourierCoeff3_sub hu.continuous
    (((hu0.add hu1).add hu2).const_smul _).continuous,
    fourierCoeff3_smul,
    fourierCoeff3_add (hu0.add hu1).continuous hu2.continuous,
    fourierCoeff3_add hu0.continuous hu1.continuous,
    fourierCoeff3_partialC (hu.partialC 0) 0 k, fourierCoeff3_partialC hu 0 k,
    fourierCoeff3_partialC (hu.partialC 1) 1 k, fourierCoeff3_partialC hu 1 k,
    fourierCoeff3_partialC (hu.partialC 2) 2 k, fourierCoeff3_partialC hu 2 k]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  simp only [Fin.sum_univ_three, ofReal_add, ofReal_one, ofReal_pow, ofReal_intCast]
  calc fC u k -
      1 / (4 * (Real.pi : ℂ) ^ 2) *
        (2 * Real.pi * I * k 0 * (2 * Real.pi * I * k 0 * fC u k) +
         2 * Real.pi * I * k 1 * (2 * Real.pi * I * k 1 * fC u k) +
         2 * Real.pi * I * k 2 * (2 * Real.pi * I * k 2 * fC u k))
      = fC u k -
          (4 * (Real.pi : ℂ) ^ 2) / (4 * (Real.pi : ℂ) ^ 2) *
          (I ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2) * fC u k) := by ring
    _ = (1 + ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2)) * fC u k := by
          rw [div_self (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)), I_sq]; ring

private lemma fourierCoeff3_helmOp_iter {u : TC} (hu : smC u)
    (m : ℕ) (k : K3) :
    fC (helmOp^[m] u) k =
      (((1 + ∑ j : Fin 3, (k j : ℝ) ^ 2 : ℝ) ^ m) : ℂ) * fC u k := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', fourierCoeff3_helmOp _ k, ih hu]
    · simp only [pow_succ']; ring
    · clear ih
      induction m with
      | zero => exact hu
      | succ n ihn => rw [Function.iterate_succ_apply']; exact ihn.helmOp

private lemma helmOp_iter_isSmoothC {u : TC} (hu : smC u) (m : ℕ) :
    smC (helmOp^[m] u) := by
  induction m with
  | zero => exact hu
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.helmOp

private lemma norm_fourierCoeff3_le_sup {u : TC} (hu : smC u)
    (m : ℕ) (k : K3) (C : ℝ) (hC : ∀ t : T3, ‖helmOp^[m] u t‖ ≤ C) :
    ‖fC u k‖ ≤ C / (1 + ∑ j : Fin 3, (k j : ℝ) ^ 2) ^ m := by
  have hpos : 0 < (1 + ∑ j : Fin 3, (k j : ℝ) ^ 2) ^ m :=
    pow_pos (by positivity) m
  have hmul := fourierCoeff3_helmOp_iter hu m k
  have hnorm_lhs : ‖fC (helmOp^[m] u) k‖ ≤ C := by
    rw [fC]
    exact (norm_integral_le_of_norm_le_const (C := C) (Filter.Eventually.of_forall fun t => by
      rw [norm_mul, norm_fourier3, one_mul]
      exact hC t)).trans_eq (by rw [probReal_univ, mul_one])
  rw [hmul, norm_mul, Complex.norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hnorm_lhs
  exact (le_div_iff₀' hpos).mpr hnorm_lhs

-- Section 4: Summability over Z^3, parametric integrals, and 3D Fourier inversion

def kNS (k : K3) : ℝ :=
  ∑ j : Fin 3, (k j : ℝ) ^ 2

def kL (k : K3) : ℝ :=
  ∑ j : Fin 3, |(k j : ℝ)|

private lemma kL1_nonneg (k : K3) : 0 ≤ kL k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma kL1_sq_le (k : K3) : kL k ^ 2 ≤ 3 * (1 + kNS k) := by
  unfold kL kNS
  simp only [Fin.sum_univ_three]
  nlinarith [sq_abs (k 0 : ℝ), sq_abs (k 1 : ℝ), sq_abs (k 2 : ℝ),
    sq_nonneg (|(k 0 : ℝ)| - |(k 1 : ℝ)|),
    sq_nonneg (|(k 0 : ℝ)| - |(k 2 : ℝ)|),
    sq_nonneg (|(k 1 : ℝ)| - |(k 2 : ℝ)|)]

private lemma summable_int_inv_one_add_sq :
    Summable (fun n : ℤ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
    have hp : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simp only [one_div]
      exact Real.summable_nat_pow_inv.mpr one_lt_two
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((summable_nat_add_iff 1).2 hp)
    gcongr
    linarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

private def eZ3 : (K3) ≃ ℤ × ℤ × ℤ where
  toFun k := (k 0, k 1, k 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma summable_inv_cube :
    Summable (fun k : K3 => (1 : ℝ) / (1 + kNS k) ^ 3) := by
  let f : ℤ → ℝ := fun n => (1 : ℝ) / (1 + (n : ℝ) ^ 2)
  have hf_nn : ∀ n, 0 ≤ f n := fun _ => by positivity
  have h1 : Summable f := summable_int_inv_one_add_sq
  have h2 : Summable (fun q : ℤ × ℤ => f q.1 * f q.2) :=
    h1.mul_of_nonneg h1 hf_nn hf_nn
  have h3 : Summable (fun p : ℤ × ℤ × ℤ => f p.1 * (f p.2.1 * f p.2.2)) :=
    h1.mul_of_nonneg h2 hf_nn (fun q => mul_nonneg (hf_nn q.1) (hf_nn q.2))
  have hprod : Summable (fun k : K3 => f (k 0) * (f (k 1) * f (k 2))) :=
    (eZ3.summable_iff (f := fun p : ℤ × ℤ × ℤ => f p.1 * (f p.2.1 * f p.2.2))).mpr h3
  refine Summable.of_nonneg_of_le (fun k =>
    div_nonneg zero_le_one (pow_nonneg (by unfold kNS; positivity) 3)) (fun k => ?_) hprod
  have hk_pos : 0 < 1 + kNS k := by unfold kNS; positivity
  have h0 : 1 + (k 0 : ℝ) ^ 2 ≤ 1 + kNS k := by
    simp only [kNS, Fin.sum_univ_three]; linarith [sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
  have h1' : 1 + (k 1 : ℝ) ^ 2 ≤ 1 + kNS k := by
    simp only [kNS, Fin.sum_univ_three]; linarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 2 : ℝ)]
  have h2' : 1 + (k 2 : ℝ) ^ 2 ≤ 1 + kNS k := by
    simp only [kNS, Fin.sum_univ_three]; linarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
  have hf0 : 1 / (1 + kNS k) ≤ f (k 0) :=
    one_div_le_one_div_of_le (by positivity) h0
  have hf1 : 1 / (1 + kNS k) ≤ f (k 1) :=
    one_div_le_one_div_of_le (by positivity) h1'
  have hf2 : 1 / (1 + kNS k) ≤ f (k 2) :=
    one_div_le_one_div_of_le (by positivity) h2'
  have hnn : 0 ≤ (1 : ℝ) / (1 + kNS k) := div_nonneg zero_le_one hk_pos.le
  calc (1 : ℝ) / (1 + kNS k) ^ 3
      = (1 / (1 + kNS k)) * ((1 / (1 + kNS k)) * (1 / (1 + kNS k))) := by
          rw [one_div, one_div, ← inv_pow]; ring
    _ ≤ f (k 0) * (f (k 1) * f (k 2)) :=
        mul_le_mul hf0 (mul_le_mul hf1 hf2 hnn (hf_nn _)) (mul_nonneg hnn hnn) (hf_nn _)

private lemma kL1_pow_le_mul_normSq (m : ℕ) (k : K3) :
    (2 * Real.pi * kL k) ^ m ≤
      (2 * Real.pi * Real.sqrt 3) ^ m * (1 + kNS k) ^ ((m + 1) / 2) := by
  have hk_nn : 0 ≤ kNS k := by unfold kNS; positivity
  have hsqrt : kL k ≤ Real.sqrt 3 * Real.sqrt (1 + kNS k) := by
    have h := Real.sqrt_le_sqrt (kL1_sq_le k)
    rw [Real.sqrt_sq (kL1_nonneg k), Real.sqrt_mul (by norm_num)] at h
    exact h
  have hpow1 : (2 * Real.pi * kL k) ^ m ≤
      (2 * Real.pi * Real.sqrt 3) ^ m * (Real.sqrt (1 + kNS k)) ^ m := by
    have hle : 2 * Real.pi * kL k ≤ (2 * Real.pi * Real.sqrt 3) * Real.sqrt (1 + kNS k) := by
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      calc 2 * Real.pi * kL k ≤ 2 * Real.pi * (Real.sqrt 3 * Real.sqrt (1 + kNS k)) :=
            mul_le_mul_of_nonneg_left hsqrt hpi
        _ = (2 * Real.pi * Real.sqrt 3) * Real.sqrt (1 + kNS k) := by ring
    calc (2 * Real.pi * kL k) ^ m
        ≤ ((2 * Real.pi * Real.sqrt 3) * Real.sqrt (1 + kNS k)) ^ m :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (kL1_nonneg k)) hle m
      _ = (2 * Real.pi * Real.sqrt 3) ^ m * (Real.sqrt (1 + kNS k)) ^ m := mul_pow _ _ m
  refine hpow1.trans ?_
  gcongr
  have hle_exp : m ≤ 2 * ((m + 1) / 2) := by omega
  have hge1 : 1 ≤ Real.sqrt (1 + kNS k) := by
    have h1le : (1 : ℝ) ≤ 1 + kNS k := by linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + kNS k) := Real.sqrt_le_sqrt h1le
  calc (Real.sqrt (1 + kNS k)) ^ m
      ≤ (Real.sqrt (1 + kNS k)) ^ (2 * ((m + 1) / 2)) := pow_le_pow_right₀ hge1 hle_exp
    _ = ((Real.sqrt (1 + kNS k)) ^ 2) ^ ((m + 1) / 2) := by rw [pow_mul]
    _ = (1 + kNS k) ^ ((m + 1) / 2) := by
          rw [Real.sq_sqrt (by linarith)]

private lemma summable_fourierCoeff3_poly {u : TC} (hu : smC u) (m : ℕ) :
    Summable (fun k : K3 => (2 * Real.pi * kL k) ^ m * ‖fC u k‖) := by
  let M : ℕ := (m + 1) / 2 + 3
  have hcont : Continuous (fun t => ‖helmOp^[M] u t‖) :=
    (helmOp_iter_isSmoothC hu M).continuous.norm
  obtain ⟨t0, -, ht0⟩ := (isCompact_univ : IsCompact (Set.univ : Set T3)).exists_isMaxOn
    ⟨0, Set.mem_univ _⟩ hcont.continuousOn
  let C : ℝ := ‖helmOp^[M] u t0‖
  have hC : ∀ t : T3, ‖helmOp^[M] u t‖ ≤ C := fun t => ht0 (Set.mem_univ t)
  have hbound : ∀ k : K3,
      (2 * Real.pi * kL k) ^ m * ‖fC u k‖ ≤
        ((2 * Real.pi * Real.sqrt 3) ^ m * C) * (1 / (1 + kNS k) ^ 3) := by
    intro k
    have hcoeff := norm_fourierCoeff3_le_sup hu M k C hC
    have hpoly := kL1_pow_le_mul_normSq m k
    have hk_pos : 0 < 1 + kNS k := by unfold kNS; positivity
    have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    calc (2 * Real.pi * kL k) ^ m * ‖fC u k‖
        ≤ ((2 * Real.pi * Real.sqrt 3) ^ m * (1 + kNS k) ^ ((m + 1) / 2)) *
            (C / (1 + kNS k) ^ M) :=
          mul_le_mul hpoly hcoeff (norm_nonneg _)
            (mul_nonneg (by positivity) (pow_nonneg hk_pos.le _))
      _ = ((2 * Real.pi * Real.sqrt 3) ^ m * C) *
            ((1 + kNS k) ^ ((m + 1) / 2) / (1 + kNS k) ^ ((m + 1) / 2 + 3)) := by
          simp only [M]; ring
      _ = ((2 * Real.pi * Real.sqrt 3) ^ m * C) * (1 / (1 + kNS k) ^ 3) := by
          rw [pow_add, div_mul_eq_div_div, div_self (pow_pos hk_pos _).ne']
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (mul_nonneg (by positivity) (kL1_nonneg k)) m) (norm_nonneg _))
    hbound ?_
  exact summable_inv_cube.mul_left _

private lemma continuous_integral_param
    {α β : Type*} [TopologicalSpace α] [CompactSpace α] [Nonempty α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [CompactSpace β] [Nonempty β] [FirstCountableTopology β]
    (μ : Measure α) [IsFiniteMeasure μ]
    {F : β → α → ℂ} (hF : Continuous (fun p : β × α => F p.1 p.2)) :
    Continuous (fun b : β => ∫ a : α, F b a ∂μ) := by
  obtain ⟨p0, -, hp0⟩ := (isCompact_univ : IsCompact (Set.univ : Set (β × α))).exists_isMaxOn
    ⟨(Classical.arbitrary β, Classical.arbitrary α), Set.mem_univ _⟩ hF.norm.continuousOn
  let C : ℝ := ‖F p0.1 p0.2‖
  refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · intro b
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro b
    exact Filter.Eventually.of_forall fun a => hp0 (Set.mem_univ (b, a))
  · exact Filter.Eventually.of_forall fun a =>
      hF.comp (continuous_id.prodMk continuous_const)

private lemma hasDerivAt_integral_param
    {α : Type*} [TopologicalSpace α] [CompactSpace α] [Nonempty α]
    [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {g g' : α × aC → ℂ} (hg : Continuous g) (hg' : Continuous g')
    (hd : ∀ a (x : ℝ), HasDerivAt (fun y : ℝ => g (a, (y : aC)))
      (g' (a, (x : aC))) x) (x₀ : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ a : α, g (a, (y : aC)) ∂μ)
      (∫ a : α, g' (a, (x₀ : aC)) ∂μ) x₀ := by
  obtain ⟨p0, -, hp0⟩ := (isCompact_univ : IsCompact (Set.univ : Set (α × aC))).exists_isMaxOn
    ⟨(Classical.arbitrary α, 0), Set.mem_univ _⟩ hg'.norm.continuousOn
  let C : ℝ := ‖g' p0‖
  let F : ℝ → α → ℂ := fun y a => g (a, (y : aC))
  let F' : ℝ → α → ℂ := fun y a => g' (a, (y : aC))
  have hF_cont : ∀ y, Continuous (F y) := fun y =>
    hg.comp (continuous_id.prodMk continuous_const)
  have hF'_cont : ∀ y, Continuous (F' y) := fun y =>
    hg'.comp (continuous_id.prodMk continuous_const)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Filter.univ_mem : Set.univ ∈ 𝓝 x₀)
    (Filter.Eventually.of_forall fun y => (hF_cont y).aestronglyMeasurable)
    ((hF_cont x₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'_cont x₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a y _ => hp0 (Set.mem_univ (a, (y : aC))))
    (integrable_const C)
    (Filter.Eventually.of_forall fun a y _ => hd a y)).2

private lemma hasSum_fourier1_of_c2
    {w w' w'' : aC → ℂ} (hw : Continuous w) (hw' : Continuous w')
    (hw'' : Continuous w'')
    (hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => w (y : aC))
      (w' (x : aC)) x)
    (hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => w' (y : aC))
      (w'' (x : aC)) x) (t : aC) :
    HasSum (fun n : ℤ => fourierCoeff (T := (1 : ℝ)) w n • fT n t) (w t) := by
  let fw : C(aC, ℂ) := ⟨w, hw⟩
  obtain ⟨s0, -, hs0⟩ := (isCompact_univ : IsCompact (Set.univ : Set (aC))).exists_isMaxOn
    ⟨0, Set.mem_univ _⟩ hw.norm.continuousOn
  obtain ⟨s2, -, hs2⟩ := (isCompact_univ : IsCompact (Set.univ : Set (aC))).exists_isMaxOn
    ⟨0, Set.mem_univ _⟩ hw''.norm.continuousOn
  let C : ℝ := ‖w s0‖ + ‖w'' s2‖ / (4 * Real.pi ^ 2)
  have hsum : Summable (fourierCoeff (T := (1 : ℝ)) fw) := by
    have hb : ∀ n : ℤ, ‖fourierCoeff (T := (1 : ℝ)) fw n‖ ≤
        C * (1 / (1 + (n : ℝ) ^ 2)) := by
      intro n
      have h0 : ‖fourierCoeff (T := (1 : ℝ)) w n‖ ≤ ‖w s0‖ := by
        rw [fourierCoeff]
        exact (norm_integral_le_of_norm_le_const (C := ‖w s0‖)
          (Filter.Eventually.of_forall fun s => by
            rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
            exact hs0 (Set.mem_univ s))).trans_eq (by rw [probReal_univ, mul_one])
      have h2 : ‖fourierCoeff (T := (1 : ℝ)) w'' n‖ ≤ ‖w'' s2‖ := by
        rw [fourierCoeff]
        exact (norm_integral_le_of_norm_le_const (C := ‖w'' s2‖)
          (Filter.Eventually.of_forall fun s => by
            rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
            exact hs2 (Set.mem_univ s))).trans_eq (by rw [probReal_univ, mul_one])
      have h1 := fourierCoeff_deriv_unit hw' hd1 n
      have h2' := fourierCoeff_deriv_unit hw'' hd2 n
      have h21 : fourierCoeff (T := (1 : ℝ)) w'' n =
          ((-(4 * Real.pi ^ 2 * (n : ℝ) ^ 2) : ℝ) : ℂ) * fourierCoeff (T := (1 : ℝ)) w n := by
        rw [h2', h1]
        push_cast; ring_nf; rw [I_sq]; ring
      rw [h21, norm_mul, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg (by positivity)] at h2
      have hcomb : (1 + (n : ℝ) ^ 2) * ‖fourierCoeff (T := (1 : ℝ)) w n‖ ≤ C := by
        have hdiv : (n : ℝ) ^ 2 * ‖fourierCoeff (T := (1 : ℝ)) w n‖ ≤
            ‖w'' s2‖ / (4 * Real.pi ^ 2) := by
          have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
          rw [le_div_iff₀ hpi]
          linarith
        linarith
      have hpos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
      calc ‖fourierCoeff (T := (1 : ℝ)) fw n‖
          ≤ C / (1 + (n : ℝ) ^ 2) := (le_div_iff₀' hpos).mpr hcomb
        _ = C * (1 / (1 + (n : ℝ) ^ 2)) := by ring
    refine .of_norm_bounded (summable_int_inv_one_add_sq.mul_left C) hb
  exact has_pointwise_sum_fourier_series_of_summable hsum t

private lemma hasSum_fourier3_slice0 {u : TC} (hu : smC u) (t : T3) :
    u t = ∑' k0 : ℤ,
      (∫ s0 : aC, fT (-k0) s0 * u ![s0, t 1, t 2] ∂mu1) *
        fT k0 (t 0) := by
  let u0 := pC 0 u
  let u00 := pC 0 u0
  have hu0 : smC u0 := hu.partialC 0
  have hu00 : smC u00 := hu0.partialC 0
  have hcont_sl : ∀ (v : TC), Continuous v → ∀ (a b : aC),
      Continuous (fun s => v ![s, a, b]) := fun v hv a b =>
    hv.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const; exact continuous_const])
  have hs := hasSum_fourier1_of_c2
    (hcont_sl u hu.continuous (t 1) (t 2))
    (hcont_sl u0 hu0.continuous (t 1) (t 2))
    (hcont_sl u00 hu00.continuous (t 1) (t 2))
    (fun x => by
      have h := hasDerivAt_partialC hu ![0, t 1, t 2] 0 x
      have heq1 : (fun y : ℝ => u (Function.update ![0, t 1, t 2] 0 (y : aC))) =
          fun y : ℝ => u ![(y : aC), t 1, t 2] := by
        ext y; congr 1; ext i; fin_cases i <;> rfl
      have heq2 : Function.update ![0, t 1, t 2] 0 (x : aC) =
          ![(x : aC), t 1, t 2] := by
        ext i; fin_cases i <;> rfl
      rwa [heq1, heq2] at h)
    (fun x => by
      have h := hasDerivAt_partialC hu0 ![0, t 1, t 2] 0 x
      have heq1 : (fun y : ℝ => u0 (Function.update ![0, t 1, t 2] 0 (y : aC))) =
          fun y : ℝ => u0 ![(y : aC), t 1, t 2] := by
        ext y; congr 1; ext i; fin_cases i <;> rfl
      have heq2 : Function.update ![0, t 1, t 2] 0 (x : aC) =
          ![(x : aC), t 1, t 2] := by
        ext i; fin_cases i <;> rfl
      rwa [heq1, heq2] at h) (t 0)
  have htu : u ![t 0, t 1, t 2] = u t := by
    congr 1; ext i; fin_cases i <;> rfl
  rw [← htu]
  simpa [fourierCoeff, mu1, smul_eq_mul] using hs.tsum_eq.symm

private lemma hasSum_fourier3_slice1 {u : TC} (hu : smC u)
    (t : T3) (k0 : ℤ) :
    (∫ s0 : aC, fT (-k0) s0 * u ![s0, t 1, t 2] ∂mu1) =
      ∑' k1 : ℤ, (∫ p : aC × aC,
        (fT (-k0) p.1 * fT (-k1) p.2) *
          u ![p.1, p.2, t 2] ∂(mu1.prod mu1)) *
        fT k1 (t 1) := by
  let u1 := pC 1 u
  let u11 := pC 1 u1
  have hu1 : smC u1 := hu.partialC 1
  have hu11 : smC u11 := hu1.partialC 1
  let g1 : aC → ℂ := fun s1 =>
    ∫ s0, fT (-k0) s0 * u ![s0, s1, t 2] ∂mu1
  let g1' : aC → ℂ := fun s1 =>
    ∫ s0, fT (-k0) s0 * u1 ![s0, s1, t 2] ∂mu1
  let g1'' : aC → ℂ := fun s1 =>
    ∫ s0, fT (-k0) s0 * u11 ![s0, s1, t 2] ∂mu1
  have hcont_g : ∀ (v : TC), Continuous v →
      Continuous (fun p : aC × aC =>
        fT (-k0) p.2 * v ![p.2, p.1, t 2]) := fun v hv =>
    ((map_continuous (fT (-k0))).comp continuous_snd).mul
      (hv.comp (continuous_pi fun i => by fin_cases i <;> [exact continuous_snd; exact continuous_fst; exact continuous_const]))
  have hg1c : Continuous g1 := continuous_integral_param mu1 (hcont_g u hu.continuous)
  have hg1'c : Continuous g1' := continuous_integral_param mu1 (hcont_g u1 hu1.continuous)
  have hg1''c : Continuous g1'' := continuous_integral_param mu1 (hcont_g u11 hu11.continuous)
  have hd_g1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g1 (y : aC))
      (g1' (x : aC)) x := fun x =>
    hasDerivAt_integral_param mu1
      ((hcont_g u hu.continuous).comp continuous_swap)
      ((hcont_g u1 hu1.continuous).comp continuous_swap)
      (fun s0 y => by
        have h := hasDerivAt_partialC hu ![s0, 0, t 2] 1 y
        have heq1 : (fun r : ℝ => u (Function.update ![s0, 0, t 2] 1 (r : aC))) =
            fun r : ℝ => u ![s0, (r : aC), t 2] := by
          ext r; congr 1; ext i; fin_cases i <;> rfl
        have heq2 : Function.update ![s0, 0, t 2] 1 (y : aC) =
            ![s0, (y : aC), t 2] := by
          ext i; fin_cases i <;> rfl
        rw [heq1, heq2] at h
        exact (h.const_mul (fT (-k0) s0))) x
  have hd_g1' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g1' (y : aC))
      (g1'' (x : aC)) x := fun x =>
    hasDerivAt_integral_param mu1
      ((hcont_g u1 hu1.continuous).comp continuous_swap)
      ((hcont_g u11 hu11.continuous).comp continuous_swap)
      (fun s0 y => by
        have h := hasDerivAt_partialC hu1 ![s0, 0, t 2] 1 y
        have heq1 : (fun r : ℝ => u1 (Function.update ![s0, 0, t 2] 1 (r : aC))) =
            fun r : ℝ => u1 ![s0, (r : aC), t 2] := by
          ext r; congr 1; ext i; fin_cases i <;> rfl
        have heq2 : Function.update ![s0, 0, t 2] 1 (y : aC) =
            ![s0, (y : aC), t 2] := by
          ext i; fin_cases i <;> rfl
        rw [heq1, heq2] at h
        exact (h.const_mul (fT (-k0) s0))) x
  have hstep2 : g1 (t 1) =
      ∑' k1 : ℤ, fourierCoeff (T := (1 : ℝ)) g1 k1 * fT k1 (t 1) := by
    simpa [smul_eq_mul] using (hasSum_fourier1_of_c2 hg1c hg1'c hg1''c hd_g1 hd_g1' (t 1)).tsum_eq.symm
  change g1 (t 1) = _
  rw [hstep2]
  refine tsum_congr fun k1 => ?_
  congr 1
  have hcont0 : Continuous (fun q : aC × aC =>
      (fT (-k0) q.1 * fT (-k1) q.2) *
      u ![q.1, q.2, t 2]) :=
    (((map_continuous (fT (-k0))).comp continuous_fst).mul
      ((map_continuous (fT (-k1))).comp continuous_snd)).mul
      (hu.continuous.comp (continuous_pi fun i => by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd; exact continuous_const]))
  simp only [fourierCoeff, smul_eq_mul]
  change (∫ s1 : aC, fT (-k1) s1 *
    ∫ s0 : aC, fT (-k0) s0 * u ![s0, s1, t 2] ∂mu1 ∂mu1) = _
  have hLHS : (∫ s1 : aC, fT (-k1) s1 *
      ∫ s0 : aC, fT (-k0) s0 * u ![s0, s1, t 2] ∂mu1 ∂mu1) =
      ∫ s1 : aC, ∫ s0 : aC,
        (fT (-k0) s0 * fT (-k1) s1) *
          u ![s0, s1, t 2] ∂mu1 ∂mu1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s1 => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s0 => ?_)
    ring
  rw [hLHS]
  exact (integral_prod_symm (fun q : aC × aC =>
    (fT (-k0) q.1 * fT (-k1) q.2) * u ![q.1, q.2, t 2])
    (hcont0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm

private lemma hasSum_fourier3_slice2 {u : TC} (hu : smC u)
    (t : T3) (k0 k1 : ℤ) :
    (∫ p : aC × aC,
      (fT (-k0) p.1 * fT (-k1) p.2) *
        u ![p.1, p.2, t 2] ∂(mu1.prod mu1)) =
      ∑' k2 : ℤ, fC u ![k0, k1, k2] * fT k2 (t 2) := by
  let u2 := pC 2 u
  let u22 := pC 2 u2
  have hu2 : smC u2 := hu.partialC 2
  have hu22 : smC u22 := hu2.partialC 2
  let g2 : aC → ℂ := fun s2 =>
    ∫ p : aC × aC,
      (fT (-k0) p.1 * fT (-k1) p.2) *
      u ![p.1, p.2, s2] ∂(mu1.prod mu1)
  let g2' : aC → ℂ := fun s2 =>
    ∫ p : aC × aC,
      (fT (-k0) p.1 * fT (-k1) p.2) *
      u2 ![p.1, p.2, s2] ∂(mu1.prod mu1)
  let g2'' : aC → ℂ := fun s2 =>
    ∫ p : aC × aC,
      (fT (-k0) p.1 * fT (-k1) p.2) *
      u22 ![p.1, p.2, s2] ∂(mu1.prod mu1)
  have hcont_p : ∀ (v : TC), Continuous v →
      Continuous (fun q : aC × (aC × aC) =>
        (fT (-k0) q.2.1 * fT (-k1) q.2.2) *
        v ![q.2.1, q.2.2, q.1]) := fun v hv =>
    (((map_continuous (fT (-k0))).comp (continuous_fst.comp continuous_snd)).mul
      ((map_continuous (fT (-k1))).comp (continuous_snd.comp continuous_snd))).mul
      (hv.comp (continuous_pi fun i => by
        fin_cases i <;> [exact continuous_fst.comp continuous_snd; exact continuous_snd.comp continuous_snd; exact continuous_fst]))
  have hg2c : Continuous g2 := continuous_integral_param (mu1.prod mu1) (hcont_p u hu.continuous)
  have hg2'c : Continuous g2' := continuous_integral_param (mu1.prod mu1) (hcont_p u2 hu2.continuous)
  have hg2''c : Continuous g2'' := continuous_integral_param (mu1.prod mu1) (hcont_p u22 hu22.continuous)
  have hd_g2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g2 (y : aC))
      (g2' (x : aC)) x := fun x =>
    hasDerivAt_integral_param (mu1.prod mu1)
      ((hcont_p u hu.continuous).comp continuous_swap)
      ((hcont_p u2 hu2.continuous).comp continuous_swap)
      (fun p y => by
        have h := hasDerivAt_partialC hu ![p.1, p.2, 0] 2 y
        have heq1 : (fun r : ℝ => u (Function.update ![p.1, p.2, 0] 2 (r : aC))) =
            fun r : ℝ => u ![p.1, p.2, (r : aC)] := by
          ext r; congr 1; ext i; fin_cases i <;> rfl
        have heq2 : Function.update ![p.1, p.2, 0] 2 (y : aC) =
            ![p.1, p.2, (y : aC)] := by
          ext i; fin_cases i <;> rfl
        rw [heq1, heq2] at h
        change HasDerivAt (fun r : ℝ =>
          (fT (-k0) p.1 * fT (-k1) p.2) *
            u ![p.1, p.2, (r : aC)])
          ((fT (-k0) p.1 * fT (-k1) p.2) *
            u2 ![p.1, p.2, (y : aC)]) y
        exact h.const_mul _) x
  have hd_g2' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g2' (y : aC))
      (g2'' (x : aC)) x := fun x =>
    hasDerivAt_integral_param (mu1.prod mu1)
      ((hcont_p u2 hu2.continuous).comp continuous_swap)
      ((hcont_p u22 hu22.continuous).comp continuous_swap)
      (fun p y => by
        have h := hasDerivAt_partialC hu2 ![p.1, p.2, 0] 2 y
        have heq1 : (fun r : ℝ => u2 (Function.update ![p.1, p.2, 0] 2 (r : aC))) =
            fun r : ℝ => u2 ![p.1, p.2, (r : aC)] := by
          ext r; congr 1; ext i; fin_cases i <;> rfl
        have heq2 : Function.update ![p.1, p.2, 0] 2 (y : aC) =
            ![p.1, p.2, (y : aC)] := by
          ext i; fin_cases i <;> rfl
        rw [heq1, heq2] at h
        change HasDerivAt (fun r : ℝ =>
          (fT (-k0) p.1 * fT (-k1) p.2) *
            u2 ![p.1, p.2, (r : aC)])
          ((fT (-k0) p.1 * fT (-k1) p.2) *
            u22 ![p.1, p.2, (y : aC)]) y
        exact h.const_mul _) x
  have hstep3 : g2 (t 2) =
      ∑' k2 : ℤ, fourierCoeff (T := (1 : ℝ)) g2 k2 * fT k2 (t 2) := by
    simpa [smul_eq_mul] using (hasSum_fourier1_of_c2 hg2c hg2'c hg2''c hd_g2 hd_g2' (t 2)).tsum_eq.symm
  change g2 (t 2) = _
  rw [hstep3]
  refine tsum_congr fun k2 => ?_
  congr 1
  have hcont_tot : Continuous (fun q : T3 => fourier3 (-![k0, k1, k2]) q * u q) :=
    (continuous_fourier3 _).mul hu.continuous
  rw [fC, integral_torusMeasure hcont_tot]
  simp only [fourierCoeff, g2, smul_eq_mul]
  change (∫ t2 : aC, fT (-k2) t2 *
    (∫ p : aC × aC,
      (fT (-k0) p.1 * fT (-k1) p.2) *
      u ![p.1, p.2, t2] ∂(mu1.prod mu1)) ∂mu1) = _
  have htot_cont : Continuous (fun q : (aC × aC) × aC =>
      fourier3 (-![k0, k1, k2]) ![q.1.1, q.1.2, q.2] * u ![q.1.1, q.1.2, q.2]) :=
    hcont_tot.comp (continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst; exact continuous_snd])
  have hint : Integrable (fun q : (aC × aC) × aC =>
      fourier3 (-![k0, k1, k2]) ![q.1.1, q.1.2, q.2] * u ![q.1.1, q.1.2, q.2])
      ((mu1.prod mu1).prod mu1) :=
    htot_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLHS : (∫ t2, fT (-k2) t2 *
      (∫ p : aC × aC,
        (fT (-k0) p.1 * fT (-k1) p.2) *
        u ![p.1, p.2, t2] ∂(mu1.prod mu1)) ∂mu1) =
      ∫ t2, ∫ p : aC × aC,
        fourier3 (-![k0, k1, k2]) ![p.1, p.2, t2] * u ![p.1, p.2, t2] ∂(mu1.prod mu1) ∂mu1 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t2 => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [fourier3, Pi.neg_apply, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hLHS, ← integral_prod_symm _ hint]
  have hH_cont : Continuous (fun p : aC × aC =>
      ∫ t2 : aC, fourier3 (-![k0, k1, k2]) ![p.1, p.2, t2] * u ![p.1, p.2, t2] ∂mu1) :=
    continuous_integral_param mu1 (hcont_tot.comp (continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst;
        exact continuous_snd.comp continuous_fst; exact continuous_snd]))
  have hint_H : Integrable (fun p : aC × aC =>
      ∫ t2 : aC, fourier3 (-![k0, k1, k2]) ![p.1, p.2, t2] * u ![p.1, p.2, t2] ∂mu1)
      (mu1.prod mu1) :=
    hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint, integral_prod _ hint_H]

private lemma tsum_fin3_eq (F : (K3) → ℂ) (hsum : Summable F) :
    (∑' k : K3, F k) = ∑' k0 : ℤ, ∑' k1 : ℤ, ∑' k2 : ℤ, F ![k0, k1, k2] := by
  have hsum_prod : Summable (fun p : ℤ × ℤ × ℤ => F (eZ3.symm p)) :=
    (eZ3.symm.summable_iff (f := F)).mpr hsum
  have hk0_prod : ∀ k0 : ℤ, Summable (fun c : ℤ × ℤ => F (eZ3.symm (k0, c))) := fun k0 =>
    hsum_prod.comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  have hk01 : ∀ k0 k1 : ℤ, Summable (fun k2 : ℤ => F (eZ3.symm (k0, k1, k2))) := fun k0 k1 =>
    (hk0_prod k0).comp_injective (fun _ _ h => (Prod.mk.inj h).2)
  have ht1 : (∑' p : ℤ × ℤ × ℤ, F (eZ3.symm p)) =
      ∑' k0 : ℤ, ∑' c : ℤ × ℤ, F (eZ3.symm (k0, c)) :=
    hsum_prod.tsum_prod' hk0_prod
  have ht2 : ∀ k0 : ℤ, (∑' c : ℤ × ℤ, F (eZ3.symm (k0, c))) =
      ∑' k1 : ℤ, ∑' k2 : ℤ, F (eZ3.symm (k0, k1, k2)) := fun k0 =>
    (hk0_prod k0).tsum_prod' (hk01 k0)
  rw [← eZ3.symm.tsum_eq F, ht1]
  refine tsum_congr fun k0 => ?_
  rw [ht2 k0]
  rfl

private lemma hasSum_fourier3 {u : TC} (hu : smC u) (t : T3) :
    HasSum (fun k : K3 => fC u k * fourier3 k t) (u t) := by
  have hsum : Summable (fun k : K3 => fC u k * fourier3 k t) := by
    refine .of_norm_bounded (summable_fourierCoeff3_poly hu 0) fun k => ?_
    simp only [pow_zero, one_mul, norm_mul, norm_fourier3, mul_one, le_rfl]
  refine (hsum.hasSum_iff).mpr ?_
  rw [tsum_fin3_eq _ hsum, hasSum_fourier3_slice0 hu t]
  refine tsum_congr fun k0 => ?_
  rw [hasSum_fourier3_slice1 hu t k0, ← tsum_mul_right]
  refine tsum_congr fun k1 => ?_
  rw [hasSum_fourier3_slice2 hu t k0 k1, ← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun k2 => ?_
  simp only [fourier3, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

-- Section 5: Fourier series smoothness, termwise derivatives, and uniform C^m bounds

def phase (k : K3) : V3 →L[ℝ] ℂ :=
  (2 * Real.pi * Complex.I) • ∑ i : Fin 3,
    (k i : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

private lemma phase_apply (k : K3) (x : V3) :
    phase k x = 2 * Real.pi * Complex.I * ∑ i : Fin 3, (k i : ℂ) * (x i : ℂ) := by
  simp [phase, Finset.mul_sum]

private lemma phase_single (k : K3) (j : Fin 3) :
    phase k (Pi.single j 1) = 2 * Real.pi * Complex.I * (k j : ℂ) := by
  rw [phase_apply]
  have h : (∑ i : Fin 3, (k i : ℂ) * (((Pi.single j (1 : ℝ) : V3) i : ℝ) : ℂ)) = (k j : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [h]

private lemma liftC_fourier3 (k : K3) (x : V3) :
    lC (fourier3 k) x = Complex.exp (phase k x) := by
  simp only [lC, fourier3, q3, fourier_coe_apply, ofReal_one, div_one,
    phase_apply, ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma norm_phase_le (k : K3) :
    ‖phase k‖ ≤ 2 * Real.pi * kL k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (kL1_nonneg k)) fun x => ?_
  rw [phase_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hsum : ‖∑ i : Fin 3, (k i : ℂ) * (x i : ℂ)‖ ≤ kL k * ‖x‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin 3, ‖(k i : ℂ) * (x i : ℂ)‖
        = ∑ i : Fin 3, |(k i : ℝ)| * ‖x i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin 3, |(k i : ℝ)| * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
      _ = kL k * ‖x‖ := by rw [← Finset.sum_mul, kL]
  calc 2 * Real.pi * ‖∑ i : Fin 3, (k i : ℂ) * (x i : ℂ)‖
      ≤ 2 * Real.pi * (kL k * ‖x‖) := by gcongr
    _ = 2 * Real.pi * kL k * ‖x‖ := by ring

def mulCexpM (v : ℂ) (L : V3 →L[ℝ] ℂ) (m : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m => V3) ℂ :=
  (v • ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ).compContinuousLinearMap (fun _ => L)

@[simp]
private lemma mulCexpM_apply (v : ℂ) (L : V3 →L[ℝ] ℂ) (m : ℕ) (vs : Fin m → V3) :
    mulCexpM v L m vs = v * ∏ j : Fin m, L (vs j) := by
  simp [mulCexpM, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

private lemma iteratedFDeriv_mul_cexp (v : ℂ) (L : V3 →L[ℝ] ℂ) (m : ℕ) (x : V3) :
    iteratedFDeriv ℝ m (fun y => v * Complex.exp (L y)) x =
      Complex.exp (L x) • mulCexpM v L m := by
  induction m generalizing x with
  | zero =>
    ext vs
    simp [mul_comm]
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hfun : (iteratedFDeriv ℝ m fun y => v * Complex.exp (L y)) =
        fun y => Complex.exp (L y) • mulCexpM v L m := funext ih
    rw [hfun]
    have hL : HasFDerivAt (fun y => Complex.exp (L y)) ((Complex.exp (L x)) • L) x :=
      L.hasFDerivAt.cexp
    have hsm := hL.smul_const (mulCexpM v L m)
    rw [hsm.fderiv]
    ext vs
    simp only [smul_apply, smul_eq_mul, continuousMultilinearCurryLeftEquiv_symm_apply,
      ContinuousLinearMap.smulRight_apply, mulCexpM_apply, Fin.tail]
    rw [Fin.prod_univ_succ]
    ring

private lemma norm_iteratedFDeriv_mul_fourier3 (v : ℂ) (k : K3) (m : ℕ) (x : V3) :
    ‖iteratedFDeriv ℝ m (fun y => v * lC (fourier3 k) y) x‖ ≤
      ‖v‖ * (2 * Real.pi * kL k) ^ m := by
  have hfun : (fun y => v * lC (fourier3 k) y) = fun y => v * Complex.exp (phase k y) := by
    ext y; rw [liftC_fourier3]
  rw [hfun, iteratedFDeriv_mul_cexp]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (norm_nonneg v) (pow_nonneg (mul_nonneg (by positivity) (kL1_nonneg k)) m))
    fun vs => ?_
  have hnorm_exp : ‖Complex.exp (phase k x)‖ = 1 := by
    rw [← liftC_fourier3, lC]
    exact norm_fourier3 k (q3 x)
  simp only [smul_apply, smul_eq_mul, mulCexpM_apply, norm_mul, norm_prod, hnorm_exp, one_mul]
  have hprod : (∏ j : Fin m, ‖phase k (vs j)‖) ≤ (2 * Real.pi * kL k) ^ m * ∏ j : Fin m, ‖vs j‖ := by
    calc (∏ j : Fin m, ‖phase k (vs j)‖)
        ≤ ∏ j : Fin m, (2 * Real.pi * kL k) * ‖vs j‖ :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun j _ => ((phase k).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (norm_phase_le k) (norm_nonneg _)))
      _ = (2 * Real.pi * kL k) ^ m * ∏ j : Fin m, ‖vs j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖v‖ * ∏ j : Fin m, ‖phase k (vs j)‖
      ≤ ‖v‖ * ((2 * Real.pi * kL k) ^ m * ∏ j : Fin m, ‖vs j‖) := by gcongr
    _ = ‖v‖ * (2 * Real.pi * kL k) ^ m * ∏ j : Fin m, ‖vs j‖ := by ring

def fourierSeries (c : (K3) → ℂ) (t : T3) : ℂ :=
  ∑' k : K3, c k * fourier3 k t

private lemma isSmoothC_fourierSeries (c : (K3) → ℂ)
    (hc : ∀ m : ℕ, Summable (fun k : K3 => ‖c k‖ * (2 * Real.pi * kL k) ^ m)) :
    smC (fourierSeries c) := by
  have hterm_sm : ∀ k : K3,
      ContDiff ℝ ∞ (fun y => c k * lC (fourier3 k) y) := fun k => by
    have hEq : (fun y => c k * lC (fourier3 k) y) = fun y => c k * Complex.exp (phase k y) :=
      funext fun y => by rw [liftC_fourier3]
    rw [hEq]
    exact contDiff_const.mul (Complex.contDiff_exp.comp (phase k).contDiff)
  have hsum := contDiff_tsum (v := fun m k => ‖c k‖ * (2 * Real.pi * kL k) ^ m)
    hterm_sm (fun m _ => hc m) (fun m k x _ => norm_iteratedFDeriv_mul_fourier3 (c k) k m x)
  exact hsum

private lemma hasFDerivAt_fourierSeries (c : (K3) → ℂ)
    (hc : ∀ m : ℕ, Summable (fun k : K3 => ‖c k‖ * (2 * Real.pi * kL k) ^ m))
    (x : V3) :
    HasFDerivAt (lC (fourierSeries c))
      (∑' k : K3, (c k * lC (fourier3 k) x) • phase k) x := by
  let F : (K3) → V3 → ℂ := fun k y => c k * lC (fourier3 k) y
  let F' : (K3) → V3 → (V3 →L[ℝ] ℂ) := fun k y => (c k * lC (fourier3 k) y) • phase k
  have hd : ∀ k y, HasFDerivAt (F k) (F' k y) y := fun k y => by
    have hEq : F k = fun z => c k * Complex.exp (phase k z) := funext fun z => by
      simp [F, liftC_fourier3]
    rw [hEq]
    have h1 : HasFDerivAt (fun z => Complex.exp (phase k z))
        (Complex.exp (phase k y) • phase k) y :=
      (phase k).hasFDerivAt.cexp
    simpa [F', liftC_fourier3, smul_smul] using h1.const_mul (c k)
  have hb : ∀ k y, ‖F' k y‖ ≤ ‖c k‖ * (2 * Real.pi * kL k) ^ 1 := fun k y => by
    simp only [F', pow_one, norm_smul, norm_mul, lC, norm_fourier3, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_phase_le k) (norm_nonneg _)
  have hf0 : Summable (fun k => F k 0) := by
    refine .of_norm_bounded (hc 0) fun k => ?_
    simp [F, lC, norm_fourier3]
  exact hasFDerivAt_tsum (hc 1) hd hb hf0 x

private lemma partialDeriv_re_fourierSeries (c : (K3) → ℂ)
    (hc : ∀ m : ℕ, Summable (fun k : K3 => ‖c k‖ * (2 * Real.pi * kL k) ^ m))
    (j : Fin 3) (x : V3) :
    partialDeriv j (fun y => (lC (fourierSeries c) y).re) x =
      (∑' k : K3, c k * (2 * Real.pi * Complex.I * (k j : ℂ)) * lC (fourier3 k) x).re := by
  have hd := Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_fourierSeries c hc x)
  have hcomp : (fun y => (lC (fourierSeries c) y).re) = Complex.reCLM ∘ lC (fourierSeries c) := rfl
  rw [partialDeriv, hcomp, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  have hsum_op : Summable (fun k : K3 => (c k * lC (fourier3 k) x) • phase k) := by
    refine .of_norm_bounded (hc 1) fun k => ?_
    simp only [pow_one, norm_smul, norm_mul, lC, norm_fourier3, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_phase_le k) (norm_nonneg _)
  let ev : (V3 →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single j (1 : ℝ))
  have happly : (∑' k : K3, (c k * lC (fourier3 k) x) • phase k) (Pi.single j 1) =
      ∑' k : K3, ((c k * lC (fourier3 k) x) • phase k) (Pi.single j 1) :=
    ev.map_tsum hsum_op
  rw [happly]
  congr 1
  refine tsum_congr fun k => ?_
  simp only [smul_apply, smul_eq_mul, phase_single]
  ring

private lemma norm_iteratedFDeriv_re_fourierSeries (c : (K3) → ℂ)
    (hc : ∀ m : ℕ, Summable (fun k : K3 => ‖c k‖ * (2 * Real.pi * kL k) ^ m))
    (m : ℕ) (x : V3) :
    ‖iteratedFDeriv ℝ m (fun y => (lC (fourierSeries c) y).re) x‖ ≤
      ∑' k : K3, ‖c k‖ * (2 * Real.pi * kL k) ^ m := by
  have hsm := isSmoothC_fourierSeries c hc
  have hcomp : (fun y => (lC (fourierSeries c) y).re) = Complex.reCLM ∘ lC (fourierSeries c) := rfl
  rw [hcomp, Complex.reCLM.iteratedFDeriv_comp_left
    (hsm.contDiffAt.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))) le_rfl]
  refine (Complex.reCLM.norm_compContinuousMultilinearMap_le _).trans ?_
  have hre_norm : ‖Complex.reCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    simpa [Complex.reCLM_apply] using Complex.abs_re_le_norm z
  calc ‖Complex.reCLM‖ * ‖iteratedFDeriv ℝ m (lC (fourierSeries c)) x‖
      ≤ 1 * ‖iteratedFDeriv ℝ m (lC (fourierSeries c)) x‖ := by gcongr
    _ = ‖iteratedFDeriv ℝ m (fun y => ∑' k, c k * lC (fourier3 k) y) x‖ := by
          rw [one_mul]; rfl
    _ = ‖∑' k, iteratedFDeriv ℝ m (fun y => c k * lC (fourier3 k) y) x‖ := by
          rw [iteratedFDeriv_tsum (fun k => by
            have hEq : (fun y => c k * lC (fourier3 k) y) = fun y => c k * Complex.exp (phase k y) :=
              funext fun y => by rw [liftC_fourier3]
            rw [hEq]
            exact contDiff_const.mul (Complex.contDiff_exp.comp (phase k).contDiff))
            (fun r _ => hc r) (fun r k y _ => norm_iteratedFDeriv_mul_fourier3 (c k) k r y)
            (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))]
    _ ≤ ∑' k, ‖iteratedFDeriv ℝ m (fun y => c k * lC (fourier3 k) y) x‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun k => norm_iteratedFDeriv_mul_fourier3 (c k) k m x) (hc m))
    _ ≤ ∑' k, ‖c k‖ * (2 * Real.pi * kL k) ^ m :=
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun k => norm_iteratedFDeriv_mul_fourier3 (c k) k m x) (hc m)).tsum_le_tsum
            (fun k => norm_iteratedFDeriv_mul_fourier3 (c k) k m x) (hc m)

-- Section 6: Helmholtz decomposition (existence and uniqueness)

private lemma lift_comp_contDiff (f : SF) (i : Fin 3) :
    ContDiff ℝ ∞ (fun y => OMA.S_mo_461100.lift f.toFun y i) :=
  (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).contDiff.comp f.smooth'

private lemma lift_comp_diffAt (f : SF) (i : Fin 3) (x : V3) :
    DifferentiableAt ℝ (fun y => OMA.S_mo_461100.lift f.toFun y i) x :=
  ((lift_comp_contDiff f i).differentiable (by simp)).differentiableAt

private lemma partialDeriv_add (f1 f2 : SF) (j i : Fin 3) (x : V3) :
    partialDeriv j (fun y => OMA.S_mo_461100.lift (f1 + f2).toFun y i) x =
      partialDeriv j (fun y => OMA.S_mo_461100.lift f1.toFun y i) x +
      partialDeriv j (fun y => OMA.S_mo_461100.lift f2.toFun y i) x := by
  change fderiv ℝ ((fun y => OMA.S_mo_461100.lift f1.toFun y i) +
    (fun y => OMA.S_mo_461100.lift f2.toFun y i)) x (Pi.single j 1) = _
  rw [fderiv_add (lift_comp_diffAt f1 i x) (lift_comp_diffAt f2 i x), add_apply]
  rfl

private lemma partialDeriv_sub (f1 f2 : SF) (j i : Fin 3) (x : V3) :
    partialDeriv j (fun y => OMA.S_mo_461100.lift (f1 - f2).toFun y i) x =
      partialDeriv j (fun y => OMA.S_mo_461100.lift f1.toFun y i) x -
      partialDeriv j (fun y => OMA.S_mo_461100.lift f2.toFun y i) x := by
  change fderiv ℝ ((fun y => OMA.S_mo_461100.lift f1.toFun y i) -
    (fun y => OMA.S_mo_461100.lift f2.toFun y i)) x (Pi.single j 1) = _
  rw [fderiv_sub (lift_comp_diffAt f1 i x) (lift_comp_diffAt f2 i x), sub_apply]
  rfl

private lemma partialDeriv_smul (c : ℝ) (f : SF) (j i : Fin 3) (x : V3) :
    partialDeriv j (fun y => OMA.S_mo_461100.lift (c • f).toFun y i) x =
      c * partialDeriv j (fun y => OMA.S_mo_461100.lift f.toFun y i) x := by
  change fderiv ℝ (c • (fun y => OMA.S_mo_461100.lift f.toFun y i)) x (Pi.single j 1) = _
  rw [fderiv_const_smul (lift_comp_diffAt f i x), smul_apply, smul_eq_mul]
  rfl

private lemma curl_eq_zero_iff (f : SF) (x : V3) :
    curl f x = 0 ↔
      partialDeriv 1 (fun y => OMA.S_mo_461100.lift f.toFun y 2) x =
        partialDeriv 2 (fun y => OMA.S_mo_461100.lift f.toFun y 1) x ∧
      partialDeriv 2 (fun y => OMA.S_mo_461100.lift f.toFun y 0) x =
        partialDeriv 0 (fun y => OMA.S_mo_461100.lift f.toFun y 2) x ∧
      partialDeriv 0 (fun y => OMA.S_mo_461100.lift f.toFun y 1) x =
        partialDeriv 1 (fun y => OMA.S_mo_461100.lift f.toFun y 0) x := by
  constructor
  · intro hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp [curl] at h0 h1 h2
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  · rintro ⟨h12, h20, h01⟩
    ext i
    fin_cases i <;> simp [curl, h12, h20, h01]

private lemma curl_sub_eq_zero {f1 f2 : SF} (x : V3)
    (h1 : curl f1 x = 0) (h2 : curl f2 x = 0) : curl (f1 - f2) x = 0 := by
  obtain ⟨a12, a20, a01⟩ := (curl_eq_zero_iff f1 x).mp h1
  obtain ⟨b12, b20, b01⟩ := (curl_eq_zero_iff f2 x).mp h2
  exact (curl_eq_zero_iff (f1 - f2) x).mpr
    ⟨by simp [partialDeriv_sub, a12, b12],
     by simp [partialDeriv_sub, a20, b20],
     by simp [partialDeriv_sub, a01, b01]⟩

private lemma curl_add_eq_zero {f1 f2 : SF} (x : V3)
    (h1 : curl f1 x = 0) (h2 : curl f2 x = 0) : curl (f1 + f2) x = 0 := by
  obtain ⟨a12, a20, a01⟩ := (curl_eq_zero_iff f1 x).mp h1
  obtain ⟨b12, b20, b01⟩ := (curl_eq_zero_iff f2 x).mp h2
  exact (curl_eq_zero_iff (f1 + f2) x).mpr
    ⟨by simp [partialDeriv_add, a12, b12],
     by simp [partialDeriv_add, a20, b20],
     by simp [partialDeriv_add, a01, b01]⟩

private lemma curl_smul_eq_zero (c : ℝ) {f : SF} (x : V3)
    (h1 : curl f x = 0) : curl (c • f) x = 0 := by
  obtain ⟨a12, a20, a01⟩ := (curl_eq_zero_iff f x).mp h1
  exact (curl_eq_zero_iff (c • f) x).mpr
    ⟨by simp [partialDeriv_smul, a12],
     by simp [partialDeriv_smul, a20],
     by simp [partialDeriv_smul, a01]⟩

private lemma smoothField_ext {f1 f2 : SF} (h : ∀ t i, f1 t i = f2 t i) : f1 = f2 := by
  cases f1
  cases f2
  congr 1
  ext t i
  exact h t i

def fHat (f : SF) (i : Fin 3) (k : K3) : ℂ :=
  fC (fun t => (f t i : ℂ)) k

def gHat (f : SF) (i : Fin 3) (k : K3) : ℂ :=
  if k = 0 then 0 else
    ((∑ m : Fin 3, (k m : ℂ) * fHat f m k) / (kNS k : ℂ)) * (k i : ℂ)

def hHat (f : SF) (i : Fin 3) (k : K3) : ℂ :=
  if k = 0 then 0 else fHat f i k - gHat f i k

private lemma kNormSq_ge_one {k : K3} (hk : k ≠ 0) : 1 ≤ kNS k := by
  have hne : ∃ j : Fin 3, k j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hk (funext h)
  obtain ⟨j, hj⟩ := hne
  have h1 : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
    have habs : 1 ≤ |k j| := Int.one_le_abs hj
    have : (1 : ℤ) ≤ k j ^ 2 := by nlinarith [sq_abs (k j)]
    exact_mod_cast this
  have hle : (k j : ℝ) ^ 2 ≤ kNS k :=
    Finset.single_le_sum (fun m _ => sq_nonneg (k m : ℝ)) (Finset.mem_univ j)
  linarith

private lemma norm_gHat_le (f : SF) (i : Fin 3) (k : K3) :
    ‖gHat f i k‖ ≤ ∑ m : Fin 3, ‖fHat f m k‖ := by
  by_cases hk : k = 0
  · subst hk; simp [gHat]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · rw [gHat, if_neg hk]
    have hpos : 0 < kNS k := lt_of_lt_of_le zero_lt_one (kNormSq_ge_one hk)
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.norm_intCast]
    have hsum : ‖∑ m : Fin 3, (k m : ℂ) * fHat f m k‖ * |(k i : ℝ)| ≤
        kNS k * ∑ m : Fin 3, ‖fHat f m k‖ := by
      calc ‖∑ m : Fin 3, (k m : ℂ) * fHat f m k‖ * |(k i : ℝ)|
          ≤ (∑ m : Fin 3, ‖(k m : ℂ) * fHat f m k‖) * |(k i : ℝ)| :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (abs_nonneg _)
        _ = ∑ m : Fin 3, (|(k m : ℝ)| * |(k i : ℝ)|) * ‖fHat f m k‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [norm_mul, Complex.norm_intCast]
            ring
        _ ≤ ∑ m : Fin 3, kNS k * ‖fHat f m k‖ := by
            refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hm : (k m : ℝ) ^ 2 ≤ kNS k :=
              Finset.single_le_sum (fun r _ => sq_nonneg (k r : ℝ)) (Finset.mem_univ m)
            have hi : (k i : ℝ) ^ 2 ≤ kNS k :=
              Finset.single_le_sum (fun r _ => sq_nonneg (k r : ℝ)) (Finset.mem_univ i)
            nlinarith [sq_abs (k m : ℝ), sq_abs (k i : ℝ),
              sq_nonneg (|(k m : ℝ)| - |(k i : ℝ)|)]
        _ = kNS k * ∑ m : Fin 3, ‖fHat f m k‖ := by rw [← Finset.mul_sum]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' hpos).mpr hsum

private lemma norm_hHat_le (f : SF) (i : Fin 3) (k : K3) :
    ‖hHat f i k‖ ≤ 2 * ∑ m : Fin 3, ‖fHat f m k‖ := by
  by_cases hk : k = 0
  · subst hk; simp [hHat]
    exact Finset.sum_nonneg fun m _ => norm_nonneg (fHat f m 0)
  · rw [hHat, if_neg hk]
    refine (norm_sub_le _ _).trans ?_
    have hfi : ‖fHat f i k‖ ≤ ∑ m : Fin 3, ‖fHat f m k‖ :=
      Finset.single_le_sum (f := fun m => ‖fHat f m k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith [norm_gHat_le f i k]

private lemma summable_gHat (f : SF) (i : Fin 3) (m : ℕ) :
    Summable (fun k : K3 => ‖gHat f i k‖ * (2 * Real.pi * kL k) ^ m) := by
  have hsum : Summable (fun k : K3 =>
      ∑ j : Fin 3, ‖fHat f j k‖ * (2 * Real.pi * kL k) ^ m) :=
    summable_sum fun j _ =>
      (summable_fourierCoeff3_poly (isSmoothC_comp_smoothField f j) m).congr fun k => mul_comm _ _
  refine Summable.of_nonneg_of_le (fun k =>
    mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg (by positivity) (kL1_nonneg k)) m))
    (fun k => ?_) hsum
  calc ‖gHat f i k‖ * (2 * Real.pi * kL k) ^ m
      ≤ (∑ j : Fin 3, ‖fHat f j k‖) * (2 * Real.pi * kL k) ^ m :=
        mul_le_mul_of_nonneg_right (norm_gHat_le f i k)
          (pow_nonneg (mul_nonneg (by positivity) (kL1_nonneg k)) m)
    _ = ∑ j : Fin 3, ‖fHat f j k‖ * (2 * Real.pi * kL k) ^ m := Finset.sum_mul _ _ _

private lemma summable_hHat (f : SF) (i : Fin 3) (m : ℕ) :
    Summable (fun k : K3 => ‖hHat f i k‖ * (2 * Real.pi * kL k) ^ m) := by
  have hsum : Summable (fun k : K3 =>
      2 * ∑ j : Fin 3, ‖fHat f j k‖ * (2 * Real.pi * kL k) ^ m) :=
    (summable_sum fun j _ =>
      (summable_fourierCoeff3_poly (isSmoothC_comp_smoothField f j) m).congr fun k => mul_comm _ _).mul_left 2
  refine Summable.of_nonneg_of_le (fun k =>
    mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg (by positivity) (kL1_nonneg k)) m))
    (fun k => ?_) hsum
  calc ‖hHat f i k‖ * (2 * Real.pi * kL k) ^ m
      ≤ (2 * ∑ j : Fin 3, ‖fHat f j k‖) * (2 * Real.pi * kL k) ^ m :=
        mul_le_mul_of_nonneg_right (norm_hHat_le f i k)
          (pow_nonneg (mul_nonneg (by positivity) (kL1_nonneg k)) m)
    _ = 2 * ∑ j : Fin 3, ‖fHat f j k‖ * (2 * Real.pi * kL k) ^ m := by
        rw [mul_assoc, Finset.sum_mul]

def lerayG (f : SF) : SF where
  toFun t i := (fourierSeries (gHat f i) t).re
  smooth' := contDiff_pi.mpr fun i =>
    Complex.reCLM.contDiff.comp (isSmoothC_fourierSeries (gHat f i) (summable_gHat f i))

def lerayH (f : SF) : SF where
  toFun t i := (fourierSeries (hHat f i) t).re
  smooth' := contDiff_pi.mpr fun i =>
    Complex.reCLM.contDiff.comp (isSmoothC_fourierSeries (hHat f i) (summable_hHat f i))

def lerayA (f : SF) : V3 :=
  fun i => (fHat f i 0).re

private lemma integral_re_fourierSeries_zero (c : (K3) → ℂ)
    (hc : ∀ m : ℕ, Summable (fun k : K3 => ‖c k‖ * (2 * Real.pi * kL k) ^ m))
    (hc0 : c 0 = 0) :
    (∫ t : T3, (fourierSeries c t).re ∂torusMeasure) = 0 := by
  have hsm := isSmoothC_fourierSeries c hc
  change (∫ t : T3, Complex.reCLM (fourierSeries c t) ∂torusMeasure) = 0
  rw [Complex.reCLM.integral_comp_comm (integrable_of_continuous_torus hsm.continuous)]
  have hsum_int : HasSum (fun k : K3 => ∫ t : T3, c k * fourier3 k t ∂torusMeasure)
      (∫ t : T3, fourierSeries c t ∂torusMeasure) := by
    refine hasSum_integral_of_summable_integral_norm
      (fun k => integrable_of_continuous_torus (continuous_const.mul (continuous_fourier3 k))) ?_
    have hnorm : (fun k : K3 => ∫ t : T3, ‖c k * fourier3 k t‖ ∂torusMeasure) =
        fun k => ‖c k‖ := by
      ext k
      simp [norm_fourier3, probReal_univ]
    rw [hnorm]
    simpa using hc 0
  have hint0 : ∀ k : K3, ∫ t : T3, c k * fourier3 k t ∂torusMeasure = 0 := by
    intro k
    rw [integral_const_mul, integral_fourier3]
    split_ifs with hk
    · subst hk; simp [hc0]
    · simp
  have hzero : (∫ t : T3, fourierSeries c t ∂torusMeasure) = 0 := by
    rw [← hsum_int.tsum_eq]
    simp [hint0]
  simp [hzero]

private lemma helmholtz_exists (f : SF) :
    IsHelmholtzDecomp f (lerayA f) (lerayG f) (lerayH f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    ext i
    simp only [Pi.add_apply, lerayA, lerayG, lerayH]
    have hsum_f := hasSum_fourier3 (isSmoothC_comp_smoothField f i) t
    have hsum_g : HasSum (fun k => gHat f i k * fourier3 k t) (fourierSeries (gHat f i) t) := by
      refine Summable.hasSum (.of_norm_bounded (summable_gHat f i 0) fun k => ?_)
      simp [norm_fourier3]
    have hsum_h : HasSum (fun k => hHat f i k * fourier3 k t) (fourierSeries (hHat f i) t) := by
      refine Summable.hasSum (.of_norm_bounded (summable_hHat f i 0) fun k => ?_)
      simp [norm_fourier3]
    have hsum_add := hsum_g.add hsum_h
    have hsum_a : HasSum (fun k : K3 => if k = 0 then fHat f i 0 * fourier3 0 t else 0)
        (fHat f i 0) := by
      simpa [fourier3_zero] using hasSum_ite_eq (0 : K3) (fHat f i 0 * fourier3 0 t)
    have hsum_tot := hsum_a.add hsum_add
    have heq_term : (fun k : K3 =>
        (if k = 0 then fHat f i 0 * fourier3 0 t else 0) +
        (gHat f i k * fourier3 k t + hHat f i k * fourier3 k t)) =
        fun k => fHat f i k * fourier3 k t := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp [gHat, hHat]
      · simp [hk, gHat, hHat]; ring
    rw [heq_term] at hsum_tot
    have hc := hsum_tot.unique hsum_f
    have hre := congrArg Complex.re hc
    simpa [fHat, add_assoc] using hre.symm
  · ext i
    change ((ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ)
      (∫ t : T3, (lerayG f) t ∂torusMeasure)) = 0
    rw [← (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).integral_comp_comm
      (integrable_of_continuous_torus (continuous_of_comp_quot3 (lerayG f).smooth'.continuous))]
    change (∫ t : T3, (fourierSeries (gHat f i) t).re ∂torusMeasure) = 0
    exact integral_re_fourierSeries_zero (gHat f i) (summable_gHat f i) (by simp [gHat])
  · ext i
    change ((ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ)
      (∫ t : T3, (lerayH f) t ∂torusMeasure)) = 0
    rw [← (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).integral_comp_comm
      (integrable_of_continuous_torus (continuous_of_comp_quot3 (lerayH f).smooth'.continuous))]
    change (∫ t : T3, (fourierSeries (hHat f i) t).re ∂torusMeasure) = 0
    exact integral_re_fourierSeries_zero (hHat f i) (summable_hHat f i) (by simp [hHat])
  · intro x
    have hcross : ∀ a b : Fin 3,
        partialDeriv a (fun y => lift (lerayG f).toFun y b) x =
        partialDeriv b (fun y => lift (lerayG f).toFun y a) x := by
      intro a b
      change partialDeriv a (fun y => (lC (fourierSeries (gHat f b)) y).re) x =
        partialDeriv b (fun y => (lC (fourierSeries (gHat f a)) y).re) x
      rw [partialDeriv_re_fourierSeries (gHat f b) (summable_gHat f b) a x,
        partialDeriv_re_fourierSeries (gHat f a) (summable_gHat f a) b x]
      congr 1
      refine tsum_congr fun k => ?_
      by_cases hk : k = 0
      · subst hk; simp [gHat]
      · simp only [gHat, if_neg hk]; ring
    ext i
    fin_cases i <;> simp [curl, hcross 1 2, hcross 2 0, hcross 0 1]
  · intro x
    unfold divergence
    have hterm : ∀ j : Fin 3,
        partialDeriv j (fun y => lift (lerayH f).toFun y j) x =
        (∑' k : K3, hHat f j k * (2 * Real.pi * Complex.I * (k j : ℂ)) *
          lC (fourier3 k) x).re := fun j =>
      partialDeriv_re_fourierSeries (hHat f j) (summable_hHat f j) j x
    simp_rw [hterm, ← Complex.re_sum]
    have hsum_j : ∀ j : Fin 3, Summable (fun k : K3 =>
        hHat f j k * (2 * Real.pi * Complex.I * (k j : ℂ)) * lC (fourier3 k) x) := by
      intro j
      refine .of_norm_bounded (summable_hHat f j 1) fun k => ?_
      have hkj : |(k j : ℝ)| ≤ kL k :=
        Finset.single_le_sum (f := fun m => |(k m : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      simp only [norm_mul, pow_one, lC, norm_fourier3, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_intCast]
      have hle1 : 2 * Real.pi * |(k j : ℝ)| ≤ 2 * Real.pi * kL k :=
        mul_le_mul_of_nonneg_left hkj (by positivity)
      calc ‖hHat f j k‖ * (2 * Real.pi * |(k j : ℝ)|)
          ≤ ‖hHat f j k‖ * (2 * Real.pi * kL k) :=
            mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
        _ = ‖hHat f j k‖ * (2 * Real.pi * kL k) := rfl
    rw [← Summable.tsum_finsetSum (fun j _ => hsum_j j)]
    have hzero : (∑' k : K3, ∑ j : Fin 3,
        hHat f j k * (2 * Real.pi * Complex.I * (k j : ℂ)) * lC (fourier3 k) x) = 0 := by
      have hall : ∀ k : K3, (∑ j : Fin 3,
          hHat f j k * (2 * Real.pi * Complex.I * (k j : ℂ)) * lC (fourier3 k) x) = 0 := by
        intro k
        by_cases hk : k = 0
        · subst hk; simp [hHat]
        · have hnorm_ne : (kNS k : ℂ) ≠ 0 :=
            ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (kNormSq_ge_one hk)).ne'
          have hdot : (∑ j : Fin 3, hHat f j k * (2 * Real.pi * Complex.I * (k j : ℂ))) = 0 := by
            simp only [hHat, if_neg hk, gHat, Fin.sum_univ_three]
            field_simp [hnorm_ne]
            simp only [kNS, Fin.sum_univ_three, ofReal_add, ofReal_pow, ofReal_intCast]
            ring
          calc ∑ j : Fin 3, hHat f j k * (2 * Real.pi * Complex.I * (k j : ℂ)) * lC (fourier3 k) x
              = (∑ j : Fin 3, hHat f j k * (2 * Real.pi * Complex.I * (k j : ℂ))) *
                  lC (fourier3 k) x := by rw [Finset.sum_mul]
            _ = 0 := by rw [hdot, zero_mul]
      simp [hall]
    rw [hzero, Complex.zero_re]

private lemma partialC_of_smoothField (f : SF) (i j : Fin 3) (x : V3) :
    pC j (fun t => (f t i : ℂ)) (q3 x) =
      ((partialDeriv j (fun y => OMA.S_mo_461100.lift f.toFun y i) x : ℝ) : ℂ) := by
  change lC (pC j (fun t => (f t i : ℂ))) x = _
  rw [liftC_partialC (isSmoothC_comp_smoothField f i) j x]
  have hcomp : lC (fun t => (f t i : ℂ)) =
      Complex.ofRealCLM ∘ (fun y => OMA.S_mo_461100.lift f.toFun y i) := rfl
  have hd : HasFDerivAt (fun y => OMA.S_mo_461100.lift f.toFun y i)
      (fderiv ℝ (fun y => OMA.S_mo_461100.lift f.toFun y i) x) x :=
    (lift_comp_diffAt f i x).hasFDerivAt
  rw [hcomp, (Complex.ofRealCLM.hasFDerivAt.comp x hd).fderiv]
  rfl

private lemma fourierCoeff3_of_zero_curl_div (g : SF)
    (hmean : (∫ t : T3, g t ∂torusMeasure) = 0)
    (hcurl : ∀ x : V3, curl g x = 0) (hdiv : ∀ x : V3, divergence g x = 0)
    (i : Fin 3) (k : K3) :
    fHat g i k = 0 := by
  by_cases hk : k = 0
  · subst hk
    rw [fHat, fourierCoeff3_zero]
    change (∫ t : T3, Complex.ofRealCLM (g t i) ∂torusMeasure) = 0
    have hg_cont : Continuous (fun t : T3 => g t i) :=
      continuous_of_comp_quot3 (show Continuous ((fun t : T3 => g t i) ∘ q3) from
        (lift_comp_contDiff g i).continuous)
    rw [Complex.ofRealCLM.integral_comp_comm (integrable_of_continuous_torus hg_cont)]
    have hproj := (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).integral_comp_comm
      (integrable_of_continuous_torus (continuous_of_comp_quot3 g.smooth'.continuous))
    change (∫ t : T3, g t i ∂torusMeasure) = (∫ t : T3, g t ∂torusMeasure) i at hproj
    rw [hmean, Pi.zero_apply] at hproj
    change ((∫ t : T3, g t i ∂torusMeasure : ℝ) : ℂ) = 0
    rw [hproj]
    simp
  · have hpair : ∀ a b : Fin 3,
        (k a : ℂ) * fHat g b k = (k b : ℂ) * fHat g a k := by
      have hcomm : ∀ a b : Fin 3,
          (∀ x : V3, partialDeriv a (fun y => lift g.toFun y b) x -
            partialDeriv b (fun y => lift g.toFun y a) x = 0) →
          (k a : ℂ) * fHat g b k = (k b : ℂ) * fHat g a k := by
        intro a b hab
        have hpc : pC a (fun t => (g t b : ℂ)) = pC b (fun t => (g t a : ℂ)) := by
          ext t
          obtain ⟨x, rfl⟩ := exists_quot3_rep t
          rw [partialC_of_smoothField g b a x, partialC_of_smoothField g a b x,
            sub_eq_zero.mp (hab x)]
        have hfc := congrArg (fun u => fC u k) hpc
        rw [fourierCoeff3_partialC (isSmoothC_comp_smoothField g b) a k,
          fourierCoeff3_partialC (isSmoothC_comp_smoothField g a) b k] at hfc
        have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_pos.ne', Complex.I_ne_zero]
        have h1 : (2 * Real.pi * Complex.I) * ((k a : ℂ) * fHat g b k) =
            (2 * Real.pi * Complex.I) * ((k b : ℂ) * fHat g a k) := by
          calc (2 * Real.pi * Complex.I) * ((k a : ℂ) * fHat g b k)
              = (2 * Real.pi * Complex.I * (k a : ℂ)) * fHat g b k := by ring
            _ = (2 * Real.pi * Complex.I * (k b : ℂ)) * fHat g a k := hfc
            _ = (2 * Real.pi * Complex.I) * ((k b : ℂ) * fHat g a k) := by ring
        exact mul_left_cancel₀ h2pi h1
      have h01 : ∀ x, partialDeriv 0 (fun y => lift g.toFun y 1) x -
          partialDeriv 1 (fun y => lift g.toFun y 0) x = 0 := fun x => by
        simpa [curl] using congrFun (hcurl x) 2
      have h12 : ∀ x, partialDeriv 1 (fun y => lift g.toFun y 2) x -
          partialDeriv 2 (fun y => lift g.toFun y 1) x = 0 := fun x => by
        simpa [curl] using congrFun (hcurl x) 0
      have h20 : ∀ x, partialDeriv 2 (fun y => lift g.toFun y 0) x -
          partialDeriv 0 (fun y => lift g.toFun y 2) x = 0 := fun x => by
        simpa [curl] using congrFun (hcurl x) 1
      intro a b
      fin_cases a <;> fin_cases b
      · rfl
      · exact hcomm 0 1 h01
      · exact (hcomm 2 0 h20).symm
      · exact (hcomm 0 1 h01).symm
      · rfl
      · exact hcomm 1 2 h12
      · exact hcomm 2 0 h20
      · exact (hcomm 1 2 h12).symm
      · rfl
    have hsum_div : (∑ j : Fin 3, (k j : ℂ) * fHat g j k) = 0 := by
      have hpc : (∑ j : Fin 3, pC j (fun t => (g t j : ℂ))) = 0 := by
        ext t
        obtain ⟨x, rfl⟩ := exists_quot3_rep t
        simp only [Finset.sum_apply, Pi.zero_apply]
        simp_rw [partialC_of_smoothField g _ _ x]
        have hd0 := hdiv x
        unfold divergence at hd0
        exact_mod_cast hd0
      have hfc := congrArg (fun u => fC u k) hpc
      have hf0 : fC (0 : TC) k = 0 := by simp [fC]
      rw [hf0] at hfc
      have hsum_fc : fC (∑ j : Fin 3, pC j (fun t => (g t j : ℂ))) k =
          ∑ j : Fin 3, fC (pC j (fun t => (g t j : ℂ))) k := by
        simp only [fC, Finset.sum_apply, Finset.mul_sum]
        exact integral_finsetSum Finset.univ fun j _ =>
          integrable_of_continuous_torus ((continuous_fourier3 (-k)).mul
            ((isSmoothC_comp_smoothField g j).partialC j).continuous)
      rw [hsum_fc] at hfc
      simp_rw [fourierCoeff3_partialC (isSmoothC_comp_smoothField g _) _ k] at hfc
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_pos.ne', Complex.I_ne_zero]
      have hfact : (2 * Real.pi * Complex.I) * ∑ j : Fin 3, (k j : ℂ) * fHat g j k = 0 := by
        calc (2 * Real.pi * Complex.I) * ∑ j : Fin 3, (k j : ℂ) * fHat g j k
            = ∑ j : Fin 3, (2 * Real.pi * Complex.I * (k j : ℂ)) * fHat g j k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := hfc
      exact (mul_eq_zero.mp hfact).resolve_left h2pi
    have hmul : (kNS k : ℂ) * fHat g i k = 0 := by
      have hsq : (kNS k : ℂ) * fHat g i k =
          ∑ j : Fin 3, (k j : ℂ) * ((k j : ℂ) * fHat g i k) := by
        simp only [kNS, ofReal_sum, ofReal_pow, ofReal_intCast, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsq]
      have hswap : ∀ j : Fin 3, (k j : ℂ) * ((k j : ℂ) * fHat g i k) =
          (k i : ℂ) * ((k j : ℂ) * fHat g j k) := fun j => by
        rw [hpair j i]; ring
      simp_rw [hswap, ← Finset.mul_sum, hsum_div, mul_zero]
    have hnorm_ne : (kNS k : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (kNormSq_ge_one hk)).ne'
    exact (mul_eq_zero.mp hmul).resolve_left hnorm_ne

private lemma helmholtz_unique (f : SF) (a1 a2 : V3) (g1 g2 h1 h2 : SF)
    (hd1 : IsHelmholtzDecomp f a1 g1 h1) (hd2 : IsHelmholtzDecomp f a2 g2 h2) :
    (a1, g1, h1) = (a2, g2, h2) := by
  let dg := g1 - g2
  let dh := h1 - h2
  have heq_t : ∀ t : T3, (a1 - a2) + dg t + dh t = 0 := fun t => by
    ext i
    have hi1 := congrFun (hd1.eq_sum t) i
    have hi2 := congrFun (hd2.eq_sum t) i
    change f t i = a1 i + g1 t i + h1 t i at hi1
    change f t i = a2 i + g2 t i + h2 t i at hi2
    change (a1 i - a2 i) + (g1 t i - g2 t i) + (h1 t i - h2 t i) = 0
    linarith
  have hmg : (∫ t : T3, dg t ∂torusMeasure) = 0 := by
    change (∫ t : T3, g1 t - g2 t ∂torusMeasure) = 0
    rw [integral_sub
      (integrable_of_continuous_torus (continuous_of_comp_quot3 g1.smooth'.continuous))
      (integrable_of_continuous_torus (continuous_of_comp_quot3 g2.smooth'.continuous)),
      hd1.mean_g, hd2.mean_g, sub_zero]
  have hmh : (∫ t : T3, dh t ∂torusMeasure) = 0 := by
    change (∫ t : T3, h1 t - h2 t ∂torusMeasure) = 0
    rw [integral_sub
      (integrable_of_continuous_torus (continuous_of_comp_quot3 h1.smooth'.continuous))
      (integrable_of_continuous_torus (continuous_of_comp_quot3 h2.smooth'.continuous)),
      hd1.mean_h, hd2.mean_h, sub_zero]
  have ha : a1 - a2 = 0 := by
    have hint : (∫ t : T3, ((a1 - a2) + dg.toFun t) + dh.toFun t ∂torusMeasure) = 0 := by
      simp [heq_t]
    have hg_int := integrable_of_continuous_torus (continuous_of_comp_quot3 dg.smooth'.continuous)
    have hh_int := integrable_of_continuous_torus (continuous_of_comp_quot3 dh.smooth'.continuous)
    have ha1 : Integrable (fun t : T3 => (a1 - a2) + dg.toFun t) torusMeasure :=
      (integrable_const (a1 - a2)).add hg_int
    rw [integral_add ha1 hh_int,
      integral_add (integrable_const (a1 - a2)) hg_int,
      integral_const, hmg, hmh, add_zero, add_zero, probReal_univ, one_smul] at hint
    exact hint
  have ha_eq : a1 = a2 := sub_eq_zero.mp ha
  have hdh_neg : ∀ t, dh t = -dg t := fun t => by
    have h := heq_t t
    rw [ha, zero_add] at h
    exact eq_neg_of_add_eq_zero_right h
  have hcurl_dg : ∀ x : V3, curl dg x = 0 := fun x =>
    curl_sub_eq_zero x (hd1.curl_g x) (hd2.curl_g x)
  have hdiv_dg : ∀ x : V3, divergence dg x = 0 := fun x => by
    have h1' := hd1.div_h x
    have h2' := hd2.div_h x
    have hdg_lift : ∀ y i, OMA.S_mo_461100.lift dg.toFun y i =
        -(OMA.S_mo_461100.lift h1.toFun y i - OMA.S_mo_461100.lift h2.toFun y i) := by
      intro y i
      have h := congrFun (hdh_neg (q3 y)) i
      change h1 (q3 y) i - h2 (q3 y) i = -(dg (q3 y) i) at h
      change dg (q3 y) i = -(h1 (q3 y) i - h2 (q3 y) i)
      linarith
    have hsub_pd : ∀ j, partialDeriv j (fun y => OMA.S_mo_461100.lift dg.toFun y j) x =
        -(partialDeriv j (fun y => OMA.S_mo_461100.lift h1.toFun y j) x -
          partialDeriv j (fun y => OMA.S_mo_461100.lift h2.toFun y j) x) := fun j => by
      have heq : (fun y => OMA.S_mo_461100.lift dg.toFun y j) =
          -((fun y => OMA.S_mo_461100.lift h1.toFun y j) -
            (fun y => OMA.S_mo_461100.lift h2.toFun y j)) :=
        funext fun y => hdg_lift y j
      rw [partialDeriv, heq, fderiv_neg, fderiv_sub (lift_comp_diffAt h1 j x) (lift_comp_diffAt h2 j x)]
      simp [partialDeriv]
    unfold divergence at h1' h2' ⊢
    simp_rw [hsub_pd, Finset.sum_neg_distrib, Finset.sum_sub_distrib, h1', h2', sub_zero, neg_zero]
  have hdg0 : dg = 0 := smoothField_ext fun t i => by
    have hsum := hasSum_fourier3 (isSmoothC_comp_smoothField dg i) t
    have hzero : ∀ k : K3, fHat dg i k * fourier3 k t = 0 := fun k => by
      rw [fourierCoeff3_of_zero_curl_div dg hmg hcurl_dg hdiv_dg i k, zero_mul]
    have h0 : HasSum (fun k : K3 => fHat dg i k * fourier3 k t) 0 := by
      simp [hzero]
    exact Complex.ofReal_eq_zero.mp (hsum.unique h0)
  have hg_eq : g1 = g2 := sub_eq_zero.mp hdg0
  have hh_eq : h1 = h2 := smoothField_ext fun t i => by
    have h := congrFun (hdh_neg t) i
    have h0 : dg t i = 0 := by rw [hdg0]; rfl
    change h1 t i - h2 t i = -dg t i at h
    linarith
  subst ha_eq hg_eq hh_eq
  rfl

-- Section 7: Linearity, Frechet boundedness, and continuity of the Leray projection

private lemma norm_iteratedFDeriv_helmOp {u : TC} (hu : smC u)
    (n : ℕ) (x : V3) :
    ‖iteratedFDeriv ℝ n (lC (helmOp u)) x‖ ≤
      ‖iteratedFDeriv ℝ n (lC u) x‖ +
      (3 / (4 * Real.pi ^ 2)) * ‖iteratedFDeriv ℝ (n + 2) (lC u) x‖ := by
  have horder : (n : ℕ∞ω) ≤ ∞ := mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  have hsub : lC (helmOp u) = lC u - (1 / (4 * Real.pi ^ 2 : ℂ)) •
      (lC (pC 0 (pC 0 u)) + lC (pC 1 (pC 1 u)) +
        lC (pC 2 (pC 2 u))) := rfl
  have h0 : smC (pC 0 (pC 0 u)) := (hu.partialC 0).partialC 0
  have h1 : smC (pC 1 (pC 1 u)) := (hu.partialC 1).partialC 1
  have h2 : smC (pC 2 (pC 2 u)) := (hu.partialC 2).partialC 2
  have hadd1 : ContDiff ℝ n (lC (pC 0 (pC 0 u)) + lC (pC 1 (pC 1 u))) :=
    (h0.add h1).of_le horder
  have hadd2 : ContDiff ℝ n (lC (pC 0 (pC 0 u)) + lC (pC 1 (pC 1 u)) +
      lC (pC 2 (pC 2 u))) :=
    ((h0.add h1).add h2).of_le horder
  have hsmul_cd : ContDiff ℝ n ((1 / (4 * Real.pi ^ 2 : ℂ)) •
      (lC (pC 0 (pC 0 u)) + lC (pC 1 (pC 1 u)) +
        lC (pC 2 (pC 2 u)))) :=
    (contDiff_const (c := (1 / (4 * Real.pi ^ 2 : ℂ)))).smul hadd2
  rw [hsub, iteratedFDeriv_sub (hu.of_le horder) hsmul_cd]
  have hsmul : iteratedFDeriv ℝ n ((1 / (4 * Real.pi ^ 2 : ℂ)) •
      (lC (pC 0 (pC 0 u)) + lC (pC 1 (pC 1 u)) +
        lC (pC 2 (pC 2 u)))) x =
      (1 / (4 * Real.pi ^ 2 : ℂ)) • iteratedFDeriv ℝ n
        (lC (pC 0 (pC 0 u)) + lC (pC 1 (pC 1 u)) +
          lC (pC 2 (pC 2 u))) x :=
    iteratedFDeriv_const_smul_apply (hadd2.contDiffAt)
  refine (norm_sub_le _ _).trans ?_
  have hsm : ‖iteratedFDeriv ℝ n ((1 / (4 * Real.pi ^ 2 : ℂ)) •
      (lC (pC 0 (pC 0 u)) + lC (pC 1 (pC 1 u)) +
        lC (pC 2 (pC 2 u)))) x‖ ≤
      (3 / (4 * Real.pi ^ 2)) * ‖iteratedFDeriv ℝ (n + 2) (lC u) x‖ := by
    rw [hsmul, norm_smul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hlap : ‖iteratedFDeriv ℝ n (lC (pC 0 (pC 0 u)) +
        lC (pC 1 (pC 1 u)) + lC (pC 2 (pC 2 u))) x‖ ≤
        3 * ‖iteratedFDeriv ℝ (n + 2) (lC u) x‖ := by
      have ha1 := congrFun (iteratedFDeriv_add hadd1 (h2.of_le horder)) x
      have ha0 := congrFun (iteratedFDeriv_add (h0.of_le horder) (h1.of_le horder)) x
      change iteratedFDeriv ℝ n (_ + _) x = _ at ha1 ha0
      rw [ha1, Pi.add_apply, ha0, Pi.add_apply]
      have b0 : ‖iteratedFDeriv ℝ n (lC (pC 0 (pC 0 u))) x‖ ≤
          ‖iteratedFDeriv ℝ (n + 2) (lC u) x‖ :=
        (norm_iteratedFDeriv_partialC (hu.partialC 0) 0 n x).trans
          (norm_iteratedFDeriv_partialC hu 0 (n + 1) x)
      have b1 : ‖iteratedFDeriv ℝ n (lC (pC 1 (pC 1 u))) x‖ ≤
          ‖iteratedFDeriv ℝ (n + 2) (lC u) x‖ :=
        (norm_iteratedFDeriv_partialC (hu.partialC 1) 1 n x).trans
          (norm_iteratedFDeriv_partialC hu 1 (n + 1) x)
      have b2 : ‖iteratedFDeriv ℝ n (lC (pC 2 (pC 2 u))) x‖ ≤
          ‖iteratedFDeriv ℝ (n + 2) (lC u) x‖ :=
        (norm_iteratedFDeriv_partialC (hu.partialC 2) 2 n x).trans
          (norm_iteratedFDeriv_partialC hu 2 (n + 1) x)
      calc ‖iteratedFDeriv ℝ n (lC (pC 0 (pC 0 u))) x +
            iteratedFDeriv ℝ n (lC (pC 1 (pC 1 u))) x +
            iteratedFDeriv ℝ n (lC (pC 2 (pC 2 u))) x‖
          ≤ ‖iteratedFDeriv ℝ n (lC (pC 0 (pC 0 u))) x +
              iteratedFDeriv ℝ n (lC (pC 1 (pC 1 u))) x‖ +
            ‖iteratedFDeriv ℝ n (lC (pC 2 (pC 2 u))) x‖ := norm_add_le _ _
        _ ≤ (‖iteratedFDeriv ℝ n (lC (pC 0 (pC 0 u))) x‖ +
              ‖iteratedFDeriv ℝ n (lC (pC 1 (pC 1 u))) x‖) +
            ‖iteratedFDeriv ℝ n (lC (pC 2 (pC 2 u))) x‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ 3 * ‖iteratedFDeriv ℝ (n + 2) (lC u) x‖ := by linarith
    calc (1 / (4 * Real.pi ^ 2)) * ‖iteratedFDeriv ℝ n _ x‖
        ≤ (1 / (4 * Real.pi ^ 2)) * (3 * ‖iteratedFDeriv ℝ (n + 2) (lC u) x‖) := by gcongr
      _ = (3 / (4 * Real.pi ^ 2)) * ‖iteratedFDeriv ℝ (n + 2) (lC u) x‖ := by ring
  linarith

private lemma helmOp_iter_bound :
    ∀ (r n : ℕ), ∃ C ≥ 0, ∀ (f : SF) (j : Fin 3) (x : V3),
      ‖iteratedFDeriv ℝ n (lC (helmOp^[r] (fun t => (f t j : ℂ)))) x‖ ≤
        C * ((Finset.range (2 * r + n + 1)).sup frechetSeminorms) f := by
  intro r
  induction r with
  | zero =>
    intro n
    refine ⟨1, zero_le_one, fun f j x => ?_⟩
    rw [Function.iterate_zero_apply, one_mul]
    have h1 := norm_iteratedFDeriv_comp_smoothField f j n x
    have h2 := norm_iteratedFDeriv_le_frechetSeminorm f n x
    have h3 : frechetSeminorm n f ≤ ((Finset.range (2 * 0 + n + 1)).sup frechetSeminorms) f :=
      (Finset.le_sup (f := frechetSeminorms) (Finset.mem_range.mpr (by omega)) :
        frechetSeminorms n ≤ (Finset.range (2 * 0 + n + 1)).sup frechetSeminorms) f
    exact h1.trans (h2.trans h3)
  | succ r ih =>
    intro n
    obtain ⟨C1, hC1, hb1⟩ := ih n
    obtain ⟨C2, hC2, hb2⟩ := ih (n + 2)
    refine ⟨C1 + (3 / (4 * Real.pi ^ 2)) * C2, by positivity, fun f j x => ?_⟩
    rw [Function.iterate_succ_apply']
    have hw := helmOp_iter_isSmoothC (isSmoothC_comp_smoothField f j) r
    have hstep := norm_iteratedFDeriv_helmOp hw n x
    have hm1 : ((Finset.range (2 * r + n + 1)).sup frechetSeminorms) f ≤
        ((Finset.range (2 * (r + 1) + n + 1)).sup frechetSeminorms) f :=
      (Finset.sup_mono (Finset.range_mono (by omega)) :
        (Finset.range (2 * r + n + 1)).sup frechetSeminorms ≤
        (Finset.range (2 * (r + 1) + n + 1)).sup frechetSeminorms) f
    have hm2 : ((Finset.range (2 * r + (n + 2) + 1)).sup frechetSeminorms) f ≤
        ((Finset.range (2 * (r + 1) + n + 1)).sup frechetSeminorms) f :=
      (Finset.sup_mono (Finset.range_mono (by omega)) :
        (Finset.range (2 * r + (n + 2) + 1)).sup frechetSeminorms ≤
        (Finset.range (2 * (r + 1) + n + 1)).sup frechetSeminorms) f
    calc ‖iteratedFDeriv ℝ n (lC (helmOp (helmOp^[r] (fun t => (f t j : ℂ))))) x‖
        ≤ ‖iteratedFDeriv ℝ n (lC (helmOp^[r] (fun t => (f t j : ℂ)))) x‖ +
            (3 / (4 * Real.pi ^ 2)) *
            ‖iteratedFDeriv ℝ (n + 2) (lC (helmOp^[r] (fun t => (f t j : ℂ)))) x‖ := hstep
      _ ≤ C1 * ((Finset.range (2 * r + n + 1)).sup frechetSeminorms) f +
            (3 / (4 * Real.pi ^ 2)) *
            (C2 * ((Finset.range (2 * r + (n + 2) + 1)).sup frechetSeminorms) f) := by
          gcongr
          · exact hb1 f j x
          · exact hb2 f j x
      _ ≤ C1 * ((Finset.range (2 * (r + 1) + n + 1)).sup frechetSeminorms) f +
            (3 / (4 * Real.pi ^ 2)) *
            (C2 * ((Finset.range (2 * (r + 1) + n + 1)).sup frechetSeminorms) f) := by
          gcongr
      _ = (C1 + (3 / (4 * Real.pi ^ 2)) * C2) *
            ((Finset.range (2 * (r + 1) + n + 1)).sup frechetSeminorms) f := by ring

def lerayLM : SF →ₗ[ℝ] SF where
  toFun := lerayH
  map_add' f1 f2 := by
    have h1 := helmholtz_exists f1
    have h2 := helmholtz_exists f2
    have hsum_decomp : IsHelmholtzDecomp (f1 + f2) (lerayA f1 + lerayA f2)
        (lerayG f1 + lerayG f2) (lerayH f1 + lerayH f2) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t; exact (congrFun (congrArg SmoothField.toFun (by rfl : f1 + f2 = f1 + f2)) t) ▸ by
          change f1 t + f2 t = (lerayA f1 + lerayA f2) + (lerayG f1 t + lerayG f2 t) + (lerayH f1 t + lerayH f2 t)
          rw [h1.eq_sum t, h2.eq_sum t]; ext i; simp; ring
      · change ∫ t : T3, lerayG f1 t + lerayG f2 t ∂torusMeasure = 0
        rw [integral_add (integrable_of_continuous_torus (continuous_of_comp_quot3 (lerayG f1).smooth'.continuous))
          (integrable_of_continuous_torus (continuous_of_comp_quot3 (lerayG f2).smooth'.continuous)),
          h1.mean_g, h2.mean_g, add_zero]
      · change ∫ t : T3, lerayH f1 t + lerayH f2 t ∂torusMeasure = 0
        rw [integral_add (integrable_of_continuous_torus (continuous_of_comp_quot3 (lerayH f1).smooth'.continuous))
          (integrable_of_continuous_torus (continuous_of_comp_quot3 (lerayH f2).smooth'.continuous)),
          h1.mean_h, h2.mean_h, add_zero]
      · intro x
        exact curl_add_eq_zero x (h1.curl_g x) (h2.curl_g x)
      · intro x
        have h1' := h1.div_h x
        have h2' := h2.div_h x
        unfold divergence at h1' h2' ⊢
        simp_rw [partialDeriv_add, Finset.sum_add_distrib, h1', h2', add_zero]
    have hu := helmholtz_unique (f1 + f2) _ _ _ _ _ _ (helmholtz_exists (f1 + f2)) hsum_decomp
    exact congrArg (fun p : V3 × SF × SF => p.2.2) hu
  map_smul' c f := by
    have h1 := helmholtz_exists f
    have hsm_decomp : IsHelmholtzDecomp (c • f) (c • lerayA f) (c • lerayG f) (c • lerayH f) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro t
        change c • f t = c • lerayA f + c • lerayG f t + c • lerayH f t
        rw [h1.eq_sum t, smul_add, smul_add]
      · change ∫ t : T3, c • lerayG f t ∂torusMeasure = 0
        rw [integral_smul, h1.mean_g, smul_zero]
      · change ∫ t : T3, c • lerayH f t ∂torusMeasure = 0
        rw [integral_smul, h1.mean_h, smul_zero]
      · intro x
        exact curl_smul_eq_zero c x (h1.curl_g x)
      · intro x
        have h1' := h1.div_h x
        unfold divergence at h1' ⊢
        simp_rw [partialDeriv_smul, ← Finset.mul_sum, h1', mul_zero]
    have hu := helmholtz_unique (c • f) _ _ _ _ _ _ (helmholtz_exists (c • f)) hsm_decomp
    exact congrArg (fun p : V3 × SF × SF => p.2.2) hu

private lemma lerayLM_continuous : Continuous lerayLM := by
  refine WithSeminorms.continuous_of_isBounded ⟨rfl⟩ ⟨rfl⟩ lerayLM ?_
  refine Seminorm.IsBounded.of_real fun m => ?_
  let M : ℕ := (m + 1) / 2 + 3
  obtain ⟨CM, hCM_nonneg, hbM⟩ := helmOp_iter_bound M 0
  let S : ℝ := ∑' k : K3, (1 : ℝ) / (1 + kNS k) ^ 3
  let K : ℝ := 3 * (6 * (2 * Real.pi * Real.sqrt 3) ^ m * CM * S)
  refine ⟨Finset.range (2 * M + 1), K, fun f => ?_⟩
  have : Nonempty unitCube := ⟨⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩⟩
  refine ciSup_le fun x => ?_
  have hcomp_bound : ∀ i : Fin 3,
      ‖iteratedFDeriv ℝ m (fun y => lift (lerayH f).toFun y i) x.1‖ ≤
        (6 * (2 * Real.pi * Real.sqrt 3) ^ m * CM * S) *
          ((Finset.range (2 * M + 1)).sup frechetSeminorms) f := by
    intro i
    change ‖iteratedFDeriv ℝ m (fun y => (lC (fourierSeries (hHat f i)) y).re) x.1‖ ≤ _
    refine (norm_iteratedFDeriv_re_fourierSeries (hHat f i) (summable_hHat f i) m x.1).trans ?_
    have hfhat_bound : ∀ (j : Fin 3) (k : K3),
        ‖fHat f j k‖ ≤ (CM * ((Finset.range (2 * M + 1)).sup frechetSeminorms) f) /
          (1 + kNS k) ^ M := by
      intro j k
      refine norm_fourierCoeff3_le_sup (isSmoothC_comp_smoothField f j) M k _ fun t => ?_
      obtain ⟨xt, rfl⟩ := exists_quot3_rep t
      have h0 := hbM f j xt
      rw [norm_iteratedFDeriv_zero] at h0
      simpa [lC] using h0
    have hterm : ∀ k : K3,
        ‖hHat f i k‖ * (2 * Real.pi * kL k) ^ m ≤
          ((6 * (2 * Real.pi * Real.sqrt 3) ^ m * CM *
            ((Finset.range (2 * M + 1)).sup frechetSeminorms) f)) *
            (1 / (1 + kNS k) ^ 3) := by
      intro k
      have hk_pos : 0 < 1 + kNS k := by unfold kNS; positivity
      have hh : ‖hHat f i k‖ ≤ 2 * ∑ j : Fin 3,
          (CM * ((Finset.range (2 * M + 1)).sup frechetSeminorms) f) / (1 + kNS k) ^ M :=
        (norm_hHat_le f i k).trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => hfhat_bound j k) (by norm_num))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      have hpoly := kL1_pow_le_mul_normSq m k
      have hsup_nn : 0 ≤ ((Finset.range (2 * M + 1)).sup frechetSeminorms) f := apply_nonneg _ _
      have hCM0 : 0 ≤ CM := hCM_nonneg
      calc ‖hHat f i k‖ * (2 * Real.pi * kL k) ^ m
          ≤ (2 * (3 * ((CM * ((Finset.range (2 * M + 1)).sup frechetSeminorms) f) /
              (1 + kNS k) ^ M))) *
              ((2 * Real.pi * Real.sqrt 3) ^ m * (1 + kNS k) ^ ((m + 1) / 2)) :=
            mul_le_mul hh hpoly
              (pow_nonneg (mul_nonneg (by positivity) (kL1_nonneg k)) m)
              (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
                (div_nonneg (mul_nonneg hCM0 hsup_nn) (pow_nonneg hk_pos.le _))))
        _ = (6 * (2 * Real.pi * Real.sqrt 3) ^ m * CM *
              ((Finset.range (2 * M + 1)).sup frechetSeminorms) f) *
              ((1 + kNS k) ^ ((m + 1) / 2) / (1 + kNS k) ^ ((m + 1) / 2 + 3)) := by
            simp only [M]; ring
        _ = (6 * (2 * Real.pi * Real.sqrt 3) ^ m * CM *
              ((Finset.range (2 * M + 1)).sup frechetSeminorms) f) *
              (1 / (1 + kNS k) ^ 3) := by
            rw [pow_add, div_mul_eq_div_div, div_self (pow_pos hk_pos _).ne']
    have hs1 := summable_hHat f i m
    have hs2 := summable_inv_cube.mul_left
      (6 * (2 * Real.pi * Real.sqrt 3) ^ m * CM * ((Finset.range (2 * M + 1)).sup frechetSeminorms) f)
    refine (hs1.tsum_le_tsum hterm hs2).trans ?_
    rw [tsum_mul_left]
    simp only [S]
    ring_nf; rfl
  have hCM0 : 0 ≤ CM := hCM_nonneg
  have hS0 : 0 ≤ S := tsum_nonneg fun _ =>
    div_nonneg zero_le_one (pow_nonneg (by unfold kNS; positivity) 3)
  have hK0 : 0 ≤ K := by
    unfold K
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hCM0) hS0)
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hK0 (apply_nonneg _ _))
    fun vs => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hK0 (apply_nonneg _ _))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))]
  intro i
  have hpi : (iteratedFDeriv ℝ m (lift (lerayLM f).toFun) x.1 vs) i =
      iteratedFDeriv ℝ m (fun y => lift (lerayH f).toFun y i) x.1 vs := by
    have hcomp : (fun y => lift (lerayH f).toFun y i) =
        (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ) ∘ (lift (lerayH f).toFun) := rfl
    rw [hcomp, (ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).iteratedFDeriv_comp_left
      ((lerayH f).smooth'.contDiffAt.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))) le_rfl]
    rfl
  rw [hpi]
  have hn := (iteratedFDeriv ℝ m (fun y => lift (lerayH f).toFun y i) x.1).le_opNorm vs
  refine hn.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  refine (hcomp_bound i).trans ?_
  have hsup_nn : 0 ≤ ((Finset.range (2 * M + 1)).sup frechetSeminorms) f := apply_nonneg _ _
  have hsingle : 6 * (2 * Real.pi * Real.sqrt 3) ^ m * CM * S ≤ K := by
    have h6 : 0 ≤ 6 * (2 * Real.pi * Real.sqrt 3) ^ m * CM * S :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hCM0) hS0
    simp only [K]; nlinarith
  exact mul_le_mul_of_nonneg_right hsingle hsup_nn

end

end Proof461100

theorem OMA.solution : type_of% @OMA.S_mo_461100.main := by
  constructor
  · intro f
    refine ⟨(Proof461100.lerayA f, Proof461100.lerayG f, Proof461100.lerayH f),
      Proof461100.helmholtz_exists f, ?_⟩
    rintro ⟨a, g, h⟩ hdec
    exact Proof461100.helmholtz_unique f a (Proof461100.lerayA f) g (Proof461100.lerayG f)
      h (Proof461100.lerayH f) hdec (Proof461100.helmholtz_exists f)
  · intro P hP
    have hEq : P = Proof461100.lerayLM := by
      ext1 f
      obtain ⟨a, g, hdec⟩ := hP f
      have hu := Proof461100.helmholtz_unique f a (Proof461100.lerayA f) g (Proof461100.lerayG f)
        (P f) (Proof461100.lerayH f) hdec (Proof461100.helmholtz_exists f)
      exact congrArg (fun p : OMA.S_mo_461100.Vec3 × OMA.S_mo_461100.SmoothField × OMA.S_mo_461100.SmoothField =>
        p.2.2) hu
    rw [hEq]
    exact Proof461100.lerayLM_continuous
