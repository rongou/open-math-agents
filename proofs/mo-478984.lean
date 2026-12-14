import OMAStatements.S_mo_478984
import Mathlib

-- Problem: mo-478984
-- Upstream: https://mathoverflow.net/questions/478984
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_478984

open OMA.S_mo_478984
open intervalIntegral

private theorem contGen {b σ p q : ℝ → ℝ} (hb : Continuous b)
    (hs : Continuous σ) (hp : Continuous p) (hq : Continuous q) :
    Continuous (itoGen b σ p q) := by
  unfold itoGen
  fun_prop

private theorem contDensity {b' σ σ' σ'' : ℝ → ℝ} (hb : Continuous b')
    (hs : Continuous σ) (hs' : Continuous σ') (hs'' : Continuous σ'') :
    Continuous (dissipativityDensity b' σ σ' σ'') := by
  unfold dissipativityDensity
  fun_prop

private theorem energy (R : ℝ) (b b' σ σ' σ'' f f' f'' : ℝ → ℝ)
    (hb : Continuous b) (hb' : Continuous b')
    (hs : Continuous σ) (hs' : Continuous σ') (hs'' : Continuous σ'')
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (db : ∀ x, HasDerivAt b (b' x) x)
    (ds : ∀ x, HasDerivAt σ (σ' x) x)
    (ds' : ∀ x, HasDerivAt σ' (σ'' x) x)
    (df : ∀ x, HasDerivAt f (f' x) x)
    (df' : ∀ x, HasDerivAt f' (f'' x) x)
    (hleft : f (-R) = 0) (hright : f R = 0) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) =
      -(1 / 2 : ℝ) * (∫ x in (-R)..R, (σ x * f' x) ^ 2) +
        ∫ x in (-R)..R, dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2 := by
  let F := fun x => (1 / 2 : ℝ) * (b x * (f x)^2 + (σ x)^2 * f' x * f x -
    σ x * σ' x * (f x)^2)
  let A := fun x => itoGen b σ f' f'' x * f x
  let B := fun x => (1 / 2 : ℝ) * (σ x * f' x)^2
  let C := fun x => dissipativityDensity b' σ σ' σ'' x * (f x)^2
  have hA : Continuous A := (contGen hb hs hf' hf'').mul hf
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hC : Continuous C := (contDensity hb' hs hs' hs'').mul (hf.pow 2)
  have hD (x : ℝ) : HasDerivAt F (A x + B x - C x) x := by
    refine HasDerivAt.congr_deriv
      (((((db x).mul ((df x).pow 2)).add
        ((((ds x).pow 2).mul (df' x)).mul (df x))).sub
        (((ds x).mul (ds' x)).mul ((df x).pow 2))).const_mul (1 / 2 : ℝ)) ?_
    dsimp [A, B, C, itoGen, dissipativityDensity]
    ring
  have hz := integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc (-R) R) => hD x)
    (((hA.add hB).sub hC).intervalIntegrable (-R) R)
  have hends : F R - F (-R) = 0 := by simp [F, hleft, hright]
  have hAB : Continuous (fun x => A x + B x) := hA.add hB
  rw [hends, integral_sub (hAB.intervalIntegrable _ _) (hC.intervalIntegrable _ _),
    integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at hz
  change (∫ x in (-R)..R, A x) + (∫ x in (-R)..R, (1 / 2 : ℝ) * (σ x * f' x)^2) -
    (∫ x in (-R)..R, C x) = 0 at hz
  rw [integral_const_mul] at hz
  change (∫ x in (-R)..R, A x) = _
  change _ = -(1 / 2 : ℝ) * (∫ x in (-R)..R, (σ x * f' x)^2) +
    (∫ x in (-R)..R, C x)
  linarith

private theorem dissip (R ω lam : ℝ) (b b' σ σ' σ'' f f' f'' : ℝ → ℝ)
    (hR : 0 ≤ R)
    (hb : Continuous b) (hb' : Continuous b')
    (hs : Continuous σ) (hs' : Continuous σ') (hs'' : Continuous σ'')
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (db : ∀ x, HasDerivAt b (b' x) x)
    (ds : ∀ x, HasDerivAt σ (σ' x) x)
    (ds' : ∀ x, HasDerivAt σ' (σ'' x) x)
    (df : ∀ x, HasDerivAt f (f' x) x)
    (df' : ∀ x, HasDerivAt f' (f'' x) x)
    (hleft : f (-R) = 0) (hright : f R = 0)
    (hω : ∀ x ∈ Set.Icc (-R) R, dissipativityDensity b' σ σ' σ'' x ≤ ω) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) ≤ ω * (∫ x in (-R)..R, (f x)^2) ∧
    (ω < lam → (lam - ω)^2 * (∫ x in (-R)..R, (f x)^2) ≤
      ∫ x in (-R)..R, (lam * f x - itoGen b σ f' f'' x)^2) := by
  have hle : -R ≤ R := by linarith
  have hG := contGen hb hs hf' hf''
  have hC := contDensity hb' hs hs' hs''
  have hn := integral_nonneg_of_forall (μ := MeasureTheory.volume) hle (fun x => sq_nonneg (σ x * f' x))
  have hCf : Continuous (fun x => dissipativityDensity b' σ σ' σ'' x * (f x)^2) :=
    hC.mul (hf.pow 2)
  have hωf : Continuous (fun x => ω * (f x)^2) := (hf.pow 2).const_mul ω
  have hm := integral_mono_on (μ := MeasureTheory.volume) hle (hCf.intervalIntegrable _ _)
    (hωf.intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_right (hω x hx) (sq_nonneg (f x)))
  rw [integral_const_mul] at hm
  have hE := energy R b b' σ σ' σ'' f f' f'' hb hb' hs hs' hs'' hf hf' hf''
    db ds ds' df df' hleft hright
  have hdis : (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) ≤
      ω * (∫ x in (-R)..R, (f x)^2) := by linarith
  refine ⟨hdis, fun hlam => ?_⟩
  let d := lam - ω
  let v := fun x => lam * f x - itoGen b σ f' f'' x
  have hv : Continuous v := (hf.const_mul lam).sub hG
  have hp (x : ℝ) : 2 * d * (lam * (f x)^2 - itoGen b σ f' f'' x * f x) -
      d^2 * (f x)^2 ≤ (v x)^2 := by
    dsimp [v, d]
    nlinarith [sq_nonneg (lam * f x - itoGen b σ f' f'' x - (lam - ω) * f x)]
  have h1 : Continuous (fun x => lam * (f x)^2) := (hf.pow 2).const_mul lam
  have h2 : Continuous (fun x => itoGen b σ f' f'' x * f x) := hG.mul hf
  have h3 : Continuous (fun x => 2 * d * (lam * (f x)^2 - itoGen b σ f' f'' x * f x)) :=
    (h1.sub h2).const_mul (2 * d)
  have h4 : Continuous (fun x => d^2 * (f x)^2) := (hf.pow 2).const_mul (d^2)
  have h5 : Continuous (fun x => 2 * d * (lam * (f x)^2 - itoGen b σ f' f'' x * f x) -
      d^2 * (f x)^2) := h3.sub h4
  have hM := integral_mono_on (μ := MeasureTheory.volume) hle (h5.intervalIntegrable (-R) R)
    ((hv.pow 2).intervalIntegrable (-R) R) (fun x _ => hp x)
  rw [integral_sub (h3.intervalIntegrable _ _) (h4.intervalIntegrable _ _),
    integral_const_mul, integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    integral_const_mul, integral_const_mul] at hM
  have hpos : 0 ≤ 2 * d := by dsimp [d]; linarith
  have hh := mul_le_mul_of_nonneg_left hdis hpos
  change d^2 * _ ≤ _
  dsimp [d, v] at hM hh ⊢
  nlinarith only [hM, hh]
  
private theorem adjoint (R : ℝ) (b b' σ σ' σ'' f f' f'' g g' g'' : ℝ → ℝ)
    (hb : Continuous b) (hb' : Continuous b')
    (hs : Continuous σ) (hs' : Continuous σ') (hs'' : Continuous σ'')
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'')
    (hg : Continuous g) (hg' : Continuous g') (hg'' : Continuous g'')
    (db : ∀ x, HasDerivAt b (b' x) x)
    (ds : ∀ x, HasDerivAt σ (σ' x) x)
    (ds' : ∀ x, HasDerivAt σ' (σ'' x) x)
    (df : ∀ x, HasDerivAt f (f' x) x)
    (df' : ∀ x, HasDerivAt f' (f'' x) x)
    (dg : ∀ x, HasDerivAt g (g' x) x)
    (dg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hfl : f (-R) = 0) (hfr : f R = 0) (hgl : g (-R) = 0) (hgr : g R = 0) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * g x) =
      ∫ x in (-R)..R, f x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x := by
  let F := fun x => b x * f x * g x +
    (1 / 2 : ℝ) * (σ x)^2 * (f' x * g x - f x * g' x) -
    σ x * σ' x * f x * g x
  let A := fun x => itoGen b σ f' f'' x * g x
  let B := fun x => f x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x
  have hA : Continuous A := (contGen hb hs hf' hf'').mul hg
  have hB : Continuous B := by dsimp [B, fokkerPlanckAdj]; fun_prop
  have hD (x : ℝ) : HasDerivAt F (A x - B x) x := by
    refine HasDerivAt.congr_deriv
      (((((db x).mul (df x)).mul (dg x)).add
        ((((ds x).pow 2).const_mul (1 / 2 : ℝ)).mul
          (((df' x).mul (dg x)).sub ((df x).mul (dg' x))))).sub
        ((((ds x).mul (ds' x)).mul (df x)).mul (dg x))) ?_
    dsimp [A, B, itoGen, fokkerPlanckAdj]
    ring
  have hz := integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ Set.uIcc (-R) R) => hD x)
    ((hA.sub hB).intervalIntegrable (-R) R)
  have hends : F R - F (-R) = 0 := by simp [F, hfl, hfr, hgl, hgr]
  rw [hends, integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at hz
  exact sub_eq_zero.mp hz

private theorem evolution (M : ℕ) (u u' : Fin M → ℝ → ℝ) (ω : ℝ)
    (du : ∀ k t, HasDerivAt (u k) (u' k t) t)
    (hω : ∀ t : ℝ, 0 ≤ t → (∑ k : Fin M, u' k t * u k t) ≤ ω * ∑ k : Fin M, (u k t)^2)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ k : Fin M, (u k t)^2) ≤ Real.exp (2 * ω * t) * ∑ k : Fin M, (u k 0)^2 := by
  let E := fun s : ℝ => ∑ k : Fin M, (u k s)^2
  let F := fun s : ℝ => Real.exp (-(2 * ω) * s) * E s
  have hE (s : ℝ) : HasDerivAt E (2 * ∑ k : Fin M, u' k s * u k s) s := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (du k s).pow 2)
    refine HasDerivAt.congr_deriv hh ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hF (s : ℝ) : HasDerivAt F
      (Real.exp (-(2 * ω) * s) * (2 * (∑ k : Fin M, u' k s * u k s) - 2 * ω * E s)) s := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_id s).const_mul (-(2 * ω))).exp.mul (hE s)) ?_
    simp only [id_eq]
    ring
  have hdiff : Differentiable ℝ F := fun s => (hF s).differentiableAt
  have ha : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro s hs
    rw [(hF s).deriv]
    have hs0 : 0 ≤ s := interior_subset hs
    have hh := hω s hs0
    change (∑ k : Fin M, u' k s * u k s) ≤ ω * E s at hh
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hh := ha (show (0 : ℝ) ∈ Set.Ici 0 by exact le_refl (0 : ℝ)) (show t ∈ Set.Ici 0 from ht) ht
  have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos (2 * ω * t)).le
  change Real.exp (2 * ω * t) * (Real.exp (-(2 * ω) * t) * E t) ≤
    Real.exp (2 * ω * t) * (Real.exp (-(2 * ω) * 0) * E 0) at hm
  rw [mul_zero, Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add] at hm
  have hz : 2 * ω * t + -(2 * ω) * t = 0 := by ring
  rw [hz, Real.exp_zero, one_mul] at hm
  exact hm

end OMA.Aux_mo_478984

theorem OMA.solution : type_of% @OMA.S_mo_478984.main := by
  open OMA.Aux_mo_478984 OMA.S_mo_478984 in
  refine ⟨energy, dissip, ?_, evolution⟩
  intro R ω b b' σ σ' σ'' f f' f'' g g' g'' hR hb hb' hs hs' hs'' hf hf' hf''
    hg hg' hg'' db ds ds' df df' dg dg' hfl hfr hgl hgr
  refine ⟨adjoint R b b' σ σ' σ'' f f' f'' g g' g'' hb hb' hs hs' hs'' hf hf' hf''
    hg hg' hg'' db ds ds' df df' dg dg' hfl hfr hgl hgr, ?_⟩
  intro hω
  have hdual := adjoint R b b' σ σ' σ'' g g' g'' g g' g'' hb hb' hs hs' hs''
    hg hg' hg'' hg hg' hg'' db ds ds' dg dg' dg dg' hgl hgr hgl hgr
  have hdis := (dissip R ω ω b b' σ σ' σ'' g g' g'' hR hb hb' hs hs' hs'' hg hg' hg''
    db ds ds' dg dg' hgl hgr hω).1
  simpa only [mul_comm (fokkerPlanckAdj b b' σ σ' σ'' g g' g'' _), ← hdual] using hdis
