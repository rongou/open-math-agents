import OMAReductions.R_mo_431454_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-431454.lean (author @evnsnclr)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_431454), followed by this step's proof.


/- Crux. For every f : Polynomial (Polynomial ℂ), write P_z(Y) = f(exp z,Y).
Assume that for every z : ℂ, P_z is nonzero, and for every z,y : ℂ
with P_z(y) = 0, both y and P_z'(y) are nonzero. Assume there exist
real A,B ≥ 0 such that for every z,y : ℂ with P_z(y) = 0,
‖y‖ ≤ exp(A + B ‖z‖). If there exists y : ℂ with P_0(y) = 0,
then there exists a : ℂ such that for every z,y : ℂ,
P_z(exp(a z) y) = 0 if and only if P_0(y) = 0. -/

open Polynomial Set Filter Complex
open scoped Topology NNReal

namespace OMA.S_mo_431454

noncomputable section

private def fiberPoly (f : Polynomial (Polynomial ℂ)) (z : ℂ) : Polynomial ℂ :=
  f.map (evalRingHom (Complex.exp z))

private def rootFun (f : Polynomial (Polynomial ℂ)) (p : ℂ × ℂ) : ℂ :=
  (fiberPoly f p.1).eval p.2

private theorem monomial_eval_exp {p : Polynomial ℂ} (hp : IsNonzeroMonomial p) :
    ∀ z : ℂ, p.eval (Complex.exp z) ≠ 0 := by
  obtain ⟨k, c, hc, rfl⟩ := hp
  intro z
  simp [eval_monomial, hc, Complex.exp_ne_zero]

private theorem specialized_degree (f : Polynomial (Polynomial ℂ))
    (hl : IsNonzeroMonomial f.leadingCoeff) (z : ℂ) :
    (fiberPoly f z).natDegree = f.natDegree :=
  Polynomial.natDegree_map_eq_iff.mpr (Or.inl (monomial_eval_exp hl z))

private theorem specialized_ne_zero (f : Polynomial (Polynomial ℂ))
    (hl : IsNonzeroMonomial f.leadingCoeff) (z : ℂ) :
    fiberPoly f z ≠ 0 := by
  have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero
    (evalRingHom (Complex.exp z)) (monomial_eval_exp hl z)
  change (fiberPoly f z).leadingCoeff = _ at h
  exact fun he => monomial_eval_exp hl z (by simpa [he] using h.symm)

private theorem specialized_separable (f : Polynomial (Polynomial ℂ))
    (hn : 0 < f.natDegree) (hl : IsNonzeroMonomial f.leadingCoeff)
    (hd : IsNonzeroMonomial f.discr) (z : ℂ) :
    (fiberPoly f z).Separable := by
  have hres : (fiberPoly f z).resultant (fiberPoly f z).derivative f.natDegree
      (f.natDegree - 1) ≠ 0 := by
    rw [fiberPoly, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)]
    change (evalRingHom (Complex.exp z)) (_ * f.leadingCoeff * f.discr) ≠ 0
    rw [map_mul, map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (monomial_eval_exp hl z)) (monomial_eval_exp hd z)
  rw [← specialized_degree f hl z, ← natDegree_derivative] at hres
  by_contra h
  exact hres (resultant_eq_zero_iff.mpr ⟨Or.inl (specialized_ne_zero f hl z), h⟩)

private theorem simple_root (f : Polynomial (Polynomial ℂ)) (z y : ℂ)
    (hs : (fiberPoly f z).Separable) (hr : (fiberPoly f z).IsRoot y) :
    (fiberPoly f z).derivative.eval y ≠ 0 := by
  intro h
  obtain ⟨a, b, hab⟩ := hs
  have he := congrArg (Polynomial.eval y) hab
  simp [Polynomial.IsRoot.def.mp hr, h] at he

private theorem root_nonzero (f : Polynomial (Polynomial ℂ))
    (hc : IsNonzeroMonomial (f.coeff 0)) {z y : ℂ}
    (h : (fiberPoly f z).IsRoot y) : y ≠ 0 := by
  rintro rfl
  apply monomial_eval_exp hc z
  change (fiberPoly f z).eval 0 = 0 at h
  rw [← coeff_zero_eq_eval_zero, fiberPoly, coeff_map] at h
  exact h

private theorem fiber_coeff (f : Polynomial (Polynomial ℂ)) (z : ℂ) (j : ℕ) :
    (fiberPoly f z).coeff j = (f.coeff j).eval (Complex.exp z) := by
  simp [fiberPoly]

private theorem eval_exp_bound (p : Polynomial ℂ) (z : ℂ) :
    ‖p.eval (Complex.exp z)‖ ≤
      (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) *
        Real.exp ((p.natDegree : ℝ) * ‖z‖) := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [norm_mul, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  calc
    (i : ℝ) * z.re ≤ (i : ℝ) * ‖z‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (by positivity)
    _ ≤ (p.natDegree : ℝ) * ‖z‖ := by
      have hle : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (norm_nonneg _)

set_option maxHeartbeats 800000 in
private theorem root_growth (f : Polynomial (Polynomial ℂ))
    (hl : IsNonzeroMonomial f.leadingCoeff)
    (hdeg : ∀ z, (fiberPoly f z).natDegree = f.natDegree)
    (hne : ∀ z, fiberPoly f z ≠ 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ z y : ℂ, (fiberPoly f z).IsRoot y → ‖y‖ ≤ Real.exp (A + B * ‖z‖) := by
  obtain ⟨k, c, hc, hl⟩ := hl
  let S := Finset.range f.natDegree
  let D := S.sup fun j => (f.coeff j).natDegree
  let a : ℕ → ℝ := fun j => ∑ i ∈ Finset.range ((f.coeff j).natDegree + 1),
    ‖(f.coeff j).coeff i‖
  let A : ℝ := ∑ j ∈ S, a j
  have ha j : 0 ≤ a j := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => ha j
  refine ⟨A / ‖c‖ + 1, (D : ℝ) + k, by positivity, by positivity, ?_⟩
  intro z y hy
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hlead : (fiberPoly f z).leadingCoeff =
      c * Complex.exp z ^ k := by
    rw [show (fiberPoly f z).leadingCoeff = (fiberPoly f z).coeff f.natDegree by
      rw [← hdeg z, coeff_natDegree], fiber_coeff, coeff_natDegree, hl, eval_monomial]
  have hcoeff : ∀ j ∈ S, ‖(fiberPoly f z).coeff j‖ ≤ A * Real.exp ((D : ℝ) * ‖z‖) := by
    intro j hj
    rw [fiber_coeff]
    refine (eval_exp_bound _ _).trans ?_
    gcongr
    · exact Finset.single_le_sum (fun j _ => ha j) hj
    · exact Finset.le_sup (f := fun j => (f.coeff j).natDegree) hj
  let M : ℝ≥0 := S.sup fun j => ‖(fiberPoly f z).coeff j‖₊
  have hM : (M : ℝ) ≤ A * Real.exp ((D : ℝ) * ‖z‖) := by
    let b : ℝ≥0 := ⟨A * Real.exp ((D : ℝ) * ‖z‖), by positivity⟩
    change M ≤ b
    exact Finset.sup_le fun j hj => hcoeff j hj
  have hy' : ‖y‖ < (cauchyBound (fiberPoly f z) : ℝ) :=
    hy.norm_lt_cauchyBound (hne z)
  have hre : -(k : ℝ) * z.re ≤ (k : ℝ) * ‖z‖ := by
    have hh := mul_le_mul_of_nonneg_left ((neg_le_abs z.re).trans (Complex.abs_re_le_norm z)) (show (0 : ℝ) ≤ k by positivity)
    linarith
  have hx : 1 ≤ Real.exp (((D : ℝ) + k) * ‖z‖) :=
    Real.one_le_exp (by positivity)
  apply hy'.le.trans
  calc
    (cauchyBound (fiberPoly f z) : ℝ) =
        (M : ℝ) / (‖c‖ * Real.exp ((k : ℝ) * z.re)) + 1 := by
      simp only [cauchyBound, hdeg z, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
        coe_nnnorm, hlead, norm_mul, norm_pow, Complex.norm_exp, Real.exp_nat_mul, M, S]
    _ = (M : ℝ) / ‖c‖ * Real.exp (-(k : ℝ) * z.re) + 1 := by
      rw [neg_mul, Real.exp_neg]
      ring
    _ ≤ (A * Real.exp ((D : ℝ) * ‖z‖)) / ‖c‖ *
          Real.exp ((k : ℝ) * ‖z‖) + 1 := by
      apply add_le_add_left
      exact mul_le_mul (div_le_div_of_nonneg_right hM hc'.le) (Real.exp_le_exp.mpr hre)
        (Real.exp_pos _).le (by positivity)
    _ = (A / ‖c‖) * Real.exp (((D : ℝ) + k) * ‖z‖) + 1 := by
      rw [add_mul, Real.exp_add]
      ring
    _ ≤ (A / ‖c‖ + 1) * Real.exp (((D : ℝ) + k) * ‖z‖) := by
      calc
        _ ≤ (A / ‖c‖) * Real.exp (((D : ℝ) + k) * ‖z‖) +
            Real.exp (((D : ℝ) + k) * ‖z‖) := add_le_add_right hx _
        _ = _ := by ring
    _ ≤ Real.exp (A / ‖c‖ + 1 + ((D : ℝ) + k) * ‖z‖) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right
        (le_trans (by linarith : A / ‖c‖ + 1 ≤ (A / ‖c‖ + 1) + 1)
          (Real.add_one_le_exp _)) (Real.exp_pos _).le

private theorem affine_of_re_le {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hb : ∀ z, (g z).re ≤ A + B * ‖z‖) :
    ∃ a : ℂ, ∀ z : ℂ, g z = g 0 + a * z := by
  -- Normalize the exponential by the same radius used in the Cauchy estimate.
  have hbound : Bornology.IsBounded (Set.range (deriv g)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.exp (A + 2 * B + 1), ?_⟩
    rintro _ ⟨z, rfl⟩
    let R := 1 + ‖z‖ + |(g z).re|
    have hr : 0 < R := by dsimp [R]; positivity
    let h : ℂ → ℂ := fun w => Complex.exp ((g w - g z) / (R : ℂ))
    have hh : Differentiable ℂ h := by fun_prop
    have hd : HasDerivAt h (deriv g z / (R : ℂ)) z := by
      have h1 := ((hg z).hasDerivAt.sub_const (g z)).div_const (R : ℂ)
      simpa [h, Function.comp_def, sub_self] using (Complex.hasDerivAt_exp _).comp z h1
    have hs : ∀ w ∈ Metric.sphere z R, ‖h w‖ ≤ Real.exp (A + 2 * B + 1) := by
      intro w hw
      have hw' : ‖w - z‖ = R := by simpa [dist_eq_norm] using hw
      have hzR : ‖z‖ ≤ R := by dsimp [R]; linarith [abs_nonneg (g z).re]
      have habs : -(g z).re ≤ R := by dsimp [R]; linarith [neg_le_abs (g z).re, norm_nonneg z]
      have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg z, abs_nonneg (g z).re]
      have hnorm : ‖w‖ ≤ 2 * R := by
        have ht := norm_add_le (w - z) z
        rw [sub_add_cancel, hw'] at ht
        linarith
      change ‖Complex.exp ((g w - g z) / (R : ℂ))‖ ≤ _
      rw [Complex.norm_exp, Complex.div_ofReal_re, Complex.sub_re, Real.exp_le_exp]
      apply (div_le_iff₀ hr).2
      calc
        (g w).re - (g z).re ≤ A + B * (2 * R) + R := by
          linarith [hb w, mul_le_mul_of_nonneg_left hnorm hB]
        _ ≤ (A + 2 * B + 1) * R := by
          nlinarith [mul_le_mul_of_nonneg_left hR1 hA]
    have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      hh.differentiableOn.diffContOnCl hs
    rw [hd.deriv, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le] at he
    exact (div_le_div_iff_of_pos_right hr).mp he
  refine ⟨deriv g 0, ?_⟩
  have hc : ∀ z, deriv g z = deriv g 0 :=
    fun z => hg.deriv.apply_eq_apply_of_bounded hbound z 0
  have he : ∀ z, HasDerivAt (fun w => g w - deriv g 0 * w) 0 z := by
    intro z
    have H := (hg z).hasDerivAt.sub ((hasDerivAt_id z).const_mul (deriv g 0))
    simpa [Pi.sub_def, hc z] using H
  have hconst : ∀ z, g z - deriv g 0 * z = g 0 - deriv g 0 * 0 := by
    intro z
    exact is_const_of_deriv_eq_zero (fun w => (he w).differentiableAt)
      (fun w => (he w).deriv) z 0
  intro z
  simpa [sub_eq_iff_eq_add] using hconst z

private abbrev RootSpace (f : Polynomial (Polynomial ℂ)) :=
  {p : ℂ × ℂ // rootFun f p = 0}

private def chartFun (f : Polynomial (Polynomial ℂ)) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, rootFun f p)

private theorem rootFun_smooth (f : Polynomial (Polynomial ℂ)) :
    ContDiff ℂ 1 (rootFun f) := by
  have he : rootFun f =
      fun v => ∑ j ∈ Finset.range (f.natDegree + 1),
        (f.coeff j).eval (Complex.exp v.1) * v.2 ^ j := by
    funext v
    rw [rootFun, fiberPoly, eval_map, eval₂_eq_sum_range]
    rfl
  rw [he]
  refine ContDiff.sum fun j _ => ?_
  have hp : ContDiff ℂ 1 (fun x : ℂ => (f.coeff j).eval x) := by
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, eval₂_id] using
      (Polynomial.contDiff_aeval (R := ℂ) (𝕜 := ℂ) (n := 1) (f.coeff j))
  exact (hp.comp (Complex.contDiff_exp.comp contDiff_fst)).mul (contDiff_snd.pow j)

private theorem chart_inverse (f : Polynomial (Polynomial ℂ)) (p : ℂ × ℂ)
    (hs : (fiberPoly f p.1).derivative.eval p.2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      (e : ℂ × ℂ → ℂ × ℂ) = chartFun f ∧ p ∈ e.source ∧
      DifferentiableAt ℂ e.symm (chartFun f p) := by
  let D := fderiv ℂ (rootFun f) p
  have hd : HasFDerivAt (rootFun f) D p :=
    ((rootFun_smooth f).differentiable (by norm_num) p).hasFDerivAt
  have hv : D (0, 1) = (fiberPoly f p.1).derivative.eval p.2 := by
    have h₁ : HasDerivAt (fun y : ℂ => (p.1, y)) ((0, 1) : ℂ × ℂ) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h₂ := hd.comp_hasDerivAt p.2 h₁
    exact h₂.unique ((fiberPoly f p.1).hasDerivAt p.2)
  let L := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod D
  have hL (u v : ℂ) : L (u, v) = (u, u * D (1, 0) + v * D (0, 1)) := by
    have he : (u, v) = u • ((1, 0) : ℂ × ℂ) + v • ((0, 1) : ℂ × ℂ) := by simp
    change (u, D (u, v)) = _
    congr 1
    calc
      D (u, v) = D (u • (1, 0) + v • (0, 1)) := congrArg D he
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        rfl
  have hinj : Function.Injective L := by
    rintro ⟨x, y⟩ ⟨u, v⟩ h
    rw [hL, hL, Prod.mk.injEq] at h
    rcases h with ⟨rfl, h⟩
    have hv' : D (0, 1) ≠ 0 := hv ▸ hs
    simp only [add_right_inj, mul_left_inj' hv'] at h
    simp [h]
  have hsurj : Function.Surjective L := by
    rintro ⟨x, y⟩
    refine ⟨(x, (y - x * D (1, 0)) / D (0, 1)), ?_⟩
    rw [hL, div_mul_cancel₀ _ (hv ▸ hs)]
    simp
  let E := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have he : HasFDerivAt (chartFun f) (E : ℂ × ℂ →L[ℂ] ℂ × ℂ) p := by
    rw [show (E : ℂ × ℂ →L[ℂ] ℂ × ℂ) = L from ContinuousLinearEquiv.coe_ofBijective ..]
    exact (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.prodMk hd
  have hstrict := (contDiff_fst.prodMk (rootFun_smooth f)).contDiffAt.hasStrictFDerivAt' he
    (by norm_num)
  exact ⟨hstrict.toOpenPartialHomeomorph _, hstrict.toOpenPartialHomeomorph_coe,
    hstrict.mem_toOpenPartialHomeomorph_source, hstrict.to_localInverse.differentiableAt⟩

private theorem chart_root (f : Polynomial (Polynomial ℂ))
    (p : RootSpace f) (hs : (fiberPoly f p.val.1).derivative.eval p.val.2 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (RootSpace f) ℂ,
      (e : RootSpace f → ℂ) = (fun v => v.val.1) ∧ p ∈ e.source ∧
      DifferentiableAt ℂ (fun z => (e.symm z).val.2) p.val.1 := by
  classical
  obtain ⟨e, he, hp, hd⟩ := chart_inverse f p.val hs
  have hp' : e p.val = (p.val.1, 0) := by
    rw [he]
    exact Prod.ext rfl p.property
  have he' : ∀ z, (z, (0 : ℂ)) ∈ e.target → rootFun f (e.symm (z, 0)) = 0 := by
    intro z hz
    have H := congrArg Prod.snd (e.right_inv hz)
    rwa [he] at H
  let u : Set ℂ := (fun z : ℂ => (z, (0 : ℂ))) ⁻¹' e.target
  have hu : IsOpen u := e.open_target.preimage (by fun_prop)
  have hpu : p.val.1 ∈ u := by
    change (p.val.1, 0) ∈ e.target
    rw [← hp']
    exact e.map_source hp
  let inv : ℂ → RootSpace f := fun z =>
    if hz : z ∈ u then ⟨e.symm (z, 0), he' z hz⟩ else p
  have hinv : ∀ z ∈ u, (inv z).val = e.symm (z, 0) := by
    intro z hz
    simp [inv, hz]
  let ep : OpenPartialHomeomorph (RootSpace f) ℂ :=
    { toFun := fun v => v.val.1
      invFun := inv
      source := Subtype.val ⁻¹' e.source
      target := u
      map_source' := by
        intro v hv
        have h := e.map_source hv
        simpa [u, he, chartFun, v.property] using h
      map_target' := by
        intro z hz
        change (inv z).val ∈ e.source
        rw [hinv z hz]
        exact e.map_target hz
      left_inv' := by
        intro v hv
        have h : e v.val = (v.val.1, 0) := by
          rw [he]
          exact Prod.ext rfl v.property
        have hzu : v.val.1 ∈ u := by
          change (v.val.1, 0) ∈ e.target
          rw [← h]
          exact e.map_source hv
        apply Subtype.ext
        change (inv v.val.1).val = v.val
        rw [hinv _ hzu, ← h, e.left_inv hv]
      right_inv' := by
        intro z hz
        change (inv z).val.1 = z
        rw [hinv z hz]
        have H := congrArg Prod.fst (e.right_inv hz)
        rwa [he] at H
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := hu
      continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        apply Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
        have hh : ContinuousOn (fun z : ℂ => e.symm (z, 0)) u :=
          e.continuousOn_symm.comp (by fun_prop) (fun _ hz => hz)
        exact hh.congr hinv }
  refine ⟨ep, rfl, hp, ?_⟩
  have h : DifferentiableAt ℂ (fun z : ℂ => (z, (0 : ℂ))) p.val.1 := by fun_prop
  have hd' : DifferentiableAt ℂ e.symm (e p.val) := he.symm ▸ hd
  rw [hp'] at hd'
  have hh : DifferentiableAt ℂ (fun z : ℂ => (e.symm (z, 0)).2) p.val.1 :=
    differentiableAt_snd.comp p.val.1 (hd'.comp p.val.1 h)
  apply hh.congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds hpu] with z hz
  exact congrArg Prod.snd (hinv z hz)

private theorem root_cover (f : Polynomial (Polynomial ℂ))
    (hne : ∀ z, fiberPoly f z ≠ 0)
    (hs : ∀ z y, (fiberPoly f z).IsRoot y → (fiberPoly f z).derivative.eval y ≠ 0)
    {A B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z y, (fiberPoly f z).IsRoot y → ‖y‖ ≤ Real.exp (A + B * ‖z‖)) :
    IsCoveringMap (fun v : RootSpace f => v.val.1) := by
  let π : RootSpace f → ℂ := fun v => v.val.1
  -- The root bound keeps the inverse image of each compact set bounded.
  have hp : IsProperMap π := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨by fun_prop, ?_⟩
    intro K hK
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    let T := {p : ℂ × ℂ | rootFun f p = 0} ∩ Prod.fst ⁻¹' K
    have ht : IsClosed T :=
      (isClosed_singleton.preimage (rootFun_smooth f).continuous).inter
        (hK.isClosed.preimage continuous_fst)
    have hbc : Bornology.IsBounded T := by
      refine isBounded_iff_forall_norm_le.mpr ⟨max C (Real.exp (A + B * C)), ?_⟩
      intro p h
      have h1 := hC _ h.2
      have h2 := hb p.1 p.2 h.1
      rw [Prod.norm_def]
      exact max_le_max h1 (h2.trans (Real.exp_le_exp.mpr
        (add_le_add_right (mul_le_mul_of_nonneg_left h1 hB) _)))
    have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨ht, hbc⟩
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have hset : (Subtype.val : RootSpace f → ℂ × ℂ) '' (π ⁻¹' K) = T := by
      ext p
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.property, hv⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨p, h1⟩, h2, rfl⟩
    rw [hset]
    exact hc
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro z _
    classical
    let rt := (fiberPoly f z).roots.toFinset
    refine (Finset.finite_toSet rt).of_injOn (f := fun p : RootSpace f => p.val.2) ?_ ?_
    · intro p hp
      change p.val.1 = z at hp
      have h := p.property
      change (fiberPoly f p.val.1).IsRoot p.val.2 at h
      rw [hp] at h
      exact Multiset.mem_toFinset.mpr ((mem_roots (hne z)).mpr h)
    · intro a ha b hb hab
      apply Subtype.ext
      exact Prod.ext (ha.trans hb.symm) hab
  · intro p _
    obtain ⟨e, he, hp, _⟩ := chart_root f p (hs _ _ p.property)
    exact ⟨e, hp, he.symm⟩

private theorem exp_affine_derivative (c a z : ℂ) :
    HasDerivAt (fun w : ℂ => c * Complex.exp (a * w)) (c * Complex.exp (a * z) * a) z := by
  have h := (Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)
  simpa [Function.comp_def, mul_assoc] using h.const_mul c

private theorem entire_log {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hne : ∀ z, g z ≠ 0) :
    ∃ l : ℂ → ℂ, Differentiable ℂ l ∧ ∀ z, Complex.exp (l z) = g z := by
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g, hg.continuous⟩ : C(ℂ, ℂ)) (a₀ := 0) (Complex.exp_log (hne 0)) (fun z => hne z)
  have h : ∀ z, Complex.exp (L z) = g z := congrFun hL
  refine ⟨L, fun z => ?_, h⟩
  let hder := Complex.hasStrictDerivAt_exp (L z)
  let inv := hder.localInverse Complex.exp _ _ (Complex.exp_ne_zero (L z))
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← h z]
    exact (hder.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt.differentiableAt
  apply (hinv.comp z (hg z)).congr_of_eventuallyEq
  have hex := L.continuous.continuousAt.eventually
    (hder.eventually_left_inverse (Complex.exp_ne_zero _))
  filter_upwards [hex] with w hw
  change inv (Complex.exp (L w)) = L w at hw
  exact (h w ▸ hw).symm

private theorem section_differentiable (f : Polynomial (Polynomial ℂ))
    (hs : ∀ z y, (fiberPoly f z).IsRoot y → (fiberPoly f z).derivative.eval y ≠ 0)
    (r : C(ℂ, RootSpace f)) (hr : ∀ z, (r z).val.1 = z) :
    Differentiable ℂ (fun z => (r z).val.2) := by
  intro z
  obtain ⟨e, he, hp, hd⟩ := chart_root f (r z) (hs _ _ (r z).property)
  rw [hr z] at hd
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ w in 𝓝 z, r w ∈ e.source :=
    r.continuous.continuousAt (e.open_source.mem_nhds hp)
  filter_upwards [hn] with w hw
  have H := e.left_inv hw
  rw [he] at H
  change e.symm (r w).val.1 = r w at H
  rw [hr w] at H
  exact (congrArg (fun p : RootSpace f => p.val.2) H).symm

private theorem exponential_sections (f : Polynomial (Polynomial ℂ))
    (hs : ∀ z y, (fiberPoly f z).IsRoot y → (fiberPoly f z).derivative.eval y ≠ 0)
    (hn : ∀ z y, (fiberPoly f z).IsRoot y → y ≠ 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ z y, (fiberPoly f z).IsRoot y → ‖y‖ ≤ Real.exp (A + B * ‖z‖))
    (r : C(ℂ, RootSpace f)) (hr : ∀ z, (r z).val.1 = z) :
    ∃ a : ℂ, ∀ z, (r z).val.2 = (r 0).val.2 * Complex.exp (a * z) := by
  have hy z : (fiberPoly f z).IsRoot (r z).val.2 := by
    have H := (r z).property
    change (fiberPoly f (r z).val.1).IsRoot (r z).val.2 at H
    rwa [hr z] at H
  obtain ⟨L, hL, he⟩ := entire_log (section_differentiable f hs r hr) (fun z => hn _ _ (hy z))
  obtain ⟨a, ha⟩ := affine_of_re_le hL hA hB (fun z => by
    apply Real.exp_le_exp.mp
    simpa only [← Complex.norm_exp, he] using hb _ _ (hy z))
  refine ⟨a, fun z => ?_⟩
  rw [← he z, ha z, Complex.exp_add, he 0]

private theorem uniform_scaling (f : Polynomial (Polynomial ℂ))
    (hne : ∀ z, fiberPoly f z ≠ 0)
    (hs : ∀ z y, (fiberPoly f z).IsRoot y → (fiberPoly f z).derivative.eval y ≠ 0)
    (hn : ∀ z y, (fiberPoly f z).IsRoot y → y ≠ 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ z y, (fiberPoly f z).IsRoot y → ‖y‖ ≤ Real.exp (A + B * ‖z‖))
    (hzero : ∃ y, (fiberPoly f 0).IsRoot y) :
    ∃ a : ℂ, ∀ z y : ℂ,
      (fiberPoly f z).IsRoot (Complex.exp (a * z) * y) ↔ (fiberPoly f 0).IsRoot y := by
  let π : RootSpace f → ℂ := fun p => p.val.1
  have hc : IsCoveringMap π := root_cover f hne hs hB hb
  have bridge : ∀ (p : RootSpace f),
      ∃ r : C(ℂ, RootSpace f), (∀ z, π (r z) = z) ∧ r (π p) = p := by
    intro p
    obtain ⟨r, ⟨hr, hp⟩, _⟩ := hc.existsUnique_continuousMap_lifts
      (ContinuousMap.id ℂ) (π p) p rfl
    exact ⟨r, congrFun hp, hr⟩
  obtain ⟨y₀, hy₀⟩ := hzero
  let p₀ : RootSpace f := ⟨(0, y₀), hy₀⟩
  obtain ⟨r, hr, _⟩ := bridge p₀
  obtain ⟨a, ha⟩ := exponential_sections f hs hn hA hB hb r hr
  have props (s : C(ℂ, RootSpace f)) (h : ∀ z, π (s z) = z) :
      ∀ z, (fiberPoly f z).IsRoot (s z).val.2 := by
    intro z
    have H := (s z).property
    change (fiberPoly f (π (s z))).IsRoot (s z).val.2 at H
    rwa [h z] at H
  have same (s : C(ℂ, RootSpace f)) (h : ∀ z, π (s z) = z) :
      ∀ z, (s z).val.2 = (s 0).val.2 * Complex.exp (a * z) := by
    obtain ⟨b, hb'⟩ := exponential_sections f hs hn hA hB hb s h
    suffices a = b by simpa only [← this] using hb'
    by_contra hab
    let c := (s 0).val.2 / (r 0).val.2
    have hr₀ := hn 0 _ (props r hr 0)
    have hc' : c ≠ 0 := div_ne_zero (hn 0 _ (props s h 0)) hr₀
    -- Distinct slopes force the two sections to meet at this point.
    let w := Complex.log c / (a - b)
    have hw : (a - b) * w = Complex.log c := by
      dsimp [w]
      field_simp [sub_ne_zero.mpr hab]
    have he : r w = s w := by
      apply Subtype.ext
      refine Prod.ext ((hr w).trans (h w).symm) ?_
      change (r w).val.2 = (s w).val.2
      rw [ha, hb']
      have hh : a * w = (a - b) * w + b * w := by ring
      rw [hh, hw, Complex.exp_add, Complex.exp_log hc']
      dsimp [c]
      field_simp
    have hu := hc.existsUnique_continuousMap_lifts (ContinuousMap.id ℂ) w (r w) (hr w)
    have hEq : r = s := hu.unique ⟨rfl, funext hr⟩ ⟨he.symm, funext h⟩
    have heq : (fun z : ℂ => (r 0).val.2 * Complex.exp (a * z)) =
        (fun z : ℂ => (r 0).val.2 * Complex.exp (b * z)) := by
      funext z
      rw [← ha z, hEq, hb' z]
    have hder := (exp_affine_derivative (r 0).val.2 a 0).unique
      (heq.symm ▸ exp_affine_derivative (r 0).val.2 b 0)
    simp only [mul_zero, Complex.exp_zero, mul_one] at hder
    exact hab (mul_left_cancel₀ hr₀ hder)
  refine ⟨a, fun z y => ⟨?_, ?_⟩⟩
  · intro hy
    let p : RootSpace f := ⟨(z, Complex.exp (a * z) * y), hy⟩
    obtain ⟨s, h, hsz⟩ := bridge p
    have eq := same s h z
    have hsz' : s z = p := hsz
    rw [hsz'] at eq
    have hy' : y = (s 0).val.2 := by
      apply mul_right_cancel₀ (Complex.exp_ne_zero (a * z))
      simpa [p, mul_comm] using eq
    rw [hy']
    exact props s h 0
  · intro hy
    let p : RootSpace f := ⟨(0, y), hy⟩
    obtain ⟨s, h, hsz⟩ := bridge p
    have hsz' : s 0 = p := hsz
    have eq := same s h z
    rw [hsz'] at eq
    change (s z).val.2 = y * Complex.exp (a * z) at eq
    rw [mul_comm, ← eq]
    exact props s h z

private theorem exponential_eval_coeff {p : Polynomial ℂ} {b c : ℂ}
    (he : ∀ z : ℂ, p.eval (Complex.exp z) = c * Complex.exp (b * z)) :
    ∀ i : ℕ, p.coeff i ≠ 0 → (i : ℂ) = b := by
  let q := X * p.derivative - C b * p
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono ?_
    intro x hx
    have hx' : x ≠ 0 := hx
    let z := Complex.log x
    have hz : Complex.exp z = x := Complex.exp_log hx'
    have hd := ((p.hasDerivAt (Complex.exp z)).comp z (Complex.hasDerivAt_exp z)).unique
      ((funext he).symm ▸ exp_affine_derivative c b z)
    change p.derivative.eval (Complex.exp z) * Complex.exp z =
      c * Complex.exp (b * z) * b at hd
    rw [← he z, hz] at hd
    simp only [IsRoot.def, q, eval_sub, eval_mul, eval_X, eval_C, sub_eq_zero]
    calc
      x * p.derivative.eval x = p.derivative.eval x * x := mul_comm _ _
      _ = p.eval x * b := hd
      _ = b * p.eval x := mul_comm _ _
  intro i hi
  have h := congrArg (fun q : Polynomial ℂ => q.coeff i) hq
  have hX : (X * p.derivative).coeff i = (i : ℂ) * p.coeff i := by
    cases i with
    | zero => simp
    | succ i => simp [coeff_X_mul, coeff_derivative, mul_comm]
  simp only [q, coeff_sub, coeff_C_mul, coeff_zero, hX, sub_eq_zero] at h
  exact mul_right_cancel₀ hi h

private theorem coeff_exponents (f : Polynomial (Polynomial ℂ))
    {k : ℕ} {c : ℂ} (hl : f.leadingCoeff = monomial k c)
    (hdeg : ∀ z, (fiberPoly f z).natDegree = f.natDegree)
    (hne : ∀ z, fiberPoly f z ≠ 0)
    (hsep : ∀ z, (fiberPoly f z).Separable)
    (a : ℂ)
    (ha : ∀ z y : ℂ, (fiberPoly f z).IsRoot (Complex.exp (a * z) * y) ↔
      (fiberPoly f 0).IsRoot y) :
    ∀ i j : ℕ, (f.coeff j).coeff i ≠ 0 →
      (i : ℂ) = (k : ℂ) + ((f.natDegree - j : ℕ) : ℂ) * a := by
  have hlead z : (fiberPoly f z).leadingCoeff = c * Complex.exp ((k : ℂ) * z) := by
    rw [show (fiberPoly f z).leadingCoeff = (fiberPoly f z).coeff f.natDegree by
      rw [← hdeg z, coeff_natDegree], fiber_coeff, coeff_natDegree, hl, eval_monomial,
      Complex.exp_nat_mul]
  have hzEq (z : ℂ) : fiberPoly f z =
      C (Complex.exp ((k : ℂ) * z)) * (fiberPoly f 0).scaleRoots (Complex.exp (a * z)) := by
    let s := Complex.exp (a * z)
    let v := Complex.exp ((k : ℂ) * z)
    let q := C v * (fiberPoly f 0).scaleRoots s
    have hr : q.roots = (fiberPoly f z).roots := by
      rw [show q.roots = (fiberPoly f 0).roots.map (fun y => s * y) by
        rw [show q = C v * (fiberPoly f 0).scaleRoots s by rfl,
          roots_C_mul _ (Complex.exp_ne_zero _),
          roots_scaleRoots _ (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _))]]
      have hN : ((fiberPoly f 0).roots.map (fun y => s * y)).Nodup :=
        (Multiset.nodup_map_iff_of_injective
          (fun _ _ => mul_left_cancel₀ (Complex.exp_ne_zero _))).2 (nodup_roots (hsep 0))
      apply (Multiset.Nodup.ext hN (nodup_roots (hsep z))).2
      intro y
      rw [Multiset.mem_map, mem_roots (hne z)]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (ha z w).mpr ((mem_roots (hne 0)).mp hw)
      · intro hy
        have hw : s * (y / s) = y := by
          rw [mul_comm, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
        refine ⟨y / s, (mem_roots (hne 0)).mpr ((ha z (y / s)).mp ?_), hw⟩
        rwa [show Complex.exp (a * z) * (y / s) = y from hw]
    have hq : q.leadingCoeff = (fiberPoly f z).leadingCoeff := by
      change (C v * (fiberPoly f 0).scaleRoots s).leadingCoeff = _
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_scaleRoots, hlead 0, hlead z]
      simp [v, mul_comm]
    change fiberPoly f z = q
    conv_lhs => rw [(IsAlgClosed.splits (fiberPoly f z)).eq_prod_roots]
    conv_rhs => rw [(IsAlgClosed.splits q).eq_prod_roots, hq, hr]
  intro i j hij
  apply exponential_eval_coeff (p := f.coeff j) (c := (fiberPoly f 0).coeff j) _ i hij
  intro z
  have he := congrArg (fun p : Polynomial ℂ => p.coeff j) (hzEq z)
  simp only [coeff_C_mul, coeff_scaleRoots, hdeg 0] at he
  rw [fiber_coeff] at he
  rw [he, ← Complex.exp_nat_mul]
  rw [← mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

private theorem weighted_from_scaling (f : Polynomial (Polynomial ℂ))
    (hn : 0 < f.natDegree)
    (hconst : IsNonzeroMonomial (f.coeff 0))
    (hlead : IsNonzeroMonomial f.leadingCoeff)
    (hsep : ∀ z, (fiberPoly f z).Separable)
    (a : ℂ)
    (ha : ∀ z y : ℂ, (fiberPoly f z).IsRoot (Complex.exp (a * z) * y) ↔
      (fiberPoly f 0).IsRoot y) :
    IsWeightedHomogeneous f := by
  obtain ⟨l, c, hc, hl⟩ := hlead
  obtain ⟨k, b, hb, hk⟩ := hconst
  have h := coeff_exponents f hl (specialized_degree f ⟨l, c, hc, hl⟩)
    (specialized_ne_zero f ⟨l, c, hc, hl⟩) hsep a ha
  have hk' : (f.coeff 0).coeff k ≠ 0 := by simpa [hk]
  have haa : (k : ℂ) = (l : ℂ) + (f.natDegree : ℂ) * a := by simpa using h k 0 hk'
  refine ⟨(f.natDegree : ℤ), (k : ℤ) - (l : ℤ), (f.natDegree : ℤ) * k, Or.inl (by
    exact_mod_cast hn.ne'), ?_⟩
  intro i j hij
  have hj : j ≤ f.natDegree := by
    by_contra! hh
    exact hij (by rw [coeff_eq_zero_of_natDegree_lt hh, coeff_zero])
  have hij' := h i j hij
  rw [Nat.cast_sub hj] at hij'
  have eqC : (f.natDegree : ℂ) * (i : ℂ) + ((k : ℂ) - (l : ℂ)) * (j : ℂ) =
      (f.natDegree : ℂ) * (k : ℂ) := by
    rw [hij', haa]
    ring
  exact_mod_cast eqC

private theorem weighted_result (f : Polynomial (Polynomial ℂ))
    (hconst : IsNonzeroMonomial (f.coeff 0))
    (hlead : IsNonzeroMonomial f.leadingCoeff)
    (hdisc : IsNonzeroMonomial f.discr) :
    IsWeightedHomogeneous f := by
  by_cases hn : 0 < f.natDegree
  · have hdeg := specialized_degree f hlead
    have hne := specialized_ne_zero f hlead
    have hsep := specialized_separable f hn hlead hdisc
    have hsimple (z y : ℂ) := simple_root f z y (hsep z)
    have hnz (z y : ℂ) := root_nonzero f hconst (z := z) (y := y)
    have h₀ : ∃ y, (fiberPoly f 0).IsRoot y := by
      apply IsAlgClosed.exists_root
      apply ne_of_gt
      rw [← natDegree_pos_iff_degree_pos, hdeg 0]
      exact hn
    obtain ⟨A, B, hA, hB, hb⟩ := root_growth f hlead hdeg hne
    obtain ⟨a, ha⟩ := uniform_scaling f hne
      hsimple hnz hA hB hb h₀
    exact weighted_from_scaling f hn hconst hlead hsep a ha
  · refine ⟨0, 1, 0, Or.inr one_ne_zero, ?_⟩
    intro i j h
    have hj : j = 0 := by
      by_contra hne
      have hh : f.natDegree < j := by omega
      exact h (by rw [coeff_eq_zero_of_natDegree_lt hh, coeff_zero])
    simp [hj]

end
end OMA.S_mo_431454

theorem OMA.rootSolution_mo_431454 : type_of% @OMA.S_mo_431454.main := by
  exact OMA.S_mo_431454.weighted_result

-- Step proof (proverF2u for @YevhenDiachenko0): a direct consequence of the copied root theorem.
theorem OMA.solution : OMA.R_mo_431454_R1.H1 :=
  fun f _ h0 hn hd => OMA.rootSolution_mo_431454 f h0 hn hd
