import OMAStatements.S_mo_357957

/- Crux: for every d : ℕ and f : OMA.S_mo_357957.SmoothPerm d,
if LipschitzWith (1 / 2) (fun x => f.val x - x), then for every
s : Finset (Fin d) there exists h : OMA.S_mo_357957.SmoothPerm d such that
for every x : Fin d → ℝ and i : Fin d,
h.val x i = if i ∈ s then f.val x i else x i. -/

open OMA.S_mo_357957
open scoped ContDiff

private theorem perturbation_antilipschitz {E : Type*} [NormedAddCommGroup E]
    {u : E → E} (hu : LipschitzWith (1 / 2) u) :
    AntilipschitzWith 2 (fun x => x + u x) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have h := hu.dist_le_mul x y
  simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
  have htri : ‖x - y‖ ≤ ‖(x + u x) - (y + u y)‖ + ‖u x - u y‖ := calc
    ‖x - y‖ = ‖((x + u x) - (y + u y)) - (u x - u y)‖ := by
      congr 1
      abel
    _ ≤ _ := norm_sub_le _ _
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  linarith

private theorem perturbation_bijective {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : E → E} (hu : LipschitzWith (1 / 2) u) :
    Function.Bijective (fun x => x + u x) := by
  refine ⟨(perturbation_antilipschitz hu).injective, ?_⟩
  intro y
  have hcon : ContractingWith (1 / 2) (fun x => y - u x) := by
    refine ⟨by norm_num, ?_⟩
    simpa using (LipschitzWith.const y).sub hu
  obtain ⟨x, hx, _⟩ := hcon.exists_fixedPoint 0 (edist_ne_top _ _)
  change y - u x = x at hx
  exact ⟨x, (eq_sub_iff_add_eq.mp hx.symm)⟩

private theorem smooth_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : E → E} (hu : ContDiff ℝ ∞ u)
    (hlip : LipschitzWith (1 / 2) u) :
    ∃ e : Equiv.Perm E, (∀ x, e x = x + u x) ∧ ContDiff ℝ ∞ (⇑e) ∧
      ContDiff ℝ ∞ (⇑e⁻¹) := by
  let e : Equiv.Perm E := Equiv.ofBijective _ (perturbation_bijective hlip)
  have hc : ContDiff ℝ ∞ (⇑e) := contDiff_id.add hu
  let homeo : E ≃ₜ E :=
    { toEquiv := e
      continuous_toFun := hc.continuous
      continuous_invFun := ((perturbation_antilipschitz hlip).to_rightInverse
        e.right_inv).continuous }
  have hderivLip (x : E) : LipschitzWith (1 / 2) (⇑(fderiv ℝ u x)) :=
    (fderiv ℝ u x).lipschitz.weaken (norm_fderiv_le_of_lipschitz ℝ hlip)
  let L (x : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + fderiv ℝ u x
  have hL (x : E) : Function.Bijective (⇑(L x)) :=
    perturbation_bijective (hderivLip x)
  let D (x : E) : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective (L x) (LinearMap.ker_eq_bot.mpr (hL x).1)
      (LinearMap.range_eq_top.mpr (hL x).2)
  have hD (x : E) : HasFDerivAt (⇑homeo) ((D x).toContinuousLinearMap) x :=
    (hasFDerivAt_id x).add ((hu.differentiable (by simp) x).hasFDerivAt)
  exact ⟨e, fun _ => rfl, hc, homeo.contDiff_symm hD hc⟩

private theorem coordinate_replacement {d : ℕ} (f : SmoothPerm d)
    (hf : LipschitzWith (1 / 2) (fun x => f.val x - x)) (s : Finset (Fin d)) :
    ∃ h : SmoothPerm d, ∀ (x : Fin d → ℝ) (i : Fin d),
      h.val x i = if i ∈ s then f.val x i else x i := by
  let u (x : Fin d → ℝ) (i : Fin d) := if i ∈ s then f.val x i - x i else 0
  have hu : ContDiff ℝ ∞ u := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i ∈ s
    · simpa [u, hi] using
        (((contDiff_apply ℝ ℝ i).comp f.property.1).sub (contDiff_apply ℝ ℝ i) :
          ContDiff ℝ ∞ (fun x => f.val x i - x i))
    · simpa [u, hi] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin d → ℝ => (0 : ℝ)))
  have hlip : LipschitzWith (1 / 2) u := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).mpr
    intro i
    by_cases hi : i ∈ s
    · simpa [u, hi] using
        (dist_le_pi_dist (f.val x - x) (f.val y - y) i).trans (hf.dist_le_mul x y)
    · simp [u, hi]
  obtain ⟨e, he, hforward, hback⟩ := smooth_perturbation hu hlip
  refine ⟨⟨e, hforward, hback⟩, ?_⟩
  intro x i
  change e x i = _
  rw [he]
  by_cases hi : i ∈ s <;> simp [u, hi]

theorem OMA.solution : type_of% @OMA.S_mo_357957.main := by
  intro d _ _ X hcoord happrox
  classical
  let H := (Subgroup.closure X).topologicalClosure
  have hcoord' (i : Fin d) (e : SmoothPerm d) (he : ChangesOnly i e) : e ∈ H :=
    hcoord i e he
  have hsmall (p : SmoothPerm d)
      (hp : LipschitzWith (1 / 2) (fun x => p.val x - x)) : p ∈ H := by
    choose h hh using coordinate_replacement p hp
    have hmem (s : Finset (Fin d)) : h s ∈ H := by
      induction s using Finset.induction_on with
      | empty =>
        have he : h ∅ = 1 := by
          apply Subtype.ext
          apply Equiv.ext
          intro x
          funext i
          simpa using hh ∅ x i
        rw [he]
        exact H.one_mem
      | @insert i s hi ih =>
        let e := h (insert i s) * (h s)⁻¹
        have he : ChangesOnly i e := by
          intro x j hj
          let y := (h s).val⁻¹ x
          have hy : (h s).val y = x := by simp [y]
          change (h (insert i s)).val y j = x j
          rw [hh (insert i s), ← hy, hh s]
          simp [hj]
        have hm := H.mul_mem (hcoord' i e he) ih
        simpa [e, mul_assoc] using hm
    have hu : h Finset.univ = p := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      funext i
      simpa using hh Finset.univ x i
    rw [← hu]
    exact hmem Finset.univ
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_forall
  intro f
  obtain ⟨g, hg, hfg⟩ := happrox f
  have hm := H.mul_mem (hsmall (f * g⁻¹) hfg) (subset_closure hg : g ∈ H)
  change f ∈ H
  simpa [mul_assoc] using hm
