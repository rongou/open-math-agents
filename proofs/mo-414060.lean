import OMAStatements.S_mo_414060

/- Crux. For every type ι, every nontrivial filter l on ι, every g : SL(2, ℝ),
   every x y : ι → ℍ, and every u : OnePoint ℝ, if g • x i = y i for every i
   and both complex-valued families, included in OnePoint ℂ, tend along l to
   IdealPoint u, then Matrix.SpecialLinearGroup.mapGL ℝ g • u = u. -/

namespace OMA.S_mo_414060

open scoped UpperHalfPlane MatrixGroups unitInterval
open Filter Set Topology

private abbrev projective (g : SL(2, ℝ)) := Matrix.SpecialLinearGroup.mapGL ℝ g

private lemma fixes_limit {ι : Type*} (l : Filter ι) [l.NeBot]
    (g : SL(2, ℝ)) (x y : ι → ℍ) (u : OnePoint ℝ)
    (hxy : ∀ i, g • x i = y i)
    (hx : Tendsto (fun i ↦ ((x i : ℂ) : OnePoint ℂ)) l (𝓝 (IdealPoint u)))
    (hy : Tendsto (fun i ↦ ((y i : ℂ) : OnePoint ℂ)) l (𝓝 (IdealPoint u))) :
    projective g • u = u := by
  have hrel (i : ι) :
      ((g 1 0 : ℂ) * (x i : ℂ) + (g 1 1 : ℂ)) * (y i : ℂ) =
        (g 0 0 : ℂ) * (x i : ℂ) + (g 0 1 : ℂ) := by
    have hn : (g 1 0 : ℂ) * (x i : ℂ) + (g 1 1 : ℂ) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (projective g) (x i)
    rw [← hxy, UpperHalfPlane.coe_specialLinearGroup_apply, Algebra.algebraMap_self_apply,
      Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply,
      mul_comm]
    exact div_mul_cancel₀ _ hn
  cases u with
  | infty =>
    rw [OnePoint.smul_infty_eq_self_iff]
    have invLimit (z : ι → ℍ)
        (hz : Tendsto (fun i ↦ ((z i : ℂ) : OnePoint ℂ)) l (𝓝 (IdealPoint OnePoint.infty))) :
        Tendsto (fun i ↦ (z i : ℂ)⁻¹) l (𝓝 (0 : ℂ)) := by
      have hz' : Tendsto (fun i ↦ (z i : ℂ)) l (coclosedCompact ℂ) := by
        rw [← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
        exact hz
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at hz'
      exact tendsto_inv₀_cobounded.comp hz'
    have hx' := invLimit x hx
    have hy' := invLimit y hy
    have hleft : Tendsto (fun i ↦ (g 1 0 : ℂ) + (g 1 1 : ℂ) * (x i : ℂ)⁻¹) l
        (𝓝 ((g 1 0 : ℂ) + (g 1 1 : ℂ) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hx')
    have hright : Tendsto (fun i ↦ ((g 0 0 : ℂ) + (g 0 1 : ℂ) * (x i : ℂ)⁻¹) * (y i : ℂ)⁻¹) l
        (𝓝 (((g 0 0 : ℂ) + (g 0 1 : ℂ) * 0) * 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hx')).mul hy'
    have heq (i : ι) : (g 1 0 : ℂ) + (g 1 1 : ℂ) * (x i : ℂ)⁻¹ =
        ((g 0 0 : ℂ) + (g 0 1 : ℂ) * (x i : ℂ)⁻¹) * (y i : ℂ)⁻¹ := by
      field_simp [(x i).ne_zero, (y i).ne_zero]
      linear_combination hrel i
    have hzero := tendsto_nhds_unique (hleft.congr heq) hright
    simpa using hzero
  | coe u =>
    have finiteLimit (z : ι → ℍ)
        (hz : Tendsto (fun i ↦ ((z i : ℂ) : OnePoint ℂ)) l (𝓝 (IdealPoint (u : OnePoint ℝ)))) :
        Tendsto (fun i ↦ (z i : ℂ)) l (𝓝 (u : ℂ)) := by
      rw [← OnePoint.comap_coe_nhds, tendsto_comap_iff]
      exact hz
    have hx' := finiteLimit x hx
    have hy' := finiteLimit y hy
    have hleft := ((tendsto_const_nhds (x := (g 1 0 : ℂ))).mul hx').add
      (tendsto_const_nhds (x := (g 1 1 : ℂ))) |>.mul hy'
    have hright := ((tendsto_const_nhds (x := (g 0 0 : ℂ))).mul hx').add
      (tendsto_const_nhds (x := (g 0 1 : ℂ)))
    have hreal : (g 1 0 * u + g 1 1) * u = g 0 0 * u + g 0 1 := by
      exact_mod_cast (tendsto_nhds_unique (hleft.congr hrel) hright)
    rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
    change (Matrix.GeneralLinearGroup.fixpointPolynomial (projective g)).aeval u = 0
    simp only [Matrix.GeneralLinearGroup.fixpointPolynomial, map_sub, map_mul, map_add,
      Polynomial.aeval_X_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self_apply]
    change g 1 0 * u ^ 2 + (g 1 1 - g 0 0) * u - g 0 1 = 0
    linear_combination hreal


private noncomputable def deckMap {S : Type*} {D : Set ℍ} {p : D → S} {g : SL(2, ℝ)}
    (hg : IsDeck p g) : C(D, D) where
  toFun x := ⟨g • x.val, by
    have hmem := mem_image_of_mem (fun z : ℍ ↦ g • z) x.property
    exact (le_of_eq hg.1 : _ ⊆ D) hmem⟩
  continuous_toFun :=
    ((continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)).comp continuous_subtype_val).subtype_mk _

private lemma deckMap_lifts {S : Type*} {D : Set ℍ} {p : D → S} {g : SL(2, ℝ)}
    (hg : IsDeck p g) (x : D) : p (deckMap hg x) = p x :=
  (hg.2 x (deckMap hg x) rfl).symm

private lemma lift_period {S : Type*} [TopologicalSpace S] {D : Set ℍ} {p : D → S}
    (hp : HyperbolicCover p) (α : Curve S) (a : C(ℝ, D)) (ha : Lifts p α a) :
    ∃ g : SL(2, ℝ), IsDeck p g ∧ ∀ t : ℝ, g • (a t).val = (a (t + 1)).val := by
  have hperiod (t : ℝ) : p (a (t + 1)) = p (a t) := by
    rw [ha, ha, AddCircle.coe_add_period]
  obtain ⟨g, hg, h₀⟩ := hp.fiber_orbits (a 0) (a (0 + 1)) (hperiod 0).symm
  have hEq : (fun t ↦ deckMap hg (a t)) = fun t ↦ a (t + 1) :=
    hp.covering.eq_of_comp_eq ((deckMap hg).continuous.comp a.continuous)
      (a.continuous.comp (continuous_id.add continuous_const))
      (funext fun t ↦ (deckMap_lifts hg (a t)).trans (hperiod t).symm)
      0 (Subtype.ext h₀)
  exact ⟨g, hg, fun t ↦ congrArg Subtype.val (congrFun hEq t)⟩

-- Lifting the free homotopy gives conjugate period maps for the two chosen lifts.
private lemma lift_free_homotopy {S : Type*} [TopologicalSpace S] {D : Set ℍ} {p : D → S}
    (hp : HyperbolicCover p) {α β : Curve S} (homotopic : α.Homotopic β)
    {a b : C(ℝ, D)} (ha : Lifts p α a) (hb : Lifts p β b)
    {g : SL(2, ℝ)} (hg : IsDeck p g)
    (hshift : ∀ t : ℝ, g • (a t).val = (a (t + 1)).val) :
    ∃ k : SL(2, ℝ), ∀ t : ℝ,
      (k⁻¹ * g * k) • (b t).val = (b (t + 1)).val := by
  obtain ⟨hom⟩ := homotopic
  let H : C(I × ℝ, S) := hom.toContinuousMap.comp
    (⟨fun z ↦ (z.1, (z.2 : AddCircle (1 : ℝ))),
      continuous_fst.prodMk (continuous_quotient_mk'.comp continuous_snd)⟩ : C(I × ℝ, I × AddCircle (1 : ℝ)))
  have H₀ (t : ℝ) : H (0, t) = p (a t) := by
    change hom (0, (t : AddCircle (1 : ℝ))) = p (a t)
    rw [hom.apply_zero, ha]
  let A := hp.covering.liftHomotopy H a H₀
  have hA (s : I) (t : ℝ) : p (A (s,t)) = H (s,t) :=
    congrFun (hp.covering.liftHomotopy_lifts H a H₀) (s,t)
  have hA₀ (t : ℝ) : A (0,t) = a t := hp.covering.liftHomotopy_zero H a H₀ t
  have hA₁ (t : ℝ) : p (A (1,t)) = p (b t) := by
    rw [hA]
    change hom (1, (t : AddCircle (1 : ℝ))) = p (b t)
    rw [hom.apply_one, hb]
  have hAt (s : I) (t : ℝ) : p (A (s,t+1)) = p (A (s,t)) := by
    rw [hA, hA]
    change hom (s, ((t+1 : ℝ) : AddCircle (1 : ℝ))) = hom (s, (t : AddCircle (1 : ℝ)))
    rw [AddCircle.coe_add_period]
  have hequiv (t : ℝ) : deckMap hg (A (1,t)) = A (1,t+1) := by
    have he : (fun s : I ↦ deckMap hg (A (s,t))) = fun s : I ↦ A (s,t+1) :=
      hp.covering.eq_of_comp_eq
        ((deckMap hg).continuous.comp (A.continuous.comp (continuous_id.prodMk continuous_const)))
        (A.continuous.comp (continuous_id.prodMk continuous_const))
        (funext fun s ↦ (deckMap_lifts hg _).trans (hAt s t).symm) 0
        (by rw [hA₀, hA₀]; exact Subtype.ext (hshift t))
    exact congrFun he 1
  obtain ⟨k, hk, hkb⟩ := hp.fiber_orbits (b 0) (A (1,0)) (hA₁ 0).symm
  have he : (fun t ↦ deckMap hk (b t)) = fun t ↦ A (1,t) :=
    hp.covering.eq_of_comp_eq ((deckMap hk).continuous.comp b.continuous)
      (A.continuous.comp (continuous_const.prodMk continuous_id))
      (funext fun t ↦ (deckMap_lifts hk _).trans (hA₁ t).symm) 0 (Subtype.ext hkb)
  have hkb' (t : ℝ) : k • (b t).val = (A (1,t)).val := congrArg Subtype.val (congrFun he t)
  refine ⟨k, fun t ↦ ?_⟩
  have hstep : g • (A (1,t)).val = (A (1,t+1)).val := congrArg Subtype.val (hequiv t)
  rw [mul_smul, mul_smul, hkb', hstep, ← hkb', inv_smul_smul]


private lemma projective_infty (g : SL(2, ℝ)) :
    projective g • (OnePoint.infty : OnePoint ℝ) =
      if g 1 0 = 0 then OnePoint.infty else (↑(g 0 0 / g 1 0) : OnePoint ℝ) :=
  OnePoint.smul_infty_eq_ite _

private lemma projective_coe (g : SL(2, ℝ)) (x : ℝ) :
    projective g • (x : OnePoint ℝ) =
      if g 1 0 * x + g 1 1 = 0 then OnePoint.infty
      else (↑((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)) : OnePoint ℝ) :=
  OnePoint.smul_some_eq_ite

private lemma endpoints_coordinates (u v : OnePoint ℝ) (huv : u ≠ v) :
    ∃ q : SL(2, ℝ), projective q • (OnePoint.infty : OnePoint ℝ) = u ∧
      projective q • ((0 : ℝ) : OnePoint ℝ) = v := by
  cases u with
  | infty =>
    cases v with
    | infty => exact (huv rfl).elim
    | coe y =>
      let q : SL(2, ℝ) := ⟨!![1, y; 0, 1], by simp [Matrix.det_fin_two_of]⟩
      refine ⟨q, ?_, ?_⟩
      · rw [projective_infty]
        change (if (0 : ℝ) = 0 then _ else _) = _
        simp
      · rw [projective_coe]
        change (if (0 : ℝ) * 0 + 1 = 0 then _ else (↑((1 * 0 + y) / (0 * 0 + 1)) : OnePoint ℝ)) = _
        simp
  | coe x =>
    cases v with
    | infty =>
      let q : SL(2, ℝ) := ⟨!![x, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
      refine ⟨q, ?_, ?_⟩
      · rw [projective_infty]
        change (if (1 : ℝ) = 0 then _ else (↑(x / 1) : OnePoint ℝ)) = _
        simp
      · rw [projective_coe]
        change (if (1 : ℝ) * 0 + 0 = 0 then _ else _) = _
        simp
    | coe y =>
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ huv (congrArg ((↑) : ℝ → OnePoint ℝ) h)
      let q : SL(2, ℝ) := ⟨!![x, y / (x - y); 1, 1 / (x - y)], by
        rw [Matrix.det_fin_two_of]
        field_simp⟩
      refine ⟨q, ?_, ?_⟩
      · rw [projective_infty]
        change (if (1 : ℝ) = 0 then _ else (↑(x / 1) : OnePoint ℝ)) = _
        simp
      · rw [projective_coe]
        change (if (1 : ℝ) * 0 + 1 / (x - y) = 0 then _
          else (↑((x * 0 + y / (x - y)) / (1 * 0 + 1 / (x - y))) : OnePoint ℝ)) = _
        simp [hxy]

private lemma diagonal_of_fixes (g : SL(2, ℝ))
    (hi : projective g • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty)
    (hz : projective g • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) :
    g 1 0 = 0 ∧ g 0 1 = 0 := by
  refine ⟨OnePoint.smul_infty_eq_self_iff.mp hi, ?_⟩
  have h := Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff.mpr hz
  have hh : -g 0 1 = 0 := by
    simpa [Matrix.GeneralLinearGroup.fixpointPolynomial] using h
  exact neg_eq_zero.mp hh

private lemma normalize_fixes (q g : SL(2, ℝ)) {u w : OnePoint ℝ}
    (hq : projective q • w = u) (hg : projective g • u = u) :
    projective (q⁻¹ * g * q) • w = w := by
  simp only [projective, map_mul, map_inv, mul_smul] at *
  rw [hq, hg, ← hq, inv_smul_smul]

private lemma trace_conjugate (q g : SL(2, ℝ)) :
    (q⁻¹ * g * q).val.trace = g.val.trace := by
  change Matrix.trace ((q⁻¹).val * g.val * q.val) = _
  rw [Matrix.trace_mul_comm ((q⁻¹).val * g.val), ← Matrix.mul_assoc]
  change Matrix.trace ((q * q⁻¹).val * g.val) = _
  simp

private lemma diagonal_det (g : SL(2, ℝ)) (hg : g 1 0 = 0 ∧ g 0 1 = 0) :
    g 0 0 * g 1 1 = 1 := by
  have h := g.prop
  rw [Matrix.det_fin_two] at h
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at h
  simpa [hg.1, hg.2] using h

private lemma diagonal_eq_or_inv (g h : SL(2, ℝ))
    (hg : g 1 0 = 0 ∧ g 0 1 = 0) (hh : h 1 0 = 0 ∧ h 0 1 = 0)
    (htrace : h.val.trace = g.val.trace) : h = g ∨ h = g⁻¹ := by
  have hsum : h 0 0 + h 1 1 = g 0 0 + g 1 1 := by
    simpa only [Matrix.trace_fin_two] using htrace
  have hprod := (diagonal_det g hg).trans (diagonal_det h hh).symm
  have hroot : (g 0 0 - h 0 0) * (g 0 0 - h 1 1) = 0 := by
    linear_combination -g 0 0 * hsum - hprod
  rcases mul_eq_zero.mp hroot with he | he
  · have h₀ := sub_eq_zero.mp he
    have h₁ : h 1 1 = g 1 1 := by linarith
    left
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact h₀.symm
    · exact hh.2.trans hg.2.symm
    · exact hh.1.trans hg.1.symm
    · exact h₁
  · have h₁ := sub_eq_zero.mp he
    have h₀ : h 0 0 = g 1 1 := by linarith
    right
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hinv : (g⁻¹).val = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := Matrix.adjugate_fin_two g.val
    change h i j = (g⁻¹).val i j
    rw [hinv]
    fin_cases i <;> fin_cases j
    · exact h₀
    · simpa [hg.2] using hh.2
    · simpa [hg.1] using hh.1
    · exact h₁.symm

private lemma diagonal_hyperbolic (g : SL(2, ℝ))
    (hg : g 1 0 = 0 ∧ g 0 1 = 0) (z : ℍ) (hm : g • z ≠ z) : g.val.IsHyperbolic := by
  have hd := diagonal_det g hg
  have hne : g 0 0 ≠ g 1 1 := by
    intro he
    have hn : g 1 1 ≠ 0 := by
      intro hz
      simp [hz] at hd
    apply hm
    rw [← UpperHalfPlane.coe_inj, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self_apply, he, hg.1, hg.2, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
    rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hn)]
  have hpos : 0 < (g 0 0 - g 1 1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  rw [Matrix.IsHyperbolic, Matrix.discr_fin_two, Matrix.trace_fin_two, g.prop]
  change 0 < (g 0 0 + g 1 1)^2 - 4 * 1
  nlinarith only [hpos, hd]

-- Conjugating the common endpoints to infinity and zero makes both period maps diagonal.
private lemma compare_endpoints (g k : SL(2, ℝ)) (u v : OnePoint ℝ) (huv : u ≠ v)
    (hgu : projective g • u = u) (hgv : projective g • v = v)
    (hku : projective (k⁻¹ * g * k) • u = u) (hkv : projective (k⁻¹ * g * k) • v = v)
    (z : ℍ) (hm : g • z ≠ z) :
    g.val.IsHyperbolic ∧ (k⁻¹ * g * k = g ∨ k⁻¹ * g * k = g⁻¹) := by
  obtain ⟨q, hqi, hqz⟩ := endpoints_coordinates u v huv
  let G := q⁻¹ * g * q
  let K := k⁻¹ * g * k
  let H := q⁻¹ * K * q
  have hG := diagonal_of_fixes G (normalize_fixes q g hqi hgu) (normalize_fixes q g hqz hgv)
  have hH := diagonal_of_fixes H (normalize_fixes q K hqi hku) (normalize_fixes q K hqz hkv)
  have hmove : G • (q⁻¹ • z) ≠ q⁻¹ • z := by
    intro he
    apply hm
    apply (MulAction.injective (q⁻¹ : SL(2, ℝ)))
    simpa [G, mul_smul] using he
  have hGhyper := diagonal_hyperbolic G hG (q⁻¹ • z) hmove
  have htrG : G.val.trace = g.val.trace := trace_conjugate q g
  have htrH : H.val.trace = g.val.trace := (trace_conjugate q K).trans (trace_conjugate k g)
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.IsHyperbolic, Matrix.discr_fin_two, htrG, G.prop, g.prop] using hGhyper
  · rcases diagonal_eq_or_inv G H hG hH (htrH.trans htrG.symm) with he | he
    · left
      simpa [G, H, K, mul_assoc] using congrArg (fun m : SL(2, ℝ) ↦ q * m * q⁻¹) he
    · right
      simpa [G, H, K, mul_assoc] using congrArg (fun m : SL(2, ℝ) ↦ q * m * q⁻¹) he


private lemma period_fixes_ends {D : Set ℍ} {a : C(ℝ, D)} {g : SL(2, ℝ)}
    {u v : OnePoint ℝ} (ends : HasEnds a u v)
    (hshift : ∀ t : ℝ, g • (a t).val = (a (t + 1)).val) :
    projective g • u = u ∧ projective g • v = v := by
  refine ⟨fixes_limit atBot g (fun t ↦ (a t).val) (fun t ↦ (a (t + 1)).val) u hshift ends.1 ?_,
    fixes_limit atTop g (fun t ↦ (a t).val) (fun t ↦ (a (t + 1)).val) v hshift ends.2 ?_⟩
  · exact ends.1.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id)
  · exact ends.2.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)

private lemma period_moves {D : Set ℍ} {a : C(ℝ, D)} {g : SL(2, ℝ)}
    {u v : OnePoint ℝ} (ends : HasEnds a u v)
    (hshift : ∀ t : ℝ, g • (a t).val = (a (t + 1)).val) :
    g • (a 0).val ≠ (a 0).val := by
  intro he
  have hn (n : ℕ) : (a (n : ℝ)).val = (a 0).val := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← hshift, ih, he]
  have hc : (fun n : ℕ ↦ (((a (n : ℝ)).val : ℂ) : OnePoint ℂ)) =
      fun _ ↦ (((a 0).val : ℂ) : OnePoint ℂ) := funext fun n ↦ by rw [hn]
  have hl : Tendsto (fun n : ℕ ↦ (((a (n : ℝ)).val : ℂ) : OnePoint ℂ)) atTop (𝓝 (IdealPoint v)) :=
    ends.2.comp tendsto_natCast_atTop_atTop
  rw [hc] at hl
  have heq := tendsto_nhds_unique tendsto_const_nhds hl
  cases v with
  | infty => simp [IdealPoint] at heq
  | coe x =>
    have hx : ((a 0).val : ℂ) = (x : ℂ) := by simpa [IdealPoint] using heq
    exact (a 0).val.im_ne_zero (by simpa using congrArg Complex.im hx)

end OMA.S_mo_414060

open OMA.S_mo_414060
open scoped UpperHalfPlane MatrixGroups

theorem OMA.solution : type_of% @OMA.S_mo_414060.main := by
  intro S _ _ D p hp α β _ _ _ _ homotopic _ a b ha hb u v huv ends_a ends_b
  obtain ⟨g, hg, hshift⟩ := lift_period hp α a ha
  obtain ⟨k, hk⟩ := lift_free_homotopy hp homotopic ha hb hg hshift
  have hga := period_fixes_ends ends_a hshift
  have hgb : projective (k⁻¹ * g * k) • u = u ∧ projective (k⁻¹ * g * k) • v = v := by
    rcases ends_b with he | he
    · exact period_fixes_ends he hk
    · have h := period_fixes_ends he hk
      exact ⟨h.2, h.1⟩
  obtain ⟨hyp, heq⟩ := compare_endpoints g k u v huv hga.1 hga.2 hgb.1 hgb.2
    (a 0).val (period_moves ends_a hshift)
  refine ⟨g, hyp, hg, ⟨1, one_ne_zero, hshift⟩, ?_⟩
  rcases heq with he | he
  · rw [he] at hk
    exact ⟨1, one_ne_zero, hk⟩
  · rw [he] at hk
    refine ⟨-1, by norm_num, fun t ↦ ?_⟩
    have h := hk (t - 1)
    rw [sub_add_cancel] at h
    calc
      g • (b t).val = g • (g⁻¹ • (b (t - 1)).val) := congrArg (fun z : ℍ ↦ g • z) h.symm
      _ = (b (t + -1)).val := by rw [smul_inv_smul, sub_eq_add_neg]
