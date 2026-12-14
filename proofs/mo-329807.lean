import OMAStatements.S_mo_329807

/- Crux. For every A : Type with [Field A], [Algebra ℚ A], and [IsAlgClosure ℚ A],
   ∀ z : A ≃ₐ[ℚ] A, (∀ g : A ≃ₐ[ℚ] A, g * z = z * g) → z = 1. -/

open scoped ComplexConjugate

noncomputable section

private abbrev ComplexAlgebraic := ↥(algebraicClosure ℚ ℂ)
private abbrev complexEmbedding : ComplexAlgebraic →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val

local instance : IsAlgClosure ℚ ComplexAlgebraic :=
  algebraicClosure.isAlgClosure (F := ℚ) (E := ℂ)

private lemma eq_of_embedding_eq {x y : ComplexAlgebraic}
    (h : complexEmbedding x = complexEmbedding y) : x = y :=
  Subtype.ext h

private def conjugation : ComplexAlgebraic ≃ₐ[ℚ] ComplexAlgebraic :=
  (Complex.conjAe.restrictScalars ℚ).restrictNormal ComplexAlgebraic

private lemma embedding_conjugation (x : ComplexAlgebraic) :
    complexEmbedding (conjugation x) = conj (complexEmbedding x) :=
  AlgEquiv.restrictNormal_apply (algebraicClosure ℚ ℂ)
    (Complex.conjAe.restrictScalars ℚ) x

private lemma conjugation_involutive (x : ComplexAlgebraic) : conjugation (conjugation x) = x := by
  apply eq_of_embedding_eq
  rw [embedding_conjugation, embedding_conjugation, starRingEnd_self_apply]

private lemma conjugation_fixed_iff (x : ComplexAlgebraic) :
    conjugation x = x ↔ ((complexEmbedding x).re : ℂ) = complexEmbedding x := by
  rw [← Complex.conj_eq_iff_re, ← embedding_conjugation]
  exact ⟨congrArg complexEmbedding, eq_of_embedding_eq⟩

private lemma exists_real_square_root {x : ComplexAlgebraic}
    (hx : conjugation x = x) (h : 0 ≤ (complexEmbedding x).re) :
    ∃ y : ComplexAlgebraic, conjugation y = y ∧ y ^ 2 = x := by
  let b : ℂ := (Real.sqrt (complexEmbedding x).re : ℝ)
  have hb : b ^ 2 = complexEmbedding x := by
    rw [← (conjugation_fixed_iff x).mp hx]
    simpa [b, ← Complex.ofReal_pow] using
      congrArg Complex.ofReal (Real.sq_sqrt h)
  have ib : IsIntegral ℚ b := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hb]
    exact (mem_algebraicClosure_iff.mp x.2).isIntegral
  let y : ComplexAlgebraic := ⟨b, mem_algebraicClosure_iff.mpr ib.isAlgebraic⟩
  refine ⟨y, eq_of_embedding_eq ?_, eq_of_embedding_eq ?_⟩
  · rw [embedding_conjugation]
    exact Complex.conj_ofReal _
  · rw [map_pow]
    exact hb

private lemma fixes_real {z : ComplexAlgebraic ≃ₐ[ℚ] ComplexAlgebraic}
    (hzc : conjugation * z = z * conjugation) (x : ComplexAlgebraic)
    (hx : conjugation x = x) : z x = x := by
  have stable (u : ComplexAlgebraic) (hu : conjugation u = u) : conjugation (z u) = z u := by
    have he := DFunLike.congr_fun hzc u
    simpa only [AlgEquiv.mul_apply, hu] using he
  -- Nonnegative real algebraic elements are squares of real algebraic elements.
  have nonneg (u : ComplexAlgebraic) (hu : conjugation u = u) (hp : 0 ≤ (complexEmbedding u).re) :
      0 ≤ (complexEmbedding (z u)).re := by
    obtain ⟨v, hv, rfl⟩ := exists_real_square_root hu hp
    have h := (conjugation_fixed_iff (z v)).mp (stable v hv)
    rw [map_pow, map_pow, ← h, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  have hre : (complexEmbedding (z x)).re = (complexEmbedding x).re := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · obtain ⟨q, hqz, hqx⟩ := exists_rat_btwn hlt
      let t := algebraMap ℚ ComplexAlgebraic q
      have ht : complexEmbedding t = (q : ℂ) := complexEmbedding.commutes q
      have hzq : z t = t := z.commutes q
      have h := nonneg (x - t) (by rw [map_sub, hx, conjugation.commutes])
        (by simpa [map_sub, Complex.sub_re, ht] using hqx.le)
      simp only [map_sub, hzq, Complex.sub_re, ht, Complex.ratCast_re, sub_nonneg] at h
      exact (not_le_of_gt hqz) h
    · obtain ⟨q, hqx, hqz⟩ := exists_rat_btwn hgt
      let t := algebraMap ℚ ComplexAlgebraic q
      have ht : complexEmbedding t = (q : ℂ) := complexEmbedding.commutes q
      have hzq : z t = t := z.commutes q
      have h := nonneg (t - x) (by rw [map_sub, hx, conjugation.commutes])
        (by simpa [map_sub, Complex.sub_re, ht] using hqx.le)
      simp only [map_sub, hzq, Complex.sub_re, ht, Complex.ratCast_re, sub_nonneg] at h
      exact (not_le_of_gt hqz) h
  apply eq_of_embedding_eq
  rw [← (conjugation_fixed_iff (z x)).mp (stable x hx), ← (conjugation_fixed_iff x).mp hx, hre]

private lemma central_complex (z : ComplexAlgebraic ≃ₐ[ℚ] ComplexAlgebraic)
    (hz : ∀ g : ComplexAlgebraic ≃ₐ[ℚ] ComplexAlgebraic, g * z = z * g) : z = 1 := by
  have fix (x : ComplexAlgebraic) (hx : conjugation x = x) : z x = x := fixes_real (hz conjugation) x hx
  have hpos_sqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hsqrt
  have hbr : IsIntegral ℚ ((Real.sqrt 2 : ℝ) : ℂ) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hb]
    exact isIntegral_natCast 2
  let a : ComplexAlgebraic := ⟨_, mem_algebraicClosure_iff.mpr hbr.isAlgebraic⟩
  have ha : complexEmbedding a = (Real.sqrt 2 : ℝ) := rfl
  have hac : conjugation a = a := by
    apply eq_of_embedding_eq
    rw [embedding_conjugation, ha]
    exact Complex.conj_ofReal _
  have ha2 : a ^ 2 = 2 := by
    apply eq_of_embedding_eq
    change complexEmbedding (a ^ 2) = complexEmbedding (2 : ComplexAlgebraic)
    simpa only [map_pow, ha, map_ofNat] using hb
  obtain ⟨g, hg⟩ : ∃ g : ComplexAlgebraic ≃ₐ[ℚ] ComplexAlgebraic, g a ≠ a := by
    by_contra hn
    push Not at hn
    obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a).2 hn
    have hqr := congrArg (fun x : ComplexAlgebraic => (complexEmbedding x).re) hq
    have ht : complexEmbedding (algebraMap ℚ ComplexAlgebraic q) = (q : ℂ) := complexEmbedding.commutes q
    simp only [ht, ha, Complex.ratCast_re, Complex.ofReal_re] at hqr
    exact irrational_sqrt_two ⟨q, hqr⟩
  have hga : g a = -a := by
    have h : (g a) ^ 2 = a ^ 2 := by rw [← map_pow, ha2, map_ofNat]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left hg
  -- This conjugate of the real fourth root has square equal to the negative square root of 2.
  obtain ⟨y, hyc, hy2⟩ := exists_real_square_root hac (by simpa [ha] using hpos_sqrt.le)
  let u := g y
  have hu2 : u ^ 2 = -a := by rw [show u = g y from rfl, ← map_pow, hy2, hga]
  have huf : z u = u := by
    have he := DFunLike.congr_fun (hz g) y
    simpa only [AlgEquiv.mul_apply, fix y hyc, u] using he.symm
  have huc : conjugation u = -u := by
    have h : (conjugation u) ^ 2 = u ^ 2 := by rw [← map_pow, hu2, map_neg, hac]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left ?_
    intro hreal
    have hi : (complexEmbedding u).re ^ 2 = -Real.sqrt 2 := by
      have he := congrArg Complex.re (congrArg complexEmbedding hu2)
      simp only [map_pow, map_neg, ha, Complex.neg_re, Complex.ofReal_re] at he
      rwa [← (conjugation_fixed_iff u).mp hreal, ← Complex.ofReal_pow, Complex.ofReal_re] at he
    nlinarith [sq_nonneg (complexEmbedding u).re]
  have hune : u ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0), eq_comm, neg_eq_zero] at hu2
    have he := congrArg complexEmbedding hu2
    rw [ha, map_zero] at he
    exact hpos_sqrt.ne' (Complex.ofReal_eq_zero.mp he)
  apply AlgEquiv.ext
  intro x
  -- The sum and the scaled difference are both real.
  have h1 := fix (x + conjugation x) (by rw [map_add, conjugation_involutive, add_comm])
  have h2 := fix (u * (x - conjugation x)) (by
    rw [map_mul, map_sub, conjugation_involutive, huc]
    ring)
  rw [map_mul, huf, mul_right_inj' hune] at h2
  simp only [map_add, map_sub] at h1 h2
  change z x = x
  linear_combination (h1 + h2) / 2

private lemma central_trivial (A : Type) [Field A] [Algebra ℚ A] [IsAlgClosure ℚ A]
    (z : A ≃ₐ[ℚ] A) (hz : ∀ g : A ≃ₐ[ℚ] A, g * z = z * g) : z = 1 := by
  let e := (IsAlgClosure.equiv ℚ A ComplexAlgebraic).autCongr
  apply e.injective
  change e z = e 1
  rw [map_one]
  apply central_complex
  intro g
  obtain ⟨f, rfl⟩ := e.surjective g
  rw [← map_mul, ← map_mul, hz f]

end

open OMA.S_mo_329807

private theorem abelianSeries_iff {H : Type} [Group H] (n : ℕ) :
    HasAbelianSeries H n ↔ derivedSeries H n = ⊥ := by
  constructor
  · rintro ⟨S, hzero, hend, _, hstep⟩
    have hle (i : ℕ) : derivedSeries H i ≤ S i := by
      induction i with
      | zero => rw [derivedSeries_zero, hzero]
      | succ i hi =>
        rw [derivedSeries_succ]
        exact (Subgroup.commutator_mono hi hi).trans (hstep i)
    exact le_bot_iff.mp (hend ▸ hle n)
  · intro h
    exact ⟨derivedSeries H, derivedSeries_zero H, h, derivedSeries_antitone H,
      fun i => (derivedSeries_succ H i).ge⟩

section Towers

variable {A : Type} [Field A] [Algebra ℚ A] [IsAlgClosure ℚ A]

local instance (E : IntermediateField ℚ A) : Algebra ℚ E := E.algebra'

private theorem fixedField_iSup (H : Subgroup (A ≃ₐ[ℚ] A)) [H.Normal]
    (P : FiniteGaloisIntermediateField ℚ A → Prop)
    (hP : ∀ E, P E ↔ H ≤ E.toIntermediateField.fixingSubgroup) :
    IntermediateField.fixedField H =
      ⨆ E : FiniteGaloisIntermediateField ℚ A, ⨆ _ : P E, E.toIntermediateField := by
  apply le_antisymm
  · intro x hx
    let E := FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set A)
    have hE : E.toIntermediateField ≤ IntermediateField.fixedField H := by
      dsimp only [E]
      rw [FiniteGaloisIntermediateField.adjoin_val]
      exact IntermediateField.normalClosure_le_iff_of_normal.mpr
        (IntermediateField.adjoin_simple_le_iff.mpr hx)
    have hPE : P E := (hP E).mpr ((IntermediateField.le_iff_le H _).mp hE)
    have hle : E.toIntermediateField ≤
        ⨆ F : FiniteGaloisIntermediateField ℚ A, ⨆ _ : P F, F.toIntermediateField :=
      le_iSup_of_le E (le_iSup (fun _ : P E => E.toIntermediateField) hPE)
    exact hle (FiniteGaloisIntermediateField.subset_adjoin ℚ {x} (Set.mem_singleton x))
  · refine iSup_le fun E => iSup_le fun hE => ?_
    exact (IntermediateField.le_iff_le H _).mpr ((hP E).mp hE)

private theorem fixingSubgroup_closure (H : Subgroup (A ≃ₐ[ℚ] A)) :
    (IntermediateField.fixedField H).fixingSubgroup = H.topologicalClosure := by
  have hH : H ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    (IntermediateField.le_iff_le H _).mp le_rfl
  have hcl : H.topologicalClosure ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    H.topologicalClosure_minimal hH (InfiniteGalois.fixingSubgroup_isClosed _)
  have he : IntermediateField.fixedField H = IntermediateField.fixedField H.topologicalClosure :=
    le_antisymm ((IntermediateField.le_iff_le H.topologicalClosure _).mpr hcl)
      (IntermediateField.fixedField_le H.le_topologicalClosure)
  rw [he]
  exact InfiniteGalois.fixingSubgroup_fixedField
    (⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩ : ClosedSubgroup (A ≃ₐ[ℚ] A))

private theorem fixedField_lower (n : ℕ) :
    IntermediateField.fixedField ((⊤ : Subgroup (A ≃ₐ[ℚ] A)).lowerCentralSeries n) =
      nilpotentTower A n := by
  apply fixedField_iSup
  intro E
  letI : IsGalois ℚ E.toIntermediateField := E.isGalois
  let f : (A ≃ₐ[ℚ] A) →* (E ≃ₐ[ℚ] E) := AlgEquiv.restrictNormalHom E
  have hf : Function.Surjective f :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := E.toIntermediateField) A
  rw [← E.toIntermediateField.restrictNormalHom_ker, ← Subgroup.map_eq_bot_iff]
  change _ ↔ Subgroup.map f ((⊤ : Subgroup (A ≃ₐ[ℚ] A)).lowerCentralSeries n) = ⊥
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective f hf,
    Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top]

private theorem fixedField_derived (n : ℕ) :
    IntermediateField.fixedField (derivedSeries (A ≃ₐ[ℚ] A) n) = solvableTower A n := by
  apply fixedField_iSup
  intro E
  letI : IsGalois ℚ E.toIntermediateField := E.isGalois
  let f : (A ≃ₐ[ℚ] A) →* (E ≃ₐ[ℚ] E) := AlgEquiv.restrictNormalHom E
  have hf : Function.Surjective f :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := E.toIntermediateField) A
  rw [← E.toIntermediateField.restrictNormalHom_ker, ← Subgroup.map_eq_bot_iff]
  change HasAbelianSeries (E ≃ₐ[ℚ] E) n ↔ Subgroup.map f (derivedSeries (A ≃ₐ[ℚ] A) n) = ⊥
  rw [map_derivedSeries_eq hf n, abelianSeries_iff]

private theorem upper_trivial (n : ℕ) : Subgroup.upperCentralSeries (A ≃ₐ[ℚ] A) n = ⊥ := by
  induction n with
  | zero => exact Subgroup.upperCentralSeries_zero _
  | succ n ih =>
    apply le_antisymm ?_ bot_le
    intro z hz
    rw [Subgroup.mem_upperCentralSeries_succ_iff, ih] at hz
    apply Subgroup.mem_bot.mpr
    apply central_trivial A z
    intro g
    exact (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hz g))).symm

end Towers

theorem OMA.solution : type_of% @OMA.S_mo_329807.main := by
  intro A _ _ _ n
  dsimp only
  refine ⟨fixedField_lower n, ?_, fixedField_derived n, ?_, upper_trivial n, ?_⟩
  · rw [← fixedField_lower n]
    exact fixingSubgroup_closure _
  · rw [← fixedField_derived n]
    exact fixingSubgroup_closure _
  · rw [upper_trivial n, IntermediateField.fixedField_bot]
