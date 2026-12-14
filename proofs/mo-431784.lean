import OMAStatements.S_mo_431784

theorem OMA.solution : type_of% @OMA.S_mo_431784.main := by
  intro M _ p hp
  constructor
  · rintro ⟨e, he⟩
    let instSMul : SMul Circle M :=
      ⟨fun z x => e.symm ((e x).1, z * (e x).2)⟩
    let instMulAction : MulAction Circle M :=
      { smul := instSMul.smul
        one_smul := fun x => by
          change e.symm ((e x).1, 1 * (e x).2) = x
          simp
        mul_smul := fun z w x => by
          change e.symm ((e x).1, (z * w) * (e x).2) =
            e.symm ((e (e.symm ((e x).1, w * (e x).2))).1,
              z * (e (e.symm ((e x).1, w * (e x).2))).2)
          simp [mul_assoc] }
    have hcont : @ContinuousSMul Circle M instMulAction.toSMul _ _ :=
      { continuous_smul := by
          have h1 : Continuous (fun q : Circle × M => ((e q.2).1, q.1 * (e q.2).2)) :=
            (continuous_fst.comp (e.continuous.comp continuous_snd)).prodMk
              (continuous_fst.mul (continuous_snd.comp (e.continuous.comp continuous_snd)))
          exact e.symm.continuous.comp h1 }
    refine ⟨instMulAction, hcont, fun z x => ?_⟩
    change p (e.symm ((e x).1, z * (e x).2)) = z * p x
    rw [← he (e.symm ((e x).1, z * (e x).2)), e.apply_symm_apply, he x]
  · rintro ⟨instMA, instCS, heq⟩
    let e : M ≃ₜ {x : M // p x = 1} × Circle :=
      { toFun := fun x =>
          (⟨(p x)⁻¹ • x, by rw [heq, inv_mul_cancel]⟩, p x)
        invFun := fun q => q.2 • q.1.1
        left_inv := fun x => by
          dsimp
          rw [← mul_smul, mul_inv_cancel, one_smul]
        right_inv := fun ⟨⟨x, hx⟩, z⟩ => by
          dsimp
          refine Prod.ext (Subtype.ext ?_) ?_
          · change (p (z • x))⁻¹ • (z • x) = x
            rw [heq, hx, mul_one, ← mul_smul, inv_mul_cancel, one_smul]
          · change p (z • x) = z
            rw [heq, hx, mul_one]
        continuous_toFun := by
          have h1 : Continuous (fun x : M => (p x)⁻¹ • x) :=
            (hp.inv).smul continuous_id
          exact (h1.subtype_mk _).prodMk hp
        continuous_invFun := by
          exact continuous_snd.smul (continuous_subtype_val.comp continuous_fst) }
    exact ⟨e, fun x => rfl⟩
