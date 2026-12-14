import OMAStatements.S_mo_272605

theorem OMA.solution : type_of% @OMA.S_mo_272605.main := by
  intro U _ conj roots _ _ _ hconj_roots hquot
  let φ : U →* roots :=
    { toFun := fun u => ⟨u * (conj u)⁻¹, hquot u⟩
      map_one' := by ext; simp
      map_mul' := fun u v => by
        ext
        simp only [Subgroup.coe_mul, map_mul, mul_inv]
        rw [mul_mul_mul_comm] }
  let sqHom : roots →* roots :=
    { toFun := fun w => w ^ 2
      map_one' := by simp
      map_mul' := fun a b => mul_pow a b 2 }
  have hle : Subgroup.comap φ sqHom.range ≤ roots ⊔ OMA.S_mo_272605.realUnits conj := by
    intro u hu
    rcases hu with ⟨w, hw⟩
    have hw_val : (w : U) ^ 2 = u * (conj u)⁻¹ := by
      have := congrArg Subtype.val hw
      simpa [φ, sqHom] using this
    have hreal : u * (w : U)⁻¹ ∈ OMA.S_mo_272605.realUnits conj := by
      show conj (u * (w : U)⁻¹) = u * (w : U)⁻¹
      rw [map_mul, map_inv, hconj_roots w.val w.property, inv_inv]
      have h1 : conj u * (w : U) ^ 2 = u := by
        rw [hw_val, mul_comm (conj u), mul_assoc, inv_mul_cancel, mul_one]
      calc
        conj u * (w : U) = conj u * (w : U) ^ 2 * (w : U)⁻¹ := by
          rw [sq, ← mul_assoc, mul_assoc (conj u * (w : U)), mul_inv_cancel, mul_one]
        _ = u * (w : U)⁻¹ := by rw [h1]
    have hprod : (w : U) * (u * (w : U)⁻¹) = u := by
      rw [mul_comm u, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← hprod]
    exact Subgroup.mul_mem_sup w.property hreal
  have hdvd1 : (roots ⊔ OMA.S_mo_272605.realUnits conj).index ∣ (Subgroup.comap φ sqHom.range).index :=
    Subgroup.index_dvd_of_le hle
  have hdvd2 : (Subgroup.comap φ sqHom.range).index ∣ sqHom.range.index := by
    let ψ : U ⧸ Subgroup.comap φ sqHom.range →* roots ⧸ sqHom.range :=
      QuotientGroup.lift (Subgroup.comap φ sqHom.range)
        ((QuotientGroup.mk' sqHom.range).comp φ)
        (fun u hu => by
          change QuotientGroup.mk (φ u) = 1
          exact (QuotientGroup.eq_one_iff (φ u)).mpr hu)
    have hψ_inj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      induction x using QuotientGroup.induction_on with
      | H u =>
        rw [MonoidHom.mem_ker] at hx
        have hmem : φ u ∈ sqHom.range := (QuotientGroup.eq_one_iff (φ u)).mp hx
        exact (QuotientGroup.eq_one_iff u).mpr hmem
    have hcard_eq : Nat.card (U ⧸ Subgroup.comap φ sqHom.range) = Nat.card ψ.range :=
      Nat.card_congr (Equiv.ofInjective ψ hψ_inj)
    rw [Subgroup.index, Subgroup.index, hcard_eq]
    exact Subgroup.card_subgroup_dvd_card ψ.range
  have hdvd3 : sqHom.range.index ∣ 2 := by
    have hcard_mul : Nat.card sqHom.range * sqHom.range.index = Nat.card roots :=
      Subgroup.card_mul_index sqHom.range
    have hcard_ker : Nat.card sqHom.ker * Nat.card sqHom.range = Nat.card roots := by
      have e := QuotientGroup.quotientKerEquivRange sqHom
      have h1 : Nat.card (roots ⧸ sqHom.ker) = Nat.card sqHom.range := Nat.card_congr e.toEquiv
      rw [← h1]
      exact Subgroup.card_mul_index sqHom.ker
    have hidx_eq : sqHom.range.index = Nat.card sqHom.ker := by
      have hpos : 0 < Nat.card sqHom.range := Nat.card_pos
      nlinarith
    rw [hidx_eq]
    obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := sqHom.ker)
    have ha2 : a ^ 2 = 1 := Subtype.ext a.property
    have hord_dvd : orderOf a ∣ 2 := orderOf_dvd_of_pow_eq_one ha2
    have hcard_eq_ord : Nat.card sqHom.ker = orderOf a := by
      rw [← Nat.card_zpowers]
      exact (Nat.card_congr (Equiv.subtypeUnivEquiv ha)).symm
    rw [hcard_eq_ord]
    exact hord_dvd
  exact dvd_trans hdvd1 (dvd_trans hdvd2 hdvd3)
