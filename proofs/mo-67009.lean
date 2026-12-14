import OMAStatements.S_mo_67009

-- Problem: a question about finite dimensional representation of a Hopf algebra
-- Upstream: formal-conjectures statements/mo-67009.lean:0 (declaration OMA.S_mo_67009.main)
-- Credit: @Faisven22

open scoped BigOperators
open OMA.S_mo_67009

theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hcard
  let q : MonoidAlgebra k G →+* QuotAlg ρ := (annEnd ρ).ringCon.mk'
  let ε : MonoidAlgebra k G →ₐ[k] k := MonoidAlgebra.lift k k G (1 : G →* k)
  let s : MonoidAlgebra k G := ∑ g : G, MonoidAlgebra.single g (1 : k)
  let e : MonoidAlgebra k G := (Fintype.card G : k)⁻¹ • s
  have hmul_left_single : ∀ g₀ : G, MonoidAlgebra.single g₀ (1 : k) * s = s := by
    intro g₀
    simp only [s, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ (fun _ => rfl)
  have hmul_right_single : ∀ g₀ : G, s * MonoidAlgebra.single g₀ (1 : k) = s := by
    intro g₀
    simp only [s, Finset.sum_mul, MonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g₀) _ _ (fun _ => rfl)
  have hmul_left : ∀ h : MonoidAlgebra k G, h * e = ε h • e := by
    intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => rw [add_mul, map_add, add_smul, ih₁, ih₂]
    | single g c =>
      have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
        simp [MonoidAlgebra.smul_single]
      rw [hsc, smul_mul_assoc, mul_smul_comm, hmul_left_single]
      have hεs : ε (c • MonoidAlgebra.single g (1 : k)) = c := by
        simp [ε, MonoidAlgebra.lift_single]
      rw [hεs]
  have hmul_right : ∀ h : MonoidAlgebra k G, e * h = ε h • e := by
    intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => rw [mul_add, map_add, add_smul, ih₁, ih₂]
    | single g c =>
      have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
        simp [MonoidAlgebra.smul_single]
      rw [hsc, mul_smul_comm, smul_mul_assoc, hmul_right_single]
      have hεs : ε (c • MonoidAlgebra.single g (1 : k)) = c := by
        simp [ε, MonoidAlgebra.lift_single]
      rw [hεs]
  have hεe : ε e = 1 := by
    simp only [e, s, map_smul, map_sum, ε, MonoidAlgebra.lift_single, MonoidHom.one_apply,
      mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    exact inv_mul_cancel₀ hcard
  have hε_act : ∀ h : MonoidAlgebra k G,
      MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = ε h • LinearMap.id := by
    intro h
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
    | single g c =>
      simp only [endActionAlgHom, ε, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
        OneHom.coe_mk, MonoidHom.one_apply, MulOpposite.unop_smul, MulOpposite.unop_op,
        LinearMap.smul_apply, smul_eq_mul, mul_one]
      congr 1
      ext v
      simp [conjLinearMap]
  have hlift : ∀ h₁ h₂ : MonoidAlgebra k G, q h₁ = q h₂ →
      endActionAlgHom ρ h₁ = endActionAlgHom ρ h₂ := by
    intro h₁ h₂ hh
    have hrel : (annEnd ρ).ringCon h₁ h₂ := Quotient.exact hh
    have hmem : h₁ - h₂ ∈ annEnd ρ := ((annEnd ρ).rel_iff h₁ h₂).mp hrel
    rw [annEnd, TwoSidedIdeal.mem_ker] at hmem
    exact sub_eq_zero.mp (by simpa [map_sub] using hmem)
  let L : TwoSidedIdeal (QuotAlg ρ) :=
    TwoSidedIdeal.mk' {x : QuotAlg ρ | ∃ c : k, x = q (c • e)}
      ⟨0, by simp⟩
      (by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by rw [add_smul, map_add]⟩)
      (by
        rintro _ ⟨c, rfl⟩
        exact ⟨-c, by rw [neg_smul, map_neg]⟩)
      (by
        rintro x _ ⟨c, rfl⟩
        obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
        refine ⟨c * ε h, ?_⟩
        change q h * q (c • e) = q ((c * ε h) • e)
        rw [← map_mul, mul_smul_comm, hmul_left, smul_smul])
      (by
        rintro _ y ⟨c, rfl⟩
        obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective y
        refine ⟨c * ε h, ?_⟩
        change q (c • e) * q h = q ((c * ε h) • e)
        rw [← map_mul, smul_mul_assoc, hmul_right, smul_smul])
  refine ⟨L, ?_⟩
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxL, hxI⟩
    obtain ⟨c, hc⟩ := hxL
    rw [sub_zero] at hc
    subst hc
    have hid : MulOpposite.unop (endActionAlgHom ρ (c • e)) LinearMap.id = 0 :=
      hxI (c • e) (by rw [sub_zero])
    rw [hε_act, map_smul, hεe, smul_eq_mul, mul_one] at hid
    change q (c • e) = 0
    by_cases hc : c = 0
    · simp [hc]
    · have hid0 : (LinearMap.id : Module.End k V) = 0 :=
        (smul_eq_zero.mp hid).resolve_left hc
      have hsub : ∀ v : V, v = 0 := fun v => by
        have := congrArg (fun f : Module.End k V => f v) hid0
        simpa using this
      have hker : c • e ∈ annEnd ρ := by
        rw [annEnd, TwoSidedIdeal.mem_ker]
        apply MulOpposite.unop_injective
        ext f v
        exact hsub _
      have hrel : (annEnd ρ).ringCon (c • e) 0 :=
        ((annEnd ρ).rel_iff (c • e) 0).mpr (by simpa using hker)
      exact Quotient.sound hrel
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
    have hsplit : q h = q (ε h • e) + q (h - ε h • e) := by
      rw [← map_add, add_sub_cancel]
    have h1 : q (ε h • e) ∈ L := ⟨ε h, sub_zero _⟩
    have h2 : q (h - ε h • e) ∈ annI ρ := by
      intro h' hh'
      have heq := hlift h' (h - ε h • e) (by simpa [q] using hh')
      rw [heq, hε_act, map_sub, map_smul, hεe, smul_eq_mul, mul_one, sub_self, zero_smul]
    rw [hsplit]
    exact (L ⊔ annI ρ).add_mem
      (SetLike.le_def.mp (le_sup_left : L ≤ L ⊔ annI ρ) h1)
      (SetLike.le_def.mp (le_sup_right : annI ρ ≤ L ⊔ annI ρ) h2)
