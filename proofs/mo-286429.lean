import OMAStatements.S_mo_286429

open OMA.S_mo_286429
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_286429.main := by
  intro H
  have hb : balancing (RingHom.id ℤ) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [balancing, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot]
    apply sub_eq_zero.mpr
    apply (TensorProduct.lid ℤ ℤᵐᵒᵖ).injective
    change n • (1 : ℤᵐᵒᵖ) = (1 : ℤ) • MulOpposite.op n
    rw [zsmul_one, one_smul]
    apply MulOpposite.unop_injective
    simp
  obtain ⟨T, p, ε, h⟩ := H (RingCat.of ℤ)
    (Enveloping ℤ ⧸ balancing (RingHom.id ℤ))
  obtain ⟨h₀, ⟨_, e₀⟩, _⟩ := h (RingCat.of ℤ) (RingHom.id ℤ) 0
  obtain ⟨h₁, ⟨_, e₁⟩, _⟩ := h (RingCat.of ℤ) (RingHom.id ℤ) LinearMap.id
  let z := TensorProduct.tmul ℤ (1 : ℤ) (1 : ℤᵐᵒᵖ)
  have hz : (balancing (RingHom.id ℤ)).mkQ z = 0 := by
    calc
      _ = ε ((balancing p).mkQ z) := (e₁ z).symm
      _ = 0 := by simpa using e₀ z
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hb, Submodule.mem_bot] at hz
  have he := congrArg (TensorProduct.lid ℤ ℤᵐᵒᵖ) hz
  simpa [z] using he
