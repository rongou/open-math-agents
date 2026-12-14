import OMAStatements.S_mo_212081
import Mathlib
-- Credit: @pankajarm

open TrivSqZeroExt in
def OMA.x212081_add (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    OMA.S_mo_212081.fiberProd R M →+* TrivSqZeroExt R M where
  toFun p := inl (fst p.1.1) + inr (snd p.1.1 + snd p.1.2)
  map_one' := by ext <;> simp
  map_mul' := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩
    change fst a = fst b at hab
    change fst c = fst d at hcd
    ext
    · simp
    · simp only [Subring.coe_mul, Prod.mk_mul_mk, snd_mul, fst_mul, op_smul_eq_smul, smul_add,
        snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, add_zero, zero_add]
      rw [← hab, ← hcd]; abel
  map_zero' := by ext <;> simp
  map_add' := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩
    ext
    · simp
    · simp only [Subring.coe_add, Prod.mk_add_mk, snd_add, snd_inl, snd_inr, zero_add]; abel

open TrivSqZeroExt in
def OMA.x212081_neg (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    TrivSqZeroExt R M →+* TrivSqZeroExt R M where
  toFun x := inl (fst x) + inr (-snd x)
  map_one' := by ext <;> simp
  map_mul' := by
    intro a b
    ext
    · simp
    · simp only [snd_mul, fst_mul, op_smul_eq_smul, smul_neg, snd_add, snd_inl, snd_inr,
        fst_add, fst_inl, fst_inr, add_zero, zero_add, neg_add]
  map_zero' := by ext <;> simp
  map_add' := by
    intro a b
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, neg_add]

theorem OMA.x212081_res (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    ∃ (addHom : OMA.S_mo_212081.fiberProd R M →+* TrivSqZeroExt R M)
        (negHom : TrivSqZeroExt R M →+* TrivSqZeroExt R M),
        (∀ p : OMA.S_mo_212081.fiberProd R M,
          TrivSqZeroExt.fst (addHom p) = TrivSqZeroExt.fst p.1.1 ∧
          TrivSqZeroExt.snd (addHom p) = TrivSqZeroExt.snd p.1.1 + TrivSqZeroExt.snd p.1.2) ∧
        (∀ x : TrivSqZeroExt R M,
          TrivSqZeroExt.fst (negHom x) = TrivSqZeroExt.fst x ∧
          TrivSqZeroExt.snd (negHom x) = -TrivSqZeroExt.snd x) ∧
        (∀ x : TrivSqZeroExt R M,
          addHom ⟨(x, TrivSqZeroExt.inl (TrivSqZeroExt.fst x)),
            by simp [OMA.S_mo_212081.fiberProd]⟩ = x) ∧
        (∀ (x : TrivSqZeroExt R M) (h : TrivSqZeroExt.fst x = TrivSqZeroExt.fst (negHom x)),
          addHom ⟨(x, negHom x), h⟩ =
            TrivSqZeroExt.inl (TrivSqZeroExt.fst x)) ∧
        (∀ (x y : TrivSqZeroExt R M) (h : TrivSqZeroExt.fst x = TrivSqZeroExt.fst y),
          addHom ⟨(x, y), h⟩ = addHom ⟨(y, x), h.symm⟩) := by
  refine ⟨OMA.x212081_add R M, OMA.x212081_neg R M, fun p => ⟨by simp [OMA.x212081_add],
    by simp [OMA.x212081_add]⟩,
    fun x => ⟨by simp [OMA.x212081_neg], by simp [OMA.x212081_neg]⟩,
    ?_, ?_, ?_⟩
  · intro x
    ext <;> simp [OMA.x212081_add]
  · intro x h
    ext <;> simp [OMA.x212081_add, OMA.x212081_neg]
  · intro x y h
    ext
    · simpa [OMA.x212081_add] using h
    · simp only [OMA.x212081_add, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      abel

theorem OMA.solution : type_of% @OMA.S_mo_212081.main := by
  intro R M _ _ _ _ _
  exact OMA.x212081_res R M
