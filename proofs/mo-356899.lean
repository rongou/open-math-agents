import OMAStatements.S_mo_356899

open OMA.S_mo_356899

namespace OMA.P_mo_356899

lemma key3 : ∀ a b : ZMod 9, reduceThree a = reduceThree b →
    reduceThree (3 • a) = 0 ∧ 3 • b = 3 • a := by
  unfold reduceThree
  decide

lemma three_true :
    (3 : Module.End ℤ (middlePullback ⧸ killedInBaerSum true)) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H p =>
    rw [Module.End.ofNat_apply, LinearMap.zero_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    obtain ⟨⟨a, b⟩, hab⟩ := p
    have h := key3 a b hab
    exact ⟨h.1, by simpa using h.2⟩

lemma three_false :
    (3 : Module.End ℤ (middlePullback ⧸ killedInBaerSum false)) ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h
    (Submodule.Quotient.mk (⟨((1 : ZMod 9), (1 : ZMod 9)), rfl⟩ : middlePullback))
  rw [Module.End.ofNat_apply, LinearMap.zero_apply, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero] at h1
  have h2 := h1.2
  revert h2
  change ¬ (((3 : ℕ) • (1 : ZMod 9)) = -((3 : ℕ) • (1 : ZMod 9)))
  decide

end OMA.P_mo_356899

theorem OMA.solution : type_of% @OMA.S_mo_356899.main := by
  rintro ⟨e⟩
  apply OMA.P_mo_356899.three_false
  apply e.injective
  rw [map_ofNat, map_zero]
  exact OMA.P_mo_356899.three_true
