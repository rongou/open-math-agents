import OMAStatements.S_mo_499664

open OMA.S_mo_499664

namespace OMA.P_mo_499664

def autEquiv (p : ℕ) (K : Type*) [Field K] [Algebra (ZMod p) K] :
    (K ≃+* K) ≃ (K ≃ₐ[ZMod p] K) where
  toFun f := AlgEquiv.ofRingEquiv (f := f) (fun x =>
    RingHom.congr_fun (Subsingleton.elim ((f : K →+* K).comp (algebraMap (ZMod p) K))
      (algebraMap (ZMod p) K)) x)
  invFun e := e.toRingEquiv
  left_inv f := by ext x; rfl
  right_inv e := by ext x; rfl

theorem card_eq (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod p) K] : Fintype.card K = p ^ Nat.card (K ≃+* K) := by
  rw [Nat.card_congr (autEquiv p K), IsGalois.card_aut_eq_finrank]
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
  rw [ZMod.card] at h
  exact h

def conj {K L : Type*} [Field K] [Field L] (e : K ≃+* L) : (K ≃+* K) ≃* (L ≃+* L) where
  toFun f := (e.symm.trans f).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' f g := by ext x; simp [RingAut.mul_apply]

end OMA.P_mo_499664

theorem OMA.solution : type_of% @OMA.S_mo_499664.main := by
  intro p _ K L _ _ _ _ _ _
  refine ⟨OMA.P_mo_499664.card_eq p K, ?_, ?_⟩
  · rintro ⟨e⟩
    have h : Nat.card (K ≃+* K) = Nat.card (L ≃+* L) := Nat.card_congr e.toEquiv
    have hK := OMA.P_mo_499664.card_eq p K
    have hL := OMA.P_mo_499664.card_eq p L
    exact ⟨FiniteField.ringEquivOfCardEq (by rw [hK, hL, h])⟩
  · rintro ⟨e⟩
    exact ⟨OMA.P_mo_499664.conj e⟩
