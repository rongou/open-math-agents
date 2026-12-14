import OMAReductions.R_mo_285146_R1
import Mathlib
namespace OMA.NoethIdemDecomp

/-- A product over a sum type splits as a binary product of products. -/
def sumPiRingEquiv {ι κ : Type} (C : ι ⊕ κ → Type) [∀ i, CommRing (C i)] :
    (∀ i, C i) ≃+* (∀ i, C (Sum.inl i)) × (∀ j, C (Sum.inr j)) where
  toFun f := (fun i => f (Sum.inl i), fun j => f (Sum.inr j))
  invFun p := fun s => Sum.rec (motive := C) p.1 p.2 s
  left_inv f := by funext s; cases s <;> rfl
  right_inv p := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem key (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → Type) (instC : ∀ i, CommRing (C i))
      (_ : ∀ i, IsNoetherianRing (C i)) (_ : RingEquiv (R ⧸ I) (∀ i, C i)),
      ∀ i, ∀ x : C i, x * x = x → x = 0 ∨ x = 1 := by
  induction I using IsNoetherian.induction with
  | hgt I ih =>
    by_cases h : ∀ x : R ⧸ I, x * x = x → x = 0 ∨ x = 1
    · exact ⟨Unit, inferInstance, fun _ => R ⧸ I, fun _ => inferInstance,
        fun _ => inferInstance, (RingEquiv.piUnique (fun _ : Unit => R ⧸ I)).symm, fun _ => h⟩
    · push_neg at h
      obtain ⟨x, hx, h0, h1⟩ := h
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hr : r * (1 - r) ∈ I := by
        rw [← map_mul, Ideal.Quotient.eq] at hx
        have : r * (1 - r) = -(r * r - r) := by ring
        rw [this]
        exact I.neg_mem hx
      have hr0 : r ∉ I := fun hm => h0 (Ideal.Quotient.eq_zero_iff_mem.mpr hm)
      have hr1 : 1 - r ∉ I := fun hm => h1 (by
        have := Ideal.Quotient.eq_zero_iff_mem.mpr hm
        rw [map_sub, map_one, sub_eq_zero] at this
        exact this.symm)
      have hrJ1 : r ∈ I ⊔ Ideal.span {r} :=
        Ideal.mem_sup_right (Ideal.mem_span_singleton_self r)
      have hrJ2 : 1 - r ∈ I ⊔ Ideal.span {1 - r} :=
        Ideal.mem_sup_right (Ideal.mem_span_singleton_self (1 - r))
      have hcop : IsCoprime (I ⊔ Ideal.span {r}) (I ⊔ Ideal.span {1 - r}) :=
        Ideal.isCoprime_iff_exists.mpr ⟨r, hrJ1, 1 - r, hrJ2, by ring⟩
      have hinf : (I ⊔ Ideal.span {r}) ⊓ (I ⊔ Ideal.span {1 - r}) = I := by
        apply le_antisymm
        · intro y hy
          obtain ⟨hy1, hy2⟩ := hy
          obtain ⟨i, hi, s, hs, hys⟩ := Submodule.mem_sup.mp hy1
          obtain ⟨j, hj, t, ht, hyt⟩ := Submodule.mem_sup.mp hy2
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hs
          obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ht
          have e1 : y * (1 - r) = i * (1 - r) + c * (r * (1 - r)) := by rw [← hys]; ring
          have e2 : y * r = j * r + d * (r * (1 - r)) := by rw [← hyt]; ring
          have e3 : y = y * (1 - r) + y * r := by ring
          rw [e3, e1, e2]
          exact I.add_mem (I.add_mem (Ideal.mul_mem_right _ I hi) (Ideal.mul_mem_left I _ hr))
            (I.add_mem (Ideal.mul_mem_right _ I hj) (Ideal.mul_mem_left I _ hr))
        · exact le_inf le_sup_left le_sup_left
      have lt1 : I < I ⊔ Ideal.span {r} :=
        lt_of_le_of_ne le_sup_left (fun he => hr0 (he ▸ hrJ1))
      have lt2 : I < I ⊔ Ideal.span {1 - r} :=
        lt_of_le_of_ne le_sup_left (fun he => hr1 (he ▸ hrJ2))
      obtain ⟨ι, fι, C, instC, nC, eC, hC⟩ := ih _ lt1
      obtain ⟨κ, fκ, D, instD, nD, eD, hD⟩ := ih _ lt2
      let E : ι ⊕ κ → Type := fun s => Sum.rec (motive := fun _ => Type) C D s
      let instE : ∀ s, CommRing (E s) := fun s =>
        Sum.rec (motive := fun s => CommRing (E s)) instC instD s
      refine ⟨ι ⊕ κ, inferInstance, E, instE, ?_, ?_, ?_⟩
      · intro s
        cases s with
        | inl i => exact nC i
        | inr j => exact nD j
      · exact (Ideal.quotEquivOfEq hinf.symm).trans
          ((Ideal.quotientInfEquivQuotientProd _ _ hcop).trans
            ((RingEquiv.prodCongr eC eD).trans (sumPiRingEquiv E).symm))
      · intro s
        cases s with
        | inl i => exact hC i
        | inr j => exact hD j

end OMA.NoethIdemDecomp
open OMA.NoethIdemDecomp in
theorem OMA.solution : OMA.R_mo_285146_R1.H1 := by
  intro R _ _
  obtain ⟨ι, fι, C, instC, nC, eC, hC⟩ := key R ⊥
  let eq : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  exact ⟨Fintype.card ι, fun k => C (eq.symm k), fun k => instC _, fun k => nC _,
    ((RingEquiv.quotientBot R).symm.trans eC).trans (RingEquiv.piCongrLeft' C eq),
    fun k => hC _⟩
