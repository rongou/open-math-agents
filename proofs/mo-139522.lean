import OMAStatements.S_mo_139522

open OMA.S_mo_139522

namespace OMA.P_mo_139522

instance act {V : Type} (A B : SimpleGraph V) : MulAction (AutPair A B) (Equiv.Perm V) where
  smul g p := move g p
  one_smul _ := Equiv.ext fun _ => rfl
  mul_smul _ _ _ := Equiv.ext fun _ => rfl

theorem finite_aut {V : Type} [Finite V] (A : SimpleGraph V) : Finite (A ≃g A) :=
  Finite.of_injective (fun f : A ≃g A => f.toEquiv) (fun f g h => RelIso.ext (fun x => by
    have := congrArg (fun e : Equiv V V => e x) h
    simpa using this))

end OMA.P_mo_139522

open OMA.P_mo_139522

theorem OMA.solution : type_of% @OMA.S_mo_139522.main := by
  classical
  intro V _ _ A B
  have := finite_aut A
  have := finite_aut B
  let G := AutPair A B
  let I := MulAction.orbitRel.Quotient G (Equiv.Perm V)
  have orb : ∀ (p q : Equiv.Perm V), (∃ g : G, move g p = q) ↔ q ∈ MulAction.orbit G p := by
    intro p q
    rw [MulAction.mem_orbit_iff]
    rfl
  have key : ∀ (i : I) (p : Equiv.Perm V),
      (∃ g : G, move g i.out = p) ↔ (Quotient.mk (MulAction.orbitRel G _) p : I) = i := by
    intro i p
    rw [orb]
    constructor
    · intro h
      conv_rhs => rw [← Quotient.out_eq i]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr h)
    · intro h
      have h2 : (Quotient.mk (MulAction.orbitRel G _) p : I)
          = Quotient.mk (MulAction.orbitRel G _) i.out := by
        rw [h, Quotient.out_eq]
      exact MulAction.orbitRel_apply.mp (Quotient.exact h2)
  have hn : ∀ i : I, Nat.card {p // ∃ g : G, move g i.out = p}
      = Nat.card (MulAction.orbit G i.out) :=
    fun i => Nat.card_congr (Equiv.subtypeEquivRight (fun p => orb _ _))
  have h5 : ∀ (M : Type) [AddCommMonoid M] (f : Equiv.Perm V → M),
      (∀ g : AutPair A B, ∀ p, f (move g p) = f p) →
      (∑ p, f p) = ∑ i : I, Nat.card {p // ∃ g : G, move g i.out = p} • f i.out := by
    intro M _ f hf
    rw [← Fintype.sum_fiberwise (fun p => (Quotient.mk (MulAction.orbitRel G _) p : I)) f]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hc : ∀ p : {p // (Quotient.mk (MulAction.orbitRel G _) p : I) = i}, f p = f i.out := by
      intro p
      obtain ⟨g, hg⟩ := (key i p).mpr p.2
      rw [← hg, hf]
    rw [Finset.sum_congr rfl (fun p _ => hc p), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun p => (key i p).symm))
  refine ⟨I, inferInstance, fun i => i.out, fun i => Nat.card {p // ∃ g : G, move g i.out = p},
    ?_, fun i => rfl, ?_, ?_, h5⟩
  · intro p
    exact ⟨Quotient.mk _ p, (key _ _).mpr rfl, fun j hj => ((key _ _).mp hj).symm⟩
  · intro i
    have hs : Nat.card {g : AutPair A B // move g i.out = i.out}
        = Nat.card (MulAction.stabilizer G i.out) :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun g => (MulAction.mem_stabilizer_iff (a := i.out) (g := g)).symm))
    have hG : Nat.card (B ≃g B) * Nat.card (A ≃g A) = Nat.card G := (Nat.card_prod _ _).symm
    show Nat.card {p // ∃ g : G, move g i.out = p} = _
    rw [hs, hG, hn, Nat.card_coe_set_eq, ← MulAction.index_stabilizer,
      ← Subgroup.card_mul_index (MulAction.stabilizer G i.out)]
    have hpos : 0 < Nat.card (MulAction.stabilizer G i.out) := Nat.card_pos
    rw [Nat.mul_div_cancel_left _ hpos]
  · have := h5 ℕ (fun _ => 1) (fun _ _ => rfl)
    simp only [smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ] at this
    rw [← this, Fintype.card_perm]
