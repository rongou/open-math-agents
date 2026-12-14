import OMAStatements.S_mo_47116

namespace OMA.P_mo_47116

open OMA.S_mo_47116

/-! ### Helper Lemmas for `CRing` -/

private theorem add_zero_cr {R : Type} (rR : CRing R) (x : R) : rR.add x rR.zero = x := by
  rw [rR.add_comm, rR.zero_add]

private theorem add_right_neg_cr {R : Type} (rR : CRing R) (x : R) : rR.add x (rR.neg x) = rR.zero := by
  rw [rR.add_comm, rR.add_left_neg]

private theorem add_left_cancel_cr {R : Type} (rR : CRing R) {a b c : R}
    (h : rR.add a b = rR.add a c) : b = c := by
  have h1 := congrArg (rR.add (rR.neg a)) h
  rw [← rR.add_assoc, ← rR.add_assoc, rR.add_left_neg, rR.zero_add, rR.zero_add] at h1
  exact h1

private theorem map_neg_cr {A B : Type} {rA : CRing A} {rB : CRing B}
    (f : CRingHom rA rB) (a : A) : f.toFun (rA.neg a) = rB.neg (f.toFun a) := by
  apply add_left_cancel_cr rB (a := f.toFun a)
  rw [← f.map_add, add_right_neg_cr, f.map_zero, add_right_neg_cr]

private theorem unit_of_mul_unit {R : Type} (rR : CRing R) {u x : R}
    (h : IsUnit rR (rR.mul u x)) : IsUnit rR x := by
  rcases h with ⟨v, hv⟩
  refine ⟨rR.mul u v, ?_⟩
  rw [← rR.mul_assoc, rR.mul_comm x u, hv]

private theorem one_unit {R : Type} (rR : CRing R) : IsUnit rR rR.one :=
  ⟨rR.one, rR.one_mul rR.one⟩

/-! ### Part 1: Coherent First-Order Local Ring Characterization -/

theorem local_fo_char :
    (∀ {R : Type} (rR : CRing R),
      IsLocalFO rR →
        rR.zero ≠ rR.one ∧ NonUnitsAddClosed rR ∧
        ∀ (I : R → Prop), IsProperIdeal rR I → ∀ x : R, I x → ¬ IsUnit rR x) ∧
    (∀ {R : Type} (rR : CRing R),
      (∀ a : R, IsUnit rR a ∨ ¬ IsUnit rR a) →
      rR.zero ≠ rR.one → NonUnitsAddClosed rR → IsLocalFO rR) := by
  constructor
  · intro R rR ⟨h01, hloc⟩
    refine ⟨h01, ?_, ?_⟩
    · intro x y hx hy ⟨u, hu⟩
      have hsum : rR.add (rR.mul u x) (rR.mul u y) = rR.one := by
        rw [← rR.left_distrib, rR.mul_comm, hu]
      have hsub : rR.add rR.one (rR.neg (rR.mul u x)) = rR.mul u y := by
        rw [← hsum, rR.add_comm (rR.mul u x) (rR.mul u y), rR.add_assoc,
            add_right_neg_cr, add_zero_cr]
      rcases hloc (rR.mul u x) with hux | h1ux
      · exact hx (unit_of_mul_unit rR hux)
      · rw [hsub] at h1ux
        exact hy (unit_of_mul_unit rR h1ux)
    · intro I ⟨_, _, hmul, h1⟩ x hx ⟨u, hu⟩
      have hux : I (rR.mul u x) := hmul u x hx
      rw [rR.mul_comm, hu] at hux
      exact h1 hux
  · intro R rR hdec h01 hclosed
    refine ⟨h01, ?_⟩
    intro a
    rcases hdec a with ha | hna
    · exact Or.inl ha
    · rcases hdec (rR.add rR.one (rR.neg a)) with h1a | hn1a
      · exact Or.inr h1a
      · exfalso
        have hnot1 : ¬ IsUnit rR (rR.add a (rR.add rR.one (rR.neg a))) :=
          hclosed a (rR.add rR.one (rR.neg a)) hna hn1a
        have heq1 : rR.add a (rR.add rR.one (rR.neg a)) = rR.one := by
          rw [rR.add_comm rR.one (rR.neg a), ← rR.add_assoc, add_right_neg_cr, rR.zero_add]
        rw [heq1] at hnot1
        exact hnot1 (one_unit rR)

/-! ### Part 2: Unit-Reflection Descent & Counterexample -/

theorem unit_reflection_part :
    (∀ {A B : Type} (rA : CRing A) (rB : CRing B) (f : CRingHom rA rB),
      ReflectsUnits f → IsLocalFO rB → IsLocalFO rA) ∧
    (IsLocalFO f2Ring ∧ ¬ ReflectsUnits proj1F2 ∧ ¬ IsLocalFO f2ProdRing) := by
  constructor
  · intro A B rA rB f hrefl ⟨h01, hloc⟩
    refine ⟨?_, ?_⟩
    · intro h01A
      apply h01
      rw [← f.map_zero, ← f.map_one, h01A]
    · intro a
      rcases hloc (f.toFun a) with hfa | h1fa
      · exact Or.inl (hrefl a hfa)
      · right
        apply hrefl (rA.add rA.one (rA.neg a))
        rw [f.map_add, f.map_one, map_neg_cr]
        exact h1fa
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨by decide, ?_⟩
      intro a
      cases a
      · exact Or.inr ⟨true, rfl⟩
      · exact Or.inl ⟨true, rfl⟩
    · intro hrefl
      have hu : IsUnit f2ProdRing (true, false) :=
        hrefl (true, false) ⟨true, rfl⟩
      rcases hu with ⟨⟨b1, b2⟩, h⟩
      have h2 := congrArg Prod.snd h
      cases b2 <;> exact Bool.noConfusion h2
    · rintro ⟨_, hloc⟩
      rcases hloc (true, false) with ⟨⟨b1, b2⟩, h⟩ | ⟨⟨b1, b2⟩, h⟩
      · have h2 := congrArg Prod.snd h
        cases b2 <;> exact Bool.noConfusion h2
      · have h1 := congrArg Prod.fst h
        cases b1 <;> exact Bool.noConfusion h1

/-! ### Part 3: Internal Local Ring Object over a Point -/

theorem point_internal_local_iff :
    ∀ {R : Type} (rR : CRing R),
      IsInternalLocal (pointPresheaf rR) ↔ IsLocalFO rR := by
  intro R rR
  constructor
  · rintro ⟨h01, hcov⟩
    refine ⟨?_, ?_⟩
    · intro h
      have ht := h01 true h
      exact Bool.noConfusion ht
    · intro a
      obtain ⟨V, W, hVU, hWU, hjoin, hV, hW⟩ := hcov true a
      cases V <;> cases W
      · exact Bool.noConfusion hjoin
      · exact Or.inr hW
      · exact Or.inl hV
      · exact Or.inl hV
  · rintro ⟨h01, hloc⟩
    constructor
    · intro U hU
      cases U
      · rfl
      · exact absurd hU h01
    · intro U a
      cases U
      · exact ⟨false, false, Or.inl rfl, Or.inl rfl, rfl, ⟨(), rfl⟩, ⟨(), rfl⟩⟩
      · rcases hloc a with ha | h1a
        · exact ⟨true, false, Or.inr rfl, Or.inl rfl, rfl, ha, ⟨(), rfl⟩⟩
        · exact ⟨false, true, Or.inl rfl, Or.inr rfl, rfl, ⟨(), rfl⟩, h1a⟩

/-! ### Part 4: Scheme Positive Witness (`Spec(𝔽₂ × 𝔽₂)`) -/

theorem spec2_witness :
    IsInternalLocal spec2Sheaf ∧ ¬ IsLocalFO (spec2Sheaf.ring twoPtLattice.top) := by
  refine ⟨⟨?_, ?_⟩, unit_reflection_part.2.2.2⟩
  · rintro ⟨u1, u2⟩ hU
    cases u1 <;> cases u2
    · rfl
    · exact Bool.noConfusion hU
    · exact Bool.noConfusion hU
    · exact Bool.noConfusion (congrArg Prod.fst hU)
  · rintro ⟨u1, u2⟩ a
    cases u1 <;> cases u2
    · exact ⟨(false, false), (false, false),
             ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
             ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
             rfl, ⟨(), rfl⟩, ⟨(), rfl⟩⟩
    · cases a
      · exact ⟨(false, false), (false, true),
               ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
               ⟨fun h => Bool.noConfusion h, fun _ => rfl⟩,
               rfl, ⟨(), rfl⟩, ⟨true, rfl⟩⟩
      · exact ⟨(false, true), (false, false),
               ⟨fun h => Bool.noConfusion h, fun _ => rfl⟩,
               ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
               rfl, ⟨true, rfl⟩, ⟨(), rfl⟩⟩
    · cases a
      · exact ⟨(false, false), (true, false),
               ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
               ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩,
               rfl, ⟨(), rfl⟩, ⟨true, rfl⟩⟩
      · exact ⟨(true, false), (false, false),
               ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩,
               ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
               rfl, ⟨true, rfl⟩, ⟨(), rfl⟩⟩
    · rcases a with ⟨a1, a2⟩
      cases a1 <;> cases a2
      · exact ⟨(false, false), (true, true),
               ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
               ⟨fun _ => rfl, fun _ => rfl⟩,
               rfl, ⟨(), rfl⟩, ⟨(true, true), rfl⟩⟩
      · exact ⟨(false, true), (true, false),
               ⟨fun h => Bool.noConfusion h, fun _ => rfl⟩,
               ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩,
               rfl, ⟨true, rfl⟩, ⟨true, rfl⟩⟩
      · exact ⟨(true, false), (false, true),
               ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩,
               ⟨fun h => Bool.noConfusion h, fun _ => rfl⟩,
               rfl, ⟨true, rfl⟩, ⟨true, rfl⟩⟩
      · exact ⟨(true, true), (false, false),
               ⟨fun _ => rfl, fun _ => rfl⟩,
               ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩,
               rfl, ⟨(true, true), rfl⟩, ⟨(), rfl⟩⟩

/-! ### Part 5: Partial-Section Structure & Unintended Non-Scheme Witness -/

theorem partial_section_witness :
    (∀ {Ω : Type} (L : OpenLattice Ω) (O : RingedPresheaf L),
      (∀ s : PartialSec O, secExtends s s) ∧
      (∀ s t u : PartialSec O, secExtends s t → secExtends t u → secExtends s u) ∧
      (∀ s : PartialSec O, secSameDom s s) ∧
      (∀ s t : PartialSec O, secSameDom s t → secSameDom t s) ∧
      (∀ s t u : PartialSec O, secSameDom s t → secSameDom t u → secSameDom s u)) ∧
    ¬ IsInternalLocal (pointPresheaf f2ProdRing) := by
  constructor
  · intro Ω L O
    refine ⟨?_, ?_, fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h1 h2 => h1.trans h2⟩
    · intro s
      exact ⟨L.le_refl s.dom, O.res_id s.dom s.val⟩
    · intro s t u ⟨hst, hst_eq⟩ ⟨htu, htu_eq⟩
      refine ⟨L.le_trans htu hst, ?_⟩
      rw [← O.res_comp htu hst s.val, hst_eq, htu_eq]
  · intro hloc
    exact unit_reflection_part.2.2.2 ((point_internal_local_iff f2ProdRing).mp hloc)

end OMA.P_mo_47116

/-! ### Final Theorem Binding (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_47116.main :=
  ⟨OMA.P_mo_47116.local_fo_char,
   OMA.P_mo_47116.unit_reflection_part,
   OMA.P_mo_47116.point_internal_local_iff,
   OMA.P_mo_47116.spec2_witness,
   OMA.P_mo_47116.partial_section_witness⟩
