import OMAStatements.S_mo_259764
import Mathlib
open OMA.S_mo_259764 Set
private def V {R : Type*} [CommRing R] (I : Ideal R) : Set (MinSpec R) := {p | I ≤ p.val.asIdeal}
private theorem closedV {R : Type*} [CommRing R] (I : Ideal R) : IsClosed (V I) := (PrimeSpectrum.isClosed_zeroLocus (I : Set R)).preimage continuous_subtype_val
private theorem rep {R : Type*} [CommRing R] {s : Set (MinSpec R)} (h : IsClosed s) : ∃ I : Ideal R, V I = s := by
  obtain ⟨t, ht, rfl⟩ := isClosed_induced_iff.mp h
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal t).mp ht
  exact ⟨I, rfl⟩
private theorem sep {R : Type*} [CommRing R] (I J : Ideal R) : avoids (I ⊔ J) ↔ Disjoint (V I) (V J) := by
  rw [Set.disjoint_left]; constructor
  · intro h p hi hj; exact h _ p.property (sup_le hi hj)
  · intro h p hp hij; exact h (a := ⟨⟨p, hp.1.1⟩, hp⟩) (le_sup_left.trans hij) (le_sup_right.trans hij)
private theorem prod {R : Type*} [CommRing R] [IsReduced R] (I J : Ideal R) : I * J = ⊥ ↔ Disjoint (V I)ᶜ (V J)ᶜ := by
  rw [Set.disjoint_left]; constructor
  · intro h p hi hj; exact (p.val.isPrime.mul_le.mp (h ▸ bot_le)).elim hi hj
  · intro h; apply le_antisymm _ bot_le
    rw [← nilradical_eq_bot_iff.mpr inferInstance]
    change I * J ≤ (⊥ : Ideal R).radical
    rw [← Ideal.sInf_minimalPrimes]; apply le_sInf; intro p hp
    let x : MinSpec R := ⟨⟨p, hp.1.1⟩, hp⟩
    by_cases hi : x ∈ V I
    · exact Ideal.mul_le_left.trans hi
    · have hj : x ∈ V J := Classical.byContradiction (h (a := x) hi)
      exact Ideal.mul_le_right.trans hj
theorem OMA.solution : type_of% @OMA.S_mo_259764.main := by
  intro R _ _; constructor
  · intro h; constructor; intro s t hs ht hd
    obtain ⟨I,rfl⟩ := rep hs; obtain ⟨J,rfl⟩ := rep ht
    obtain ⟨A,B,hab,ha,hb⟩ := h I J ((sep I J).mpr hd)
    exact ⟨_,_,(closedV A).isOpen_compl,(closedV B).isOpen_compl, (sep I A).mp ha |>.subset_compl_right, (sep J B).mp hb |>.subset_compl_right,(prod A B).mp hab⟩
  · intro hn I J h; obtain ⟨u,v,hu,hv,hi,hj,hd⟩ := hn.normal _ _ (closedV I) (closedV J) ((sep I J).mp h)
    obtain ⟨A,ha⟩ := rep hu.isClosed_compl; obtain ⟨B,hb⟩ := rep hv.isClosed_compl
    refine ⟨A,B,(prod A B).mpr (by simpa [ha,hb] using hd),(sep I A).mpr ?_,(sep J B).mpr ?_⟩
    · rw [ha, Set.disjoint_compl_right_iff_subset]; exact hi
    · rw [hb, Set.disjoint_compl_right_iff_subset]; exact hj
