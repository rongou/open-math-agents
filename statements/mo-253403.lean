import Mathlib

/-!
# Finite groups acting faithfully on algebraically closed fields of characteristic zero
Source: https://mathoverflow.net/questions/253403
The asker compares the Artin-Schreier theorem (only Z/2Z can "Galois-act" on an algebraically
closed field) with the Lefschetz-fixed-point corollary for even spheres, and asks for a simple
case of the field statement. Claim: in characteristic zero (the case where Kummer theory suffices),
every finite group acting faithfully by ring automorphisms on an algebraically closed field `U`
has order at most 2. Equivalently: a finite proper subextension `V ⊂ U` of an algebraically
closed field of characteristic zero has degree 2 (the group is `Gal(U/V)`).
-/

namespace OMA.S_mo_253403

theorem main : ∀ (U : Type) [Field U] [IsAlgClosed U] [CharZero U]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G U] [FaithfulSMul G U],
    Nat.card G ≤ 2 := by
  sorry

end OMA.S_mo_253403
