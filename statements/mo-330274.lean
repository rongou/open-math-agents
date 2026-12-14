import Mathlib

/-!
# Formal smoothness and free differentials over a characteristic-zero field

Source: https://mathoverflow.net/questions/330274/formally-smooth-algebra-of-a-field
Credit: @Rainbows4Blood

The question concerns an arbitrary local commutative algebra over a field of
characteristic zero. Formal smoothness is the algebraic lifting property for
nilpotent ideals. Freeness refers to the module of relative Kähler differentials
over the local algebra itself.
-/

namespace OMA.S_mo_330274

theorem main :
    ∀ (k : Type*) [Field k] [CharZero k]
      (R : Type*) [CommRing R] [IsLocalRing R] [Algebra k R],
      Algebra.FormallySmooth k R ↔ Module.Free R (KaehlerDifferential k R) := by
  sorry

end OMA.S_mo_330274
