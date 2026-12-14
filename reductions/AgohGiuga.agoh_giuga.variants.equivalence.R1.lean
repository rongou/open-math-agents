import FormalConjectures.Wikipedia.AgohGiuga

/-!
# Reduction of the Agoh–Giuga equivalence

`AgohGiuga.agoh_giuga.variants.equivalence` states that the congruence form of the Agoh–Giuga
conjecture is equivalent to its sum form. An equivalence between two different formulations has
two directions, and each direction is a separate computation: one converts a congruence over all
primes into a sum identity, the other goes back. Neither direction implies the other.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_equivalence_R1

open AgohGiuga

/-- From the congruence form to the sum form. -/
def H1 : Prop := AgohGiugaCongr → AgohGiugaSum

/-- From the sum form to the congruence form. -/
def H2 : Prop := AgohGiugaSum → AgohGiugaCongr

theorem main : H1 → H2 → type_of% @AgohGiuga.agoh_giuga.variants.equivalence := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_equivalence_R1
