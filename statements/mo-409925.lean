import Mathlib
/-! # Are unramified simple Rapoport-Zink spaces smooth?
https://mathoverflow.net/questions/409925

Use the height-two Lubin–Tate chart `R[[X]]` with largest ideal of definition `(π,X)` over a coefficient DVR with residue field `k`. Formal smoothness and local formal finite type are given in the question. The obstructions for the other convention are non-adicity and the nonreduced special fiber of the second truncation (a smooth scheme over a field is reduced). The obstructions only need a residue map killing π. -/
namespace OMA.S_mo_409925
open PowerSeries
 theorem main : ∀ (R k : Type) [CommRing R] [Field k] (q : R →+* k) (π : R), q π = 0 →
  let P := Ideal.span ({C π} : Set (PowerSeries R))
  let I := Ideal.span ({C π, X} : Set (PowerSeries R))
  (∀ n : ℕ, ¬ I^n ≤ P) ∧ ¬ IsReduced (PowerSeries R ⧸ (P ⊔ I^2)) := by sorry
end OMA.S_mo_409925
