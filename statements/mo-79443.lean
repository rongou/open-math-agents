import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Higher K-theory of Orlik-Solomon algebras (and possible generalizations?)

Source: https://mathoverflow.net/questions/79443
Credit: @yhay81

The question defines the Orlik-Solomon algebra `A(M) = E / J` of a matroid `M` on `[n]` using the
exterior algebra `E = k⟨e_1, ..., e_n⟩` and the Orlik-Solomon boundary operator
`∂ e_S = ∑_{i=1}^t (-1)^{i-1} e_{j_1} ∧ ... ∧ ê_{j_i} ∧ ... ∧ e_{j_t}` for `S = {j_1 < ... < j_t}`.
We model `E` as `Finset (Fin n) → k` with basis `e_S` (`basis S`), wedge product `wedge`, and
boundary operator `boundary`, and formalize the fundamental differential graded algebra identities:
(1) `∂ (∂ x) = 0` for all `x ∈ E`;
(2) `∂ e_S` has the explicit alternating sum formula over elements of `S`;
(3) `∂` is a degree `-1` graded derivation:
`∂ (e_S ∧ e_T) = (∂ e_S) ∧ e_T + (-1)^|S| • (e_S ∧ ∂ e_T)`.
-/

namespace OMA.S_mo_79443

/-- Number of elements of `S` strictly less than `a`. -/
def pos {n : ℕ} (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  (S.filter (· < a)).card

/-- Number of inversions `(a, b) ∈ S × T` with `b < a`. -/
def invCount {n : ℕ} (S T : Finset (Fin n)) : ℕ :=
  ∑ a ∈ S, (T.filter (· < a)).card

/-- Standard basis vector `e_S` of the exterior algebra `Finset (Fin n) → k`. -/
def basis (k : Type) [CommRing k] {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) → k :=
  fun U => if U = S then 1 else 0

/-- The Orlik-Solomon boundary operator `∂` on `Finset (Fin n) → k`. -/
def boundary {k : Type} [CommRing k] {n : ℕ}
    (x : Finset (Fin n) → k) : Finset (Fin n) → k :=
  fun U => ∑ a ∈ Uᶜ, (-1 : k) ^ pos U a * x (insert a U)

/-- The exterior (wedge) product on `Finset (Fin n) → k`. -/
def wedge {k : Type} [CommRing k] {n : ℕ}
    (x y : Finset (Fin n) → k) : Finset (Fin n) → k :=
  fun U =>
    ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      if Disjoint S T ∧ S ∪ T = U then (-1 : k) ^ invCount S T * x S * y T else 0

theorem main :
    ∀ (k : Type) [CommRing k] (n : ℕ)
      (x : Finset (Fin n) → k) (S T : Finset (Fin n)),
      boundary (boundary x) = 0 ∧
      (∀ U : Finset (Fin n),
        boundary (basis k S) U = ∑ a ∈ S, if U = S.erase a then (-1 : k) ^ pos S a else 0) ∧
      boundary (wedge (basis k S) (basis k T)) =
        wedge (boundary (basis k S)) (basis k T) +
          (-1 : k) ^ S.card • wedge (basis k S) (boundary (basis k T)) := by
  sorry

end OMA.S_mo_79443
