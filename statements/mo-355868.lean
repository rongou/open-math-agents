import Mathlib

/-!
# Uniquely describing a polytopal complex by prescribing the local structure around its vertices

Source: https://mathoverflow.net/questions/355868

We disprove the general uniqueness assertion in dimension one, using the boundary
complexes of polygons. Vertices and edges are both indexed in cyclic order, with
edge i joining vertex i to its successor. All facets in this model are segments.
-/
namespace OMA.S_mo_355868

structure Polygon where
  n : ℕ
  hn : 3 ≤ n

def incident (n e v : ℕ) : Prop := v = e ∨ v = (e + 1) % n

/-- The prescribed multiset of facet types at each vertex is {segment, segment}. -/
def twoSegments (P : Polygon) : Prop :=
  ∀ v : Fin P.n, ∃ e₁ e₂ : Fin P.n, e₁ ≠ e₂ ∧
    ∀ e : Fin P.n, incident P.n e.val v.val ↔ e = e₁ ∨ e = e₂

def combinatoriallyEquivalent (P Q : Polygon) : Prop :=
  ∃ (ve : Fin P.n ≃ Fin Q.n) (ee : Fin P.n ≃ Fin Q.n),
    ∀ e v, incident P.n e.val v.val ↔ incident Q.n (ee e).val (ve v).val

theorem main : ∃ P Q : Polygon,
    twoSegments P ∧ twoSegments Q ∧ ¬ combinatoriallyEquivalent P Q := by sorry

end OMA.S_mo_355868
