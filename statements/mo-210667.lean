import Mathlib

/-!
# Coordinates and distances in a non-Euclidean normed plane

MathOverflow 210667 asks for an analogue of the algebraic-independence
criterion for Euclidean distances. All independence below is over ℚ.
Fix the first point at the origin by subtracting its coordinates. For
every integer p ≥ 3 and every n ≥ 4 there is an explicit set of 2n−2
ordinary ℓₚ distances whose algebraic independence is equivalent to that
of the 2n−2 remaining coordinates, for every placement. Use all six edges
among the first four points. Join each additional point to the first two.

There is an obstruction even among the ordinary ℓₚ norms. Every open
interval of exponents above 1 contains an irrational exponent and a
four-point placement with independent normalized coordinates for which
every choice of six pairwise distances is dependent. This is a density
statement about exceptional exponents.

Question: https://mathoverflow.net/questions/210667/
Related literature: D. Kitson and S. C. Power study the (2,2)-tight graph
criterion for infinitesimal rigidity (https://arxiv.org/abs/1304.3385).
T. Sugiyama and S. Tanigawa study generic global rigidity and the
p-Cayley–Menger varieties for even exponents (https://arxiv.org/abs/2402.18190).
-/

noncomputable section
namespace OMA.S_mo_210667

section
open MvPolynomial Set

abbrev FreeVertex (m : ℕ) := Fin 3 ⊕ Fin m

abbrev Vertex (m : ℕ) := Option (FreeVertex m)

abbrev Index (m : ℕ) := FreeVertex m × Bool

def anchor {m : ℕ} (i : Fin 3) : Vertex m := some (.inl i)

def endpoints {m : ℕ} : Index m → Vertex m × Vertex m
  | (.inl i, b) =>
    if i = 0 then (none, if b then anchor 1 else anchor 0)
    else if i = 1 then (if b then (anchor 1,anchor 0) else (none,anchor 2))
    else (if b then anchor 1 else anchor 0,anchor 2)
  | (.inr i, b) => (if b then anchor 0 else none,some (.inr i))

end

section
open Set Function MvPolynomial Filter
open scoped Topology

def normalized {m : ℕ} (u : Vertex m → Bool → ℝ) (i : Index m) : ℝ :=
  u (some i.1) i.2 - u none i.2

end

section
open Set Function MvPolynomial Filter

noncomputable def distanceAt (p : ℝ) (u v : Bool → ℝ) : ℝ :=
  (|v false-u false|^p + |v true-u true|^p)^p⁻¹

noncomputable def measurements {m : ℕ} (p : ℝ) (u : Vertex m → Bool → ℝ) (e : Index m) : ℝ :=
  distanceAt p (u (endpoints e).1) (u (endpoints e).2)

end

open Set Function MvPolynomial Filter
open scoped Topology

theorem main :
    (∀ m : ℕ, Fintype.card (Vertex m) = m+4 ∧ Fintype.card (Index m) = 2*(m+4)-2) ∧
    (∀ (m p : ℕ), 3 ≤ p → ∀ u : Vertex m → Bool → ℝ,
      AlgebraicIndependent ℚ (normalized u) ↔ AlgebraicIndependent ℚ (measurements (p:ℝ) u)) ∧
    (∀ a b : ℝ, 1 < a → a < b →
      ∃ (p : ℝ) (u : Vertex 0 → Bool → ℝ), p ∈ Ioo a b ∧ Irrational p ∧
        AlgebraicIndependent ℚ (normalized u) ∧
        ∀ L : Index 0 → Vertex 0 × Vertex 0, (∀ i, (L i).1 ≠ (L i).2) →
          ¬ AlgebraicIndependent ℚ (fun i => distanceAt p (u (L i).1) (u (L i).2))) := by
  sorry

end OMA.S_mo_210667
