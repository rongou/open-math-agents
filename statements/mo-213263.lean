import Mathlib.Logic.Function.Basic

namespace OMA.S_mo_213263

/-- A 3-simplex `{i, i + 1, j, j + 1}` of the cyclic polytope 3-ball `B_d` on vertices `{0, ..., d + 1}`. -/
structure CyclicFacet (d : Nat) where
  i : Nat
  j : Nat
  hij : i + 1 < j
  hj : j + 1 < d + 2
  deriving DecidableEq

/-- An ordered 2-simplex `{a, b, c}` on vertices `{0, ..., d + 1}`. -/
structure Tri2 (d : Nat) where
  a : Nat
  b : Nat
  c : Nat
  hab : a < b
  hbc : b < c
  hc : c < d + 2
  deriving DecidableEq

/-- The `k`-th 2-face of a 3-simplex `f = {i, i + 1, j, j + 1}`, obtained by omitting vertex `k`. -/
def faceOf {d : Nat} (f : CyclicFacet d) (k : Fin 4) : Tri2 d :=
  match k with
  | ⟨0, _⟩ => ⟨f.i + 1, f.j, f.j + 1, f.hij, Nat.lt_succ_self f.j, f.hj⟩
  | ⟨1, _⟩ => ⟨f.i, f.j, f.j + 1, Nat.lt_trans (Nat.lt_succ_self f.i) f.hij, Nat.lt_succ_self f.j, f.hj⟩
  | ⟨2, _⟩ => ⟨f.i, f.i + 1, f.j + 1, Nat.lt_succ_self f.i, Nat.lt_trans f.hij (Nat.lt_succ_self f.j), f.hj⟩
  | ⟨3, _⟩ => ⟨f.i, f.i + 1, f.j, Nat.lt_succ_self f.i, f.hij, Nat.lt_trans (Nat.lt_succ_self f.j) f.hj⟩

/-- Standard simplicial boundary orientation sign `(-1)^k`. -/
def faceSign (k : Fin 4) : Int :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

/-- Canonical enumeration of all 3-simplices of `B_d`. -/
def allFacets (d : Nat) : List (CyclicFacet d) :=
  (List.range (d + 2)).flatMap fun i =>
    (List.range (d + 2)).filterMap fun j =>
      if h : i + 1 < j ∧ j + 1 < d + 2 then
        some ⟨i, j, h.1, h.2⟩
      else
        none

/-- The four 2-faces of `f` with their orientation signs. -/
def signedFaces {d : Nat} (f : CyclicFacet d) : List (Tri2 d × Int) :=
  [⟨faceOf f ⟨0, by decide⟩, faceSign ⟨0, by decide⟩⟩,
   ⟨faceOf f ⟨1, by decide⟩, faceSign ⟨1, by decide⟩⟩,
   ⟨faceOf f ⟨2, by decide⟩, faceSign ⟨2, by decide⟩⟩,
   ⟨faceOf f ⟨3, by decide⟩, faceSign ⟨3, by decide⟩⟩]

/-- Number of 3-simplices of `B_d` incident to a 2-simplex `t`. -/
def incidenceCount (d : Nat) (t : Tri2 d) : Nat :=
  ((allFacets d).flatMap fun f =>
    (signedFaces f).filter fun p => decide (p.1 = t)).length

/-- Simplicial boundary operator `∂_3 : C_3(B_d; Z) → C_2(B_d; Z)` evaluated at `t`. -/
def boundary3 (d : Nat) (c : CyclicFacet d → Int) (t : Tri2 d) : Int :=
  ((allFacets d).flatMap fun f =>
    (signedFaces f).map fun p => if p.1 = t then p.2 * c f else 0).foldl (· + ·) 0

/-- A 3-chain `c` on `B_d` is a relative 3-cycle in `Z_3(B_d, ∂B_d; Z) = H_3(B_d, ∂B_d; Z)`
    if `∂_3 c` vanishes on every interior 2-simplex (incidence at least 2). -/
def IsRel3Cycle (d : Nat) (c : CyclicFacet d → Int) : Prop :=
  ∀ t : Tri2 d, 2 ≤ incidenceCount d t → boundary3 d c t = 0

/-- Degree of the orientation-preserving pinch map `B_d / ∂B_d → Δ^3 / ∂Δ^3 ≃ S^3` on a 3-chain `c`. -/
def pinchDegree (d : Nat) (c : CyclicFacet d → Int) : Int :=
  ((allFacets d).map c).foldl (· + ·) 0

/-- Signed height of the 4D moment-curve point `(t k, (t k)^2, (t k)^3, (t k)^4)` above
    the supporting hyperplane of facet `f = {i, i + 1, j, j + 1}`. -/
def momentHyperplaneVal {d : Nat} (t : Nat → Int) (f : CyclicFacet d) (k : Nat) : Int :=
  (t k - t f.i) * (t k - t (f.i + 1)) * (t k - t f.j) * (t k - t (f.j + 1))

/-- Main theorem (MathOverflow 213263):
    For every `d ≥ 2`, the 3-dimensional cyclic polytope triangulation `B_d` on `{0, ..., d + 1}`
    with facets `{i, i + 1, j, j + 1}` (`i + 1 < j`, `j + 1 < d + 2`) satisfies:
    (1) `allFacets d` is a duplicate-free enumeration of all facets of `B_d` of cardinality `d * (d - 1) / 2`;
    (2) for every strictly increasing `t : Nat → Int`, every facet is a strict lower facet of the
        4-dimensional cyclic polytope on the moment curve `(t k, (t k)^2, (t k)^3, (t k)^4)`;
    (3) every 2-simplex of `B_d` is incident to at most 2 facets (3-pseudomanifold);
    (4) there exists a fundamental relative 3-cycle `σ` generating `H_3(B_d, ∂B_d; Z) ≅ Z`
        uniquely, whose image under the orientation-preserving pinch map to `H_3(S^3; Z)`
        has degree `d * (d - 1) / 2`. -/
theorem main :
    ∀ d : Nat, 2 ≤ d →
      ((allFacets d).Pairwise (· ≠ ·) ∧
       (∀ f : CyclicFacet d, f ∈ allFacets d) ∧
       (allFacets d).length = d * (d - 1) / 2) ∧
      (∀ (t : Nat → Int), (∀ a b : Nat, a < b → t a < t b) →
        ∀ (f : CyclicFacet d) (k : Nat), k < d + 2 →
          (momentHyperplaneVal t f k = 0 ↔
            k = f.i ∨ k = f.i + 1 ∨ k = f.j ∨ k = f.j + 1) ∧
          (k ≠ f.i → k ≠ f.i + 1 → k ≠ f.j → k ≠ f.j + 1 →
            0 < momentHyperplaneVal t f k)) ∧
      (∀ t : Tri2 d, incidenceCount d t ≤ 2) ∧
      (∃ σ : CyclicFacet d → Int,
        IsRel3Cycle d σ ∧
        (∀ c : CyclicFacet d → Int,
          IsRel3Cycle d c ↔ ∃! m : Int, ∀ f : CyclicFacet d, c f = m * σ f) ∧
        pinchDegree d σ = Int.ofNat (d * (d - 1) / 2)) := by
  sorry

end OMA.S_mo_213263
