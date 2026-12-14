import Mathlib

/-!
# Can a generic rope exert the same force as a rope with loops?

Source: https://mathoverflow.net/questions/364543
Credit: @PRabahy

**Reading chosen (please check).** Read literally, the source's question ("if `γ` is generic and
`F_γ = F_{γ'}`, must `γ'` be generic?") has a trivial negative answer: for a generic `γ = [a, b]`
and `γ' = [a, m, b]` with `m` the midpoint of `ab`, both segments of `γ'` have the direction of
`ab`, so `F_{γ'} = F_γ`, but `a, m, b` are collinear. The asker clearly means something else: the
title asks whether a generic rope can exert the same force as a rope *with loops*, the asker
believes a non-generic `γ'` "must have at least three loops", and the follow-up Question' asks for
`γ'` to be "guaranteed not to have any self-intersections (that is, `S(γ')` has no loops)". This
file states that reading: a rope with the same force as a generic rope has no self-intersections.

A rope in `ℝ³` is a sequence of points `γ = (x_1, …, x_m)` supported on
`S(γ) = ⋃_{j=1}^{m-1} [x_j, x_{j+1}]`. Its `j`-th segment has direction
`τ_j = (x_{j+1} - x_j) / |x_{j+1} - x_j|`, and its force is the vector-valued measure
`F_γ = ∑_{j=1}^{m-1} τ_j (δ_{x_{j+1}} - δ_{x_j})`. The rope `γ` is generic if its points are in
general position: all distinct, no three collinear and no four coplanar.

Conventions. A rope is a list of points of `EuclideanSpace ℝ (Fin 3)`; consecutive points are
distinct, since otherwise `τ_j` is undefined (the source's earlier question 364158, which
introduces these ropes, uses the same model). `F_γ` is a finite combination of Dirac masses, so it
is recorded as the function sending a point `z` to the vector mass `F_γ({z})`; two such measures
are equal exactly when these functions are equal. "No self-intersections" means: consecutive
segments meet only at their shared endpoint, and non-consecutive segments are disjoint (as for a
generic rope, per the source).
-/

namespace OMA.S_mo_364543

/-- Points of `ℝ³`. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A rope: a sequence of points in which consecutive points are distinct. -/
def IsRope (γ : List E) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < γ.length), γ[i] ≠ γ[i + 1]

/-- The unit direction `(b - a) / |b - a|` of the segment from `a` to `b`. -/
noncomputable def direction (a b : E) : E :=
  ‖b - a‖⁻¹ • (b - a)

open Classical in
/-- The force `F_γ = ∑_j τ_j (δ_{x_{j+1}} - δ_{x_j})`, recorded as the vector mass it puts on each
point `z`. -/
noncomputable def force (γ : List E) (z : E) : E :=
  ((γ.zip γ.tail).map fun p =>
    ((if z = p.2 then (1 : ℝ) else 0) - (if z = p.1 then 1 else 0)) • direction p.1 p.2).sum

/-- `γ` is generic: its points are all distinct, no three are collinear and no four coplanar. -/
def IsGeneric (γ : List E) : Prop :=
  γ.Nodup ∧
  (∀ a ∈ γ, ∀ b ∈ γ, ∀ c ∈ γ, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ ({a, b, c} : Set E)) ∧
  (∀ a ∈ γ, ∀ b ∈ γ, ∀ c ∈ γ, ∀ d ∈ γ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ Coplanar ℝ ({a, b, c, d} : Set E))

/-- `S(γ)` has no loops: consecutive segments meet only at their shared point, and
non-consecutive segments are disjoint. -/
def NoSelfIntersection (γ : List E) : Prop :=
  (∀ (i : ℕ) (h : i + 2 < γ.length),
    segment ℝ γ[i] γ[i + 1] ∩ segment ℝ γ[i + 1] γ[i + 2] = {γ[i + 1]}) ∧
  (∀ (i j : ℕ) (hi : i + 1 < γ.length) (hj : j + 1 < γ.length), i + 2 ≤ j →
    Disjoint (segment ℝ γ[i] γ[i + 1]) (segment ℝ γ[j] γ[j + 1]))

/-- A rope with the same force as a generic rope has no self-intersections. -/
theorem main : ∀ γ γ' : List E, IsRope γ → IsRope γ' → IsGeneric γ →
    force γ = force γ' → NoSelfIntersection γ' := by
  sorry

end OMA.S_mo_364543
