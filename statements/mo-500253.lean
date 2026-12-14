import Mathlib

/-!
# A recursion for the stationary partition in Woodin's proof
https://mathoverflow.net/questions/500253

The embedding is only used to supply infinite cardinals κ ≤ λ. Work with
their initial ordinals, represented by ToType, and the successor cardinal
of λ. Use the Ulam matrix construction in ZFC. Fix arbitrary injections
of the proper initial segments into λ, not a stationary partition.
Take the first row with cofinally many stationary cells. Recursively take
the least such column above all earlier choices, then give the unused
points to the first part. This is transfinite recursion with parameters,
not a claim of parameter-free definability or effective computability.
-/

open Set Cardinal Order

universe u

namespace OMA.S_mo_500253

abbrev Idx (c : Cardinal.{u}) := c.ord.ToType

abbrev Matrix (L : Cardinal.{u}) :=
  (x : Idx (succ L)) → Iio x ↪ Idx L

def omegaPoints (L : Cardinal.{u}) : Set (Idx (succ L)) :=
  {x | Order.cof (Iio x) = ℵ₀}

def cell {L : Cardinal.{u}} (e : Matrix L) (r : Idx L) (a : Idx (succ L)) :
    Set (Idx (succ L)) :=
  {x | x ∈ omegaPoints L ∧ ∃ h : a < x, e x ⟨a, h⟩ = r}

def good {L : Cardinal.{u}} (e : Matrix L) (r : Idx L) : Set (Idx (succ L)) :=
  {a | IsStationary (cell e r a)}

def part {K L : Cardinal.{u}} (e : Matrix L) (r : Idx L)
    (a : Idx K → Idx (succ L)) (z i : Idx K) : Set (Idx (succ L)) :=
  cell e r (a i) ∪ {x | i = z ∧ x ∈ omegaPoints L ∧ ∀ j, x ∉ cell e r (a j)}

theorem main :
    ∀ K L : Cardinal.{u}, ℵ₀ ≤ K → K ≤ L →
    Nonempty (Matrix L) ∧ ∀ e : Matrix L,
    ∃ (r : Idx L) (a : Idx K → Idx (succ L)) (z : Idx K),
      IsLeast {b | IsCofinal (good e b)} r ∧
      (∀ i, IsLeast {b | b ∈ good e r ∧ ∀ j < i, a j < b} (a i)) ∧
      IsLeast univ z ∧
      (∀ i, IsStationary (part e r a z i)) ∧
      Pairwise (fun i j => Disjoint (part e r a z i) (part e r a z j)) ∧
      (⋃ i, part e r a z i) = omegaPoints L := by sorry

end OMA.S_mo_500253
