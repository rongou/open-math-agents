import Mathlib.Data.Nat.Basic

/-!
# Techniques for proving relaxed one-wayness: Milovanov's honest injective padding reduction

Source: https://mathoverflow.net/questions/290014
Credit: @yhay81

The question asks for techniques to construct honest injective functions `f` (`|z| ≤ p(|f(z)|)`
for a polynomial `p`) satisfying a relaxed notion of one-wayness (`f` computable in `O(n^c)`
time, `f^{-1}` not computable in `O(n^{tc})` time).

Following Alexey Milovanov's answer, given any time-hierarchy predicate `g : List Bool → Bool`,
we define `f = milovanovF g : List Bool → List Bool` by:
- `f (0^{|x|^3} ++ x) = (if g x then [true, true] else [false, false]) ++ x` for nonempty `x`,
- `f (1^{|x|^3} ++ x) = (if g x then [false, false] else [true, true]) ++ x` for nonempty `x`,
- `f z = [false, true] ++ z` otherwise.

We formalize all three properties of this reduction:
1. **Injectivity:** `milovanovF g` is injective on all `List Bool`.
2. **Polynomial honesty:** For every `z : List Bool`,
   `z.length ≤ (milovanovF g z).length ^ 3 + (milovanovF g z).length`.
3. **Inversion decides `g`:** For every nonempty `x : List Bool` (`1 ≤ x.length`), there
   exists a unique preimage `z` with `milovanovF g z = [true, true] ++ x`, namely
   `z = List.replicate (x.length ^ 3) (!g x) ++ x`, whose first bit satisfies
   `z.head? = some (!g x)`.
-/

namespace OMA.S_mo_290014

/-- A bitstring `z` is `b`-cubically padded if `z = b^{|x|^3} ++ x` for a nonempty `x`. -/
def IsCubicPad (b : Bool) (z : List Bool) : Prop :=
  ∃ x : List Bool, 1 ≤ x.length ∧ z = List.replicate (x.length ^ 3) b ++ x

/-- Milovanov's honest injective padding reduction from a predicate `g : List Bool → Bool`
to a relaxed one-way function `List Bool → List Bool`. -/
noncomputable def milovanovF (g : List Bool → Bool) (z : List Bool) : List Bool :=
  open Classical in
  if h0 : IsCubicPad false z then
    let x := Classical.choose h0
    (if g x then [true, true] else [false, false]) ++ x
  else if h1 : IsCubicPad true z then
    let x := Classical.choose h1
    (if g x then [false, false] else [true, true]) ++ x
  else
    [false, true] ++ z

theorem main :
    ∀ g : List Bool → Bool,
      Function.Injective (milovanovF g) ∧
      (∀ z : List Bool, z.length ≤ (milovanovF g z).length ^ 3 + (milovanovF g z).length) ∧
      (∀ x : List Bool, 1 ≤ x.length →
        ∃ z : List Bool,
          (milovanovF g z = [true, true] ++ x ∧ z.head? = some (!g x)) ∧
          ∀ z' : List Bool, milovanovF g z' = [true, true] ++ x → z' = z) := by
  sorry

end OMA.S_mo_290014
