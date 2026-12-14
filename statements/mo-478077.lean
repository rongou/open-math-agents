import Mathlib

/-!
# Ramification of the relative Jacobian quotient
Source: https://mathoverflow.net/questions/478077

We prove a local statement for any holomorphic map q over the complex line
with the fiberwise holomorphic covering property in the question. Take J to
be the relative Jacobian and p its smooth projection. At each q(x), choose
a holomorphic submersion chart c x, whose first coordinate is p. Its second
coordinate restricts to a chart on that fiber. The covering hypothesis is
used only in the form of a holomorphic inverse branch on that one fiber,
with no dependence on the base required. For the stated quotients these
branches are the local lifts from the translation quotient by the lattice
or by the cyclic period group. No uniform choice of periods is needed.

The conclusion gives both the nonsingular complex differential in these
coordinates and a two-sided inverse germ for q itself, analytic in the
target chart. This applies to every point over every exceptional value too.
-/

namespace OMA.S_mo_478077

open Filter Topology

theorem main :
    ∀ {J : Type} [TopologicalSpace J] (p : J → ℂ) (q : ℂ × ℂ → J)
      (c : ℂ × ℂ → OpenPartialHomeomorph J (ℂ × ℂ)),
      Continuous q →
      (∀ x, p (q x) = x.1) →
      (∀ x, q x ∈ (c x).source) →
      (∀ x y, y ∈ (c x).source → (c x y).1 = p y) →
      (∀ x, AnalyticAt ℂ (c x ∘ q) x) →
      (∀ x, ∃ b : ℂ → ℂ, AnalyticAt ℂ b (c x (q x)).2 ∧
        ∀ᶠ z in 𝓝 x.2, b (c x (q (x.1, z))).2 = z) →
      ∀ x, Function.Bijective (fderiv ℂ (c x ∘ q) x) ∧
        ∃ g : J → ℂ × ℂ, AnalyticAt ℂ (g ∘ (c x).symm) (c x (q x)) ∧
          (∀ᶠ w in 𝓝 x, g (q w) = w) ∧
          (∀ᶠ y in 𝓝 (q x), q (g y) = y) := by
  sorry

end OMA.S_mo_478077
