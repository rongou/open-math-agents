import Mathlib
/-! # Action of splittings on group cohomology of semidirect product
https://mathoverflow.net/questions/394958 -/
namespace OMA.S_mo_394958

/-- Multiplicative factor cochain of a lift. -/
def fac {G X : Type*} [Group G] [Group X] (u : G → X) (g h : G) : X := u g * u h * (u (g*h))⁻¹

/-- Degree two, trivial coefficients, in the central-extension model. The split
 projection is q, A = ker q, and the coefficient group is ker p. The cocycle
 a is written relative to the splitting s. For arbitrary lifts of the two
 splittings, the quotient of the pullback factor sets equals the indicated
 twisted defect up to a coefficient coboundary. -/
theorem main : ∀ {G E X : Type*} [Group G] [Group E] [Group X]
    (q : E →* G) (s : G →* E), (∀ g, q (s g) = g) →
    (∀ a b : q.ker, a*b=b*a) →
    ∀ (a : G → q.ker), (∀ g h, (a (g*h) : E) = a g * s g * a h * (s g)⁻¹) →
    ∀ (p : X →* E), Function.Surjective p → (∀ k : p.ker, ∀ x : X, (k:X)*x=x*k) →
    ∀ (u v t : G → X), (∀ g, p (u g) = s g) → (∀ g, p (v g) = a g) →
    (∀ g, p (t g) = a g * s g) →
    ∃ b : G → p.ker, ∀ g h,
      fac t g h * (fac u g h)⁻¹ =
      (fac (fun i => (b i : X)) g h) * (v g * (u g * v h * (u g)⁻¹) * (v (g*h))⁻¹) := by sorry
end OMA.S_mo_394958
