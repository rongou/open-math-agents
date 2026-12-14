import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Koopman representation, weakly compact action, Ozawa Popa

Source: https://mathoverflow.net/questions/203977 (question body).

The question considers the Koopman representation $\pi$ of a discrete group $\Gamma$ acting
by measure-preserving transformations on a measure space $(X, \mu)$, acting on $L^2(X, \mu)$
via $(\pi_g f)(x) = f(g^{-1} \cdot x)$, and asks about weak containment after composing with
the Calkin projection.

We formalize the foundational construction and properties of the Koopman representation on
$L^2(X, \mu; E)$ for any normed space $E$ (in particular $E = \mathbb{C}$ or $\mathbb{R}$):
given a group $\Gamma$ acting on a measure space $(X, \mu)$ by measure-preserving
transformations, there exists a family of additive homomorphisms
$\pi : \Gamma \to (L^2(X, \mu; E) \to_+ L^2(X, \mu; E))$ such that:
1. For each $g \in \Gamma$ and $f \in L^2$, $\pi_g f =_{\text{a.e.}} f \circ (g^{-1} \cdot \_)$.
2. Each $\pi_g$ is norm-preserving (`‖π g f‖ = ‖f‖`) and an isometry (`Isometry (π g)`).
3. $\pi$ is a group representation: $\pi_1 f = f$ and $\pi_{g h} f = \pi_g (\pi_h f)$.

Conventions: $L^2(X, \mu; E)$ is `MeasureTheory.Lp E 2 μ`, and the measure-preserving action
is `MulAction Γ X` with `∀ g : Γ, MeasureTheory.MeasurePreserving (g • ·) μ μ`.

Credit: @yhay81

Not stated here: Ozawa-Popa weak compactness of the action, the Calkin projection, or weak
containment in the left regular representation (the open question in the thread).
-/

namespace OMA.S_mo_203977

open MeasureTheory

theorem main :
    ∀ (Γ X E : Type) [Group Γ] [MeasurableSpace X] [NormedAddCommGroup E]
      [MulAction Γ X] (μ : Measure X),
      (∀ g : Γ, MeasurePreserving (g • · : X → X) μ μ) →
      ∃ π : Γ → (Lp E 2 μ →+ Lp E 2 μ),
        (∀ (g : Γ) (f : Lp E 2 μ), π g f =ᵐ[μ] fun x => f (g⁻¹ • x)) ∧
        (∀ (g : Γ) (f : Lp E 2 μ), ‖π g f‖ = ‖f‖) ∧
        (∀ g : Γ, Isometry (π g)) ∧
        (∀ f : Lp E 2 μ, π 1 f = f) ∧
        (∀ (g h : Γ) (f : Lp E 2 μ), π (g * h) f = π g (π h f)) := by
  sorry

end OMA.S_mo_203977
