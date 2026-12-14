import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Seminorm properties and constancy criterion for the local Hölder seminorm on convex subsets of C

Source: https://mathoverflow.net/questions/422715 (question body on the unanswered question).
Credit: @yhay81

For a convex subset $U \subseteq \mathbb{C}$, a Banach (or normed) space $B$, and $\alpha > 0$,
the question defines the local $\alpha$-Hölder seminorm of a function $F : U \to B$ by
$$D_\alpha F = \sup_{\substack{z, w \in U \\ 0 < |z - w| < 1}}
  \frac{\|F(z) - F(w)\|}{|z - w|^\alpha}.$$
This statement formalizes three fundamental properties of `holderSeminorm` for functions with
finite `D_α`:
1. subadditivity: `D_α (F + G) ≤ D_α F + D_α G`;
2. positive homogeneity: `D_α (c • F) = ‖c‖ * D_α F`;
3. constancy on convex sets: if `U` is convex over `ℝ` and `D_α F = 0`, then `F` is constant
   on `U`.

Not stated here: the higher-order norms $\|F\|_{r,\alpha}$ for $r$-times differentiable
functions or textbook references for complex Hölder spaces.
-/

namespace OMA.S_mo_422715

/-- The set of local `α`-Hölder difference quotients of `F` on `U` at distances `0 < ‖z - w‖ < 1`. -/
def holderSet {B : Type} [NormedAddCommGroup B] (U : Set ℂ) (α : ℝ) (F : ℂ → B) : Set ℝ :=
  {r : ℝ | ∃ z ∈ U, ∃ w ∈ U, 0 < ‖z - w‖ ∧ ‖z - w‖ < 1 ∧ r = ‖F z - F w‖ / ‖z - w‖ ^ α}

/-- The local `α`-Hölder seminorm `D_α F`. -/
noncomputable def holderSeminorm {B : Type} [NormedAddCommGroup B]
    (U : Set ℂ) (α : ℝ) (F : ℂ → B) : ℝ :=
  sSup (holderSet U α F)

/-- On any convex set `U ⊆ ℂ`, the local `α`-Hölder seminorm `D_α` is subadditive,
positively homogeneous, and vanishes on bounded-seminorm functions only when they are constant
on `U`. -/
theorem main :
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
      (U : Set ℂ) (α : ℝ), Convex ℝ U → 0 < α →
      (∀ F G : ℂ → B, BddAbove (holderSet U α F) → BddAbove (holderSet U α G) →
        holderSeminorm U α (F + G) ≤ holderSeminorm U α F + holderSeminorm U α G) ∧
      (∀ (c : ℝ) (F : ℂ → B), BddAbove (holderSet U α F) →
        holderSeminorm U α (c • F) = ‖c‖ * holderSeminorm U α F) ∧
      (∀ F : ℂ → B, BddAbove (holderSet U α F) → holderSeminorm U α F = 0 →
        ∀ z ∈ U, ∀ w ∈ U, F z = F w) := by
  sorry

end OMA.S_mo_422715
