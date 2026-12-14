import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.LiminfLimsup

/-!
# The asymptotic radius functional `F(h) = limsup ‖f_i - h‖` is 1-Lipschitz and convex

Source: https://mathoverflow.net/questions/479235, question body ("Consider now the
variational problem of minimising the functional $F(h) := \limsup_{i \to \infty}
\|f_i - h\|_{L^1}$ for some fixed sequence of functions $f_i \in L^1([0, 1])$, over all
$h \in L^1([0, 1])$.").

In Mathlib, we state the two basic analytical properties of this functional in any real
normed space `E` (`[NormedAddCommGroup E] [NormedSpace ℝ E]`): for any norm-bounded
sequence `f : ℕ → E` (`∃ R : ℝ, ∀ i, ‖f i‖ ≤ R`), the functional
`F h := Filter.limsup (fun i => ‖f i - h‖) Filter.atTop` is 1-Lipschitz
(`|F h₁ - F h₂| ≤ ‖h₁ - h₂‖`) and convex on `Set.univ` (`ConvexOn ℝ Set.univ F`).

Credit: @yhay81

Not stated here: the `L^∞` limit of the variational problem or the infinity Laplace equation.
-/

namespace OMA.S_mo_479235

open Filter

noncomputable def asympRadius {E : Type} [NormedAddCommGroup E] (f : ℕ → E) (h : E) : ℝ :=
  limsup (fun i => ‖f i - h‖) atTop

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℕ → E),
      (∃ R : ℝ, ∀ i : ℕ, ‖f i‖ ≤ R) →
        (∀ h₁ h₂ : E, |asympRadius f h₁ - asympRadius f h₂| ≤ ‖h₁ - h₂‖) ∧
        ConvexOn ℝ Set.univ (asympRadius f) := by
  sorry

end OMA.S_mo_479235
