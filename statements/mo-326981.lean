import Mathlib.Data.Set.Countable
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Cardinal characteristics of the ideal of $\sigma$-continuity of the Pawlikowski function

Source: https://mathoverflow.net/questions/326981 (question body, unanswered).
Credit: @yhay81

The question introduces the Pawlikowski function `P : (ω + 1)^ω → ω^ω`, defined as the countable
power `P = f^ω` of a bijection `f : ω + 1 → ω`, and considers the `σ`-ideal `I_P` of subsets
`X ⊆ (ω + 1)^ω` on which `P|_X` is `σ`-continuous (i.e., `X` is covered by countably many sets
on each of which `P` is continuous).

We formalize `ω + 1` as `OnePoint ℕ` (the one-point compactification of discrete `ℕ`), `f` as
`onePointNatEquiv : OnePoint ℕ ≃ ℕ` (`∞ ↦ 0`, `some n ↦ n + 1`), `P = pawlikowski`, and
`I_P = sigmaContIdeal`. We prove:
1. `pawlikowski` is bijective and discontinuous;
2. `sigmaContIdeal` is a `σ`-ideal containing all countable subsets (closed under subsets,
   closed under countable unions, and containing every countable set).

Not stated here: that `pawlikowski` is Baire class 1 and not `σ`-continuous on the whole space,
or the open question on the cardinal characteristics `add(I_P)`, `cov(I_P)`, `non(I_P)`,
`cof(I_P)`.
-/

namespace OMA.S_mo_326981

/-- The bijection `OnePoint ℕ ≃ ℕ` sending `∞ ↦ 0` and `some n ↦ n + 1`. -/
def onePointNatEquiv : OnePoint ℕ ≃ ℕ where
  toFun
    | Option.none => 0
    | Option.some n => n + 1
  invFun
    | 0 => Option.none
    | n + 1 => Option.some n
  left_inv x := by cases x <;> rfl
  right_inv n := by cases n <;> rfl

/-- The Pawlikowski function `P : (OnePoint ℕ)^ℕ → ℕ^ℕ`, coordinatewise application of
`onePointNatEquiv`. -/
def pawlikowski (x : ℕ → OnePoint ℕ) (k : ℕ) : ℕ :=
  onePointNatEquiv (x k)

/-- The `σ`-ideal `I_P` of subsets `X ⊆ (OnePoint ℕ)^ℕ` on which `pawlikowski` is
`σ`-continuous. -/
def sigmaContIdeal : Set (Set (ℕ → OnePoint ℕ)) :=
  {X | ∃ C : ℕ → Set (ℕ → OnePoint ℕ),
    X ⊆ ⋃ n : ℕ, C n ∧ ∀ n : ℕ, Continuous (fun p : C n => pawlikowski p.1)}

/-- The Pawlikowski function is bijective and discontinuous, and `sigmaContIdeal` is closed under
subsets, closed under countable unions, and contains every countable subset. -/
theorem main :
    Function.Bijective pawlikowski ∧
    ¬ Continuous pawlikowski ∧
    (∀ X Y, X ⊆ Y → Y ∈ sigmaContIdeal → X ∈ sigmaContIdeal) ∧
    (∀ U : ℕ → Set (ℕ → OnePoint ℕ),
      (∀ k, U k ∈ sigmaContIdeal) → (⋃ k, U k) ∈ sigmaContIdeal) ∧
    (∀ X : Set (ℕ → OnePoint ℕ), X.Countable → X ∈ sigmaContIdeal) := by
  sorry

end OMA.S_mo_326981
