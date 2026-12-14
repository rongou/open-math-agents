import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Cofinite
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Hyperreal ultrapower `ℝ^ℕ / U` is a proper non-Archimedean ordered field extension of `ℝ`

Source: https://mathoverflow.net/questions/368381 (question body).
The question considers ultrapowers `ℝ^U` of the real numbers with respect to non-principal
ultrafilters `U` on `ℕ`, regarded as extensions of the field `ℝ`. We formalize the foundational
extension structure for any non-principal ultrafilter `U : Ultrafilter ℕ`
(`(U : Filter ℕ) ≤ Filter.cofinite`): the ultrapower `Filter.Germ (U : Filter ℕ) ℝ` admits a
strictly order-preserving ring embedding `embed : ℝ →+* Filter.Germ (U : Filter ℕ) ℝ` (given by
constant sequences `Filter.Germ.const`) that is not surjective, and contains both a positive
infinitesimal `ε` (`0 < ε ∧ ∀ r : ℝ, 0 < r → ε < embed r`) and a positive infinite element `ω`
(`∀ r : ℝ, embed r < ω`).
Credit: @yhay81

Not stated here: the open set-theoretic question of whether ZFC proves the existence of
non-principal ultrafilters `U, V` on `ℕ` whose ultrapowers `ℝ^U` and `ℝ^V` are not isomorphic as
field extensions of `ℝ`.
-/

namespace OMA.S_mo_368381

open Filter

theorem main :
    ∀ (U : Ultrafilter ℕ),
      (U : Filter ℕ) ≤ Filter.cofinite →
      ∃ embed : ℝ →+* Filter.Germ (U : Filter ℕ) ℝ,
        StrictMono embed ∧
        ¬ Function.Surjective embed ∧
        (∃ ε : Filter.Germ (U : Filter ℕ) ℝ,
          0 < ε ∧ ∀ r : ℝ, 0 < r → ε < embed r) ∧
        (∃ ω : Filter.Germ (U : Filter ℕ) ℝ,
          ∀ r : ℝ, embed r < ω) := by
  sorry

end OMA.S_mo_368381
