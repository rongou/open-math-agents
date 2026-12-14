import FormalConjectures.Millennium.PvsNP
import Mathlib

/-!
# Derandomization of `P = BPP` via the `(2/3, 1/3)` Acceptance-Probability Promise Problem

Reduces `ComplexityTheory.P_eq_BPP` (`P = BPP`) to two canonical statements in complexity theory:

- `H1` (First-projection closure of `IsPolyTime`): for every polynomial-time decision problem
  `L : List Bool → Bool`, the coin-ignoring verifier `(x, _) ↦ L x` is polynomial-time computable
  (yielding `P ⊆ BPP` via the zero-coin polynomial `p = 0`).
- `H2` (Deterministic resolution of the `(2/3, 1/3)` Acceptance-Probability Promise Problem,
  CAPP / Promise-BPP): every polynomial-time predicate `R(x, r)` with randomness length `p(|x|)`
  admits a polynomial-time decider `D` that outputs `true` whenever `Pr_r[R(x, r) = true] ≥ 2/3`
  and outputs `false` whenever `Pr_r[R(x, r) = true] ≤ 1/3`.

In `main`, `P ⊆ BPP` follows from `H1` with `p = 0` (`1 / 1 ≥ 2 / 3`), and `BPP ⊆ P` follows
from `H2` using exact Boolean-complement Finset counting
`card {r | R(x, r) = true} + card {r | R(x, r) = false} = 2 ^ (p.eval x.length)` to convert
`Pr_r[R(x, r) = false] ≥ 2 / 3` into `Pr_r[R(x, r) = true] ≤ 1 / 3`.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R4

open ComplexityTheory

private lemma card_filter_true_add_false (m : ℕ) (f : (Fin m → Bool) → Bool) :
    (Finset.univ.filter fun r : Fin m → Bool => f r = true).card +
    (Finset.univ.filter fun r : Fin m → Bool => f r = false).card = 2 ^ m := by
  have hdisj : Disjoint (Finset.univ.filter fun r : Fin m → Bool => f r = true)
      (Finset.univ.filter fun r : Fin m → Bool => f r = false) := by
    rw [Finset.disjoint_filter]
    intro r _ ht hf
    rw [ht] at hf
    cases hf
  have hunion : (Finset.univ.filter fun r : Fin m → Bool => f r = true) ∪
      (Finset.univ.filter fun r : Fin m → Bool => f r = false) = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f r <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- H1: Every polynomial-time decision problem `L : List Bool → Bool` lifts to a polynomial-time
two-input verifier `(x, _) ↦ L x` that ignores its second argument. -/
def H1 : Prop :=
  ∀ L : DecisionProblem, IsPolyTime L →
    IsPolyTime (fun p : List Bool × List Bool => L p.1)

/-- H2: Deterministic polynomial-time resolution of the `(2/3, 1/3)` Acceptance-Probability
Promise Problem (CAPP) for polynomial-time predicates `R(x, r)`. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool), IsPolyTime R →
    ∃ D : DecisionProblem, IsPolyTime D ∧
      ∀ x : List Bool,
        ((2 : ℚ) / 3 ≤
          ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
            R (x, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval x.length) →
          D x = true) ∧
        (((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
            R (x, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval x.length) ≤
          (1 : ℚ) / 3 →
          D x = false)

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_eq_BPP := by
  intro h1 h2
  apply Set.Subset.antisymm
  · intro L hL
    refine ⟨0, fun p => L p.1, h1 L hL, fun x => ?_⟩
    simp
    norm_num
  · intro L hL
    obtain ⟨p, R, hR_poly, hR_prob⟩ := hL
    obtain ⟨D, hD_poly, hD_spec⟩ := h2 p R hR_poly
    have hEq : D = L := by
      funext x
      have hx := hR_prob x
      have hspec := hD_spec x
      cases hLx : L x with
      | true =>
        rw [hLx] at hx
        exact hspec.1 hx
      | false =>
        rw [hLx] at hx
        have hsum := card_filter_true_add_false (p.eval x.length) (fun r => R (x, List.ofFn r))
        have hsum_q :
            ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
              R (x, List.ofFn r) = true).card : ℚ) +
            ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
              R (x, List.ofFn r) = false).card : ℚ) = (2 : ℚ) ^ (p.eval x.length) := by
          exact_mod_cast hsum
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (p.eval x.length) := by positivity
        have hprob_sum :
            ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
              R (x, List.ofFn r) = true).card : ℚ) / (2 : ℚ) ^ (p.eval x.length) +
            ((Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
              R (x, List.ofFn r) = false).card : ℚ) / (2 : ℚ) ^ (p.eval x.length) = 1 := by
          rw [← add_div, hsum_q, div_self hpos.ne']
        exact hspec.2 (by linarith)
    change IsPolyTime L
    rwa [← hEq]

end OMA.R_ComplexityTheory_P_eq_BPP_R4
