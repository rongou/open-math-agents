import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# Pointwise L^∞ Bound for U^p Atoms and Atomic Sums

Source: https://mathoverflow.net/questions/255704 (question body).
The question defines Koch–Tataru `U^p`-atoms `a(s) = ∑_k 1_{[t_k, t_{k+1})}(s) v_k`
associated to an increasing partition `t_0 < t_1 < ... < t_n` with `∑_k ‖v_k‖^p = 1`
(for `1 ≤ p`), and atomic decompositions `u = ∑_λ c_λ a_λ` with `U^p`-norm given by the
infimum of `∑_λ |c_λ|`. Here we prove the fundamental `U^p ↪ L^∞` bound:
1. Every `U^p`-atom satisfies `‖a(s)‖ ≤ 1` for all `s ∈ ℝ`.
2. Consequently, every finite atomic sum `u(s) = ∑_j c_j • a_j(s)` satisfies
   `‖u(s)‖ ≤ ∑_j ‖c_j‖` for all `s ∈ ℝ`.

Conventions: `H` is a complex normed space (`[NormedAddCommGroup H] [NormedSpace ℂ H]`),
`t : Fin (n + 1) → ℝ` is `StrictMono`, `v : Fin n → H` satisfies `∑ k, ‖v k‖ ^ p ≤ 1`
for `1 ≤ p`, and `upAtom t v s` is the finite sum of indicator functions on
`Set.Ico (t k.castSucc) (t k.succ)`.

Credit: @yhay81

Not stated here: the Schrödinger propagator `U^p_Δ` and whether `U^p_Δ` is closed under
taking positive and negative parts.
-/

namespace OMA.S_mo_255704

/-- A `U^p`-atom associated to a partition `t : Fin (n + 1) → ℝ` and values `v : Fin n → H`. -/
noncomputable def upAtom {H : Type*} [AddCommMonoid H] {n : ℕ}
    (t : Fin (n + 1) → ℝ) (v : Fin n → H) (s : ℝ) : H :=
  ∑ k : Fin n, Set.indicator (Set.Ico (t k.castSucc) (t k.succ)) (fun _ => v k) s

/-- Every `U^p`-atom (`1 ≤ p`) is pointwise bounded by `1`, and every finite linear
combination of `U^p`-atoms is pointwise bounded by `∑ j, ‖c j‖`. -/
theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (p : ℝ), 1 ≤ p →
      (∀ (n : ℕ) (t : Fin (n + 1) → ℝ) (v : Fin n → H),
        StrictMono t →
        (∑ k : Fin n, ‖v k‖ ^ p) ≤ 1 →
        ∀ s : ℝ, ‖upAtom t v s‖ ≤ 1) ∧
      (∀ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → ℝ → H),
        (∀ j s, ‖a j s‖ ≤ 1) →
        ∀ s : ℝ, ‖∑ j : Fin m, c j • a j s‖ ≤ ∑ j : Fin m, ‖c j‖) := by
  sorry

end OMA.S_mo_255704
