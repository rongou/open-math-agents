import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic

/-!
# Finite-size noise sensitivity of a Boolean circuit minimax value

Source: https://mathoverflow.net/questions/466844

The source asks how the fixed-size minimax success probability depends on the
gate error parameter. We formalize a quantitative continuity bound for the
classical model with one independent Bernoulli output flip at each of the
`m` gates. The noiseless target circuit and noisy simulator range over nonempty
finite families, and the input ranges over a nonempty finite set. A deterministic
simulator evaluation given its gate flips represents an arbitrary fixed circuit
architecture, including a circuit with fewer than `m` effective gates by ignoring
unused flips.

The bound is the probability that at least one of `m` independent trials has
probability mismatch `|p - q|`. It gives a fixed-size modulus of continuity.
It does not rule out narrow transitions as the circuit sizes increase.
-/

namespace OMA.S_mo_466844

open Finset

/-- Evaluate an event under independent Bernoulli gate flips. -/
noncomputable def successProbability (p : ℝ) : (m : ℕ) → ((Fin m → Bool) → Bool) → ℝ
  | 0, event => if event Fin.elim0 then 1 else 0
  | m + 1, event =>
      (1 - p) * successProbability p m (fun flips => event (Fin.cons false flips)) +
        p * successProbability p m (fun flips => event (Fin.cons true flips))

/-- The target is chosen first, then the simulator, then the worst-case input. -/
noncomputable def minimaxValue {m : ℕ} {Target Simulator Input : Type}
    [Fintype Target] [Fintype Simulator] [Fintype Input]
    [Nonempty Target] [Nonempty Simulator] [Nonempty Input]
    (target : Target → Input → Bool)
    (simulate : Simulator → Input → (Fin m → Bool) → Bool) (p : ℝ) : ℝ :=
  univ.inf' univ_nonempty fun a =>
    univ.sup' univ_nonempty fun b =>
      univ.inf' univ_nonempty fun x =>
        successProbability p m (fun flips => decide (target a x = simulate b x flips))

theorem main :
    ∀ (m : ℕ) (Target Simulator Input : Type)
      [Fintype Target] [Fintype Simulator] [Fintype Input]
      [Nonempty Target] [Nonempty Simulator] [Nonempty Input]
      (target : Target → Input → Bool)
      (simulate : Simulator → Input → (Fin m → Bool) → Bool)
      (p q : ℝ), p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 →
        |minimaxValue target simulate p - minimaxValue target simulate q| ≤
          1 - (1 - |p - q|) ^ m := by
  sorry

end OMA.S_mo_466844
