import Mathlib

/-!
# Expected time to reach a binary string by random adjacent swaps

Formalization by jh005479-sudo with Codex. Question by MathOverflow user16215, 15 March 2013:
https://mathoverflow.net/questions/124640/random-walk-on-the-hypercube

A state records the positions of the k ones in a string of length n+1.
Each step chooses one of the n adjacent pairs uniformly and independently.
Swapping equal bits leaves the string unchanged. The survival probability
at time j includes time zero: it is the probability of avoiding the target
at all times from 0 through j. Thus its sum is the mean first hitting time.

The answer is a finite determinant ratio in the starting and target strings.
The row at the target fixes its hitting time to zero. The matrix uses integer
entries and can be formed directly by enumerating subsets and adjacent pairs.
The random choice requires n>0; a one-position string of a given weight has
only one possible state and is already at its target.
-/

namespace OMA.S_mo_124640

abbrev State (n k : ℕ) := {s : Finset (Fin (n+1)) // s.card = k}

def step {n k : ℕ} (i : Fin n) (s : State n k) : State n k :=
  ⟨s.val.map (Equiv.swap i.castSucc i.succ).toEmbedding, (Finset.card_map _).trans s.property⟩

noncomputable def survival {n k : ℕ} (t : State n k) : ℕ → State n k → ℝ
  | 0, s => if s=t then 0 else 1
  | j+1, s => if s=t then 0 else (∑ i : Fin n, survival t j (step i s)) / n

def ground {n k : ℕ} (t : State n k) : Matrix (State n k) (State n k) ℝ :=
  Matrix.of fun s y =>
    if s=t then (if s=y then 1 else 0)
    else (if s=y then (n : ℝ) else 0) - ∑ i : Fin n, (if step i s=y then (1 : ℝ) else 0)

def load {n k : ℕ} (t s : State n k) : ℝ := if s=t then 0 else n

theorem main : ∀ (n k : ℕ), 0 < n → ∀ (s t : State n k),
    (ground t).det ≠ 0 ∧
      HasSum (fun j => survival t j s)
        (((ground t).updateCol s (load t)).det / (ground t).det) := by
  sorry

end OMA.S_mo_124640
