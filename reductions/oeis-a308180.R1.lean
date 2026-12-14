import OMAStatements.S_oeis_a308180

/-!
# Reduction of OEIS A308180

For any `T` satisfying `IsQueenTriangle`, the target asserts three independent facts:

1. `T 0 0 = 0` — a **base value**.
2. `∀ n, T n n = n → n = 0` — the diagonal map has **no nonzero fixed points** (a uniqueness claim about `0`).
3. `∀ m n ≥ 1, ∃ k, (fun i => T i i)^[k] m = n ∨ (fun i => T i i)^[k] n = m` — any two positive indices are
   **mutually reachable** by iterating the diagonal map (a connectedness/orbit claim).

These are genuinely different: a point value, a fixed-point exclusion, and an orbit-reachability statement. In particular
(3) is far stronger than (2) — reachability says every pair communicates, while (2) merely excludes a fixed point — and
neither implies (1). Because all three are guarded by the same hypothesis, each `H` keeps the form `IsQueenTriangle T →
…` and `main` applies all three to the same `hT`. ACCEPTED below.
-/

namespace OMA.R_oeis_a308180_R1

open OMA.S_oeis_a308180

/-- The corner value. -/
def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, IsQueenTriangle T → T 0 0 = 0

/-- No nonzero fixed point on the diagonal. -/
def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, IsQueenTriangle T → (∀ n : ℕ, T n n = n → n = 0)

/-- Mutual reachability of positive indices. -/
def H3 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsQueenTriangle T →
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      ∃ k : ℕ, (fun i => T i i)^[k] m = n ∨ (fun i => T i i)^[k] n = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a308180.main := by
  intro h1 h2 h3 T hT
  exact ⟨h1 T hT, h2 T hT, h3 T hT⟩

end OMA.R_oeis_a308180_R1
