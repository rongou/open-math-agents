import Mathlib.Data.Int.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Equivalence of LOOP and SRL programs

Source: https://mathoverflow.net/questions/152248 (question body: the Simple Register Language
(SRL) over `ℤ^k` whose programs are bijections `ℤ^k → ℤ^k`, and the 2-register example
`for x { inc y }; inc x` implementing `(x, y) ↦ (x + 1, y + x)`).
Credit: @yhay81

We define the inductive syntax `SRL k` with `inc i`, `dec i`, `seq P Q`, and `loop i P`, a
syntactic predicate `modifies i P` and well-formedness predicate `WellFormed P` (requiring loop
bodies not to modify their loop counter), and the forward/backward semantics `evalPair P`. We state:
1. For every well-formed `P : SRL k`, `(evalPair P).1` and `(evalPair P).2` are two-sided inverses
   (hence `(evalPair P).1` is a bijection `(Fin k → ℤ) → (Fin k → ℤ)`).
2. The 2-register example program `seq (loop 0 (inc 1)) (inc 0)` is well-formed and evaluates
   `r : Fin 2 → ℤ` to `(r 0 + 1, r 1 + r 0)`.

Not stated here: decidability of program equivalence for SRL programs.
-/

namespace OMA.S_mo_152248

/-- Syntax of Simple Register Language (SRL) programs over `k` integer registers. -/
inductive SRL (k : ℕ) where
  | inc : Fin k → SRL k
  | dec : Fin k → SRL k
  | seq : SRL k → SRL k → SRL k
  | loop : Fin k → SRL k → SRL k

/-- Whether register `i` is syntactically modified by `P`. -/
def modifies {k : ℕ} (i : Fin k) : SRL k → Bool
  | .inc j => i == j
  | .dec j => i == j
  | .seq P Q => modifies i P || modifies i Q
  | .loop _ P => modifies i P

/-- Well-formedness: no loop body modifies its own loop counter register. -/
def WellFormed {k : ℕ} : SRL k → Prop
  | .inc _ => True
  | .dec _ => True
  | .seq P Q => WellFormed P ∧ WellFormed Q
  | .loop i P => WellFormed P ∧ modifies i P = false

/-- Forward and backward semantics of an SRL program on `Fin k → ℤ`. -/
def evalPair {k : ℕ} : SRL k → ((Fin k → ℤ) → (Fin k → ℤ)) × ((Fin k → ℤ) → (Fin k → ℤ))
  | .inc i =>
    (fun r j => if j = i then r j + 1 else r j,
     fun r j => if j = i then r j - 1 else r j)
  | .dec i =>
    (fun r j => if j = i then r j - 1 else r j,
     fun r j => if j = i then r j + 1 else r j)
  | .seq P Q =>
    let p := evalPair P
    let q := evalPair Q
    (fun r => q.1 (p.1 r), fun r => p.2 (q.2 r))
  | .loop i P =>
    let p := evalPair P
    (fun r => if 0 ≤ r i then p.1^[(r i).toNat] r else p.2^[(-r i).toNat] r,
     fun r => if 0 ≤ r i then p.2^[(r i).toNat] r else p.1^[(-r i).toNat] r)

theorem main :
    (∀ (k : ℕ) (P : SRL k), WellFormed P →
      (∀ r : Fin k → ℤ, (evalPair P).2 ((evalPair P).1 r) = r) ∧
      (∀ r : Fin k → ℤ, (evalPair P).1 ((evalPair P).2 r) = r)) ∧
    (WellFormed (SRL.seq (SRL.loop (0 : Fin 2) (SRL.inc 1)) (SRL.inc 0)) ∧
      ∀ r : Fin 2 → ℤ,
        (evalPair (SRL.seq (SRL.loop (0 : Fin 2) (SRL.inc 1)) (SRL.inc 0))).1 r 0 = r 0 + 1 ∧
        (evalPair (SRL.seq (SRL.loop (0 : Fin 2) (SRL.inc 1)) (SRL.inc 0))).1 r 1 = r 1 + r 0) := by
  sorry

end OMA.S_mo_152248
