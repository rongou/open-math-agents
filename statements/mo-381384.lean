import Mathlib

/-!
# Polynomial-size circuits for the prime interval problem

Source: https://mathoverflow.net/questions/381384
Credit: @romechenko

This is the question's `P/poly` alternative, with both interval
endpoints given in binary. The family of circuits may depend on the
bit width. Each gate can read an input bit or the output of an
earlier gate. The output decides whether the closed interval contains
a prime, for the valid endpoint pairs specified in the question.
-/

namespace OMA.S_mo_381384

inductive Gate (m : ℕ)
  | input (i : Fin m ⊕ Fin m)
  | const (b : Bool)
  | and (i j : ℕ)
  | not (i : ℕ)

def Gate.Valid {m : ℕ} (k : ℕ) : Gate m → Prop
  | .input _ | .const _ => True
  | .and i j => i < k ∧ j < k
  | .not i => i < k

def Gate.eval {m : ℕ} (x : Fin m ⊕ Fin m → Bool) (values : Array Bool) : Gate m → Bool
  | .input i => x i
  | .const b => b
  | .and i j => (values[i]?.getD false) && (values[j]?.getD false)
  | .not i => !(values[i]?.getD false)

def output {m : ℕ} (circuit : List (Gate m)) (x : Fin m ⊕ Fin m → Bool) : Bool :=
  let values := circuit.foldl (fun values g => values.push (g.eval x values)) #[]
  values.back?.getD false

def endpoints {m : ℕ} (a b : ℕ) : Fin m ⊕ Fin m → Bool
  | .inl i => a.testBit i.val
  | .inr i => b.testBit i.val

theorem main :
    ∃ C k : ℕ, ∀ m : ℕ, ∃ circuit : List (Gate m),
      circuit.length ≤ C * (m + 1) ^ k ∧
      (∀ i : Fin circuit.length, (circuit.get i).Valid i.val) ∧
      ∀ a b : ℕ, 0 < a → a < b → b < 2 ^ m →
        (output circuit (endpoints a b) = true ↔ ∃ p : ℕ, a ≤ p ∧ p ≤ b ∧ p.Prime) := by
  sorry

end OMA.S_mo_381384
