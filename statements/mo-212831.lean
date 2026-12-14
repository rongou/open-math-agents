import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Digits.Defs

/-!
# Deterministic NP-hardness of BOUNDED-FACTORING

Source: https://mathoverflow.net/questions/212831
Credit: @k-karthik-pai

The question asks if the randomized reduction can be replaced by an
unconditional deterministic polynomial-time many-one reduction.
We quantify over languages with polynomially bounded binary certificates.
-/

namespace OMA.S_mo_212831

abbrev Bits := List Bool

/-- A single deterministic machine with a polynomial time bound.
Require finite alphabets on every work stack as well as the input stack. -/
def PolyTime {α β Γ Δ : Type} (input : α → List Γ) (output : β → List Δ)
    (f : α → β) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime input output f, ∀ k, Finite (M.tm.Γ k)

/-- The symbol none separates the input from the certificate. -/
def pairCode (p : Bits × Bits) : List (Option Bool) :=
  p.1.map some ++ [none] ++ p.2.map some

def InNP (L : Bits → Prop) : Prop :=
  ∃ (V : Bits × Bits → Bool) (p : Polynomial ℕ),
    PolyTime pairCode (fun b => [b]) V ∧
    ∀ x, L x ↔ ∃ w : Bits, w.length ≤ p.eval x.length ∧ V (x, w) = true

/-- Binary digits in little-endian order. -/
def binary (n : ℕ) : List (Option Bool) :=
  (Nat.digits 2 n).map (fun d => some (d == 1))

def tripleCode (t : ℕ × ℕ × ℕ) : List (Option Bool) :=
  binary t.1 ++ [none] ++ binary t.2.1 ++ [none] ++ binary t.2.2

/-- A divisor is allowed at either endpoint. -/
def boundedFactoring (t : ℕ × ℕ × ℕ) : Prop :=
  ∃ d : ℕ, t.1 ≤ d ∧ d ≤ t.2.1 ∧ d ∣ t.2.2

theorem main : ∀ L : Bits → Prop, InNP L →
    ∃ f : Bits → ℕ × ℕ × ℕ, PolyTime id tripleCode f ∧
      ∀ x, 0 < (f x).1 ∧ (f x).1 ≤ (f x).2.1 ∧ 0 < (f x).2.2 ∧
        (L x ↔ boundedFactoring (f x)) := by
  sorry

end OMA.S_mo_212831
