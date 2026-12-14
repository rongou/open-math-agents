import OMAReductions.R_ComplexityTheory_P_ne_NP_R1

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1 of step ComplexityTheory.P_ne_NP.R1.H2
-- Credit: @Oceanswave

/-!
# Explicit Finite-Search Verifier & Monomial TM2 Time Lower-Bound Reduction of `P ≠ NP`

Eliminates both the existential decision language `L : List Bool → Bool` and the arbitrary
`Polynomial ℕ` time bounds inside `¬ IsPolyTime L` from `OMA.R_ComplexityTheory_P_ne_NP_R1.H2`:

* `H1`: **Finite-Search Equivalence, Bitstring Length & Monomial TM2 Domination** — for any
  degree `d : ℕ` and verifier `R : (List Bool × List Bool) → Bool`, setting
  `L x := if ∃ w : Fin (x.length ^ d + d) → Bool, R (x, List.ofFn w) = true then true else false`:
  1. `L x = true ↔ ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x, w) = true` via the
     bijection `List.ofFn : (Fin m → Bool) ≃ {w : List Bool // w.length = m}`.
  2. Every `List Bool` encodes under `BitstringEncoding.bitEncode` to length `3 * x.length`, and
     every polynomial `p : Polynomial ℕ` satisfies `p.eval (3 * n) ≤ (n + 2) ^ c` for some `c : ℕ`.
     By monotonicity of `Turing.TM2OutputsInTime` in the step budget, any verifier whose induced
     language `L` fails to be computed by every `TM2ComputableAux Bool Bool` within monomial time
     `(x.length + 2) ^ c` satisfies `¬ IsPolyTime L`.
* `H2`: **Monomial TM2 Lower-Bound Core** — there exist `d : ℕ` and a poly-time verifier `R`
  accepting only witnesses of length `x.length ^ d + d` such that for every TM2 machine
  `M : Turing.TM2ComputableAux Bool Bool` and every exponent `c : ℕ`, there exists an input
  `x : List Bool` on which `M` fails to output `[L x]` within `(x.length + 2) ^ c` steps.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1

open ComplexityTheory
open scoped Classical

/-- Finite-search equivalence and polynomial-to-monomial TM2 time domination: lifts a monomial
`(x.length + 2) ^ c` TM2 lower bound for the canonical finite-search language `L` into
`¬ IsPolyTime L` and the `List Bool` witness equivalence. -/
def H1 : Prop :=
  ∀ (d : ℕ) (R : (List Bool × List Bool) → Bool),
    let L : List Bool → Bool := fun x =>
      if ∃ w : Fin (x.length ^ d + d) → Bool, R (x, List.ofFn w) = true then true else false
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x, w) = true) ∧
    ((∀ (M : Turing.TM2ComputableAux Bool Bool) (c : ℕ), ∃ x : List Bool,
        ¬ Nonempty (Turing.TM2OutputsInTime M.tm
          (List.map M.inputAlphabet.invFun (BitstringEncoding.bitEncode x))
          (some (List.map M.outputAlphabet.invFun [L x]))
          ((x.length + 2) ^ c))) →
      ¬ IsPolyTime L)

/-- Monomial TM2 time lower-bound core for a fixed-length poly-time verifier `R`. -/
def H2 : Prop :=
  ∃ (d : ℕ) (R : (List Bool × List Bool) → Bool),
    let L : List Bool → Bool := fun x =>
      if ∃ w : Fin (x.length ^ d + d) → Bool, R (x, List.ofFn w) = true then true else false
    IsPolyTime R ∧
    (∀ x w : List Bool, R (x, w) = true → w.length = x.length ^ d + d) ∧
    ∀ (M : Turing.TM2ComputableAux Bool Bool) (c : ℕ), ∃ x : List Bool,
      ¬ Nonempty (Turing.TM2OutputsInTime M.tm
        (List.map M.inputAlphabet.invFun (BitstringEncoding.bitEncode x))
        (some (List.map M.outputAlphabet.invFun [L x]))
        ((x.length + 2) ^ c))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1.H2 := by
  intro h1 h2
  obtain ⟨d, R, hR, hlen, hlb⟩ := h2
  obtain ⟨hiff, hnotP⟩ := h1 d R
  exact ⟨d, R,
    (fun x => if ∃ w : Fin (x.length ^ d + d) → Bool, R (x, List.ofFn w) = true then true else false),
    hR, hlen, hiff, hnotP hlb⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1
