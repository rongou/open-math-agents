import OMAReductions.R_Erdos971_erdos_971_R1

-- Reduction Erdos971.erdos_971.R1.H2.R1 of step Erdos971.erdos_971.R1.H2
-- Credit: @Oceanswave

/-!
# `Filter.atTop`-, `Real.log`-, & Division-Free Exponential Reduction of Erdős Problem 971 (`R1.H2.R1`)

Reduces `OMA.R_Erdos971_erdos_971_R1.H2` completely out of `Filter.atTop`, `Real.log`, and
division `/`: multiplying `(1 + 1 / m) * φ(d) * log d < p` by `m ≥ 1` and exponentiating reduces
the prime-exclusion condition for `d ≥ 1` losslessly to
`(d : ℝ) ^ ((m + 1) * d.totient) < Real.exp ((m * p : ℕ) : ℝ)`.
-/

namespace OMA.R_Erdos971_erdos_971_R1_H2_R1

open Filter Finset Real
open scoped Classical

def H1 : Prop :=
  (∃ m M N : ℕ, 1 ≤ m ∧ 1 ≤ M ∧ ∀ d : ℕ, N ≤ d →
    d.totient ≤ M * ((Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (d : ℝ) ^ ((m + 1) * d.totient) < Real.exp ((m * p : ℕ) : ℝ))).card) →
  (
    ∃ m M : ℕ, 1 ≤ m ∧ 1 ≤ M ∧ ∀ᶠ d : ℕ in atTop,
      d.totient ≤ M * ((Finset.range d).filter (fun a =>
        a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
          (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ))).card
  )

def H2 : Prop :=
  ∃ m M N : ℕ, 1 ≤ m ∧ 1 ≤ M ∧ ∀ d : ℕ, N ≤ d →
    d.totient ≤ M * ((Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (d : ℝ) ^ ((m + 1) * d.totient) < Real.exp ((m * p : ℕ) : ℝ))).card

theorem main : H1 → H2 → OMA.R_Erdos971_erdos_971_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos971_erdos_971_R1_H2_R1
