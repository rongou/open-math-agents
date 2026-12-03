import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R1

-- Reduction Erdos208.erdos_208.variants.log_bound.R1.H2.R1 of step Erdos208.erdos_208.variants.log_bound.R1.H2
-- Credit: @Oceanswave

/-!
# Integer-Reciprocal Scale Reduction of Erdős Problem 208 (`variants.log_bound.R1.H2.R1`)

Reduces `OMA.R_Erdos208_erdos_208_variants_log_bound_R1.H2` completely out of `c : ℝ` and
`Filter.atTop` into the explicit integer-denominator scale `L = ⌈Real.log x / m⌉₊` for some
`m ≥ 1` and all `x ≥ X`.
-/

namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1

open Asymptotics Filter Finset Real
open Erdos208.erdos208

def H1 : Prop :=
  (∃ m X : ℕ, 1 ≤ m ∧ ∀ x : ℕ, X ≤ x →
    let L := Nat.ceil (Real.log (x : ℝ) / (m : ℝ))
    ((Finset.Ioc x (x + 8 * L)).filter (fun y =>
      ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)).card < L) →
  (
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      (let L := Nat.ceil (c * Real.log x)
       ((Finset.Ioc x (x + 8 * L)).filter (fun y =>
         ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)).card < L)
  )

def H2 : Prop :=
  ∃ m X : ℕ, 1 ≤ m ∧ ∀ x : ℕ, X ≤ x →
    let L := Nat.ceil (Real.log (x : ℝ) / (m : ℝ))
    ((Finset.Ioc x (x + 8 * L)).filter (fun y =>
      ∃ p ∈ Finset.Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)).card < L

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_variants_log_bound_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1
