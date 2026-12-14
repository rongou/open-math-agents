import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2

/-!
# Reduction R1 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R2.H2.R1.H1.R2.H1

Splits the step (the rational gap bound for the two fixed sets of repeated primes and an arbitrary finite
set P of simple odd primes) into two parts by whether the primes 607 and 3967 both lie in P, both under the
step's own hypotheses. H1 is case A: it is not the case that both 607 and 3967 are in P. H2 is case B: both
607 and 3967 are in P. Each part has the step's hypotheses plus its case condition, and concludes with the
step's own inequality.
The case split is exhaustive: either 607 and 3967 are both in P (case B) or they are not (case A).
The main theorem proves that H1 and H2 together give the step.

Notes. Neither H1 nor H2 is proved in Lean here; both are open statements. The numbers below are paper
checks only.
In case A the chain bounds give a product below 131347/131072 minus a tiny slack (paper-checked).
Case B needs its own argument.
Credit: this split is by @benjorgensen02-glitch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2_H1_R1
open Finset

/-- Case A: 607 and 3967 are not both in P. -/
def H1 : Prop :=
  ∀ (S P : Finset ℕ), (S={274177,67280421310721} ∨ S={137089,67280421310721}) →
    (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p∉S) →
    ({3,5,7,19,31,223} : Finset ℕ) ⊆ P →
    (274177 ∈ P ∨ 274177 ∈ S) →
    (∀ p ∈ P, 274177 ∈ P → ¬ 274177 ∣ p+1) →
    (∀ p ∈ P, ∀ c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈P ∨ c∈S) →
    (∀ p ∈ P, ∀ c ∈ P, ¬c^2∣p+1) →
    (∀ p ∈ P, ∀ q ∈ P, ∀ c ∈ P, c∣p+1 → c∣q+1 → p=q) →
    (∏ p ∈ P,(1+1/(p:ℚ))) < 2 →
    ¬ (607 ∈ P ∧ 3967 ∈ P) →
    (1+1/(2:ℚ)^64)*(∏ z ∈ S,(1+1/(z:ℚ)^4))*(∏ p ∈ P,(1+1/(p:ℚ))) < 2

/-- Case B: 607 and 3967 are both in P. -/
def H2 : Prop :=
  ∀ (S P : Finset ℕ), (S={274177,67280421310721} ∨ S={137089,67280421310721}) →
    (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p∉S) →
    ({3,5,7,19,31,223} : Finset ℕ) ⊆ P →
    (274177 ∈ P ∨ 274177 ∈ S) →
    (∀ p ∈ P, 274177 ∈ P → ¬ 274177 ∣ p+1) →
    (∀ p ∈ P, ∀ c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈P ∨ c∈S) →
    (∀ p ∈ P, ∀ c ∈ P, ¬c^2∣p+1) →
    (∀ p ∈ P, ∀ q ∈ P, ∀ c ∈ P, c∣p+1 → c∣q+1 → p=q) →
    (∏ p ∈ P,(1+1/(p:ℚ))) < 2 →
    (607 ∈ P ∧ 3967 ∈ P) →
    (1+1/(2:ℚ)^64)*(∏ z ∈ S,(1+1/(z:ℚ)^4))*(∏ p ∈ P,(1+1/(p:ℚ))) < 2

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2.H1 := by
  intro hA hB S P h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases h : 607 ∈ P ∧ 3967 ∈ P
  · exact hB S P h1 h2 h3 h4 h5 h6 h7 h8 h9 h
  · exact hA S P h1 h2 h3 h4 h5 h6 h7 h8 h9 h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1_H1_R2_H1_R1
