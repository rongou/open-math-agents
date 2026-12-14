import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1

/-!
# Reduction R1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H4.R1.H1.R1.H2.R1.H1

Splits the step (the three simple primes 67, 103, 127 all divide `n`) into two parts, both under the
step's own hypotheses. H1 gives 67. H2 gives 103 and 127, once H1's conclusion is available.
The main theorem proves that H1 and H2 together give the step.

Notes. Neither H1 nor H2 is proved in Lean here; both are open statements. The numbers below are paper checks
only, done with exact chain bounds on the best possible product over primes whose p + 1 is built from the
primes already forced into `n`.
The base primes give abundancy 65536/34099, so the target product is 34099/32768 = about 1.040619
(with v2(n) at least 20).
H1 was checked on paper with exact chain bounds. If 67 did not divide `n`, the best possible product would be
about 1.0319, below the target.
H2 needs exact chains. Omitting 103 gives about 1.0376 and omitting 127 gives about 1.0396, each below the
target, and this holds whether or not 271 divides `n`, so no case split on 271 is needed. The margins are only
about 0.30 percent for 103 and 0.10 percent for 127, so crude bounds on the other chains do not suffice.
Credit: this split and its paper checks are by @benjorgensen02-glitch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1

/-- The prime 67 divides `n`. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n →
    67 ∣ n

/-- Given 67 dividing `n`: the two primes 103 and 127 divide `n`. -/
def H2 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    43 ∣ n → 61 ∣ n →
    67 ∣ n →
    103 ∣ n ∧ 127 ∣ n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1.H1 := by
  intro hA hB n hn rep he res no5 core n43 n61
  have h67 := hA n hn rep he res no5 core n43 n61
  obtain ⟨h103, h127⟩ := hB n hn rep he res no5 core n43 n61 h67
  exact ⟨h67, h103, h127⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1
