import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

-- Credit: @tharunekam computed the absolute prime-count certificates.
-- The segmented sieve and modular identities are due to @tushargupta-hy
-- (#167887, #168753, #188865). @VestigeClub supplied the endpoint reduction
-- for the counterexample found by Khai-Hoan Nguyen-Dang.

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1
open Finset ArithmeticFunction

/-- Quotient contribution in the prime-counting formula. -/
def H1 : Prop := (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, (Nat.primeCounting (11092009835083/p) : ℤ)) = 272207163267

/-- Contribution from the large prime factors of special leaves. -/
def H2 : Prop :=
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 22301).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 22301+1),
      if 22301 < j*r then moebius j * (((Icc 1 (11092009835083/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  (∑ r ∈ (Icc 1825 22301).filter Nat.Prime, inner r) = (-36839395577 : ℤ)

/-- Residue of the middle special-leaf contribution. -/
def H3 : Prop :=
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 22301).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 22301+1),
      if 22301 < j*r then moebius j * (((Icc 1 (11092009835083/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  (∑ r ∈ (Ico 17 1825).filter Nat.Prime, inner r) % 70368744177663 = 69840251666854

/-- The ordinary leaves and the contributions from prime factors below 17. -/
def H4 : Prop :=
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 22301).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 22301+1),
      if 22301 < j*r then moebius j * (((Icc 1 (11092009835083/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  ((Nat.primeCounting 11092009835083 : ℤ) + (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, (Nat.primeCounting (11092009835083/p) : ℤ)) + (∑ r ∈ (Ico 17 1825).filter Nat.Prime, inner r) + (∑ r ∈ (Icc 1825 22301).filter Nat.Prime, inner r)) % 70368744177663 = 89357752077

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1.H3 := by
  intro hq hc hm hid
  let inner : ℕ → ℤ := fun r => ∑ j ∈ (Icc 1 22301).filter (fun (j : ℕ) => Squarefree j ∧ ∀ q ∈ j.primeFactors, r < q ∧ q < 22301+1),
      if 22301 < j*r then moebius j * (((Icc 1 (11092009835083/(j*r))).filter (fun t => ∀ m < r, 2 ≤ m → ¬ m ∣ t)).card : ℤ) else 0
  let q := (∑ p ∈ (Ico (22301+1) 3330467).filter Nat.Prime, (Nat.primeCounting (11092009835083/p) : ℤ))
  let c := (∑ r ∈ (Icc 1825 22301).filter Nat.Prime, inner r)
  let m := (∑ r ∈ (Ico 17 1825).filter Nat.Prime, inner r)
  change q = 272207163267 at hq
  change c = (-36839395577 : ℤ) at hc
  change m % 70368744177663 = 69840251666854 at hm
  change ((Nat.primeCounting 11092009835083 : ℤ) + q + m + c) % 70368744177663 = 89357752077 at hid
  have hb : Nat.primeCounting 11092009835083 ≤ 11092009835083+1 := by apply Nat.count_le
  change 382482495195 ≤ Nat.primeCounting 11092009835083 ∧ Nat.primeCounting 11092009835083 ≤ 382482495196
  omega

end OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1
