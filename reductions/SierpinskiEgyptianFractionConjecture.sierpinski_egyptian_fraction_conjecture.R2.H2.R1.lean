import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2

/-! Bounded weighted divisors in Sierpiński's equation through 10^17.
The two hypotheses split the registered divisor test at this bound. -/

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1

/-- A finite test for all integers in the registered progression that pass its 25 masks. -/
def H1 : Prop :=
  ∀ p : ℕ, 1000000000000000 < p → p ≤ 100000000000000000 → p%278460=1 →
    ([(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p%v.1)) = true →
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

/-- The registered prime divisor problem above the new finite range. -/
def H2 : Prop :=
  ∀ k : ℕ, let p := 1260*k+1
    p.Prime → p%278460=1 → 100000000000000000 < p →
    (∀ q, q ∣ 252*k+1 → q%4 ≠ 3) →
    (∀ q, q ∣ 126*k+1 → q%9 = 1) →
    (∀ q, q ∣ 84*k+1 → q%14 = 1) →
    (∀ r : ℕ, r%5=4 → ¬(r ∣ p+1 ∨ r ∣ p+5 ∨ r ∣ p^2+5)) →
    (∀ s d : ℕ, 0<s → 0<d → d ∣ s*p+1 → ¬(5*s ∣ d+1 ∨ 5*s ∣ p+d)) →
    ([(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)] : List (ℕ × ℕ)).all (fun v => v.2.testBit (p%v.1)) = true →
    ∃ x : ℕ, p < 5*x ∧ 5*x ≤ 3*p ∧ ∃ a b : ℕ,
      a ∣ x ∧ b ∣ x ∧ ((5*x-p) ∣ a+b ∨ (5*x-p) ∣ a+p*b)

theorem main : H1 → H2 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2.H2 := by
  intro finite tail k p hp base low h4 h9 h14 hadaptive hnested masks
  by_cases small : p ≤ 100000000000000000
  · exact finite p low small base masks
  · exact tail k hp base (Nat.lt_of_not_ge small) h4 h9 h14 hadaptive hnested masks

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2_H2_R1
