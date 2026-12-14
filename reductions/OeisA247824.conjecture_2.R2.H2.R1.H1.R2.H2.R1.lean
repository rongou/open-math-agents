import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2

/-!
The two lower bounds concern distinct iterates of the prime-counting map.
The pair belongs to the forward induction in the counterexample of
Khai-Hoan Nguyen-Dang to Zhi-Wei Sun's conjecture.
-/

namespace OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1

/-- The lower bound for slope 19 after 850 iterations. -/
def H1 : Prop :=
  30841311 ≤ ((fun a : ℕ => max a (min 1748116320732
    (Nat.primeCounting' (19 * (a + 1322164) - 20868473) + 1)))^[850]) 1

/-- The lower bound for slope 18 after 850 iterations. -/
def H2 : Prop :=
  13035617 ≤ ((fun a : ℕ => max a (min 1748116320732
    (Nat.primeCounting' (18 * (a + 1322164) - 20868473) + 1)))^[850]) 1

theorem main : H1 → H2 → OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2.H2 :=
  fun slope19 slope18 => ⟨slope18, slope19⟩

end OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R2_H2_R1
