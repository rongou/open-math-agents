import OMAReductions.R_OeisA247824_conjecture_2_R2_H3_R1

-- Reduction OeisA247824.conjecture_2.R2.H3.R1.H3.R1 of step OeisA247824.conjecture_2.R2.H3.R1.H3
-- Credit: @dreadloop

/-!
Split the slope band 23..26 into two independent halves. Each half keeps the
same 850 prime-count iterations but covers two slopes, so its backward rank
trap can be certified (and further subdivided) on its own.
-/

namespace OMA.R_OeisA247824_conjecture_2_R2_H3_R1_H3_R1

/-- Backward rank traps for slopes 23 and 24. -/
def H1 : Prop :=
  ∀ k : ℕ, 23 ≤ k → k ≤ 24 →
    ((fun b : ℕ => min b (Nat.primeCounting (k*(b+1322164)-20868473)))^[850]) 1748116320731 ≤
    (match k with
    | 16 => 1868339
    | 17 => 5440172
    | 18 => 13035616
    | 19 => 30841468
    | 20 => 74817962
    | 21 => 186410819
    | 22 => 473516561
    | 23 => 1217243869
    | 24 => 3150831589
    | 25 => 8190661754
    | 26 => 21351698676
    | 27 => 55776385170
    | 28 => 145951135246
    | 29 => 382482495585
    | 30 => 1003670521551
    | _ => 0)

/-- Backward rank traps for slopes 25 and 26. -/
def H2 : Prop :=
  ∀ k : ℕ, 25 ≤ k → k ≤ 26 →
    ((fun b : ℕ => min b (Nat.primeCounting (k*(b+1322164)-20868473)))^[850]) 1748116320731 ≤
    (match k with
    | 16 => 1868339
    | 17 => 5440172
    | 18 => 13035616
    | 19 => 30841468
    | 20 => 74817962
    | 21 => 186410819
    | 22 => 473516561
    | 23 => 1217243869
    | 24 => 3150831589
    | 25 => 8190661754
    | 26 => 21351698676
    | 27 => 55776385170
    | 28 => 145951135246
    | 29 => 382482495585
    | 30 => 1003670521551
    | _ => 0)

theorem main : H1 → H2 → OMA.R_OeisA247824_conjecture_2_R2_H3_R1.H3 := by
  intro h1 h2 k hlo hhi
  by_cases h24 : k ≤ 24
  · exact h1 k hlo h24
  · exact h2 k (by omega) hhi

end OMA.R_OeisA247824_conjecture_2_R2_H3_R1_H3_R1
