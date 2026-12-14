import OMAReductions.R_oeis_a176187_R1
-- Source: reductions/oeis-a176187.R1.lean
/-! Reduce bounds on prime events to non-increasing arrivals and prime-power growth. -/

namespace OMA.R_oeis_a176187_R1_H1_R1

open OMA.S_oeis_a176187

private theorem classify {start time prime B1 B2 : ℕ}
    (g : ∀ time prime : ℕ, prime.Prime → (prime % 8 = 3 ∨ prime % 8 = 5) →
      prime = 2 * (f^[time + 1] start) + 1 → f (f^[time + 1] start) = prime - 1 →
      f^[time + 1] start ≤ f^[time] start → prime ≤ B1)
    (h : ∀ time prime exponent : ℕ, prime.Prime → (prime % 8 = 3 ∨ prime % 8 = 5) →
      2 ≤ exponent → prime ^ exponent = 2 * (f^[time] start) + 1 →
      f (f^[time] start) = (prime ^ exponent).totient → prime ^ exponent ≤ B2)
    (primality : prime.Prime) (residue : prime % 8 = 3 ∨ prime % 8 = 5)
    (shape : prime = 2 * (f^[time] start) + 1) (orderEq : f (f^[time] start) = prime - 1) :
    prime ≤ 2 * start + B1 + 2 * B2 + 4 ∨
    ∃ earlier : ℕ, f^[time] start = 2 * f^[earlier] start ∧
      (2 * f^[earlier] start + 1).Prime ∧
      ((2 * f^[earlier] start + 1) % 8 = 3 ∨ (2 * f^[earlier] start + 1) % 8 = 5) ∧
      f (f^[earlier] start) = 2 * f^[earlier] start + 1 - 1 := by
  cases time with
  | zero =>
    left
    rw [Function.iterate_zero_apply] at shape
    omega
  | succ earlier =>
    have step : f^[earlier + 1] start = f (f^[earlier] start) :=
      Function.iterate_succ_apply' f earlier start
    by_cases growth : f^[earlier] start < f (f^[earlier] start)
    · by_cases zero : f^[earlier] start = 0
      · have initial : f 0 = 1 := by simp [f, Subsingleton.elim (2 : ZMod 1) 1]
        left
        rw [step, zero, initial] at shape
        omega
      · obtain ⟨exactOrder, q, k, qprime, qres, kpos, qshape⟩ :=
          OMA.R_oeis_a176187_R1.strictIncrease_shape (by omega) growth
        by_cases one : k = 1
        · simp only [one, pow_one] at qshape
          right
          refine ⟨earlier, ?_, ?_, ?_, ?_⟩
          · rw [step, exactOrder, qshape, Nat.totient_prime qprime]
            omega
          · rw [qshape]; exact qprime
          · rw [qshape]; exact qres
          · rw [exactOrder, qshape, Nat.totient_prime qprime]
        · have hb := h earlier q k qprime qres (by omega) qshape.symm
            (exactOrder.trans (congrArg Nat.totient qshape))
          have small := Nat.totient_lt (q ^ k) (by omega : 1 < q ^ k)
          rw [qshape] at exactOrder
          left
          rw [step] at shape
          omega
    · left
      have := g earlier prime primality residue shape orderEq (by rw [step]; omega)
      omega

def H1 : Prop := ∀ start : ℕ, ∃ bound : ℕ, ∀ time prime : ℕ,
  prime.Prime → (prime % 8 = 3 ∨ prime % 8 = 5) →
  prime = 2 * (f^[time + 1] start) + 1 →
  f (f^[time + 1] start) = prime - 1 →
  f^[time + 1] start ≤ f^[time] start → prime ≤ bound

def H2 : Prop := ∀ start : ℕ, ∃ bound : ℕ, ∀ time prime exponent : ℕ,
  prime.Prime → (prime % 8 = 3 ∨ prime % 8 = 5) → 2 ≤ exponent →
  prime ^ exponent = 2 * (f^[time] start) + 1 →
  f (f^[time] start) = (prime ^ exponent).totient → prime ^ exponent ≤ bound


theorem main : H1 → H2 → OMA.R_oeis_a176187_R1.H1 := by
  intro growthFree powers start
  obtain ⟨B1, g⟩ := growthFree start
  obtain ⟨B2, h⟩ := powers start
  refine ⟨2 * (2 * start + B1 + 2 * B2 + 4), ?_⟩
  intro time prime primality residue shape orderEq
  rcases classify (time := time) g h primality residue shape orderEq with small |
      ⟨earlier, double, qprime, qres, qexact⟩
  · omega
  · rcases classify (time := earlier) g h qprime qres rfl qexact with qsmall | ⟨w, double', _⟩
    · omega
    · exfalso
      rcases residue with residue | residue <;> omega

end OMA.R_oeis_a176187_R1_H1_R1
