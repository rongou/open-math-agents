import OMAStatements.S_oeis_a175784
import Mathlib

open OMA.S_oeis_a175784 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a175784.main := by
  have R (N D u v : ℤ) (hD : 0 < D) (hc : u*N + v*D = 1) (x : ℚ) (hx : x = N / D) :
      x.num = N := by
    rw [hx, Rat.num_div_eq_of_coprime hD (Int.isCoprime_iff_gcd_eq_one.1 ⟨u, v, hc⟩)]
  have V (t : ℕ) : a (5*t) = 4*(5*t+2) ∧ a (5*t+1) = 4*(5*t+3) ∧ a (5*t+2) = 4*(5*t+4) ∧
      a (5*t+3) = 4*(t+1) ∧ a (5*t+4) = 4*(5*t+6) := by
    refine ⟨R _ (10*t+9) (9*t+8) (-18*t-7) ?_ ?_ _ ?_, R _ (10*t+11) (t+1) (-2*t-1) ?_ ?_ _ ?_,
      R _ (10*t+13) (7*t+9) (-14*t-11) ?_ ?_ _ ?_, R _ (2*t+3) (t+1) (-(2*t+1)) ?_ ?_ _ ?_,
      R _ (10*t+17) (3*t+5) (-6*t-7) ?_ ?_ _ ?_⟩ <;> first | positivity | ring1 | (simp [q]; field_simp; ring)
  have g (t c : ℕ) : Nat.gcd (5*t+c) 5 = Nat.gcd (c%5) 5 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, show (5*t+c)%5 = c%5 by omega]
  have h (n : ℕ) : a (n+10) = 2 * a (n+5) - a n := by
    obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 5 ∧ n = 5*t+r := ⟨n/5, n%5, by omega⟩
    obtain ⟨a0, a1, a2, a3, a4⟩ := V t
    obtain ⟨b0, b1, b2, b3, b4⟩ := V (t+1)
    obtain ⟨c0, c1, c2, c3, c4⟩ := V (t+2)
    interval_cases r <;> simp [mul_add, add_assoc] at * <;> linarith
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 5 ∧ n = 5*t+r := ⟨n/5, n%5, by omega⟩
    obtain ⟨a0, a1, a2, a3, a4⟩ := V t
    interval_cases r <;>
    simp [*, g, add_assoc, show ∀ c, (5*t+c)/5 = t+c/5 by omega] <;> ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h (k+1)
  · have s0 := V 0; have s1 := V 1; have s2 := V 2
    simp at s0 s1 s2
    rw [series, show ((X - 1)^2 * (X^4 + X^3 + X^2 + X + 1)^2 : ℚ⟦X⟧) = X^10 - 2*X^5 + 1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _)] <;>
    first
    | (have := congrArg (Int.cast (R := ℚ)) (h (n+1))
       push_cast at this
       linarith)
    | norm_num [s0, s1, s2]
