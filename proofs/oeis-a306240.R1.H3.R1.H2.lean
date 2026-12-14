import OMAReductions.R_oeis_a306240_R1_H3_R1

/-!
By the sum-of-two-squares criterion (`Nat.eq_sq_add_sq_iff`), `2t + 1 = a² + b²`, with `a`, `b` of
different parity. Then `4t + 2 = (a + b)² + (a - b)²` with both terms odd, i.e.
`t = z(z + 1) + w(w + 1)` for `2z + 1 = a + b`, `2w + 1 = |a - b|`.
-/

namespace OMA.P_a306240H2F1h

lemma aux (i j t : ℕ) (h : 2 * t + 1 = (2 * i + 1) ^ 2 + (j + j) ^ 2) :
    ∃ z w : ℕ, t = z * (z + 1) + w * (w + 1) := by
  rcases Nat.lt_or_ge i j with hij | hji
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    refine ⟨2 * i + d + 1, d, ?_⟩
    have h' : (2 : ℤ) * t + 1 = (2 * i + 1) ^ 2 + ((i + d + 1) + (i + d + 1)) ^ 2 := by
      exact_mod_cast h
    have key : (2 : ℤ) * t = 2 * ((2 * i + d + 1) * (2 * i + d + 1 + 1) + d * (d + 1)) := by
      linear_combination h'
    have := mul_left_cancel₀ (two_ne_zero) key
    exact_mod_cast this
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
    refine ⟨2 * j + d, d, ?_⟩
    have h' : (2 : ℤ) * t + 1 = (2 * (j + d) + 1) ^ 2 + (j + j) ^ 2 := by
      exact_mod_cast h
    have key : (2 : ℤ) * t = 2 * ((2 * j + d) * (2 * j + d + 1) + d * (d + 1)) := by
      linear_combination h'
    have := mul_left_cancel₀ (two_ne_zero) key
    exact_mod_cast this

theorem sol : OMA.R_oeis_a306240_R1_H3_R1.H2 := by
  intro t ht
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, 2 * t + 1 = a ^ 2 + b ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro q hq hq3
    have hqp := Nat.prime_of_mem_primeFactors hq
    rw [← Nat.factorization_def _ hqp]
    exact ht q hqp hq3
  rcases Nat.even_or_odd a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases Nat.even_or_odd b with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exfalso
    have h2 : 2 * t + 1 = 2 * (2 * i ^ 2 + 2 * j ^ 2) := by
      rw [hab]
      ring
    generalize 2 * i ^ 2 + 2 * j ^ 2 = X at h2
    omega
  · exact aux j i t (by rw [hab]; ring)
  · exact aux i j t hab
  · exfalso
    have h2 : 2 * t + 1 = 2 * (2 * i ^ 2 + 2 * i + 2 * j ^ 2 + 2 * j + 1) := by
      rw [hab]
      ring
    generalize 2 * i ^ 2 + 2 * i + 2 * j ^ 2 + 2 * j + 1 = X at h2
    omega

end OMA.P_a306240H2F1h

theorem OMA.solution : OMA.R_oeis_a306240_R1_H3_R1.H2 := OMA.P_a306240H2F1h.sol
