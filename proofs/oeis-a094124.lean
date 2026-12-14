import OMAStatements.S_oeis_a094124

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a094124.lean#L13-L39 (via LTS Wiki)
-- Specialize the gap argument to q, choosing the least eligible prime index.
open OMA.S_oeis_a094124

theorem OMA.solution : type_of% @OMA.S_oeis_a094124.main := by
  intro q hq ho
  let b := q.factorial
  have hb : 0 < b := Nat.factorial_pos _
  have ex : ∃ r, r.Prime ∧ b + 2 ≤ nthPrime r := by
    obtain ⟨r, hr, hp⟩ := Nat.exists_infinite_primes (b + 3)
    have : r - 1 ≤ nthPrime r := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
    exact ⟨r, hp, by omega⟩
  let p := Nat.find ex
  obtain ⟨hp, hx⟩ : p.Prime ∧ b + 2 ≤ nthPrime p := Nat.find_spec ex
  have prime : (nthPrime p).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have gap : b + q < nthPrime p := by
    by_contra! h
    have hd : nthPrime p - b ∣ b := Nat.dvd_factorial (by omega) (by omega)
    have hd' := dvd_add hd (dvd_refl _)
    rw [Nat.add_sub_cancel' (by omega)] at hd'
    have := prime.eq_one_or_self_of_dvd _ hd'
    omega
  have := hq.pos
  refine ⟨nthPrime p - q, Nat.Odd.sub_odd (prime.odd_of_ne_two (by omega)) ho,
    p, hp, by omega, by omega, hq, ?_⟩
  intro r hr hrp h
  exact Nat.find_min ex hrp ⟨hr, by have := h.1; omega⟩
