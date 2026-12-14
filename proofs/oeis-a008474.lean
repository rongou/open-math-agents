import OMAStatements.S_oeis_a008474

open OMA.S_oeis_a008474

private theorem of_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : a (p ^ k) = p + k := by
  unfold a
  rw [Nat.primeFactors_prime_pow hk hp, Finset.sum_singleton, hp.factorization_pow]
  simp

private theorem of_prime {p : ℕ} (hp : p.Prime) : a p = p + 1 := by
  simpa using of_pow hp one_ne_zero

private theorem other_exponent_zero {u v p : ℕ} (h : u.Coprime v) (hp : p ∈ u.primeFactors) :
    v.factorization p = 0 := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (h.coprime_dvd_left hd))

private theorem of_mul {u v : ℕ} (h : u.Coprime v) : a (u * v) = a u + a v := by
  unfold a
  rw [h.primeFactors_mul, Finset.sum_union h.disjoint_primeFactors, Nat.factorization_mul_of_coprime h]
  congr 1
  · exact Finset.sum_congr rfl (fun p hp => by simp [other_exponent_zero h hp])
  · exact Finset.sum_congr rfl (fun p hp => by simp [other_exponent_zero h.symm hp])

private theorem pow_bound {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : p + (k + 2) ≤ p ^ (k + 2) := by
  induction k with
  | zero =>
    have h := Nat.mul_le_mul_right p hp
    rw [pow_two]
    omega
  | succ k ih =>
    have h := Nat.mul_le_mul_left (p ^ (k + 2)) hp
    rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ]
    omega

private theorem bounds (n : ℕ) :
    (2 ≤ n → 3 ≤ a n ∧ a n ≤ n + 1) ∧
    (5 ≤ n → 5 ≤ a n) ∧ (12 ≤ n → ¬ n.Prime → a n + 2 ≤ n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p k hp hk =>
    have h2 := hp.two_le
    rw [of_pow hp hk.ne']
    refine ⟨fun _ => ⟨by omega, ?_⟩, ?_, ?_⟩
    · by_cases h : k = 1
      · simp [h]
      obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
      have := pow_bound h2 e
      omega
    · intro hn
      by_contra! h
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · simp at hn
        omega
      · have : p = 2 := by omega
        simp [this] at hn
    · intro hn hnp
      have hk1 : k ≠ 1 := fun h => hnp (by simpa [h] using hp)
      obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
      cases e with
      | zero =>
        have hp3 : 3 ≤ p := by
          by_contra! h
          have : p = 2 := by omega
          simp [this] at hn
        have h := Nat.mul_le_mul_right p hp3
        rw [pow_two]
        omega
      | succ e =>
        have h := pow_bound h2 e
        have h' := Nat.mul_le_mul_left (p ^ (e + 2)) h2
        rw [show e + 1 + 2 = e + 2 + 1 by omega, pow_succ]
        omega
  | coprime u v hu hv h ihu ihv =>
    obtain ⟨hu3, hu_le⟩ := ihu.1 (by omega)
    obtain ⟨hv3, hv_le⟩ := ihv.1 (by omega)
    have hs : 2 * u + 2 * v ≤ u * v + 4 := by nlinarith
    have h6 : 6 ≤ u * v := by
      have h₁ := Nat.mul_le_mul_left u (show 2 ≤ v by omega)
      have h₂ := Nat.mul_le_mul_right v (show 2 ≤ u by omega)
      by_contra! h'
      have : u = 2 := by omega
      subst u
      have : v = 2 := by omega
      subst v
      exact (by decide : ¬ Nat.Coprime 2 2) h
    rw [of_mul h]
    exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega, fun _ _ => by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a008474.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 12
    · have h6 : a 6 = 7 := by
        change a (2 * 3) = 7
        rw [of_mul (by decide : Nat.Coprime 2 3), of_prime Nat.prime_two, of_prime Nat.prime_three]
      have h7 : a 7 = 8 := of_prime (by decide)
      have h8 : a 8 = 5 := of_pow (k := 3) Nat.prime_two (by decide)
      have h9 : a 9 = 5 := of_pow (k := 2) Nat.prime_three (by decide)
      have h10 : a 10 = 9 := by
        have hp : Nat.Prime 5 := by decide
        change a (2 * 5) = 9
        rw [of_mul (by decide : Nat.Coprime 2 5), of_prime Nat.prime_two, of_prime hp]
      have h11 : a 11 = 12 := of_prime (by decide)
      have h12 : a 12 = 8 := by
        change a (2 ^ 2 * 3) = 8
        rw [of_mul (by decide : Nat.Coprime (2 ^ 2) 3), of_pow Nat.prime_two (by decide : 2 ≠ 0),
          of_prime Nat.prime_three]
      interval_cases n
      · exact ⟨0, rfl⟩
      · exact ⟨3, by simp [h6, h7, h8]⟩
      · exact ⟨2, by simp [h7, h8]⟩
      · exact ⟨1, by simp [h8]⟩
      · exact ⟨1, by simp [h9]⟩
      · exact ⟨2, by simp [h10, h9]⟩
      · exact ⟨3, by simp [h11, h12, h8]⟩
      · exact ⟨2, by simp [h12, h8]⟩
    by_cases hp : n.Prime
    · have hstep : a n = n + 1 := of_prime hp
      have hnp : ¬ (n + 1).Prime := by
        intro h
        have hd : 2 ∣ n + 1 := by
          rcases hp.eq_two_or_odd with h2 | hodd <;> omega
        have := h.eq_one_or_self_of_dvd 2 hd
        omega
      have ⟨hl, hu⟩ := (bounds (n + 1)).2
      obtain ⟨k, hk⟩ := ih (a (n + 1)) (by have := hu (by omega) hnp; omega) (hl (by omega))
      exact ⟨k + 2, by simpa only [Function.iterate_succ_apply, hstep] using hk⟩
    · have ⟨hl, hu⟩ := (bounds n).2
      obtain ⟨k, hk⟩ := ih (a n) (by have := hu (by omega) hp; omega) (hl (by omega))
      exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
