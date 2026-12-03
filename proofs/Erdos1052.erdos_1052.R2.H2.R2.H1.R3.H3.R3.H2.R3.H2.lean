import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H3.R3.H2.R3
-- Credit: @tomo3141592653
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3
-- Elementary residue arithmetic modulo 4 and modulo 3.

namespace OMA.E1052X

lemma sq_mod4 {p : ℕ} (h : p % 4 = 1 ∨ p % 4 = 3) (k : ℕ) : (p ^ 2) ^ k % 4 = 1 := by
  have h2 : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases h with h | h <;> rw [h]
  rw [Nat.pow_mod, h2, Nat.one_pow]

lemma sq_mod3 {p : ℕ} (h : p % 3 = 1 ∨ p % 3 = 2) (k : ℕ) : (p ^ 2) ^ k % 3 = 1 := by
  have h2 : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases h with h | h <;> rw [h]
  rw [Nat.pow_mod, h2, Nat.one_pow]

lemma odd_prime_mod4 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h h2
  · omega

theorem t1 : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp h2 h
  have h4 := odd_prime_mod4 hp h2
  have key : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h1
    · rw [← two_mul, pow_mul]
      exact sq_mod4 h4 k
    · rw [Nat.pow_mod, h1, Nat.one_pow]
  have hN : 1 + p ^ e ≠ 0 := by omega
  have hd : 2 ∣ 1 + p ^ e := by omega
  have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hN).mp hd
  by_contra hne
  have h22 : 2 ≤ (1 + p ^ e).factorization 2 := by omega
  have := (Nat.prime_two.pow_dvd_iff_le_factorization hN).mpr h22
  omega

theorem t2 : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2 := by
  intro p e hp h2 h3 he
  obtain ⟨k, rfl⟩ := he
  have hs := sq_mod4 (Or.inr h3) k
  have key : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, hs, h3]
  have hN : 1 + p ^ (2 * k + 1) ≠ 0 := by omega
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hN).mp
  omega

theorem t3 : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  constructor
  · apply Nat.factorization_eq_zero_of_not_dvd
    rw [pow_succ]
    omega
  · exact ⟨2 ^ k, by ring⟩

lemma pow_mod3_one {p e : ℕ} (h : p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) : p ^ e % 3 = 1 := by
  rcases h with h1 | ⟨h2, k, rfl⟩
  · rw [Nat.pow_mod, h1, Nat.one_pow]
  · rw [← two_mul, pow_mul]
    exact sq_mod3 (Or.inr h2) k

lemma pow_mod3_two {p e : ℕ} (h2 : p % 3 = 2) (he : Odd e) : p ^ e % 3 = 2 := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_succ, pow_mul, Nat.mul_mod, sq_mod3 (Or.inr h2) k, h2]

theorem t4 : ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  constructor
  · rintro ⟨h2, he⟩
    have := pow_mod3_two h2 he
    omega
  · intro h
    have := pow_mod3_one h
    omega

theorem t6 : ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, h2, he⟩ := Finset.mem_filter.mp hp
        have h3 : 3 ∣ 1 + p ^ e p := by
          have := pow_mod3_two h2 he
          omega
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end OMA.E1052X

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R3.H2 :=
  OMA.E1052X.t6
