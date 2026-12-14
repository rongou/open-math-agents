import OMAReductions.R_oeis_a202750_R1

-- Reduction oeis-a202750.R1.H3.R1 of step oeis-a202750.R1.H3 (rows x = 1, -9 of A202750, denominator 2n)
-- Credit: @MK-Henry
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- For a prime p and p^r | 2n: if p is odd, p^r | n; if p = 2 and r = s + 1, then 2^s | n. So the step splits into
-- the odd primes (p^r | n gives p^r | T(n): H1 for x = 1, H2 for x = -9) and the prime 2 (the extra factor,
-- 2^s | n gives 2^(s+1) | T(n): H3 for x = 1, H4 for x = -9). Here T(n) = sum_{k<n} (A k + B) S_k(x).

namespace OMA.R_oeis_a202750_R1_H3_R1

open OMA.S_oeis_a202750

/-- Local split of `p^r | 2n` at one prime. -/
lemma split_two (T : ℤ) (n p r : ℕ) (hp : p.Prime)
    (hodd : p ≠ 2 → ∀ s : ℕ, p ^ s ∣ n → (p : ℤ) ^ s ∣ T)
    (htwo : ∀ s : ℕ, 2 ^ s ∣ n → (2 : ℤ) ^ (s + 1) ∣ T) (hd : p ^ r ∣ 2 * n) : (p : ℤ) ^ r ∣ T := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases r with _ | s
    · simp
    · have h1 : 2 ^ s ∣ n := by
        rw [pow_succ'] at hd
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd
      exact_mod_cast htwo s h1
  · have hcop : Nat.Coprime (p ^ r) 2 :=
      Nat.Coprime.pow_left r ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
    exact hodd hp2 r (hcop.dvd_of_dvd_mul_left hd)

/-- Row x = 1 at the odd primes. -/
def H1 : Prop :=
  ∀ p n r : ℕ, p.Prime → p ≠ 2 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((3 * k + 2 : ℕ) : ℤ) * row 1 k

/-- Row x = -9 at the odd primes not dividing x. -/
def H2 : Prop :=
  ∀ p n r : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ -9 → 0 < n → p ^ r ∣ n →
    (p : ℤ) ^ r ∣ ∑ k ∈ Finset.range n, ((5 * k + 4 : ℕ) : ℤ) * row (-9) k

/-- Row x = 1 at the prime 2, with the extra factor 2. -/
def H3 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ^ r ∣ n →
    (2 : ℤ) ^ (r + 1) ∣ ∑ k ∈ Finset.range n, ((3 * k + 2 : ℕ) : ℤ) * row 1 k

/-- Row x = -9 at the prime 2, with the extra factor 2. -/
def H4 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ^ r ∣ n →
    (2 : ℤ) ^ (r + 1) ∣ ∑ k ∈ Finset.range n, ((5 * k + 4 : ℕ) : ℤ) * row (-9) k

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a202750_R1.H3 := by
  intro h1 h2 h3 h4
  unfold OMA.R_oeis_a202750_R1.H3
  refine ⟨fun p n r hp hn hd => ?_, fun p n r hp hpx hn hd => ?_⟩
  · exact split_two _ n p r hp (fun hp2 s hs => h1 p n s hp hp2 hn hs) (fun s hs => h3 n s hn hs) hd
  · exact split_two _ n p r hp (fun hp2 s hs => h2 p n s hp hp2 hpx hn hs) (fun s hs => h4 n s hn hs) hd

end OMA.R_oeis_a202750_R1_H3_R1
