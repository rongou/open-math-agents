import OMAReductions.R_oeis_a231635_R1

/-!
# The minus-one prime partition conjecture

Credit: @pRizz

For even inputs, scale the coprime partition by two before applying the search.
For prime inputs there is only one proper divisor, and the normalized modulus
must be the input itself. Odd composite inputs retain the divisor search.
-/

namespace OMA.R_oeis_a231635_R1_H2_R1

/-- Even inputs, parameterized by their half. -/
def H1 : Prop :=
  ∀ n : ℕ, 50 < n →
    (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime (2 * (n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (2 * (n / m * k * (m - k)) - 1)

/-- Prime inputs for which the split with smaller summand one fails. -/
def H2 : Prop :=
  ∀ p : ℕ, 100 < p → p.Prime → ¬ Nat.Prime (p - 2) →
    ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ p ∧ Nat.Prime (k * (p - k) - 1)

/-- The remaining odd composite inputs. -/
def H3 : Prop :=
  ∀ n : ℕ, 100 < n → n % 2 = 1 → ¬ n.Prime →
    (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime ((n - d) - 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (n / m * k * (m - k) - 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a231635_R1.H2 := by
  intro hEven hPrime hOdd n hn hdiv
  by_cases hParity : n % 2 = 0
  · let r := n / 2
    have hnr : n = 2 * r := by dsimp [r]; omega
    have hr : 50 < r := by omega
    have hNoPrime (d : ℕ) (hd : d ∣ r) (hlt : d < r) :
        ¬ Nat.Prime (2 * (r - d) - 1) := by
      rw [Nat.mul_sub, ← hnr]
      exact hdiv (2 * d) (hnr ▸ Nat.mul_dvd_mul_left 2 hd) (by omega)
    obtain ⟨m, hm, k, hk, hkm, hcop, hp⟩ := hEven r hr hNoPrime
    refine ⟨m, hnr ▸ dvd_mul_of_dvd_right hm 2, k, hk, hkm, hcop, ?_⟩
    rw [hnr, Nat.mul_div_assoc _ hm]
    simpa only [Nat.mul_assoc] using hp
  · by_cases hp : n.Prime
    · have hNoPrime : ¬ Nat.Prime (n - 2) := by
        simpa only [Nat.sub_sub, Nat.reduceAdd] using hdiv 1 (one_dvd n) (by omega)
      obtain ⟨k, hk, hkn, hkPrime⟩ := hPrime n hn hp hNoPrime
      have hcop : k.Coprime n := (hp.coprime_iff_not_dvd.mpr (fun h =>
        (not_le_of_gt (show k < n by omega)) (Nat.le_of_dvd (by omega) h))).symm
      exact ⟨n, dvd_refl n, k, hk, hkn, hcop, by simpa [Nat.div_self hp.pos] using hkPrime⟩
    · exact hOdd n hn (by omega) hp hdiv

end OMA.R_oeis_a231635_R1_H2_R1
