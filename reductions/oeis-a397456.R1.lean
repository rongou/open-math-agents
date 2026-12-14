import OMAStatements.S_oeis_a397456

namespace OMA.R_oeis_a397456_R1

private lemma ten_le_pow {n : ℕ} (hn : 2 ≤ n) : 10 ≤ 10 ^ (n - 1) := by
  have h1 : 1 ≤ n - 1 := by omega
  calc 10 = 10 ^ 1 := by norm_num
    _ ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) h1

private lemma hundred_le_pow {n : ℕ} (hn : 2 ≤ n) : 100 ≤ 10 ^ n := by
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn

private lemma gapCount_eq_zero_of_ge {n g : ℕ} (hg : 10 ^ n ≤ g) :
    OMA.S_oeis_a397456.gapCount n g = 0 := by
  unfold OMA.S_oeis_a397456.gapCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  omega

private lemma gapCount_eq_zero_of_odd {n g : ℕ} (hn : 2 ≤ n) (hodd : g % 2 = 1) :
    OMA.S_oeis_a397456.gapCount n g = 0 := by
  unfold OMA.S_oeis_a397456.gapCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp h
  rw [Finset.mem_Ico] at hp
  rcases h with ⟨_, _, hp_prime, hpg_prime, _⟩
  have h10 : 10 ≤ p := le_trans (ten_le_pow hn) hp.1
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  have hpg_odd : (p + g) % 2 = 1 := by
    rcases hpg_prime.eq_two_or_odd with h2 | ho
    · omega
    · exact ho
  omega

/-- Finite even-gap check for 2-digit and 3-digit primes. -/
def H1 : Prop :=
  ∀ n ∈ Finset.Icc 2 3, ∀ k ∈ Finset.Ico 1 (10 ^ n / 2), 2 * k ≠ 6 →
    OMA.S_oeis_a397456.gapCount n (2 * k) < OMA.S_oeis_a397456.a n

/-- Finite even-gap check for 4-digit through 12-digit primes. -/
def H2 : Prop :=
  ∀ n ∈ Finset.Icc 4 12, ∀ k ∈ Finset.Ico 1 (10 ^ n / 2), 2 * k ≠ 6 →
    OMA.S_oeis_a397456.gapCount n (2 * k) < OMA.S_oeis_a397456.a n

lemma all_gaps_of_even_check {n : ℕ} (hn : 2 ≤ n)
    (heven : ∀ k ∈ Finset.Ico 1 (10 ^ n / 2), 2 * k ≠ 6 →
      OMA.S_oeis_a397456.gapCount n (2 * k) < OMA.S_oeis_a397456.a n) :
    ∀ g : ℕ, 0 < g → g ≠ 6 → OMA.S_oeis_a397456.gapCount n g < OMA.S_oeis_a397456.a n := by
  have h100 : 100 ≤ 10 ^ n := hundred_le_pow hn
  have ha_pos : 0 < OMA.S_oeis_a397456.a n := by
    have h1 : 1 ∈ Finset.Ico 1 (10 ^ n / 2) := by
      rw [Finset.mem_Ico]
      omega
    have hlt := heven 1 h1 (by omega)
    omega
  intro g hg_pos hg_ne
  by_cases hge : 10 ^ n ≤ g
  · rw [gapCount_eq_zero_of_ge hge]
    exact ha_pos
  · by_cases hodd : g % 2 = 1
    · rw [gapCount_eq_zero_of_odd hn hodd]
      exact ha_pos
    · have hev : 2 ∣ 10 ^ n := dvd_pow (by norm_num) (by omega)
      have hk_mem : g / 2 ∈ Finset.Ico 1 (10 ^ n / 2) := by
        rw [Finset.mem_Ico]
        omega
      have hk_eq : 2 * (g / 2) = g := by omega
      have hlt := heven (g / 2) hk_mem (by omega)
      rwa [hk_eq] at hlt

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397456.main := by
  intro h1 h2 n hn2 hn12
  by_cases hn3 : n ≤ 3
  · exact all_gaps_of_even_check hn2 (h1 n (Finset.mem_Icc.mpr ⟨hn2, hn3⟩))
  · exact all_gaps_of_even_check hn2 (h2 n (Finset.mem_Icc.mpr ⟨by omega, hn12⟩))

end OMA.R_oeis_a397456_R1
