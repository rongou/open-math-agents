import OMAReductions.R_TwinPrimes_twin_primes_R1_H2_R1

-- Step TwinPrimes.twin_primes.R1.H2.R1.H1: hypothesis H1 of reduction TwinPrimes.twin_primes.R1.H2.R1
-- Credit: @ryanchard

open Filter Finset Real

lemma twinH1_card (p : Nat.Primes) :
    ((({0, 2} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℝ) =
      if (p : ℕ) = 2 then (1 : ℝ) else 2 := by
  have hp := p.2
  by_cases h2 : (p : ℕ) = 2
  · rw [if_pos h2, h2]
    rw [Finset.image_insert, Finset.image_singleton]
    norm_num
  · rw [if_neg h2]
    have hge : 3 ≤ (p : ℕ) := by
      have := hp.two_le
      omega
    have h0 : 0 % (p : ℕ) = 0 := Nat.zero_mod _
    have h2' : 2 % (p : ℕ) = 2 := Nat.mod_eq_of_lt (by omega)
    rw [Finset.image_insert, Finset.image_singleton, h0, h2']
    norm_num

lemma twinH1_odd (N n : ℕ) (hN : 2 ≤ N) (hn : n ∈ Ioc N (2 * N)) (c : ℝ)
    (hne : ((if n.Prime then log (n : ℝ) else 0) +
      (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) * c ≠ 0) : n % 2 = 1 := by
  rw [Finset.mem_Ioc] at hn
  by_contra hodd
  have hev : Even n := Nat.even_iff.mpr (by omega)
  have h1 : ¬ n.Prime := fun hp => by
    have := (hp.even_iff).mp hev
    omega
  have h2 : ¬ (n + 2).Prime := fun hp => by
    have := (hp.even_iff).mp (by simpa [Nat.even_add] using hev)
    omega
  apply hne
  simp [h1, h2]

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R1_H2_R1.H1 := by
  rintro ⟨r, hr0, hr1, l, k, hl, h⟩
  refine ⟨r, hr0, hr1, l, hl, 1 / ((k : ℝ) + 1), by positivity, ?_⟩
  dsimp only at h ⊢
  have hprod : ∀ n : ℕ, ∏ a ∈ ({0, 2} : Finset ℕ), (n + a) = n * (n + 2) := by
    intro n
    simp
  simp only [hprod, twinH1_card]
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, hN, hle⟩ := h M
  refine ⟨N, le_trans (le_max_left _ _) hN, ?_⟩
  refine le_trans hle (le_of_eq ?_)
  apply Finset.sum_filter_of_ne
  intro n hn hne
  exact twinH1_odd N n (le_trans (le_max_right _ _) hN) hn _ hne
