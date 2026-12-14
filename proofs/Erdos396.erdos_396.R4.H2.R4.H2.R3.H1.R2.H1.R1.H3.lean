import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1

-- Step Erdos396.erdos_396.R4.H2.R4.H2.R3.H1.R2.H1.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R4.H2.R4.H2.R3.H1.R2.H1.R1
-- H3 := a units-digit carry (x = -d mod p, 2d < p) plus a carry at p^k, k >= 2, give p^2 | centralBinom x.
-- Proof: Kummer's theorem (Nat.factorization_choose') counts carries; positions 1 and k are two of them.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H1_R1.H3 := by
  intro x d p hp hd hdp hpx hk
  obtain ⟨k, hk2, hkx⟩ := hk
  have hr : x % p + d = p := by
    have h1 : p ∣ x % p + d := by
      have e := Nat.div_add_mod x p
      rw [← e, add_assoc] at hpx
      exact (Nat.dvd_add_right (dvd_mul_right p (x / p))).mp hpx
    obtain ⟨c, hc⟩ := h1
    have hlt := Nat.mod_lt x hp.pos
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  have h1x : p ^ 1 ≤ 2 * (x % p ^ 1) := by
    rw [pow_one]
    omega
  have hle : ∀ i, p ^ i ≤ 2 * (x % p ^ i) → 1 ≤ i ∧ i < Nat.log p (x + x) + 1 := by
    intro i hi
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp [Nat.mod_one] at hi
    have hm2 : p ^ i ≤ x + x := by
      have := Nat.mod_le x (p ^ i)
      omega
    exact ⟨Nat.one_le_iff_ne_zero.mpr hi0, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hm2)⟩
  have hfac := @Nat.factorization_choose' p x x (Nat.log p (x + x) + 1) hp (Nat.lt_succ_self _)
  have htwo : 2 ≤ (Nat.choose (x + x) x).factorization p := by
    rw [hfac]
    have hsub : ({1, k} : Finset ℕ) ⊆ (Finset.Ico 1 (Nat.log p (x + x) + 1)).filter
        (fun i => p ^ i ≤ x % p ^ i + x % p ^ i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      have hi' : p ^ i ≤ 2 * (x % p ^ i) := by
        rcases hi with rfl | rfl
        · exact h1x
        · exact hkx
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨hle i hi', by omega⟩
    have hc : ({1, k} : Finset ℕ).card = 2 := by
      rw [Finset.card_pair]
      omega
    calc 2 = ({1, k} : Finset ℕ).card := hc.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hc : Nat.centralBinom x = Nat.choose (x + x) x := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hc]
  exact (hp.pow_dvd_iff_le_factorization (Nat.choose_pos (Nat.le_add_left x x)).ne').mpr htwo
