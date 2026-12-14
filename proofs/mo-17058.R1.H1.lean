import OMAReductions.R_mo_17058_R1

-- Step mo-17058.R1.H1: hypothesis H1 of reduction mo-17058.R1
-- Credit: @shanyao114

private abbrev facts7 : List ℕ := [1, 2, 6, 24, 120, 720, 5040]

private lemma choose_gt_5040 (n : ℕ) (hn : 21 ≤ n) :
    ∀ k, 4 ≤ k → k + 4 ≤ n → 5040 < n.choose k := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro k hk hkn
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (by decide : ∀ k : Fin 18, 4 ≤ k.1 → 5040 < (21).descFactorial k.1 / k.1.factorial)
      ⟨k, by omega⟩ hk
  | succ n hn ih =>
    intro k hk hkn
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.choose_succ_succ]
      by_cases h : k + 5 ≤ n
      · exact Nat.lt_of_lt_of_le (ih (k + 1) hk h) (Nat.le_add_left _ _)
      · exact Nat.lt_of_lt_of_le (ih k (by omega) (by omega)) (Nat.le_add_right _ _)

private lemma solve_half {n k m : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (hn : n ≤ 100)
    (hc : n.choose k = m.factorial) :
    (n = 4 ∧ k = 2) ∨ (n = 10 ∧ k = 3) ∨ (n = 16 ∧ k = 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 (n.choose k) ≤ 6 := by
    rw [padicValNat_choose (by omega) (Nat.log_lt_of_lt_pow (by omega) (by omega : n < 2 ^ 7))]
    exact (Finset.card_filter_le _ _).trans (by decide)
  have hm : m ≤ 7 := by
    by_contra h
    have hdvd : 2 ^ 7 ∣ n.choose k :=
      hc ▸ dvd_trans (by decide : 2 ^ 7 ∣ Nat.factorial 8) (Nat.factorial_dvd_factorial (by omega))
    have := (padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne').mp hdvd
    omega
  have hmem : n.descFactorial k / k.factorial ∈ facts7 := by
    rw [← Nat.choose_eq_descFactorial_div_factorial, hc]
    exact (by decide : ∀ m : Fin 8, m.1.factorial ∈ facts7) ⟨m, by omega⟩
  by_cases h1 : n ≤ 20
  · exact (by decide :
      ∀ n : Fin 21, ∀ k : Fin 11, 2 ≤ k.1 → 2 * k.1 ≤ n.1 →
        n.1.descFactorial k.1 / k.1.factorial ∈ facts7 →
        (n.1 = 4 ∧ k.1 = 2) ∨ (n.1 = 10 ∧ k.1 = 3) ∨ (n.1 = 16 ∧ k.1 = 2))
      ⟨n, by omega⟩ ⟨k, by omega⟩ hk hkn hmem
  · by_cases h2 : k ≤ 3
    · exact absurd hmem ((by decide :
        ∀ n : Fin 101, 21 ≤ n.1 → ∀ k : Fin 4, 2 ≤ k.1 →
          n.1.descFactorial k.1 / k.1.factorial ∉ facts7)
        ⟨n, by omega⟩ (by dsimp; omega) ⟨k, by omega⟩ hk)
    · have hgt := choose_gt_5040 n (by omega) k (by omega) (by omega)
      have hle : m.factorial ≤ 5040 := Nat.factorial_le hm
      omega

theorem OMA.solution : OMA.R_mo_17058_R1.H1 := by
  intro n k m hk hkn hn hc
  by_cases h : 2 * k ≤ n
  · rcases solve_half hk h hn hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have hc' : n.choose (n - k) = m.factorial := by rwa [Nat.choose_symm (by omega)]
    rcases solve_half (by omega) (by omega) hn hc' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · obtain rfl : k = 2 := by omega
      simp
    · obtain rfl : k = 7 := by omega
      simp
    · obtain rfl : k = 14 := by omega
      simp
