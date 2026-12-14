import OMAReductions.R_mse_4977548_R1

-- Credit: @dogaozden

namespace OMA.Mse4977548Aux

/-- Trial division from `d` on, with fuel: no divisor `m ≥ d` of `n` with `m * m ≤ n`. -/
def ptest (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => n < d * d || (n % d != 0 && ptest n k (d + 1))

/-- A kernel-friendly primality test. -/
def primeB (n : ℕ) : Bool := 2 ≤ n && ptest n n 2

theorem ptest_spec (n : ℕ) : ∀ k d, ptest n k d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, h => by simp [ptest] at h
  | k + 1, d, h => by
    intro m hdm hmm hdiv
    simp only [ptest, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ptest_spec n k (d + 1) h2 m hlt hmm hdiv

theorem primeB_spec (n : ℕ) (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms hdiv => ptest_spec n n 2 h.2 m hm ?_ hdiv⟩
  exact Nat.le_sqrt.mp hms

end OMA.Mse4977548Aux

open OMA.Mse4977548Aux

set_option maxRecDepth 100000 in
theorem OMA.Mse4977548Aux.keyPos : ∀ m < 301, 0 < m →
    (List.range 20).any (fun r => primeB r && (List.range 320).any (fun s =>
      primeB s && m < r * s &&
      primeB (r * s - m))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.Mse4977548Aux.keyNeg : ∀ m < 301, 0 < m →
    (List.range 20).any (fun r => primeB r && (List.range 320).any (fun s =>
      primeB s && primeB (r * s + m))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_4977548_R1.H1 := by
  intro n hn hN
  have hm : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  rcases Int.natAbs_eq n with h | h
  · have hk := keyPos n.natAbs (by omega) hm
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨r, -, hr, s, -, ⟨hs, hlt⟩, hp⟩ := hk
    refine ⟨r, s, r * s - n.natAbs, primeB_spec _ hr,
      primeB_spec _ hs, primeB_spec _ hp, ?_⟩
    generalize r * s = t at hlt ⊢
    omega
  · have hk := keyNeg n.natAbs (by omega) hm
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨r, -, hr, s, -, hs, hp⟩ := hk
    refine ⟨r, s, r * s + n.natAbs, primeB_spec _ hr,
      primeB_spec _ hs, primeB_spec _ hp, ?_⟩
    generalize r * s = t
    omega

