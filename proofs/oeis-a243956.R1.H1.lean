import OMAReductions.R_oeis_a243956_R1
namespace OMA.Auto
def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))
theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)
def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)
theorem pr_prime (x : ℕ) : pr x = true → x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
  · exact Nat.prime_two
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
    have hd := Nat.minFac_dvd x
    have hodd : x.minFac % 2 = 1 := by
      rcases h4.eq_two_or_odd with h5 | h5
      · rw [h5] at hd; omega
      · exact h5
    rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
    · omega
    · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
end OMA.Auto
set_option maxHeartbeats 0 in
set_option maxRecDepth 9999 in
open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a243956_R1.H1 := λ n a b => ((by decide +kernel : ∀ n ≤ 1701, 701 < n → ∃ i ∈ [703, 707, 723, 787, 452, 693, 753, 682, 943, 737, 773, 432, 1045, 1, 578, 822, 637, 588, 903, 907, 957, 1507, 1138, 40, 138, 23, 653, 1132, 18, 32, 348], 0 < i ∧ i < n ∧ pr (6 * i - 1) = true ∧ pr (6 * i + 1) = true ∧ pr (6 * (n - i) - 1) = true ∧ pr (6 * (n - i) + 1) = true) n b a).elim λ i h => ⟨i, n - i, h.2.1, by have := h.2.2.1; omega, by have := h.2.2.1; omega, pr_prime _ h.2.2.2.1, pr_prime _ h.2.2.2.2.1, pr_prime _ h.2.2.2.2.2.1, pr_prime _ h.2.2.2.2.2.2⟩
