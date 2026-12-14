import OMAStatements.S_mo_452076
import Mathlib
open ArithmeticFunction

lemma inner452 (n e : ℕ) (he : e ∣ n) (he0 : 0 < e) (c : ℚ) :
    ∑ k ∈ Finset.Icc 1 n, (if e ∣ k then (e : ℚ) * c / k else 0) = c * OMA.S_mo_452076.H (n / e) := by
  rw [← Finset.sum_filter, OMA.S_mo_452076.H, Finset.mul_sum]
  apply Finset.sum_nbij' (fun k => k / e) (fun i => e * i)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨h1, h2⟩, m, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left _ he0]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at h1
      · exact h
    · obtain ⟨q, rfl⟩ := he
      rw [Nat.mul_div_cancel_left _ he0]
      exact le_of_mul_le_mul_left h2 he0
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    obtain ⟨q, rfl⟩ := he
    rw [Nat.mul_div_cancel_left _ he0] at hi
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · nlinarith
    · exact Nat.mul_le_mul_left _ hi.2
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro i hi
    exact Nat.mul_div_cancel_left _ he0
  · intro k hk
    simp only [Finset.mem_filter] at hk
    obtain ⟨m, rfl⟩ := hk.2
    rw [Nat.mul_div_cancel_left _ he0]
    have : (e : ℚ) ≠ 0 := by exact_mod_cast he0.ne'
    push_cast
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_452076.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hR : ∀ k ∈ Finset.Icc 1 n, (OMA.S_mo_452076.a (Nat.gcd n k) : ℚ) / k =
      ∑ e ∈ n.divisors, (if e ∣ k then (e : ℚ) * (moebius e : ℚ) / k else 0) := by
    intro k hk
    have hk0 : k ≠ 0 := by simp at hk; omega
    unfold OMA.S_mo_452076.a
    push_cast
    rw [Finset.sum_div]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, hn0⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left _ (by omega)).ne'⟩
    · intro d _; rfl
  rw [Finset.sum_congr rfl hR, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.mem_divisors] at hd
  rw [inner452 n d hd.1 (Nat.pos_of_dvd_of_pos hd.1 (by omega))]
