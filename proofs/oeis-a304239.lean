import OMAStatements.S_oeis_a304239
import Mathlib

open OMA.S_oeis_a304239

theorem OMA.a304239_nz : ∀ k < 39, 3 ≤ k → mertens k ≠ 0 := by decide +kernel
theorem OMA.a304239_le : ∀ k < 39, 3 ≤ k → |mertens k| ≤ 4 := by decide +kernel
theorem OMA.a304239_lt : ∀ k < 31, 3 ≤ k → |mertens k| < 4 := by decide +kernel
theorem OMA.a304239_v : mertens 0 = 0 ∧ mertens 1 = 1 ∧ mertens 2 = 0 ∧ mertens 31 = -4 ∧
    mertens 39 = 0 := by decide +kernel

theorem OMA.a304239_one : isIndex 1 := by
  obtain ⟨h0, h1, h2, -, -⟩ := OMA.a304239_v
  refine ⟨0, 2, by norm_num, by norm_num, h0, h2, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    obtain rfl : k = 1 := by omega
    rw [h1]; norm_num
  · intro k hk1 hk2
    obtain rfl : k = 1 := by omega
    exact le_rfl
  · intro k hk1 hk2
    omega

theorem OMA.a304239_31 : isIndex 31 := by
  obtain ⟨-, -, h2, h31, h39⟩ := OMA.a304239_v
  refine ⟨2, 39, by norm_num, by norm_num, h2, h39, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    exact OMA.a304239_nz k hk2 (by omega)
  · intro k hk1 hk2
    rw [h31]
    have := OMA.a304239_le k hk2 (by omega)
    norm_num
    exact this
  · intro k hk1 hk2
    rw [h31]
    have := OMA.a304239_lt k hk2 (by omega)
    norm_num
    exact this

theorem OMA.a304239_not (k : ℕ) (hk : k < 31) (hk1 : k ≠ 1) : ¬ isIndex k := by
  obtain ⟨-, -, h2, h31, -⟩ := OMA.a304239_v
  rintro ⟨a, b, hak, hkb, ha, hb, hz, hmax, -⟩
  have h2' : ¬ (a < 2 ∧ 2 < b) := fun h => hz 2 h.1 h.2 h2
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k <;> omega
  · have ha2 : a = 0 ∨ a = 2 := by
      by_contra hc
      exact OMA.a304239_nz a (by omega) (by omega) ha
    have hb39 : 39 ≤ b := by
      by_contra hc
      exact OMA.a304239_nz b (by omega) (by omega) hb
    rcases ha2 with rfl | rfl
    · exact h2' ⟨by omega, by omega⟩
    · have := hmax 31 (by omega) (by omega)
      rw [h31] at this
      have h4 := OMA.a304239_lt k hk hk3
      norm_num at this
      linarith

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a304239.main := by
  have c1 : Nat.count isIndex 1 = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact OMA.a304239_not k (by omega) (by omega)
  have c31 : Nat.count isIndex 31 = 1 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hp⟩
      by_contra hne
      exact OMA.a304239_not k hk hne hp
    · rintro rfl
      exact ⟨by norm_num, OMA.a304239_one⟩
  refine ⟨?_, ?_⟩
  · rw [← c1]
    exact Nat.nth_count OMA.a304239_one
  · rw [← c31]
    exact Nat.nth_count OMA.a304239_31
