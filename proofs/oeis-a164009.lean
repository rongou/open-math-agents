import OMAStatements.S_oeis_a164009
import Mathlib

namespace OMA.S_oeis_a164009

theorem lowerDiv_eq (n j : ℕ) (hn : 0 < n) :
    lowerDiv j = n ↔ (n ∣ j ∧ n * n ≤ j ∧ ∀ d, d ∣ j → d * d ≤ j → d ≤ n) := by
  unfold lowerDiv
  constructor
  · intro h
    have : ((Nat.divisors j).filter (fun d => d * d ≤ j)).Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun he => by rw [he, Finset.sup_empty] at h; exact absurd h.symm hn.ne'
    obtain ⟨m, hm, hs⟩ := Finset.exists_mem_eq_sup _ this id
    obtain rfl : m = n := h ▸ hs.symm
    simp only [Finset.mem_filter, Nat.mem_divisors] at hm
    exact ⟨hm.1.1, hm.2, fun d hd hdd => by
      rw [← h]; exact Finset.le_sup (f := id) (by simp [hd, hdd, hm.1.2])⟩
  · rintro ⟨h1, h2, h3⟩
    exact le_antisymm (Finset.sup_le fun d hd => by
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd; exact h3 d hd.1.1 hd.2)
      (Finset.le_sup (f := id) (by simp [h1, h2]; rintro rfl; simp at h2; omega))

theorem key (n i : ℕ) (hn : 12 < n) (hi : i ≤ 8) : lowerDiv (n * (n + i)) = n := by
  rw [lowerDiv_eq n _ (by omega)]
  refine ⟨Dvd.intro _ rfl, Nat.mul_le_mul_left n (by omega), fun d hd hdd => ?_⟩
  by_contra hlt
  obtain ⟨e, he⟩ := hd
  have hde : d ≤ e := Nat.le_of_mul_le_mul_left (he ▸ hdd) (by omega)
  obtain ⟨s, rfl⟩ : ∃ s, d = n + 1 + s := ⟨d - (n + 1), by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, e = n + 1 + s + t := ⟨e - (n + 1 + s), by omega⟩
  have h1 : n * i = n * (2 + 2 * s + t) + (1 + s) * (1 + s + t) := by nlinarith
  have hic : 2 + 2 * s + t < i := by
    by_contra h
    have := Nat.mul_le_mul_left n (Nat.le_of_not_lt h)
    nlinarith
  have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hic)
  have hk : n ≤ (1 + s) * (1 + s + t) := by nlinarith
  have hs : s ≤ 2 := by omega
  have ht : t ≤ 5 := by omega
  interval_cases s <;> interval_cases t <;> omega

theorem conj : type_of% @OMA.S_oeis_a164009.main := by
  intro n hn
  have hn0 : 0 < n := by omega
  have hset : (Finset.range (n * (n + 8))).filter (fun j => lowerDiv j = n) =
      (Finset.range 8).image (fun i => n * (n + i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hl⟩
      obtain ⟨⟨m, rfl⟩, h2, -⟩ := (lowerDiv_eq n j hn0).1 hl
      have := Nat.le_of_mul_le_mul_left h2 hn0
      exact ⟨m - n, by have := Nat.lt_of_mul_lt_mul_left hj; omega, by rw [Nat.add_sub_cancel' this]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) hn0, key n i hn (by omega)⟩
  have := Nat.nth_count (p := fun j => lowerDiv j = n) (key n 8 hn le_rfl)
  rw [Nat.count_eq_card_filter_range, hset, Finset.card_image_of_injective _
    fun x y h => by have := Nat.eq_of_mul_eq_mul_left hn0 h; omega, Finset.card_range] at this
  unfold a T
  rw [if_neg (by omega)]
  exact this

end OMA.S_oeis_a164009

theorem OMA.solution : type_of% @OMA.S_oeis_a164009.main :=
  OMA.S_oeis_a164009.conj
