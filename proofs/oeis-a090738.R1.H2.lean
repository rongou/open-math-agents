import OMAReductions.R_oeis_a090738_R1
import Mathlib

namespace A090738Cnt

open Classical

theorem aux : ∀ m : ℕ, 2 ≤ m → 240 * m < 100 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    linarith

theorem cnt (m : ℕ) (hm : 2 ≤ m) :
    ((Finset.range (10 ^ (60 * m))).filter fun y =>
      y % 7 = 5 ∧ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ y = p ^ e).card < 10 ^ (14 * m) := by
  have hsub : ((Finset.range (10 ^ (60 * m))).filter fun y =>
      y % 7 = 5 ∧ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ y = p ^ e) ⊆
      (Finset.range (10 ^ (12 * m)) ×ˢ Finset.range (240 * m)).image
        (fun q : ℕ × ℕ => q.1 ^ q.2) := by
    intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨hlt, h5, p, e, hp, he, rfl⟩ := hy
    have he5 : 5 ≤ e := by
      by_contra hc
      have hr : p % 7 < 7 := Nat.mod_lt _ (by norm_num)
      rw [Nat.pow_mod] at h5
      have h234 : e = 2 ∨ e = 3 ∨ e = 4 := by omega
      rcases h234 with rfl | rfl | rfl <;> interval_cases (p % 7) <;> simp at h5
    rw [Finset.mem_image]
    refine ⟨(p, e), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor
    · by_contra hc
      rw [not_lt] at hc
      have h1 : (10 ^ (12 * m)) ^ 5 ≤ p ^ e :=
        (Nat.pow_le_pow_left hc 5).trans (Nat.pow_le_pow_right hp.pos he5)
      have e1 : (10 ^ (12 * m)) ^ 5 = 10 ^ (60 * m) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [e1] at h1
      exact absurd hlt (not_lt.mpr h1)
    · by_contra hc
      rw [not_lt] at hc
      have h1 : 2 ^ (240 * m) ≤ p ^ e :=
        (Nat.pow_le_pow_right (by norm_num) hc).trans (Nat.pow_le_pow_left hp.two_le e)
      have e1 : 10 ^ (60 * m) ≤ 2 ^ (240 * m) := by
        have h2 : (2 : ℕ) ^ (240 * m) = 16 ^ (60 * m) := by
          rw [show 240 * m = 4 * (60 * m) by ring, pow_mul]
          norm_num
        rw [h2]
        exact Nat.pow_le_pow_left (by norm_num) _
      exact absurd hlt (not_lt.mpr (e1.trans h1))
  have hpos : 0 < 10 ^ (12 * m) := by positivity
  have ha := aux m hm
  calc _ ≤ ((Finset.range (10 ^ (12 * m)) ×ˢ Finset.range (240 * m)).image
        (fun q : ℕ × ℕ => q.1 ^ q.2)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (10 ^ (12 * m)) ×ˢ Finset.range (240 * m)).card := Finset.card_image_le
    _ = 10 ^ (12 * m) * (240 * m) := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
    _ < 10 ^ (12 * m) * 100 ^ m := by nlinarith
    _ = 10 ^ (14 * m) := by
        rw [show 14 * m = 12 * m + 2 * m by ring, pow_add, pow_mul 10 2 m]
        norm_num

end A090738Cnt

open A090738Cnt in
theorem OMA.solution : OMA.R_oeis_a090738_R1.H2 := by
  exact fun m hm => cnt m hm
