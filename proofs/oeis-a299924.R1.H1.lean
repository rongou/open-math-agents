import OMAReductions.R_oeis_a299924_R1
import Mathlib

namespace OMA.Sol_oeis_a299924_R1_H1

lemma sq_mod8 (x : ℕ) :
    (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) ∨ (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  have e : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
  have h2 : x % 2 = (x % 8) % 2 := by omega
  rw [e, h2]
  have h := Nat.mod_lt x (show 8 > 0 by norm_num)
  generalize x % 8 = r at *
  interval_cases r <;> decide

lemma half (x y z w m : ℕ) (h : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (4 * m) ^ 2) :
    x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 ∧ w % 2 = 0 := by
  have e : (4 * m) ^ 2 = 16 * m ^ 2 := by ring
  rw [e] at h
  have hx := sq_mod8 x
  have hy := sq_mod8 y
  have hz := sq_mod8 z
  have hw := sq_mod8 w
  generalize x ^ 2 = X at *
  generalize y ^ 2 = Y at *
  generalize z ^ 2 = Z at *
  generalize w ^ 2 = W at *
  generalize m ^ 2 = M at *
  omega

end OMA.Sol_oeis_a299924_R1_H1

open OMA.Sol_oeis_a299924_R1_H1

theorem OMA.solution : OMA.R_oeis_a299924_R1.H1 := by
  classical
  intro n _ h8
  obtain ⟨k, rfl⟩ := h8
  rw [show 8 * k / 4 = 2 * k by omega]
  unfold OMA.S_oeis_a299924.a
  symm
  refine Finset.card_bij
    (fun (t : ℕ × ℕ × ℕ × ℕ) _ =>
      ((4 * t.1, 4 * t.2.1, 4 * t.2.2.1, 4 * t.2.2.2) : ℕ × ℕ × ℕ × ℕ)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
    simp only [OMA.S_oeis_a299924.IsPow4] at ht ⊢
    obtain ⟨⟨hx, hy, hz, hw⟩, heq, ⟨j, hj⟩⟩ := ht
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_, ⟨j + 1, ?_⟩⟩
    · have e : (4 * t.1) ^ 2 + (4 * t.2.1) ^ 2 + (4 * t.2.2.1) ^ 2 + (4 * t.2.2.2) ^ 2
          = 16 * (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2) := by ring
      rw [e, heq]
      ring
    · rw [pow_succ]
      generalize 4 ^ j = P at hj ⊢
      omega
  · intro t1 _ t2 _ h
    simp only [Prod.ext_iff] at h ⊢
    omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    simp only [OMA.S_oeis_a299924.IsPow4] at ht
    obtain ⟨⟨hx, hy, hz, hw⟩, heq, ⟨j, hj⟩⟩ := ht
    have h1 : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = (4 * (2 * k)) ^ 2 := by
      rw [heq]
      ring
    obtain ⟨ex, ey, ez, ew⟩ := half t.1 t.2.1 t.2.2.1 t.2.2.2 (2 * k) h1
    obtain ⟨x1, hx1⟩ : ∃ x1, t.1 = 2 * x1 := ⟨t.1 / 2, by omega⟩
    obtain ⟨y1, hy1⟩ : ∃ y1, t.2.1 = 2 * y1 := ⟨t.2.1 / 2, by omega⟩
    obtain ⟨z1, hz1⟩ : ∃ z1, t.2.2.1 = 2 * z1 := ⟨t.2.2.1 / 2, by omega⟩
    obtain ⟨w1, hw1⟩ : ∃ w1, t.2.2.2 = 2 * w1 := ⟨t.2.2.2 / 2, by omega⟩
    rw [hx1, hy1, hz1, hw1] at heq
    have h2 : x1 ^ 2 + y1 ^ 2 + z1 ^ 2 + w1 ^ 2 = (4 * k) ^ 2 := by
      have e1 : (2 * x1) ^ 2 + (2 * y1) ^ 2 + (2 * z1) ^ 2 + (2 * w1) ^ 2
          = 4 * (x1 ^ 2 + y1 ^ 2 + z1 ^ 2 + w1 ^ 2) := by ring
      have e2 : (8 * k) ^ 2 = 4 * (4 * k) ^ 2 := by ring
      rw [e1, e2] at heq
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) heq
    obtain ⟨fx, fy, fz, fw⟩ := half x1 y1 z1 w1 k h2
    obtain ⟨x2, rfl⟩ : ∃ x2, x1 = 2 * x2 := ⟨x1 / 2, by omega⟩
    obtain ⟨y2, rfl⟩ : ∃ y2, y1 = 2 * y2 := ⟨y1 / 2, by omega⟩
    obtain ⟨z2, rfl⟩ : ∃ z2, z1 = 2 * z2 := ⟨z1 / 2, by omega⟩
    obtain ⟨w2, rfl⟩ : ∃ w2, w1 = 2 * w2 := ⟨w1 / 2, by omega⟩
    have h3 : x2 ^ 2 + y2 ^ 2 + z2 ^ 2 + w2 ^ 2 = (2 * k) ^ 2 := by
      have e1 : (2 * x2) ^ 2 + (2 * y2) ^ 2 + (2 * z2) ^ 2 + (2 * w2) ^ 2
          = 4 * (x2 ^ 2 + y2 ^ 2 + z2 ^ 2 + w2 ^ 2) := by ring
      have e2 : (4 * k) ^ 2 = 4 * (2 * k) ^ 2 := by ring
      rw [e1, e2] at h2
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2
    have hj' : ∃ i, x2 + 2 * y2 + 3 * z2 = 4 ^ i := by
      rcases j with _ | j
      · rw [pow_zero] at hj
        omega
      · rw [pow_succ] at hj
        refine ⟨j, ?_⟩
        generalize 4 ^ j = P at hj ⊢
        omega
    refine ⟨(x2, y2, z2, w2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, h3, hj'⟩
    · simp only [Prod.ext_iff]
      omega
