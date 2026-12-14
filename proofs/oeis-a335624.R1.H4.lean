import OMAReductions.R_oeis_a335624_R1

namespace OMA.P_oeis_a335624_R1_H4

open OMA.S_oeis_a335624

theorem sq_mod_eight (X : ℕ) :
    (X % 2 = 0 ∧ (X ^ 2 % 8 = 0 ∨ X ^ 2 % 8 = 4)) ∨ (X % 2 = 1 ∧ X ^ 2 % 8 = 1) := by
  have h8 : X ^ 2 % 8 = (X % 8) ^ 2 % 8 := Nat.pow_mod X 2 8
  have h2 : X % 2 = X % 8 % 2 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  rw [h8, h2]
  have hr : X % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize X % 8 = r at hr ⊢
  interval_cases r <;> simp

set_option synthInstance.maxSize 1000 in
theorem search_small (N : ℕ) (hN : N = 2 ∨ N = 6 ∨ N = 10) :
    ∀ x < 4, ∀ y < 4, ∀ z < 4, ∀ w < 4, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = N →
      ∀ u < 7, x + 3 * y + 4 * z ≠ 2 * u ^ 2 := by
  rcases hN with rfl | rfl | rfl <;> decide +kernel

set_option synthInstance.maxSize 1000 in
theorem search_large :
    ∀ x < 10, ∀ y < 10, ∀ z < 10, ∀ w < 10, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 86 →
      ∀ u < 7, x + 3 * y + 4 * z ≠ 2 * u ^ 2 := by
  decide +kernel

theorem lt_of_sq_lt {x B C : ℕ} (hC : B ^ 2 = C) (h : x ^ 2 < C) : x < B := by
  by_contra hc
  have := Nat.pow_le_pow_left (not_lt.mp hc) 2
  omega

theorem no_rep (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 43) (x y z w u : ℕ)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 2 * m) (hlin : x + 3 * y + 4 * z = 2 * u ^ 2) : False := by
  rcases hm with rfl | rfl | rfl | rfl
  · have bx : x < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have by' : y < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have bz : z < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have bw : w < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have bu : u < 7 := lt_of_sq_lt (C := 49) (by norm_num) (by omega)
    exact search_small 2 (Or.inl rfl) x bx y by' z bz w bw hsum u bu hlin
  · have bx : x < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have by' : y < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have bz : z < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have bw : w < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have bu : u < 7 := lt_of_sq_lt (C := 49) (by norm_num) (by omega)
    exact search_small 6 (Or.inr (Or.inl rfl)) x bx y by' z bz w bw hsum u bu hlin
  · have bx : x < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have by' : y < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have bz : z < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have bw : w < 4 := lt_of_sq_lt (C := 16) (by norm_num) (by omega)
    have bu : u < 7 := lt_of_sq_lt (C := 49) (by norm_num) (by omega)
    exact search_small 10 (Or.inr (Or.inr rfl)) x bx y by' z bz w bw hsum u bu hlin
  · have bx : x < 10 := lt_of_sq_lt (C := 100) (by norm_num) (by omega)
    have by' : y < 10 := lt_of_sq_lt (C := 100) (by norm_num) (by omega)
    have bz : z < 10 := lt_of_sq_lt (C := 100) (by norm_num) (by omega)
    have bw : w < 10 := lt_of_sq_lt (C := 100) (by norm_num) (by omega)
    have bu : u < 7 := lt_of_sq_lt (C := 49) (by norm_num) (by omega)
    exact search_large x bx y by' z bz w bw hsum u bu hlin

theorem empty_of (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 43) :
    {t : ℕ × ℕ × ℕ × ℕ | P (8 * m) t.1 t.2.1 t.2.2.1 t.2.2.2} = ∅ := by
  ext ⟨X, Y, Z, W⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨s, hs⟩, h⟩
  have ev : X % 2 = 0 ∧ Y % 2 = 0 ∧ Z % 2 = 0 ∧ W % 2 = 0 := by
    rcases sq_mod_eight X with hX | hX <;> rcases sq_mod_eight Y with hY | hY <;>
      rcases sq_mod_eight Z with hZ | hZ <;> rcases sq_mod_eight W with hW | hW <;> omega
  obtain ⟨x, rfl⟩ : 2 ∣ X := Nat.dvd_of_mod_eq_zero ev.1
  obtain ⟨y, rfl⟩ : 2 ∣ Y := Nat.dvd_of_mod_eq_zero ev.2.1
  obtain ⟨z, rfl⟩ : 2 ∣ Z := Nat.dvd_of_mod_eq_zero ev.2.2.1
  obtain ⟨w, rfl⟩ : 2 ∣ W := Nat.dvd_of_mod_eq_zero ev.2.2.2
  have hs2 : s % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · exact h0
    · have hodd : s * s % 2 = 1 := by rw [Nat.mul_mod, h1]
      omega
  obtain ⟨u, rfl⟩ : 2 ∣ s := Nat.dvd_of_mod_eq_zero hs2
  have hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 2 * m := by
    have e : 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) = 4 * (2 * m) := by
      calc 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
          = (2 * x) ^ 2 + (2 * y) ^ 2 + (2 * z) ^ 2 + (2 * w) ^ 2 := by ring
        _ = 8 * m := h
        _ = 4 * (2 * m) := by ring
    omega
  have hlin : x + 3 * y + 4 * z = 2 * u ^ 2 := by
    have e : 2 * (x + 3 * y + 4 * z) = 2 * (2 * u ^ 2) := by
      calc 2 * (x + 3 * y + 4 * z) = 2 * x + 3 * (2 * y) + 4 * (2 * z) := by ring
        _ = 2 * u * (2 * u) := hs
        _ = 2 * (2 * u ^ 2) := by ring
    omega
  exact no_rep m hm x y z w u hsum hlin

end OMA.P_oeis_a335624_R1_H4

theorem OMA.solution : OMA.R_oeis_a335624_R1.H4 := by
  intro m hm
  have hm' : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 43 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  show Set.ncard _ = 0
  rw [OMA.P_oeis_a335624_R1_H4.empty_of m hm', Set.ncard_empty]
