import OMAReductions.R_oeis_a279612_R1

namespace OMA.P_oeis_a279612_R1_H3

open OMA.S_oeis_a279612

theorem sq_res (x : ℕ) :
    (x % 4 = 0 ∧ x ^ 2 % 16 = 0) ∨ (x % 4 = 2 ∧ x ^ 2 % 16 = 4) ∨
      (x % 2 = 1 ∧ x ^ 2 % 8 = 1) := by
  have e16 : x ^ 2 % 16 = (x % 16) ^ 2 % 16 := Nat.pow_mod x 2 16
  have e8 : x ^ 2 % 8 = x ^ 2 % 16 % 8 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have h4 : x % 4 = x % 16 % 4 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have h2 : x % 2 = x % 16 % 2 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have hr : x % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rw [e8, e16, h4, h2]
  generalize x % 16 = r at hr ⊢
  interval_cases r <;> simp

theorem pow_four_res (k : ℕ) :
    (k = 0 ∧ (4 : ℤ) ^ k = 1) ∨ (1 ≤ k ∧ (4 : ℤ) ^ k % 4 = 0) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · left
    subst h
    simp
  · right
    refine ⟨h, ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, pow_one]
    exact Int.mul_emod_right 4 _

theorem descent {n x y z w k : ℕ} (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 16 * n)
    (hl : (x : ℤ) + 2 * (y : ℤ) - 2 * (z : ℤ) = 4 ^ k) :
    4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w ∧ 1 ≤ k := by
  have hx := sq_res x
  have hy := sq_res y
  have hz := sq_res z
  have hw := sq_res w
  have hk := pow_four_res k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem scale_injective :
    Function.Injective
      (fun t : ℕ × ℕ × ℕ × ℕ => (4 * t.1, 4 * t.2.1, 4 * t.2.2.1, 4 * t.2.2.2)) := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Prod.mk.injEq]
  omega

theorem image_eq (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P (16 * n) t.1 t.2.1 t.2.2.1 t.2.2.2} =
      (fun t : ℕ × ℕ × ℕ × ℕ => (4 * t.1, 4 * t.2.1, 4 * t.2.2.1, 4 * t.2.2.2)) ''
        {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  ext ⟨x, y, z, w⟩
  constructor
  · rintro ⟨⟨k, hk⟩, hs⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩, hk1⟩ := descent hs hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
    refine ⟨(x', y', z', w'), ⟨⟨j, ?_⟩, ?_⟩, rfl⟩
    · rw [pow_add, pow_one] at hk
      push_cast at hk
      linarith
    · nlinarith
  · rintro ⟨⟨x', y', z', w'⟩, ⟨⟨k, hk⟩, hs⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    refine ⟨⟨k + 1, ?_⟩, ?_⟩
    · push_cast
      rw [pow_succ]
      linarith
    · rw [← hs]
      ring

end OMA.P_oeis_a279612_R1_H3

theorem OMA.solution : OMA.R_oeis_a279612_R1.H3 := by
  intro n
  unfold OMA.S_oeis_a279612.a
  rw [OMA.P_oeis_a279612_R1_H3.image_eq n,
    Set.ncard_image_of_injective _ OMA.P_oeis_a279612_R1_H3.scale_injective]
