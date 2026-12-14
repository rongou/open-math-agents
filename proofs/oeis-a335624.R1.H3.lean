import OMAReductions.R_oeis_a335624_R1

namespace OMA.P_oeis_a335624_R1_H3

open OMA.S_oeis_a335624

def T (n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

def sc (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (4 * t.1, 4 * t.2.1, 4 * t.2.2.1, 4 * t.2.2.2)

theorem a_eq (n : ℕ) : a n = (T n).ncard := rfl

theorem T_finite (n : ℕ) : (T n).Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    (Set.finite_Iic n)))).subset
  rintro ⟨x, y, z, w⟩ ⟨-, h⟩
  dsimp only at h
  simp only [Set.mem_prod, Set.mem_Iic]
  have hx := Nat.le_self_pow two_ne_zero x
  have hy := Nat.le_self_pow two_ne_zero y
  have hz := Nat.le_self_pow two_ne_zero z
  have hw := Nat.le_self_pow two_ne_zero w
  omega

theorem sc_injective : Function.Injective sc := by
  rintro ⟨x, y, z, w⟩ ⟨x', y', z', w'⟩ h
  simp only [sc, Prod.mk.injEq] at h ⊢
  omega

theorem image_subset (n : ℕ) : sc '' T n ⊆ T (16 * n) := by
  rintro _ ⟨⟨x, y, z, w⟩, ⟨⟨r, hr⟩, h⟩, rfl⟩
  dsimp only at hr h
  refine ⟨⟨2 * r, ?_⟩, ?_⟩
  · show 4 * x + 3 * (4 * y) + 4 * (4 * z) = 2 * r * (2 * r)
    calc 4 * x + 3 * (4 * y) + 4 * (4 * z) = 4 * (x + 3 * y + 4 * z) := by ring
      _ = 2 * r * (2 * r) := by rw [hr]; ring
  · show (4 * x) ^ 2 + (4 * y) ^ 2 + (4 * z) ^ 2 + (4 * w) ^ 2 = 16 * n
    rw [← h]
    ring

theorem sq_cases (X : ℕ) :
    (X % 4 = 0 ∧ X ^ 2 % 16 = 0) ∨ (X % 4 = 2 ∧ X ^ 2 % 32 = 4) ∨ (X % 2 = 1 ∧ X ^ 2 % 8 = 1) := by
  have h32 : X ^ 2 % 32 = (X % 32) ^ 2 % 32 := Nat.pow_mod X 2 32
  have h16 : X ^ 2 % 16 = X ^ 2 % 32 % 16 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have h8 : X ^ 2 % 8 = X ^ 2 % 32 % 8 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have h4 : X % 4 = X % 32 % 4 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  have h2 : X % 2 = X % 32 % 2 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
  rw [h16, h8, h32, h4, h2]
  have hr : X % 32 < 32 := Nat.mod_lt _ (by norm_num)
  generalize X % 32 = r at hr ⊢
  interval_cases r <;> simp

theorem subset_image (n : ℕ) (hn : 2 ∣ n) : T (16 * n) ⊆ sc '' T n := by
  rintro ⟨X, Y, Z, W⟩ ⟨⟨s, hs⟩, h⟩
  dsimp only at hs h
  obtain ⟨n', rfl⟩ := hn
  have key : X % 4 = 0 ∧ Y % 4 = 0 ∧ Z % 4 = 0 ∧ W % 4 = 0 := by
    rcases sq_cases X with hX | hX | hX <;> rcases sq_cases Y with hY | hY | hY <;>
      rcases sq_cases Z with hZ | hZ | hZ <;> rcases sq_cases W with hW | hW | hW <;> omega
  obtain ⟨x, rfl⟩ : 4 ∣ X := Nat.dvd_of_mod_eq_zero key.1
  obtain ⟨y, rfl⟩ : 4 ∣ Y := Nat.dvd_of_mod_eq_zero key.2.1
  obtain ⟨z, rfl⟩ : 4 ∣ Z := Nat.dvd_of_mod_eq_zero key.2.2.1
  obtain ⟨w, rfl⟩ : 4 ∣ W := Nat.dvd_of_mod_eq_zero key.2.2.2
  have hs2 : s % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · exact h0
    · have hodd : s * s % 2 = 1 := by rw [Nat.mul_mod, h1]
      omega
  obtain ⟨u, rfl⟩ : 2 ∣ s := Nat.dvd_of_mod_eq_zero hs2
  refine ⟨(x, y, z, w), ⟨⟨u, ?_⟩, ?_⟩, rfl⟩
  · show x + 3 * y + 4 * z = u * u
    have e : 4 * (x + 3 * y + 4 * z) = 4 * (u * u) := by
      calc 4 * (x + 3 * y + 4 * z) = 4 * x + 3 * (4 * y) + 4 * (4 * z) := by ring
        _ = 2 * u * (2 * u) := hs
        _ = 4 * (u * u) := by ring
    omega
  · show x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 2 * n'
    have e : 16 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) = 16 * (2 * n') := by
      calc 16 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2)
          = (4 * x) ^ 2 + (4 * y) ^ 2 + (4 * z) ^ 2 + (4 * w) ^ 2 := by ring
        _ = 16 * (2 * n') := h
    omega

end OMA.P_oeis_a335624_R1_H3

theorem OMA.solution : OMA.R_oeis_a335624_R1.H3 := by
  intro n
  have le : OMA.S_oeis_a335624.a n ≤ OMA.S_oeis_a335624.a (16 * n) := by
    rw [OMA.P_oeis_a335624_R1_H3.a_eq, OMA.P_oeis_a335624_R1_H3.a_eq,
      ← Set.ncard_image_of_injective (OMA.P_oeis_a335624_R1_H3.T n)
        OMA.P_oeis_a335624_R1_H3.sc_injective]
    exact Set.ncard_le_ncard (OMA.P_oeis_a335624_R1_H3.image_subset n)
      (OMA.P_oeis_a335624_R1_H3.T_finite (16 * n))
  refine ⟨le, fun hn => ?_⟩
  rw [OMA.P_oeis_a335624_R1_H3.a_eq, OMA.P_oeis_a335624_R1_H3.a_eq,
    Set.Subset.antisymm (OMA.P_oeis_a335624_R1_H3.subset_image n hn)
      (OMA.P_oeis_a335624_R1_H3.image_subset n),
    Set.ncard_image_of_injective _ OMA.P_oeis_a335624_R1_H3.sc_injective]
