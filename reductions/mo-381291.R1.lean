import OMAStatements.S_mo_381291

namespace OMA.R_mo_381291_R1

open OMA.S_mo_381291

def H1 : Prop := ∀ m n : ℕ, n < m → rho m n = 0

def H2 : Prop := ∀ n : ℕ, rho 1 n = n

def H3 : Prop := ∀ n : ℕ, rho 2 n = 2 * (n / 2)

def H4 : Prop :=
  ∀ k m n : ℕ, 2 ≤ k →
    ((1 ≤ m ∧ m ≤ 2 ^ k ∧ 2 ^ k ≤ n ∧ m + n < 2 ^ (k + 1) ∧ (m = 1 → n + 2 ≠ 2 ^ (k + 1))) →
      rho m n = rho (2 ^ (k + 1) - n) (2 ^ (k + 1) - m)) ∧
    ((2 ^ k + 1 ≤ m ∧ m ≤ n ∧ m + n < 3 * 2 ^ k) →
      rho m n = rho (3 * 2 ^ k - n) (3 * 2 ^ k - m))

theorem two_le_of_lt_pow {k : ℕ} (h : 2 < 2 ^ k) : 2 ≤ k := by
  by_contra hk
  interval_cases k <;> simp at h

theorem part_one (h2 : H2) (h3 : H3) (h4 : H4) (k m n : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ 2 ^ k) (hkn : 2 ^ k ≤ n) (hnk : n < 2 ^ (k + 1)) :
    rho m n = rho (2 ^ (k + 1) - n) (2 ^ (k + 1) - m) := by
  have hN : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases lt_trichotomy (m + n) (2 ^ (k + 1)) with hlt | heq | hgt
  · by_cases hs : m = 1 ∧ n + 2 = 2 ^ (k + 1)
    · obtain ⟨rfl, hs⟩ := hs
      have e1 : 2 ^ (k + 1) - n = 2 := by omega
      rw [e1, h2, h3]
      omega
    · have hk : 2 ≤ k := two_le_of_lt_pow (by omega)
      exact (h4 k m n hk).1 ⟨hm1, hmk, hkn, hlt, fun h => fun h' => hs ⟨h, h'⟩⟩
  · have e1 : 2 ^ (k + 1) - n = m := by omega
    have e2 : 2 ^ (k + 1) - m = n := by omega
    rw [e1, e2]
  · by_cases hs : m = 2 ∧ n + 1 = 2 ^ (k + 1)
    · obtain ⟨rfl, hs⟩ := hs
      have e1 : 2 ^ (k + 1) - n = 1 := by omega
      rw [e1, h2, h3]
      omega
    · have hk : 2 ≤ k := two_le_of_lt_pow (by omega)
      have h := (h4 k (2 ^ (k + 1) - n) (2 ^ (k + 1) - m) hk).1
        ⟨by omega, by omega, by omega, by omega, fun h => by omega⟩
      have e1 : 2 ^ (k + 1) - (2 ^ (k + 1) - m) = m := by omega
      have e2 : 2 ^ (k + 1) - (2 ^ (k + 1) - n) = n := by omega
      rw [e1, e2] at h
      exact h.symm

theorem part_two (h1 : H1) (h4 : H4) (k m n : ℕ)
    (hkm : 2 ^ k + 1 ≤ m) (hmk : m ≤ 2 ^ (k + 1)) (hnk : n < 2 ^ (k + 1)) :
    rho m n = rho (3 * 2 ^ k - n) (3 * 2 ^ k - m) := by
  have hN : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  by_cases hnm : n < m
  · rw [h1 m n hnm, h1 _ _ (by omega)]
  rcases lt_trichotomy (m + n) (3 * 2 ^ k) with hlt | heq | hgt
  · have hk : 2 ≤ k := two_le_of_lt_pow (by omega)
    exact (h4 k m n hk).2 ⟨hkm, by omega, hlt⟩
  · have e1 : 3 * 2 ^ k - n = m := by omega
    have e2 : 3 * 2 ^ k - m = n := by omega
    rw [e1, e2]
  · have hk : 2 ≤ k := two_le_of_lt_pow (by omega)
    have h := (h4 k (3 * 2 ^ k - n) (3 * 2 ^ k - m) hk).2 ⟨by omega, by omega, by omega⟩
    have e1 : 3 * 2 ^ k - (3 * 2 ^ k - m) = m := by omega
    have e2 : 3 * 2 ^ k - (3 * 2 ^ k - n) = n := by omega
    rw [e1, e2] at h
    exact h.symm

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_381291.main := by
  intro h1 h2 h3 h4 k m n
  exact ⟨fun ⟨a, b, c, d⟩ => part_one h2 h3 h4 k m n a b c d,
    fun ⟨a, b, _, d⟩ => part_two h1 h4 k m n a b d⟩

end OMA.R_mo_381291_R1
