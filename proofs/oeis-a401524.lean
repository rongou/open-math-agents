import OMAStatements.S_oeis_a401524
import Mathlib
namespace OMA.W231

open OMA.S_oeis_a401524

lemma v2_two_mul (n : ℕ) (h : 0 < n) : v₂ (2 * n) = v₂ n + 1 := by
  unfold v₂
  rw [padicValNat.mul (by norm_num) (by omega)]
  simp [add_comm]

lemma v2_odd (n : ℕ) (h : n % 2 = 1) : v₂ n = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

lemma value_even (n : ℕ) (h : 0 < n) :
    value (2 * n) = if n = 2 ^ (v₂ n) then (v₂ n + 1) % 2 else 1 - (v₂ n + 1) % 2 := by
  have hiff : (2 * n = 2 ^ (v₂ n + 1)) ↔ (n = 2 ^ v₂ n) := by
    rw [pow_succ]; omega
  unfold value
  rw [if_neg (by omega), if_neg (by omega), v2_two_mul n h]
  by_cases hp : n = 2 ^ v₂ n
  · rw [if_pos (hiff.mpr hp), if_pos hp]
  · rw [if_neg (fun e => hp (hiff.mp e)), if_neg hp]

lemma value_le (n : ℕ) : value n ≤ 2 := by
  unfold value
  split_ifs <;> omega

lemma even_part (n : ℕ) (h : 0 < n) : value (2 * n) = mexOne (value n) := by
  rw [value_even n h]
  rcases Nat.lt_or_ge n 2 with h1 | h1
  · have : n = 1 := by omega
    subst this
    have hv : v₂ 1 = 0 := by simp [v₂]
    simp [hv, value, mexOne]
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · have hv : value n = if n = 2 ^ v₂ n then v₂ n % 2 else 1 - v₂ n % 2 := by
      unfold value
      rw [if_neg (by omega), if_neg (by omega)]
    rw [hv]
    unfold mexOne
    split_ifs <;> omega
  · have hv : v₂ n = 0 := v2_odd n h2
    have hv2 : value n = 1 + v₂ (n + 1) % 2 := by
      unfold value
      rw [if_neg (by omega), if_pos h2]
    rw [hv2, hv]
    unfold mexOne
    rw [if_neg (by omega), if_neg (by simp)]

lemma odd_part (n : ℕ) (h1 : 1 < n) (h2 : Odd n) :
    value n = mexTwo (value (3 * n + 1)) (value ((3 * n + 1) / 2)) := by
  obtain ⟨k, rfl⟩ := h2
  have hvn : value (2 * k + 1) = 1 + v₂ (2 * k + 1 + 1) % 2 := by
    unfold value
    rw [if_neg (by omega), if_pos (by omega)]
  rw [hvn]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · -- k even, k = 2j, n = 4j+1, n+1 = 2(2j+1)
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have hj : 0 < j := by omega
    have e1 : 2 * (2 * j) + 1 + 1 = 2 * (2 * j + 1) := by ring
    have e2 : v₂ (2 * (2 * j) + 1 + 1) = 1 := by
      rw [e1, v2_two_mul _ (by omega), v2_odd _ (by omega)]
    rw [e2]
    set m := 3 * j + 1 with hm
    have e3 : 3 * (2 * (2 * j) + 1) + 1 = 2 * (2 * m) := by omega
    have e4 : (3 * (2 * (2 * j) + 1) + 1) / 2 = 2 * m := by omega
    rw [e4, e3, even_part (2 * m) (by omega)]
    have hy : value (2 * m) ≤ 1 := by
      rw [value_even m (by omega)]
      split_ifs <;> omega
    unfold mexOne mexTwo
    split_ifs <;> omega
  · -- k odd, k = 2j+1, n = 4j+3, n+1 = 4(j+1)
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    set q := 2 * j + 2 with hq
    have e1 : 2 * (2 * j + 1) + 1 + 1 = 2 * q := by omega
    have e2 : v₂ (2 * (2 * j + 1) + 1 + 1) = v₂ q + 1 := by
      rw [e1, v2_two_mul _ (by omega)]
    rw [e2]
    have e3 : 3 * (2 * (2 * j + 1) + 1) + 1 = 2 * (3 * q - 1) := by omega
    have e4 : (3 * (2 * (2 * j + 1) + 1) + 1) / 2 = 3 * q - 1 := by omega
    rw [e4, e3]
    have hodd : (3 * q - 1) % 2 = 1 := by omega
    have hx : value (2 * (3 * q - 1)) = 0 := by
      rw [value_even _ (by omega), v2_odd _ hodd]
      rw [if_neg (by simp; omega)]
    have hy : value (3 * q - 1) = 1 + v₂ q % 2 := by
      unfold value
      rw [if_neg (by omega), if_pos hodd]
      have : 3 * q - 1 + 1 = 3 * q := by omega
      rw [this]
      unfold v₂
      rw [padicValNat.mul (by norm_num) (by omega)]
      have h3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
      rw [h3, zero_add]
    rw [hx, hy]
    unfold mexTwo
    split_ifs <;> omega

lemma finite_part (n : ℕ) : (factors n).Finite := by
  have hs : (Set.pi Set.univ (fun _ : Fin n => Set.Iic (2 : ℕ))).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Iic 2)
  apply hs.subset
  rintro f ⟨s, rfl⟩
  intro i _
  exact value_le _

end OMA.W231

theorem OMA.solution : type_of% @OMA.S_oeis_a401524.main := by
  refine ⟨by simp [OMA.S_oeis_a401524.value], ?_, ?_, OMA.W231.finite_part⟩
  · exact OMA.W231.even_part
  · exact OMA.W231.odd_part

