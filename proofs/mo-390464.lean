import OMAStatements.S_mo_390464
import Mathlib

namespace OMA.P_mo_390464

open OMA.S_mo_390464
open ArithmeticFunction

private def q0 (ε : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, ε (j + 1) * (sigma 0 (j + 1) : ℤ)

private def q1 (n : ℕ) : ℤ :=
  (n : ℤ) * (sigma 0 n : ℤ) - (sigma 1 n : ℤ)

private theorem q2 (ε : ℕ → ℤ) (n : ℕ) :
    signedSum ε (n + 1) =
      signedSum ε n + q0 ε n + ε (n + 1) * q1 (n + 1) := by
  unfold signedSum q0 q1
  rw [Finset.sum_range_succ, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem q3 (ε : ℕ → ℤ) (k : ℕ) :
    signedSum ε (k + 2) - 2 * signedSum ε (k + 1) + signedSum ε k =
      ε (k + 2) * q1 (k + 2) -
      ε (k + 1) * (q1 (k + 1) - (sigma 0 (k + 1) : ℤ)) := by
  have h₀ := q2 ε k
  have h₁ := q2 ε (k + 1)
  have hcount : q0 ε (k + 1) = q0 ε k +
      ε (k + 1) * (sigma 0 (k + 1) : ℤ) :=
    Finset.sum_range_succ _ _
  rw [hcount] at h₁
  linear_combination h₁ - h₀

private theorem q4 (p : ℕ) (hp : p.Prime) :
    q1 p - (sigma 0 p : ℤ) = (p : ℤ) - 3 := by
  have h₀ : sigma 0 p = 2 := by
    simpa using (sigma_zero_apply_prime_pow (i := 1) hp)
  have h₁ : sigma 1 p = 1 + p := by
    simpa [Finset.sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) hp)
  unfold q1
  rw [h₀, h₁]
  push_cast
  ring

private theorem q5 (n : ℕ) :
    q1 n = ∑ d ∈ n.divisors, ((n : ℤ) - (d : ℤ)) := by
  simp [q1, sigma_zero_apply, sigma_one_apply, Finset.sum_sub_distrib,
    Finset.sum_const, mul_comm]

private theorem q6 (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℤ) + ((p + 1) / 2 : ℕ) ≤ q1 (p + 1) := by
  let m := (p + 1) / 2
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  have hm : p + 1 = 2 * m := by dsimp [m]; omega
  have hdiv : m ∣ p + 1 := ⟨2, by omega⟩
  have hne : m ≠ 1 := by omega
  have hsubset : ({1, m} : Finset ℕ) ⊆ (p + 1).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hdiv, by omega⟩
  rw [q5]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (f := fun d : ℕ => ((p + 1 : ℕ) : ℤ) - (d : ℤ))
    (fun d hd _ => sub_nonneg.mpr (by exact_mod_cast Nat.divisor_le hd))
  have hnotMem : 1 ∉ ({m} : Finset ℕ) := by simpa using Ne.symm hne
  rw [Finset.sum_insert hnotMem, Finset.sum_singleton] at hsum
  change (p : ℤ) + (m : ℤ) ≤ _
  omega

private theorem q7 {s : ℤ} (hs : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hs with rfl | rfl <;> norm_num

theorem q8 (N : ℕ) (hN : 5 ≤ N) (ε : ℕ → ℤ)
    (hε : ∀ j ∈ Finset.Icc 1 N, ε j = 1 ∨ ε j = -1) :
    ∃ n ∈ Finset.Icc 1 N, (N : ℤ) ≤ 16 * |signedSum ε n| := by
  obtain ⟨p, hp, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ((N - 1) / 2) (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hp3 : 3 ≤ k + 1 := by omega
  have hk : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hkp : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hkpp : k + 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have heven := q6 (k + 1) hp hp3
  change ((k + 1 : ℕ) : ℤ) + (((k + 2) / 2 : ℕ) : ℤ) ≤ q1 (k + 2) at heven
  have hNhalf : N ≤ 4 * ((k + 2) / 2) := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hNhalfInt : (N : ℤ) ≤ 4 * (((k + 2) / 2 : ℕ) : ℤ) := by
    exact_mod_cast hNhalf
  have hprime := q4 (k + 1) hp
  have hnonneg : 0 ≤ q1 (k + 2) := by omega
  have hprimeNonneg : 0 ≤ ((k + 1 : ℕ) : ℤ) - 3 := by omega
  have hlower := abs_sub_abs_le_abs_sub
    (ε (k + 2) * q1 (k + 2))
    (ε (k + 1) * (q1 (k + 1) - (sigma 0 (k + 1) : ℤ)))
  rw [← q3, hprime, abs_mul, abs_mul, q7 (hε _ hkpp), q7 (hε _ hkp),
    one_mul, one_mul, abs_of_nonneg hnonneg, abs_of_nonneg hprimeNonneg] at hlower
  have hlarge : (N : ℤ) ≤
      4 * |signedSum ε (k + 2) - 2 * signedSum ε (k + 1) + signedSum ε k| := by
    omega
  by_contra! h
  have hsmall (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      -(N : ℤ) < 16 * signedSum ε j ∧ 16 * signedSum ε j < (N : ℤ) := by
    have hj' := h j hj
    have hpos := le_abs_self (signedSum ε j)
    have hneg := neg_le_abs (signedSum ε j)
    omega
  have h₀ := hsmall k hk
  have h₁ := hsmall (k + 1) hkp
  have h₂ := hsmall (k + 2) hkpp
  have htriangle : |4 * (signedSum ε (k + 2) - 2 * signedSum ε (k + 1) +
      signedSum ε k)| < (N : ℤ) := by
    rw [abs_lt]
    omega
  rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 4 by decide)] at htriangle
  omega

end OMA.P_mo_390464

open OMA.P_mo_390464

theorem OMA.solution : type_of% @OMA.S_mo_390464.main := by
  refine ⟨fun N => (1 / 16 : ℝ) * N, ?_, ?_, 5, ?_⟩
  · intro a b hab
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hab) (by norm_num)
  · exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  · intro N hN ε hε
    obtain ⟨n, hn, hbound⟩ := q8 N hN ε hε
    refine ⟨n, hn, ?_⟩
    have hboundReal : (N : ℝ) ≤ 16 * ((|OMA.S_mo_390464.signedSum ε n| : ℤ) : ℝ) := by
      exact_mod_cast hbound
    linarith
