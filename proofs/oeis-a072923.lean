import OMAStatements.S_oeis_a072923

-- Problem: A072923 disproof: counting distinct primes gives a(n) <= n/4 + 55
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a072923.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib
open Finset Real

open Filter Asymptotics
open OMA.S_oeis_a072923

namespace A072923

theorem tail_bound {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ 4 * k) :
    ⌊(1 + 1 / (k : ℝ)) ^ n⌋.toNat < 55 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn' : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hn
  have hexp : exp 4 < 55 := calc
    exp 4 = exp 1 ^ 4 := by
      rw [← exp_nat_mul]
      norm_num
    _ < (2.7182818286 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by decide)
    _ < 55 := by norm_num
  have hbase : 1 + 1 / (k : ℝ) ≤ exp (1 / k) := by
    simpa only [add_comm] using add_one_le_exp (1 / (k : ℝ))
  have hp : (1 + 1 / (k : ℝ)) ^ n < 55 := calc
    _ ≤ exp (1 / (k : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hbase _
    _ = exp ((n : ℝ) * (1 / k)) := (exp_nat_mul _ _).symm
    _ ≤ exp 4 := by
      apply exp_le_exp.mpr
      simpa only [mul_one_div] using (div_le_iff₀ hk').mpr hn'
    _ < 55 := hexp
  have hf : ⌊(1 + 1 / (k : ℝ)) ^ n⌋ < (55 : ℤ) :=
    Int.floor_lt.mpr (by simpa using hp)
  omega

theorem count_bound (n : ℕ) : a n ≤ n / 4 + 55 := by
  classical
  let f := fun k : ℕ => ⌊(1 + 1 / (k : ℝ)) ^ n⌋.toNat
  let s := (Finset.Icc 1 (n / 4)).image f
  have hsub : (((Finset.Icc 1 n).image f).filter Nat.Prime) ⊆ s ∪ range 55 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨hk₁, _⟩ := mem_Icc.mp hk
    apply mem_union.mpr
    by_cases h : n ≤ 4 * k
    · exact Or.inr (mem_range.mpr (tail_bound hk₁ h))
    · exact Or.inl (mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk₁, by omega⟩, rfl⟩)
  calc
    a n ≤ (s ∪ range 55).card := card_le_card hsub
    _ ≤ s.card + (range 55).card := card_union_le _ _
    _ ≤ (Finset.Icc 1 (n / 4)).card + (range 55).card :=
      Nat.add_le_add_right card_image_le _
    _ = n / 4 + 55 := by simp

theorem incompatible {C : ℝ} (hC : 0.47 ≤ C)
    (heq : IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n => C * n)) : False := by
  have hev := isLittleO_iff.mp heq (c := 1 / 4) (by norm_num)
  obtain ⟨n, herr, hn⟩ := (hev.and (eventually_ge_atTop (10000 : ℕ))).exists
  change ‖(a n : ℝ) - C * n‖ ≤ 1 / 4 * ‖C * n‖ at herr
  have hC₀ : 0 ≤ C := by linarith
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (mul_nonneg hC₀ (Nat.cast_nonneg n))] at herr
  have hlower := (abs_le.mp herr).1
  have hcard := count_bound n
  have hncard : 4 * a n ≤ n + 220 := by omega
  have hr : 4 * (a n : ℝ) ≤ n + 220 := by exact_mod_cast hncard
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)]

end A072923

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072923.main) := by
  rintro ⟨C, hC, _, heq⟩
  exact A072923.incompatible hC heq
