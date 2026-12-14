import OMAReductions.R_Erdos893_erdos_893_R1
import Mathlib

open Filter Finset

private abbrev F (k : ℕ) : ℕ := ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1)

private lemma icc (a b : ℕ) : Icc (a + 1) b = Ioc a b := by
  ext x; simp only [mem_Icc, mem_Ioc]; omega

theorem OMA.solution : OMA.R_Erdos893_erdos_893_R1.H1 := by
  intro h
  have hτ : ∀ k, 1 ≤ k → ArithmeticFunction.sigma 0 (2 ^ k - 1) = F k := by
    intro k hk
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors]
    have := Nat.one_lt_two_pow (n := k) (by omega)
    omega
  have hf : ∀ n, Erdos893.f n = ∑ k ∈ Icc 1 n, F k := by
    intro n
    unfold Erdos893.f
    exact sum_congr rfl (fun k hk => hτ k (mem_Icc.mp hk).1)
  have hsplit : ∀ n, Erdos893.f (2 * n) = Erdos893.f n +
      ∑ k ∈ Icc (n + 1) (2 * n), F k := by
    intro n
    rw [hf, hf, icc n (2 * n), icc 0 (2 * n), icc 0 n]
    rw [← sum_Ioc_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n)]
  have hpos : ∀ n, 1 ≤ n → 1 ≤ Erdos893.f n := by
    intro n hn
    unfold Erdos893.f
    have h1 := mem_Icc.mpr ⟨le_rfl, hn⟩
    simpa using single_le_sum (f := fun k => ArithmeticFunction.sigma 0 (2 ^ k - 1))
      (fun i _ => Nat.zero_le _) h1
  rw [tendsto_atTop]
  intro b
  obtain ⟨N₀, hN⟩ := h ⌈b⌉₊
  rw [eventually_atTop]
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  obtain ⟨hn0, hn1⟩ := max_le_iff.mp hn
  have hM := hN n hn0
  rw [← hf n] at hM
  have key : ⌈b⌉₊ * Erdos893.f n ≤ Erdos893.f (2 * n) := by
    rw [hsplit n]; exact le_add_left hM
  have hfpR : (0 : ℝ) < Erdos893.f n := by exact_mod_cast hpos n hn1
  rw [le_div_iff₀ hfpR]
  have hb := Nat.le_ceil b
  have key' : ((⌈b⌉₊ : ℕ) : ℝ) * Erdos893.f n ≤ Erdos893.f (2 * n) := by exact_mod_cast key
  nlinarith
