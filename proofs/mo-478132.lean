import OMAStatements.S_mo_478132
import Mathlib

namespace OMA.P_mo_478132

open Filter Topology

lemma card_le (d : ℕ) : Fintype.card (Nat.Partition d) ≤ (d + 1) ^ (d + 1) := by
  classical
  have hcount : ∀ (p : Nat.Partition d) (i : ℕ), Multiset.count i p.parts ≤ d := by
    intro p i
    have h1 : Multiset.count i p.parts ≤ Multiset.card p.parts := Multiset.count_le_card _ _
    have h2 : Multiset.card p.parts • 1 ≤ p.parts.sum :=
      Multiset.card_nsmul_le_sum (fun x hx => p.parts_pos hx)
    rw [p.parts_sum, smul_eq_mul, mul_one] at h2
    exact h1.trans h2
  have hf : Function.Injective (fun (p : Nat.Partition d) (i : Fin (d + 1)) =>
      (⟨Multiset.count (i : ℕ) p.parts, Nat.lt_succ_of_le (hcount p i)⟩ : Fin (d + 1))) := by
    intro p q h
    apply Nat.Partition.ext
    ext i
    by_cases hi : i ≤ d
    · have h1 := congrArg (fun g : Fin (d + 1) → Fin (d + 1) =>
        ((g ⟨i, Nat.lt_succ_of_le hi⟩ : Fin (d + 1)) : ℕ)) h
      exact h1
    · have hp : i ∉ p.parts := fun hm => hi (by
        have h1 := Multiset.le_sum_of_mem hm
        rwa [p.parts_sum] at h1)
      have hq : i ∉ q.parts := fun hm => hi (by
        have h1 := Multiset.le_sum_of_mem hm
        rwa [q.parts_sum] at h1)
      rw [Multiset.count_eq_zero_of_notMem hp, Multiset.count_eq_zero_of_notMem hq]
  have h3 := Fintype.card_le_of_injective _ hf
  simpa using h3

lemma bound (d : ℕ) (hd : 1 ≤ d) (N : ℝ) (hN : N ≤ (3 * (d : ℝ)) ^ (4 * d)) :
    N / (3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) ≤ 1 / (3 * (d : ℝ)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (1 : ℝ) ≤ 3 * d := by linarith
  have hB0 : (0 : ℝ) < 3 * d := by linarith
  have h2 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
  have h3 : d ≤ d ^ 3 := Nat.le_self_pow (by norm_num) d
  have hE : 4 * d + 1 ≤ 3 * d ^ 3 + 3 * d ^ 2 := by linarith
  have hpow : (3 * (d : ℝ)) ^ (4 * d + 1) ≤ (3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) :=
    pow_le_pow_right₀ hB hE
  rw [div_le_iff₀ (pow_pos hB0 _)]
  calc N ≤ (3 * (d : ℝ)) ^ (4 * d) := hN
    _ = 1 / (3 * (d : ℝ)) * (3 * (d : ℝ)) ^ (4 * d + 1) := by
        rw [pow_succ]; field_simp
    _ ≤ 1 / (3 * (d : ℝ)) * (3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

lemma hg : Tendsto (fun d : ℕ => 1 / (3 * (d : ℝ))) atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 3 : ℝ)
  rw [mul_zero] at h
  refine h.congr fun d => ?_
  ring

end OMA.P_mo_478132

open Filter Topology OMA.P_mo_478132 in
/-- The number of partitions of d is at most (d+1)^(d+1) (a partition is determined by its part multiplicities), and exp(π√(2d/3)) ≤ e^(4d) ≤ (3d)^(4d); both numerators are at most (3d)^(4d) while the denominator is at least (3d)^(4d+1), so each ratio is at most 1/(3d). -/
theorem OMA.solution : type_of% @OMA.S_mo_478132.main := by
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_ hg
    filter_upwards [eventually_ge_atTop 1] with d hd
    apply bound d hd
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hB : (1 : ℝ) ≤ 3 * d := by linarith
    have h1 : (Fintype.card (Nat.Partition d) : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) := by
      exact_mod_cast card_le d
    have h2 : ((d : ℝ) + 1) ^ (d + 1) ≤ (3 * (d : ℝ)) ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h3 : (3 * (d : ℝ)) ^ (d + 1) ≤ (3 * (d : ℝ)) ^ (4 * d) :=
      pow_le_pow_right₀ hB (by omega)
    exact h1.trans (h2.trans h3)
  · refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_ hg
    filter_upwards [eventually_ge_atTop 1] with d hd
    apply bound d hd
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.one_le_sqrt]; norm_num
    have h1 : 1 / (4 * (d : ℝ) * Real.sqrt 3) ≤ 1 := by
      have h4 : (1 : ℝ) ≤ 4 * (d : ℝ) * Real.sqrt 3 := by nlinarith
      rw [div_le_one (by linarith)]
      exact h4
    have hsq : Real.sqrt (2 * (d : ℝ) / 3) ≤ d := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, by nlinarith⟩
    have h2 : Real.pi * Real.sqrt (2 * (d : ℝ) / 3) ≤ ((4 * d : ℕ) : ℝ) * 1 := by
      push_cast
      rw [mul_one]
      exact mul_le_mul Real.pi_le_four hsq (Real.sqrt_nonneg _) (by norm_num)
    have h3 : Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3)) ≤ Real.exp 1 ^ (4 * d) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 h2
    have he : Real.exp 1 ≤ 3 * (d : ℝ) := by
      have h5 := Real.exp_one_lt_d9
      linarith
    have h4 : Real.exp 1 ^ (4 * d) ≤ (3 * (d : ℝ)) ^ (4 * d) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he _
    calc 1 / (4 * (d : ℝ) * Real.sqrt 3) * Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3))
        ≤ 1 * Real.exp 1 ^ (4 * d) := mul_le_mul h1 h3 (Real.exp_pos _).le zero_le_one
      _ ≤ (3 * (d : ℝ)) ^ (4 * d) := by rw [one_mul]; exact h4
