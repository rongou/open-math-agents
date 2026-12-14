import OMAStatements.S_mo_405376
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private lemma geom_Ico_three_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ k ∈ Finset.Ico 3 M, r ^ k ≤ r ^ 3 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ h1r]
  induction M with
  | zero => simp; positivity
  | succ m ih =>
    by_cases hm : 3 ≤ m
    · have hmem : m ∉ Finset.Ico 3 m := by simp
      have hico : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert hmem]
      -- Stronger: (∑_{k=3}^{m-1} r^k) * (1 - r) = r^3 - r^m
      have htel : ∀ n : ℕ, 3 ≤ n → (∑ k ∈ Finset.Ico 3 n, r ^ k) * (1 - r) = r ^ 3 - r ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ j ihj =>
          by_cases hj : 3 ≤ j
          · have hmem' : j ∉ Finset.Ico 3 j := by simp
            have hico' : Finset.Ico 3 (j + 1) = insert j (Finset.Ico 3 j) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hico', Finset.sum_insert hmem', add_mul, ihj hj]
            ring
          · have hj3 : j + 1 = 3 := by omega
            rw [hj3]
            simp
      have h1 := htel (m + 1) (by omega)
      rw [hico, Finset.sum_insert hmem] at h1
      have hrm : 0 ≤ r ^ (m + 1) := pow_nonneg hr0 _
      linarith
    · have hempty : Finset.Ico 3 (m + 1) = ∅ := by
        ext x; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [hempty]
      simp
      positivity

theorem OMA.solution : type_of% @OMA.S_mo_405376.main := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    rw [Real.summable_nat_rpow]
    norm_num
  have h2lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
  refine ⟨(1 / (3 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)), ?_⟩
  intro σ hσ N M
  have hinner : ∀ p ∈ (Finset.range N).filter Nat.Prime,
      ∑ k ∈ Finset.Ico 3 M,
        ArithmeticFunction.vonMangoldt (p ^ k) /
          (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ)) ≤
        (1 / (3 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (1 : ℝ) < (p : ℝ) := by linarith
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    set r : ℝ := (p : ℝ) ^ (-(1 / 2 : ℝ)) with hr_def
    have hr0 : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
    have hr_le : r ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
    have hr1 : r < 1 := lt_of_le_of_lt hr_le h2lt
    have hterm : ∀ k ∈ Finset.Ico 3 M,
        ArithmeticFunction.vonMangoldt (p ^ k) /
          (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ)) ≤ (1 / 3 : ℝ) * r ^ k := by
      intro k hk
      have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk0 : k ≠ 0 := by omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
        ArithmeticFunction.vonMangoldt_apply_prime hprime]
      rw [Nat.cast_pow, Real.log_pow]
      have hcancel : Real.log (p : ℝ) / (((p : ℝ) ^ k) ^ σ * ((k : ℝ) * Real.log (p : ℝ))) =
          1 / (((p : ℝ) ^ k) ^ σ * (k : ℝ)) := by
        field_simp [hlogp.ne']
      rw [hcancel]
      have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hpow_eq : r ^ k = ((p : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)))⁻¹ := by
        rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          ← Real.rpow_neg hp_pos.le]
        congr 1
        ring
      have hpow_le : (p : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) ≤ ((p : ℝ) ^ k) ^ σ := by
        rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hp1.le (by nlinarith)
      rw [hpow_eq, one_div, one_div, ← mul_inv]
      have hpos_lhs : 0 < (p : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) * 3 := by positivity
      have hle_mul : (p : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) * 3 ≤ ((p : ℝ) ^ k) ^ σ * (k : ℝ) :=
        mul_le_mul hpow_le hk_ge3 (by norm_num) (by positivity)
      rw [mul_comm (3 : ℝ) _]
      exact inv_anti₀ hpos_lhs hle_mul
    calc
      ∑ k ∈ Finset.Ico 3 M,
          ArithmeticFunction.vonMangoldt (p ^ k) /
            (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ico 3 M, (1 / 3 : ℝ) * r ^ k := Finset.sum_le_sum hterm
      _ = (1 / 3 : ℝ) * ∑ k ∈ Finset.Ico 3 M, r ^ k := by rw [← Finset.mul_sum]
      _ ≤ (1 / 3 : ℝ) * (r ^ 3 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_Ico_three_le hr0 hr1 M) (by norm_num)
      _ ≤ (1 / 3 : ℝ) * (r ^ 3 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply div_le_div_of_nonneg_left (pow_nonneg hr0 3) hden_pos
          linarith
      _ = (1 / (3 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have hr3 : r ^ 3 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
            congr 1
            norm_num
          rw [hr3]
          field_simp [hden_pos.ne']
  calc
    ∑ p ∈ (Finset.range N).filter Nat.Prime,
        ∑ k ∈ Finset.Ico 3 M,
          ArithmeticFunction.vonMangoldt (p ^ k) /
            (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ))
      ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime,
          (1 / (3 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) * (p : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = (1 / (3 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) *
          ∑ p ∈ (Finset.range N).filter Nat.Prime, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (3 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))))) * ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsum.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
