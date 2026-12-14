import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1

open Filter
open scoped BigOperators Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1_H1_R1

/-- Distribution of log-weighted primes with squarefree `2*q-1` and a prescribed divisor.
The main coefficient comes from Möbius inversion on the square divisors of `2*q-1`. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ d ∈ Finset.Icc 1 (⌊Real.log (N : ℝ) ^ 2⌋₊),
    |(∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
        (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
        if d ∣ 2 * q - 1 then Real.log q else 0) -
      (N : ℝ) / 2 * (if Odd d then
        ∑' r : ℕ, if Odd r then
          (ArithmeticFunction.moebius r : ℝ) / ((d.lcm (r ^ 2)).totient : ℝ)
        else 0
      else 0)| ≤
        (N : ℝ) / (10000 * ((⌊Real.log (N : ℝ) ^ 2⌋₊ : ℕ) + 1 : ℝ) ^ 2)

/-- A bound for the arithmetic main term alone. Its expected limit is twice the twin
prime constant, about 1.3203. -/
def H2 : Prop :=
  ∀ᶠ D : ℕ in atTop,
    (∑ d ∈ Finset.Icc 1 D,
      (-(ArithmeticFunction.moebius d : ℝ) * Real.log d) *
        (if Odd d then
          ∑' r : ℕ, if Odd r then
            (ArithmeticFunction.moebius r : ℝ) / ((d.lcm (r ^ 2)).totient : ℝ)
          else 0
        else 0)) ≤ (1333 : ℝ) / 1000

lemma sum_divisors_reindexed (m D : ℕ) (hm : m ≠ 0) (f : ℕ → ℝ) :
    (∑ d ∈ m.divisors.filter (fun d => d ≤ D), f d) =
      ∑ d ∈ Finset.Icc 1 D, if d ∣ m then f d else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, hD⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm), hD⟩, hd⟩
  · rintro ⟨⟨_, hD⟩, hd⟩
    exact ⟨⟨hd, hm⟩, hD⟩

private lemma swap_short_sum (N : ℕ) :
    (∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
      (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
      Real.log q * ∑ d ∈ (2 * q - 1).divisors.filter
        (fun d : ℕ => (d : ℝ) ≤ Real.log N ^ 2),
        (-(ArithmeticFunction.moebius d : ℝ)) * Real.log d) =
    ∑ d ∈ Finset.Icc 1 (⌊Real.log (N : ℝ) ^ 2⌋₊),
      (-(ArithmeticFunction.moebius d : ℝ) * Real.log d) *
        ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
          (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
          if d ∣ 2 * q - 1 then Real.log q else 0 := by
  set D := ⌊Real.log (N : ℝ) ^ 2⌋₊
  set S := ((Finset.Icc 1 N).filter Nat.Prime).filter
    (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1))
  set w : ℕ → ℝ := fun d => -(ArithmeticFunction.moebius d : ℝ) * Real.log d
  calc
    _ = ∑ q ∈ S, ∑ d ∈ Finset.Icc 1 D,
          w d * (if d ∣ 2 * q - 1 then Real.log q else 0) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hprime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hq2 := hprime.two_le
      have hm : 2 * q - 1 ≠ 0 := by omega
      have hd0 {d : ℕ} (hd : d ∈ (2 * q - 1).divisors) : d ≠ 0 :=
        Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm))
      have hcut : (2 * q - 1).divisors.filter (fun d : ℕ => (d : ℝ) ≤ Real.log N ^ 2) =
          (2 * q - 1).divisors.filter (fun d => d ≤ D) := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hd, hlog⟩
          exact ⟨hd, (Nat.le_floor_iff' (hd0 hd)).2 hlog⟩
        · rintro ⟨hd, hlog⟩
          exact ⟨hd, (Nat.le_floor_iff' (hd0 hd)).1 hlog⟩
      rw [hcut, sum_divisors_reindexed _ _ hm w, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      split <;> simp_all [mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      rfl

private lemma weight_abs_le (d : ℕ) (hd : 1 ≤ d) :
    |-(ArithmeticFunction.moebius d : ℝ) * Real.log d| ≤ (d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  rw [abs_mul, abs_neg, abs_of_nonneg (Real.log_nonneg hd')]
  calc
    _ ≤ 1 * Real.log d := mul_le_mul_of_nonneg_right hmu (Real.log_nonneg hd')
    _ ≤ (d : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d by linarith)
      linarith

private lemma sum_error_bound (D : ℕ) (E : ℝ)
    (w a b : ℕ → ℝ) (hw : ∀ d ∈ Finset.Icc 1 D, |w d| ≤ (D : ℝ))
    (h : ∀ d ∈ Finset.Icc 1 D, |a d - b d| ≤ E) :
    (∑ d ∈ Finset.Icc 1 D, w d * a d) ≤
      (∑ d ∈ Finset.Icc 1 D, w d * b d) + (D : ℝ) ^ 2 * E := by
  have hdiff : (∑ d ∈ Finset.Icc 1 D, w d * (a d - b d)) ≤ (D : ℝ) ^ 2 * E := by
    calc
      _ ≤ ∑ d ∈ Finset.Icc 1 D, (D : ℝ) * E := by
        apply Finset.sum_le_sum
        intro d hd
        calc
          _ ≤ |w d * (a d - b d)| := le_abs_self _
          _ = |w d| * |a d - b d| := abs_mul _ _
          _ ≤ (D : ℝ) * E := mul_le_mul (hw d hd) (h d hd) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp [Nat.card_Icc, pow_two, mul_assoc]
  simp_rw [mul_sub] at hdiff
  rw [Finset.sum_sub_distrib] at hdiff
  linarith only [hdiff]

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro hdist hmain
  unfold H1 at hdist
  unfold H2 at hmain
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1.H1
  have hcut : Tendsto (fun N : ℕ => ⌊Real.log (N : ℝ) ^ 2⌋₊) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    by_cases hk : k = 0
    · simp [hk]
    have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [tendsto_atTop.1 hlog ((k : ℝ) + 1)] with N hN
    change (k : ℝ) + 1 ≤ Real.log (N : ℝ) at hN
    apply (Nat.le_floor_iff' hk).2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hl : 1 ≤ Real.log (N : ℝ) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ Real.log (N : ℝ) by linarith)]
  filter_upwards [hdist, hcut.eventually hmain] with N hdistN hmainN
  rw [swap_short_sum]
  set D := ⌊Real.log (N : ℝ) ^ 2⌋₊
  set a : ℕ → ℝ := fun d =>
    ∑ q ∈ ((Finset.Icc 1 N).filter Nat.Prime).filter
      (fun q => N ≤ 2 * q - 1 ∧ Squarefree (2 * q - 1)),
      if d ∣ 2 * q - 1 then Real.log q else 0
  set c : ℕ → ℝ := fun d => if Odd d then
    ∑' r : ℕ, if Odd r then
      (ArithmeticFunction.moebius r : ℝ) / ((d.lcm (r ^ 2)).totient : ℝ)
    else 0
  else 0
  set w : ℕ → ℝ := fun d => -(ArithmeticFunction.moebius d : ℝ) * Real.log d
  set E : ℝ := (N : ℝ) / (10000 * ((D : ℝ) + 1) ^ 2)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have he := sum_error_bound D E w a (fun d => (N : ℝ) / 2 * c d)
    (fun d hd => (weight_abs_le d (Finset.mem_Icc.mp hd).1).trans
      (by exact_mod_cast (Finset.mem_Icc.mp hd).2)) hdistN
  have hmain' : (∑ d ∈ Finset.Icc 1 D, w d * ((N : ℝ) / 2 * c d)) ≤
      (N : ℝ) / 2 * (1333 / 1000) := by
    have hf : (∑ d ∈ Finset.Icc 1 D, w d * ((N : ℝ) / 2 * c d)) =
        (N : ℝ) / 2 * ∑ d ∈ Finset.Icc 1 D, w d * c d := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hf]
    exact mul_le_mul_of_nonneg_left hmainN (by positivity)
  have herr : (D : ℝ) ^ 2 * E ≤ (N : ℝ) / 10000 := by
    dsimp [E]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 10000 * ((D : ℝ) + 1) ^ 2)]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    calc
      _ ≤ ((D : ℝ) + 1) ^ 2 * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith [hD]) hN0
      _ = _ := by ring
  linarith only [he, hmain', herr, hN0]

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1_H1_R1
