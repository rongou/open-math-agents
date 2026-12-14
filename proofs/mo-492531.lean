import OMAStatements.S_mo_492531
open Finset
open Nat
open Polynomial

open OMA.S_mo_492531

private lemma two_pow_mul_fact_le_two_mul_fact :
    ∀ n : ℕ, 2 ^ n * n.factorial ≤ (2 * n).factorial
  | 0 => by norm_num
  | n + 1 => by
    have ih := two_pow_mul_fact_le_two_mul_fact n
    have h1 : 2 * (n + 1) ≤ (2 * n + 2) * (2 * n + 1) := by nlinarith
    calc
      2 ^ (n + 1) * (n + 1).factorial
          = 2 * (n + 1) * (2 ^ n * n.factorial) := by
              rw [pow_succ, factorial_succ]; ring
      _ ≤ (2 * n + 2) * (2 * n + 1) * (2 * n).factorial :=
          Nat.mul_le_mul h1 ih
      _ = (2 * (n + 1)).factorial := by
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, factorial_succ, factorial_succ]
          ring

private lemma cosh_le_exp_half_sq (y : ℝ) : Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
  have h1 := Real.hasSum_cosh y
  have h2 : HasSum (fun n : ℕ => (y ^ 2 / 2) ^ n / (n.factorial : ℝ)) (Real.exp (y ^ 2 / 2)) := by
    have hexp := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (y ^ 2 / 2)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    refine hexp.congr_fun fun n => ?_
    rw [NormedSpace.expSeries_apply_eq]
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine hasSum_le (fun n => ?_) h1 h2
  have hpow :
      (y ^ 2 / 2) ^ n / (n.factorial : ℝ) = y ^ (2 * n) / ((2 ^ n * n.factorial : ℕ) : ℝ) := by
    push_cast
    rw [div_pow, pow_mul]
    ring
  rw [hpow]
  have hden : (0 : ℝ) < ((2 ^ n * n.factorial : ℕ) : ℝ) :=
    cast_pos.mpr (mul_pos (pow_pos (by decide) n) (factorial_pos n))
  have hy2 : 0 ≤ y ^ (2 * n) := by rw [pow_mul]; positivity
  refine div_le_div_of_nonneg_left hy2 hden ?_
  exact_mod_cast two_pow_mul_fact_le_two_mul_fact n

private lemma mgf_uniform_le (p : ℕ) (hp : 1 ≤ p) (t : ℝ) :
    (∑ j ∈ range p, Real.exp (-t * (j : ℝ))) / (p : ℝ) ≤
      Real.exp (-t * ((p : ℝ) - 1) / 2 + t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hp_pos]
  set μ : ℝ := ((p : ℝ) - 1) / 2
  have hsymm : ∑ j ∈ range p, Real.exp (-t * (j : ℝ)) =
      ∑ j ∈ range p, Real.exp (-t * ((p - 1 - j : ℕ) : ℝ)) := by
    refine sum_bij (fun j _ => p - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [mem_range] at hj₁ hj₂
      omega
    · intro j hj
      rw [mem_range] at hj
      exact ⟨p - 1 - j, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [mem_range] at hj
      congr 2
      rw [Nat.sub_sub_self (by omega)]
  have hcosh_sum :
      ∑ j ∈ range p, Real.exp (-t * (j : ℝ)) =
        Real.exp (-t * μ) * ∑ j ∈ range p, Real.cosh (t * (μ - (j : ℝ))) := by
    have havg :
        2 * ∑ j ∈ range p, Real.exp (-t * (j : ℝ)) =
          ∑ j ∈ range p,
            (Real.exp (-t * (j : ℝ)) + Real.exp (-t * ((p - 1 - j : ℕ) : ℝ))) := by
      rw [sum_add_distrib, ← hsymm, two_mul]
    have hterm : ∀ j ∈ range p,
        Real.exp (-t * (j : ℝ)) + Real.exp (-t * ((p - 1 - j : ℕ) : ℝ)) =
          2 * (Real.exp (-t * μ) * Real.cosh (t * (μ - (j : ℝ)))) := by
      intro j hj
      rw [mem_range] at hj
      have hj_le : j ≤ p - 1 := by omega
      have hcast : ((p - 1 - j : ℕ) : ℝ) = (p : ℝ) - 1 - (j : ℝ) := by
        rw [cast_sub hj_le, cast_sub hp, cast_one]
      rw [hcast, Real.cosh_eq]
      have ha : -t * (j : ℝ) = -t * μ + t * (μ - (j : ℝ)) := by simp only [μ]; ring
      have hb : -t * ((p : ℝ) - 1 - (j : ℝ)) = -t * μ + -(t * (μ - (j : ℝ))) := by
        simp only [μ]; ring
      rw [ha, hb, Real.exp_add, Real.exp_add]
      ring
    have h2 :
        2 * ∑ j ∈ range p, Real.exp (-t * (j : ℝ)) =
          2 * (Real.exp (-t * μ) * ∑ j ∈ range p, Real.cosh (t * (μ - (j : ℝ)))) := by
      rw [havg, sum_congr rfl hterm, ← mul_sum, ← mul_sum]
    linarith
  rw [hcosh_sum, show -t * ((p : ℝ) - 1) / 2 + t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8 =
      -t * μ + t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8 by simp only [μ]; ring, Real.exp_add]
  calc
    Real.exp (-t * μ) * ∑ j ∈ range p, Real.cosh (t * (μ - (j : ℝ)))
        ≤ Real.exp (-t * μ) * ((p : ℝ) * Real.exp (t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8)) := by
          gcongr
          calc
            ∑ j ∈ range p, Real.cosh (t * (μ - (j : ℝ)))
                ≤ ∑ _j ∈ range p, Real.exp (t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8) := by
                  refine sum_le_sum fun j hj => ?_
                  rw [mem_range] at hj
                  refine (cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
                  have hj0 : (0 : ℝ) ≤ (j : ℝ) := cast_nonneg j
                  have hj1 : (j : ℝ) ≤ (p : ℝ) - 1 := by
                    have hle : j ≤ p - 1 := by omega
                    have hle' := (cast_le (α := ℝ)).mpr hle
                    rwa [cast_sub hp, cast_one] at hle'
                  have hsq : (μ - (j : ℝ)) ^ 2 ≤ (((p : ℝ) - 1) / 2) ^ 2 := by
                    rw [sq_le_sq]
                    have hpos : 0 ≤ ((p : ℝ) - 1) / 2 := by linarith
                    rw [abs_of_nonneg hpos, abs_le]
                    constructor <;> simp only [μ] <;> linarith
                  nlinarith [sq_nonneg t]
            _ = (p : ℝ) * Real.exp (t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8) := by
                  simp [sum_const, nsmul_eq_mul]
    _ = Real.exp (-t * μ) * Real.exp (t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8) * (p : ℝ) := by ring

private lemma chernoff_poly_bound (a p b : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∑ i ∈ range (b + 1), (polyCoeff a p i : ℝ) ≤
      x ^ (-(b : ℤ)) * (∑ j ∈ range p, x ^ j) ^ a := by
  set Q : Polynomial ℕ := (∑ j ∈ range p, (X : Polynomial ℕ) ^ j) ^ a
  have hQ_eval : (aeval x Q : ℝ) = (∑ j ∈ range p, x ^ j) ^ a := by
    simp [Q]
  have hQ_sum :
      (aeval x Q : ℝ) =
        ∑ i ∈ range (max (b + 1) (Q.natDegree + 1)), (polyCoeff a p i : ℝ) * x ^ i := by
    rw [aeval_def, eval₂_eq_sum_range' (algebraMap ℕ ℝ)
      (lt_of_lt_of_le (lt_succ_self Q.natDegree) (le_max_right (b + 1) _))]
    refine sum_congr rfl fun i _ => ?_
    simp [polyCoeff, Q]
  have hxb_pos : 0 < x ^ b := pow_pos hx0 b
  rw [← hQ_eval, hQ_sum, zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ hxb_pos,
    sum_mul]
  calc
    ∑ i ∈ range (b + 1), (polyCoeff a p i : ℝ) * x ^ b
        ≤ ∑ i ∈ range (b + 1), (polyCoeff a p i : ℝ) * x ^ i := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 (by omega))
            (cast_nonneg _)
    _ ≤ ∑ i ∈ range (max (b + 1) (Q.natDegree + 1)), (polyCoeff a p i : ℝ) * x ^ i := by
          refine sum_le_sum_of_subset_of_nonneg
            (range_mono (le_max_left _ _)) fun i _ _ => by positivity

theorem OMA.solution : type_of% @OMA.S_mo_492531.main := by
  intro a p ha hp
  refine ⟨fun b x hx0 hx1 => chernoff_poly_bound a p b x hx0 hx1, fun b hb => ?_⟩
  set δ : ℝ := (a : ℝ) * ((p : ℝ) - 1) / 2 - (b : ℝ)
  have hδ : 0 ≤ δ := by simp only [δ]; linarith
  have hp1 : 1 ≤ p := by omega
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  set t : ℝ := 4 * δ / ((a : ℝ) * ((p : ℝ) - 1) ^ 2)
  have ht : 0 ≤ t := by positivity
  set x : ℝ := Real.exp (-t)
  have hx0 : 0 < x := Real.exp_pos (-t)
  have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hch := chernoff_poly_bound a p b x hx0 hx1
  have hmgf := mgf_uniform_le p hp1 t
  have hsum_nonneg : 0 ≤ ∑ j ∈ range p, x ^ j := by positivity
  have hsum_eq : ∑ j ∈ range p, x ^ j = ∑ j ∈ range p, Real.exp (-t * (j : ℝ)) := by
    refine sum_congr rfl fun j _ => ?_
    simp [x, ← Real.exp_nat_mul, mul_comm]
  have hsum_le :
      ∑ j ∈ range p, x ^ j ≤
        (p : ℝ) * Real.exp (-t * ((p : ℝ) - 1) / 2 + t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8) := by
    rw [hsum_eq]
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
    rwa [div_le_iff₀ hp_pos, mul_comm] at hmgf
  have hpow_le :
      (∑ j ∈ range p, x ^ j) ^ a ≤
        ((p : ℝ) * Real.exp (-t * ((p : ℝ) - 1) / 2 + t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8)) ^ a :=
    pow_le_pow_left₀ hsum_nonneg hsum_le a
  refine hch.trans ?_
  calc
    x ^ (-(b : ℤ)) * (∑ j ∈ range p, x ^ j) ^ a
        ≤ Real.exp (t * (b : ℝ)) *
            ((p : ℝ) * Real.exp (-t * ((p : ℝ) - 1) / 2 + t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8)) ^ a := by
          gcongr
          rw [show x ^ (-(b : ℤ)) = Real.exp (t * (b : ℝ)) by
            simp [x, zpow_neg, zpow_natCast, ← Real.exp_nat_mul, Real.exp_neg, mul_comm]]
    _ = (p : ℝ) ^ a *
          Real.exp (t * (b : ℝ) + (a : ℝ) * (-t * ((p : ℝ) - 1) / 2 + t ^ 2 * ((p : ℝ) - 1) ^ 2 / 8)) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    _ = (p : ℝ) ^ a *
          Real.exp (-2 * δ ^ 2 / ((a : ℝ) * ((p : ℝ) - 1) ^ 2)) := by
          congr 2
          simp only [t, δ]
          field_simp
          ring
