import OMAReductions.R_oeis_a402173_R1
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

-- OEIS A402173, positive convergence of the four-prime singular series.
-- Credit: @gearashi
open Filter OMA.S_oeis_a402173

private theorem mod_zero_below_three {a q : ℕ} (hq : 0 < q) (ha : a < 3*q) :
    a % q = 0 ↔ a = 0 ∨ a = q ∨ a = 2*q := by
  by_cases h : a < q
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : q ≤ a)]
  by_cases h' : a-q < q
  · rw [Nat.mod_eq_of_lt h']
    omega
  rw [Nat.mod_eq_sub_mod (by omega : q ≤ a-q), Nat.mod_eq_of_lt (by omega : a-q-q < q)]
  omega

private theorem count_four {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q) : forbiddenCount q = 4 := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  obtain rfl : q = 2*t+1 := by omega
  have ht : 2 ≤ t := by omega
  let q := 2*t+1
  -- For q = 2t+1 the four roots are 0, q-2, t, and t-1.
  have qs : (Finset.range q).filter (fun r => r % q = 0 ∨ (r+2) % q = 0 ∨
        (2*r+1) % q = 0 ∨ (2*r+3) % q = 0) = {0,2*t-1,t,t-1} := by
    ext r
    dsimp [q]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    by_cases hr : r < 2*t+1
    · have h₂ : (r+2) % (2*t+1) = 0 ↔ r = 2*t-1 := by
        rw [mod_zero_below_three (by omega) (by omega : r+2 < 3*(2*t+1))]
        omega
      have h₃ : (2*r+1) % (2*t+1) = 0 ↔ r = t := by
        rw [mod_zero_below_three (by omega) (by omega : 2*r+1 < 3*(2*t+1))]
        omega
      have h₄ : (2*r+3) % (2*t+1) = 0 ↔ r = t-1 := by
        rw [mod_zero_below_three (by omega) (by omega : 2*r+3 < 3*(2*t+1))]
        omega
      simp only [hr, true_and, Nat.mod_eq_of_lt hr, h₂, h₃, h₄]
    · omega
  unfold forbiddenCount
  rw [qs]
  simp [Finset.card_insert_of_notMem, show 0 ≠ 2*t-1 by omega, show 0 ≠ t by omega,
    show 0 ≠ t-1 by omega, show 2*t-1 ≠ t by omega, show 2*t-1 ≠ t-1 by omega,
    show t ≠ t-1 by omega]

private noncomputable def factor (q : ℕ) : ℝ :=
  if q.Prime then (1 - (forbiddenCount q : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 4 else 1

private theorem factor_pos (q : ℕ) : 0 < factor q := by
  by_cases hp : q.Prime
  · by_cases hq : 5 ≤ q
    · have h : (4:ℝ) < q := by exact_mod_cast (show 4 < q by omega)
      have hpos : (0:ℝ) < q := by linarith
      simp only [factor, if_pos hp, count_four hp hq, Nat.cast_ofNat]
      exact div_pos (sub_pos.mpr ((div_lt_one hpos).mpr h))
        (pow_pos (sub_pos.mpr ((div_lt_one hpos).mpr (by linarith))) _)
    · by_cases htwo : q = 2
      · subst q
        rw [factor, if_pos Nat.prime_two, show forbiddenCount 2 = 1 by decide]
        norm_num
      · obtain ⟨t, ht⟩ := hp.odd_of_ne_two htwo
        have := hp.two_le
        obtain rfl : q = 3 := by omega
        rw [factor, if_pos Nat.prime_three, show forbiddenCount 3 = 2 by decide]
        norm_num
  · simp [factor, hp]

private theorem factor_bound {q : ℕ} (hq : 5 ≤ q) : ‖factor q - 1‖ ≤ 96 * ((q:ℝ)^2)⁻¹ := by
  by_cases hp : q.Prime
  · simp only [factor, if_pos hp, count_four hp hq, Nat.cast_ofNat, Real.norm_eq_abs]
    set x := (q : ℝ)
    have hx : 5 ≤ x := by dsimp [x]; exact_mod_cast hq
    have h0 : x ≠ 0 := by linarith
    have h1 : x-1 ≠ 0 := by linarith
    have he : 1 - (1-4/x)/(1-1/x)^4 = (6*x^2-4*x+1)/(x-1)^4 := by
      field_simp [h0,h1]
      ring
    rw [abs_sub_comm, abs_of_nonneg (show 0 ≤ 1-(1-4/x)/(1-1/x)^4 by
      rw [he]
      exact div_nonneg (by nlinarith [sq_nonneg (x-1)]) (by positivity)), he]
    calc (6*x^2-4*x+1)/(x-1)^4 ≤ (6*x^2)/(x/2)^4 := by
           apply div_le_div₀ (by positivity) (by linarith) (by positivity)
           gcongr
           linarith
         _ = 96 * (x^2)⁻¹ := by field_simp; ring
  · simp only [factor, if_neg hp, sub_self, norm_zero]
    positivity

theorem OMA.solution : OMA.R_oeis_a402173_R1.H1 := by
  -- The local deviations are summable by comparison with the p-series of exponent two.
  have hseries : Summable (fun q : ℕ => factor q - 1) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
    apply (h.mul_left 96).of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop 5] with q hq using factor_bound hq
  have hlog : Summable (fun q => Real.log (factor q)) := by
    exact (Real.summable_log_one_add_of_summable hseries).congr fun q => by
      congr 1
      ring
  refine ⟨Real.exp (∑' q, Real.log (factor q)), Real.exp_pos _, ?_⟩
  have h := (Real.hasProd_of_hasSum_log factor_pos hlog.hasSum).tendsto_prod_nat
  change Tendsto (fun n => partialConstant n) atTop _
  simpa only [partialConstant, Finset.prod_filter, factor, Function.comp_def] using
    h.comp (tendsto_add_atTop_nat 1)
