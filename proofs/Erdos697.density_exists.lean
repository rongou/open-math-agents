import FormalConjectures.ErdosProblems.«697»

/-!
Count the complete periods and bound the contribution of the final partial period.
The periodicity argument follows @VinnyMo's proof in PR #752.
-/

open Filter Set Nat
open scoped Topology

theorem OMA.solution : type_of% @Erdos697.density_exists := by
  classical
  intro m α
  let B := Real.exp ((m : ℝ) ^ α)
  let period := (⌈B⌉₊).factorial
  let p (n : ℕ) := ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 B ∧ d ∣ n
  let count := Nat.count p
  have hp (n) : p (n + period) ↔ p n := exists_congr fun d => and_congr_right fun _ =>
    and_congr_right fun hd => (Nat.dvd_add_iff_left (Nat.dvd_factorial
      (by exact_mod_cast zero_lt_one.trans hd.1) (Nat.lt_ceil.mpr hd.2).le)).symm
  have step n : count (n + period) = count n + count period := by
    simp [count, count_add', hp]
  have decompose (n) : count n = n / period * count period + count (n % period) := by
    conv_lhs => rw [← Nat.div_add_mod n period, mul_comm]
    generalize n / period = q, n % period = r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, add_right_comm, step, ih, Nat.succ_mul]; ac_rfl
  have full := (tendsto_nat_floor_mul_div_atTop (a := (period : ℝ)⁻¹) (by positivity)).comp
    tendsto_natCast_atTop_atTop
  simp only [Function.comp_def, ← div_eq_inv_mul, floor_div_eq_div] at full
  have rest := squeeze_zero (f := fun n => (count (n % period) : ℝ) / n)
    (fun _ => by positivity) (fun n => by gcongr; exact Nat.count_le p)
    (tendsto_mod_div_atTop_nhds_zero_nat (factorial_pos _))
  have card (n) : ({k | p k} ∩ Iio n).ncard = count n := by
    unfold count
    rw [count_eq_card_filter_range, ← ncard_coe_finset]
    congr
    ext k
    simp [and_comm]
  have lim := (full.mul_const (count period : ℝ)).add rest
  rw [add_zero] at lim
  refine ⟨_, lim.congr fun n => ?_⟩
  simp only [partialDensity, inter_univ, univ_inter, ncard_Iio_nat]
  rw [card n, decompose n]
  push_cast
  ring
