import OMAStatements.S_oeis_a205493
import Mathlib

namespace OMA.R_oeis_a205493_R1

open OMA.S_oeis_a205493

open Matrix Filter Topology
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- The padded walk matrix for weak alternating words over an alphabet of size `m`.
Complementing the ranks at the valley positions makes each step a sum inequality. -/
private def transfer (m : ℕ) : Mat :=
  fun i j => if 4-m ≤ i.val ∧ 4-m ≤ j.val ∧ 7-m ≤ i.val+j.val then 1 else 0

private def w : ℝ := 2 * Real.cos (Real.pi / 9)
private def growth : ℝ := w + 1

private lemma triple_angle : w ^ 3 - 3*w = 1 := by
  have ht := Real.cos_three_mul (Real.pi / 9)
  rw [show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three] at ht
  unfold w
  linarith

private lemma growth_gt : (5 : ℝ)/2 < growth := by
  unfold growth w
  have hc := Real.strictAntiOn_cos
    (show Real.pi / 9 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 6 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
    (show Real.pi / 9 < Real.pi / 6 by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at hc
  have hs := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  nlinarith [Real.sqrt_nonneg (3 : ℝ), sq_nonneg (Real.sqrt 3 - 3/2)]

private lemma growth_poly : growth^3 - 3*growth^2 + 1 = 0 := by
  unfold growth
  linear_combination triple_angle

private def growthVector : Fin 4 → ℝ := ![growth^2, 2*growth^2-1, growth^3-growth, growth^3]

private lemma growthVector_pos (i : Fin 4) : 0 < growthVector i := by
  have h := growth_gt
  have h' : 1 < growth := by linarith
  fin_cases i <;> simp [growthVector] <;> nlinarith [sq_nonneg growth, mul_pos (sub_pos.mpr h') (sq_pos_of_pos (by linarith : 0 < growth))]

private lemma transfer_growthVector (i : Fin 4) : (∑ j, transfer 4 i j * growthVector j) = growth * growthVector i := by
  have h0 : growthVector 0 = growth^2 := rfl
  have h1 : growthVector 1 = 2*growth^2-1 := rfl
  have h2 : growthVector 2 = growth^3-growth := rfl
  have h3 : growthVector 3 = growth^3 := rfl
  fin_cases i <;>
    norm_num [transfer, Fin.sum_univ_four, h0, h1, h2, h3]
  · ring
  · change _ = growth * (2*growth^2-1); ring
  · change _ = growth * (growth^3-growth); linear_combination -(growth+1) * growth_poly
  · change _ = growth * growth^3; linear_combination -(growth+1) * growth_poly

private def vectorSq : ℝ := ∑ i, growthVector i ^ 2

private lemma vectorSq_pos : 0 < vectorSq :=
  Finset.sum_pos (fun i _ => sq_pos_of_pos (growthVector_pos i)) Finset.univ_nonempty

private def projection : Mat := Matrix.of fun i j => growthVector i * growthVector j / vectorSq

private lemma P_mul_P : projection*projection = projection := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 4, (growthVector i * growthVector k / vectorSq) * (growthVector k * growthVector j / vectorSq)) = growthVector i * growthVector j / vectorSq
  calc
    _ = ∑ k : Fin 4, (growthVector i * growthVector j / vectorSq ^ 2) * growthVector k ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← Finset.mul_sum]; change growthVector i * growthVector j / vectorSq ^ 2 * vectorSq = _; field_simp [vectorSq_pos.ne']

private lemma M_mul_P : transfer 4 * projection = growth • projection := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin 4, transfer 4 i k * (growthVector k * growthVector j / vectorSq)) = growth * (growthVector i * growthVector j / vectorSq)
  calc
    _ = ∑ k : Fin 4, (transfer 4 i k * growthVector k) * (growthVector j / vectorSq) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← Finset.sum_mul, transfer_growthVector]; ring

private lemma P_mul_M : projection * transfer 4 = growth • projection := by
  have hs : (transfer 4)ᵀ = transfer 4 := by ext i j; simp [transfer, Matrix.transpose_apply, Nat.add_comm]
  have hp : projectionᵀ = projection := by ext i j; simp [projection, Matrix.transpose_apply, mul_comm]
  have h := congrArg Matrix.transpose M_mul_P
  simpa [Matrix.transpose_mul, hs, hp] using h

private def remainder : Mat := growth⁻¹ • transfer 4 - projection

private lemma B_mul_P : remainder * projection = 0 := by
  rw [remainder, sub_mul, smul_mul_assoc, M_mul_P, smul_smul, inv_mul_cancel₀ (by linarith [growth_gt]),
    one_smul, P_mul_P, sub_self]

private lemma P_mul_B : projection * remainder = 0 := by
  rw [remainder, mul_sub, mul_smul_comm, P_mul_M, smul_smul, inv_mul_cancel₀ (by linarith [growth_gt]),
    one_smul, P_mul_P, sub_self]

private lemma normalized_transfer_pow (n : ℕ) : (growth⁻¹ • transfer 4)^(n+1) = projection + remainder^(n+1) := by
  have h : growth⁻¹ • transfer 4 = projection+remainder := by simp [remainder]
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ (growth⁻¹ • transfer 4), ih, h, add_mul, mul_add, mul_add, P_mul_P, P_mul_B, pow_succ remainder (n := n), mul_assoc,
      B_mul_P, mul_zero, add_zero, zero_add, pow_succ remainder, pow_succ remainder n]

private lemma frob_sq (A : Mat) : ‖A‖^2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp
  · positivity

private lemma sum_M_sq : (∑ i : Fin 4, ∑ j : Fin 4, transfer 4 i j ^ 2) = 10 := by
  simp only [Fin.sum_univ_four]
  norm_num [transfer]

private lemma remainder_norm_sq : ‖remainder‖^2 = 10/growth^2 - 1 := by
  rw [frob_sq]
  have hcross (i : Fin 4) :
      (∑ j : Fin 4, (transfer 4 i j * growthVector j) * (growthVector i / (growth * vectorSq))) = growthVector i ^ 2 / vectorSq := by
    rw [← Finset.sum_mul, transfer_growthVector]
    field_simp [vectorSq_pos.ne', (show growth ≠ 0 by linarith [growth_gt])]
  have hsum (i : Fin 4) :
      (∑ j : Fin 4, (growthVector i^2 / vectorSq^2) * growthVector j^2) = growthVector i^2 / vectorSq := by
    rw [← Finset.mul_sum]
    change growthVector i^2 / vectorSq^2 * vectorSq = _
    field_simp [vectorSq_pos.ne']
  have hexp (i j : Fin 4) :
      remainder i j ^ 2 = growth⁻¹^2 * (transfer 4 i j)^2 -
          2 * ((transfer 4 i j * growthVector j) * (growthVector i / (growth * vectorSq))) + (growthVector i^2 / vectorSq^2)*growthVector j^2 := by
    change (growth⁻¹ * transfer 4 i j - growthVector i * growthVector j / vectorSq)^2 = _
    ring
  have row (i : Fin 4) : (∑ j, remainder i j ^ 2) =
      growth⁻¹^2 * (∑ j, transfer 4 i j ^ 2) - 2 * (growthVector i ^ 2 / vectorSq) + growthVector i ^ 2 / vectorSq := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hcross, hsum]
  simp_rw [row, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_M_sq, ← Finset.sum_div]
  change growth⁻¹^2 * 10 - 2 * (vectorSq / vectorSq) + vectorSq / vectorSq = _
  rw [div_self vectorSq_pos.ne']
  ring

private lemma remainder_norm : ‖remainder‖ < 1 := by
  have hp : 0 < growth^2 := sq_pos_of_pos (by linarith [growth_gt] : 0 < growth)
  have h : 10 / growth^2 < 2 := (div_lt_iff₀ hp).2 (by nlinarith [growth_gt, sq_nonneg (growth-5/2)])
  nlinarith [remainder_norm_sq, norm_nonneg remainder, mul_nonneg (norm_nonneg remainder) (norm_nonneg remainder)]

/-- Sum of the entries, or the sum of walk counts over all endpoints. -/
private def mass (A : Mat) : ℝ := ∑ i, ∑ j, A i j

private lemma mass_cont : Continuous mass := by
  unfold mass
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => continuous_apply_apply i j))

private lemma mass_pos : 0 < mass projection := by
  exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ =>
    div_pos (mul_pos (growthVector_pos i) (growthVector_pos j)) vectorSq_pos) Finset.univ_nonempty) Finset.univ_nonempty

private lemma normalized (m k : ℕ) (q : ℝ) : mass ((q⁻¹ • transfer m)^k) = mass (transfer m ^ k) / q^k := by
  rw [smul_pow]
  simp [mass, ← Finset.mul_sum, inv_pow, div_eq_mul_inv, mul_comm]

private lemma main_mass : Tendsto (fun n : ℕ => mass (transfer 4 ^ (n+4)) / growth^(n+4)) atTop (𝓝 (mass projection)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one remainder_norm).comp (tendsto_add_atTop_nat 4)
  have h' : Tendsto (fun n : ℕ => projection + remainder^(n+4)) atTop (𝓝 projection) := by
    simpa using (tendsto_const_nhds (x := projection)).add h
  convert (mass_cont.tendsto projection).comp h' using 1
  ext n
  rw [← normalized]
  change mass ((growth⁻¹ • transfer 4)^(n+3+1)) = mass (projection+remainder^(n+3+1))
  rw [normalized_transfer_pow]

private lemma small_norm (m : ℕ) (hm : m ≤ 3) :
    ‖((5/2 : ℝ)⁻¹ • transfer m)‖ < 1 := by
  have hs : ‖((5/2 : ℝ)⁻¹ • transfer m)‖ ^ 2 ≤ 24/25 := by
    rw [frob_sq]
    interval_cases m <;> simp only [Fin.sum_univ_four] <;> norm_num [transfer, Pi.smul_apply]
  nlinarith [norm_nonneg (((5/2 : ℝ)⁻¹ • transfer m) : Mat)]

private lemma choose_small (j : ℕ) :
    Tendsto (fun n : ℕ => ((n+6).choose j : ℝ) * ((5/2 : ℝ)/growth)^(n+4)) atTop (𝓝 0) := by
  have hL : 0 < growth := by linarith [growth_gt]
  let r := (5/2 : ℝ)/growth
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr' : |r| < 1 := by
    rw [abs_of_nonneg hr, show r = (5/2 : ℝ)/growth from rfl, div_lt_iff₀ hL, one_mul]
    exact growth_gt
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one j hr').comp (tendsto_add_atTop_nat 4)
  change Tendsto (fun n : ℕ => ((n+4 : ℕ) : ℝ)^j * r^(n+4)) atTop (𝓝 0) at h
  have h' : Tendsto (fun n : ℕ => 2^j * (((n+4 : ℕ) : ℝ)^j * r^(n+4))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ)^j)).mul h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)) (fun n => ?_)
  rw [← mul_assoc, ← mul_pow]
  gcongr
  calc
    ((n+6).choose j : ℝ) ≤ ((n+6 : ℕ) : ℝ)^j := by exact_mod_cast Nat.choose_le_pow (n+6) j
    _ ≤ (2 * ((n+4 : ℕ) : ℝ))^j := by gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma lower_mass (m j : ℕ) (hm : m ≤ 3) :
    Tendsto (fun n : ℕ => ((n+6).choose j : ℝ) * mass (transfer m ^ (n+4)) / growth^(n+4)) atTop (𝓝 0) := by
  have hmat := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small_norm m hm)).comp
     (tendsto_add_atTop_nat 4)
  have hm' : Tendsto (fun n : ℕ => mass (((5/2 : ℝ)⁻¹ • transfer m)^(n+4))) atTop (𝓝 0) := by
    have h := (mass_cont.tendsto 0).comp hmat
    have hz : mass 0 = 0 := by simp [mass]
    rw [hz] at h
    exact h
  have h := (choose_small j).mul hm'
  rw [zero_mul] at h
  convert h using 1
  ext n
  rw [normalized, div_pow]
  have hL : growth ≠ 0 := by linarith [growth_gt]
  field_simp [hL]

/-- The coefficient formula for the third big-return row, expressed as four walk counts.
In Petersen–Zhuang (arXiv:2403.07181), Equation (1) and Theorem 3.2 identify
the big-return polynomial via the order polynomial of the zig-zag poset.
The four terms here come from taking its third coefficient. -/
private def CountIdentity (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (a n : ℝ) =
    mass (transfer 4 ^ (n+4)) - ((n+6).choose 1 : ℝ) * mass (transfer 3 ^ (n+4)) +
      ((n+6).choose 2 : ℝ) * mass (transfer 2 ^ (n+4)) -
      ((n+6).choose 3 : ℝ) * mass (transfer 1 ^ (n+4))

private lemma limit_of_identity {a : ℕ → ℕ} (h : CountIdentity a) :
    Tendsto (fun n : ℕ => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 (w^3-2*w)) := by
  let b : ℕ → ℝ := fun n => (a n : ℝ) / growth^(n+4)
  have hb : Tendsto b atTop (𝓝 (mass projection)) := by
    have ht := ((main_mass.sub (lower_mass 3 1 (by decide))).add
      (lower_mass 2 2 (by decide))).sub (lower_mass 1 3 (by decide))
    rw [sub_zero, add_zero, sub_zero] at ht
    convert ht using 1
    ext n
    simp only [b, h n, sub_div, add_div]
  have hshift : Tendsto (fun n => b (n+1)) atTop (𝓝 (mass projection)) :=
    hb.comp (tendsto_add_atTop_nat 1)
  have hr := (tendsto_const_nhds (x := growth)).mul (hshift.div hb mass_pos.ne')
  rw [div_self mass_pos.ne', mul_one] at hr
  have he : growth = w^3-2*w := by unfold growth; linarith [triple_angle]
  rw [he] at hr
  apply hr.congr'
  filter_upwards [hb.eventually_ne mass_pos.ne'] with n hn
  rw [← he]
  change growth * (((a (n + 1) : ℝ) / growth^((n+1)+4)) / ((a n : ℝ) / growth^(n+4))) = _
  have hL : growth ≠ 0 := by linarith [growth_gt]
  have ha : (a n : ℝ) ≠ 0 := by
    intro hz
    apply hn
    simp [b, hz]
  rw [show n+1+4 = (n+4)+1 by omega, pow_succ]
  field_simp [hL, ha]


/-- The order polynomial of the zig-zag poset at `m`, with its alternating weak
inequalities written for zero-based ranks. -/
private def weakCount (n m : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin n → Fin m =>
    ∀ i j : Fin n, j.val = i.val + 1 →
      (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)).card

/-- Complementing each valley rank turns the order-preserving maps into walks
in the padded anti-triangular transfer matrix. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ m → m ≤ 4 →
    (weakCount (n+5) m : ℝ) = mass (transfer m ^ (n+4))

/-- The third coefficient in the big-return polynomial, obtained from
Petersen–Zhuang's order-polynomial identity. -/
def H2 : Prop :=
  ∀ n : ℕ, (a n : ℝ) =
    (weakCount (n+5) 4 : ℝ) - ((n+6).choose 1 : ℝ) * weakCount (n+5) 3 +
      ((n+6).choose 2 : ℝ) * weakCount (n+5) 2 -
      ((n+6).choose 3 : ℝ) * weakCount (n+5) 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205493.main := by
  intro hwalk hcount
  apply limit_of_identity
  intro n
  rw [hcount n, hwalk n 4 (by decide) (by decide), hwalk n 3 (by decide) (by decide),
    hwalk n 2 (by decide) (by decide), hwalk n 1 (by decide) (by decide)]

end

end OMA.R_oeis_a205493_R1
