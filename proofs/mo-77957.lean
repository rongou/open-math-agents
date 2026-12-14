import OMAStatements.S_mo_77957

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Counterexample77957

/-! ### Part 1: Piecewise linear base ramp `psi` -/

noncomputable def psi (y : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (Int.floor y : ℝ) + max 0 (y - (Int.floor y : ℝ) - 1 / 4)

lemma q18 (y : ℝ) (m : ℤ) :
    psi (y + (m : ℝ)) = psi y + (3 / 4 : ℝ) * (m : ℝ) := by
  unfold psi
  rw [Int.floor_add_intCast]
  push_cast
  ring_nf

lemma psi_add_one (y : ℝ) : psi (y + 1) = psi y + 3 / 4 := by
  simpa using q18 y 1

lemma q43 (m : ℤ) : psi (m : ℝ) = (3 / 4 : ℝ) * (m : ℝ) := by simp [psi]

lemma q15 (m : ℤ) {y : ℝ} (hlo : (m : ℝ) ≤ y) (hhi : y ≤ (m : ℝ) + 1 / 4) :
    psi y = (3 / 4 : ℝ) * (m : ℝ) := by
  have hfl : Int.floor y = m := Int.floor_eq_iff.mpr ⟨hlo, by linarith⟩
  unfold psi
  rw [hfl]
  have : max (0 : ℝ) (y - (m : ℝ) - 1 / 4) = 0 := max_eq_left (by linarith)
  rw [this, add_zero]

lemma q16 {y₁ y₂ : ℝ} (hle : y₁ ≤ y₂)
    (hfl : Int.floor y₁ = Int.floor y₂) :
    0 ≤ psi y₂ - psi y₁ ∧ psi y₂ - psi y₁ ≤ y₂ - y₁ := by
  unfold psi
  rw [← hfl]
  rcases le_total (y₁ - (Int.floor y₁ : ℝ) - 1 / 4) 0 with h1 | h1 <;>
  rcases le_total (y₂ - (Int.floor y₁ : ℝ) - 1 / 4) 0 with h2 | h2
  · grind
  · grind
  · grind
  · grind

lemma q34 (y : ℝ) :
    0 ≤ psi ((Int.floor y : ℝ) + 1) - psi y ∧
    psi ((Int.floor y : ℝ) + 1) - psi y ≤ ((Int.floor y : ℝ) + 1) - y := by
  have hlo : (Int.floor y : ℝ) ≤ y := Int.floor_le y
  have hhi : y < (Int.floor y : ℝ) + 1 := Int.lt_floor_add_one y
  have hceil : psi ((Int.floor y : ℝ) + 1) = (3 / 4 : ℝ) * ((Int.floor y : ℝ) + 1) := by
    have := q43 (Int.floor y + 1)
    grind
  rw [hceil]
  unfold psi
  rcases le_total (y - (Int.floor y : ℝ) - 1 / 4) 0 with h | h
  · grind
  · grind

lemma q9 {y₁ y₂ : ℝ} (hle : y₁ ≤ y₂) :
    0 ≤ psi y₂ - psi y₁ ∧ psi y₂ - psi y₁ ≤ y₂ - y₁ := by
  have hfl_le : Int.floor y₁ ≤ Int.floor y₂ := Int.floor_mono hle
  rcases eq_or_lt_of_le hfl_le with hfl_eq | hfl_lt
  · exact q16 hle hfl_eq
  · have hm : Int.floor y₁ + 1 ≤ Int.floor y₂ := by omega
    have hm_r : (Int.floor y₁ : ℝ) + 1 ≤ (Int.floor y₂ : ℝ) := by exact_mod_cast hm
    have h1 := q34 y₁
    have h2 : psi (Int.floor y₂ : ℝ) - psi ((Int.floor y₁ : ℝ) + 1) =
        (3 / 4 : ℝ) * ((Int.floor y₂ : ℝ) - ((Int.floor y₁ : ℝ) + 1)) := by
      have ha := q43 (Int.floor y₂)
      have hb := q43 (Int.floor y₁ + 1)
      push_cast at hb
      linarith
    have h3 := q16 (Int.floor_le y₂) (by rw [Int.floor_intCast])
    constructor <;> linarith

lemma q64 (y₁ y₂ : ℝ) : |psi y₂ - psi y₁| ≤ |y₂ - y₁| := by
  rcases le_total y₁ y₂ with h | h
  · obtain ⟨h0, h1⟩ := q9 h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1
  · obtain ⟨h0, h1⟩ := q9 h
    rw [abs_sub_comm, abs_sub_comm y₂ y₁, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

lemma q53 : Continuous psi := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun y₁ y₂ ↦ ?_).continuous
  simpa [Real.dist_eq, abs_sub_comm] using q64 y₂ y₁

lemma q13 (y : ℝ) :
    -(3 / 16 : ℝ) ≤ psi y - (3 / 4 : ℝ) * y ∧ psi y - (3 / 4 : ℝ) * y ≤ 0 := by
  have hlo : (Int.floor y : ℝ) ≤ y := Int.floor_le y
  have hhi : y < (Int.floor y : ℝ) + 1 := Int.lt_floor_add_one y
  unfold psi
  rcases le_total (y - (Int.floor y : ℝ) - 1 / 4) 0 with h | h
  · grind
  · grind

lemma q45 (y₀ : ℝ) {z : ℝ} (hz2 : z ≤ 2) :
    z - (psi (y₀ + z) - psi y₀) ≤ 1 / 2 := by
  have h2 := q9 (by linarith : y₀ + z ≤ y₀ + 2)
  have hshift := q18 y₀ 2
  push_cast at hshift
  linarith

lemma q49 (y₀ : ℝ) {z : ℝ} (hz2 : z ≤ 2) :
    z - (psi y₀ - psi (y₀ - z)) ≤ 1 / 2 := by
  have h2 := q9 (by linarith : y₀ - 2 ≤ y₀ - z)
  have hshift := q18 (y₀ - 2) 2
  push_cast at hshift
  have hsub : y₀ - 2 + 2 = y₀ := by ring
  rw [hsub] at hshift
  linarith

/-! ### Part 2: Scale parameters `q1`, `q2`, `eta` and layer maps `q3` -/

noncomputable def q1 (k : ℕ) : ℝ := ((4 : ℝ) ^ (4 * k ^ 2))⁻¹

def q2 (k : ℕ) : ℝ := if Even k then 1 else -1

noncomputable def eta (j : ℕ) : ℝ := ((2 : ℝ) ^ (3 * j + 6))⁻¹ * q1 j

noncomputable def q3 (k : ℕ) (s x : ℝ) : ℝ :=
  q1 k * psi ((q2 k * x - s) / q1 k) + s

lemma q5 (k : ℕ) : 0 < q1 k := by simp [q1]

lemma q56 (k : ℕ) : q1 k ≤ 1 := by
  unfold q1
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma q30 {j k : ℕ} (h : j ≤ k) : q1 k ≤ q1 j := by
  unfold q1
  refine inv_anti₀ (by positivity) ?_
  refine pow_le_pow_right₀ (by norm_num) ?_
  nlinarith

lemma q21 (k : ℕ) : q1 k ≤ ((4 : ℝ) ^ k)⁻¹ := by
  unfold q1
  refine inv_anti₀ (by positivity) ?_
  refine pow_le_pow_right₀ (by norm_num) ?_
  nlinarith

lemma q32 : Tendsto q1 atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ (q5 k).le) q21 ?_
  have h : (fun k : ℕ ↦ ((4 : ℝ) ^ k)⁻¹) = fun k : ℕ ↦ ((1 / 4 : ℝ) ^ k) := by simp
  rw [h]
  norm_num

lemma q29 (j : ℕ) : 0 < eta j := by
  unfold eta; have := q5 j; positivity

lemma q19 (j : ℕ) : eta j ≤ q1 j / 8 := by
  unfold eta
  have hd := q5 j
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * j + 6) := by
    have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [this]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hinv : ((2 : ℝ) ^ (3 * j + 6))⁻¹ ≤ 1 / 8 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hpow
  nlinarith

lemma q55 {j k : ℕ} (h : j ≤ k) : eta k ≤ eta j := by
  unfold eta
  refine mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
    (q30 h) (q5 k).le (by positivity)

lemma q31 (m : ℕ) : 2 * q1 (m + 1) < eta m := by
  unfold eta q1
  have h4eq : ∀ n : ℕ, (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := fun n ↦ by norm_num [pow_mul]
  rw [h4eq, h4eq]
  have h1 : (2 : ℝ) * ((2 : ℝ) ^ (2 * (4 * (m + 1) ^ 2)))⁻¹ =
      ((2 : ℝ) ^ (8 * (m + 1) ^ 2 - 1))⁻¹ := by
    have hsq : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have heq : 2 * (4 * (m + 1) ^ 2) = (8 * (m + 1) ^ 2 - 1) + 1 := by omega
    rw [heq, pow_succ, mul_inv]
    field_simp
  have h2 : ((2 : ℝ) ^ (3 * m + 6))⁻¹ * ((2 : ℝ) ^ (2 * (4 * m ^ 2)))⁻¹ =
      ((2 : ℝ) ^ (8 * m ^ 2 + 3 * m + 6))⁻¹ := by
    rw [← mul_inv, ← pow_add]
    congr 2; ring
  rw [h1, h2]
  refine inv_strictAnti₀ (by positivity) ?_
  refine pow_lt_pow_right₀ (by norm_num) ?_
  grind

lemma q37 {j k : ℕ} (h : j < k) : 2 * q1 k < eta j := by
  have hk : k = (k - 1) + 1 := by omega
  have hlt := q31 (k - 1)
  rw [← hk] at hlt
  exact lt_of_lt_of_le hlt (q55 (by omega))

lemma q23 (k : ℕ) : |q2 k| = 1 := by grind [q2]

lemma sigma_sq (k : ℕ) : q2 k ^ 2 = 1 := by simp [q2]

lemma q24 (k : ℕ) : Continuous (Function.uncurry (q3 k)) := by
  unfold Function.uncurry q3
  have hlin : Continuous (fun p : ℝ × ℝ ↦ (q2 k * p.2 - p.1) / q1 k) :=
    ((continuous_const.mul continuous_snd).sub continuous_fst).div_const _
  exact (continuous_const.mul (q53.comp hlin)).add continuous_fst

lemma q10 (k : ℕ) (x : ℝ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    0 ≤ q3 k s₂ x - q3 k s₁ x ∧ q3 k s₂ x - q3 k s₁ x ≤ s₂ - s₁ := by
  have hd := q5 k
  have hy : (q2 k * x - s₂) / q1 k ≤ (q2 k * x - s₁) / q1 k := by
    refine div_le_div_of_nonneg_right (by linarith) hd.le
  obtain ⟨h0, h1⟩ := q9 hy
  have hmul : q1 k * (psi ((q2 k * x - s₁) / q1 k) - psi ((q2 k * x - s₂) / q1 k)) ≤
      s₂ - s₁ := by
    calc
      q1 k * (psi ((q2 k * x - s₁) / q1 k) - psi ((q2 k * x - s₂) / q1 k))
          ≤ q1 k * ((q2 k * x - s₁) / q1 k - (q2 k * x - s₂) / q1 k) :=
        mul_le_mul_of_nonneg_left h1 hd.le
      _ = s₂ - s₁ := by grind
  have hnn : 0 ≤ q1 k * (psi ((q2 k * x - s₁) / q1 k) - psi ((q2 k * x - s₂) / q1 k)) :=
    mul_nonneg hd.le h0
  unfold q3
  constructor <;> linarith

lemma stepF_lip_s (k : ℕ) (x s₁ s₂ : ℝ) :
    |q3 k s₂ x - q3 k s₁ x| ≤ |s₂ - s₁| := by
  rcases le_total s₁ s₂ with h | h
  · obtain ⟨h0, h1⟩ := q10 k x h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1
  · obtain ⟨h0, h1⟩ := q10 k x h
    rw [abs_sub_comm, abs_sub_comm s₂ s₁, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

lemma q58 (k : ℕ) {f : ℝ → ℝ} (hf : ∀ x₁ x₂, |f x₂ - f x₁| ≤ |x₂ - x₁|) (x₁ x₂ : ℝ) :
    |q3 k (f x₂) x₂ - q3 k (f x₁) x₁| ≤ |x₂ - x₁| := by
  have hd := q5 k
  have hds := hf x₁ x₂
  have hds_lo : -|x₂ - x₁| ≤ f x₂ - f x₁ := neg_le_of_abs_le hds
  have hds_hi : f x₂ - f x₁ ≤ |x₂ - x₁| := le_of_abs_le hds
  have hsig_lo : -|x₂ - x₁| ≤ q2 k * (x₂ - x₁) := by
    have : |q2 k * (x₂ - x₁)| = |x₂ - x₁| := by rw [abs_mul, q23, one_mul]
    grind
  have hsig_hi : q2 k * (x₂ - x₁) ≤ |x₂ - x₁| := by
    have : |q2 k * (x₂ - x₁)| = |x₂ - x₁| := by rw [abs_mul, q23, one_mul]
    grind
  set u₁ : ℝ := (q2 k * x₁ - f x₁) / q1 k
  set u₂ : ℝ := (q2 k * x₂ - f x₂) / q1 k
  have hdu : q1 k * (u₂ - u₁) = q2 k * (x₂ - x₁) - (f x₂ - f x₁) := by grind
  have hdiff_eq : q3 k (f x₂) x₂ - q3 k (f x₁) x₁ =
      q1 k * (psi u₂ - psi u₁) + (f x₂ - f x₁) := by
    unfold q3; dsimp only [u₁, u₂]; ring
  rw [hdiff_eq, abs_le]
  rcases le_total u₁ u₂ with hu | hu
  · obtain ⟨h0, h1⟩ := q9 hu
    have hlo : 0 ≤ q1 k * (psi u₂ - psi u₁) := mul_nonneg hd.le h0
    have hhi : q1 k * (psi u₂ - psi u₁) ≤ q1 k * (u₂ - u₁) :=
      mul_le_mul_of_nonneg_left h1 hd.le
    constructor <;> linarith
  · obtain ⟨h0, h1⟩ := q9 hu
    have hhi : q1 k * (psi u₂ - psi u₁) ≤ 0 := by nlinarith
    have hlo : q1 k * (u₂ - u₁) ≤ q1 k * (psi u₂ - psi u₁) := by nlinarith
    constructor <;> linarith

lemma q38 (k : ℕ) (s x : ℝ) (M : ℤ) :
    q3 k (s + (M : ℝ) * q1 k) x = q3 k s x + (M : ℝ) * q1 k / 4 := by
  have hd := q5 k
  unfold q3
  have harg : (q2 k * x - (s + (M : ℝ) * q1 k)) / q1 k =
      (q2 k * x - s) / q1 k + ((-M : ℤ) : ℝ) := by
    push_cast; field_simp [hd.ne']; ring
  rw [harg, q18]
  push_cast
  ring

lemma q52 (k m : ℕ) (s x : ℝ) :
    q3 k (s + (4 : ℝ) ^ (m + 1)) x = q3 k s x + (4 : ℝ) ^ m := by
  let M : ℤ := ((4 : ℕ) ^ (m + 1 + 4 * k ^ 2) : ℕ)
  have hM : (M : ℝ) * q1 k = (4 : ℝ) ^ (m + 1) := by simp [q1, M, pow_add]
  rw [← hM, q38, hM, pow_succ]
  ring

lemma q20 (k : ℕ) (s x : ℝ) :
    q3 k s x = (1 / 4 : ℝ) * s + (3 / 4 : ℝ) * q2 k * x +
      q1 k * (psi ((q2 k * x - s) / q1 k) - (3 / 4 : ℝ) * ((q2 k * x - s) / q1 k)) := by
  have hd := q5 k
  unfold q3
  field_simp [hd.ne']
  ring

lemma q44 (k : ℕ) (s₁ s₂ x : ℝ) :
    |q3 k s₂ x - q3 k s₁ x| ≤ (1 / 4 : ℝ) * |s₂ - s₁| + (3 / 16 : ℝ) * q1 k := by
  have hd := q5 k
  rw [q20 k s₂ x, q20 k s₁ x]
  set r₁ := psi ((q2 k * x - s₁) / q1 k) - (3 / 4 : ℝ) * ((q2 k * x - s₁) / q1 k)
  set r₂ := psi ((q2 k * x - s₂) / q1 k) - (3 / 4 : ℝ) * ((q2 k * x - s₂) / q1 k)
  have hr1 : -(3 / 16 : ℝ) ≤ r₁ ∧ r₁ ≤ 0 := q13 ((q2 k * x - s₁) / q1 k)
  have hr2 : -(3 / 16 : ℝ) ≤ r₂ ∧ r₂ ≤ 0 := q13 ((q2 k * x - s₂) / q1 k)
  have hrdiff : |r₂ - r₁| ≤ 3 / 16 := by grind
  have heq : ((1 / 4 : ℝ) * s₂ + (3 / 4 : ℝ) * q2 k * x + q1 k * r₂) -
      ((1 / 4 : ℝ) * s₁ + (3 / 4 : ℝ) * q2 k * x + q1 k * r₁) =
      (1 / 4 : ℝ) * (s₂ - s₁) + q1 k * (r₂ - r₁) := by ring
  rw [heq]
  calc
    |(1 / 4 : ℝ) * (s₂ - s₁) + q1 k * (r₂ - r₁)|
        ≤ |(1 / 4 : ℝ) * (s₂ - s₁)| + |q1 k * (r₂ - r₁)| := abs_add_le _ _
    _ = (1 / 4 : ℝ) * |s₂ - s₁| + q1 k * |r₂ - r₁| := by grind
    _ ≤ (1 / 4 : ℝ) * |s₂ - s₁| + (3 / 16 : ℝ) * q1 k := by nlinarith

lemma q40 (k : ℕ) (s x : ℝ) :
    |q3 k (4 * s) x - s| ≤ (3 / 4 : ℝ) * |x| + (3 / 16 : ℝ) * q1 k := by
  have hd := q5 k
  rw [q20 k (4 * s) x]
  set r := psi ((q2 k * x - 4 * s) / q1 k) - (3 / 4 : ℝ) * ((q2 k * x - 4 * s) / q1 k)
  have hr : -(3 / 16 : ℝ) ≤ r ∧ r ≤ 0 := q13 ((q2 k * x - 4 * s) / q1 k)
  have hrabs : |r| ≤ 3 / 16 := by grind
  have heq : (1 / 4 : ℝ) * (4 * s) + (3 / 4 : ℝ) * q2 k * x + q1 k * r - s =
      (3 / 4 : ℝ) * q2 k * x + q1 k * r := by ring
  rw [heq]
  calc
    |(3 / 4 : ℝ) * q2 k * x + q1 k * r|
        ≤ |(3 / 4 : ℝ) * q2 k * x| + |q1 k * r| := abs_add_le _ _
    _ = (3 / 4 : ℝ) * |x| + q1 k * |r| := by grind [mul_assoc, abs_mul, q23, one_mul]
    _ ≤ (3 / 4 : ℝ) * |x| + (3 / 16 : ℝ) * q1 k := by nlinarith

/-! ### Part 3: Finite compositions `q4`, approximants `q8`, and limits `T` -/

noncomputable def q4 : ℕ → ℕ → ℝ → ℝ → ℝ
  | _, 0, s, _ => s
  | k, d + 1, s, x => q3 k (q4 (k + 1) d s x) x

lemma q33 (k d₁ d₂ : ℕ) (s x : ℝ) :
    q4 k (d₁ + d₂) s x = q4 k d₁ (q4 (k + d₁) d₂ s x) x := by
  induction d₁ generalizing k with
  | zero => simp [q4]
  | succ d₁ ih =>
    have h1 : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
    have h2 : k + (d₁ + 1) = (k + 1) + d₁ := by omega
    rw [h1, q4, q4, ih (k + 1), h2]

lemma q25 (k d : ℕ) (s x : ℝ) :
    q4 k (d + 1) s x = q4 k d (q3 (k + d) s x) x := by
  simpa [q4] using q33 k d 1 s x

lemma q51 (k d : ℕ) : Continuous (Function.uncurry (q4 k d)) := by
  induction d generalizing k with
  | zero => exact continuous_fst
  | succ d ih =>
    have hstep := q24 k
    have hpair : Continuous (fun p : ℝ × ℝ ↦ (q4 (k + 1) d p.1 p.2, p.2)) :=
      (ih (k + 1)).prodMk continuous_snd
    change Continuous ((Function.uncurry (q3 k)) ∘ fun p : ℝ × ℝ ↦ (q4 (k + 1) d p.1 p.2, p.2))
    exact hstep.comp hpair

lemma q14 (k d : ℕ) (x : ℝ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    0 ≤ q4 k d s₂ x - q4 k d s₁ x ∧ q4 k d s₂ x - q4 k d s₁ x ≤ s₂ - s₁ := by
  induction d generalizing k with
  | zero => simp only [q4]; constructor <;> linarith
  | succ d ih =>
    obtain ⟨h0, h1⟩ := ih (k + 1)
    obtain ⟨g0, g1⟩ := q10 k x (by linarith : q4 (k + 1) d s₁ x ≤ q4 (k + 1) d s₂ x)
    simp only [q4]
    constructor <;> linarith

lemma q60 (k d : ℕ) (x s₁ s₂ : ℝ) :
    |q4 k d s₂ x - q4 k d s₁ x| ≤ |s₂ - s₁| := by
  rcases le_total s₁ s₂ with h | h
  · obtain ⟨h0, h1⟩ := q14 k d x h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1
  · obtain ⟨h0, h1⟩ := q14 k d x h
    rw [abs_sub_comm, abs_sub_comm s₂ s₁, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

lemma q59 (k d : ℕ) (c x₁ x₂ : ℝ) :
    |q4 k d c x₂ - q4 k d c x₁| ≤ |x₂ - x₁| := by
  induction d generalizing k x₁ x₂ with
  | zero => simp [q4]
  | succ d ih =>
    exact q58 k (f := fun x ↦ q4 (k + 1) d c x) (fun a b ↦ ih (k + 1) a b) x₁ x₂

lemma q54 (k d : ℕ) (s x : ℝ) :
    q4 k d (s + (4 : ℝ) ^ (k + d)) x = q4 k d s x + (4 : ℝ) ^ k := by
  induction d generalizing k with
  | zero => simp [q4]
  | succ d ih =>
    have h1 : k + (d + 1) = (k + 1) + d := by omega
    rw [q4, h1, ih (k + 1), q52 k k]
    rfl

lemma q47 (k d : ℕ) (s₁ s₂ x : ℝ) :
    |q4 k d s₂ x - q4 k d s₁ x| ≤ ((4 : ℝ) ^ d)⁻¹ * |s₂ - s₁| + (1 / 4 : ℝ) * q1 k := by
  induction d generalizing k with
  | zero =>
    simp only [q4, pow_zero, inv_one, one_mul]
    linarith [q5 k]
  | succ d ih =>
    simp only [q4]
    have hstep := q44 k (q4 (k + 1) d s₁ x) (q4 (k + 1) d s₂ x) x
    have hind := ih (k + 1)
    have hdel : q1 (k + 1) ≤ q1 k := q30 (Nat.le_succ k)
    have hpow : (1 / 4 : ℝ) * ((4 : ℝ) ^ d)⁻¹ = ((4 : ℝ) ^ (d + 1))⁻¹ := by ring
    calc
      |q3 k (q4 (k + 1) d s₂ x) x - q3 k (q4 (k + 1) d s₁ x) x|
          ≤ (1 / 4 : ℝ) * |q4 (k + 1) d s₂ x - q4 (k + 1) d s₁ x| + (3 / 16 : ℝ) * q1 k :=
        hstep
      _ ≤ (1 / 4 : ℝ) * (((4 : ℝ) ^ d)⁻¹ * |s₂ - s₁| + (1 / 4 : ℝ) * q1 (k + 1)) +
            (3 / 16 : ℝ) * q1 k := by linarith
      _ ≤ ((4 : ℝ) ^ (d + 1))⁻¹ * |s₂ - s₁| + (1 / 4 : ℝ) * q1 k := by
        rw [← hpow]; linarith

noncomputable def q8 (k n : ℕ) (t x : ℝ) : ℝ :=
  q4 k n ((4 : ℝ) ^ (k + n) * t) x

lemma q57 (k n : ℕ) (t x : ℝ) :
    q8 k (n + 1) t x = q3 k (q8 (k + 1) n t x) x := by
  unfold q8
  have h : k + (n + 1) = (k + 1) + n := by omega
  rw [q4, h]

lemma q27 (k n : ℕ) (t x : ℝ) :
    |q8 k (n + 1) t x - q8 k n t x| ≤ (|x| + 1) * ((1 / 2 : ℝ) ^ n) := by
  unfold q8
  rw [q25]
  have h4 : (4 : ℝ) ^ (k + (n + 1)) * t = 4 * ((4 : ℝ) ^ (k + n) * t) := by ring
  rw [h4]
  set s := (4 : ℝ) ^ (k + n) * t
  set n₁ := n / 2
  set n₂ := n - n / 2
  have hn_eq : n = n₁ + n₂ := by omega
  rw [hn_eq, q33, q33]
  have h1 := q60 k n₁ x (q4 (k + n₁) n₂ s x)
    (q4 (k + n₁) n₂ (q3 (k + (n₁ + n₂)) (4 * s) x) x)
  have h2 := q47 (k + n₁) n₂ s (q3 (k + (n₁ + n₂)) (4 * s) x) x
  have h3 := q40 (k + (n₁ + n₂)) s x
  have h4n2 : ((4 : ℝ) ^ n₂)⁻¹ ≤ (1 / 2 : ℝ) ^ n := by
    rw [one_div, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    have h42 : (4 : ℝ) ^ n₂ = (2 : ℝ) ^ (2 * n₂) := by norm_num [pow_mul]
    rw [h42]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdel_n1 : q1 (k + n₁) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    have hle := (q21 (k + n₁)).trans
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : n₁ ≤ k + n₁)))
    refine hle.trans ?_
    have h42 : (4 : ℝ) ^ n₁ = (2 : ℝ) ^ (2 * n₁) := by norm_num [pow_mul]
    rw [h42, one_div, inv_pow]
    have h2ge : (2 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ (2 * n₁) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (2 * n₁) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2]
    grind
  have hdel_le1 : q1 (k + (n₁ + n₂)) ≤ 1 := q56 _
  have hstep_le : |q3 (k + (n₁ + n₂)) (4 * s) x - s| ≤ (3 / 4 : ℝ) * |x| + 3 / 16 := by grind
  have hprod : ((4 : ℝ) ^ n₂)⁻¹ * |q3 (k + (n₁ + n₂)) (4 * s) x - s| ≤
      (1 / 2 : ℝ) ^ n * ((3 / 4 : ℝ) * |x| + 3 / 16) := by
    refine mul_le_mul h4n2 hstep_le (abs_nonneg _) (by positivity)
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hlin : (1 / 2 : ℝ) ^ n * ((3 / 4 : ℝ) * |x| + 3 / 16) + (1 / 4 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) ≤
      (|x| + 1) * (1 / 2 : ℝ) ^ n := by
    have hax : 0 ≤ |x| := abs_nonneg x
    nlinarith only [hpow_nn, hax]
  have hlin' : (1 / 2 : ℝ) ^ n * ((3 / 4 : ℝ) * |x| + 3 / 16) + (1 / 4 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) ≤
      (|x| + 1) * (1 / 2 : ℝ) ^ (n₁ + n₂) := by
    rw [← hn_eq]; exact hlin
  linarith

noncomputable def T (k : ℕ) (t x : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ q8 k n t x)

lemma q7 (k : ℕ) (t x : ℝ) :
    Tendsto (fun n ↦ q8 k n t x) atTop (𝓝 (T k t x)) := by
  have hcauchy : CauchySeq (fun n ↦ q8 k n t x) := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (|x| + 1) (by norm_num) fun n ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact q27 k n t x
  exact hcauchy.tendsto_limUnder

lemma q46 (k n : ℕ) (t x : ℝ) :
    |q8 k n t x - T k t x| ≤ 2 * (|x| + 1) * ((1 / 2 : ℝ) ^ n) := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 2 : ℝ) (|x| + 1) (by norm_num)
    (fun m ↦ by rw [Real.dist_eq, abs_sub_comm]; exact q27 k m t x)
    (q7 k t x) n
  rw [Real.dist_eq] at h
  have hrew : (|x| + 1) * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) = 2 * (|x| + 1) * (1 / 2 : ℝ) ^ n := by
    ring
  linarith

lemma q6 (k : ℕ) : Continuous (Function.uncurry (T k)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  let R : ℝ := |x₀| + 1
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc (-R) R
  have hunif : TendstoUniformlyOn (fun n (p : ℝ × ℝ) ↦ q8 k n p.1 p.2)
      (Function.uncurry (T k)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ 2 * (R + 1) * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * (R + 1))
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn p hp
    have hpx : |p.2| ≤ R := abs_le.mpr ⟨hp.2.1, hp.2.2⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hd := q46 k n p.1 p.2
    have hle : 2 * (|p.2| + 1) * (1 / 2 : ℝ) ^ n ≤ 2 * (R + 1) * (1 / 2 : ℝ) ^ n := by aesop
    exact lt_of_le_of_lt (hd.trans hle) hn
  have hcont_on : ContinuousOn (Function.uncurry (T k)) S := by
    refine hunif.continuousOn ((Eventually.of_forall fun n ↦ ?_).frequently)
    have hpair : Continuous (fun p : ℝ × ℝ ↦ ((4 : ℝ) ^ (k + n) * p.1, p.2)) :=
      (continuous_const.mul continuous_fst).prodMk continuous_snd
    exact ((q51 k n).comp hpair).continuousOn
  have hmem : S ∈ 𝓝 (t₀, x₀) := by
    have hIcc : Set.Icc (-R) R ∈ 𝓝 x₀ := by
      refine Icc_mem_nhds ?_ ?_
      · grind
      · grind
    exact prod_mem_nhds Filter.univ_mem hIcc
  exact hcont_on.continuousAt hmem

lemma q11 (k : ℕ) (x : ℝ) : Monotone (fun t ↦ T k t x) := by
  intro t₁ t₂ ht
  refine le_of_tendsto_of_tendsto (q7 k t₁ x) (q7 k t₂ x)
    (Eventually.of_forall fun n ↦ ?_)
  unfold q8
  have hmul : (4 : ℝ) ^ (k + n) * t₁ ≤ (4 : ℝ) ^ (k + n) * t₂ :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  linarith [(q14 k n x hmul).1]

lemma q35 (k : ℕ) (t x₁ x₂ : ℝ) : |T k t x₂ - T k t x₁| ≤ |x₂ - x₁| := by
  have htend : Tendsto (fun n ↦ |q8 k n t x₂ - q8 k n t x₁|) atTop
      (𝓝 |T k t x₂ - T k t x₁|) :=
    ((q7 k t x₂).sub (q7 k t x₁)).abs
  refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  exact q59 k n ((4 : ℝ) ^ (k + n) * t) x₁ x₂

lemma q26 (k : ℕ) (t x : ℝ) : T k t x = q3 k (T (k + 1) t x) x := by
  have h1 : Tendsto (fun n ↦ q8 k (n + 1) t x) atTop (𝓝 (T k t x)) :=
    (q7 k t x).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ q3 k (q8 (k + 1) n t x) x) atTop
      (𝓝 (q3 k (T (k + 1) t x) x)) := by
    have hcont : Continuous (fun s ↦ q3 k s x) := by
      change Continuous ((Function.uncurry (q3 k)) ∘ fun s ↦ (s, x))
      exact (q24 k).comp (continuous_id.prodMk continuous_const)
    exact (hcont.tendsto _).comp (q7 (k + 1) t x)
  have heq : (fun n ↦ q8 k (n + 1) t x) = fun n ↦ q3 k (q8 (k + 1) n t x) x := by
    funext n; exact q57 k n t x
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma q39 (k : ℕ) (t x : ℝ) : T 0 t x = q4 0 k (T k t x) x := by
  induction k with
  | zero => simp [q4]
  | succ k ih =>
    rw [ih, q26 k t x, q25, zero_add]

lemma q48 (k : ℕ) (t x : ℝ) : T k (t + 1) x = T k t x + (4 : ℝ) ^ k := by
  have h1 := q7 k (t + 1) x
  have h2 : Tendsto (fun n ↦ q8 k n t x + (4 : ℝ) ^ k) atTop (𝓝 (T k t x + (4 : ℝ) ^ k)) :=
    (q7 k t x).add tendsto_const_nhds
  have heq : ∀ n, q8 k n (t + 1) x = q8 k n t x + (4 : ℝ) ^ k := fun n ↦ by
    unfold q8
    have : (4 : ℝ) ^ (k + n) * (t + 1) = (4 : ℝ) ^ (k + n) * t + (4 : ℝ) ^ (k + n) := by ring
    rw [this, q54]
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### Part 4: q17 sets and oscillation at every `q1 k` -/

def q17 (j : ℕ) (x₀ : ℝ) : Set ℝ :=
  {t ∈ Ioc 0 1 | ∃ m : ℤ, (m : ℝ) * q1 j + eta j < q2 j * x₀ - T (j + 1) t x₀ ∧
    q2 j * x₀ - T (j + 1) t x₀ < (m : ℝ) * q1 j + q1 j / 4 - eta j}

lemma q22 {x₀ t : ℝ} (hgood : ∀ j, t ∈ q17 j x₀) (k : ℕ) :
    T 0 t (x₀ + q1 k) - T 0 t x₀ = T k t (x₀ + q1 k) - T k t x₀ := by
  suffices h : ∀ j ≤ k, T 0 t (x₀ + q1 k) - T 0 t x₀ = T j t (x₀ + q1 k) - T j t x₀ from
    h k le_rfl
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hjk
    have hlt : j < k := by omega
    have hprev := ih (by omega)
    rw [hprev, q26 j t (x₀ + q1 k), q26 j t x₀]
    obtain ⟨_, m, hm_lo, hm_hi⟩ := hgood j
    have hsep := q37 hlt
    have hdj := q5 j
    have hdk := q5 k
    have hlip := q35 (j + 1) t x₀ (x₀ + q1 k)
    have hdx : |x₀ + q1 k - x₀| = q1 k := by grind
    rw [hdx] at hlip
    have hsig : |q2 j * (x₀ + q1 k) - q2 j * x₀| = q1 k := by grind [abs_mul, q23, one_mul]
    have harg_diff : |(q2 j * (x₀ + q1 k) - T (j + 1) t (x₀ + q1 k)) -
        (q2 j * x₀ - T (j + 1) t x₀)| ≤ 2 * q1 k := by
      have heq : (q2 j * (x₀ + q1 k) - T (j + 1) t (x₀ + q1 k)) -
          (q2 j * x₀ - T (j + 1) t x₀) =
          (q2 j * (x₀ + q1 k) - q2 j * x₀) -
            (T (j + 1) t (x₀ + q1 k) - T (j + 1) t x₀) := by ring
      rw [heq]
      calc
        |(q2 j * (x₀ + q1 k) - q2 j * x₀) -
            (T (j + 1) t (x₀ + q1 k) - T (j + 1) t x₀)|
            ≤ |q2 j * (x₀ + q1 k) - q2 j * x₀| +
                |T (j + 1) t (x₀ + q1 k) - T (j + 1) t x₀| := abs_sub _ _
        _ ≤ 2 * q1 k := by linarith
    have harg0_lo : (m : ℝ) ≤ (q2 j * x₀ - T (j + 1) t x₀) / q1 j := by
      rw [le_div_iff₀ hdj]; linarith [q29 j]
    have harg0_hi : (q2 j * x₀ - T (j + 1) t x₀) / q1 j ≤ (m : ℝ) + 1 / 4 := by
      rw [div_le_iff₀ hdj]; linarith [q29 j]
    have harg1_lo : (m : ℝ) ≤ (q2 j * (x₀ + q1 k) - T (j + 1) t (x₀ + q1 k)) / q1 j := by
      rw [le_div_iff₀ hdj]
      grind
    have harg1_hi : (q2 j * (x₀ + q1 k) - T (j + 1) t (x₀ + q1 k)) / q1 j ≤
        (m : ℝ) + 1 / 4 := by
      rw [div_le_iff₀ hdj]
      have := (abs_le.mp harg_diff).2
      linarith
    unfold q3
    rw [q15 m harg0_lo harg0_hi, q15 m harg1_lo harg1_hi]
    ring

lemma q61 {x₀ t : ℝ} (hgood : ∀ j, t ∈ q17 j x₀) {k : ℕ} (heven : Even k) :
    (1 / 2 : ℝ) ≤ (T 0 t (x₀ + q1 k) - T 0 t x₀) / q1 k := by
  have hdk := q5 k
  rw [q22 hgood k, q26 k t (x₀ + q1 k), q26 k t x₀]
  have hsig : q2 k = 1 := if_pos heven
  have hlip := q35 (k + 1) t x₀ (x₀ + q1 k)
  rw [add_sub_cancel_left, abs_of_pos hdk] at hlip
  set Δ := T (k + 1) t (x₀ + q1 k) - T (k + 1) t x₀
  set y₀ := (x₀ - T (k + 1) t x₀) / q1 k
  set z := (q1 k - Δ) / q1 k
  have hz2 : z ≤ 2 := by
    rw [div_le_iff₀ hdk]; linarith [(abs_le.mp hlip).1]
  have harg : (x₀ + q1 k - T (k + 1) t (x₀ + q1 k)) / q1 k = y₀ + z := by ring
  have hdef := q45 y₀ hz2
  unfold q3
  rw [hsig, one_mul, one_mul, harg]
  have hdiff : (q1 k * psi (y₀ + z) + T (k + 1) t (x₀ + q1 k)) -
      (q1 k * psi y₀ + T (k + 1) t x₀) =
      q1 k * (1 - (z - (psi (y₀ + z) - psi y₀))) := by
    have : Δ = q1 k - q1 k * z := by grind
    dsimp only [y₀, Δ] at this ⊢
    linarith
  rw [hdiff, mul_div_cancel_left₀ _ hdk.ne']
  linarith

lemma q62 {x₀ t : ℝ} (hgood : ∀ j, t ∈ q17 j x₀) {k : ℕ} (hodd : ¬ Even k) :
    (T 0 t (x₀ + q1 k) - T 0 t x₀) / q1 k ≤ -(1 / 2 : ℝ) := by
  have hdk := q5 k
  rw [q22 hgood k, q26 k t (x₀ + q1 k), q26 k t x₀]
  have hsig : q2 k = -1 := if_neg hodd
  have hlip := q35 (k + 1) t x₀ (x₀ + q1 k)
  rw [add_sub_cancel_left, abs_of_pos hdk] at hlip
  set Δ := T (k + 1) t (x₀ + q1 k) - T (k + 1) t x₀
  set w₀ := (-x₀ - T (k + 1) t x₀) / q1 k
  set z := (q1 k + Δ) / q1 k
  have hz2 : z ≤ 2 := by
    rw [div_le_iff₀ hdk]; linarith [(abs_le.mp hlip).2]
  have harg : (-(x₀ + q1 k) - T (k + 1) t (x₀ + q1 k)) / q1 k = w₀ - z := by ring
  have hdef := q49 w₀ hz2
  unfold q3
  rw [hsig, neg_one_mul, neg_one_mul, harg]
  have hdiff : (q1 k * psi (w₀ - z) + T (k + 1) t (x₀ + q1 k)) -
      (q1 k * psi w₀ + T (k + 1) t x₀) =
      q1 k * (-1 + (z - (psi w₀ - psi (w₀ - z)))) := by
    have : Δ = q1 k * z - q1 k := by grind
    dsimp only [w₀, Δ] at this ⊢
    linarith
  rw [hdiff, mul_div_cancel_left₀ _ hdk.ne']
  linarith

lemma q28 {x₀ t : ℝ} (hgood : ∀ j, t ∈ q17 j x₀) :
    ¬ DifferentiableAt ℝ (T 0 t) x₀ := by
  intro hdiff
  have hderiv : HasDerivAt (T 0 t) (deriv (T 0 t) x₀) x₀ := hdiff.hasDerivAt
  have hslope : Tendsto (fun h : ℝ ↦ (T 0 t (x₀ + h) - T 0 t x₀) / h) (𝓝[≠] 0)
      (𝓝 (deriv (T 0 t) x₀)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hd_even : Tendsto (fun n : ℕ ↦ q1 (2 * n)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (q5 _).ne')
    exact q32.comp (tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ 2 * n) tendsto_id)
  have hd_odd : Tendsto (fun n : ℕ ↦ q1 (2 * n + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (q5 _).ne')
    exact q32.comp (tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ 2 * n + 1) tendsto_id)
  have hge : (1 / 2 : ℝ) ≤ deriv (T 0 t) x₀ := by
    refine ge_of_tendsto (hslope.comp hd_even) (Eventually.of_forall fun n ↦ ?_)
    exact q61 hgood ⟨n, by omega⟩
  have hle : deriv (T 0 t) x₀ ≤ -(1 / 2 : ℝ) := by
    refine le_of_tendsto (hslope.comp hd_odd) (Eventually.of_forall fun n ↦ ?_)
    exact q62 hgood (by rw [Nat.even_add_one]; simp)
  linarith

/-! ### Part 5: Measure lower bound for `⋂ j, q17 j x₀` and disproof -/

def q12 (j : ℕ) (x₀ : ℝ) (m : ℤ) : Set ℝ :=
  {t ∈ Ioc 0 1 | (m : ℝ) * q1 j + q1 j / 4 - eta j ≤ q2 j * x₀ - T (j + 1) t x₀ ∧
    q2 j * x₀ - T (j + 1) t x₀ ≤ ((m + 1 : ℤ) : ℝ) * q1 j + eta j}

lemma q41 (j : ℕ) (x₀ : ℝ) (m : ℤ) :
    let a : ℝ := q2 j * x₀ - (((m + 1 : ℤ) : ℝ) * q1 j + eta j)
    let b : ℝ := q2 j * x₀ - ((m : ℝ) * q1 j + q1 j / 4 - eta j)
    q3 j b x₀ - q3 j a x₀ = 2 * eta j := by
  intro a b
  have hdj := q5 j
  have heta_pos := q29 j
  have heta_le := q19 j
  have ha_lo : ((m + 1 : ℤ) : ℝ) ≤ (q2 j * x₀ - a) / q1 j := by
    dsimp only [a]; rw [le_div_iff₀ hdj]; linarith
  have ha_hi : (q2 j * x₀ - a) / q1 j ≤ ((m + 1 : ℤ) : ℝ) + 1 / 4 := by
    dsimp only [a]; rw [div_le_iff₀ hdj]; linarith
  have hb_lo : (m : ℝ) ≤ (q2 j * x₀ - b) / q1 j := by
    dsimp only [b]; rw [le_div_iff₀ hdj]; linarith
  have hb_hi : (q2 j * x₀ - b) / q1 j ≤ (m : ℝ) + 1 / 4 := by
    dsimp only [b]; rw [div_le_iff₀ hdj]; linarith
  unfold q3
  rw [q15 (m + 1) ha_lo ha_hi, q15 m hb_lo hb_hi]
  dsimp only [a, b]
  push_cast
  ring

lemma q42 (j : ℕ) (x₀ : ℝ) (m : ℤ) :
    (OMA.S_mo_77957.stieltjesSlice (T 0) (q6 0) (q11 0) x₀).measure
      (q12 j x₀ m) ≤ ENNReal.ofReal (2 * eta j) := by
  set μ := (OMA.S_mo_77957.stieltjesSlice (T 0) (q6 0) (q11 0) x₀).measure
  by_cases hne : (q12 j x₀ m).Nonempty
  · have hsub_Ioc : q12 j x₀ m ⊆ Ioc 0 1 := fun _ ht ↦ ht.1
    have hbb : BddBelow (q12 j x₀ m) := ⟨0, fun _ ht ↦ ht.1.1.le⟩
    have hba : BddAbove (q12 j x₀ m) := ⟨1, fun _ ht ↦ ht.1.2⟩
    let t₁ : ℝ := sInf (q12 j x₀ m)
    let t₂ : ℝ := sSup (q12 j x₀ m)
    have hsub_Icc : q12 j x₀ m ⊆ Icc t₁ t₂ := fun t ht ↦ ⟨csInf_le hbb ht, le_csSup hba ht⟩
    let C : Set ℝ := {t : ℝ | (m : ℝ) * q1 j + q1 j / 4 - eta j ≤
      q2 j * x₀ - T (j + 1) t x₀ ∧
      q2 j * x₀ - T (j + 1) t x₀ ≤ ((m + 1 : ℤ) : ℝ) * q1 j + eta j}
    have hcont_g : Continuous (fun t ↦ q2 j * x₀ - T (j + 1) t x₀) :=
      continuous_const.sub ((q6 (j + 1)).comp (continuous_id.prodMk continuous_const))
    have hC_closed : IsClosed C :=
      (isClosed_le continuous_const hcont_g).inter (isClosed_le hcont_g continuous_const)
    have hsub_C : q12 j x₀ m ⊆ C := fun _ ht ↦ ht.2
    have ht1_C : t₁ ∈ C := hC_closed.closure_subset_iff.mpr hsub_C (csInf_mem_closure hne hbb)
    have ht2_C : t₂ ∈ C := hC_closed.closure_subset_iff.mpr hsub_C (csSup_mem_closure hne hba)
    let a : ℝ := q2 j * x₀ - (((m + 1 : ℤ) : ℝ) * q1 j + eta j)
    let b : ℝ := q2 j * x₀ - ((m : ℝ) * q1 j + q1 j / 4 - eta j)
    have ha_le : a ≤ T (j + 1) t₁ x₀ := by grind
    have hb_ge : T (j + 1) t₂ x₀ ≤ b := by grind
    have ht12 : t₁ ≤ t₂ := le_csSup_of_le hba hne.some_mem (csInf_le hbb hne.some_mem)
    have hT_mono : T (j + 1) t₁ x₀ ≤ T (j + 1) t₂ x₀ := q11 (j + 1) x₀ ht12
    have hstep_le : q3 j (T (j + 1) t₂ x₀) x₀ - q3 j (T (j + 1) t₁ x₀) x₀ ≤ 2 * eta j := by
      have h1 := (q10 j x₀ ha_le).1
      have h2 := (q10 j x₀ hb_ge).1
      have hdiff := q41 j x₀ m
      grind
    have hH_le : T 0 t₂ x₀ - T 0 t₁ x₀ ≤ 2 * eta j := by
      rw [q39 j t₂ x₀, q39 j t₁ x₀, q26 j t₂ x₀, q26 j t₁ x₀]
      have hs_le : q3 j (T (j + 1) t₁ x₀) x₀ ≤ q3 j (T (j + 1) t₂ x₀) x₀ := by
        linarith [(q10 j x₀ hT_mono).1]
      have hcomp := (q14 0 j x₀ hs_le).2
      grind
    have hleft : Function.leftLim (OMA.S_mo_77957.stieltjesSlice (T 0) (q6 0)
        (q11 0) x₀) t₁ = T 0 t₁ x₀ := by
      have hcont_t : Continuous (fun t ↦ T 0 t x₀) :=
        (q6 0).comp (continuous_id.prodMk continuous_const)
      exact leftLim_eq_of_tendsto ((hcont_t.continuousAt (x := t₁)).tendsto.mono_left
        nhdsWithin_le_nhds)
    calc
      μ (q12 j x₀ m) ≤ μ (Icc t₁ t₂) := measure_mono hsub_Icc
      _ = ENNReal.ofReal (T 0 t₂ x₀ - Function.leftLim (OMA.S_mo_77957.stieltjesSlice (T 0)
            (q6 0) (q11 0) x₀) t₁) := StieltjesFunction.measure_Icc _ t₁ t₂
      _ = ENNReal.ofReal (T 0 t₂ x₀ - T 0 t₁ x₀) := by rw [hleft]
      _ ≤ ENNReal.ofReal (2 * eta j) := ENNReal.ofReal_le_ofReal hH_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

lemma q36 (j : ℕ) (x₀ : ℝ) :
    (OMA.S_mo_77957.stieltjesSlice (T 0) (q6 0) (q11 0) x₀).measure
      (Ioc 0 1 \ q17 j x₀) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) := by
  set μ := (OMA.S_mo_77957.stieltjesSlice (T 0) (q6 0) (q11 0) x₀).measure
  have hdj := q5 j
  let L : ℝ := q2 j * x₀ - T (j + 1) 1 x₀
  let U : ℝ := q2 j * x₀ - T (j + 1) 0 x₀
  let N : ℕ := 4 ^ (j + 1 + 4 * j ^ 2)
  have hUL : U / q1 j = L / q1 j + (N : ℝ) := by
    dsimp only [U, L, N]; unfold q1
    have hadd := q48 (j + 1) 0 x₀
    grind
  let M_lo : ℤ := Int.floor (L / q1 j) - 1
  let M_hi : ℤ := Int.floor (U / q1 j) + 1
  have hcover : Ioc 0 1 \ q17 j x₀ ⊆ ⋃ m ∈ Finset.Icc M_lo M_hi, q12 j x₀ m := by
    intro t ht
    rcases ht with ⟨ht_Ioc, ht_ngood⟩
    set v := q2 j * x₀ - T (j + 1) t x₀
    have hv_lo : L ≤ v := by
      dsimp only [L, v]; linarith [q11 (j + 1) x₀ ht_Ioc.2]
    have hv_hi : v ≤ U := by
      dsimp only [U, v]; linarith [q11 (j + 1) x₀ ht_Ioc.1.le]
    let m₀ : ℤ := Int.floor (v / q1 j)
    have hm0_lo : (m₀ : ℝ) * q1 j ≤ v := by
      have := Int.floor_le (v / q1 j)
      exact (le_div_iff₀ hdj).mp this
    have hm0_hi : v < ((m₀ : ℝ) + 1) * q1 j := by
      have := Int.lt_floor_add_one (v / q1 j)
      exact (div_lt_iff₀ hdj).mp this
    have hm0_ge : Int.floor (L / q1 j) ≤ m₀ :=
      Int.floor_mono (div_le_div_of_nonneg_right hv_lo hdj.le)
    have hm0_le : m₀ ≤ Int.floor (U / q1 j) :=
      Int.floor_mono (div_le_div_of_nonneg_right hv_hi hdj.le)
    by_cases h1 : v ≤ (m₀ : ℝ) * q1 j + eta j
    · refine Set.mem_iUnion₂.mpr ⟨m₀ - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht_Ioc, ?_, ?_⟩
      · grind
      · push_cast; linarith
    · by_cases h2 : (m₀ : ℝ) * q1 j + q1 j / 4 - eta j ≤ v
      · refine Set.mem_iUnion₂.mpr ⟨m₀, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht_Ioc, h2, ?_⟩
        push_cast; linarith [q29 j]
      · exfalso
        exact ht_ngood ⟨ht_Ioc, m₀, by linarith, by linarith⟩
  have hcard : (Finset.Icc M_lo M_hi).card = N + 3 := by
    have hfl_U : Int.floor (U / q1 j) = Int.floor (L / q1 j) + (N : ℤ) := by simp_all
    have hsub : M_hi + 1 - M_lo = ((N + 3 : ℕ) : ℤ) := by omega
    rw [Int.card_Icc, hsub, Int.toNat_natCast]
  have hN_ge4 : 4 ≤ N := by grind
  have hbound_real : ((N + 3 : ℕ) : ℝ) * (2 * eta j) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    have hN3 : ((N + 3 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have : N + 3 ≤ 2 * N := by omega
      exact_mod_cast this
    have hmul_eq : 2 * (N : ℝ) * (2 * eta j) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
      dsimp only [N]; unfold eta q1
      push_cast
      have h42 : (4 : ℝ) ^ (j + 1 + 4 * j ^ 2) = 4 * (2 : ℝ) ^ (2 * j) * (4 : ℝ) ^ (4 * j ^ 2) := by
        rw [pow_add, pow_succ, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; ring
      have h23 : (2 : ℝ) ^ (3 * j + 6) = 64 * (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ j := by ring
      rw [h42, h23, show (1 / 2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ by rw [one_div, inv_pow]]
      grind
    have heta_nn : 0 ≤ 2 * eta j := by linarith [q29 j]
    nlinarith
  calc
    μ (Ioc 0 1 \ q17 j x₀)
        ≤ μ (⋃ m ∈ Finset.Icc M_lo M_hi, q12 j x₀ m) := measure_mono hcover
    _ ≤ ∑ m ∈ Finset.Icc M_lo M_hi, μ (q12 j x₀ m) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc M_lo M_hi, ENNReal.ofReal (2 * eta j) :=
      Finset.sum_le_sum fun m _ ↦ q42 j x₀ m
    _ = ((N + 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * eta j) := by aesop
    _ = ENNReal.ofReal (((N + 3 : ℕ) : ℝ) * (2 * eta j)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) := ENNReal.ofReal_le_ofReal hbound_real

lemma q50 (x₀ : ℝ) :
    ¬ (∀ᵐ t ∂(OMA.S_mo_77957.stieltjesSlice (T 0) (q6 0) (q11 0) x₀).measure,
      DifferentiableAt ℝ (T 0 t) x₀) := by
  set μ := (OMA.S_mo_77957.stieltjesSlice (T 0) (q6 0) (q11 0) x₀).measure
  intro hae
  have hzero : μ {t | ¬ DifferentiableAt ℝ (T 0 t) x₀} = 0 := ae_iff.mp hae
  have hgood_zero : μ (⋂ j : ℕ, q17 j x₀) = 0 :=
    measure_mono_null (fun t ht ↦ q28 (Set.mem_iInter.mp ht)) hzero
  have hsdiff_le : μ (Ioc 0 1 \ ⋂ j : ℕ, q17 j x₀) ≤ ENNReal.ofReal (1 / 2) := by
    have heq : Ioc 0 1 \ ⋂ j : ℕ, q17 j x₀ = ⋃ j : ℕ, (Ioc 0 1 \ q17 j x₀) := by aesop
    rw [heq]
    calc
      μ (⋃ j : ℕ, (Ioc 0 1 \ q17 j x₀))
          ≤ ∑' j : ℕ, μ (Ioc 0 1 \ q17 j x₀) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) :=
        ENNReal.tsum_le_tsum fun j ↦ q36 j x₀
      _ = ∑' j : ℕ, ENNReal.ofReal (1 / 4) * (2⁻¹ : ℝ≥0∞) ^ j := by
        refine tsum_congr fun j ↦ ?_
        have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by simp
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), hhalf]
      _ = ENNReal.ofReal (1 / 4) * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 / 4) * 2 := by simp
      _ = ENNReal.ofReal (1 / 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        ring
  have hIoc_one : μ (Ioc 0 1) = 1 := by
    rw [StieltjesFunction.measure_Ioc]
    have hadd := q48 0 0 x₀
    simp only [OMA.S_mo_77957.stieltjesSlice, zero_add, pow_zero] at hadd ⊢
    rw [hadd, add_sub_cancel_left, ENNReal.ofReal_one]
  have hcover : Ioc 0 1 ⊆ (⋂ j : ℕ, q17 j x₀) ∪ (Ioc 0 1 \ ⋂ j : ℕ, q17 j x₀) := fun t ht ↦ by grind
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := by
    calc
      (1 : ℝ≥0∞) = μ (Ioc 0 1) := hIoc_one.symm
      _ ≤ μ ((⋂ j : ℕ, q17 j x₀) ∪ (Ioc 0 1 \ ⋂ j : ℕ, q17 j x₀)) := measure_mono hcover
      _ ≤ μ (⋂ j : ℕ, q17 j x₀) + μ (Ioc 0 1 \ ⋂ j : ℕ, q17 j x₀) := measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal (1 / 2) := add_le_add hgood_zero.le hsdiff_le
      _ = ENNReal.ofReal (1 / 2) := zero_add _
  have hlt : ENNReal.ofReal (1 / 2) < 1 := by simp
  exact not_le_of_gt hlt hle

lemma q63 (t : ℝ) : LipschitzWith 1 (T 0 t) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  simpa [Real.dist_eq, abs_sub_comm] using q35 0 t x₂ x₁

end Counterexample77957

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77957.main) := by
  intro hmain
  have hae := hmain (Counterexample77957.T 0) (Counterexample77957.T 0)
    (Counterexample77957.q6 0) (Counterexample77957.q6 0)
    ⟨1, Counterexample77957.q63⟩ ⟨1, Counterexample77957.q63⟩
    (Counterexample77957.q11 0) (Counterexample77957.q11 0)
  have hfalse : ∀ᵐ x ∂(volume : Measure ℝ), False :=
    hae.mono fun x hx ↦ Counterexample77957.q50 x hx
  rw [MeasureTheory.ae_iff] at hfalse
  simp at hfalse
