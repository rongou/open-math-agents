import OMAStatements.S_arxiv_1811_05300
import Mathlib

open OMA.S_arxiv_1811_05300
open scoped Topology

private lemma freq_lower (n : ℕ) : (n : ℝ) + 1 ≤ frequency n := by
  unfold frequency
  push_cast
  have hp := Real.pi_gt_three
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma weight_nonneg (δ t : ℝ) (n : ℕ) : 0 ≤ heatWeight δ t n := by
  unfold heatWeight
  positivity

private lemma weight_bound {δ t : ℝ} (ha : 0 < t * δ) (n : ℕ) :
    heatWeight δ t n * frequency n ≤ (t * δ)⁻¹ * Real.exp (-(t * δ) * n) := by
  let a := t * δ
  let w := frequency n
  have hw : (n : ℝ) + 1 ≤ w := freq_lower n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hq : (n : ℝ) ≤ w ^ 2 - w := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr hw1)]
  have he : w ≤ a⁻¹ * Real.exp (a * w) := by
    rw [inv_mul_eq_div, le_div_iff₀ ha]
    linarith [Real.add_one_le_exp (a * w)]
  have hh : -(a * w ^ 2) + a * w ≤ -a * n := by
    nlinarith [mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hq)]
  change Real.exp (-(a) * w ^ 2) / 2 * w ≤ a⁻¹ * Real.exp (-a * n)
  calc
    _ ≤ Real.exp (-a * w ^ 2) * w := by
      apply mul_le_mul_of_nonneg_right _ hw0
      linarith [Real.exp_pos (-a * w ^ 2)]
    _ ≤ Real.exp (-a * w ^ 2) * (a⁻¹ * Real.exp (a * w)) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = a⁻¹ * Real.exp (-(a * w ^ 2) + a * w) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (inv_nonneg.mpr ha.le)

private lemma kernel_deriv {δ t : ℝ} (ha : 0 < t * δ) (g dg c : ℝ → ℝ)
    (hg : ∀ z, HasDerivAt g (dg z) z) (bg : ∀ z, |g z| ≤ 1)
    (bdg : ∀ z, |dg z| ≤ 1) (bc : ∀ z, |c z| ≤ 1) (p q : ℝ) :
    HasDerivAt (fun z => ∑' n : ℕ, heatWeight δ t n * c (frequency n * p) * g (frequency n * z))
      (∑' n : ℕ, heatWeight δ t n * c (frequency n * p) * (dg (frequency n * q) * frequency n)) q := by
  let a := t * δ
  let A := fun n => heatWeight δ t n * c (frequency n * p)
  let f := fun (n : ℕ) z => A n * g (frequency n * z)
  let d := fun (n : ℕ) z => A n * (dg (frequency n * z) * frequency n)
  let u := fun n : ℕ => a⁻¹ * Real.exp (-a * n)
  have hu : Summable u := by
    have h : Summable (fun n : ℕ => Real.exp (-a) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
    simpa only [← Real.exp_nat_mul, mul_comm (a := (_ : ℝ)) (b := -a)] using h.mul_left a⁻¹
  have hw (n : ℕ) : 1 ≤ frequency n := by
    linarith [freq_lower n, Nat.cast_nonneg (α := ℝ) n]
  have hA (n : ℕ) : |A n| ≤ heatWeight δ t n := by
    dsimp [A]
    rw [abs_mul, abs_of_nonneg (weight_nonneg δ t n)]
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (bc _) (weight_nonneg δ t n))
  have hf (n : ℕ) (z : ℝ) : HasDerivAt (f n) (d n z) z := by
    exact ((hg _).comp z ((hasDerivAt_id z).const_mul (frequency n))).const_mul (A n) |>.congr_deriv (by simp [d])
  have hd (n : ℕ) (z : ℝ) : ‖d n z‖ ≤ u n := by
    dsimp [d]
    simp only [abs_mul, abs_of_nonneg (by linarith [hw n] : 0 ≤ frequency n)]
    calc
      _ ≤ heatWeight δ t n * (1 * frequency n) :=
        mul_le_mul (hA n) (mul_le_mul_of_nonneg_right (bdg _) (by linarith [hw n]))
          (mul_nonneg (abs_nonneg _) (by linarith [hw n])) (weight_nonneg δ t n)
      _ = heatWeight δ t n * frequency n := by ring
      _ ≤ _ := weight_bound ha n
  have hs (z : ℝ) : Summable (fun n => f n z) := by
    apply Summable.of_norm_bounded hu
    intro n
    dsimp [f]
    rw [abs_mul]
    calc
      _ ≤ |A n| * 1 := mul_le_mul_of_nonneg_left (bg _) (abs_nonneg _)
      _ ≤ heatWeight δ t n * 1 := mul_le_mul_of_nonneg_right (hA n) (by positivity)
      _ ≤ heatWeight δ t n * frequency n := by
        simpa using mul_le_mul_of_nonneg_left (hw n) (weight_nonneg δ t n)
      _ ≤ _ := weight_bound ha n
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_univ isPreconnected_univ
    (fun n z _ => hf n z) (fun n z _ => hd n z) (Set.mem_univ q) (hs q) (Set.mem_univ q)

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  have ha := mul_pos ht hδ
  have sinD := fun p q c bc => kernel_deriv ha Real.sin Real.cos c Real.hasDerivAt_sin Real.abs_sin_le_one Real.abs_cos_le_one bc p q
  have cosD := fun p q c bc => kernel_deriv ha Real.cos (fun z => -Real.sin z) c Real.hasDerivAt_cos Real.abs_cos_le_one (by simp [Real.abs_sin_le_one]) bc p q
  have h1 := sinD y x Real.sin Real.abs_sin_le_one
  have h2 := cosD x y Real.cos Real.abs_cos_le_one
  have h3 := cosD y x Real.cos Real.abs_cos_le_one
  have h4 := sinD x y Real.sin Real.abs_sin_le_one
  have E (g : ℝ → ℝ) (p : ℝ) : (fun z => kernel g δ t z p) =
      (fun z => ∑' n : ℕ, heatWeight δ t n * g (frequency n * p) * g (frequency n * z)) := by
    funext z
    unfold kernel
    congr 1
    funext n
    ring
  have R (g : ℝ → ℝ) (p : ℝ) : (fun z => kernel g δ t p z) =
      (fun z => ∑' n : ℕ, heatWeight δ t n * g (frequency n * p) * g (frequency n * z)) := rfl
  constructor
  · rw [E Real.sin y, h1.deriv]
    rw [R Real.cos x]
    have hh := h2.deriv
    rw [hh, ← tsum_neg]
    congr 1
    funext n
    ring
  · rw [E Real.cos y, h3.deriv]
    rw [R Real.sin x]
    have hh := h4.deriv
    rw [hh, ← tsum_neg]
    congr 1
    funext n
    ring
