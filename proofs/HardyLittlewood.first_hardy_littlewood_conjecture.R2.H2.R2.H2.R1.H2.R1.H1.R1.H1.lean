import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1: Discrete Parseval Reduction of the Ternary Boundary Sum

This reduction resolves the boundary frequency (`ξ₁ = 0` or `ξ₂ = 0`) sum of the 2D discrete
ternary Fourier expansion in `R2.H2.R2.H2.R1.H2.R1.H1.R1.H1` into two clean ingredients:
- `H1`: **Zero-frequency vanishing** (PNT in arithmetic progressions): for every `W > 0`,
  `r : ZMod W`, and `c : ℕ` with `IsUnit (r + c)`, the normalized balanced sum
  `(1 / N) * ∑_{1 ≤ n ≤ N, n ≡ r (mod W)} ((W.totient / W) * Λ(n + c) - 1)` tends to `0`.
- `H2`: **Unconditional `O(1)` upper bound on pairwise correlations** (Selberg/Brun sieve):
  for every valid `m` and `i₁ ≠ i₂`, eventually in `s`, for every surviving `r : ZMod W`,
  the normalized pairwise correlation `|(W / N) * ∑_{n ≡ r (mod W)} f_{i₁}(n) * f_{i₂}(n)|`
  is eventually bounded by a constant `C > 0`.

Inside this file we apply `discrete_parseval` to evaluate the two 1D boundary sums in terms of
pairwise correlations and the zero-frequency sums `E i 0`, showing `H1 → H2 → parent.H1`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- Vanishing of the zero-frequency (`ξ = 0`) balanced `W`-tricked exponential sum on every
arithmetic progression `n ≡ r (mod W)` with `r + c` a unit modulo `W`. -/
def H1 : Prop :=
  ∀ (W : ℕ), 0 < W → ∀ (r : ZMod W) (c : ℕ), IsUnit (r + (c : ZMod W)) →
    Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + c) - 1))
      atTop (𝓝 0)

/-- Unconditional `O(1)` upper bound (Selberg/Brun sieve) on pairwise balanced `W`-tricked
von Mangoldt correlations on every surviving residue class `r : ZMod W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁) - 1) *
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1)| ≤ C

/- ### Part 1: Parseval evaluation of the 1D boundary sums -/

lemma sum_Ico_eq_sum_range_sub_zero {α : Type*} [AddCommGroup α] (N : ℕ) (g : ℕ → α) :
    ∑ ξ ∈ Finset.Ico 1 (N + 1), g ξ = (∑ ξ ∈ Finset.range (N + 1), g ξ) - g 0 := by
  have hset : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  abel

lemma parseval_sum_eq (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 N) (f g : ℕ → ℝ) :
    ∑ ξ ∈ Finset.range (N + 1),
      (∑ n ∈ A, (f n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      starRingEnd ℂ
        (∑ n ∈ A, (g n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
    ((N + 1 : ℕ) : ℂ) * ((∑ n ∈ A, f n * g n : ℝ) : ℂ) := by
  have hM0 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hpars := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.discrete_parseval
    N A hA f g
  rw [hpars, ← mul_assoc, mul_one_div_cancel hM0, one_mul]

/- ### Part 2: Main reduction theorem -/

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 ε hε
  have h23_bd := hH2 m hzero heven hinj hlocal i₂ i₃ h23
  have h13_bd := hH2 m hzero heven hinj hlocal i₁ i₃ h13
  filter_upwards [h23_bd, h13_bd] with s hs23 hs13
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  obtain ⟨C₂₃, hC₂₃, hN23⟩ := hs23 r hr
  obtain ⟨C₁₃, hC₁₃, hN13⟩ := hs13 r hr
  have ht1 := hH1 W hWpos r (m i₁) (hr i₁)
  have ht2 := hH1 W hWpos r (m i₂) (hr i₂)
  have ht3 := hH1 W hWpos r (m i₃) (hr i₃)
  have h1_small : ∀ᶠ N : ℕ in atTop,
      |(1 / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1)| < ε / (3 * C₂₃) := by
    have h := Metric.tendsto_nhds.mp ht1 (ε / (3 * C₂₃)) (by positivity)
    filter_upwards [h] with N hN
    simpa [Real.dist_eq] using hN
  have h2_small : ∀ᶠ N : ℕ in atTop,
      |(1 / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1)| < ε / (3 * C₁₃) := by
    have h := Metric.tendsto_nhds.mp ht2 (ε / (3 * C₁₃)) (by positivity)
    filter_upwards [h] with N hN
    simpa [Real.dist_eq] using hN
  have hcubic :
      Tendsto (fun N : ℕ =>
        (W : ℝ) *
          ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1)) *
          ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1)) *
          ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1)))
        atTop (𝓝 0) := by
    simpa using (((ht2.const_mul (W : ℝ)).mul ht1).mul ht3)
  have h3_small : ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) *
        ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1)) *
        ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1)) *
        ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1))| < ε / 3 := by
    have h := Metric.tendsto_nhds.mp hcubic (ε / 3) (by positivity)
    filter_upwards [h] with N hN
    simpa [Real.dist_eq] using hN
  filter_upwards [eventually_gt_atTop 0, hN23, hN13, h1_small, h2_small, h3_small] with
    N hN0 h23N h13N h1N h2N h3N
  set A : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set f : Fin (k + 2) → ℕ → ℝ := fun i n =>
    (W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1
  set E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
    ∑ n ∈ A, (f i n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  set S₁ : ℝ := ∑ n ∈ A, f i₁ n
  set S₂ : ℝ := ∑ n ∈ A, f i₂ n
  set S₃ : ℝ := ∑ n ∈ A, f i₃ n
  set P₂₃ : ℝ := ∑ n ∈ A, f i₂ n * f i₃ n
  set P₁₃ : ℝ := ∑ n ∈ A, f i₁ n * f i₃ n
  have hE0 : ∀ i : Fin (k + 2), E i 0 = ((∑ n ∈ A, f i n : ℝ) : ℂ) := by
    intro i
    simp [E]
  have hE0_1 : E i₁ 0 = (S₁ : ℂ) := hE0 i₁
  have hE0_2 : E i₂ 0 = (S₂ : ℂ) := hE0 i₂
  have hE0_3 : E i₃ 0 = (S₃ : ℂ) := hE0 i₃
  have hsum1 :
      ∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) =
        (S₁ : ℂ) * (((N + 1 : ℕ) : ℂ) * (P₂₃ : ℂ)) := by
    have hfactor :
        ∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) =
          E i₁ 0 * ∑ ξ₂ ∈ Finset.range (N + 1), E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ₂ _
      ring
    rw [hfactor, hE0_1, parseval_sum_eq N A (Finset.filter_subset _ _) (f i₂) (f i₃)]
  have hsum2 :
      ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁) =
        (S₂ : ℂ) * (((N + 1 : ℕ) : ℂ) * (P₁₃ : ℂ) - (S₁ : ℂ) * (S₃ : ℂ)) := by
    have hfactor :
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁) =
          E i₂ 0 * ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * starRingEnd ℂ (E i₃ ξ₁) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ₁ _
      ring
    rw [hfactor, hE0_2, sum_Ico_eq_sum_range_sub_zero N (fun ξ₁ => E i₁ ξ₁ * starRingEnd ℂ (E i₃ ξ₁)),
      parseval_sum_eq N A (Finset.filter_subset _ _) (f i₁) (f i₃), hE0_1, hE0_3,
      Complex.conj_ofReal]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hN1c : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  set q : ℝ := (N : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    exact (div_le_one (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).mpr
      (by exact_mod_cast Nat.le_succ N)
  have hq2_0 : 0 ≤ q ^ 2 := by positivity
  have hq2_1 : q ^ 2 ≤ 1 := by nlinarith
  set T₁ : ℝ := q * ((1 / (N : ℝ)) * S₁) * ((W : ℝ) / (N : ℝ) * P₂₃)
  set T₂ : ℝ := q * ((1 / (N : ℝ)) * S₂) * ((W : ℝ) / (N : ℝ) * P₁₃)
  set T₃ : ℝ := q ^ 2 * ((W : ℝ) * ((1 / (N : ℝ)) * S₂) * ((1 / (N : ℝ)) * S₁) * ((1 / (N : ℝ)) * S₃))
  have hdecomp :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        (∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) +
         ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁)) =
      ((T₁ + T₂ - T₃ : ℝ) : ℂ) := by
    rw [hsum1, hsum2]
    dsimp only [T₁, T₂, T₃, q]
    push_cast
    field_simp [hNc, hN1c]
    ring
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
    (∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) +
     ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁))‖ < ε
  rw [hdecomp, Complex.norm_real, Real.norm_eq_abs]
  have hT1 : |T₁| < ε / 3 := by
    dsimp only [T₁]
    rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    calc
      q * |(1 / (N : ℝ)) * S₁| * |(W : ℝ) / (N : ℝ) * P₂₃|
          ≤ 1 * |(1 / (N : ℝ)) * S₁| * C₂₃ := by
            have hleft : q * |(1 / (N : ℝ)) * S₁| ≤ 1 * |(1 / (N : ℝ)) * S₁| :=
              mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
            exact mul_le_mul hleft h23N (abs_nonneg _) (by positivity)
      _ = |(1 / (N : ℝ)) * S₁| * C₂₃ := by ring
      _ < (ε / (3 * C₂₃)) * C₂₃ := mul_lt_mul_of_pos_right h1N hC₂₃
      _ = ε / 3 := by field_simp [hC₂₃.ne']
  have hT2 : |T₂| < ε / 3 := by
    dsimp only [T₂]
    rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    calc
      q * |(1 / (N : ℝ)) * S₂| * |(W : ℝ) / (N : ℝ) * P₁₃|
          ≤ 1 * |(1 / (N : ℝ)) * S₂| * C₁₃ := by
            have hleft : q * |(1 / (N : ℝ)) * S₂| ≤ 1 * |(1 / (N : ℝ)) * S₂| :=
              mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
            exact mul_le_mul hleft h13N (abs_nonneg _) (by positivity)
      _ = |(1 / (N : ℝ)) * S₂| * C₁₃ := by ring
      _ < (ε / (3 * C₁₃)) * C₁₃ := mul_lt_mul_of_pos_right h2N hC₁₃
      _ = ε / 3 := by field_simp [hC₁₃.ne']
  have hT3 : |T₃| < ε / 3 := by
    dsimp only [T₃]
    rw [abs_mul, abs_of_nonneg hq2_0]
    calc
      q ^ 2 * |(W : ℝ) * ((1 / (N : ℝ)) * S₂) * ((1 / (N : ℝ)) * S₁) * ((1 / (N : ℝ)) * S₃)|
          ≤ 1 * |(W : ℝ) * ((1 / (N : ℝ)) * S₂) * ((1 / (N : ℝ)) * S₁) * ((1 / (N : ℝ)) * S₃)| :=
            mul_le_mul_of_nonneg_right hq2_1 (abs_nonneg _)
      _ = |(W : ℝ) * ((1 / (N : ℝ)) * S₂) * ((1 / (N : ℝ)) * S₁) * ((1 / (N : ℝ)) * S₃)| := one_mul _
      _ < ε / 3 := h3N
  have htri : |T₁ + T₂ - T₃| ≤ |T₁| + |T₂| + |T₃| := by
    linarith [abs_sub (T₁ + T₂) T₃, abs_add_le T₁ T₂]
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1


namespace OMACombCase1

-- Port of proofs/HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H1.lean by its author onto the identical hypothesis statement of this step.
-- Step: HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H1.R1.H1
-- Proves vanishing of the zero-frequency balanced W-tricked exponential sum
-- via PNT in arithmetic progressions (OMAPNT.tendsto_psiAP).
section kitPNT
/-!
# Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib
Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.
* `RI_pole`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `newman` / `newman_real`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `taub`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `tendsto_psiAP`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `tendsto_psi_div`, `tendsto_theta_div`, `tendsto_primeCounting_div`,
  `primeCounting_isEquivalent`, `tendsto_primeCounting_nat`: the PNT.
-/
open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval
namespace OMAPNT
/-! ## Rectangle integrals -/
/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))
theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this
theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity
theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring
theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring
theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)
theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)
theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring
/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1
theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)
theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring
theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring
theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]
theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring
theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]
theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring
/-! ## Newman's analytic theorem, Mellin form -/
/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)
/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)
section analytic
variable {a : ℝ → ℝ} {B : ℝ}
theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)
theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)
theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))
theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring
theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]
theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith
theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring
theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]
theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]
theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp
  exact hm.comp z differentiableAt_id.neg
end analytic
/-! ## Kernel estimates -/
/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)
theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]
theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop
theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring
theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz
theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]
theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring
theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith
/-! ## Newman's contour estimate -/
theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable
theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable
theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this
theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this
theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this
theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith
section core
variable {a : ℝ → ℝ} {B : ℝ}
theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  -- integrability
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  -- decomposition
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  -- pointwise bounds
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  -- integral bounds
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith
end core
section newmanthm
variable {a : ℝ → ℝ} {B : ℝ}
/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]
/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]
end newmanthm
section tauberian
theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  -- upper bound
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  -- lower bound
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith
end tauberian
section application
open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter
variable {q : ℕ}
/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k
theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k
theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k
theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k
theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor
theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le
theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith
theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const
variable [NeZero q]
/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}
theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const
theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)
theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)
theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _
theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1
theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring
/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))
end application
end OMAPNT
end kitPNT
theorem HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_case1Proof :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  have hAP : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.H1 := by
    intro W hW a ha
    have : NeZero W := ⟨hW.ne'⟩
    have hT : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW).ne'
    have h := ((OMAPNT.tendsto_psiAP a ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (W.totient : ℝ)
    rw [mul_inv_cancel₀ hT] at h
    refine h.congr' ?_
    filter_upwards with N
    simp only [Function.comp_apply, OMAPNT.psiAP, Nat.floor_natCast, OMAPNT.Icc_one_eq_Ioc_zero,
      ArithmeticFunction.vonMangoldt.residueClass, Set.indicator, Set.mem_setOf_eq,
      Finset.sum_filter, mul_div_assoc, div_mul_eq_mul_div]
  intro W hW r c hu
  have hWne : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have h1 := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.tendsto_shift_psiAP
    hAP W hW r c hu
  have h2 := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.tendsto_residue_class_density
    W hW r
  have hsub := (h1.sub h2).const_mul (1 / (W : ℝ))
  rw [sub_self, mul_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards with N
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp [hWne]
end OMACombCase1


namespace OMACombCase2


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1: Selberg Sieve Split for Pairwise Correlations

This reduction splits the unconditional `O(1)` pairwise correlation bound `parent.H2` into two
clean ingredients by expanding `(Λ_W(n + m i₁) - 1) * (Λ_W(n + m i₂) - 1)` and separating prime
pairs from prime-power and linear contributions:
- `H1`: Unconditional `O(1)` bound on the prime-power and linear contributions.
- `H2`: Selberg sieve upper bound on shifted prime pairs in residue classes:
  `(W / N) * (log (N + 2)) ^ 2 * #{n ∈ (0, N] : n ≡ r (mod W), n + m i₁ prime, n + m i₂ prime} ≤ C`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology

/-- Unconditional `O(1)` upper bound on the prime-power and linear contributions to the pairwise
balanced `W`-tricked von Mangoldt correlation on every surviving residue class `r : ZMod W`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
           else ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁)) *
                ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂)))| +
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (-((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁)) -
           ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂)) + 1)| ≤ C

/-- Selberg sieve upper bound for shifted prime pairs in arithmetic progressions modulo `W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
        (((Finset.Ioc 0 N).filter (fun n : ℕ =>
          (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) ≤ C

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ h12
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ h12
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ h12
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  obtain ⟨C₁, hC₁, hN₁⟩ := hs1 r hr
  obtain ⟨C₂, hC₂, hN₂⟩ := hs2 r hr
  refine ⟨C₁ + 4 * C₂, by positivity, ?_⟩
  filter_upwards [hN₁, hN₂, eventually_ge_atTop (max (m i₁) (m i₂)), eventually_gt_atTop 0] with
    N h1N h2N hNmax hN0
  set A : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW0 : 0 ≤ cW := by positivity
  have hcW1 : cW ≤ 1 := by
    dsimp only [cW]
    exact (div_le_one (by exact_mod_cast hWpos)).mpr (by exact_mod_cast Nat.totient_le W)
  have hWN0 : 0 ≤ (W : ℝ) / (N : ℝ) := by positivity
  set S_pr : ℝ :=
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
      (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
        (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
      else 0)
  set S_pp : ℝ :=
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
      (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
      else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂)))
  set S_lin : ℝ :=
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
      (-(cW * vonMangoldt (n + m i₁)) - (cW * vonMangoldt (n + m i₂)) + 1)
  have hsplit :
      (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
        (cW * vonMangoldt (n + m i₁) - 1) * (cW * vonMangoldt (n + m i₂) - 1) =
      S_pr + S_pp + S_lin := by
    dsimp only [S_pr, S_pp, S_lin]
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> ring
  have hSpr0 : 0 ≤ S_pr := by
    dsimp only [S_pr]
    apply mul_nonneg hWN0
    apply Finset.sum_nonneg
    intro n _
    split_ifs
    · exact mul_nonneg (mul_nonneg hcW0 vonMangoldt_nonneg) (mul_nonneg hcW0 vonMangoldt_nonneg)
    · exact le_rfl
  have hlog_bd : ∀ (n c : ℕ), n ∈ A → c ≤ N →
      cW * vonMangoldt (n + c) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    intro n c hn hc
    have hn_mem : n ∈ Finset.Ioc 0 N := (Finset.mem_filter.mp hn).1
    have hn0 : 0 < n := (Finset.mem_Ioc.mp hn_mem).1
    have hnN : n ≤ N := (Finset.mem_Ioc.mp hn_mem).2
    have hpos : (0 : ℝ) < ((n + c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + c)
    have hle_sq : ((n + c : ℕ) : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by
      have h1 : (n + c : ℕ) ≤ 2 * N := by omega
      have h2 : ((n + c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h1
      nlinarith
    have hlog_le : Real.log ((n + c : ℕ) : ℝ) ≤ 2 * Real.log ((N : ℝ) + 2) := by
      calc
        Real.log ((n + c : ℕ) : ℝ)
            ≤ Real.log (((N : ℝ) + 2) ^ 2) := Real.log_le_log hpos hle_sq
        _ = 2 * Real.log ((N : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    have hL_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    calc
      cW * vonMangoldt (n + c)
          ≤ 1 * vonMangoldt (n + c) := mul_le_mul_of_nonneg_right hcW1 vonMangoldt_nonneg
      _ = vonMangoldt (n + c) := one_mul _
      _ ≤ Real.log ((n + c : ℕ) : ℝ) := vonMangoldt_le_log
      _ ≤ 2 * Real.log ((N : ℝ) + 2) := hlog_le
  have hSpr_le : S_pr ≤ 4 * C₂ := by
    dsimp only [S_pr]
    have hL_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hsum_le :
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
            (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
          else 0) ≤
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
            4 * (Real.log ((N : ℝ) + 2)) ^ 2
          else 0) := by
      apply Finset.sum_le_sum
      intro n hn
      split_ifs
      · have h1b := hlog_bd n (m i₁) hn (le_trans (le_max_left _ _) hNmax)
        have h2b := hlog_bd n (m i₂) hn (le_trans (le_max_right _ _) hNmax)
        have hnn1 : 0 ≤ cW * vonMangoldt (n + m i₁) := mul_nonneg hcW0 vonMangoldt_nonneg
        have hnn2 : 0 ≤ cW * vonMangoldt (n + m i₂) := mul_nonneg hcW0 vonMangoldt_nonneg
        calc
          (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
              ≤ (2 * Real.log ((N : ℝ) + 2)) * (2 * Real.log ((N : ℝ) + 2)) :=
            mul_le_mul h1b h2b hnn2 (by positivity)
          _ = 4 * (Real.log ((N : ℝ) + 2)) ^ 2 := by ring
      · exact le_rfl
    have hsum_eq :
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
            4 * (Real.log ((N : ℝ) + 2)) ^ 2
          else 0) =
        4 * (Real.log ((N : ℝ) + 2)) ^ 2 *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      dsimp only [A]
      rw [Finset.filter_filter]
    calc
      (W : ℝ) / (N : ℝ) *
          ∑ n ∈ A,
            (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
              (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
            else 0)
          ≤ (W : ℝ) / (N : ℝ) *
              (4 * (Real.log ((N : ℝ) + 2)) ^ 2 *
                (((Finset.Ioc 0 N).filter (fun n : ℕ =>
                  (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ)) := by
            rw [← hsum_eq]
            exact mul_le_mul_of_nonneg_left hsum_le hWN0
      _ = 4 * ((W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
            (((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ)) := by ring
      _ ≤ 4 * C₂ := by linarith
  have htri : |S_pr + S_pp + S_lin| ≤ |S_pr| + |S_pp| + |S_lin| := by
    linarith [abs_add_le (S_pr + S_pp) S_lin, abs_add_le S_pr S_pp]
  rw [hsplit]
  rw [abs_of_nonneg hSpr0] at htri
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1



/-!
# Step H1 of HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1

The prime-power part and the linear part of the pairwise `W`-tricked correlation are `O(1)`:
for fixed `W`, `r` and shifts the bound may depend on them. The linear part is at most
`(W / N) (#S + ψ(N + m₁) + ψ(N + m₂))`, bounded by Chebyshev's `ψ x ≤ (log 4 + 4) x`. A term of
the prime-power part vanishes unless `n + m₁` or `n + m₂` is a prime power that is not prime, so
the part is at most `(W / N) · 2 log X (ψ X - θ X)` with `X = N + m₁ + m₂`; Mathlib's
`ψ X - θ X ≤ 2 √X log X` and `log X ≤ 4 X^(1/4)` give `log X (ψ X - θ X) ≤ 32 X`.
-/

namespace OMAHLpp

open Finset Real Chebyshev
open ArithmeticFunction hiding log

/-- A shifted sum of `Λ` over `n ∈ S ⊆ (0, N]` restricted to a predicate on the shifted value is at
most the sum of `Λ` over `(0, N + M]` restricted to the same predicate, for `m ≤ M`. -/
theorem shift_le (S : Finset ℕ) (N m M : ℕ) (hS : S ⊆ Finset.Ioc 0 N) (hm : m ≤ M)
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ n ∈ S.filter (fun n => p (n + m)), (Λ (n + m) : ℝ) ≤
      ∑ j ∈ (Finset.Ioc 0 (N + M)).filter p, (Λ j : ℝ) := by
  calc ∑ n ∈ S.filter (fun n => p (n + m)), (Λ (n + m) : ℝ)
      = ∑ j ∈ (S.filter (fun n => p (n + m))).map (addRightEmbedding m), (Λ j : ℝ) := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ j ∈ (Finset.Ioc 0 (N + M)).filter p, (Λ j : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨n, hn, rfl⟩ := Finset.mem_map.1 hj
          rw [Finset.mem_filter] at hn
          have h1 := hS hn.1
          rw [Finset.mem_Ioc] at h1
          rw [Finset.mem_filter, Finset.mem_Ioc]
          simp only [addRightEmbedding_apply]
          exact ⟨⟨by omega, by omega⟩, hn.2⟩
        · intro j _ _; exact vonMangoldt_nonneg

/-- `log X · (ψ X - θ X) ≤ 32 X` for `X ≥ 1`. -/
theorem log_mul_psi_sub_theta_le {X : ℝ} (hX : 1 ≤ X) : log X * (ψ X - θ X) ≤ 32 * X := by
  have hL : 0 ≤ log X := log_nonneg hX
  have hD : ψ X - θ X ≤ 2 * √X * log X := psi_sub_theta_le hX
  have hD0 : 0 ≤ ψ X - θ X := sub_nonneg.2 (theta_le_psi X)
  have h4 : log X ≤ X ^ (1 / 4 : ℝ) / (1 / 4) := log_le_rpow_div (by linarith) (by norm_num)
  have ht0 : 0 ≤ X ^ (1 / 4 : ℝ) := rpow_nonneg (by linarith) _
  have hts : (X ^ (1 / 4 : ℝ)) ^ 2 = √X := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), sqrt_eq_rpow]; norm_num
  have hs0 : 0 ≤ √X := sqrt_nonneg X
  have hss : √X * √X = X := mul_self_sqrt (by linarith)
  have hL4 : log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have : X ^ (1 / 4 : ℝ) / (1 / 4) = 4 * X ^ (1 / 4 : ℝ) := by ring
    linarith
  have hL2 : log X * log X ≤ 16 * √X := by
    have := mul_le_mul hL4 hL4 hL (by positivity)
    nlinarith [hts]
  calc log X * (ψ X - θ X) ≤ log X * (2 * √X * log X) := mul_le_mul_of_nonneg_left hD hL
    _ = 2 * √X * (log X * log X) := by ring
    _ ≤ 2 * √X * (16 * √X) := mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = 32 * (√X * √X) := by ring
    _ = 32 * X := by rw [hss]

end OMAHLpp

open Finset Real Chebyshev in
open ArithmeticFunction hiding log in
open scoped ArithmeticFunction.vonMangoldt in
theorem HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_case1Proof :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k m _ _ _ _ i₁ i₂ _
  refine Filter.Eventually.of_forall (fun s => ?_)
  intro W r _
  have hW0 : 0 < W := by
    show 0 < 2 * ∏ q ∈ s, (q : ℕ)
    have : 0 < ∏ q ∈ s, (q : ℕ) := Finset.prod_pos (fun q _ => q.2.1.pos)
    omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  set a : ℝ := (W.totient : ℝ) / (W : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hWr]; exact_mod_cast Nat.totient_le W
  set m₁ := m i₁
  set m₂ := m i₂
  set M := m₁ + m₂ with hM
  set c0 : ℝ := Real.log 4 + 4 with hc0
  have hc0p : 0 < c0 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    rw [hc0]; linarith
  refine ⟨W * (c0 * (2 + 2 * M) + 1) + 64 * W * (1 + M) + 1, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r) with hS
  have hSsub : S ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hScard : (S.card : ℝ) ≤ N := by
    have := Finset.card_le_card hSsub
    rw [Nat.card_Ioc] at this
    exact_mod_cast (by omega : S.card ≤ N)
  have hXge : (1 : ℝ) ≤ ((N + M : ℕ) : ℝ) := by
    have : 1 ≤ N + M := by omega
    exact_mod_cast this
  -- the shifted sums of `Λ`
  have hpsi : ∀ m' : ℕ, m' ≤ M → ∑ n ∈ S, (Λ (n + m') : ℝ) ≤ c0 * (N + M) := by
    intro m' hm'
    have h := OMAHLpp.shift_le S N m' M hSsub hm' (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    have hpsi' : ψ ((N + M : ℕ) : ℝ) ≤ c0 * ((N + M : ℕ) : ℝ) :=
      psi_le_const_mul_self (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast] at hpsi'
    push_cast at hpsi'
    linarith
  have hnp : ∀ m' : ℕ, m' ≤ M →
      ∑ n ∈ S.filter (fun n => ¬ (n + m').Prime), (Λ (n + m') : ℝ) ≤
        ψ ((N + M : ℕ) : ℝ) - θ ((N + M : ℕ) : ℝ) := by
    intro m' hm'
    have h := OMAHLpp.shift_le S N m' M hSsub hm' (fun j => ¬ j.Prime)
    rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    exact h
  have hkey := OMAHLpp.log_mul_psi_sub_theta_le hXge
  set L := Real.log ((N + M : ℕ) : ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hXge
  set D := ψ ((N + M : ℕ) : ℝ) - θ ((N + M : ℕ) : ℝ) with hDdef
  have h32 : (32 : ℝ) * ((N + M : ℕ) : ℝ) = 32 * ((N : ℝ) + M) := by push_cast; ring
  -- the linear part
  have hlin : |(W : ℝ) / (N : ℝ) * ∑ n ∈ S, (-(a * (Λ (n + m₁) : ℝ)) - a * (Λ (n + m₂) : ℝ) + 1)|
      ≤ W * (c0 * (2 + 2 * M) + 1) := by
    have h1 : |∑ n ∈ S, (-(a * (Λ (n + m₁) : ℝ)) - a * (Λ (n + m₂) : ℝ) + 1)| ≤
        ∑ n ∈ S, ((Λ (n + m₁) : ℝ) + (Λ (n + m₂) : ℝ) + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      have e1 : 0 ≤ (Λ (n + m₁) : ℝ) := vonMangoldt_nonneg
      have e2 : 0 ≤ (Λ (n + m₂) : ℝ) := vonMangoldt_nonneg
      rw [abs_le]
      constructor <;> nlinarith
    have h2 : ∑ n ∈ S, ((Λ (n + m₁) : ℝ) + (Λ (n + m₂) : ℝ) + 1) ≤
        c0 * (N + M) + c0 * (N + M) + N := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have := hpsi m₁ (by omega)
      have := hpsi m₂ (by omega)
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ W / N)]
    have h3 : (W : ℝ) / N * |∑ n ∈ S, (-(a * (Λ (n + m₁) : ℝ)) - a * (Λ (n + m₂) : ℝ) + 1)| ≤
        (W : ℝ) / N * (c0 * (N + M) + c0 * (N + M) + N) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have h4 : (W : ℝ) / N * (c0 * (N + M) + c0 * (N + M) + N) ≤ W * (c0 * (2 + 2 * M) + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      have hMr : (0 : ℝ) ≤ M := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hNr (by positivity : (0 : ℝ) ≤ W * c0 * M)]
    linarith
  -- the prime-power part
  have hpp : |(W : ℝ) / (N : ℝ) * ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
      else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ)))| ≤ 64 * W * (1 + M) := by
    have hterm : ∀ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) ≤
        (if ¬ (n + m₁).Prime then (Λ (n + m₁) : ℝ) else 0) * L +
        (if ¬ (n + m₂).Prime then (Λ (n + m₂) : ℝ) else 0) * L := by
      intro n hn
      have hn' := hSsub hn
      rw [Finset.mem_Ioc] at hn'
      have e1 : 0 ≤ (Λ (n + m₁) : ℝ) := vonMangoldt_nonneg
      have e2 : 0 ≤ (Λ (n + m₂) : ℝ) := vonMangoldt_nonneg
      have l1 : (Λ (n + m₁) : ℝ) ≤ L := by
        refine vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (by omega : 0 < n + m₁)) ?_)
        exact_mod_cast (by omega : n + m₁ ≤ N + M)
      have l2 : (Λ (n + m₂) : ℝ) ≤ L := by
        refine vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (by omega : 0 < n + m₂)) ?_)
        exact_mod_cast (by omega : n + m₂ ≤ N + M)
      have hprod : (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ)) ≤
          (Λ (n + m₁) : ℝ) * (Λ (n + m₂) : ℝ) := by
        have : a * a ≤ 1 := by nlinarith
        nlinarith [mul_nonneg e1 e2]
      by_cases hA : (n + m₁).Prime <;> by_cases hB : (n + m₂).Prime
      · rw [if_pos ⟨hA, hB⟩, if_neg (not_not.2 hA), if_neg (not_not.2 hB)]
        simp
      · rw [if_neg (fun h => hB h.2), if_neg (not_not.2 hA), if_pos hB]
        nlinarith [mul_le_mul_of_nonneg_left l1 e2]
      · rw [if_neg (fun h => hA h.1), if_pos hA, if_neg (not_not.2 hB)]
        nlinarith [mul_le_mul_of_nonneg_left l2 e1]
      · rw [if_neg (fun h => hA h.1), if_pos hA, if_pos hB]
        nlinarith [mul_le_mul_of_nonneg_left l2 e1, mul_nonneg e2 hL0]
    have hsum0 : 0 ≤ ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) := by
      refine Finset.sum_nonneg fun n _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg ha0 vonMangoldt_nonneg) (mul_nonneg ha0 vonMangoldt_nonneg)
    have hsum : ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) ≤ 64 * (N + M) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter,
        ← Finset.sum_filter]
      have h1 := hnp m₁ (by omega)
      have h2 := hnp m₂ (by omega)
      have h3 : ∀ x y : ℝ, x ≤ D → y ≤ D → x * L + y * L ≤ 64 * (N + M) := by
        intro x y hx hy
        have hx' := mul_le_mul_of_nonneg_right hx hL0
        have hy' := mul_le_mul_of_nonneg_right hy hL0
        have hk : D * L ≤ 32 * ((N : ℝ) + M) := by rw [mul_comm D L, ← h32]; exact hkey
        linarith
      exact h3 _ _ h1 h2
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ W / N), abs_of_nonneg hsum0]
    have h5 : (W : ℝ) / N * ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) ≤ (W : ℝ) / N * (64 * (N + M)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h6 : (W : ℝ) / N * (64 * (N + M)) ≤ 64 * W * (1 + M) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      have hMr : (0 : ℝ) ≤ M := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hNr (by positivity : (0 : ℝ) ≤ 64 * W * M)]
    linarith
  have := add_le_add hpp hlin
  linarith



/-!
# Step H2 of HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1

Selberg Lambda^2 sieve upper bound for shifted prime pairs `(n + a, n + b)` with `a ≠ b`:
`#{n ∈ (0, N] : (n + a).Prime ∧ (n + b).Prime} ≤ C * N / (log (N + 2)) ^ 2`.
Because the target bound permits `C` to depend on `W`, `m`, and `r`, dropping the congruence
`n ≡ r (mod W)` yields the desired upper bound directly with constant `W * C`.
-/

namespace OMASelberg

open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

/-! ## Sifted divisors and multiplicative weights -/

def Good (M d : ℕ) : Prop :=
  Squarefree d ∧ Nat.Coprime d M

noncomputable def Dz (M z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (Good M)

def omega (d : ℕ) : ℕ :=
  2 ^ d.primeFactors.card

noncomputable def f (d : ℕ) : ℝ :=
  (omega d : ℝ) / (d : ℝ)

noncomputable def g (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

noncomputable def G (M z : ℕ) : ℝ :=
  ∑ d ∈ Dz M z, g d

noncomputable def lam (M z d : ℕ) : ℝ :=
  ((μ d : ℤ) : ℝ) / (f d * G M z) * ∑ e ∈ (Dz M z).filter (d ∣ ·), g e

lemma good_one (M : ℕ) : Good M 1 :=
  ⟨squarefree_one, Nat.coprime_one_left M⟩

lemma good_pos {M d : ℕ} (hd : Good M d) : 0 < d :=
  Nat.pos_of_ne_zero hd.1.ne_zero

lemma good_of_dvd {M d e : ℕ} (hd : Good M d) (he : e ∣ d) : Good M e :=
  ⟨hd.1.squarefree_of_dvd he, hd.2.coprime_dvd_left he⟩

lemma squarefree_lcm {d₁ d₂ : ℕ} (h1 : Squarefree d₁) (h2 : Squarefree d₂) :
    Squarefree (Nat.lcm d₁ d₂) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have h1ne : d₁ ≠ 0 := h1.ne_zero
  have h2ne : d₂ ≠ 0 := h2.ne_zero
  have hlcm_ne : Nat.lcm d₁ d₂ ≠ 0 := Nat.lcm_ne_zero h1ne h2ne
  have hpow : p ^ 2 ∣ Nat.lcm d₁ d₂ := by simpa [sq] using hpp
  have hle : 2 ≤ (Nat.lcm d₁ d₂).factorization p :=
    (hp.pow_dvd_iff_le_factorization hlcm_ne).mp hpow
  rw [Nat.factorization_lcm h1ne h2ne, Finsupp.sup_apply] at hle
  rcases le_max_iff.mp hle with hle1 | hle2
  · have : p * p ∣ d₁ := by
      simpa [sq] using (hp.pow_dvd_iff_le_factorization h1ne).mpr hle1
    exact (Nat.squarefree_iff_prime_squarefree.mp h1 p hp) this
  · have : p * p ∣ d₂ := by
      simpa [sq] using (hp.pow_dvd_iff_le_factorization h2ne).mpr hle2
    exact (Nat.squarefree_iff_prime_squarefree.mp h2 p hp) this

lemma good_lcm {M d₁ d₂ : ℕ} (h1 : Good M d₁) (h2 : Good M d₂) : Good M (Nat.lcm d₁ d₂) := by
  refine ⟨squarefree_lcm h1.1 h2.1, ?_⟩
  exact (h1.2.mul_left h2.2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)

lemma good_gcd {M d₁ d₂ : ℕ} (h1 : Good M d₁) (_h2 : Good M d₂) : Good M (Nat.gcd d₁ d₂) :=
  good_of_dvd h1 (Nat.gcd_dvd_left d₁ d₂)

lemma prime_ge_three_of_good {M d p : ℕ} (hM2 : 2 ∣ M) (hd : Good M d)
    (hp : p ∈ d.primeFactors) : 3 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
  have hge2 : 2 ≤ p := hpr.two_le
  by_contra hlt
  have hp2 : p = 2 := by omega
  subst hp2
  have hcop : Nat.Coprime 2 M := hd.2.coprime_dvd_left hdvd
  have h21 : 2 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hM2
  omega

lemma factorization_eq_one_of_squarefree {d p : ℕ} (hd : Squarefree d)
    (hp : p ∈ d.primeFactors) : d.factorization p = 1 := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 1 ≤ d.factorization p := by
    have : p ^ 1 ∣ d := by simpa using Nat.dvd_of_mem_primeFactors hp
    exact (hpr.pow_dvd_iff_le_factorization hd.ne_zero).mp this
  have hle : d.factorization p ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ d.factorization p := by omega
    have hpow : p * p ∣ d := by
      simpa [sq] using (hpr.pow_dvd_iff_le_factorization hd.ne_zero).mpr hge2
    exact (Nat.squarefree_iff_prime_squarefree.mp hd p hpr) hpow
  omega

lemma prod_primeFactors_eq_self {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  have h1 := Nat.factorization_prod_pow_eq_self hd.ne_zero
  rw [Finsupp.prod] at h1
  have hsupp : d.factorization.support = d.primeFactors := Nat.support_factorization d
  rw [hsupp] at h1
  calc
    ∏ p ∈ d.primeFactors, p
        = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [factorization_eq_one_of_squarefree hd hp, pow_one]
    _ = d := h1

lemma primeFactors_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨q, hqs, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have hq := hs q hqs
    rcases hq.eq_one_or_self_of_dvd p hpq with h1 | rfl
    · exact absurd h1 hp.ne_one
    · exact hqs
  · intro hps
    refine ⟨hs p hps, Finset.dvd_prod_of_mem _ hps, ?_⟩
    exact (Finset.prod_pos fun q hq => (hs q hq).pos).ne'

lemma squarefree_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (ha.coprime_iff_not_dvd).mpr fun hdvd =>
        hat (by
          rcases (ht p hp).eq_one_or_self_of_dvd a hdvd with h1 | h2
          · exact absurd h1 ha.ne_one
          · rwa [h2])
    exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, ih ht⟩

lemma omega_pos (d : ℕ) : 0 < omega d := by
  unfold omega; positivity

lemma omega_le_self {M d : ℕ} (hM2 : 2 ∣ M) (hd : Good M d) : omega d ≤ d := by
  unfold omega
  calc
    2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have := prime_ge_three_of_good hM2 hd hp
        omega
    _ = d := prod_primeFactors_eq_self hd.1

lemma primeFactors_lcm {d₁ d₂ : ℕ} (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    (Nat.lcm d₁ d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors := by
  ext p
  simp only [Finset.mem_union, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    have hmul : p ∣ d₁ * d₂ := hdvd.trans (Nat.lcm_dvd_mul d₁ d₂)
    rcases hp.dvd_mul.mp hmul with h | h
    · left; exact ⟨hp, h, h1⟩
    · right; exact ⟨hp, h, h2⟩
  · rintro (⟨hp, hdvd, _⟩ | ⟨hp, hdvd, _⟩)
    · exact ⟨hp, hdvd.trans (Nat.dvd_lcm_left d₁ d₂), Nat.lcm_ne_zero h1 h2⟩
    · exact ⟨hp, hdvd.trans (Nat.dvd_lcm_right d₁ d₂), Nat.lcm_ne_zero h1 h2⟩

lemma primeFactors_gcd {d₁ d₂ : ℕ} (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    (Nat.gcd d₁ d₂).primeFactors = d₁.primeFactors ∩ d₂.primeFactors := by
  ext p
  simp only [Finset.mem_inter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨⟨hp, hdvd.trans (Nat.gcd_dvd_left d₁ d₂), h1⟩,
      ⟨hp, hdvd.trans (Nat.gcd_dvd_right d₁ d₂), h2⟩⟩
  · rintro ⟨⟨hp, hd1, _⟩, ⟨_, hd2, _⟩⟩
    exact ⟨hp, Nat.dvd_gcd hd1 hd2, Nat.gcd_ne_zero_left h1⟩

lemma omega_lcm_mul_gcd {d₁ d₂ : ℕ} (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    omega (Nat.lcm d₁ d₂) * omega (Nat.gcd d₁ d₂) = omega d₁ * omega d₂ := by
  unfold omega
  rw [← pow_add, ← pow_add, primeFactors_lcm h1 h2, primeFactors_gcd h1 h2,
    Finset.card_union_add_card_inter]

lemma f_one : f 1 = 1 := by
  simp [f, omega]

lemma f_pos {M d : ℕ} (hd : Good M d) : 0 < f d := by
  unfold f
  have h1 : (0 : ℝ) < (omega d : ℝ) := by exact_mod_cast omega_pos d
  have h2 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast good_pos hd
  positivity

lemma f_lcm {d₁ d₂ : ℕ} (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    f (Nat.lcm d₁ d₂) = f d₁ * f d₂ / f (Nat.gcd d₁ d₂) := by
  have hgne : Nat.gcd d₁ d₂ ≠ 0 := Nat.gcd_ne_zero_left h1
  have hlne : Nat.lcm d₁ d₂ ≠ 0 := Nat.lcm_ne_zero h1 h2
  have hprod : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
  have hom : (omega (Nat.lcm d₁ d₂) : ℝ) * (omega (Nat.gcd d₁ d₂) : ℝ) =
      (omega d₁ : ℝ) * (omega d₂ : ℝ) := by
    exact_mod_cast omega_lcm_mul_gcd h1 h2
  have hd1 : (d₁ : ℝ) ≠ 0 := by exact_mod_cast h1
  have hd2 : (d₂ : ℝ) ≠ 0 := by exact_mod_cast h2
  have hgr : (Nat.gcd d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast hgne
  have hlr : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast hlne
  have hog : (omega (Nat.gcd d₁ d₂) : ℝ) ≠ 0 := by exact_mod_cast (omega_pos _).ne'
  unfold f
  field_simp [hd1, hd2, hgr, hlr, hog]
  calc
    (omega (Nat.lcm d₁ d₂) : ℝ) * (d₁ : ℝ) * (d₂ : ℝ) * (omega (Nat.gcd d₁ d₂) : ℝ)
        = ((omega (Nat.lcm d₁ d₂) : ℝ) * (omega (Nat.gcd d₁ d₂) : ℝ)) *
            ((d₁ : ℝ) * (d₂ : ℝ)) := by ring
    _ = ((omega d₁ : ℝ) * (omega d₂ : ℝ)) *
          ((Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ)) := by rw [hom, hprod]
    _ = (Nat.lcm d₁ d₂ : ℝ) * (omega d₁ : ℝ) * (omega d₂ : ℝ) * (Nat.gcd d₁ d₂ : ℝ) := by ring

lemma g_one : g 1 = 1 := by
  simp [g]

lemma g_pos {M d : ℕ} (hM2 : 2 ∣ M) (hd : Good M d) : 0 < g d := by
  unfold g
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast prime_ge_three_of_good hM2 hd hp
  have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  positivity

lemma g_mul_of_coprime {u v : ℕ} (hcop : Nat.Coprime u v) (hu : u ≠ 0) (hv : v ≠ 0) :
    g (u * v) = g u * g v := by
  unfold g
  rw [Nat.primeFactors_mul hu hv, Finset.prod_union hcop.disjoint_primeFactors]

lemma inv_f_eq_sum_inv_g {M d : ℕ} (hM2 : 2 ∣ M) (hd : Good M d) :
    (f d)⁻¹ = ∑ e ∈ d.divisors, (g e)⁻¹ := by
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_self hd.1
  have hinv : (f d)⁻¹ = ∏ p ∈ d.primeFactors, (1 + ((p : ℝ) - 2) / 2) := by
    unfold f omega
    rw [inv_div]
    have hcast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, hd_prod]
    have h2 : ((2 ^ d.primeFactors.card : ℕ) : ℝ) = ∏ _p ∈ d.primeFactors, (2 : ℝ) := by
      simp
    rw [hcast, h2, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    ring
  rw [hinv, Finset.prod_one_add]
  refine Finset.sum_bij (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powerset] at ht
    rw [Nat.mem_divisors]
    refine ⟨?_, hd.1.ne_zero⟩
    rw [← hd_prod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ ht
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_powerset] at ht₁ ht₂
    have hp1 : ∀ p ∈ t₁, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht₁ hp)
    have hp2 : ∀ p ∈ t₂, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht₂ hp)
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_of_primes hp1, primeFactors_prod_of_primes hp2] at this
  · intro e he
    rw [Nat.mem_divisors] at he
    have he_sq : Squarefree e := hd.1.squarefree_of_dvd he.1
    refine ⟨e.primeFactors, ?_, prod_primeFactors_eq_self he_sq⟩
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono he.1 hd.1.ne_zero
  · intro t ht
    rw [Finset.mem_powerset] at ht
    have hpt : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht hp)
    unfold g
    rw [primeFactors_prod_of_primes hpt, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [inv_div]

/-! ## CRT root counting and interval counting -/

def rootCount (a b d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun x => d ∣ (x + a) * (x + b))).card

lemma rootCount_eq_zmod_card (a b d : ℕ) [NeZero d] :
    rootCount a b d =
      (Finset.univ.filter (fun x : ZMod d =>
        (x + (a : ZMod d)) * (x + (b : ZMod d)) = 0)).card := by
  unfold rootCount
  refine Finset.card_bij (fun x _ => (x : ZMod d)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have := (ZMod.natCast_eq_zero_iff ((x + a) * (x + b)) d).mpr hx.2
    simpa [Nat.cast_mul, Nat.cast_add] using this
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have h1 := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hx₁.1, ZMod.val_natCast_of_lt hx₂.1] at h1
    exact h1
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨y.val_lt, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val] using hy.2

lemma rootCount_one (a b : ℕ) : rootCount a b 1 = 1 := by
  simp [rootCount]

lemma rootCount_prime {a b p : ℕ} (hab : a < b) (hp : p.Prime) (hnd : ¬ p ∣ (b - a)) :
    rootCount a b p = 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [rootCount_eq_zmod_card]
  have hne : (-(a : ZMod p)) ≠ (-(b : ZMod p)) := by
    intro heq
    have hab' : (a : ZMod p) = (b : ZMod p) := neg_inj.mp heq
    have hsub : ((b - a : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hab.le, hab', sub_self]
    exact hnd ((ZMod.natCast_eq_zero_iff (b - a) p).mp hsub)
  have hset : Finset.univ.filter (fun x : ZMod p =>
      (x + (a : ZMod p)) * (x + (b : ZMod p)) = 0) =
      {-(a : ZMod p), -(b : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
  rw [hset, Finset.card_pair hne]

lemma rootCount_mul_of_coprime {a b u v : ℕ} (hcop : Nat.Coprime u v) (hu : 0 < u) (hv : 0 < v) :
    rootCount a b (u * v) = rootCount a b u * rootCount a b v := by
  haveI : NeZero u := ⟨hu.ne'⟩
  haveI : NeZero v := ⟨hv.ne'⟩
  haveI : NeZero (u * v) := ⟨(Nat.mul_pos hu hv).ne'⟩
  rw [rootCount_eq_zmod_card, rootCount_eq_zmod_card, rootCount_eq_zmod_card,
    ← Finset.card_product]
  let e := ZMod.chineseRemainder hcop
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have h0 : e ((x + (a : ZMod (u * v))) * (x + (b : ZMod (u * v)))) = 0 := by
      rw [hx.2, _root_.map_zero]
    rw [map_mul, map_add, map_add, map_natCast, map_natCast] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    exact ⟨⟨Finset.mem_univ _, by simpa using h1⟩, ⟨Finset.mem_univ _, by simpa using h2⟩⟩
  · intro x₁ _ x₂ _ heq
    exact e.injective heq
  · intro y hy
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply e.injective
    rw [_root_.map_zero, map_mul, map_add, map_add, map_natCast, map_natCast, e.apply_symm_apply]
    ext
    · simpa using hy.1.2
    · simpa using hy.2.2

lemma rootCount_eq_omega {a b d : ℕ} (hab : a < b) (hd : Good (2 * (b - a)) d) :
    rootCount a b d = omega d := by
  have hstrong : ∀ n d, d.primeFactors.card = n → Good (2 * (b - a)) d →
      rootCount a b d = omega d := by
    intro n
    induction n with
    | zero =>
      intro d hcard hgood
      have hpf : d.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      have hd1 : d = 1 := by
        rw [← prod_primeFactors_eq_self hgood.1, hpf, Finset.prod_empty]
      subst hd1
      simp [rootCount_one, omega]
    | succ n ih =>
      intro d hcard hgood
      have hne : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp⟩ := hne
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      set e := d / p
      have hde : d = p * e := (Nat.mul_div_cancel' hdvd).symm
      have he_good : Good (2 * (b - a)) e := good_of_dvd hgood ⟨p, by rw [mul_comm]; exact hde⟩
      have hcop : Nat.Coprime p e := by
        refine hpr.coprime_iff_not_dvd.mpr fun hpe => ?_
        have hpp : p * p ∣ d := by
          obtain ⟨t, ht⟩ := hpe
          exact ⟨t, by rw [hde, ht]; ring⟩
        exact (Nat.squarefree_iff_prime_squarefree.mp hgood.1 p hpr) hpp
      have hpf_eq : d.primeFactors = insert p e.primeFactors := by
        rw [hde, Nat.primeFactors_mul hpr.ne_zero he_good.1.ne_zero, hpr.primeFactors]
        simp
      have hp_not_mem : p ∉ e.primeFactors := by
        intro hmem
        have := Nat.dvd_of_mem_primeFactors hmem
        exact (hpr.coprime_iff_not_dvd.mp hcop) this
      have he_card : e.primeFactors.card = n := by
        rw [hpf_eq, Finset.card_insert_of_notMem hp_not_mem] at hcard
        omega
      have hp_nd : ¬ p ∣ (b - a) := by
        intro hdvd'
        have hcop_p : Nat.Coprime p (2 * (b - a)) := hgood.2.coprime_dvd_left hdvd
        have h1 : p ∣ 1 := by
          rw [← hcop_p.gcd_eq_one]
          exact Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_right hdvd' 2)
        exact hpr.not_dvd_one h1
      rw [hde, rootCount_mul_of_coprime hcop hpr.pos (good_pos he_good),
        rootCount_prime hab hpr hp_nd, ih e he_card he_good]
      unfold omega
      rw [← hde, hpf_eq, Finset.card_insert_of_notMem hp_not_mem, pow_succ']
  exact hstrong d.primeFactors.card d rfl hd

def A (a b N d : ℕ) : ℕ :=
  ((Finset.Ioc 0 N).filter (fun n => d ∣ (n + a) * (n + b))).card

lemma card_filter_Ioc_block (a b k d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc (k * d) ((k + 1) * d)).filter (fun n => d ∣ (n + a) * (n + b))).card =
      rootCount a b d := by
  unfold rootCount
  refine Finset.card_bij (fun n _ => n % d) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt n hd, ?_⟩
    have hcong : ((n % d + a) * (n % d + b)) ≡ ((n + a) * (n + b)) [MOD d] :=
      ((Nat.mod_modEq n d).add_right a).mul ((Nat.mod_modEq n d).add_right b)
    exact (Nat.ModEq.dvd_iff hcong dvd_rfl).mpr hn.2
  · intro n₁ hn₁ n₂ hn₂ hmod
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
    have h1 := Nat.div_add_mod n₁ d
    have h2 := Nat.div_add_mod n₂ d
    by_cases h0 : n₁ % d = 0
    · have h0' : n₂ % d = 0 := hmod.symm.trans h0
      have hq1 : n₁ / d = k + 1 := by
        have hlt : k * d < d * (n₁ / d) := by omega
        have hle : d * (n₁ / d) ≤ (k + 1) * d := by omega
        have : k < n₁ / d := by nlinarith
        have : n₁ / d ≤ k + 1 := by nlinarith
        omega
      have hq2 : n₂ / d = k + 1 := by
        have hlt : k * d < d * (n₂ / d) := by omega
        have hle : d * (n₂ / d) ≤ (k + 1) * d := by omega
        have : k < n₂ / d := by nlinarith
        have : n₂ / d ≤ k + 1 := by nlinarith
        omega
      rw [← h1, ← h2, hq1, hq2, h0, h0']
    · have h0' : n₂ % d ≠ 0 := by rw [← hmod]; exact h0
      have hmod1_pos : 0 < n₁ % d := Nat.pos_of_ne_zero h0
      have hmod2_pos : 0 < n₂ % d := Nat.pos_of_ne_zero h0'
      have hlt1 : n₁ % d < d := Nat.mod_lt n₁ hd
      have hlt2 : n₂ % d < d := Nat.mod_lt n₂ hd
      have hq1 : n₁ / d = k := by
        have hge : k ≤ n₁ / d := by
          by_contra hlt
          have : n₁ / d + 1 ≤ k := by omega
          nlinarith
        have hle : n₁ / d < k + 1 := by
          by_contra hge2
          have : k + 1 ≤ n₁ / d := by omega
          nlinarith
        omega
      have hq2 : n₂ / d = k := by
        have hge : k ≤ n₂ / d := by
          by_contra hlt
          have : n₂ / d + 1 ≤ k := by omega
          nlinarith
        have hle : n₂ / d < k + 1 := by
          by_contra hge2
          have : k + 1 ≤ n₂ / d := by omega
          nlinarith
        omega
      rw [← h1, ← h2, hq1, hq2, hmod]
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨(k + 1) * d, ?_, Nat.mul_mod_left (k + 1) d⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by nlinarith, le_rfl⟩, ?_⟩
      have hcong : (((k + 1) * d + a) * ((k + 1) * d + b)) ≡ ((0 + a) * (0 + b)) [MOD d] := by
        have hkd : (k + 1) * d ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d (k + 1))
        exact (hkd.add_right a).mul (hkd.add_right b)
      exact (Nat.ModEq.dvd_iff hcong dvd_rfl).mpr hr.2
    · refine ⟨k * d + r, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
        have hcong : ((k * d + r + a) * (k * d + r + b)) ≡ ((r + a) * (r + b)) [MOD d] := by
          have hkd : k * d + r ≡ r [MOD d] := by
            rw [Nat.ModEq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
          exact (hkd.add_right a).mul (hkd.add_right b)
        exact (Nat.ModEq.dvd_iff hcong dvd_rfl).mpr hr.2
      · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]

lemma card_filter_Ioc_mul (a b q d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc 0 (q * d)).filter (fun n => d ∣ (n + a) * (n + b))).card =
      q * rootCount a b d := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ioc 0 ((q + 1) * d) =
        Finset.Ioc 0 (q * d) ∪ Finset.Ioc (q * d) ((q + 1) * d) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hle : n ≤ q * d
        · left; exact ⟨h1, hle⟩
        · right; exact ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by nlinarith⟩
        · exact ⟨by omega, h2⟩
    have hdisj : Disjoint (Finset.Ioc 0 (q * d)) (Finset.Ioc (q * d) ((q + 1) * d)) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_Ioc] at h1 h2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_filter_Ioc_block a b q d hd]
    ring

lemma abs_A_sub_main_le {a b N d : ℕ} (hab : a < b) (hd : Good (2 * (b - a)) d) :
    |(A a b N d : ℝ) - (N : ℝ) * f d| ≤ (omega d : ℝ) := by
  have hdpos : 0 < d := good_pos hd
  set q := N / d
  have hqd_le : q * d ≤ N := Nat.div_mul_le_self N d
  have hlt_qd : N < (q + 1) * d := by
    dsimp only [q]
    have hdiv := Nat.div_add_mod N d
    have hmod := Nat.mod_lt N hdpos
    nlinarith
  have hsub1 : (Finset.Ioc 0 (q * d)).filter (fun n => d ∣ (n + a) * (n + b)) ⊆
      (Finset.Ioc 0 N).filter (fun n => d ∣ (n + a) * (n + b)) := by
    refine Finset.filter_subset_filter _ ?_
    intro n hn
    rw [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, hn.2.trans hqd_le⟩
  have hsub2 : (Finset.Ioc 0 N).filter (fun n => d ∣ (n + a) * (n + b)) ⊆
      (Finset.Ioc 0 ((q + 1) * d)).filter (fun n => d ∣ (n + a) * (n + b)) := by
    refine Finset.filter_subset_filter _ ?_
    intro n hn
    rw [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, hn.2.trans hlt_qd.le⟩
  have hlo : q * omega d ≤ A a b N d := by
    rw [← rootCount_eq_omega hab hd, ← card_filter_Ioc_mul a b q d hdpos]
    exact Finset.card_le_card hsub1
  have hhi : A a b N d ≤ (q + 1) * omega d := by
    rw [← rootCount_eq_omega hab hd, ← card_filter_Ioc_mul a b (q + 1) d hdpos]
    exact Finset.card_le_card hsub2
  have hloR : (q : ℝ) * (omega d : ℝ) ≤ (A a b N d : ℝ) := by exact_mod_cast hlo
  have hhiR : (A a b N d : ℝ) ≤ ((q : ℝ) + 1) * (omega d : ℝ) := by exact_mod_cast hhi
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hqdR : (q : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqd_le
  have hqdR2 : (N : ℝ) ≤ ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt_qd.le
  have hq_le_div : (q : ℝ) ≤ (N : ℝ) / (d : ℝ) := (le_div_iff₀ hdr).mpr hqdR
  have hdiv_le_q : (N : ℝ) / (d : ℝ) ≤ (q : ℝ) + 1 := (div_le_iff₀ hdr).mpr hqdR2
  have hom0 : (0 : ℝ) ≤ (omega d : ℝ) := by positivity
  have hmain_lo : (q : ℝ) * (omega d : ℝ) ≤ (N : ℝ) * f d := by
    unfold f
    calc
      (q : ℝ) * (omega d : ℝ) ≤ ((N : ℝ) / (d : ℝ)) * (omega d : ℝ) :=
        mul_le_mul_of_nonneg_right hq_le_div hom0
      _ = (N : ℝ) * ((omega d : ℝ) / (d : ℝ)) := by ring
  have hmain_hi : (N : ℝ) * f d ≤ ((q : ℝ) + 1) * (omega d : ℝ) := by
    unfold f
    calc
      (N : ℝ) * ((omega d : ℝ) / (d : ℝ)) = ((N : ℝ) / (d : ℝ)) * (omega d : ℝ) := by ring
      _ ≤ ((q : ℝ) + 1) * (omega d : ℝ) := mul_le_mul_of_nonneg_right hdiv_le_q hom0
  rw [abs_le]
  constructor <;> linarith

/-! ## Selberg diagonalization and |λ_d| ≤ 1 -/

lemma G_pos {M z : ℕ} (hM2 : 2 ∣ M) (hz : 1 ≤ z) : 0 < G M z := by
  unfold G
  have h1mem : 1 ∈ Dz M z := by
    rw [Dz, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hz⟩, good_one M⟩
  have hle : g 1 ≤ ∑ d ∈ Dz M z, g d := by
    refine Finset.single_le_sum (fun d hd => ?_) h1mem
    rw [Dz, Finset.mem_filter] at hd
    exact (g_pos hM2 hd.2).le
  rw [g_one] at hle
  linarith

lemma lam_one {M z : ℕ} (hM2 : 2 ∣ M) (hz : 1 ≤ z) : lam M z 1 = 1 := by
  unfold lam
  have hGne : G M z ≠ 0 := (G_pos hM2 hz).ne'
  have hfilt : (Dz M z).filter (1 ∣ ·) = Dz M z := by
    ext d; simp
  rw [hfilt, f_one, one_mul, moebius_apply_one]
  simp only [Int.cast_one]
  change (1 : ℝ) / G M z * G M z = 1
  field_simp [hGne]

lemma moebius_sq_eq_one_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ((μ d : ℤ) : ℝ) ^ 2 = 1 := by
  rw [moebius_apply_of_squarefree hd]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma abs_moebius_eq_one_of_squarefree {d : ℕ} (hd : Squarefree d) :
    |((μ d : ℤ) : ℝ)| = 1 := by
  have hsq : |((μ d : ℤ) : ℝ)| ^ 2 = 1 := by
    rw [sq_abs]
    exact moebius_sq_eq_one_of_squarefree hd
  nlinarith [abs_nonneg ((μ d : ℤ) : ℝ)]

lemma sum_moebius_divisors_dvd {e m : ℕ} (hm : Squarefree m) (hem : e ∣ m) :
    ∑ d ∈ m.divisors.filter (e ∣ ·), ((μ d : ℤ) : ℝ) =
      if m = e then ((μ e : ℤ) : ℝ) else 0 := by
  set t := m / e
  have hmt : e * t = m := Nat.mul_div_cancel' hem
  have hcop : Nat.Coprime e t := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpe : p ∣ e := hpdvd.trans (Nat.gcd_dvd_left e t)
    have hpt : p ∣ t := hpdvd.trans (Nat.gcd_dvd_right e t)
    have hpp : p * p ∣ m := by
      rw [← hmt]
      exact mul_dvd_mul hpe hpt
    exact (Nat.squarefree_iff_prime_squarefree.mp hm p hp) hpp
  have hsum : ∑ d ∈ m.divisors.filter (e ∣ ·), ((μ d : ℤ) : ℝ) =
      ((μ e : ℤ) : ℝ) * ∑ u ∈ t.divisors, ((μ u : ℤ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d / e) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Nat.mem_divisors]
      have htne : t ≠ 0 := by
        intro ht0; rw [ht0, mul_zero] at hmt; exact hm.ne_zero hmt.symm
      refine ⟨?_, htne⟩
      obtain ⟨k, hk⟩ := hd.1.1
      obtain ⟨u, hu⟩ := hd.2
      have hdu : d / e = u := by
        rw [hu, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (fun h0 => by
          rw [h0, zero_mul] at hmt; exact hm.ne_zero hmt.symm))]
      rw [hdu]
      refine ⟨k, ?_⟩
      have he0 : e ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmt; exact hm.ne_zero hmt.symm
      exact mul_left_cancel₀ he0 (by rw [hmt, ← mul_assoc, ← hu, hk])
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter] at hd₁ hd₂
      rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
    · intro u hu
      rw [Nat.mem_divisors] at hu
      refine ⟨e * u, ?_, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, zero_mul] at hmt; exact hm.ne_zero hmt.symm))⟩
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, hm.ne_zero⟩, dvd_mul_right e u⟩
      rw [← hmt]
      exact mul_dvd_mul_left e hu.1
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      have hd_eq : d = e * (d / e) := (Nat.mul_div_cancel' hd.2).symm
      have hcop_u : Nat.Coprime e (d / e) := by
        have hdu_dvd : d / e ∣ t := by
          obtain ⟨k, hk⟩ := hd.1.1
          have he0 : e ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmt; exact hm.ne_zero hmt.symm
          refine ⟨k, mul_left_cancel₀ he0 ?_⟩
          rw [hmt, ← mul_assoc, ← hd_eq, hk]
        exact hcop.coprime_dvd_right hdu_dvd
      have hmul : μ d = μ e * μ (d / e) := by
        conv_lhs => rw [hd_eq]
        exact isMultiplicative_moebius.map_mul_of_coprime hcop_u
      rw [hmul]
      push_cast
      rfl
  rw [hsum]
  have hzeta : ∑ u ∈ t.divisors, (μ u : ℤ) = if t = 1 then 1 else 0 := by
    have h1 := congrArg (fun fn : ArithmeticFunction ℤ => fn t) moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at h1
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (μ a : ℤ) * ((if b = 0 then 0 else 1 : ℕ) : ℤ))] at h1
    have ht0 : t ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmt; exact hm.ne_zero hmt.symm
    have h2 : ∑ x ∈ t.divisors, (μ x : ℤ) * ((if t / x = 0 then 0 else 1 : ℕ) : ℤ) =
        ∑ x ∈ t.divisors, (μ x : ℤ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_dvd : x ∣ t := (Nat.mem_divisors.mp hx).1
      have hdiv_ne : t / x ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' hx_dvd
        rw [h0, mul_zero] at this
        exact ht0 this.symm
      simp [hdiv_ne]
    rw [← h2]
    exact h1
  have hzetaR : ∑ u ∈ t.divisors, ((μ u : ℤ) : ℝ) = if t = 1 then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hzeta
    simpa [Int.cast_sum] using this
  rw [hzetaR]
  by_cases hteq : t = 1
  · have hme : m = e := by rw [← hmt, hteq, mul_one]
    simp [hteq, hme]
  · have hme : m ≠ e := by
      intro hme'
      apply hteq
      have he0 : e ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmt; exact hm.ne_zero hmt.symm
      exact mul_left_cancel₀ he0 (by rw [hmt, hme', mul_one])
    simp [hteq, hme]

lemma sum_lam_mul_f_eq {M z e : ℕ} (hM2 : 2 ∣ M) (hz : 1 ≤ z) (he : e ∈ Dz M z) :
    ∑ d ∈ (Dz M z).filter (e ∣ ·), lam M z d * f d =
      ((μ e : ℤ) : ℝ) * g e / G M z := by
  have hGne : G M z ≠ 0 := (G_pos hM2 hz).ne'
  have h1 : ∑ d ∈ (Dz M z).filter (e ∣ ·), lam M z d * f d =
      ∑ d ∈ (Dz M z).filter (e ∣ ·),
        ∑ m ∈ (Dz M z).filter (d ∣ ·), ((μ d : ℤ) : ℝ) * g m / G M z := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_filter, Dz, Finset.mem_filter] at hd
    have hfne : f d ≠ 0 := (f_pos hd.1.2).ne'
    unfold lam
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp [hfne, hGne]
  rw [h1]
  have hswap :
      ∑ d ∈ (Dz M z).filter (e ∣ ·),
        ∑ m ∈ (Dz M z).filter (d ∣ ·), ((μ d : ℤ) : ℝ) * g m / G M z =
      ∑ m ∈ (Dz M z).filter (e ∣ ·),
        (g m / G M z) * ∑ d ∈ m.divisors.filter (e ∣ ·), ((μ d : ℤ) : ℝ) := by
    calc
      ∑ d ∈ (Dz M z).filter (e ∣ ·),
        ∑ m ∈ (Dz M z).filter (d ∣ ·), ((μ d : ℤ) : ℝ) * g m / G M z
          = ∑ d ∈ Dz M z, ∑ m ∈ Dz M z,
              if e ∣ d ∧ d ∣ m then ((μ d : ℤ) : ℝ) * g m / G M z else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            split_ifs with hed
            · rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun m _ => by simp [hed]
            · symm
              refine Finset.sum_eq_zero fun m _ => by simp [hed]
      _ = ∑ m ∈ Dz M z, ∑ d ∈ Dz M z,
            if e ∣ d ∧ d ∣ m then ((μ d : ℤ) : ℝ) * g m / G M z else 0 := Finset.sum_comm
      _ = ∑ m ∈ (Dz M z).filter (e ∣ ·),
            (g m / G M z) * ∑ d ∈ m.divisors.filter (e ∣ ·), ((μ d : ℤ) : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m hm => ?_
          split_ifs with hem
          · rw [Finset.mul_sum]
            have hm_good : Good M m := (Finset.mem_filter.mp hm).2
            have hm_le : m ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
            have hsub : m.divisors.filter (e ∣ ·) ⊆ Dz M z := by
              intro d hd
              rw [Finset.mem_filter, Nat.mem_divisors] at hd
              rw [Dz, Finset.mem_filter, Finset.mem_Icc]
              have hd_good : Good M d := good_of_dvd hm_good hd.1.1
              exact ⟨⟨good_pos hd_good, (Nat.le_of_dvd (good_pos hm_good) hd.1.1).trans hm_le⟩,
                hd_good⟩
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun d hd => ?_
              rw [Finset.mem_filter, Nat.mem_divisors] at hd
              simp [hd.2, hd.1.1]; ring
            · intro d _ hdnot
              have hnot : ¬ (e ∣ d ∧ d ∣ m) := by
                rintro ⟨hed, hdm⟩
                exact hdnot (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdm, hm_good.1.ne_zero⟩, hed⟩)
              simp [hnot]
          · refine Finset.sum_eq_zero fun d _ => ?_
            have hnot : ¬ (e ∣ d ∧ d ∣ m) := fun ⟨h1, h2⟩ => hem (h1.trans h2)
            simp [hnot]
  rw [hswap]
  have hstep : ∑ m ∈ (Dz M z).filter (e ∣ ·),
      (g m / G M z) * ∑ d ∈ m.divisors.filter (e ∣ ·), ((μ d : ℤ) : ℝ) =
      ∑ m ∈ (Dz M z).filter (e ∣ ·), if m = e then ((μ e : ℤ) : ℝ) * g e / G M z else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter, Dz, Finset.mem_filter] at hm
    rw [sum_moebius_divisors_dvd hm.1.2.1 hm.2]
    split_ifs with hme
    · subst hme; ring
    · simp
  rw [hstep, Finset.sum_ite_eq']
  have he_mem : e ∈ (Dz M z).filter (e ∣ ·) := Finset.mem_filter.mpr ⟨he, dvd_rfl⟩
  simp [he_mem]

lemma selberg_quad_eq {M z : ℕ} (hM2 : 2 ∣ M) (hz : 1 ≤ z) :
    ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z, lam M z d₁ * lam M z d₂ * f (Nat.lcm d₁ d₂) =
      (G M z)⁻¹ := by
  have h1 : ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z, lam M z d₁ * lam M z d₂ * f (Nat.lcm d₁ d₂) =
      ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
        ∑ e ∈ (Dz M z).filter (fun e => e ∣ d₁ ∧ e ∣ d₂),
          (g e)⁻¹ * (lam M z d₁ * f d₁) * (lam M z d₂ * f d₂) := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hgood1 : Good M d₁ := (Finset.mem_filter.mp hd₁).2
    have hgood2 : Good M d₂ := (Finset.mem_filter.mp hd₂).2
    have hd1_le : d₁ ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
    have hgood_g : Good M (Nat.gcd d₁ d₂) := good_gcd hgood1 hgood2
    rw [f_lcm hgood1.1.ne_zero hgood2.1.ne_zero, div_eq_mul_inv, inv_f_eq_sum_inv_g hM2 hgood_g]
    have heq_set : (Nat.gcd d₁ d₂).divisors = (Dz M z).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) := by
      ext e
      simp only [Nat.mem_divisors, Finset.mem_filter, Dz, Finset.mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨he1, he2⟩, _⟩
        have he_good : Good M e := good_of_dvd hgood1 he1
        exact ⟨⟨⟨good_pos he_good, (Nat.le_of_dvd (good_pos hgood1) he1).trans hd1_le⟩, he_good⟩,
          he1, he2⟩
      · rintro ⟨_, he1, he2⟩
        exact ⟨⟨he1, he2⟩, hgood_g.1.ne_zero⟩
    rw [heq_set]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [h1]
  have hswap :
      ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
        ∑ e ∈ (Dz M z).filter (fun e => e ∣ d₁ ∧ e ∣ d₂),
          (g e)⁻¹ * (lam M z d₁ * f d₁) * (lam M z d₂ * f d₂) =
      ∑ e ∈ Dz M z, (g e)⁻¹ * (∑ d ∈ (Dz M z).filter (e ∣ ·), lam M z d * f d) ^ 2 := by
    calc
      ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
        ∑ e ∈ (Dz M z).filter (fun e => e ∣ d₁ ∧ e ∣ d₂),
          (g e)⁻¹ * (lam M z d₁ * f d₁) * (lam M z d₂ * f d₂)
          = ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z, ∑ e ∈ Dz M z,
              if e ∣ d₁ ∧ e ∣ d₂ then
                (g e)⁻¹ * (lam M z d₁ * f d₁) * (lam M z d₂ * f d₂)
              else 0 := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ d₁ ∈ Dz M z, ∑ e ∈ Dz M z, ∑ d₂ ∈ Dz M z,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (g e)⁻¹ * (lam M z d₁ * f d₁) * (lam M z d₂ * f d₂)
            else 0 := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ e ∈ Dz M z, ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
            if e ∣ d₁ ∧ e ∣ d₂ then
              (g e)⁻¹ * (lam M z d₁ * f d₁) * (lam M z d₂ * f d₂)
            else 0 := Finset.sum_comm
      _ = ∑ e ∈ Dz M z, (g e)⁻¹ * (∑ d ∈ (Dz M z).filter (e ∣ ·), lam M z d * f d) ^ 2 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          split_ifs with he1
          · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₂ _ => ?_
            by_cases he2 : e ∣ d₂
            · simp only [he1, he2, and_self, ↓reduceIte]; ring
            · simp only [he1, he2, and_false, ↓reduceIte]
          · simp only [he1, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  rw [hswap]
  have hGne : G M z ≠ 0 := (G_pos hM2 hz).ne'
  calc
    ∑ e ∈ Dz M z, (g e)⁻¹ * (∑ d ∈ (Dz M z).filter (e ∣ ·), lam M z d * f d) ^ 2
        = ∑ e ∈ Dz M z, (g e)⁻¹ * (((μ e : ℤ) : ℝ) * g e / G M z) ^ 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [sum_lam_mul_f_eq hM2 hz he]
    _ = ∑ e ∈ Dz M z, g e / (G M z) ^ 2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he_good : Good M e := (Finset.mem_filter.mp he).2
        have hge : g e ≠ 0 := (g_pos hM2 he_good).ne'
        have hmu : ((μ e : ℤ) : ℝ) ^ 2 = 1 := moebius_sq_eq_one_of_squarefree he_good.1
        rw [div_pow, mul_pow, hmu, one_mul]
        field_simp [hge, hGne]
    _ = (∑ e ∈ Dz M z, g e) / (G M z) ^ 2 := (Finset.sum_div _ _ _).symm
    _ = G M z / (G M z) ^ 2 := rfl
    _ = (G M z)⁻¹ := by field_simp [hGne]

lemma abs_lam_le_one {M z d : ℕ} (hM2 : 2 ∣ M) (hz : 1 ≤ z) (hd : d ∈ Dz M z) :
    |lam M z d| ≤ 1 := by
  have hd_good : Good M d := (Finset.mem_filter.mp hd).2
  have hGpos : 0 < G M z := G_pos hM2 hz
  have hfpos : 0 < f d := f_pos hd_good
  have hgdpos : 0 < g d := g_pos hM2 hd_good
  have hsum_nonneg : 0 ≤ ∑ e ∈ (Dz M z).filter (d ∣ ·), g e :=
    Finset.sum_nonneg fun e he =>
      (g_pos hM2 (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2).le
  have habs : |lam M z d| = ((f d)⁻¹ * ∑ e ∈ (Dz M z).filter (d ∣ ·), g e) / G M z := by
    unfold lam
    rw [abs_mul, abs_div, abs_moebius_eq_one_of_squarefree hd_good.1,
      abs_of_pos (mul_pos hfpos hGpos), abs_of_nonneg hsum_nonneg]
    field_simp [hfpos.ne', hGpos.ne']
  rw [habs, div_le_one hGpos]
  -- Rewrite `(f d)⁻¹ * g d = ∑ v ∈ d.divisors, g v`
  have hinv_mul_g : (f d)⁻¹ * g d = ∑ v ∈ d.divisors, g v := by
    rw [inv_f_eq_sum_inv_g hM2 hd_good, Finset.sum_mul]
    refine Finset.sum_bij (fun u _ => d / u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Nat.mem_divisors] at hu ⊢
      exact ⟨Nat.div_dvd_of_dvd hu.1, hu.2⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Nat.mem_divisors] at hu₁ hu₂
      have h1 := Nat.mul_div_cancel' hu₁.1
      have h2 := Nat.mul_div_cancel' hu₂.1
      have hne : d / u₁ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact hu₁.2 h1.symm
      exact mul_right_cancel₀ hne (by rw [h1, heq, h2])
    · intro v hv
      rw [Nat.mem_divisors] at hv
      refine ⟨d / v, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv.1, hv.2⟩, ?_⟩
      exact Nat.div_div_self hv.1 hv.2
    · intro u hu
      rw [Nat.mem_divisors] at hu
      have hdu : u * (d / u) = d := Nat.mul_div_cancel' hu.1
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdu; exact hu.2 hdu.symm
      have hv0 : d / u ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdu; exact hu.2 hdu.symm
      have hcop : Nat.Coprime u (d / u) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        have hpp : p * p ∣ d := by
          rw [← hdu]
          exact mul_dvd_mul (hpdvd.trans (Nat.gcd_dvd_left _ _))
            (hpdvd.trans (Nat.gcd_dvd_right _ _))
        exact (Nat.squarefree_iff_prime_squarefree.mp hd_good.1 p hp) hpp
      have hgu : g u ≠ 0 := (g_pos hM2 (good_of_dvd hd_good hu.1)).ne'
      have hgm : g d = g u * g (d / u) := by
        conv_lhs => rw [← hdu]
        exact g_mul_of_coprime hcop hu0 hv0
      rw [hgm]
      field_simp [hgu]
  -- Rewrite `∑ e ∈ Dz.filter (d ∣ ·), g e = g d * ∑ t ∈ T, g t`
  set T := (Dz M z).filter (fun t => Nat.Coprime t d ∧ d * t ≤ z)
  have hsum_e : ∑ e ∈ (Dz M z).filter (d ∣ ·), g e = g d * ∑ t ∈ T, g t := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun e _ => e / d) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, Dz, Finset.mem_filter, Finset.mem_Icc] at he
      have hde : d * (e / d) = e := Nat.mul_div_cancel' he.2
      have ht_dvd : e / d ∣ e := Nat.div_dvd_of_dvd he.2
      have ht_good : Good M (e / d) := good_of_dvd he.1.2 ht_dvd
      have hcop : Nat.Coprime (e / d) d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        have hpp : p * p ∣ e := by
          rw [← hde]
          exact mul_dvd_mul (hpdvd.trans (Nat.gcd_dvd_right _ _))
            (hpdvd.trans (Nat.gcd_dvd_left _ _))
        exact (Nat.squarefree_iff_prime_squarefree.mp he.1.2.1 p hp) hpp
      rw [Finset.mem_filter, Dz, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨good_pos ht_good, (Nat.le_of_dvd (good_pos he.1.2) ht_dvd).trans he.1.1.2⟩,
        ht_good⟩, hcop, by rw [hde]; exact he.1.1.2⟩
    · intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_filter] at he₁ he₂
      rw [← Nat.mul_div_cancel' he₁.2, ← Nat.mul_div_cancel' he₂.2, heq]
    · intro t ht
      rw [Finset.mem_filter, Dz, Finset.mem_filter, Finset.mem_Icc] at ht
      refine ⟨d * t, ?_, Nat.mul_div_cancel_left t (good_pos hd_good)⟩
      rw [Finset.mem_filter, Dz, Finset.mem_filter, Finset.mem_Icc]
      have hdt_good : Good M (d * t) :=
        ⟨(Nat.squarefree_mul ht.2.1.symm).mpr ⟨hd_good.1, ht.1.2.1⟩,
          hd_good.2.mul_left ht.1.2.2⟩
      exact ⟨⟨⟨good_pos hdt_good, ht.2.2⟩, hdt_good⟩, dvd_mul_right d t⟩
    · intro e he
      rw [Finset.mem_filter, Dz, Finset.mem_filter] at he
      have hde : d * (e / d) = e := Nat.mul_div_cancel' he.2
      have ht_good : Good M (e / d) := good_of_dvd he.1.2 (Nat.div_dvd_of_dvd he.2)
      have hcop : Nat.Coprime d (e / d) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        have hpp : p * p ∣ e := by
          rw [← hde]
          exact mul_dvd_mul (hpdvd.trans (Nat.gcd_dvd_left _ _))
            (hpdvd.trans (Nat.gcd_dvd_right _ _))
        exact (Nat.squarefree_iff_prime_squarefree.mp he.1.2.1 p hp) hpp
      conv_lhs => rw [← hde]
      exact g_mul_of_coprime hcop hd_good.1.ne_zero ht_good.1.ne_zero
  -- Combine into an injective sum into `Dz M z`
  calc
    (f d)⁻¹ * ∑ e ∈ (Dz M z).filter (d ∣ ·), g e
        = ((f d)⁻¹ * g d) * ∑ t ∈ T, g t := by rw [hsum_e]; ring
    _ = (∑ v ∈ d.divisors, g v) * ∑ t ∈ T, g t := by rw [hinv_mul_g]
    _ = ∑ x ∈ d.divisors ×ˢ T, g (x.1 * x.2) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun t ht => ?_
        rw [Nat.mem_divisors] at hv
        rw [Finset.mem_filter, Dz, Finset.mem_filter] at ht
        have hv_good : Good M v := good_of_dvd hd_good hv.1
        have hcop_vt : Nat.Coprime v t := (ht.2.1.coprime_dvd_right hv.1).symm
        exact (g_mul_of_coprime hcop_vt hv_good.1.ne_zero ht.1.2.1.ne_zero).symm
    _ ≤ ∑ m ∈ Dz M z, g m := by
        have himg : (d.divisors ×ˢ T).image (fun x => x.1 * x.2) ⊆ Dz M z := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨⟨v, t⟩, hvt, rfl⟩
          rw [Finset.mem_product, Nat.mem_divisors] at hvt
          have ht := Finset.mem_filter.mp hvt.2
          have ht_dz := Finset.mem_filter.mp ht.1
          have hv_good : Good M v := good_of_dvd hd_good hvt.1.1
          have hcop_vt : Nat.Coprime v t := (ht.2.1.coprime_dvd_right hvt.1.1).symm
          have hvt_good : Good M (v * t) :=
            ⟨(Nat.squarefree_mul hcop_vt).mpr ⟨hv_good.1, ht_dz.2.1⟩,
              hv_good.2.mul_left ht_dz.2.2⟩
          have hv_le_d : v ≤ d := Nat.le_of_dvd (good_pos hd_good) hvt.1.1
          have hvt_le : v * t ≤ z := (Nat.mul_le_mul_right t hv_le_d).trans ht.2.2
          rw [Dz, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨good_pos hvt_good, hvt_le⟩, hvt_good⟩
        have hinj : ∀ x₁ ∈ d.divisors ×ˢ T, ∀ x₂ ∈ d.divisors ×ˢ T,
            x₁.1 * x₁.2 = x₂.1 * x₂.2 → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_product, Nat.mem_divisors] at hx₁ hx₂
          have ht1 := Finset.mem_filter.mp hx₁.2
          have ht2 := Finset.mem_filter.mp hx₂.2
          have hgcd1 : Nat.gcd (x₁.1 * x₁.2) d = x₁.1 := by
            rw [ht1.2.1.gcd_mul_right_cancel x₁.1, Nat.gcd_eq_left hx₁.1.1]
          have hgcd2 : Nat.gcd (x₂.1 * x₂.2) d = x₂.1 := by
            rw [ht2.2.1.gcd_mul_right_cancel x₂.1, Nat.gcd_eq_left hx₂.1.1]
          have hfst : x₁.1 = x₂.1 := by rw [← hgcd1, heq, hgcd2]
          have hx1_pos : 0 < x₁.1 := good_pos (good_of_dvd hd_good hx₁.1.1)
          have hsnd : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [← hfst] at heq; exact heq)
          exact Prod.ext hfst hsnd
        rw [← Finset.sum_image (f := g) (fun x₁ hx₁ x₂ hx₂ h => hinj x₁ hx₁ x₂ hx₂ h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg himg fun m hm _ => ?_
        exact (g_pos hM2 (Finset.mem_filter.mp hm).2).le

/-! ## Elementary lower bound on G(M, z) -/

lemma log_le_harmonic (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hK2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
    have hstep : Real.log (((K : ℝ) + 2) / ((K : ℝ) + 1)) ≤ 1 / ((K : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hK2 hK1)
      have heq : ((K : ℝ) + 2) / ((K : ℝ) + 1) - 1 = 1 / ((K : ℝ) + 1) := by
        field_simp [hK1.ne']; ring
      linarith
    have hlog : Real.log (((K + 1 : ℕ) : ℝ) + 1) =
        Real.log ((K : ℝ) + 1) + Real.log (((K : ℝ) + 2) / ((K : ℝ) + 1)) := by
      rw [Real.log_div hK2.ne' hK1.ne']
      push_cast
      ring
    linarith

lemma harmonic_coprime_lb {M r : ℕ} (hM : 0 < M) :
    Real.log (((r / M : ℕ) : ℝ) + 1) / (M : ℝ) ≤
      ∑ m ∈ (Finset.Icc 1 r).filter (fun m => Nat.Coprime m M), (1 : ℝ) / (m : ℝ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc
    Real.log (((r / M : ℕ) : ℝ) + 1) / (M : ℝ)
        ≤ (∑ j ∈ Finset.range (r / M), (1 : ℝ) / ((j : ℝ) + 1)) / (M : ℝ) :=
          div_le_div_of_nonneg_right (log_le_harmonic (r / M)) hMr.le
    _ = ∑ j ∈ Finset.range (r / M), (1 : ℝ) / ((M : ℝ) * ((j : ℝ) + 1)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hMr.ne']
    _ ≤ ∑ j ∈ Finset.range (r / M), (1 : ℝ) / (((M * j + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hpos : (0 : ℝ) < ((M * j + 1 : ℕ) : ℝ) := by positivity
        have hle : ((M * j + 1 : ℕ) : ℝ) ≤ (M : ℝ) * ((j : ℝ) + 1) := by
          have : M * j + 1 ≤ M * (j + 1) := by nlinarith
          exact_mod_cast this
        exact one_div_le_one_div_of_le hpos hle
    _ ≤ ∑ m ∈ (Finset.Icc 1 r).filter (fun m => Nat.Coprime m M), (1 : ℝ) / (m : ℝ) := by
        have himg : (Finset.range (r / M)).image (fun j => M * j + 1) ⊆
            (Finset.Icc 1 r).filter (fun m => Nat.Coprime m M) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          rw [Finset.mem_range] at hj
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hle_r : M * j + 1 ≤ r := by
            have h0 : M * j + 1 ≤ M * (j + 1) := by nlinarith
            have h1 : M * (j + 1) ≤ M * (r / M) := Nat.mul_le_mul_left M (by omega)
            have h2 : M * (r / M) ≤ r := Nat.mul_div_le r M
            omega
          have hcop : Nat.Coprime (M * j + 1) M := by
            rw [Nat.coprime_iff_gcd_eq_one]
            apply Nat.dvd_one.mp
            have h1 := Nat.gcd_dvd_left (M * j + 1) M
            have h2 := Nat.gcd_dvd_right (M * j + 1) M
            exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h2 j)).mp h1
          exact ⟨⟨by omega, hle_r⟩, hcop⟩
        have hinj : ∀ j₁ ∈ Finset.range (r / M), ∀ j₂ ∈ Finset.range (r / M),
            M * j₁ + 1 = M * j₂ + 1 → j₁ = j₂ := by
          intro j₁ _ j₂ _ heq
          have : M * j₁ = M * j₂ := by omega
          exact Nat.eq_of_mul_eq_mul_left hM this
        rw [← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) (fun j₁ hj₁ j₂ hj₂ h => hinj j₁ hj₁ j₂ hj₂ h)]
        refine Finset.sum_le_sum_of_subset_of_nonneg himg fun m _ _ => by positivity

lemma sq_harmonic_le_sum_divisors (M z : ℕ) :
    (∑ m ∈ (Finset.Icc 1 (Nat.sqrt z)).filter (fun m => Nat.Coprime m M), (1 : ℝ) / (m : ℝ)) ^ 2 ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (fun n => Nat.Coprime n M),
        (n.divisors.card : ℝ) / (n : ℝ) := by
  set S := (Finset.Icc 1 (Nat.sqrt z)).filter (fun m => Nat.Coprime m M)
  set T := (Finset.Icc 1 z).filter (fun n => Nat.Coprime n M)
  have hmaps : ∀ x ∈ S ×ˢ S, x.1 * x.2 ∈ T := by
    intro x hx
    rw [Finset.mem_product] at hx
    have h1 := Finset.mem_filter.mp hx.1
    have h2 := Finset.mem_filter.mp hx.2
    have h1i := Finset.mem_Icc.mp h1.1
    have h2i := Finset.mem_Icc.mp h2.1
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos h1i.1 h2i.1, ?_⟩, h1.2.mul_left h2.2⟩
    calc
      x.1 * x.2 ≤ Nat.sqrt z * Nat.sqrt z := Nat.mul_le_mul h1i.2 h2i.2
      _ ≤ z := Nat.sqrt_le z
  calc
    (∑ m ∈ S, (1 : ℝ) / (m : ℝ)) ^ 2
        = ∑ x ∈ S ×ˢ S, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_product]
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
          push_cast; ring
    _ = ∑ n ∈ T, ∑ x ∈ (S ×ˢ S).filter (fun x => x.1 * x.2 = n),
          (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ n ∈ T, (((S ×ˢ S).filter (fun x => x.1 * x.2 = n)).card : ℝ) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have : ∑ x ∈ (S ×ˢ S).filter (fun x => x.1 * x.2 = n),
            (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) =
            ∑ _x ∈ (S ×ˢ S).filter (fun x => x.1 * x.2 = n), (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ n ∈ T, (n.divisors.card : ℝ) / (n : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hcard : ((S ×ˢ S).filter (fun x => x.1 * x.2 = n)).card ≤ n.divisors.card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter] at hx
            rw [Finset.mem_coe, Nat.mem_divisors]
            exact ⟨⟨x.2, hx.2.symm⟩, by omega⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx₁ hx₂
            have hx1pos : 0 < x₁.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx₁.1.1).1).1
            ext
            · exact heq
            · have : x₁.1 * x₁.2 = x₁.1 * x₂.2 := by rw [hx₁.2, ← hx₂.2, heq]
              exact Nat.eq_of_mul_eq_mul_left hx1pos this
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

lemma add_one_le_two_pow (k : ℕ) (hk : 1 ≤ k) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k =>
      have h1 := ih (by omega)
      have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
      omega

lemma sum_div_pow_le {p z : ℕ} (hp : 3 ≤ p) :
    ∑ k ∈ Finset.Icc 1 z, ((k : ℝ) + 1) / (p : ℝ) ^ k ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  set r : ℝ := (2 : ℝ) / (p : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [div_lt_one hppos]
    linarith
  calc
    ∑ k ∈ Finset.Icc 1 z, ((k : ℝ) + 1) / (p : ℝ) ^ k
        ≤ ∑ k ∈ Finset.Icc 1 z, r ^ k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hpow : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast add_one_le_two_pow k hk1
          dsimp only [r]
          rw [div_pow]
          exact div_le_div_of_nonneg_right hpow (by positivity)
    _ ≤ r / (1 - r) := by
        have hgeom : (1 - r) * ∑ k ∈ Finset.Icc 1 z, r ^ k = r - r ^ (z + 1) := by
          induction z with
          | zero => simp
          | succ z ih =>
            have hsplit : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : z + 1 ∉ Finset.Icc 1 z := by simp
            rw [hsplit, Finset.sum_insert hnot, mul_add, ih, pow_succ]
            ring
        have h1mr : 0 < 1 - r := by linarith
        rw [le_div_iff₀ h1mr, mul_comm]
        rw [hgeom]
        have : 0 ≤ r ^ (z + 1) := pow_nonneg hr0 _
        linarith
    _ = (2 : ℝ) / ((p : ℝ) - 2) := by
        dsimp only [r]
        have hpm2 : (p : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hppos.ne', hpm2]

lemma sum_divisors_le_G {M z : ℕ} (hM2 : 2 ∣ M) :
    ∑ n ∈ (Finset.Icc 1 z).filter (fun n => Nat.Coprime n M),
      (n.divisors.card : ℝ) / (n : ℝ) ≤ G M z := by
  set T := (Finset.Icc 1 z).filter (fun n => Nat.Coprime n M)
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hmaps : ∀ n ∈ T, rad n ∈ Dz M z := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hpr : ∀ p ∈ n.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
    have hsq : Squarefree (rad n) := squarefree_prod_of_primes hpr
    have hdvd : rad n ∣ n := by
      have h1 := Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at h1
      conv_rhs => rw [← h1]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpos : 1 ≤ n.factorization p := by
        have hp' := Nat.prime_of_mem_primeFactors hp
        exact (hp'.pow_dvd_iff_le_factorization (by omega)).mp
          (by simpa using Nat.dvd_of_mem_primeFactors hp)
      exact dvd_pow_self p (by omega)
    have hgood : Good M (rad n) := ⟨hsq, hn.2.coprime_dvd_left hdvd⟩
    rw [Dz, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨good_pos hgood, (Nat.le_of_dvd (by omega) hdvd).trans hn.1.2⟩, hgood⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold G
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_good : Good M d := (Finset.mem_filter.mp hd).2
  set F := T.filter (fun n => rad n = d)
  -- Map each `n ∈ F` injectively into `d.primeFactors → Finset.Icc 1 z` via `n.factorization`
  let P : Finset (∀ _p : d.primeFactors, ℕ) :=
    Fintype.piFinset (fun _ : d.primeFactors => Finset.Icc 1 z)
  let φ : ℕ → (∀ _p : d.primeFactors, ℕ) := fun n p => n.factorization p.1
  have hφ_mem : ∀ n ∈ F, φ n ∈ P := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_Icc]
    have hpf_eq : n.primeFactors = d.primeFactors := by
      rw [← hn.2]
      exact (primeFactors_prod_of_primes fun q hq => Nat.prime_of_mem_primeFactors hq).symm
    have hp_mem : p.1 ∈ n.primeFactors := hpf_eq.symm ▸ p.2
    have hpr : p.1.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hge1 : 1 ≤ n.factorization p.1 := by
      exact (hpr.pow_dvd_iff_le_factorization (by omega)).mp
        (by simpa using Nat.dvd_of_mem_primeFactors hp_mem)
    have hle_z : n.factorization p.1 ≤ z := by
      have hpow_dvd : p.1 ^ n.factorization p.1 ∣ n := Nat.ordProj_dvd n p.1
      have hpow_le : p.1 ^ n.factorization p.1 ≤ n := Nat.le_of_dvd (by omega) hpow_dvd
      have hlt : n.factorization p.1 < p.1 ^ n.factorization p.1 :=
        Nat.lt_pow_self hpr.one_lt
      omega
    exact ⟨hge1, hle_z⟩
  have hφ_inj : ∀ n₁ ∈ F, ∀ n₂ ∈ F, φ n₁ = φ n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    have hpf1 : n₁.primeFactors = d.primeFactors := by
      rw [← hn₁.2]
      exact (primeFactors_prod_of_primes fun q hq => Nat.prime_of_mem_primeFactors hq).symm
    have hpf2 : n₂.primeFactors = d.primeFactors := by
      rw [← hn₂.2]
      exact (primeFactors_prod_of_primes fun q hq => Nat.prime_of_mem_primeFactors hq).symm
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : n₁ ≠ 0)
    have h2 := Nat.prod_factorization_pow_eq_self (by omega : n₂ ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hpf1] at h1
    rw [Finsupp.prod, Nat.support_factorization, hpf2] at h2
    rw [← h1, ← h2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have := congrFun heq ⟨p, hp⟩
    dsimp only [φ] at this
    rw [this]
  have hval : ∀ n ∈ F,
      (n.divisors.card : ℝ) / (n : ℝ) =
      ∏ p : d.primeFactors, (((φ n p : ℝ) + 1) / (p.1 : ℝ) ^ (φ n p)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    have hne : n ≠ 0 := by omega
    have hpf : n.primeFactors = d.primeFactors := by
      rw [← hn.2]
      exact (primeFactors_prod_of_primes fun q hq => Nat.prime_of_mem_primeFactors hq).symm
    have hcard_eq : n.divisors.card = ∏ p ∈ d.primeFactors, (n.factorization p + 1) := by
      rw [← hpf, Nat.card_divisors hne]
    have hself_eq : n = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
      rw [← hpf]
      have h1 := Nat.prod_factorization_pow_eq_self hne
      rw [Finsupp.prod, Nat.support_factorization] at h1
      exact h1.symm
    have hcardR : (n.divisors.card : ℝ) =
        ∏ p : d.primeFactors, ((φ n p : ℝ) + 1) := by
      rw [hcard_eq, Nat.cast_prod, ← Finset.prod_attach]
      refine Finset.prod_congr rfl fun p _ => by simp [φ]
    have hselfR : (n : ℝ) = ∏ p : d.primeFactors, (p.1 : ℝ) ^ (φ n p) := by
      conv_lhs => rw [hself_eq]
      rw [Nat.cast_prod, ← Finset.prod_attach]
      refine Finset.prod_congr rfl fun p _ => by simp [φ]
    rw [hcardR, hselfR, Finset.prod_div_distrib]
  calc
    ∑ n ∈ F, (n.divisors.card : ℝ) / (n : ℝ)
        = ∑ n ∈ F, ∏ p : d.primeFactors, (((φ n p : ℝ) + 1) / (p.1 : ℝ) ^ (φ n p)) :=
          Finset.sum_congr rfl hval
    _ = ∑ e ∈ F.image φ, ∏ p : d.primeFactors, (((e p : ℝ) + 1) / (p.1 : ℝ) ^ (e p)) := by
        rw [Finset.sum_image (fun n₁ hn₁ n₂ hn₂ h => hφ_inj n₁ hn₁ n₂ hn₂ h)]
    _ ≤ ∑ e ∈ P, ∏ p : d.primeFactors, (((e p : ℝ) + 1) / (p.1 : ℝ) ^ (e p)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro e he
          rcases Finset.mem_image.mp he with ⟨n, hn, rfl⟩
          exact hφ_mem n hn
        · intro e _ _
          exact Finset.prod_nonneg fun p _ => by positivity
    _ = ∏ p : d.primeFactors, ∑ k ∈ Finset.Icc 1 z, ((k : ℝ) + 1) / (p.1 : ℝ) ^ k := by
        exact (Finset.prod_univ_sum (fun _ : d.primeFactors => Finset.Icc 1 z)
          (fun p k => ((k : ℝ) + 1) / (p.1 : ℝ) ^ k)).symm
    _ ≤ ∏ p : d.primeFactors, (2 : ℝ) / ((p.1 : ℝ) - 2) := by
        refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun k _ => by positivity)
          fun p _ => sum_div_pow_le (prime_ge_three_of_good hM2 hd_good p.2)
    _ = g d := by
        unfold g
        exact Finset.prod_attach d.primeFactors (fun p => (2 : ℝ) / ((p : ℝ) - 2))

lemma G_lower_bound {M z : ℕ} (hM : 0 < M) (hM2 : 2 ∣ M) :
    (Real.log (((Nat.sqrt z / M : ℕ) : ℝ) + 1) / (M : ℝ)) ^ 2 ≤ G M z := by
  have h1 : 0 ≤ Real.log (((Nat.sqrt z / M : ℕ) : ℝ) + 1) / (M : ℝ) := by
    have hlog0 : 0 ≤ Real.log (((Nat.sqrt z / M : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt z / M)])
    positivity
  calc
    (Real.log (((Nat.sqrt z / M : ℕ) : ℝ) + 1) / (M : ℝ)) ^ 2
        ≤ (∑ m ∈ (Finset.Icc 1 (Nat.sqrt z)).filter (fun m => Nat.Coprime m M),
            (1 : ℝ) / (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ h1 (harmonic_coprime_lb hM) 2
    _ ≤ ∑ n ∈ (Finset.Icc 1 z).filter (fun n => Nat.Coprime n M),
          (n.divisors.card : ℝ) / (n : ℝ) := sq_harmonic_le_sum_divisors M z
    _ ≤ G M z := sum_divisors_le_G hM2

/-! ## Main Selberg sieve upper bound for shifted prime pairs -/

lemma sieve_upper_bound {a b N z : ℕ} (hab : a < b) (hz : 1 ≤ z) :
    (((Finset.Ioc 0 N).filter (fun n => (n + a).Prime ∧ (n + b).Prime)).card : ℝ) ≤
      (z : ℝ) + (N : ℝ) / G (2 * (b - a)) z + (z : ℝ) ^ 4 := by
  set M := 2 * (b - a)
  have hM2 : 2 ∣ M := dvd_mul_right 2 (b - a)
  -- Split prime pairs into `n ≤ z` and `z < n`
  have hsplit : ((Finset.Ioc 0 N).filter (fun n => (n + a).Prime ∧ (n + b).Prime)).card ≤
      z + ((Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime)).card := by
    have hsub : (Finset.Ioc 0 N).filter (fun n => (n + a).Prime ∧ (n + b).Prime) ⊆
        Finset.Icc 1 z ∪
          (Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]
      by_cases hle : n ≤ z
      · left; exact ⟨hn.1.1, hle⟩
      · right; exact ⟨hn.1, by omega, hn.2.1, hn.2.2⟩
    calc
      ((Finset.Ioc 0 N).filter (fun n => (n + a).Prime ∧ (n + b).Prime)).card
          ≤ (Finset.Icc 1 z ∪
              (Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 z).card +
            ((Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime)).card :=
          Finset.card_union_le _ _
      _ = z + ((Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime)).card := by
          simp [Nat.card_Icc]
  have hsplitR : (((Finset.Ioc 0 N).filter (fun n => (n + a).Prime ∧ (n + b).Prime)).card : ℝ) ≤
      (z : ℝ) + (((Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime)).card : ℝ) := by
    exact_mod_cast hsplit
  -- For `n > z` with `n + a` and `n + b` prime, the only `d ∈ Dz M z` dividing `(n + a) * (n + b)` is `1`
  have hsift_le :
      (((Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime)).card : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 N,
        (∑ d ∈ (Dz M z).filter (fun d => d ∣ (n + a) * (n + b)), lam M z d) ^ 2 := by
    have hcard :
        (((Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime)).card : ℝ) =
        ∑ _n ∈ (Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime), (1 : ℝ) := by
      simp
    rw [hcard]
    calc
      ∑ _n ∈ (Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime), (1 : ℝ)
          = ∑ n ∈ (Finset.Ioc 0 N).filter (fun n => z < n ∧ (n + a).Prime ∧ (n + b).Prime),
              (∑ d ∈ (Dz M z).filter (fun d => d ∣ (n + a) * (n + b)), lam M z d) ^ 2 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [Finset.mem_filter] at hn
            have honly : (Dz M z).filter (fun d => d ∣ (n + a) * (n + b)) = {1} := by
              ext d
              simp only [Finset.mem_filter, Dz, Finset.mem_Icc, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨⟨hd1, hdz⟩, _⟩, hdvd⟩
                by_contra hne1
                obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
                have hpz : p ≤ z := (Nat.le_of_dvd (by omega) hpd).trans hdz
                have hpmul : p ∣ (n + a) * (n + b) := hpd.trans hdvd
                rcases hp.dvd_mul.mp hpmul with hpa | hpb
                · rcases hn.2.2.1.eq_one_or_self_of_dvd p hpa with h1 | hself
                  · exact hp.ne_one h1
                  · omega
                · rcases hn.2.2.2.eq_one_or_self_of_dvd p hpb with h1 | hself
                  · exact hp.ne_one h1
                  · omega
              · rintro rfl
                exact ⟨⟨⟨le_rfl, hz⟩, good_one M⟩, one_dvd _⟩
            rw [honly, Finset.sum_singleton, lam_one hM2 hz, one_pow]
      _ ≤ ∑ n ∈ Finset.Ioc 0 N,
            (∑ d ∈ (Dz M z).filter (fun d => d ∣ (n + a) * (n + b)), lam M z d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  -- Expand the square and interchange sums
  have hexpand :
      ∑ n ∈ Finset.Ioc 0 N,
        (∑ d ∈ (Dz M z).filter (fun d => d ∣ (n + a) * (n + b)), lam M z d) ^ 2 =
      ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
        lam M z d₁ * lam M z d₂ * (A a b N (Nat.lcm d₁ d₂) : ℝ) := by
    calc
      ∑ n ∈ Finset.Ioc 0 N,
        (∑ d ∈ (Dz M z).filter (fun d => d ∣ (n + a) * (n + b)), lam M z d) ^ 2
          = ∑ n ∈ Finset.Ioc 0 N, ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
              if Nat.lcm d₁ d₂ ∣ (n + a) * (n + b) then lam M z d₁ * lam M z d₂ else 0 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            split_ifs with hd1
            · rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              simp [Nat.lcm_dvd_iff, hd1]
            · symm
              refine Finset.sum_eq_zero fun d₂ _ => ?_
              simp [Nat.lcm_dvd_iff, hd1]
      _ = ∑ d₁ ∈ Dz M z, ∑ n ∈ Finset.Ioc 0 N, ∑ d₂ ∈ Dz M z,
            if Nat.lcm d₁ d₂ ∣ (n + a) * (n + b) then lam M z d₁ * lam M z d₂ else 0 :=
          Finset.sum_comm
      _ = ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z, ∑ n ∈ Finset.Ioc 0 N,
            if Nat.lcm d₁ d₂ ∣ (n + a) * (n + b) then lam M z d₁ * lam M z d₂ else 0 := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
            lam M z d₁ * lam M z d₂ * (A a b N (Nat.lcm d₁ d₂) : ℝ) := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rfl
  -- Separate main term `N / G` and remainder `≤ z^4`
  have hquad_le :
      ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
        lam M z d₁ * lam M z d₂ * (A a b N (Nat.lcm d₁ d₂) : ℝ) ≤
      (N : ℝ) / G M z + (z : ℝ) ^ 4 := by
    have hdecomp :
        ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
          lam M z d₁ * lam M z d₂ * (A a b N (Nat.lcm d₁ d₂) : ℝ) =
        (N : ℝ) * (∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
            lam M z d₁ * lam M z d₂ * f (Nat.lcm d₁ d₂)) +
        ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
          lam M z d₁ * lam M z d₂ *
            ((A a b N (Nat.lcm d₁ d₂) : ℝ) - (N : ℝ) * f (Nat.lcm d₁ d₂)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      ring
    rw [hdecomp, selberg_quad_eq hM2 hz, div_eq_mul_inv]
    refine add_le_add le_rfl ?_
    have hcard_Dz : ((Dz M z).card : ℝ) ≤ (z : ℝ) := by
      have h1 : (Dz M z).card ≤ (Finset.Icc 1 z).card := Finset.card_le_card (Finset.filter_subset _ _)
      simp only [Nat.card_Icc] at h1
      exact_mod_cast (by omega : (Dz M z).card ≤ z)
    calc
      ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z,
        lam M z d₁ * lam M z d₂ *
          ((A a b N (Nat.lcm d₁ d₂) : ℝ) - (N : ℝ) * f (Nat.lcm d₁ d₂))
          ≤ ∑ d₁ ∈ Dz M z, ∑ d₂ ∈ Dz M z, (z : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
            have hgood1 : Good M d₁ := (Finset.mem_filter.mp hd₁).2
            have hgood2 : Good M d₂ := (Finset.mem_filter.mp hd₂).2
            have hd1_le : d₁ ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
            have hd2_le : d₂ ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).2
            have hlcm_good : Good M (Nat.lcm d₁ d₂) := good_lcm hgood1 hgood2
            have hlcm_le : omega (Nat.lcm d₁ d₂) ≤ z ^ 2 := by
              calc
                omega (Nat.lcm d₁ d₂) ≤ Nat.lcm d₁ d₂ := omega_le_self hM2 hlcm_good
                _ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos (good_pos hgood1) (good_pos hgood2))
                    (Nat.lcm_dvd_mul d₁ d₂)
                _ ≤ z * z := Nat.mul_le_mul hd1_le hd2_le
                _ = z ^ 2 := by ring
            have h1 := abs_lam_le_one hM2 hz hd₁
            have h2 := abs_lam_le_one hM2 hz hd₂
            have h3 := abs_A_sub_main_le (N := N) hab hlcm_good
            have h4 : (omega (Nat.lcm d₁ d₂) : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hlcm_le
            calc
              lam M z d₁ * lam M z d₂ *
                ((A a b N (Nat.lcm d₁ d₂) : ℝ) - (N : ℝ) * f (Nat.lcm d₁ d₂))
                  ≤ |lam M z d₁ * lam M z d₂ *
                    ((A a b N (Nat.lcm d₁ d₂) : ℝ) - (N : ℝ) * f (Nat.lcm d₁ d₂))| :=
                  le_abs_self _
              _ = |lam M z d₁| * |lam M z d₂| *
                    |(A a b N (Nat.lcm d₁ d₂) : ℝ) - (N : ℝ) * f (Nat.lcm d₁ d₂)| := by
                  rw [abs_mul, abs_mul]
              _ ≤ 1 * 1 * (z : ℝ) ^ 2 := by
                  have h12 : |lam M z d₁| * |lam M z d₂| ≤ 1 * 1 :=
                    mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
                  exact mul_le_mul h12 (h3.trans h4) (abs_nonneg _) (by norm_num)
              _ = (z : ℝ) ^ 2 := by ring
      _ = ((Dz M z).card : ℝ) * ((Dz M z).card : ℝ) * (z : ℝ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (z : ℝ) * (z : ℝ) * (z : ℝ) ^ 2 := by
          have hsq : ((Dz M z).card : ℝ) * ((Dz M z).card : ℝ) ≤ (z : ℝ) * (z : ℝ) :=
            mul_le_mul hcard_Dz hcard_Dz (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (z : ℝ) ^ 4 := by ring
  linarith

lemma sqrt_iter_bound (N : ℕ) :
    let s₁ := Nat.sqrt N
    let s₂ := Nat.sqrt s₁
    let z := Nat.sqrt s₂
    let r := Nat.sqrt z
    z ^ 8 ≤ N ∧ N + 1 ≤ (r + 1) ^ 16 := by
  intro s₁ s₂ z r
  constructor
  · have hz : z * z ≤ s₂ := Nat.sqrt_le s₂
    have hs2 : s₂ * s₂ ≤ s₁ := Nat.sqrt_le s₁
    have hs1 : s₁ * s₁ ≤ N := Nat.sqrt_le N
    have h4 : z ^ 4 ≤ s₁ := by
      calc
        z ^ 4 = (z * z) * (z * z) := by ring
        _ ≤ s₂ * s₂ := Nat.mul_le_mul hz hz
        _ ≤ s₁ := hs2
    calc
      z ^ 8 = z ^ 4 * z ^ 4 := by ring
      _ ≤ s₁ * s₁ := Nat.mul_le_mul h4 h4
      _ ≤ N := hs1
  · have h1 : N + 1 ≤ (s₁ + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt N
      nlinarith
    have h2 : s₁ + 1 ≤ (s₂ + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt s₁
      nlinarith
    have h3 : s₂ + 1 ≤ (z + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt s₂
      nlinarith
    have h4 : z + 1 ≤ (r + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt z
      nlinarith
    calc
      N + 1 ≤ (s₁ + 1) ^ 2 := h1
      _ ≤ ((s₂ + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = (s₂ + 1) ^ 4 := by ring
      _ ≤ ((z + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h3 4
      _ = (z + 1) ^ 8 := by ring
      _ ≤ ((r + 1) ^ 2) ^ 8 := Nat.pow_le_pow_left h4 8
      _ = (r + 1) ^ 16 := by ring

lemma sqrt_pow16_ge {a N : ℕ} (hN : a ^ 16 ≤ N) :
    a ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) := by
  have h1 : a ^ 8 ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    calc
      a ^ 8 * a ^ 8 = a ^ 16 := by ring
      _ ≤ N := hN
  have h2 : a ^ 4 ≤ Nat.sqrt (Nat.sqrt N) := by
    rw [Nat.le_sqrt]
    calc
      a ^ 4 * a ^ 4 = a ^ 8 := by ring
      _ ≤ Nat.sqrt N := h1
  have h3 : a ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := by
    rw [Nat.le_sqrt]
    calc
      a ^ 2 * a ^ 2 = a ^ 4 := by ring
      _ ≤ Nat.sqrt (Nat.sqrt N) := h2
  rw [Nat.le_sqrt]
  calc
    a * a = a ^ 2 := by ring
    _ ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := h3

lemma log_sq_mul_sqrt_le {N : ℕ} (hN : 1000000000 ≤ N) :
    2 * Real.sqrt (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤ (N : ℝ) := by
  have hN1 : (1000000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hX : (1 : ℝ) ≤ (N : ℝ) + 2 := by linarith
  have h1 : Real.log ((N : ℝ) + 2) ≤ ((N : ℝ) + 2) ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : Real.log ((N : ℝ) + 2) ≤ 8 * ((N : ℝ) + 2) ^ (1 / 8 : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg hX
  have hsq : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ 64 * ((N : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    have hm := mul_le_mul h2 h2 hlog0 (by positivity)
    have hp : (((N : ℝ) + 2) ^ (1 / 8 : ℝ)) * (((N : ℝ) + 2) ^ (1 / 8 : ℝ)) =
        ((N : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    nlinarith
  have hN2_le : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
  have hrpow_le : ((N : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hN2_le (by norm_num)
  have hN_quarter : 128 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hpos2 : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h4 : (128 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 ≤ (Real.sqrt (N : ℝ)) ^ 4 := by
      have hl : (128 * (2 * (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = 128 ^ 4 * (2 * (N : ℝ)) := by
        have hp4 : ((2 * (N : ℝ)) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 2 * (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
        rw [mul_pow, hp4]
      have hr : (Real.sqrt (N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by
        have : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (by linarith)
        calc
          (Real.sqrt (N : ℝ)) ^ 4 = ((Real.sqrt (N : ℝ)) ^ 2) ^ 2 := by ring
          _ = (N : ℝ) ^ 2 := by rw [this]
      rw [hl, hr]
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hpos2 h4
  have h2sq : 2 * (Real.log ((N : ℝ) + 2)) ^ 2 ≤ Real.sqrt (N : ℝ) := by linarith
  have hss : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by linarith)
  calc
    2 * Real.sqrt (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2
        = Real.sqrt (N : ℝ) * (2 * (Real.log ((N : ℝ) + 2)) ^ 2) := by ring
    _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left h2sq (Real.sqrt_nonneg _)
    _ = (N : ℝ) := hss

lemma shifted_prime_pairs_bound {a b : ℕ} (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Ioc 0 N).filter (fun n => (n + a).Prime ∧ (n + b).Prime)).card : ℝ) ≤
        C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2 := by
  set M := 2 * (b - a)
  have hMpos : 0 < M := by omega
  have hM2 : 2 ∣ M := dvd_mul_right 2 (b - a)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have h64M : (0 : ℝ) < 64 * (M : ℝ) := mul_pos (by norm_num) hMR
  refine ⟨(64 * (M : ℝ)) ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1000000000 : ℕ),
    Filter.eventually_ge_atTop ((4 * M ^ 2) ^ 16),
    Filter.eventually_ge_atTop (1 : ℕ)] with N hN10 hNM hN1
  have hsmall : 2 * Real.sqrt (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤ (N : ℝ) :=
    log_sq_mul_sqrt_le hN10
  set z := Nat.sqrt (Nat.sqrt (Nat.sqrt N))
  set r := Nat.sqrt z
  have hr_ge : 4 * M ^ 2 ≤ r := sqrt_pow16_ge hNM
  have hz1 : 1 ≤ z := by
    have hM2_pos : 1 ≤ 4 * M ^ 2 := by
      have : 1 ≤ M ^ 2 := one_le_pow₀ hMpos
      omega
    have hr1 : 1 ≤ r := hM2_pos.trans hr_ge
    have hrr : 1 ≤ r * r := Nat.mul_pos hr1 hr1
    exact hrr.trans (Nat.sqrt_le z)
  have hiter := sqrt_iter_bound N
  have hz8 : z ^ 8 ≤ N := hiter.1
  have hN_le_r : N + 1 ≤ (r + 1) ^ 16 := hiter.2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith)
  -- Bound `z + z^4 ≤ 2 * √N ≤ N / (log (N + 2))^2`
  have hz4_le : (z : ℝ) ^ 4 ≤ Real.sqrt (N : ℝ) := by
    have hsq : ((z : ℝ) ^ 4) ^ 2 ≤ (N : ℝ) := by
      have : ((z : ℝ) ^ 4) ^ 2 = ((z ^ 8 : ℕ) : ℝ) := by push_cast; ring
      rw [this]
      exact_mod_cast hz8
    exact Real.le_sqrt_of_sq_le hsq
  have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
    have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    simpa using pow_le_pow_right₀ hzR (by norm_num : 1 ≤ 4)
  have herr : (z : ℝ) + (z : ℝ) ^ 4 ≤ (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    calc
      ((z : ℝ) + (z : ℝ) ^ 4) * (Real.log ((N : ℝ) + 2)) ^ 2
          ≤ (2 * Real.sqrt (N : ℝ)) * (Real.log ((N : ℝ) + 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (N : ℝ) := hsmall
  -- Bound `N / G M z ≤ (64 * M)^2 * N / (log (N + 2))^2`
  set q := r / M
  have hq_ge_M : M ≤ q := by
    have hmul : M * M ≤ r := by
      have h4m : M * M ≤ 4 * M ^ 2 := by
        rw [sq]
        exact Nat.le_mul_of_pos_left (M * M) (by norm_num)
      exact h4m.trans hr_ge
    exact (Nat.le_div_iff_mul_le hMpos).mpr hmul
  have hq_ge_2 : 2 ≤ q + 1 := by omega
  have hr_le : r + 1 ≤ (q + 1) * M := by
    have hdiv : M * q + r % M = r := Nat.div_add_mod r M
    have hmod : r % M < M := Nat.mod_lt r hMpos
    calc
      r + 1 = M * q + r % M + 1 := by rw [hdiv]
      _ ≤ M * q + M := by omega
      _ = (q + 1) * M := by ring
  have hN2_le_q64 : N + 2 ≤ (q + 1) ^ 64 := by
    have h1 : N + 2 ≤ 2 * (r + 1) ^ 16 := by
      have : 1 ≤ (r + 1) ^ 16 := one_le_pow₀ (by omega)
      omega
    have h2 : r + 1 ≤ (q + 1) ^ 2 := by
      calc
        r + 1 ≤ (q + 1) * M := hr_le
        _ ≤ (q + 1) * (q + 1) := Nat.mul_le_mul_left (q + 1) (by omega)
        _ = (q + 1) ^ 2 := by ring
    have h3 : (r + 1) ^ 16 ≤ (q + 1) ^ 32 := by
      calc
        (r + 1) ^ 16 ≤ ((q + 1) ^ 2) ^ 16 := Nat.pow_le_pow_left h2 16
        _ = (q + 1) ^ 32 := by ring
    have h4 : 2 ≤ (q + 1) ^ 32 := by
      calc
        2 ≤ 2 ^ 32 := by norm_num
        _ ≤ (q + 1) ^ 32 := Nat.pow_le_pow_left hq_ge_2 32
    calc
      N + 2 ≤ 2 * (r + 1) ^ 16 := h1
      _ ≤ (q + 1) ^ 32 * (q + 1) ^ 32 := Nat.mul_le_mul h4 h3
      _ = (q + 1) ^ 64 := by ring
  have hlog_cmp : Real.log ((N : ℝ) + 2) ≤ 64 * Real.log ((q : ℝ) + 1) := by
    have hleR : (N : ℝ) + 2 ≤ ((q : ℝ) + 1) ^ (64 : ℕ) := by exact_mod_cast hN2_le_q64
    calc
      Real.log ((N : ℝ) + 2) ≤ Real.log (((q : ℝ) + 1) ^ (64 : ℕ)) :=
        Real.log_le_log (by linarith) hleR
      _ = 64 * Real.log ((q : ℝ) + 1) := by rw [Real.log_pow]; norm_num
  have hlogq_pos : 0 < Real.log ((q : ℝ) + 1) := Real.log_pos (by
    have : (2 : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hq_ge_2
    linarith)
  have hG_lb : (Real.log ((N : ℝ) + 2) / (64 * (M : ℝ))) ^ 2 ≤ G M z := by
    have hdiv_le : Real.log ((N : ℝ) + 2) / (64 * (M : ℝ)) ≤
        Real.log ((q : ℝ) + 1) / (M : ℝ) := by
      rw [div_le_div_iff₀ h64M hMR]
      have hm := mul_le_mul_of_nonneg_right hlog_cmp hMR.le
      calc
        Real.log ((N : ℝ) + 2) * (M : ℝ) ≤ 64 * Real.log ((q : ℝ) + 1) * (M : ℝ) := hm
        _ = Real.log ((q : ℝ) + 1) * (64 * (M : ℝ)) := by ring
    have h1 : (Real.log ((N : ℝ) + 2) / (64 * (M : ℝ))) ^ 2 ≤
        (Real.log ((q : ℝ) + 1) / (M : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hlog_pos.le h64M.le) hdiv_le 2
    exact h1.trans (G_lower_bound hMpos hM2)
  have hG_lb_pos : 0 < (Real.log ((N : ℝ) + 2) / (64 * (M : ℝ))) ^ 2 :=
    sq_pos_of_pos (div_pos hlog_pos h64M)
  have hmain : (N : ℝ) / G M z ≤ (64 * (M : ℝ)) ^ 2 * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2 := by
    calc
      (N : ℝ) / G M z
          ≤ (N : ℝ) / ((Real.log ((N : ℝ) + 2) / (64 * (M : ℝ))) ^ 2) :=
            div_le_div_of_nonneg_left hNpos.le hG_lb_pos hG_lb
      _ = (64 * (M : ℝ)) ^ 2 * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2 := by
            rw [div_pow]; field_simp [hlog_pos.ne', hMR.ne']
  have hsieve := sieve_upper_bound (N := N) (z := z) hab hz1
  calc
    (((Finset.Ioc 0 N).filter (fun n => (n + a).Prime ∧ (n + b).Prime)).card : ℝ)
        ≤ (z : ℝ) + (N : ℝ) / G M z + (z : ℝ) ^ 4 := hsieve
    _ = (N : ℝ) / G M z + ((z : ℝ) + (z : ℝ) ^ 4) := by ring
    _ ≤ (64 * (M : ℝ)) ^ 2 * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2 +
          (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2 := add_le_add hmain herr
    _ = ((64 * (M : ℝ)) ^ 2 + 1) * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2 := by ring

end OMASelberg

theorem HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_case2Proof :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro k m _ _ hinj _ i₁ i₂ hne
  refine Filter.Eventually.of_forall fun s => ?_
  intro W r _
  have hWpos : 0 < W := by
    show 0 < 2 * ∏ q ∈ s, (q : ℕ)
    have : 0 < ∏ q ∈ s, (q : ℕ) := Finset.prod_pos fun q _ => q.2.1.pos
    omega
  have hmne : m i₁ ≠ m i₂ := fun h => hne (hinj h)
  have hpair : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ N : ℕ in Filter.atTop,
      (((Finset.Ioc 0 N).filter (fun n => (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) ≤
        C₀ * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2 := by
    rcases lt_or_gt_of_ne hmne with hlt | hgt
    · exact OMASelberg.shifted_prime_pairs_bound hlt
    · obtain ⟨C₀, hC₀, hEv⟩ := OMASelberg.shifted_prime_pairs_bound hgt
      refine ⟨C₀, hC₀, ?_⟩
      filter_upwards [hEv] with N hN
      have heq : (Finset.Ioc 0 N).filter (fun n => (n + m i₁).Prime ∧ (n + m i₂).Prime) =
          (Finset.Ioc 0 N).filter (fun n => (n + m i₂).Prime ∧ (n + m i₁).Prime) := by
        ext n; simp [and_comm]
      rw [heq]
      exact hN
  obtain ⟨C₀, hC₀, hEv⟩ := hpair
  refine ⟨(W : ℝ) * C₀, by positivity, ?_⟩
  filter_upwards [hEv, Filter.eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlogpos : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith)
  have hsub : (Finset.Ioc 0 N).filter (fun n : ℕ =>
      (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime) ⊆
      (Finset.Ioc 0 N).filter (fun n : ℕ => (n + m i₁).Prime ∧ (n + m i₂).Prime) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  have hcard_le :
      (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) ≤
      C₀ * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2 :=
    (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hN
  calc
    (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
      (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ)
        ≤ (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
            (C₀ * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ = (W : ℝ) * C₀ := by
        field_simp [hNpos.ne', hlogpos.ne']



theorem HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_case2Proof : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.main HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_case1Proof HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_case2Proof

end OMACombCase2


theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.main OMACombCase1.HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_case1Proof OMACombCase2.HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_case2Proof
