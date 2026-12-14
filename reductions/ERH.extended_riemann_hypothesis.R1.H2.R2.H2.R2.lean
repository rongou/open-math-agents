import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! A coefficient test at the single expansion center zero for the Taylor grids.
The Cauchy product of the Taylor series with its reciprocal gives a uniform
lower bound on every smaller disk, once their two norm majorants converge. -/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R2

open Complex Filter NumberField

/-- The arithmetic Taylor coefficients at zero satisfy the local reciprocal recurrence. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d*((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    let b := fun j : ℕ => iteratedDeriv j (fun w => (F w)⁻¹) 0 / j.factorial
    ∑ k ∈ Finset.range (n+1), a k * b (n-k) =
      if n=0 then 1 else 0

/-- Both coefficient majorants converge at every radius below one.
The reciprocal coefficients use only derivatives of the Dirichlet series near two. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℝ), 0 ≤ r → r < 1 →
    let T := fun w : ℂ => (2+w)/(1-w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1-w)^d*((T w-1)*dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    let b := fun j : ℕ => iteratedDeriv j (fun w => (F w)⁻¹) 0 / j.factorial
    Summable (fun j => ‖a j‖*r^j) ∧ Summable (fun j => ‖b j‖*r^j)

theorem section_margin (a b : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (ha : Summable fun j => ‖a j‖ * r^j) (hb : Summable fun j => ‖b j‖ * r^j)
    (hab : ∀ n : ℕ, ∑ k ∈ Finset.range (n+1), a k * b (n-k) = if n=0 then 1 else 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ l ≥ N, ∀ w : ℂ, ‖w‖ ≤ r →
      c < ‖∑ j ∈ Finset.range l, a j*w^j‖ := by
  let S := {w : ℂ | ‖w‖ ≤ r}
  have bound (u : ℕ → ℂ) (j : ℕ) (w : ℂ) (hw : w ∈ S) :
      ‖u j*w^j‖ ≤ ‖u j‖*r^j := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw j) (norm_nonneg _)
  let M := 1 + ∑' j, ‖b j‖*r^j
  have hsum : 0 ≤ ∑' j, ‖b j‖*r^j := tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)
  have hM : 0 < M := by dsimp [M]; linarith
  let c := 1/(2*M)
  have hc : 0 < c := by dsimp [c]; positivity
  have uniform := tendstoUniformlyOn_tsum_nat (f := fun j (w : ℂ) => a j*w^j) ha (bound a)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp uniform c hc)
  refine ⟨c,hc,N,?_⟩
  intro l hl w hw
  have absSum (u : ℕ → ℂ) (hu : Summable fun j => ‖u j‖*r^j) :
      Summable fun j => ‖u j*w^j‖ :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => bound u j w hw)
  let A := ∑' j, a j*w^j
  let B := ∑' j, b j*w^j
  have product : A*B = 1 := by
    dsimp [A, B]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (absSum a ha) (absSum b hb)]
    have terms (n : ℕ) : ∑ k ∈ Finset.range (n+1), a k*w^k*(b (n-k)*w^(n-k)) =
        (if n=0 then (1:ℂ) else 0)*w^n := by
      rw [← hab n, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have e : k + (n-k) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      calc a k*w^k*(b (n-k)*w^(n-k)) = a k*b (n-k)*(w^k*w^(n-k)) := by ring
           _ = _ := by rw [← pow_add, e]
    simp_rw [terms]
    simp
  have boundB : ‖B‖ ≤ M := by
    calc ‖B‖ ≤ ∑' j, ‖b j*w^j‖ := norm_tsum_le_tsum_norm (absSum b hb)
         _ ≤ ∑' j, ‖b j‖*r^j := (absSum b hb).tsum_le_tsum (fun j => bound b j w hw) hb
         _ ≤ M := by dsimp [M]; linarith
  have boundA : 2*c ≤ ‖A‖ := by
    have hprod : 1 ≤ ‖A‖*M := calc
      (1 : ℝ) = ‖A‖*‖B‖ := by rw [← norm_mul, product, norm_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left boundB (norm_nonneg _)
    have hfactor : 2*c = 1/M := by dsimp [c]; field_simp
    rw [hfactor, div_le_iff₀ hM]
    exact hprod
  have hdist := hN l hl w hw
  rw [dist_eq_norm] at hdist
  have tri := norm_le_norm_sub_add A (∑ j ∈ Finset.range l, a j*w^j)
  change ‖A - ∑ j ∈ Finset.range l, a j*w^j‖ < c at hdist
  linarith only [tri, hdist, boundA]

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2.H2 := by
  intro hrec hsum K _ _ T d F a P m L
  let r := (m:ℝ)/(m+1)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let b := fun j : ℕ => iteratedDeriv j (fun w => (F w)⁻¹) 0 / j.factorial
  obtain ⟨ha,hb⟩ := hsum K r hr hr1
  obtain ⟨c,hc,N,hN⟩ := section_margin a b
    hr ha hb (hrec K)
  obtain ⟨t,ht⟩ := exists_nat_gt (2/c)
  let n := max L (max N t)
  have hnL : L ≤ n := le_max_left _ _
  have hnN : N ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hnt : t ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  let l := (n+1)^2+2
  have hl : N ≤ l := by dsimp [l]; nlinarith only [hnN, Nat.zero_le (n^2)]
  have hnreal : 2/c < (n:ℝ)+1 := by
    have htn : (t:ℝ) ≤ n := by exact_mod_cast hnt
    linarith only [ht,htn]
  have small : 1/((n:ℝ)+1) < c/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    rw [div_lt_iff₀ hc] at hnreal
    linarith only [hnreal]
  let B := ∑ j ∈ Finset.range l, ‖a j‖*(j:ℝ)
  obtain ⟨q,hq⟩ := exists_nat_gt (4*B/c)
  let D := q+1
  have hD : 0 < D := Nat.succ_pos _
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hD
  have hqD : (q:ℝ) ≤ D := by dsimp [D]; norm_num
  have spacing : 2*B/(D:ℝ) < c/2 := by
    rw [div_lt_iff₀ hDr]
    have hchoice : 4*B/c < (D:ℝ) := hq.trans_le hqD
    rw [div_lt_iff₀ hc] at hchoice
    linarith only [hchoice]
  refine ⟨n,D,hnL,hD,?_⟩
  intro _ _ j hj k hk v hv
  have hmargin := hN l hl v hv
  change c < ‖P l v‖ at hmargin
  change 1/((n:ℝ)+1)+2*B/(D:ℝ) < ‖P l v‖
  linarith only [small, spacing, hmargin]

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R2
