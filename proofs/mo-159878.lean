import OMAStatements.S_mo_159878
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

private noncomputable def heatTerm (n : ℕ) (t x : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) * Real.cos ((2 : ℝ) ^ n * x)

private noncomputable def heatSol (t x : ℝ) : ℝ :=
  ∑' n : ℕ, heatTerm n t x

private lemma exp_neg_le_inv_sq {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 4 / y ^ 2 := by
  have hy2 : 0 < y / 2 := by linarith
  have h1 : y / 2 ≤ Real.exp (y / 2) := by
    have := Real.add_one_le_exp (y / 2)
    linarith
  have h2 : (y / 2) ^ 2 ≤ Real.exp y := by
    have hsq : Real.exp (y / 2) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [← hsq]
    nlinarith
  have hpos : 0 < (y / 2) ^ 2 := by positivity
  rw [Real.exp_neg]
  calc
    (Real.exp y)⁻¹ ≤ ((y / 2) ^ 2)⁻¹ := inv_anti₀ hpos h2
    _ = 4 / y ^ 2 := by field_simp; ring

private lemma summable_half_pow : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma summable_heatTerm (t x : ℝ) (ht : 0 ≤ t) :
    Summable (fun n : ℕ => heatTerm n t x) := by
  refine Summable.of_norm_bounded summable_half_pow (fun n => ?_)
  rw [Real.norm_eq_abs]
  simp only [heatTerm, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-((4 : ℝ) ^ n) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
    nlinarith
  have hcos : |Real.cos ((2 : ℝ) ^ n * x)| ≤ 1 := Real.abs_cos_le_one _
  have hhalf : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  calc
    (1 / 2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) * |Real.cos ((2 : ℝ) ^ n * x)|
        ≤ (1 / 2 : ℝ) ^ n * 1 * 1 := by
          gcongr
    _ = (1 / 2 : ℝ) ^ n := by ring

private lemma norm_dt_bound {t₀ s : ℝ} (ht₀ : 0 < t₀) (hs : t₀ < s) (n : ℕ) (x : ℝ) :
    ‖-(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * s) *
      Real.cos ((2 : ℝ) ^ n * x)‖ ≤ (4 / t₀ ^ 2) * (1 / 2 : ℝ) ^ n := by
  rw [Real.norm_eq_abs]
  have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have h4s : 0 < (4 : ℝ) ^ n * s := mul_pos h4n (lt_trans ht₀ hs)
  have hexp : Real.exp (-((4 : ℝ) ^ n) * s) ≤ 4 / ((4 : ℝ) ^ n * s) ^ 2 := by
    rw [show -((4 : ℝ) ^ n) * s = -((4 : ℝ) ^ n * s) by ring]
    exact exp_neg_le_inv_sq h4s
  have hcos : |Real.cos ((2 : ℝ) ^ n * x)| ≤ 1 := Real.abs_cos_le_one _
  have hbound : (4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * s) ≤ 4 / t₀ ^ 2 := by
    have h1 : (4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * s) ≤
        (4 : ℝ) ^ n * (4 / ((4 : ℝ) ^ n * s) ^ 2) :=
      mul_le_mul_of_nonneg_left hexp (le_of_lt h4n)
    have h2 : (4 : ℝ) ^ n * (4 / ((4 : ℝ) ^ n * s) ^ 2) = 4 / ((4 : ℝ) ^ n * s ^ 2) := by
      field_simp
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    have hden : t₀ ^ 2 ≤ (4 : ℝ) ^ n * s ^ 2 := by
      have hs2 : t₀ ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 / ((4 : ℝ) ^ n * s ^ 2) ≤ 4 / t₀ ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    linarith
  have hhalf : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  calc
    |-(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * s) * Real.cos ((2 : ℝ) ^ n * x)|
        = (1 / 2 : ℝ) ^ n * ((4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * s)) *
            |Real.cos ((2 : ℝ) ^ n * x)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg hhalf, abs_of_pos h4n, abs_of_pos (Real.exp_pos _)]
          ring
    _ ≤ (1 / 2 : ℝ) ^ n * (4 / t₀ ^ 2) * 1 := by
          gcongr
    _ = (4 / t₀ ^ 2) * (1 / 2 : ℝ) ^ n := by ring

private lemma norm_dx_bound {t : ℝ} (ht : 0 < t) (n : ℕ) (x : ℝ) :
    ‖-(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) *
      Real.sin ((2 : ℝ) ^ n * x)‖ ≤ (4 / t ^ 2) * (1 / 2 : ℝ) ^ n := by
  rw [Real.norm_eq_abs]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have h2le4 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hexp : Real.exp (-((4 : ℝ) ^ n) * t) ≤ 4 / ((4 : ℝ) ^ n * t) ^ 2 := by
    rw [show -((4 : ℝ) ^ n) * t = -((4 : ℝ) ^ n * t) by ring]
    exact exp_neg_le_inv_sq (mul_pos h4n ht)
  have hsin : |Real.sin ((2 : ℝ) ^ n * x)| ≤ 1 := Real.abs_sin_le_one _
  have hbound : (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) ≤ 4 / t ^ 2 := by
    have h1 : (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) ≤
        (4 : ℝ) ^ n * (4 / ((4 : ℝ) ^ n * t) ^ 2) := by
      calc
        (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t)
            ≤ (4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) :=
          mul_le_mul_of_nonneg_right h2le4 (le_of_lt (Real.exp_pos _))
        _ ≤ (4 : ℝ) ^ n * (4 / ((4 : ℝ) ^ n * t) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (le_of_lt h4n)
    have h2 : (4 : ℝ) ^ n * (4 / ((4 : ℝ) ^ n * t) ^ 2) = 4 / ((4 : ℝ) ^ n * t ^ 2) := by
      field_simp
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
    have hden : t ^ 2 ≤ (4 : ℝ) ^ n * t ^ 2 := by nlinarith [sq_nonneg t]
    have h3 : 4 / ((4 : ℝ) ^ n * t ^ 2) ≤ 4 / t ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    linarith
  have hhalf : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  calc
    |-(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) * Real.sin ((2 : ℝ) ^ n * x)|
        = (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t)) *
            |Real.sin ((2 : ℝ) ^ n * x)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_nonneg hhalf, abs_of_pos h2n, abs_of_pos (Real.exp_pos _)]
          ring
    _ ≤ (1 / 2 : ℝ) ^ n * (4 / t ^ 2) * 1 := by
          gcongr
    _ = (4 / t ^ 2) * (1 / 2 : ℝ) ^ n := by ring

private lemma deriv_t_heatSol {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => heatSol s x) t =
      ∑' n : ℕ, -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n *
        Real.exp (-((4 : ℝ) ^ n) * t) * Real.cos ((2 : ℝ) ^ n * x) := by
  have ht2 : 0 < t / 2 := by linarith
  have hsum_u : Summable (fun n : ℕ => (4 / (t / 2) ^ 2) * (1 / 2 : ℝ) ^ n) :=
    summable_half_pow.mul_left _
  have hderiv :
      HasDerivAt (fun s => ∑' n : ℕ, heatTerm n s x)
        (∑' n : ℕ, -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n *
          Real.exp (-((4 : ℝ) ^ n) * t) * Real.cos ((2 : ℝ) ^ n * x)) t := by
    refine hasDerivAt_tsum_of_isPreconnected
      (t := Set.Ioi (t / 2))
      (g := fun n s => heatTerm n s x)
      (g' := fun n s => -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n *
        Real.exp (-((4 : ℝ) ^ n) * s) * Real.cos ((2 : ℝ) ^ n * x))
      hsum_u isOpen_Ioi isPreconnected_Ioi ?_ ?_
      (Set.mem_Ioi.mpr (by linarith)) (summable_heatTerm t x (le_of_lt ht))
      (Set.mem_Ioi.mpr (by linarith))
    · intro n s _
      have h1 : HasDerivAt (fun s : ℝ => -((4 : ℝ) ^ n) * s) (-((4 : ℝ) ^ n)) s := by
        have := (hasDerivAt_id s).const_mul (-((4 : ℝ) ^ n))
        rwa [mul_one] at this
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-((4 : ℝ) ^ n) * s))
          (Real.exp (-((4 : ℝ) ^ n) * s) * (-((4 : ℝ) ^ n))) s :=
        (Real.hasDerivAt_exp _).comp s h1
      have h3 : HasDerivAt (fun s : ℝ => heatTerm n s x)
          ((1 / 2 : ℝ) ^ n * (Real.exp (-((4 : ℝ) ^ n) * s) * (-((4 : ℝ) ^ n))) *
            Real.cos ((2 : ℝ) ^ n * x)) s :=
        (h2.const_mul ((1 / 2 : ℝ) ^ n)).mul_const (Real.cos ((2 : ℝ) ^ n * x))
      have heq : (1 / 2 : ℝ) ^ n * (Real.exp (-((4 : ℝ) ^ n) * s) * (-((4 : ℝ) ^ n))) *
            Real.cos ((2 : ℝ) ^ n * x) =
          -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * s) *
            Real.cos ((2 : ℝ) ^ n * x) := by ring
      exact heq ▸ h3
    · intro n s hs
      exact norm_dt_bound ht2 hs n x
  exact hderiv.deriv

private lemma deriv_x_heatSol {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun y => heatSol t y) x =
      ∑' n : ℕ, -(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n *
        Real.exp (-((4 : ℝ) ^ n) * t) * Real.sin ((2 : ℝ) ^ n * x) := by
  have hsum_u : Summable (fun n : ℕ => (4 / t ^ 2) * (1 / 2 : ℝ) ^ n) :=
    summable_half_pow.mul_left _
  have hderiv :
      HasDerivAt (fun y => ∑' n : ℕ, heatTerm n t y)
        (∑' n : ℕ, -(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n *
          Real.exp (-((4 : ℝ) ^ n) * t) * Real.sin ((2 : ℝ) ^ n * x)) x := by
    refine hasDerivAt_tsum
      (g' := fun n y => -(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n *
        Real.exp (-((4 : ℝ) ^ n) * t) * Real.sin ((2 : ℝ) ^ n * y))
      hsum_u ?_ ?_ (summable_heatTerm t 0 (le_of_lt ht)) x
    · intro n y
      have h1 : HasDerivAt (fun y : ℝ => (2 : ℝ) ^ n * y) ((2 : ℝ) ^ n) y := by
        have := (hasDerivAt_id y).const_mul ((2 : ℝ) ^ n)
        rwa [mul_one] at this
      have h2 : HasDerivAt (fun y : ℝ => Real.cos ((2 : ℝ) ^ n * y))
          (-Real.sin ((2 : ℝ) ^ n * y) * (2 : ℝ) ^ n) y :=
        (Real.hasDerivAt_cos _).comp y h1
      have h3 : HasDerivAt (fun y : ℝ => heatTerm n t y)
          (((1 / 2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t)) *
            (-Real.sin ((2 : ℝ) ^ n * y) * (2 : ℝ) ^ n)) y :=
        h2.const_mul ((1 / 2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t))
      have heq : ((1 / 2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t)) *
            (-Real.sin ((2 : ℝ) ^ n * y) * (2 : ℝ) ^ n) =
          -(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) *
            Real.sin ((2 : ℝ) ^ n * y) := by ring
      exact heq ▸ h3
    · intro n y
      exact norm_dx_bound ht n y
  exact hderiv.deriv

private lemma deriv_xx_heatSol {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun r => deriv (fun y => heatSol t y) r) x =
      ∑' n : ℕ, -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n *
        Real.exp (-((4 : ℝ) ^ n) * t) * Real.cos ((2 : ℝ) ^ n * x) := by
  have hfun : (fun r => deriv (fun y => heatSol t y) r) =
      (fun r => ∑' n : ℕ, -(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n *
        Real.exp (-((4 : ℝ) ^ n) * t) * Real.sin ((2 : ℝ) ^ n * r)) := by
    funext r
    exact deriv_x_heatSol ht r
  rw [hfun]
  have ht2 : 0 < t / 2 := by linarith
  have hsum_u : Summable (fun n : ℕ => (4 / (t / 2) ^ 2) * (1 / 2 : ℝ) ^ n) :=
    summable_half_pow.mul_left _
  have hsum0 : Summable (fun n : ℕ =>
      -(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) *
        Real.sin ((2 : ℝ) ^ n * (0 : ℝ))) := by
    simp
  have hderiv :
      HasDerivAt
        (fun r => ∑' n : ℕ, -(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n *
          Real.exp (-((4 : ℝ) ^ n) * t) * Real.sin ((2 : ℝ) ^ n * r))
        (∑' n : ℕ, -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n *
          Real.exp (-((4 : ℝ) ^ n) * t) * Real.cos ((2 : ℝ) ^ n * x)) x := by
    refine hasDerivAt_tsum
      (g := fun n r => -(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n *
        Real.exp (-((4 : ℝ) ^ n) * t) * Real.sin ((2 : ℝ) ^ n * r))
      (g' := fun n r => -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n *
        Real.exp (-((4 : ℝ) ^ n) * t) * Real.cos ((2 : ℝ) ^ n * r))
      hsum_u ?_ ?_ hsum0 x
    · intro n r
      have h1 : HasDerivAt (fun r : ℝ => (2 : ℝ) ^ n * r) ((2 : ℝ) ^ n) r := by
        have := (hasDerivAt_id r).const_mul ((2 : ℝ) ^ n)
        rwa [mul_one] at this
      have h2 : HasDerivAt (fun r : ℝ => Real.sin ((2 : ℝ) ^ n * r))
          (Real.cos ((2 : ℝ) ^ n * r) * (2 : ℝ) ^ n) r :=
        (Real.hasDerivAt_sin _).comp r h1
      have h3 : HasDerivAt
          (fun r : ℝ => -(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n *
            Real.exp (-((4 : ℝ) ^ n) * t) * Real.sin ((2 : ℝ) ^ n * r))
          ((-(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t)) *
            (Real.cos ((2 : ℝ) ^ n * r) * (2 : ℝ) ^ n)) r :=
        h2.const_mul (-(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t))
      have h2sq : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
      have heq : (-(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t)) *
            (Real.cos ((2 : ℝ) ^ n * r) * (2 : ℝ) ^ n) =
          -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t) *
            Real.cos ((2 : ℝ) ^ n * r) := by
        calc
          (-(1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * t)) *
              (Real.cos ((2 : ℝ) ^ n * r) * (2 : ℝ) ^ n)
              = -(1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) *
                  Real.exp (-((4 : ℝ) ^ n) * t) * Real.cos ((2 : ℝ) ^ n * r) := by ring
          _ = -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n *
                  Real.exp (-((4 : ℝ) ^ n) * t) * Real.cos ((2 : ℝ) ^ n * r) := by rw [h2sq]
      exact heq ▸ h3
    · intro n r
      exact norm_dt_bound ht2 (by linarith : t / 2 < t) n r
  exact hderiv.deriv

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159878.main) := by
  intro h
  have hinit : ∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, |heatSol 0 x| ≤ B := by
    refine ⟨∑' n : ℕ, (1 / 2 : ℝ) ^ n, fun x _ => ?_⟩
    have hnorm : ∀ n : ℕ, ‖heatTerm n 0 x‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      rw [Real.norm_eq_abs]
      simp only [heatTerm, mul_zero, Real.exp_zero, mul_one, abs_mul, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hcos : |Real.cos ((2 : ℝ) ^ n * x)| ≤ 1 := Real.abs_cos_le_one _
      have hhalf : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      calc
        (1 / 2 : ℝ) ^ n * |Real.cos ((2 : ℝ) ^ n * x)| ≤ (1 / 2 : ℝ) ^ n * 1 :=
          mul_le_mul_of_nonneg_left hcos hhalf
        _ = (1 / 2 : ℝ) ^ n := mul_one _
    have hsum_norm : Summable (fun n : ℕ => ‖heatTerm n 0 x‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm summable_half_pow
    have := norm_tsum_le_tsum_norm hsum_norm
    rw [Real.norm_eq_abs] at this
    calc
      |heatSol 0 x| ≤ ∑' n : ℕ, ‖heatTerm n 0 x‖ := this
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
        Summable.tsum_le_tsum hnorm hsum_norm summable_half_pow
  have hpde : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      deriv (fun s => heatSol s x) t -
        deriv (fun r => deriv (fun y => heatSol t y) r) x = 0 := by
    intro t ht x _
    rw [deriv_t_heatSol ht.1 x, deriv_xx_heatSol ht.1 x, sub_self]
  have hbc : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun y => heatSol t y) 0 = 0 ∧ deriv (fun y => heatSol t y) Real.pi = 0 := by
    intro t ht
    constructor
    · rw [deriv_x_heatSol ht.1 0]
      simp
    · rw [deriv_x_heatSol ht.1 Real.pi]
      have hsin : ∀ n : ℕ, Real.sin ((2 : ℝ) ^ n * Real.pi) = 0 := by
        intro n
        rw [show (2 : ℝ) ^ n * Real.pi = ((2 ^ n : ℕ) : ℝ) * Real.pi by push_cast; rfl]
        exact Real.sin_nat_mul_pi (2 ^ n)
      simp [hsin]
  obtain ⟨M, hM⟩ := h 1 zero_lt_one heatSol hinit hpde hbc
  obtain ⟨k, hk⟩ := exists_nat_gt ((max M 0 + 3) / Real.exp (-1))
  set m : ℕ := k + 2
  have hm2 : 2 ≤ m := by omega
  set tm : ℝ := ((4 : ℝ) ^ m)⁻¹
  have htm_pos : 0 < tm := by positivity
  have htm_lt1 : tm < 1 := by
    have h4m : (1 : ℝ) < (4 : ℝ) ^ m := one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by omega)
    exact inv_lt_one_of_one_lt₀ h4m
  have hpi2_mem : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi := by
    constructor <;> linarith [Real.pi_pos]
  have hbound := hM tm ⟨htm_pos, htm_lt1⟩ (Real.pi / 2) hpi2_mem
  rw [deriv_t_heatSol htm_pos (Real.pi / 2)] at hbound
  set g : ℕ → ℝ := fun n =>
    (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * tm) *
      Real.cos ((2 : ℝ) ^ n * (Real.pi / 2))
  have hg_sum : Summable g := by
    have hsum_u : Summable (fun n : ℕ => (4 / (tm / 2) ^ 2) * (1 / 2 : ℝ) ^ n) :=
      summable_half_pow.mul_left _
    refine Summable.of_norm_bounded hsum_u (fun n => ?_)
    have := norm_dt_bound (by linarith : 0 < tm / 2) (by linarith : tm / 2 < tm) n (Real.pi / 2)
    simpa only [g, neg_mul, norm_neg] using this
  have hdt_neg :
      (∑' n : ℕ, -(1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n * Real.exp (-((4 : ℝ) ^ n) * tm) *
        Real.cos ((2 : ℝ) ^ n * (Real.pi / 2))) = -(∑' n : ℕ, g n) := by
    rw [← tsum_neg]
    congr 1
    funext n
    simp only [g]
    ring
  rw [hdt_neg, abs_neg] at hbound
  have hcos_ge2 : ∀ n : ℕ, 2 ≤ n → Real.cos ((2 : ℝ) ^ n * (Real.pi / 2)) = 1 := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have harg : (2 : ℝ) ^ (j + 2) * (Real.pi / 2) = ((2 ^ j : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.cos_nat_mul_two_pi]
  have hg_nonneg : ∀ n : ℕ, 2 ≤ n → 0 ≤ g n := by
    intro n hn
    simp only [g, hcos_ge2 n hn, mul_one]
    positivity
  have hg_split :
      ∑' n : ℕ, g n = g 0 + g 1 + ∑' n : ℕ, g (n + 2) := by
    have h1 := hg_sum.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
    linarith
  have hg0 : g 0 = 0 := by
    simp [g, Real.cos_pi_div_two]
  have hg1 : -2 ≤ g 1 := by
    simp only [g, pow_one]
    have hcos1 : Real.cos (2 * (Real.pi / 2)) = -1 := by
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    rw [hcos1]
    have hexp1 : Real.exp (-4 * tm) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    linarith
  have htail_ge : g m ≤ ∑' n : ℕ, g (n + 2) := by
    have hsum_tail : Summable (fun n : ℕ => g (n + 2)) :=
      (summable_nat_add_iff 2).mpr hg_sum
    have hle := hsum_tail.le_tsum k (fun j _ => hg_nonneg (j + 2) (by omega))
    simpa [m] using hle
  have hgm : g m = (2 : ℝ) ^ m * Real.exp (-1) := by
    simp only [g, hcos_ge2 m hm2, mul_one]
    have h4tm : -((4 : ℝ) ^ m) * tm = -1 := by
      have hne : (4 : ℝ) ^ m ≠ 0 := by positivity
      simp only [tm]
      field_simp [hne]
    have hhalf4 : (1 / 2 : ℝ) ^ m * (4 : ℝ) ^ m = (2 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    rw [h4tm, hhalf4]
  have h2m_gt : (max M 0 + 3) / Real.exp (-1) < (2 : ℝ) ^ m := by
    have hk_le : (k : ℝ) < (2 : ℝ) ^ m := by
      have hnat : k < 2 ^ m := lt_trans (by omega : k < m) Nat.lt_two_pow_self
      exact_mod_cast hnat
    linarith
  have hgm_gt : max M 0 + 3 < g m := by
    rw [hgm]
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
    rwa [div_lt_iff₀ hexp_pos] at h2m_gt
  have hsum_gt : M < ∑' n : ℕ, g n := by
    have hMle : M ≤ max M 0 := le_max_left M 0
    linarith
  have habs_ge : ∑' n : ℕ, g n ≤ |∑' n : ℕ, g n| := le_abs_self _
  linarith
