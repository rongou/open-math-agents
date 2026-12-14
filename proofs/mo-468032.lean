import OMAStatements.S_mo_468032

/-!
# Proof of MathOverflow 468032: `|J_ν(x)| ≤ 1` for all `ν ≥ 0, x ≥ 0`

Clean, elementary real-analysis proof using:
1. Entire Bessel core `besselG ν x` and exact recurrences;
2. `ν = 0`: Lyapunov energy `J₀(x)² + J₁(x)²` is nonincreasing from `1`;
3. `ν > 0`:
   - Poisson integral for `besselG α u` (`|besselG α u| ≤ 1 / Γ(α + 1)`),
   - Neumann integral `J_ν(t)² = (2/π) ∫₀^{π/2} J_{2ν}(2 t cos θ) dθ`,
   - Laplace transform `∫₀^∞ e^{-st} (α/t) J_α(a t) dt = exp(-α arsinh(s/a)) ≤ 1`
     via the Bessel ODE in `u = arsinh(s/a)`,
   - Finite telescoping sum `J_ν(x)² ≤ ∫₀^x (2ν/t) J_ν(t)² dt` + Fubini + `s → 0⁺`.
-/

open MeasureTheory Filter Set Real intervalIntegral
open scoped Topology Nat

open OMA.S_mo_468032 (besselJ)

namespace OMABessel468032

/-- Entire even Bessel core: `besselJ ν x = (x / 2) ^ ν * besselG ν x` for `x > 0`. -/
noncomputable def besselG (ν x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) *
    (x / 2) ^ (2 * m)

/-! ## Section 1: Gamma, Pochhammer, and Beta/Trigonometric Integrals -/

lemma gamma_add_nat_pos {ν : ℝ} (hν : 0 ≤ ν) (m : ℕ) :
    0 < Real.Gamma ((m : ℝ) + ν + 1) :=
  Real.Gamma_pos_of_pos (by positivity)

lemma gamma_add_nat_ge {ν : ℝ} (hν : 0 ≤ ν) (m : ℕ) :
    (m.factorial : ℝ) * Real.Gamma (ν + 1) ≤ Real.Gamma ((m : ℝ) + ν + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : (m : ℝ) + ν + 1 ≠ 0 := by positivity
    have hstep : Real.Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) =
        ((m : ℝ) + ν + 1) * Real.Gamma ((m : ℝ) + ν + 1) := by
      rw [show (((m + 1 : ℕ) : ℝ) + ν + 1) = ((m : ℝ) + ν + 1) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hpos
    rw [hstep, Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + ν + 1 := by push_cast; linarith
    have hGpos : 0 ≤ (m.factorial : ℝ) * Real.Gamma (ν + 1) := by
      have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
      positivity
    calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * Real.Gamma (ν + 1)
        = ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * Real.Gamma (ν + 1)) := by ring
      _ ≤ ((m : ℝ) + ν + 1) * Real.Gamma ((m : ℝ) + ν + 1) :=
          mul_le_mul hm1 ih hGpos (by positivity)

lemma gamma_half_div_fact (m : ℕ) :
    Real.Gamma ((m : ℝ) + 1 / 2) / (√π * ((2 * m).factorial : ℝ)) =
      1 / ((2 : ℝ) ^ (2 * m) * (m.factorial : ℝ)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, Real.Gamma_one_half_eq, div_one]
    exact div_self (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  | succ m ih =>
    have h1 : (((m + 1 : ℕ) : ℝ) + 1 / 2) = ((m : ℝ) + 1 / 2) + 1 := by push_cast; ring
    have hne : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [h1, Real.Gamma_add_one hne]
    have hfact : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfact]
    have hsqrt : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2pow : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    have hLHS : ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) /
        (√π * (((2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) : ℕ) : ℝ)) =
        ((m : ℝ) + 1 / 2) / (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) *
          (Real.Gamma ((m : ℝ) + 1 / 2) / (√π * ((2 * m).factorial : ℝ))) := by
      push_cast; field_simp
    rw [hLHS, ih, Nat.factorial_succ]
    push_cast
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    field_simp

/-- Falling factorial `descPoch X k = X (X - 1) ⋯ (X - k + 1)`. -/
def descPoch (X : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => descPoch X k * (X - k)

lemma descPoch_add (X Y : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * descPoch X (n - j) * descPoch Y j =
      descPoch (X + Y) n := by
  induction n with
  | zero => simp [descPoch]
  | succ n ih =>
    rw [descPoch, ← ih, Finset.sum_mul]
    -- Split `X + Y - n = (X - (n - j)) + (Y - j)` inside each term.
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * descPoch X (n - j) * descPoch Y j * (X + Y - n) =
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * descPoch X (n + 1 - j) * descPoch Y j) +
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * descPoch X (n - j) * descPoch Y (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, descPoch, descPoch]
      have hcast : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hjle
      linarith [show (n.choose j : ℝ) * descPoch X (n - j) * descPoch Y j * (X + Y - n) =
        (n.choose j : ℝ) * (descPoch X (n - j) * (X - (n - j : ℕ))) * descPoch Y j +
        (n.choose j : ℝ) * descPoch X (n - j) * (descPoch Y j * (Y - j)) by
        rw [← hcast]; ring]
    rw [hsplit]
    -- Reindex the LHS `range (n + 2)` by splitting off `j = 0` and `j = n + 1`.
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hA : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * descPoch X (n + 1 - j) * descPoch Y j =
        descPoch X (n + 1) +
        ∑ j ∈ Finset.range n, (n.choose (j + 1) : ℝ) * descPoch X (n - j) * descPoch Y (j + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, descPoch, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have : n + 1 - (j + 1) = n - j := by omega
      rw [this]
    have hB : ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * descPoch X (n - j) * descPoch Y (j + 1) =
        (∑ j ∈ Finset.range n, (n.choose j : ℝ) * descPoch X (n - j) * descPoch Y (j + 1)) +
        descPoch Y (n + 1) := by
      rw [Finset.sum_range_succ]
      simp [descPoch]
    rw [hA, hB]
    have hmid : ∑ j ∈ Finset.range n,
        ((n + 1).choose (j + 1) : ℝ) * descPoch X (n + 1 - (j + 1)) * descPoch Y (j + 1) =
        (∑ j ∈ Finset.range n, (n.choose (j + 1) : ℝ) * descPoch X (n - j) * descPoch Y (j + 1)) +
        (∑ j ∈ Finset.range n, (n.choose j : ℝ) * descPoch X (n - j) * descPoch Y (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, show n + 1 - (j + 1) = n - j by omega]
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self, show descPoch X 0 = 1 from rfl, show descPoch Y 0 = 1 from rfl, mul_one]
    rw [hmid]
    ring

lemma gamma_div_gamma_eq_descPoch {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) / Real.Gamma a = descPoch (a + k - 1) k := by
  induction k generalizing a with
  | zero =>
    simp [descPoch, div_self (ne_of_gt (Real.Gamma_pos_of_pos ha))]
  | succ k ih =>
    have hGne : Real.Gamma a ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ha)
    have hstep : Real.Gamma (a + ((k + 1 : ℕ) : ℝ)) = (a + k) * Real.Gamma (a + k) := by
      rw [show a + ((k + 1 : ℕ) : ℝ) = (a + k) + 1 by push_cast; ring]
      exact Real.Gamma_add_one (by positivity)
    -- Better: peel off the FIRST factor `a` (shifted induction `a ↦ a + 1`)? Or peel off top!
    -- Wait: `descPoch (a + k) (k + 1) = descPoch (a + k) k * (a + k - k) = descPoch (a + k) k * a`!
    have hdp : descPoch (a + ((k + 1 : ℕ) : ℝ) - 1) (k + 1) =
        descPoch ((a + 1) + k - 1) k * a := by
      rw [descPoch]
      have h1 : a + ((k + 1 : ℕ) : ℝ) - 1 = (a + 1) + k - 1 := by push_cast; ring
      have h2 : a + ((k + 1 : ℕ) : ℝ) - 1 - k = a := by push_cast; ring
      rw [h2, h1]
    rw [hdp, ← ih (by linarith : 0 < a + 1)]
    have ha1 : a + ((k + 1 : ℕ) : ℝ) = (a + 1) + k := by push_cast; ring
    rw [ha1, Real.Gamma_add_one (ne_of_gt ha)]
    field_simp

lemma real_beta_eq_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hC := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
    (by simpa using ha) (by simpa using hb)
  have hre := congrArg Complex.re hC
  rw [Complex.betaIntegral] at hre
  -- Convert `Complex.re (∫ t in 0..1, ...)` to `∫ t in 0..1, Complex.re (...)`.
  have hint : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using ha) (by simpa using hb)
  have hcomm : (∫ x : ℝ in (0 : ℝ)..1,
      (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re =
      ∫ x : ℝ in (0 : ℝ)..1,
        ((x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [hcomm] at hre
  have hae : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ((x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re =
        x ^ (a - 1) * (1 - x) ^ (b - 1) := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx.1
    have hx1 : 0 ≤ 1 - x := le_of_lt (sub_pos.mpr hx.2)
    rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hx1, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hcongr : ∫ x : ℝ in (0 : ℝ)..1,
      ((x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)).re =
      ∫ x : ℝ in (0 : ℝ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hae
  rw [hcongr] at hre
  rw [hre]
  rw [show (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

lemma integral_sin_cos_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ) ^ (2 * a - 1) * (Real.cos θ) ^ (2 * b - 1) =
      Real.Gamma a * Real.Gamma b / (2 * Real.Gamma (a + b)) := by
  have hpi2 : (0 : ℝ) ≤ π / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi2, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let f : ℝ → ℝ := fun θ => Real.sin θ ^ 2
  have himg : f '' Set.Ioo 0 (π / 2) = Set.Ioo 0 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo, f]; constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
      have hsq : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      exact ⟨sq_pos_of_pos hs, by nlinarith [sq_pos_of_pos hc]⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.arcsin √u, ⟨?_, ?_⟩, ?_⟩
      · exact Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hu0)
      · rw [Real.arcsin_lt_pi_div_two]
        have : √u < √1 := Real.sqrt_lt_sqrt (le_of_lt hu0) hu1
        simpa using this
      · rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg u])
          (by rw [Real.sqrt_le_one]; exact le_of_lt hu1), Real.sq_sqrt (le_of_lt hu0)]
  have hinj : Set.InjOn f (Set.Ioo 0 (π / 2)) := by
    intro x hx y hy hxy
    have hsx : 0 ≤ Real.sin x := le_of_lt (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2]))
    have hsy : 0 ≤ Real.sin y := le_of_lt (Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2]))
    have hsin : Real.sin x = Real.sin y := by
      have := congrArg Real.sqrt hxy
      simpa [f, Real.sqrt_sq hsx, Real.sqrt_sq hsy] using this
    exact Real.injOn_sin ⟨by linarith [hx.1], le_of_lt hx.2⟩ ⟨by linarith [hy.1], le_of_lt hy.2⟩ hsin
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (π / 2),
      HasDerivWithinAt f (2 * Real.sin θ * Real.cos θ) (Set.Ioo 0 (π / 2)) θ := by
    intro θ _
    have h1 : HasDerivAt f (2 * Real.sin θ * Real.cos θ) θ := by
      have hd := (Real.hasDerivAt_sin θ).pow 2
      have hval : (2 : ℕ) * Real.sin θ ^ (2 - 1) * Real.cos θ = 2 * Real.sin θ * Real.cos θ := by
        simp [mul_assoc]
      rw [hval] at hd
      exact hd
    exact h1.hasDerivWithinAt
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (fun u : ℝ => u ^ (a - 1) * (1 - u) ^ (b - 1))
  rw [himg] at hsub
  have hlhs : ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact real_beta_eq_gamma ha hb
  have hrhs : ∫ θ in Set.Ioo (0 : ℝ) (π / 2),
      |2 * Real.sin θ * Real.cos θ| • (f θ ^ (a - 1) * (1 - f θ) ^ (b - 1)) =
      2 * ∫ θ in Set.Ioo (0 : ℝ) (π / 2),
        Real.sin θ ^ (2 * a - 1) * Real.cos θ ^ (2 * b - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    have h1f : 1 - f θ = Real.cos θ ^ 2 := by
      dsimp [f]; linarith [Real.sin_sq_add_cos_sq θ]
    rw [smul_eq_mul, abs_of_pos (by positivity), h1f]
    dsimp [f]
    rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul (le_of_lt hs),
      ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul (le_of_lt hc)]
    have hs1 : Real.sin θ * Real.sin θ ^ (2 * (a - 1)) = Real.sin θ ^ (2 * a - 1) := by
      nth_rw 1 [← Real.rpow_one (Real.sin θ)]
      rw [← Real.rpow_add hs]; congr 1; ring
    have hc1 : Real.cos θ * Real.cos θ ^ (2 * (b - 1)) = Real.cos θ ^ (2 * b - 1) := by
      nth_rw 1 [← Real.rpow_one (Real.cos θ)]
      rw [← Real.rpow_add hc]; congr 1; ring
    calc 2 * Real.sin θ * Real.cos θ *
          (Real.sin θ ^ ((2 : ℕ) * (a - 1)) * Real.cos θ ^ ((2 : ℕ) * (b - 1)))
        = 2 * ((Real.sin θ * Real.sin θ ^ (2 * (a - 1))) *
            (Real.cos θ * Real.cos θ ^ (2 * (b - 1)))) := by push_cast; ring
      _ = 2 * (Real.sin θ ^ (2 * a - 1) * Real.cos θ ^ (2 * b - 1)) := by rw [hs1, hc1]
  rw [hlhs, hrhs] at hsub
  linarith [show Real.Gamma a * Real.Gamma b / (2 * Real.Gamma (a + b)) =
    (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) / 2 by ring]

lemma integral_zero_pi_sin_cos {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) * Real.cos θ ^ (2 * m) =
      Real.Gamma (α + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + α + 1) := by
  have hcont : ∀ s : Set ℝ, ContinuousOn (fun θ : ℝ => Real.sin θ ^ (2 * α) * Real.cos θ ^ (2 * m)) s :=
    fun _ => (Real.continuous_sin.continuousOn.rpow_const fun _ _ => Or.inr (by positivity)).mul
      (Real.continuous_cos.pow _).continuousOn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π / 2) (c := π)
    (μ := volume) (hcont _).intervalIntegrable (hcont _).intervalIntegrable
  rw [← hsplit]
  have hsym : ∫ θ in (π / 2)..π, Real.sin θ ^ (2 * α) * Real.cos θ ^ (2 * m) =
      ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ (2 * α) * Real.cos θ ^ (2 * m) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => Real.sin θ ^ (2 * α) * Real.cos θ ^ (2 * m)) π (a := 0) (b := π / 2)
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.sin_pi_sub, Real.cos_pi_sub, Even.neg_pow (even_two_mul m)]
  rw [hsym, ← two_mul]
  have hcongr : ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ ^ (2 * α) * Real.cos θ ^ (2 * m) =
      ∫ θ in (0 : ℝ)..(π / 2),
        Real.sin θ ^ (2 * (α + 1 / 2) - 1) * Real.cos θ ^ (2 * ((m : ℝ) + 1 / 2) - 1) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show 2 * (α + 1 / 2) - 1 = 2 * α by ring,
      show 2 * ((m : ℝ) + 1 / 2) - 1 = ((2 * m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hcongr, integral_sin_cos_rpow (by linarith) (by positivity)]
  rw [show (α + 1 / 2) + ((m : ℝ) + 1 / 2) = (m : ℝ) + α + 1 by ring]
  ring

/-! ## Section 2: Entire Bessel core `besselG`, derivatives, recurrences, and `ν = 0` -/

lemma besselG_term_norm_le {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) (m : ℕ) :
    ‖(-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) * (x / 2) ^ (2 * m)‖ ≤
      (1 / Real.Gamma (ν + 1)) * ((x ^ 2 / 4) ^ m / (m.factorial : ℝ)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  have hGpos := gamma_add_nat_pos hν m
  have hG1pos : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGge : Real.Gamma (ν + 1) ≤ Real.Gamma ((m : ℝ) + ν + 1) := by
    have h1 := gamma_add_nat_ge hν m
    have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    nlinarith
  have hpow : |(x / 2) ^ (2 * m)| = (x ^ 2 / 4) ^ m := by
    rw [pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg _) m)]
    congr 1; ring
  rw [hpow, abs_of_pos (by positivity)]
  have hdiv : 1 / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) ≤
      1 / ((m.factorial : ℝ) * Real.Gamma (ν + 1)) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hGge (by positivity))
  calc 1 / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) * (x ^ 2 / 4) ^ m
      ≤ 1 / ((m.factorial : ℝ) * Real.Gamma (ν + 1)) * (x ^ 2 / 4) ^ m :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = 1 / Real.Gamma (ν + 1) * ((x ^ 2 / 4) ^ m / (m.factorial : ℝ)) := by ring

lemma besselG_summable {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    Summable fun m : ℕ =>
      (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) * (x / 2) ^ (2 * m) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ =>
      (1 / Real.Gamma (ν + 1)) * ((x ^ 2 / 4) ^ m / (m.factorial : ℝ))) ?_ (besselG_term_norm_le hν x)
  exact ((Real.summable_pow_div_factorial (x ^ 2 / 4)).mul_left _)

lemma besselG_abs_le {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    |besselG ν x| ≤ Real.exp (x ^ 2 / 4) / Real.Gamma (ν + 1) := by
  have hsum : Summable (fun m : ℕ =>
      (1 / Real.Gamma (ν + 1)) * ((x ^ 2 / 4) ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (x ^ 2 / 4)).mul_left _
  have h1 : |besselG ν x| ≤ ∑' m : ℕ,
      ‖(-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) * (x / 2) ^ (2 * m)‖ :=
    norm_tsum_le_tsum_norm (besselG_summable hν x).norm
  have h2 := Summable.tsum_le_tsum (besselG_term_norm_le hν x) (besselG_summable hν x).norm hsum
  have h3 : (∑' m : ℕ, (1 / Real.Gamma (ν + 1)) * ((x ^ 2 / 4) ^ m / (m.factorial : ℝ))) =
      Real.exp (x ^ 2 / 4) / Real.Gamma (ν + 1) := by
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    ring
  linarith

lemma besselJ_eq_rpow_mul_besselG {ν x : ℝ} (hx : 0 < x) :
    besselJ ν x = (x / 2) ^ ν * besselG ν x := by
  unfold besselJ besselG
  rw [← tsum_mul_left]
  congr 1; ext m
  have hx2 : 0 < x / 2 := by linarith
  rw [Real.rpow_add hx2, show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
  ring

lemma besselG_zero (ν : ℝ) : besselG ν 0 = 1 / Real.Gamma (ν + 1) := by
  unfold besselG
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    have h2m : 2 * m ≠ 0 := by omega
    simp [zero_pow h2m]

lemma hasDerivAt_besselG {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    HasDerivAt (besselG ν) (-(x / 2) * besselG (ν + 1) x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun m y =>
    (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) * (y / 2) ^ (2 * m)
  let g' : ℕ → ℝ → ℝ := fun m y =>
    (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) *
      ((m : ℝ) * (y / 2) ^ (2 * m - 1))
  let u : ℕ → ℝ := fun m =>
    (1 / Real.Gamma (ν + 1)) * ((m : ℝ) * (R / 2) ^ (2 * m - 1) / (m.factorial : ℝ))
  have hu : Summable u := by
    have hshift : Summable (fun k : ℕ =>
        (1 / Real.Gamma (ν + 1)) * (R / 2) * ((R ^ 2 / 4) ^ k / (k.factorial : ℝ))) := by
      exact ((Real.summable_pow_div_factorial (R ^ 2 / 4)).mul_left _)
    rw [← summable_nat_add_iff 1]
    refine hshift.congr fun k => ?_
    dsimp [u]
    rw [Nat.factorial_succ, Nat.cast_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      pow_succ (R / 2), pow_mul (R / 2) 2 k, show (R / 2) ^ 2 = R ^ 2 / 4 by ring]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hgd : ∀ m y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g m) (g' m y) y := by
    intro m y _
    dsimp [g, g']
    cases m with
    | zero =>
      simpa using hasDerivAt_const y _
    | succ m =>
      have h0 : HasDerivAt (fun y : ℝ => (y / 2) ^ (2 * (m + 1)))
          (((2 * (m + 1) : ℕ) : ℝ) * (y / 2) ^ (2 * (m + 1) - 1) * (1 / 2)) y := by
        have hd := ((hasDerivAt_id y).div_const 2).pow (2 * (m + 1))
        exact hd
      have h2 := h0.const_mul ((-1 : ℝ) ^ (m + 1) /
        (((m + 1).factorial : ℝ) * Real.Gamma (((m + 1 : ℕ) : ℝ) + ν + 1)))
      have hval : (-1 : ℝ) ^ (m + 1) /
          (((m + 1).factorial : ℝ) * Real.Gamma (((m + 1 : ℕ) : ℝ) + ν + 1)) *
          (((2 * (m + 1) : ℕ) : ℝ) * (y / 2) ^ (2 * (m + 1) - 1) * (1 / 2)) =
          (-1 : ℝ) ^ (m + 1) /
          (((m + 1).factorial : ℝ) * Real.Gamma (((m + 1 : ℕ) : ℝ) + ν + 1)) *
          (((m + 1 : ℕ) : ℝ) * (y / 2) ^ (2 * (m + 1) - 1)) := by
        push_cast; ring
      rw [hval] at h2
      exact h2
  have hgb : ∀ m y, y ∈ Metric.ball (0 : ℝ) R → ‖g' m y‖ ≤ u m := by
    intro m y hy
    have hyR : |y| ≤ R := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hy)
    dsimp [g', u]
    have hGpos := gamma_add_nat_pos hν m
    have hG1pos : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hGge : Real.Gamma (ν + 1) ≤ Real.Gamma ((m : ℝ) + ν + 1) := by
      have := gamma_add_nat_ge hν m
      have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      nlinarith
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)),
      abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_pow, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpow : (|y| / 2) ^ (2 * m - 1) ≤ (R / 2) ^ (2 * m - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hdiv : 1 / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) ≤
        1 / ((m.factorial : ℝ) * Real.Gamma (ν + 1)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hGge (by positivity))
    calc 1 / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) * ((m : ℝ) * (|y| / 2) ^ (2 * m - 1))
        ≤ 1 / ((m.factorial : ℝ) * Real.Gamma (ν + 1)) * ((m : ℝ) * (R / 2) ^ (2 * m - 1)) :=
          mul_le_mul hdiv (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg m)) (by positivity) (by positivity)
      _ = 1 / Real.Gamma (ν + 1) * ((m : ℝ) * (R / 2) ^ (2 * m - 1) / (m.factorial : ℝ)) := by ring
  have hxmem : x ∈ Metric.ball (0 : ℝ) R := by
    simp [Metric.mem_ball, R]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hgd hgb (Metric.mem_ball_self hR)
    (besselG_summable hν 0) hxmem
  have hsum_eq : (∑' m : ℕ, g' m x) = -(x / 2) * besselG (ν + 1) x := by
    have hsg : Summable (fun m => g' m x) :=
      Summable.of_norm_bounded hu fun m => hgb m x hxmem
    rw [hsg.tsum_eq_zero_add]
    have h0 : g' 0 x = 0 := by simp [g']
    rw [h0, zero_add]
    unfold besselG
    rw [← tsum_mul_left]
    congr 1; ext k
    dsimp [g']
    rw [Nat.factorial_succ, Nat.cast_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      pow_succ (-1 : ℝ), pow_succ (x / 2),
      show ((k + 1 : ℕ) : ℝ) + ν + 1 = (k : ℝ) + (ν + 1) + 1 by push_cast; ring]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hsum_eq] at hd
  exact hd

lemma besselG_recurrence {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) :
    (μ + 1) * besselG (μ + 1) x - (x ^ 2 / 4) * besselG (μ + 2) x = besselG μ x := by
  have h1 : Summable fun m : ℕ => (μ + 1) *
      ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + (μ + 1) + 1)) * (x / 2) ^ (2 * m)) :=
    (besselG_summable (by linarith) x).mul_left (μ + 1)
  have h2 : Summable fun m : ℕ => (x ^ 2 / 4) *
      ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + (μ + 2) + 1)) * (x / 2) ^ (2 * m)) :=
    (besselG_summable (by linarith) x).mul_left (x ^ 2 / 4)
  have h0 : Summable fun m : ℕ =>
      (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + μ + 1)) * (x / 2) ^ (2 * m) :=
    besselG_summable hμ x
  unfold besselG
  rw [← tsum_mul_left, ← tsum_mul_left, h1.tsum_eq_zero_add, h0.tsum_eq_zero_add]
  have h0eq : (μ + 1) * ((-1 : ℝ) ^ 0 / (((0 : ℕ).factorial : ℝ) * Real.Gamma ((0 : ℕ) + (μ + 1) + 1)) *
        (x / 2) ^ (2 * 0)) =
      (-1 : ℝ) ^ 0 / (((0 : ℕ).factorial : ℝ) * Real.Gamma ((0 : ℕ) + μ + 1)) * (x / 2) ^ (2 * 0) := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, one_mul, zero_add]
    rw [Real.Gamma_add_one (by linarith : μ + 1 ≠ 0)]
    have hμ1 : μ + 1 ≠ 0 := by linarith
    have hG : Real.Gamma (μ + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
    field_simp
  rw [h0eq, add_sub_assoc]
  congr 1
  have h1' : Summable fun k : ℕ => (μ + 1) *
      ((-1 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) * Real.Gamma (((k + 1 : ℕ) : ℝ) + (μ + 1) + 1)) *
        (x / 2) ^ (2 * (k + 1))) := (summable_nat_add_iff 1).mpr h1
  rw [← h1'.tsum_sub h2]
  congr 1; ext k
  have hGeq : Real.Gamma (((k + 1 : ℕ) : ℝ) + (μ + 1) + 1) =
      (((k + 1 : ℕ) : ℝ) + μ + 1) * Real.Gamma (((k + 1 : ℕ) : ℝ) + μ + 1) := by
    rw [show ((k + 1 : ℕ) : ℝ) + (μ + 1) + 1 = (((k + 1 : ℕ) : ℝ) + μ + 1) + 1 by push_cast; ring]
    exact Real.Gamma_add_one (by positivity)
  have hGeq2 : Real.Gamma ((k : ℝ) + (μ + 2) + 1) = Real.Gamma (((k + 1 : ℕ) : ℝ) + (μ + 1) + 1) := by
    congr 1; push_cast; ring
  rw [hGeq2, hGeq, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ),
    show 2 * (k + 1) = 2 * k + 2 by ring, pow_add (x / 2)]
  have hGne : Real.Gamma (((k + 1 : ℕ) : ℝ) + μ + 1) ≠ 0 :=
    ne_of_gt (gamma_add_nat_pos hμ (k + 1))
  have h1ne : (((k + 1 : ℕ) : ℝ) + μ + 1) ≠ 0 := by positivity
  have hfne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

lemma hasDerivAt_besselJ {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ ν) ((ν / x) * besselJ ν x - besselJ (ν + 1) x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t / 2) ^ ν * besselG ν t)
      ((ν * (x / 2) ^ (ν - 1) * (1 / 2)) * besselG ν x +
        (x / 2) ^ ν * (-(x / 2) * besselG (ν + 1) x)) x := by
    have hrp : HasDerivAt (fun t : ℝ => (t / 2) ^ ν) (ν * (x / 2) ^ (ν - 1) * (1 / 2)) x := by
      have hx2 : x / 2 ≠ 0 := by linarith
      have hd := ((hasDerivAt_id x).div_const 2).rpow_const (p := ν) (Or.inl hx2)
      have hval : (1 / 2 : ℝ) * ν * (x / 2) ^ (ν - 1) = ν * (x / 2) ^ (ν - 1) * (1 / 2) := by ring
      simpa only [id_eq, hval] using hd
    exact hrp.mul (hasDerivAt_besselG hν x)
  have heq : besselJ ν =ᶠ[𝓝 x] fun t : ℝ => (t / 2) ^ ν * besselG ν t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact besselJ_eq_rpow_mul_besselG ht
  have h2 := h1.congr_of_eventuallyEq heq
  have hval : ν * (x / 2) ^ (ν - 1) * (1 / 2) * besselG ν x +
      (x / 2) ^ ν * (-(x / 2) * besselG (ν + 1) x) =
      (ν / x) * besselJ ν x - besselJ (ν + 1) x := by
    rw [besselJ_eq_rpow_mul_besselG hx, besselJ_eq_rpow_mul_besselG hx]
    have hx2 : 0 < x / 2 := by linarith
    have hpow1 : (x / 2) ^ (ν - 1) * (x / 2) = (x / 2) ^ ν := by
      rw [← Real.rpow_add_one (ne_of_gt hx2)]; congr 1; ring
    have hpow2 : (x / 2) ^ ν * (x / 2) = (x / 2) ^ (ν + 1) :=
      (Real.rpow_add_one (ne_of_gt hx2) ν).symm
    have hne : x ≠ 0 := ne_of_gt hx
    rw [← hpow2, ← hpow1]
    field_simp
    ring
  rw [hval] at h2
  exact h2

lemma hasDerivAt_besselJ_succ {μ : ℝ} (hμ : 0 ≤ μ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ (μ + 1)) (besselJ μ x - ((μ + 1) / x) * besselJ (μ + 1) x) x := by
  have h := hasDerivAt_besselJ (by linarith : 0 ≤ μ + 1) hx
  convert h using 1
  rw [besselJ_eq_rpow_mul_besselG hx, besselJ_eq_rpow_mul_besselG hx,
    besselJ_eq_rpow_mul_besselG hx, show μ + 1 + 1 = μ + 2 by ring]
  have hx2 : 0 < x / 2 := by linarith
  have hpow1 : (x / 2) ^ (μ + 1) = (x / 2) ^ μ * (x / 2) := by
    rw [Real.rpow_add hx2, Real.rpow_one]
  have hpow2 : (x / 2) ^ (μ + 2) = (x / 2) ^ μ * (x ^ 2 / 4) := by
    rw [Real.rpow_add hx2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hpow1, hpow2, ← besselG_recurrence hμ x]
  have hne : x ≠ 0 := ne_of_gt hx
  field_simp
  ring

lemma hasDerivAt_besselJ_two {μ : ℝ} (hμ : 0 ≤ μ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselJ (μ + 1)) ((besselJ μ x - besselJ (μ + 2) x) / 2) x := by
  have h1 := hasDerivAt_besselJ (by linarith : 0 ≤ μ + 1) hx
  have h2 := hasDerivAt_besselJ_succ hμ hx
  have heq : ((μ + 1) / x) * besselJ (μ + 1) x - besselJ (μ + 1 + 1) x =
      besselJ μ x - ((μ + 1) / x) * besselJ (μ + 1) x := h1.unique h2
  convert h1 using 1
  rw [show μ + 1 + 1 = μ + 2 by ring] at heq ⊢
  linarith

/-- Case `ν = 0`: `|J₀(x)| ≤ 1` for all `x ≥ 0` via the Lyapunov function `J₀(x)² + J₁(x)²`. -/
lemma abs_besselJ_zero_le_one {x : ℝ} (hx : 0 ≤ x) : |besselJ 0 x| ≤ 1 := by
  let F : ℝ → ℝ := fun t => besselG 0 t ^ 2 + ((t / 2) * besselG 1 t) ^ 2
  have hF0 : F 0 = 1 := by simp [F, besselG_zero]
  have hF_diff : ∀ t : ℝ, DifferentiableAt ℝ F t := fun t => by
    have h0 := (hasDerivAt_besselG le_rfl t).differentiableAt
    have h1 := (hasDerivAt_besselG zero_le_one t).differentiableAt
    have ht : DifferentiableAt ℝ (fun u : ℝ => u / 2) t :=
      (differentiableAt_id).div_const 2
    exact (h0.pow 2).add ((ht.mul h1).pow 2)
  have hF_anti : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hF_diff t).continuousAt.continuousWithinAt
    · exact fun t _ => (hF_diff t).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have h0 : HasDerivAt (besselG 0) (-(t / 2) * besselG 1 t) t := by
        simpa using hasDerivAt_besselG le_rfl t
      have h1_eq : (fun u : ℝ => (u / 2) * besselG 1 u) =ᶠ[𝓝 t] besselJ (0 + 1) := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        rw [zero_add, besselJ_eq_rpow_mul_besselG hu, Real.rpow_one]
      have h1 : HasDerivAt (fun u : ℝ => (u / 2) * besselG 1 u)
          (besselG 0 t - (1 / t) * ((t / 2) * besselG 1 t)) t := by
        have hd := (hasDerivAt_besselJ_succ le_rfl ht).congr_of_eventuallyEq h1_eq
        simpa [besselJ_eq_rpow_mul_besselG ht] using hd
      have hF' : HasDerivAt F (-(2 / t) * ((t / 2) * besselG 1 t) ^ 2) t := by
        have hd := (h0.pow 2).add (h1.pow 2)
        have hval : (2 : ℕ) * besselG 0 t ^ (2 - 1) * (-(t / 2) * besselG 1 t) +
            (2 : ℕ) * (t / 2 * besselG 1 t) ^ (2 - 1) * (besselG 0 t - 1 / t * (t / 2 * besselG 1 t)) =
            -(2 / t) * ((t / 2) * besselG 1 t) ^ 2 := by
          norm_num; ring
        rw [hval] at hd
        exact hd
      rw [hF'.deriv]
      have hpos : 0 ≤ (2 / t) * ((t / 2) * besselG 1 t) ^ 2 := by
        have ht0 : 0 < t := ht
        positivity
      linarith
  have hFx : F x ≤ 1 := hF0 ▸ hF_anti (Set.mem_Ici.mpr le_rfl) hx hx
  have hsq : besselJ 0 x ^ 2 ≤ 1 := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · have hb0 : besselJ 0 0 = 1 := by
        unfold besselJ
        rw [tsum_eq_single 0]
        · simp
        · intro m hm
          have h2m : 2 * (m : ℝ) + 0 ≠ 0 := by positivity
          rw [zero_div, Real.zero_rpow h2m, mul_zero]
      rw [hb0]; norm_num
    · rw [besselJ_eq_rpow_mul_besselG hpos, Real.rpow_zero, one_mul]
      have : 0 ≤ ((x / 2) * besselG 1 x) ^ 2 := sq_nonneg _
      dsimp [F] at hFx
      linarith
  nlinarith [sq_abs (besselJ 0 x), abs_nonneg (besselJ 0 x)]

/-! ## Section 3: Poisson Integral and Uniform Bound `|besselG α u| ≤ 1 / Γ(α + 1)` -/

lemma cos_eq_tsum (x : ℝ) :
    Real.cos x = ∑' m : ℕ, (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ) :=
  Real.cos_eq_tsum x

lemma besselG_eq_poisson {α : ℝ} (hα : 0 < α) (u : ℝ) :
    besselG α u = (1 / (√π * Real.Gamma (α + 1 / 2))) *
      ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) * Real.cos (u * Real.cos θ) := by
  have hpi : (0 : ℝ) ≤ π := Real.pi_pos.le
  rw [intervalIntegral.integral_of_le hpi]
  let f : ℕ → ℝ → ℝ := fun m θ =>
    Real.sin θ ^ (2 * α) * ((-1 : ℝ) ^ m * (u * Real.cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ))
  have hsum_pt : ∀ θ : ℝ, Real.sin θ ^ (2 * α) * Real.cos (u * Real.cos θ) = ∑' m, f m θ := by
    intro θ
    rw [cos_eq_tsum, ← tsum_mul_left]
  simp_rw [hsum_pt]
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable (f m) (volume.restrict (Set.Ioc 0 π)) := fun m => by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
    refine ContinuousOn.mul
      (Real.continuous_sin.continuousOn.rpow_const fun _ _ => Or.inr (by positivity)) ?_
    exact (((continuous_const.mul ((continuous_const.mul Real.continuous_cos).pow _)).div_const _).continuousOn)
  have hf_bound : ∀ m : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) π, ‖f m θ‖ₑ ≤
      ENNReal.ofReal (π * (|u| ^ (2 * m) / ((2 * m).factorial : ℝ))) := by
    intro m
    have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) π,
        ‖f m θ‖ₑ ≤ ENNReal.ofReal (|u| ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
      intro θ hθ
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      dsimp [f]
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ))]
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ.1) hθ.2
      have hsin_le : Real.sin θ ^ (2 * α) ≤ 1 :=
        Real.rpow_le_one hsin_nn (Real.sin_le_one θ) (by positivity)
      have hcos_le : (|u| * |Real.cos θ|) ^ (2 * m) ≤ |u| ^ (2 * m) := by
        have : |u| * |Real.cos θ| ≤ |u| := mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one θ)
        exact pow_le_pow_left₀ (by positivity) this _
      rw [abs_of_nonneg (Real.rpow_nonneg hsin_nn _)]
      calc Real.sin θ ^ (2 * α) * ((|u| * |Real.cos θ|) ^ (2 * m) / ((2 * m).factorial : ℝ))
          ≤ 1 * (|u| ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
            mul_le_mul hsin_le (div_le_div_of_nonneg_right hcos_le (by positivity)) (by positivity) zero_le_one
        _ = |u| ^ (2 * m) / ((2 * m).factorial : ℝ) := one_mul _
    calc ∫⁻ θ in Set.Ioc (0 : ℝ) π, ‖f m θ‖ₑ
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) π, ENNReal.ofReal (|u| ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (|u| ^ (2 * m) / ((2 * m).factorial : ℝ)) * volume (Set.Ioc (0 : ℝ) π) := by
          simp
      _ = ENNReal.ofReal (π * (|u| ^ (2 * m) / ((2 * m).factorial : ℝ))) := by
          rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hsum_ne_top : (∑' m : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) π, ‖f m θ‖ₑ) ≠ ⊤ := by
    have hsumm : Summable fun m : ℕ => π * (|u| ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
      ((Real.summable_pow_div_factorial |u|).comp_injective fun _ _ h => by omega).mul_left π
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hf_bound) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  rw [MeasureTheory.integral_tsum hf_meas hsum_ne_top, ← tsum_mul_left]
  unfold besselG
  congr 1; ext m
  have hterm : ∫ θ in Set.Ioc (0 : ℝ) π, f m θ =
      ((-1 : ℝ) ^ m * u ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) * Real.cos θ ^ (2 * m) := by
    rw [intervalIntegral.integral_of_le hpi, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    dsimp [f]; rw [mul_pow]; ring
  rw [hterm, integral_zero_pi_sin_cos hα m]
  have hGne : Real.Gamma (α + 1 / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hsqrt : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hhalf := gamma_half_div_fact m
  symm
  calc 1 / (√π * Real.Gamma (α + 1 / 2)) *
        ((-1 : ℝ) ^ m * u ^ (2 * m) / ((2 * m).factorial : ℝ) *
          (Real.Gamma (α + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + α + 1)))
      = (-1 : ℝ) ^ m * u ^ (2 * m) / Real.Gamma ((m : ℝ) + α + 1) *
          (Real.Gamma ((m : ℝ) + 1 / 2) / (√π * ((2 * m).factorial : ℝ))) := by
        field_simp
    _ = (-1 : ℝ) ^ m * u ^ (2 * m) / Real.Gamma ((m : ℝ) + α + 1) *
          (1 / ((2 : ℝ) ^ (2 * m) * (m.factorial : ℝ))) := by rw [hhalf]
    _ = (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + α + 1)) * (u / 2) ^ (2 * m) := by
        rw [div_pow]; ring

/-- Uniform bound `|besselG α u| ≤ 1 / Γ(α + 1)` for all `α > 0` and all `u : ℝ`! -/
lemma abs_besselG_le_inv_Gamma {α : ℝ} (hα : 0 < α) (u : ℝ) :
    |besselG α u| ≤ 1 / Real.Gamma (α + 1) := by
  rw [besselG_eq_poisson hα u, abs_mul]
  have hc_pos : 0 < 1 / (√π * Real.Gamma (α + 1 / 2)) := by
    have := Real.Gamma_pos_of_pos (show 0 < α + 1 / 2 by linarith)
    positivity
  rw [abs_of_pos hc_pos]
  have hint_le : |∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) * Real.cos (u * Real.cos θ)| ≤
      ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) := by
    have hcont1 : ContinuousOn (fun θ : ℝ => Real.sin θ ^ (2 * α) * Real.cos (u * Real.cos θ))
        (Set.Icc 0 π) :=
      (Real.continuous_sin.continuousOn.rpow_const fun _ _ => Or.inr (by positivity)).mul
        (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).continuousOn
    have hcont2 : ContinuousOn (fun θ : ℝ => Real.sin θ ^ (2 * α)) (Set.Icc 0 π) :=
      Real.continuous_sin.continuousOn.rpow_const fun _ _ => Or.inr (by positivity)
    calc |∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) * Real.cos (u * Real.cos θ)|
        ≤ ∫ θ in (0 : ℝ)..π, |Real.sin θ ^ (2 * α) * Real.cos (u * Real.cos θ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le
            (hcont1.abs.intervalIntegrable_of_Icc Real.pi_pos.le)
            (hcont2.intervalIntegrable_of_Icc Real.pi_pos.le) fun θ hθ => ?_
          have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hs _)]
          exact mul_le_of_le_one_right (Real.rpow_nonneg hs _) (Real.abs_cos_le_one _)
  have hval : ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) =
      Real.Gamma (α + 1 / 2) * √π / Real.Gamma (α + 1) := by
    have h0 := integral_zero_pi_sin_cos hα 0
    simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one, zero_add] at h0
    rwa [Real.Gamma_one_half_eq] at h0
  calc 1 / (√π * Real.Gamma (α + 1 / 2)) *
        |∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) * Real.cos (u * Real.cos θ)|
      ≤ 1 / (√π * Real.Gamma (α + 1 / 2)) * ∫ θ in (0 : ℝ)..π, Real.sin θ ^ (2 * α) :=
        mul_le_mul_of_nonneg_left hint_le (le_of_lt hc_pos)
    _ = 1 / (√π * Real.Gamma (α + 1 / 2)) * (Real.Gamma (α + 1 / 2) * √π / Real.Gamma (α + 1)) := by
        rw [hval]
    _ = 1 / Real.Gamma (α + 1) := by
        have hGne : Real.Gamma (α + 1 / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
        have hsqrt : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        field_simp

/-! ## Section 4: Neumann's Integral for `besselG ν t ^ 2` and `besselJ ν t ^ 2` -/

lemma neumann_coeff_identity {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      (1 / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
        (1 / (((n - j).factorial : ℝ) * Real.Gamma (((n - j : ℕ) : ℝ) + ν + 1))) =
      (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (2 * n) /
        ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + 2 * ν + 1)) *
        (Real.Gamma ((n : ℝ) + ν + 1 / 2) / (√π * Real.Gamma ((n : ℝ) + ν + 1))) := by
  have hGn : Real.Gamma ((n : ℝ) + ν + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hG2n : Real.Gamma ((n : ℝ) + 2 * ν + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsqrt : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hdup := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + ν + 1 / 2)
  have h2s : 2 * ((n : ℝ) + ν + 1 / 2) = 2 * (n : ℝ) + 2 * ν + 1 := by ring
  have hs1 : ((n : ℝ) + ν + 1 / 2) + 1 / 2 = (n : ℝ) + ν + 1 := by ring
  have h12s : 1 - (2 * (n : ℝ) + 2 * ν + 1) = -(2 * (n : ℝ) + 2 * ν) := by ring
  rw [h2s, hs1, h12s] at hdup
  have hLHS : (∑ j ∈ Finset.range (n + 1),
      (1 / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
        (1 / (((n - j).factorial : ℝ) * Real.Gamma (((n - j : ℕ) : ℝ) + ν + 1)))) *
      ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ν + 1) ^ 2) =
      descPoch (2 * ((n : ℝ) + ν)) n := by
    rw [Finset.sum_mul, two_mul, ← descPoch_add ((n : ℝ) + ν) ((n : ℝ) + ν) n]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
    have hG1 : Real.Gamma ((n : ℝ) + ν + 1) / Real.Gamma ((j : ℝ) + ν + 1) =
        descPoch ((n : ℝ) + ν) (n - j) := by
      have h1 : (n : ℝ) + ν + 1 = ((j : ℝ) + ν + 1) + ((n - j : ℕ) : ℝ) := by
        have : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hjle
        linarith
      rw [h1, gamma_div_gamma_eq_descPoch (by positivity) (n - j)]
      congr 1; linarith
    have hG2 : Real.Gamma ((n : ℝ) + ν + 1) / Real.Gamma (((n - j : ℕ) : ℝ) + ν + 1) =
        descPoch ((n : ℝ) + ν) j := by
      have h2 : (n : ℝ) + ν + 1 = (((n - j : ℕ) : ℝ) + ν + 1) + (j : ℝ) := by
        have : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hjle
        linarith
      rw [h2, gamma_div_gamma_eq_descPoch (by positivity) j]
      congr 1; linarith
    have hGj : Real.Gamma ((j : ℝ) + ν + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    have hGnj : Real.Gamma (((n - j : ℕ) : ℝ) + ν + 1) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : ((n - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    rw [← hG1, ← hG2, ← hch]
    field_simp
  have hdp_rhs : descPoch (2 * ((n : ℝ) + ν)) n =
      Real.Gamma (2 * (n : ℝ) + 2 * ν + 1) / Real.Gamma ((n : ℝ) + 2 * ν + 1) := by
    have h1 : 2 * (n : ℝ) + 2 * ν + 1 = ((n : ℝ) + 2 * ν + 1) + (n : ℝ) := by ring
    rw [h1, gamma_div_gamma_eq_descPoch (by positivity) n]
    congr 1; ring
  rw [hdp_rhs] at hLHS
  have h2pow : (2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * ν)) =
      ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * ν))⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [h2pow] at hdup
  have h2n_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have h2v_ne : (2 : ℝ) ^ (2 * ν) ≠ 0 := by positivity
  have hG2n1 : Real.Gamma (2 * (n : ℝ) + 2 * ν + 1) =
      (2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (2 * n) *
        (Real.Gamma ((n : ℝ) + ν + 1 / 2) * Real.Gamma ((n : ℝ) + ν + 1)) / √π := by
    field_simp at hdup ⊢
    linarith
  rw [hG2n1] at hLHS
  have hden : (n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ν + 1) ^ 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  rw [hLHS]
  field_simp

lemma besselG_sq_eq_neumann {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    besselG ν t ^ 2 = (2 : ℝ) ^ (2 * ν) * (2 / π) *
      ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * ν) * besselG (2 * ν) (2 * t * Real.cos θ) := by
  have hpi2 : (0 : ℝ) ≤ π / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi2]
  let f : ℕ → ℝ → ℝ := fun n θ =>
    Real.cos θ ^ (2 * ν) *
      ((-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + 2 * ν + 1)) *
        ((2 * t * Real.cos θ) / 2) ^ (2 * n))
  have hpt : ∀ θ : ℝ, Real.cos θ ^ (2 * ν) * besselG (2 * ν) (2 * t * Real.cos θ) =
      ∑' n, f n θ := fun θ => by
    unfold besselG; rw [← tsum_mul_left]
  simp_rw [hpt]
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Set.Ioc 0 (π / 2))) := fun n => by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.mul
      (Real.continuous_cos.continuousOn.rpow_const fun _ _ => Or.inr (by positivity)) ?_
    exact (continuous_const.mul (((continuous_const.mul Real.continuous_cos).div_const 2).pow _)).continuousOn
  have hf_bound : ∀ n : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (π / 2), ‖f n θ‖ₑ ≤
      ENNReal.ofReal ((π / 2) * ((1 / Real.Gamma (2 * ν + 1)) * ((t ^ 2) ^ n / (n.factorial : ℝ)))) := by
    intro n
    have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) (π / 2),
        ‖f n θ‖ₑ ≤ ENNReal.ofReal ((1 / Real.Gamma (2 * ν + 1)) * ((t ^ 2) ^ n / (n.factorial : ℝ))) := by
      intro θ hθ
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      dsimp [f]
      have hc_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
      have hc_le : Real.cos θ ^ (2 * ν) ≤ 1 :=
        Real.rpow_le_one hc_nn (Real.cos_le_one θ) (by positivity)
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hc_nn _)]
      have hterm := besselG_term_norm_le (by linarith : 0 ≤ 2 * ν) (2 * t * Real.cos θ) n
      rw [Real.norm_eq_abs] at hterm
      have hsq_le : (2 * t * Real.cos θ) ^ 2 / 4 ≤ t ^ 2 := by
        have hc2 : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one θ, hc_nn]
        nlinarith [sq_nonneg t]
      have hpow_le : ((2 * t * Real.cos θ) ^ 2 / 4) ^ n ≤ (t ^ 2) ^ n :=
        pow_le_pow_left₀ (by positivity) hsq_le n
      have hG1pos : 0 < Real.Gamma (2 * ν + 1) := Real.Gamma_pos_of_pos (by positivity)
      calc Real.cos θ ^ (2 * ν) *
            |(-1 : ℝ) ^ n / ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + 2 * ν + 1)) *
              (2 * t * Real.cos θ / 2) ^ (2 * n)|
          ≤ 1 * ((1 / Real.Gamma (2 * ν + 1)) * (((2 * t * Real.cos θ) ^ 2 / 4) ^ n / (n.factorial : ℝ))) :=
            mul_le_mul hc_le hterm (abs_nonneg _) zero_le_one
        _ ≤ (1 / Real.Gamma (2 * ν + 1)) * ((t ^ 2) ^ n / (n.factorial : ℝ)) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hpow_le (by positivity)) (by positivity)
    calc ∫⁻ θ in Set.Ioc (0 : ℝ) (π / 2), ‖f n θ‖ₑ
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (π / 2),
            ENNReal.ofReal ((1 / Real.Gamma (2 * ν + 1)) * ((t ^ 2) ^ n / (n.factorial : ℝ))) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioc hle
      _ = ENNReal.ofReal ((π / 2) * ((1 / Real.Gamma (2 * ν + 1)) * ((t ^ 2) ^ n / (n.factorial : ℝ)))) := by
          simp [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ π / 2), mul_comm]
  have hsum_ne_top : (∑' n : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (π / 2), ‖f n θ‖ₑ) ≠ ⊤ := by
    have hsumm : Summable fun n : ℕ =>
        (π / 2) * ((1 / Real.Gamma (2 * ν + 1)) * ((t ^ 2) ^ n / (n.factorial : ℝ))) :=
      ((Real.summable_pow_div_factorial (t ^ 2)).mul_left _).mul_left _
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hf_bound) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  rw [MeasureTheory.integral_tsum hf_meas hsum_ne_top, ← tsum_mul_left]
  -- Now expand `besselG ν t ^ 2` via Cauchy product `tsum_mul_tsum_eq_tsum_sum_antidiagonal`.
  rw [sq, besselG]
  have hsum_g := besselG_summable (le_of_lt hν) t
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_g.norm hsum_g.norm]
  congr 1; ext n
  -- Evaluate the `n`-th integral on the RHS using `integral_sin_cos_rpow`.
  have hterm : ∫ θ in Set.Ioc (0 : ℝ) (π / 2), f n θ =
      ((-1 : ℝ) ^ n * t ^ (2 * n) / ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + 2 * ν + 1))) *
        ∫ θ in (0 : ℝ)..(π / 2),
          Real.sin θ ^ (2 * (1 / 2 : ℝ) - 1) * Real.cos θ ^ (2 * ((n : ℝ) + ν + 1 / 2) - 1) := by
    rw [intervalIntegral.integral_of_le hpi2, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    dsimp [f]
    rw [show (2 : ℝ) * (1 / 2 : ℝ) - 1 = 0 by ring, Real.rpow_zero, one_mul,
      show (2 * t * Real.cos θ) / 2 = t * Real.cos θ by ring, mul_pow,
      show 2 * ((n : ℝ) + ν + 1 / 2) - 1 = 2 * ν + ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hc_pos, Real.rpow_natCast]
    ring
  rw [hterm, integral_sin_cos_rpow (by norm_num) (by positivity)]
  rw [Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + ((n : ℝ) + ν + 1 / 2) = (n : ℝ) + ν + 1 by ring]
  -- Simplify LHS Cauchy sum and match via `neumann_coeff_identity`.
  have hLHS_n : (∑ j ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)) * (t / 2) ^ (2 * j)) *
      ((-1 : ℝ) ^ (n - j) / (((n - j).factorial : ℝ) * Real.Gamma (((n - j : ℕ) : ℝ) + ν + 1)) *
        (t / 2) ^ (2 * (n - j)))) =
      (-1 : ℝ) ^ n * (t / 2) ^ (2 * n) *
        ∑ j ∈ Finset.range (n + 1),
          (1 / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
            (1 / (((n - j).factorial : ℝ) * Real.Gamma (((n - j : ℕ) : ℝ) + ν + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hjle]
    have hpow2 : (t / 2) ^ (2 * j) * (t / 2) ^ (2 * (n - j)) = (t / 2) ^ (2 * n) := by
      rw [← pow_add, show 2 * j + 2 * (n - j) = 2 * n by omega]
    calc ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)) * (t / 2) ^ (2 * j)) *
          ((-1 : ℝ) ^ (n - j) / (((n - j).factorial : ℝ) * Real.Gamma (((n - j : ℕ) : ℝ) + ν + 1)) *
            (t / 2) ^ (2 * (n - j)))
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (n - j)) * ((t / 2) ^ (2 * j) * (t / 2) ^ (2 * (n - j))) *
            ((1 / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) *
             (1 / (((n - j).factorial : ℝ) * Real.Gamma (((n - j : ℕ) : ℝ) + ν + 1)))) := by ring
      _ = _ := by rw [hpow1, hpow2]
  rw [hLHS_n, neumann_coeff_identity hν n, div_pow]
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  have hsqrt_sq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  have hsqrt_ne : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2n_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

lemma besselJ_sq_eq_neumann {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    besselJ ν t ^ 2 = (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), besselJ (2 * ν) (2 * t * Real.cos θ) := by
  rw [besselJ_eq_rpow_mul_besselG ht, mul_pow, besselG_sq_eq_neumann hν t]
  have hpi2 : (0 : ℝ) ≤ π / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi2, intervalIntegral.integral_of_le hpi2,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hpow : ((t / 2) ^ ν) ^ 2 * (2 : ℝ) ^ (2 * ν) = t ^ (2 * ν) := by
    rw [← Real.rpow_natCast ((t / 2) ^ ν) 2, ← Real.rpow_mul (by linarith),
      show ν * (2 : ℕ) = 2 * ν by push_cast; ring, ← Real.mul_rpow (by linarith) (by norm_num)]
    congr 1; ring
  calc ((t / 2) ^ ν) ^ 2 * ((2 : ℝ) ^ (2 * ν) * (2 / π) *
        ∫ θ in Set.Ioo (0 : ℝ) (π / 2), Real.cos θ ^ (2 * ν) * besselG (2 * ν) (2 * t * Real.cos θ))
      = (2 / π) * (t ^ (2 * ν) *
        ∫ θ in Set.Ioo (0 : ℝ) (π / 2), Real.cos θ ^ (2 * ν) * besselG (2 * ν) (2 * t * Real.cos θ)) := by
        rw [← hpow]; ring
    _ = (2 / π) * ∫ θ in Set.Ioo (0 : ℝ) (π / 2), besselJ (2 * ν) (2 * t * Real.cos θ) := by
        congr 1
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
        have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
        rw [besselJ_eq_rpow_mul_besselG (by positivity : 0 < 2 * t * Real.cos θ),
          show 2 * t * Real.cos θ / 2 = t * Real.cos θ by ring,
          Real.mul_rpow (le_of_lt ht) (le_of_lt hc)]
        ring

/-! ## Section 5: Laplace Transform `∫₀^∞ e^{-st} (α/t) J_α(a t) dt = exp(-α arsinh(s/a)) ≤ 1` -/

lemma integrableOn_exp_neg_mul_rpow {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * t ^ (β - 1)) (Set.Ioi 0) := by
  have hG_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => Real.exp (-x) * x ^ (β - 1))) volume :=
    (Real.GammaIntegral_convergent hβ).integrable_indicator measurableSet_Ioi
  have hcomp : IntegrableOn (fun t : ℝ =>
      s ^ (-(β - 1)) * (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ => Real.exp (-x) * x ^ (β - 1)) (s * t))
      (Set.Ioi 0) :=
    ((hG_ind.comp_mul_left' (ne_of_gt hs)).integrableOn).const_mul (s ^ (-(β - 1)))
  refine hcomp.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  have hst : s * t ∈ Set.Ioi (0 : ℝ) := mul_pos hs ht0
  dsimp only
  rw [Set.indicator_of_mem hst]
  rw [Real.mul_rpow (le_of_lt hs) (le_of_lt ht0), ← mul_assoc,
    mul_comm (s ^ (-(β - 1))), mul_assoc, ← mul_assoc (s ^ (-(β - 1))),
    ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]

lemma integral_exp_neg_mul_rpow {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (β - 1) = Real.Gamma β / s ^ β := by
  have h1 : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-s * t) * t ^ (β - 1) =
        s ^ (-(β - 1)) * (Real.exp (-(s * t)) * (s * t) ^ (β - 1)) := by
    intro t ht
    rw [Real.mul_rpow (le_of_lt hs) (le_of_lt ht), ← mul_assoc,
      mul_comm (s ^ (-(β - 1))), mul_assoc, ← mul_assoc (s ^ (-(β - 1))),
      ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul, neg_mul]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h1, MeasureTheory.integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u) * u ^ (β - 1)) 0 hs
  rw [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hβ] at hsub
  rw [hsub]
  have hpow : s ^ (-(β - 1)) * s⁻¹ = (s ^ β)⁻¹ := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add hs, show -(β - 1) + -1 = -β by ring,
      Real.rpow_neg (le_of_lt hs)]
  calc s ^ (-(β - 1)) * (s⁻¹ * Real.Gamma β)
      = (s ^ (-(β - 1)) * s⁻¹) * Real.Gamma β := by ring
    _ = (s ^ β)⁻¹ * Real.Gamma β := by rw [hpow]
    _ = Real.Gamma β / s ^ β := by ring

lemma integrableOn_laplace_besselG {γ a s β : ℝ} (hγ : 0 < γ) (hs : 0 < s) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * t ^ (β - 1) * besselG γ (a * t)) (Set.Ioi 0) := by
  have hdom := (integrableOn_exp_neg_mul_rpow hs hβ).const_mul (1 / Real.Gamma (γ + 1))
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hGcont : Continuous (fun t : ℝ => besselG γ (a * t)) :=
      (continuous_iff_continuousAt.mpr fun z =>
        (hasDerivAt_besselG (le_of_lt hγ) z).continuousAt).comp
        (continuous_const.mul continuous_id)
    refine (((continuous_const.mul continuous_id).rexp.continuousOn).mul ?_).mul hGcont.continuousOn
    exact continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have hle := abs_besselG_le_inv_Gamma hγ (a * t)
    calc Real.exp (-s * t) * t ^ (β - 1) * |besselG γ (a * t)|
        ≤ Real.exp (-s * t) * t ^ (β - 1) * (1 / Real.Gamma (γ + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / Real.Gamma (γ + 1) * (Real.exp (-s * t) * t ^ (β - 1)) := by ring

/-- Differentiation under the integral sign for `s ↦ ∫₀^∞ e^{-st} t^{β-1} besselG α (a t) dt`,
proved directly via dominated convergence + the mean value theorem. -/
lemma hasDerivAt_laplace_besselG {α a β s₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs₀ : 0 < s₀) :
    HasDerivAt
      (fun s : ℝ => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (β - 1) * besselG α (a * t))
      (-(∫ t in Set.Ioi (0 : ℝ), Real.exp (-s₀ * t) * t ^ β * besselG α (a * t))) s₀ := by
  have hδ : 0 < s₀ / 2 := half_pos hs₀
  have hGcont : Continuous (fun t : ℝ => besselG α (a * t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_besselG (le_of_lt hα) (a * t)).continuousAt.comp
        ((continuous_const.mul continuous_id).continuousAt)
  let G : ℝ → ℝ → ℝ := fun h t =>
    h⁻¹ * (Real.exp (-(s₀ + h) * t) - Real.exp (-s₀ * t)) * t ^ (β - 1) * besselG α (a * t)
  let bound : ℝ → ℝ := fun t => (1 / Real.Gamma (α + 1)) * (Real.exp (-(s₀ / 2) * t) * t ^ β)
  have hball : Metric.ball (0 : ℝ) (s₀ / 2) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)
  have hlim : Tendsto (fun h : ℝ => ∫ t in Set.Ioi (0 : ℝ), G h t) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), -(Real.exp (-s₀ * t) * t ^ β * besselG α (a * t)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun h =>
        ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hexp1 : ContinuousOn (fun t : ℝ => Real.exp (-(s₀ + h) * t)) (Set.Ioi 0) :=
        ((continuous_const.mul continuous_id).rexp).continuousOn
      have hexp2 : ContinuousOn (fun t : ℝ => Real.exp (-s₀ * t)) (Set.Ioi 0) :=
        ((continuous_const.mul continuous_id).rexp).continuousOn
      have hrp : ContinuousOn (fun t : ℝ => t ^ (β - 1)) (Set.Ioi 0) :=
        continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)
      exact ((continuousOn_const.mul (hexp1.sub hexp2)).mul hrp).mul hGcont.continuousOn
    · filter_upwards [hball] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hsh : s₀ / 2 < s₀ + h := by linarith [(abs_lt.mp hh).1]
      -- Mean value bound: `|exp(-(s₀+h)t) - exp(-s₀t)| ≤ (t * exp(-(s₀/2)t)) * |h|`.
      have hmvt : |Real.exp (-(s₀ + h) * t) - Real.exp (-s₀ * t)| ≤
          t * Real.exp (-(s₀ / 2) * t) * |h| := by
        have hderiv : ∀ u ∈ Set.Ioi (s₀ / 2),
            HasDerivWithinAt (fun x : ℝ => Real.exp (-x * t)) (Real.exp (-u * t) * (-t)) (Set.Ioi (s₀ / 2)) u := by
          intro u _
          have hd := ((hasDerivAt_id u).neg.mul_const t).exp
          simp only [Pi.neg_apply, id_eq] at hd
          have hval : Real.exp (-u * t) * (-1 * t) = Real.exp (-u * t) * (-t) := by ring
          rw [hval] at hd
          exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).hasDerivWithinAt
        have hbd : ∀ u ∈ Set.Ioi (s₀ / 2), ‖Real.exp (-u * t) * (-t)‖ ≤ t * Real.exp (-(s₀ / 2) * t) := by
          intro u hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos ht0]
          have hexp : Real.exp (-u * t) ≤ Real.exp (-(s₀ / 2) * t) :=
            Real.exp_le_exp.mpr (by nlinarith [show s₀ / 2 < u from hu])
          nlinarith
        have hle := (convex_Ioi (s₀ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
          (show s₀ ∈ Set.Ioi (s₀ / 2) from half_lt_self hs₀)
          (show s₀ + h ∈ Set.Ioi (s₀ / 2) from hsh)
        simpa [Real.norm_eq_abs, add_sub_cancel_left] using hle
      have hquot : |h⁻¹ * (Real.exp (-(s₀ + h) * t) - Real.exp (-s₀ * t))| ≤
          t * Real.exp (-(s₀ / 2) * t) := by
        by_cases h0 : h = 0
        · subst h0; simp; positivity
        · rw [abs_mul, abs_inv]
          have hha : 0 < |h| := abs_pos.mpr h0
          calc |h|⁻¹ * |Real.exp (-(s₀ + h) * t) - Real.exp (-s₀ * t)|
              ≤ |h|⁻¹ * (t * Real.exp (-(s₀ / 2) * t) * |h|) :=
                mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg h))
            _ = t * Real.exp (-(s₀ / 2) * t) := by field_simp
      have hpow : t * t ^ (β - 1) = t ^ β := by
        nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht0]; congr 1; ring
      dsimp only [G, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      have hg := abs_besselG_le_inv_Gamma hα (a * t)
      calc |h⁻¹ * (Real.exp (-(s₀ + h) * t) - Real.exp (-s₀ * t))| * t ^ (β - 1) * |besselG α (a * t)|
          ≤ (t * Real.exp (-(s₀ / 2) * t)) * t ^ (β - 1) * (1 / Real.Gamma (α + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hquot (le_of_lt (Real.rpow_pos_of_pos ht0 _)))
              hg (abs_nonneg _) (by positivity)
        _ = 1 / Real.Gamma (α + 1) * (Real.exp (-(s₀ / 2) * t) * (t * t ^ (β - 1))) := by ring
        _ = 1 / Real.Gamma (α + 1) * (Real.exp (-(s₀ / 2) * t) * t ^ β) := by rw [hpow]
    · have h1 := (integrableOn_exp_neg_mul_rpow hδ (show 0 < β + 1 by linarith)).const_mul
        (1 / Real.Gamma (α + 1))
      dsimp only [bound]
      simpa only [add_sub_cancel_right] using h1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x * t)) (Real.exp (-s₀ * t) * (-t)) s₀ := by
        have hd := ((hasDerivAt_id s₀).neg.mul_const t).exp
        simp only [Pi.neg_apply, id_eq] at hd
        have hval : Real.exp (-s₀ * t) * (-1 * t) = Real.exp (-s₀ * t) * (-t) := by ring
        rw [hval] at hd
        exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp h1
      simp only [smul_eq_mul] at hslope
      have hpow : t * t ^ (β - 1) = t ^ β := by
        nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht0]; congr 1; ring
      have hlim_pt := (hslope.mul_const (t ^ (β - 1))).mul_const (besselG α (a * t))
      have hval : Real.exp (-s₀ * t) * -t * t ^ (β - 1) * besselG α (a * t) =
          -(Real.exp (-s₀ * t) * t ^ β * besselG α (a * t)) := by rw [← hpow]; ring
      rwa [hval] at hlim_pt
  rw [MeasureTheory.integral_neg] at hlim
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hlim.congr' ?_
  filter_upwards [hball] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hsh_pos : 0 < s₀ + h := by linarith [(abs_lt.mp hh).1]
  have hint1 := integrableOn_laplace_besselG (a := a) hα hsh_pos hβ
  have hint0 := integrableOn_laplace_besselG (a := a) hα hs₀ hβ
  rw [smul_eq_mul, ← MeasureTheory.integral_sub hint1 hint0, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  dsimp only [G]; ring

/-- The Bessel Laplace ODE: `(s² + a²) L₂(s) - s L₁(s) = α² L₀(s)` for all `α > 0, a > 0, s > 0`. -/
lemma laplace_besselG_ode {α a s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    (s ^ 2 + a ^ 2) * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t)) -
      s * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * t ^ α * besselG α (a * t)) =
      α ^ 2 * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (α - 1) * besselG α (a * t)) := by
  let y : ℝ → ℝ := fun t => t ^ α * besselG α (a * t)
  let y' : ℝ → ℝ := fun t =>
    α * t ^ (α - 1) * besselG α (a * t) - (a ^ 2 / 2) * t ^ (α + 1) * besselG (α + 1) (a * t)
  let z : ℝ → ℝ := fun t =>
    α * t ^ α * besselG α (a * t) - (a ^ 2 / 2) * t ^ (α + 2) * besselG (α + 1) (a * t)
  let z' : ℝ → ℝ := fun t =>
    α ^ 2 * t ^ (α - 1) * besselG α (a * t) - a ^ 2 * t ^ (α + 1) * besselG α (a * t)
  have hy_deriv : ∀ t : ℝ, 0 < t → HasDerivAt y (y' t) t := by
    intro t ht
    have hrp : HasDerivAt (fun u : ℝ => u ^ α) (α * t ^ (α - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := α) (Or.inl (ne_of_gt ht))
    have hg : HasDerivAt (fun u : ℝ => besselG α (a * u))
        (-(a * t / 2) * besselG (α + 1) (a * t) * a) t := by
      have hcomp := (hasDerivAt_besselG (le_of_lt hα) (a * t)).comp t
        (show HasDerivAt (fun u : ℝ => a * u) a t by simpa using (hasDerivAt_id t).const_mul a)
      exact hcomp
    have hprod := hrp.mul hg
    have hpow : t ^ α * t = t ^ (α + 1) := (Real.rpow_add_one (ne_of_gt ht) α).symm
    have hval : α * t ^ (α - 1) * besselG α (a * t) +
        t ^ α * (-(a * t / 2) * besselG (α + 1) (a * t) * a) = y' t := by
      dsimp [y']; rw [← hpow]; ring
    rwa [hval] at hprod
  have hz_eq : ∀ t : ℝ, 0 < t → z t = t * y' t := by
    intro t ht
    dsimp [z, y']
    have h1 : t * t ^ (α - 1) = t ^ α := by
      nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; ring
    have h2 : t * t ^ (α + 1) = t ^ (α + 2) := by
      nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; ring
    rw [← h1, ← h2]; ring
  have hz_deriv : ∀ t : ℝ, 0 < t → HasDerivAt z (z' t) t := by
    intro t ht
    have hrp1 : HasDerivAt (fun u : ℝ => u ^ α) (α * t ^ (α - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := α) (Or.inl (ne_of_gt ht))
    have hg1 : HasDerivAt (fun u : ℝ => besselG α (a * u))
        (-(a * t / 2) * besselG (α + 1) (a * t) * a) t :=
      (hasDerivAt_besselG (le_of_lt hα) (a * t)).comp t
        (show HasDerivAt (fun u : ℝ => a * u) a t by simpa using (hasDerivAt_id t).const_mul a)
    have hrp2 : HasDerivAt (fun u : ℝ => u ^ (α + 2)) ((α + 2) * t ^ (α + 1)) t := by
      have hd := (hasDerivAt_id t).rpow_const (p := α + 2) (Or.inl (ne_of_gt ht))
      have hsub : α + 2 - 1 = α + 1 := by ring
      simpa [hsub] using hd
    have hg2 : HasDerivAt (fun u : ℝ => besselG (α + 1) (a * u))
        (-(a * t / 2) * besselG (α + 1 + 1) (a * t) * a) t :=
      (hasDerivAt_besselG (by linarith) (a * t)).comp t
        (show HasDerivAt (fun u : ℝ => a * u) a t by simpa using (hasDerivAt_id t).const_mul a)
    have hdiff := ((hrp1.mul hg1).const_mul α).sub ((hrp2.mul hg2).const_mul (a ^ 2 / 2))
    have hpow1 : t ^ α * t = t ^ (α + 1) := (Real.rpow_add_one (ne_of_gt ht) α).symm
    have hpow2 : t ^ (α + 2) * t = t ^ (α + 1) * t ^ 2 := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht, ← Real.rpow_add_one (ne_of_gt ht)]
      congr 1; push_cast; ring
    have hrec := besselG_recurrence (le_of_lt hα) (a * t)
    have hval : α * (α * t ^ (α - 1) * besselG α (a * t) +
          t ^ α * (-(a * t / 2) * besselG (α + 1) (a * t) * a)) -
        a ^ 2 / 2 * ((α + 2) * t ^ (α + 1) * besselG (α + 1) (a * t) +
          t ^ (α + 2) * (-(a * t / 2) * besselG (α + 1 + 1) (a * t) * a)) = z' t := by
      rw [show α + 1 + 1 = α + 2 by ring]
      dsimp [z']
      have hA : t ^ α * (-(a * t / 2) * besselG (α + 1) (a * t) * a) =
          -(a ^ 2 / 2) * t ^ (α + 1) * besselG (α + 1) (a * t) := by rw [← hpow1]; ring
      have hB : t ^ (α + 2) * (-(a * t / 2) * besselG (α + 2) (a * t) * a) =
          -(a ^ 2 / 2) * t ^ (α + 1) * t ^ 2 * besselG (α + 2) (a * t) := by
        calc t ^ (α + 2) * (-(a * t / 2) * besselG (α + 2) (a * t) * a)
            = -(a ^ 2 / 2) * (t ^ (α + 2) * t) * besselG (α + 2) (a * t) := by ring
          _ = -(a ^ 2 / 2) * (t ^ (α + 1) * t ^ 2) * besselG (α + 2) (a * t) := by rw [hpow2]
          _ = -(a ^ 2 / 2) * t ^ (α + 1) * t ^ 2 * besselG (α + 2) (a * t) := by ring
      rw [hA, hB]
      calc α * (α * t ^ (α - 1) * besselG α (a * t) +
              -(a ^ 2 / 2) * t ^ (α + 1) * besselG (α + 1) (a * t)) -
            a ^ 2 / 2 * ((α + 2) * t ^ (α + 1) * besselG (α + 1) (a * t) +
              -(a ^ 2 / 2) * t ^ (α + 1) * t ^ 2 * besselG (α + 2) (a * t))
          = α ^ 2 * t ^ (α - 1) * besselG α (a * t) -
              a ^ 2 * t ^ (α + 1) * ((α + 1) * besselG (α + 1) (a * t) -
                ((a * t) ^ 2 / 4) * besselG (α + 2) (a * t)) := by ring
        _ = α ^ 2 * t ^ (α - 1) * besselG α (a * t) - a ^ 2 * t ^ (α + 1) * besselG α (a * t) := by
            rw [hrec]
    rw [hval] at hdiff
    exact hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [z, Pi.sub_apply, Pi.mul_apply]; ring)
  -- Continuity of `g_α`, `g_{α+1}` for interval integrability on `[ε, R]`.
  have hG0c : Continuous (fun t : ℝ => besselG α (a * t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_besselG (le_of_lt hα) (a * t)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
  have hG1c : Continuous (fun t : ℝ => besselG (α + 1) (a * t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_besselG (by linarith) (a * t)).continuousAt.comp
        (continuous_const.mul continuous_id).continuousAt
  -- Finite-interval IBP identity on `[ε, R]` for `0 < ε < R`.
  have hibp : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      α ^ 2 * (∫ t in ε..R, Real.exp (-s * t) * t ^ (α - 1) * besselG α (a * t)) -
        a ^ 2 * (∫ t in ε..R, Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t)) =
      Real.exp (-s * R) * (z R + s * R * y R) - Real.exp (-s * ε) * (z ε + s * ε * y ε) -
        s * (∫ t in ε..R, Real.exp (-s * t) * t ^ α * besselG α (a * t)) +
        s ^ 2 * (∫ t in ε..R, Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t)) := by
    intro ε R hε hεR
    have hpos_mem : ∀ t ∈ Set.uIcc ε R, 0 < t := fun t ht => by
      rw [Set.uIcc_of_le hεR] at ht; linarith [ht.1]
    have hcont_rpow : ∀ p : ℝ, ContinuousOn (fun t : ℝ => t ^ p) (Set.uIcc ε R) := fun p =>
      continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt (hpos_mem t ht))
    have hcont_exp : ContinuousOn (fun t : ℝ => Real.exp (-s * t)) (Set.uIcc ε R) :=
      ((continuous_const.mul continuous_id).rexp).continuousOn
    -- First IBP: `∫ ε..R, exp(-st) * z'(t) dt`
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := ε) (b := R)
      (u := fun t => Real.exp (-s * t)) (u' := fun t => -s * Real.exp (-s * t))
      (v := z) (v' := z')
      (fun t _ => by
        have hd := ((hasDerivAt_id t).const_mul (-s)).exp
        simpa [mul_comm] using hd)
      (fun t ht => hz_deriv t (hpos_mem t ht))
      ((continuousOn_const.mul hcont_exp).intervalIntegrable)
      ((((continuousOn_const.mul (hcont_rpow (α - 1))).mul hG0c.continuousOn).sub
        ((continuousOn_const.mul (hcont_rpow (α + 1))).mul hG0c.continuousOn)).intervalIntegrable)
    -- Second IBP: `∫ ε..R, (exp(-st) * t) * y'(t) dt`
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := ε) (b := R)
      (u := fun t => Real.exp (-s * t) * t) (u' := fun t => (1 - s * t) * Real.exp (-s * t))
      (v := y) (v' := y')
      (fun t _ => by
        have hd := (((hasDerivAt_id t).const_mul (-s)).exp).mul (hasDerivAt_id t)
        simp only [id_eq] at hd
        have hval : Real.exp (-s * t) * (-s * 1) * t + Real.exp (-s * t) * 1 =
            (1 - s * t) * Real.exp (-s * t) := by ring
        rw [hval] at hd
        exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
      (fun t ht => hy_deriv t (hpos_mem t ht))
      ((((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul hcont_exp)).intervalIntegrable)
      ((((continuousOn_const.mul (hcont_rpow (α - 1))).mul hG0c.continuousOn).sub
        ((continuousOn_const.mul (hcont_rpow (α + 1))).mul hG1c.continuousOn)).intervalIntegrable)
    -- Rewrite LHS of `h1` and RHS integrals cleanly.
    have hI0 : IntervalIntegrable (fun t => Real.exp (-s * t) * t ^ (α - 1) * besselG α (a * t)) volume ε R :=
      ((hcont_exp.mul (hcont_rpow (α - 1))).mul hG0c.continuousOn).intervalIntegrable
    have hI1 : IntervalIntegrable (fun t => Real.exp (-s * t) * t ^ α * besselG α (a * t)) volume ε R :=
      ((hcont_exp.mul (hcont_rpow α)).mul hG0c.continuousOn).intervalIntegrable
    have hI2 : IntervalIntegrable (fun t => Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t)) volume ε R :=
      ((hcont_exp.mul (hcont_rpow (α + 1))).mul hG0c.continuousOn).intervalIntegrable
    have hLHS1 : ∫ t in ε..R, Real.exp (-s * t) * z' t =
        α ^ 2 * (∫ t in ε..R, Real.exp (-s * t) * t ^ (α - 1) * besselG α (a * t)) -
        a ^ 2 * (∫ t in ε..R, Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t)) := by
      have hfun : (fun t => Real.exp (-s * t) * z' t) =
          (fun t => α ^ 2 * (Real.exp (-s * t) * t ^ (α - 1) * besselG α (a * t)) -
            a ^ 2 * (Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t))) := by
        ext t; dsimp [z']; ring
      rw [hfun, intervalIntegral.integral_sub (hI0.const_mul _) (hI2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hmid1 : ∫ t in ε..R, -s * Real.exp (-s * t) * z t =
        -s * (∫ t in ε..R, Real.exp (-s * t) * t * y' t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [hz_eq t (hpos_mem t ht)]; ring
    have hmid2 : ∫ t in ε..R, (1 - s * t) * Real.exp (-s * t) * y t =
        (∫ t in ε..R, Real.exp (-s * t) * t ^ α * besselG α (a * t)) -
        s * (∫ t in ε..R, Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t)) := by
      have hcongr : ∫ t in ε..R, (1 - s * t) * Real.exp (-s * t) * y t =
          ∫ t in ε..R, (Real.exp (-s * t) * t ^ α * besselG α (a * t) -
            s * (Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t))) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        have hpow : t * t ^ α = t ^ (α + 1) := by
          nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add (hpos_mem t ht)]; congr 1; ring
        dsimp [y]; rw [← hpow]; ring
      rw [hcongr, intervalIntegral.integral_sub hI1 (hI2.const_mul _),
        intervalIntegral.integral_const_mul]
    rw [hLHS1, hmid1, h2, hmid2] at h1
    linarith
  -- Pass to the limit along `ε_n = 1 / (n + 2)` and `R_n = n + 2`.
  let εs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let Rs : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hε_pos : ∀ n : ℕ, 0 < εs n := fun n => by dsimp [εs]; positivity
  have hε_le_R : ∀ n : ℕ, εs n ≤ Rs n := fun n => by
    dsimp [εs, Rs]
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hlim_int : ∀ β : ℝ, 0 < β →
      Tendsto (fun n : ℕ => ∫ t in εs n..Rs n, Real.exp (-s * t) * t ^ (β - 1) * besselG α (a * t))
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (β - 1) * besselG α (a * t))) := by
    intro β hβ
    let g : ℝ → ℝ := fun t => Real.exp (-s * t) * t ^ (β - 1) * besselG α (a * t)
    change Tendsto (fun n : ℕ => ∫ t in εs n..Rs n, g t) atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), g t))
    have hrewrite_ind : ∀ n : ℕ, ∫ t in εs n..Rs n, g t =
        ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (εs n) (Rs n)).indicator g t := fun n => by
      rw [intervalIntegral.integral_of_le (hε_le_R n),
        MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (le_of_lt (hε_pos n))))]
    simp_rw [hrewrite_ind]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t => ‖g t‖) ?_ ?_ ?_ ?_
    · intro n
      exact ((integrableOn_laplace_besselG hα hs hβ).aestronglyMeasurable).indicator measurableSet_Ioc
    · exact (integrableOn_laplace_besselG hα hs hβ).norm
    · intro n
      filter_upwards with t
      exact norm_indicator_le_norm_self g t
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / t)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt t
      filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with n hn
      have h1 : εs n < t := by
        dsimp [εs]
        have hn1 : 1 / t < (n : ℝ) + 2 := by
          have : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
          linarith
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have := (div_lt_iff₀ ht0).mp hn1
        linarith
      have h2 : t ≤ Rs n := by
        dsimp [Rs]
        have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
        linarith
      exact (Set.indicator_of_mem (show t ∈ Set.Ioc (εs n) (Rs n) from ⟨h1, h2⟩) g).symm
  -- Boundary terms vanish as `n → ∞`.
  have hbd_R : Tendsto (fun n : ℕ => Real.exp (-s * Rs n) * (z (Rs n) + s * Rs n * y (Rs n)))
      atTop (𝓝 0) := by
    have hR_top : Tendsto Rs atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hterm : ∀ p : ℝ, Tendsto (fun n : ℕ => Real.exp (-s * Rs n) * (Rs n) ^ p) atTop (𝓝 0) := fun p => by
      have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p s hs).comp hR_top
      refine h0.congr fun n => ?_; dsimp; ring
    let C : ℝ := (α + s) * (1 / Real.Gamma (α + 1)) + (a ^ 2 / 2) * (1 / Real.Gamma (α + 2))
    refine squeeze_zero_norm (a := fun n =>
        (α + s) * (1 / Real.Gamma (α + 1)) * (Real.exp (-s * Rs n) * (Rs n) ^ α) +
        (a ^ 2 / 2) * (1 / Real.Gamma (α + 2)) * (Real.exp (-s * Rs n) * (Rs n) ^ (α + 2)) +
        s * (1 / Real.Gamma (α + 1)) * (Real.exp (-s * Rs n) * (Rs n) ^ (α + 1))) ?_ ?_
    · intro n
      have hRn : 0 < Rs n := by dsimp [Rs]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      dsimp [z, y]
      have h1 := abs_besselG_le_inv_Gamma hα (a * Rs n)
      have h2 := abs_besselG_le_inv_Gamma (show 0 < α + 1 by linarith) (a * Rs n)
      rw [show α + 1 + 1 = α + 2 by ring] at h2
      have htri : |α * Rs n ^ α * besselG α (a * Rs n) -
          a ^ 2 / 2 * Rs n ^ (α + 2) * besselG (α + 1) (a * Rs n) +
          s * Rs n * (Rs n ^ α * besselG α (a * Rs n))| ≤
          α * Rs n ^ α * (1 / Real.Gamma (α + 1)) +
          a ^ 2 / 2 * Rs n ^ (α + 2) * (1 / Real.Gamma (α + 2)) +
          s * Rs n ^ (α + 1) * (1 / Real.Gamma (α + 1)) := by
        have hpow : Rs n * Rs n ^ α = Rs n ^ (α + 1) := by
          nth_rw 1 [← Real.rpow_one (Rs n)]; rw [← Real.rpow_add hRn]; congr 1; ring
        have htri1 := abs_add_le
          (α * Rs n ^ α * besselG α (a * Rs n) - a ^ 2 / 2 * Rs n ^ (α + 2) * besselG (α + 1) (a * Rs n))
          (s * Rs n * (Rs n ^ α * besselG α (a * Rs n)))
        have htri2 := abs_sub
          (α * Rs n ^ α * besselG α (a * Rs n))
          (a ^ 2 / 2 * Rs n ^ (α + 2) * besselG (α + 1) (a * Rs n))
        have hb1 : |α * Rs n ^ α * besselG α (a * Rs n)| ≤ α * Rs n ^ α * (1 / Real.Gamma (α + 1)) := by
          rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (Real.rpow_pos_of_pos hRn _)]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hb2 : |a ^ 2 / 2 * Rs n ^ (α + 2) * besselG (α + 1) (a * Rs n)| ≤
            a ^ 2 / 2 * Rs n ^ (α + 2) * (1 / Real.Gamma (α + 2)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.rpow_pos_of_pos hRn _)]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        have hb3 : |s * Rs n * (Rs n ^ α * besselG α (a * Rs n))| ≤
            s * Rs n ^ (α + 1) * (1 / Real.Gamma (α + 1)) := by
          rw [show s * Rs n * (Rs n ^ α * besselG α (a * Rs n)) =
            s * Rs n ^ (α + 1) * besselG α (a * Rs n) by rw [← hpow]; ring]
          rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (Real.rpow_pos_of_pos hRn _)]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      have hG1pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hexp_nn : 0 ≤ Real.exp (-s * Rs n) := le_of_lt (Real.exp_pos _)
      have hmul := mul_le_mul_of_nonneg_left htri hexp_nn
      have hns : 0 ≤ s * (1 / Real.Gamma (α + 1)) * (Real.exp (-s * Rs n) * Rs n ^ α) := by positivity
      linarith
    · have hA := ((hterm α).const_mul ((α + s) * (1 / Real.Gamma (α + 1))))
      have hB := ((hterm (α + 2)).const_mul ((a ^ 2 / 2) * (1 / Real.Gamma (α + 2))))
      have hC := ((hterm (α + 1)).const_mul (s * (1 / Real.Gamma (α + 1))))
      simpa using (hA.add hB).add hC
  have hbd_ε : Tendsto (fun n : ℕ => Real.exp (-s * εs n) * (z (εs n) + s * εs n * y (εs n)))
      atTop (𝓝 0) := by
    have hε_zero : Tendsto εs atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by
        dsimp [εs]; push_cast; ring
    have hpow_zero : ∀ p : ℝ, 0 < p → Tendsto (fun n : ℕ => (εs n) ^ p) atTop (𝓝 0) := fun p hp => by
      have h0 : Tendsto (fun x : ℝ => x ^ p) (𝓝 0) (𝓝 ((0 : ℝ) ^ p)) :=
        (Real.continuous_rpow_const (le_of_lt hp)).continuousAt
      rw [Real.zero_rpow (ne_of_gt hp)] at h0
      exact h0.comp hε_zero
    refine squeeze_zero_norm (a := fun n =>
        α * (1 / Real.Gamma (α + 1)) * (εs n) ^ α +
        (a ^ 2 / 2) * (1 / Real.Gamma (α + 2)) * (εs n) ^ (α + 2) +
        s * (1 / Real.Gamma (α + 1)) * (εs n) ^ (α + 1)) ?_ ?_
    · intro n
      have hεn : 0 < εs n := hε_pos n
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le1 : Real.exp (-s * εs n) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      dsimp [z, y]
      have h1 := abs_besselG_le_inv_Gamma hα (a * εs n)
      have h2 := abs_besselG_le_inv_Gamma (show 0 < α + 1 by linarith) (a * εs n)
      rw [show α + 1 + 1 = α + 2 by ring] at h2
      have hpow : εs n * εs n ^ α = εs n ^ (α + 1) := by
        nth_rw 1 [← Real.rpow_one (εs n)]; rw [← Real.rpow_add hεn]; congr 1; ring
      have htri1 := abs_add_le
        (α * εs n ^ α * besselG α (a * εs n) - a ^ 2 / 2 * εs n ^ (α + 2) * besselG (α + 1) (a * εs n))
        (s * εs n * (εs n ^ α * besselG α (a * εs n)))
      have htri2 := abs_sub
        (α * εs n ^ α * besselG α (a * εs n))
        (a ^ 2 / 2 * εs n ^ (α + 2) * besselG (α + 1) (a * εs n))
      have hb1 : |α * εs n ^ α * besselG α (a * εs n)| ≤ α * (1 / Real.Gamma (α + 1)) * εs n ^ α := by
        rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos (Real.rpow_pos_of_pos hεn _)]
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ α * εs n ^ α by positivity)]
      have hb2 : |a ^ 2 / 2 * εs n ^ (α + 2) * besselG (α + 1) (a * εs n)| ≤
          a ^ 2 / 2 * (1 / Real.Gamma (α + 2)) * εs n ^ (α + 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.rpow_pos_of_pos hεn _)]
        nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ a ^ 2 / 2 * εs n ^ (α + 2) by positivity)]
      have hb3 : |s * εs n * (εs n ^ α * besselG α (a * εs n))| ≤
          s * (1 / Real.Gamma (α + 1)) * εs n ^ (α + 1) := by
        rw [show s * εs n * (εs n ^ α * besselG α (a * εs n)) =
          s * εs n ^ (α + 1) * besselG α (a * εs n) by rw [← hpow]; ring]
        rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (Real.rpow_pos_of_pos hεn _)]
        nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ s * εs n ^ (α + 1) by positivity)]
      have hsum_le : |α * εs n ^ α * besselG α (a * εs n) -
          a ^ 2 / 2 * εs n ^ (α + 2) * besselG (α + 1) (a * εs n) +
          s * εs n * (εs n ^ α * besselG α (a * εs n))| ≤
          α * (1 / Real.Gamma (α + 1)) * εs n ^ α +
          a ^ 2 / 2 * (1 / Real.Gamma (α + 2)) * εs n ^ (α + 2) +
          s * (1 / Real.Gamma (α + 1)) * εs n ^ (α + 1) := by linarith
      exact (mul_le_of_le_one_left (abs_nonneg _) hexp_le1).trans hsum_le
    · have hA := (hpow_zero α hα).const_mul (α * (1 / Real.Gamma (α + 1)))
      have hB := (hpow_zero (α + 2) (by linarith)).const_mul (a ^ 2 / 2 * (1 / Real.Gamma (α + 2)))
      have hC := (hpow_zero (α + 1) (by linarith)).const_mul (s * (1 / Real.Gamma (α + 1)))
      simpa using (hA.add hB).add hC
  have hlimL := ((hlim_int α hα).const_mul (α ^ 2)).sub
    ((hlim_int (α + 2) (by linarith)).const_mul (a ^ 2))
  have hlimR := ((hbd_R.sub hbd_ε).sub
    ((hlim_int (α + 1) (by linarith)).const_mul s)).add
    ((hlim_int (α + 2) (by linarith)).const_mul (s ^ 2))
  have heq_seq : ∀ n : ℕ,
      α ^ 2 * (∫ t in εs n..Rs n, Real.exp (-s * t) * t ^ (α - 1) * besselG α (a * t)) -
        a ^ 2 * (∫ t in εs n..Rs n, Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t)) =
      Real.exp (-s * Rs n) * (z (Rs n) + s * Rs n * y (Rs n)) -
        Real.exp (-s * εs n) * (z (εs n) + s * εs n * y (εs n)) -
        s * (∫ t in εs n..Rs n, Real.exp (-s * t) * t ^ α * besselG α (a * t)) +
        s ^ 2 * (∫ t in εs n..Rs n, Real.exp (-s * t) * t ^ (α + 1) * besselG α (a * t)) :=
    fun n => hibp (εs n) (Rs n) (hε_pos n) (hε_le_R n)
  simp only [add_sub_cancel_right, show α + 2 - 1 = α + 1 by ring] at hlimL hlimR
  have hlim_eq := tendsto_nhds_unique hlimL
    (by
      have hlimR' := hlimR.congr fun n => (heq_seq n).symm
      simpa [sub_zero, zero_sub] using hlimR')
  simp only [neg_mul] at hlim_eq ⊢
  linarith

/-- Exact Laplace transform: for `α > 0`, `a > 0`, `s > 0`,
`∫₀^∞ e^{-st} (α/t) J_α(a t) dt = exp(-α arsinh(s / a))`. -/
lemma laplace_besselJ_div_t {α a s : ℝ} (hα : 0 < α) (ha : 0 < a) (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (α / t) * besselJ α (a * t) =
      Real.exp (-α * Real.arsinh (s / a)) := by
  let L0 : ℝ → ℝ := fun x =>
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (α - 1) * besselG α (a * t)
  let L1 : ℝ → ℝ := fun x =>
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ α * besselG α (a * t)
  let L2 : ℝ → ℝ := fun x =>
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (α + 1) * besselG α (a * t)
  have hφ_eq : ∀ x : ℝ, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * (α / t) * besselJ α (a * t) =
      α * (a / 2) ^ α * L0 x := fun x => by
    dsimp [L0]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [besselJ_eq_rpow_mul_besselG (by positivity : 0 < a * t),
      show a * t / 2 = (a / 2) * t by ring, Real.mul_rpow (by positivity) (le_of_lt ht0)]
    have hpow : t ^ α / t = t ^ (α - 1) := by
      rw [Real.rpow_sub ht0, Real.rpow_one]
    calc Real.exp (-x * t) * (α / t) * ((a / 2) ^ α * t ^ α * besselG α (a * t))
        = α * (a / 2) ^ α * (Real.exp (-x * t) * (t ^ α / t) * besselG α (a * t)) := by ring
      _ = α * (a / 2) ^ α * (Real.exp (-x * t) * t ^ (α - 1) * besselG α (a * t)) := by rw [hpow]
  rw [hφ_eq s]
  -- Define `h(u) = α * (a/2)^α * L0(a * sinh u)` on `u > 0`, and solve `h'' = α² h`.
  let Phi : ℝ → ℝ := fun x => α * (a / 2) ^ α * L0 x
  let h : ℝ → ℝ := fun u => Phi (a * Real.sinh u)
  let h' : ℝ → ℝ := fun u => -(α * (a / 2) ^ α * (a * Real.cosh u) * L1 (a * Real.sinh u))
  have hh_deriv : ∀ u : ℝ, 0 < u → HasDerivAt h (h' u) u := fun u hu => by
    have hsinh : 0 < a * Real.sinh u := mul_pos ha (Real.sinh_pos_iff.mpr hu)
    have hL0 : HasDerivAt L0 (-L1 (a * Real.sinh u)) (a * Real.sinh u) :=
      hasDerivAt_laplace_besselG hα hα hsinh
    have hPhid : HasDerivAt Phi (α * (a / 2) ^ α * (-L1 (a * Real.sinh u))) (a * Real.sinh u) :=
      hL0.const_mul _
    have hcomp := hPhid.comp u ((Real.hasDerivAt_sinh u).const_mul a)
    have hval : α * (a / 2) ^ α * -L1 (a * Real.sinh u) * (a * Real.cosh u) = h' u := by
      dsimp [h']; ring
    rwa [hval] at hcomp
  have hh'_deriv : ∀ u : ℝ, 0 < u → HasDerivAt h' (α ^ 2 * h u) u := fun u hu => by
    have hsinh : 0 < a * Real.sinh u := mul_pos ha (Real.sinh_pos_iff.mpr hu)
    have hL1 : HasDerivAt L1 (-L2 (a * Real.sinh u)) (a * Real.sinh u) := by
      have hd := hasDerivAt_laplace_besselG (a := a) (β := α + 1) hα (by linarith) hsinh
      simpa [L1, L2, add_sub_cancel_right] using hd
    have hL1c := hL1.comp u ((Real.hasDerivAt_sinh u).const_mul a)
    have hcosh := (Real.hasDerivAt_cosh u).const_mul a
    have hprod := ((hcosh.mul hL1c).const_mul (α * (a / 2) ^ α)).neg
    have hode := laplace_besselG_ode (a := a) hα hsinh
    have hch2 : (a * Real.sinh u) ^ 2 + a ^ 2 = (a * Real.cosh u) ^ 2 := by
      have := Real.cosh_sq_sub_sinh_sq u
      nlinarith
    rw [hch2] at hode
    have hval : -(α * (a / 2) ^ α *
        (a * Real.sinh u * L1 (a * Real.sinh u) +
          a * Real.cosh u * (-L2 (a * Real.sinh u) * (a * Real.cosh u)))) = α ^ 2 * h u := by
      dsimp [h, Phi, L0, L1, L2] at hode ⊢
      linear_combination (α * (a / 2) ^ α) * hode
    simp only [Function.comp_def] at hprod
    rw [hval] at hprod
    exact hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
      simp only [h', Pi.neg_apply, Pi.mul_apply]; ring)
  -- Bound `|L0 x| ≤ Γ(α) / (Γ(α+1) * x^α)` and `|L1 x| ≤ Γ(α+1) / (Γ(α+1) * x^(α+1))` for `x > 0`.
  have hL_bound : ∀ (β x : ℝ), 0 < β → 0 < x →
      |∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (β - 1) * besselG α (a * t)| ≤
        Real.Gamma β / (Real.Gamma (α + 1) * x ^ β) := fun β x hβ hx => by
    calc |∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (β - 1) * besselG α (a * t)|
        = ‖∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * t) * t ^ (β - 1) * besselG α (a * t)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-x * t) * t ^ (β - 1) * besselG α (a * t)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), (1 / Real.Gamma (α + 1)) * (Real.exp (-x * t) * t ^ (β - 1)) := by
          refine MeasureTheory.setIntegral_mono_on
            (integrableOn_laplace_besselG hα hx hβ).norm
            ((integrableOn_exp_neg_mul_rpow hx hβ).const_mul _) measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := ht
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
          have hg := abs_besselG_le_inv_Gamma hα (a * t)
          calc Real.exp (-x * t) * t ^ (β - 1) * |besselG α (a * t)|
              ≤ Real.exp (-x * t) * t ^ (β - 1) * (1 / Real.Gamma (α + 1)) :=
                mul_le_mul_of_nonneg_left hg (by positivity)
            _ = 1 / Real.Gamma (α + 1) * (Real.exp (-x * t) * t ^ (β - 1)) := by ring
      _ = Real.Gamma β / (Real.Gamma (α + 1) * x ^ β) := by
          rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_rpow hx hβ]; ring
  have hsinh_atTop : Tendsto Real.sinh atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop (f₁ := fun u : ℝ => (Real.exp u + (-1)) / 2) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
      rw [Real.sinh_eq]
      have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · exact (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  -- Wronskian 1: `W₁(u) = exp(-α u) * (h'(u) + α h(u))` has derivative `0` on `Ioi 0`, and `→ 0` at `∞`.
  let W1 : ℝ → ℝ := fun u => Real.exp (-α * u) * (h' u + α * h u)
  have hW1_zero : ∀ u : ℝ, 0 < u → W1 u = 0 := by
    have hW1_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt W1 0 u := fun u hu => by
      have hd1 : HasDerivAt (fun v => Real.exp (-α * v)) (Real.exp (-α * u) * (-α)) u := by
        simpa using ((hasDerivAt_id u).const_mul (-α)).exp
      have hd2 : HasDerivAt (fun v => h' v + α * h v) (α ^ 2 * h u + α * h' u) u :=
        (hh'_deriv u hu).add ((hh_deriv u hu).const_mul α)
      have hprod := hd1.mul hd2
      have hval : Real.exp (-α * u) * -α * (h' u + α * h u) +
          Real.exp (-α * u) * (α ^ 2 * h u + α * h' u) = 0 := by ring
      rwa [hval] at hprod
    have hW1_const : ∀ u v : ℝ, 0 < u → 0 < v → W1 u = W1 v := fun u v hu hv =>
      (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun x hx => (hW1_d x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [hasDerivAt_iff_hasFDerivAt.mp (hW1_d x hx) |>.hasFDerivWithinAt.fderivWithin
            (uniqueDiffWithinAt_convex (convex_Ioi 0) (by simp [Set.nonempty_Ioi]) (subset_closure hx))]
          simp)
        hu hv
    -- Show `W1 u → 0` as `u → ∞`.
    have hW1_lim : Tendsto W1 atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => Real.exp (-α * u) * (α * h u)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun u =>
            Real.exp (-α * u) * (α * (α * (a / 2) ^ α *
              (Real.Gamma α / (Real.Gamma (α + 1) * (a * Real.sinh u) ^ α))))) ?_ ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
          have hsu : 0 < a * Real.sinh u := mul_pos ha (Real.sinh_pos_iff.mpr hu)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hα]
          have hb : |h u| ≤ α * (a / 2) ^ α * (Real.Gamma α / (Real.Gamma (α + 1) * (a * Real.sinh u) ^ α)) := by
            dsimp [h, Phi]
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left (hL_bound α (a * Real.sinh u) hα hsu) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (le_of_lt hα)) (by positivity)
        · have hsub : Tendsto (fun u : ℝ => (a * Real.sinh u) ^ α) atTop atTop :=
            (tendsto_rpow_atTop hα).comp (hsinh_atTop.const_mul_atTop ha)
          have hinv : Tendsto (fun u : ℝ =>
              Real.Gamma α / (Real.Gamma (α + 1) * (a * Real.sinh u) ^ α)) atTop (𝓝 0) := by
            have hden : Tendsto (fun u : ℝ => Real.Gamma (α + 1) * (a * Real.sinh u) ^ α) atTop atTop :=
              hsub.const_mul_atTop (Real.Gamma_pos_of_pos (by linarith))
            exact tendsto_const_nhds.div_atTop hden
          have hexp0 : Tendsto (fun u : ℝ => Real.exp (-α * u)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
          simpa using hexp0.mul ((hinv.const_mul _).const_mul _)
      have h2 : Tendsto (fun u : ℝ => Real.exp (-α * u) * h' u) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun u =>
            Real.exp (-α * u) * (α * (a / 2) ^ α *
              (a * Real.cosh u) * (Real.Gamma (α + 1) / (Real.Gamma (α + 1) * (a * Real.sinh u) ^ (α + 1))))) ?_ ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
          have hsu : 0 < a * Real.sinh u := mul_pos ha (Real.sinh_pos_iff.mpr hu)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          dsimp [h']
          rw [abs_neg, abs_mul, abs_of_pos (by have := Real.cosh_pos u; positivity)]
          have hL1b := hL_bound (α + 1) (a * Real.sinh u) (by linarith) hsu
          simp only [add_sub_cancel_right] at hL1b
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hL1b (by have := Real.cosh_pos u; positivity)) (by positivity)
        · -- For `u ≥ 1`, `cosh u / sinh u ≤ 2`, so `(cosh u) / (sinh u)^(α+1) ≤ 2 / (sinh u)^α → 0`.
          refine squeeze_zero' ?_ ?_ (show Tendsto (fun u : ℝ =>
              Real.exp (-α * u) * (α * (a / 2) ^ α * (2 / (a * Real.sinh u) ^ α))) atTop (𝓝 0) from ?_)
          · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
            have hsu : 0 < a * Real.sinh u := mul_pos ha (Real.sinh_pos_iff.mpr hu)
            have := Real.cosh_pos u
            have := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
            positivity
          · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
            have hsu : 0 < a * Real.sinh u := mul_pos ha (Real.sinh_pos_iff.mpr (by linarith))
            have hGne : Real.Gamma (α + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
            have hcs : Real.cosh u ≤ 2 * Real.sinh u := by
              rw [Real.cosh_eq, Real.sinh_eq]
              have h1 : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
              have h2 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp (by linarith)
              have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
              have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              have h5 : Real.exp 1 ≤ Real.exp u := Real.exp_le_exp.mpr hu
              nlinarith [Real.exp_pos (-u)]
            have hpow : (a * Real.sinh u) ^ (α + 1) = (a * Real.sinh u) ^ α * (a * Real.sinh u) :=
              Real.rpow_add_one (ne_of_gt hsu) α
            have hratio : a * Real.cosh u * (Real.Gamma (α + 1) / (Real.Gamma (α + 1) * (a * Real.sinh u) ^ (α + 1))) ≤
                2 / (a * Real.sinh u) ^ α := by
              rw [div_mul_eq_div_div, div_self hGne, one_div, hpow]
              rw [show a * Real.cosh u * ((a * Real.sinh u) ^ α * (a * Real.sinh u))⁻¹ =
                (a * Real.cosh u / (a * Real.sinh u)) / (a * Real.sinh u) ^ α by ring]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              rw [div_le_iff₀ hsu]
              nlinarith
            rw [mul_assoc (α * (a / 2) ^ α)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
          · have hsub : Tendsto (fun u : ℝ => (a * Real.sinh u) ^ α) atTop atTop :=
              (tendsto_rpow_atTop hα).comp (hsinh_atTop.const_mul_atTop ha)
            have hexp0 : Tendsto (fun u : ℝ => Real.exp (-α * u)) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
            simpa using hexp0.mul ((tendsto_const_nhds.div_atTop hsub).const_mul _)
      simpa [W1, mul_add] using h2.add h1
    intro u hu
    have hconst_lim : Tendsto W1 atTop (𝓝 (W1 u)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v hv
        exact hW1_const u v hu hv)
    exact tendsto_nhds_unique hconst_lim hW1_lim
  -- Wronskian 2: `W₂(u) = exp(α u) * h(u)` has derivative `0` on `Ioi 0`, and `→ 1` as `u → ∞`!
  let W2 : ℝ → ℝ := fun u => Real.exp (α * u) * h u
  have hW2_const : ∀ u v : ℝ, 0 < u → 0 < v → W2 u = W2 v := by
    have hW2_d : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt W2 0 u := fun u hu => by
      have hd1 : HasDerivAt (fun v => Real.exp (α * v)) (Real.exp (α * u) * α) u := by
        simpa using ((hasDerivAt_id u).const_mul α).exp
      have hprod := hd1.mul (hh_deriv u hu)
      have hw1 : h' u + α * h u = 0 := by
        have := hW1_zero u hu
        dsimp [W1] at this
        exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (Real.exp_pos _))
      have hval : Real.exp (α * u) * α * h u + Real.exp (α * u) * h' u = 0 := by
        linear_combination Real.exp (α * u) * hw1
      rwa [hval] at hprod
    intro u v hu hv
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx => (hW2_d x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [hasDerivAt_iff_hasFDerivAt.mp (hW2_d x hx) |>.hasFDerivWithinAt.fderivWithin
          (uniqueDiffWithinAt_convex (convex_Ioi 0) (by simp [Set.nonempty_Ioi]) (subset_closure hx))]
        simp)
      hu hv
  -- Compute `lim_{u → ∞} W2 u = 1` via change of variable `v = (a * sinh u) * t` and DCT!
  have hW2_lim : Tendsto W2 atTop (𝓝 1) := by
    -- Write `W2 u = (exp u / (2 * sinh u))^α * (α * ∫₀^∞ e^{-v} v^{α-1} besselG α (v / sinh u) dv)`.
    have hW2_eq : ∀ᶠ u : ℝ in atTop,
        W2 u = (Real.exp u / (2 * Real.sinh u)) ^ α *
          (α * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (α - 1) * besselG α (v / Real.sinh u)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
      have hasu : 0 < a * Real.sinh u := mul_pos ha hsu
      -- Change variable `t ↦ (a * sinh u) * t` inside `L0 (a * sinh u)`.
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun v : ℝ => Real.exp (-v) * v ^ (α - 1) * besselG α (v / Real.sinh u)) 0 hasu
      rw [mul_zero, smul_eq_mul] at hsub
      have hL0_eq : L0 (a * Real.sinh u) =
          (a * Real.sinh u) ^ (-α) *
            ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (α - 1) * besselG α (v / Real.sinh u) := by
        have hcongr : L0 (a * Real.sinh u) =
            (a * Real.sinh u) ^ (-(α - 1)) *
              ∫ t in Set.Ioi (0 : ℝ),
                Real.exp (-(a * Real.sinh u * t)) * (a * Real.sinh u * t) ^ (α - 1) *
                  besselG α (a * Real.sinh u * t / Real.sinh u) := by
          dsimp [L0]
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := ht
          rw [show a * Real.sinh u * t / Real.sinh u = a * t by field_simp,
            Real.mul_rpow (le_of_lt hasu) (le_of_lt ht0), neg_mul]
          have hcancel : (a * Real.sinh u) ^ (-(α - 1)) * (a * Real.sinh u) ^ (α - 1) = 1 := by
            rw [← Real.rpow_add hasu, neg_add_cancel, Real.rpow_zero]
          calc Real.exp (-(a * Real.sinh u * t)) * t ^ (α - 1) * besselG α (a * t)
              = ((a * Real.sinh u) ^ (-(α - 1)) * (a * Real.sinh u) ^ (α - 1)) *
                  (Real.exp (-(a * Real.sinh u * t)) * t ^ (α - 1) * besselG α (a * t)) := by
                rw [hcancel, one_mul]
            _ = _ := by ring
        rw [hcongr, hsub]
        have hpow : (a * Real.sinh u) ^ (-(α - 1)) * (a * Real.sinh u)⁻¹ = (a * Real.sinh u) ^ (-α) := by
          rw [← Real.rpow_neg_one (a * Real.sinh u), ← Real.rpow_add hasu]; congr 1; ring
        rw [← mul_assoc, hpow]
      dsimp [W2, h, Phi]
      rw [hL0_eq]
      have hfactor : Real.exp (α * u) * (a / 2) ^ α * (a * Real.sinh u) ^ (-α) =
          (Real.exp u / (2 * Real.sinh u)) ^ α := by
        rw [show α * u = u * α by ring, Real.exp_mul, Real.rpow_neg (le_of_lt hasu),
          ← div_eq_mul_inv, ← Real.mul_rpow (le_of_lt (Real.exp_pos u)) (by positivity),
          ← Real.div_rpow (by positivity) (le_of_lt hasu)]
        congr 1; field_simp
      calc Real.exp (α * u) * (α * (a / 2) ^ α * ((a * Real.sinh u) ^ (-α) *
              ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (α - 1) * besselG α (v / Real.sinh u)))
          = (Real.exp (α * u) * (a / 2) ^ α * (a * Real.sinh u) ^ (-α)) *
              (α * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (α - 1) * besselG α (v / Real.sinh u)) := by ring
        _ = _ := by rw [hfactor]
    -- Part 1: `(exp u / (2 * sinh u))^α → 1` as `u → ∞`.
    have hfac_lim : Tendsto (fun u : ℝ => (Real.exp u / (2 * Real.sinh u)) ^ α) atTop (𝓝 1) := by
      have hratio : Tendsto (fun u : ℝ => Real.exp u / (2 * Real.sinh u)) atTop (𝓝 1) := by
        have heq : ∀ u : ℝ, Real.exp u / (2 * Real.sinh u) = (1 - Real.exp (-2 * u))⁻¹ := fun u => by
          rw [Real.sinh_eq, show 2 * ((Real.exp u - Real.exp (-u)) / 2) = Real.exp u - Real.exp (-u) by ring]
          have he : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
          have h2u : Real.exp (-2 * u) = Real.exp (-u) / Real.exp u := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [h2u]; field_simp
        simp_rw [heq]
        have h0 : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
        simpa using (tendsto_const_nhds.sub h0).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
      have hcont : ContinuousAt (fun x : ℝ => x ^ α) 1 :=
        continuousAt_id.rpow_const (Or.inl one_ne_zero)
      simpa [Function.comp_def] using hcont.tendsto.comp hratio
    -- Part 2: `α * ∫₀^∞ e^{-v} v^{α-1} besselG α (v / sinh u) dv → 1` via DCT!
    have hint_lim : Tendsto (fun u : ℝ =>
        α * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (α - 1) * besselG α (v / Real.sinh u))
        atTop (𝓝 1) := by
      have hGcont : Continuous (besselG α) :=
        continuous_iff_continuousAt.mpr fun z => (hasDerivAt_besselG (le_of_lt hα) z).continuousAt
      have hdct : Tendsto (fun u : ℝ =>
          ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (α - 1) * besselG α (v / Real.sinh u))
          atTop (𝓝 (∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (α - 1) * (1 / Real.Gamma (α + 1)))) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun v => (1 / Real.Gamma (α + 1)) * (Real.exp (-v) * v ^ (α - 1))) ?_ ?_ ?_ ?_
        · refine Filter.Eventually.of_forall fun u =>
            ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          refine ((continuous_neg.rexp.continuousOn).mul ?_).mul
            (hGcont.comp (continuous_id.div_const _)).continuousOn
          exact continuousOn_id.rpow_const fun v hv => Or.inl (ne_of_gt hv)
        · refine Filter.Eventually.of_forall fun u => ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          have hv0 : 0 < v := hv
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
          calc Real.exp (-v) * v ^ (α - 1) * |besselG α (v / Real.sinh u)|
              ≤ Real.exp (-v) * v ^ (α - 1) * (1 / Real.Gamma (α + 1)) :=
                mul_le_mul_of_nonneg_left (abs_besselG_le_inv_Gamma hα _) (by positivity)
            _ = 1 / Real.Gamma (α + 1) * (Real.exp (-v) * v ^ (α - 1)) := by ring
        · exact (Real.GammaIntegral_convergent hα).const_mul _
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
          have hdiv0 : Tendsto (fun u : ℝ => v / Real.sinh u) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hsinh_atTop
          have hlim_g : Tendsto (fun u : ℝ => besselG α (v / Real.sinh u)) atTop (𝓝 (1 / Real.Gamma (α + 1))) := by
            rw [← besselG_zero α]
            exact hGcont.continuousAt.tendsto.comp hdiv0
          exact tendsto_const_nhds.mul hlim_g
      have hval : α * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * v ^ (α - 1) * (1 / Real.Gamma (α + 1)) = 1 := by
        rw [MeasureTheory.integral_mul_const, ← Real.Gamma_eq_integral hα,
          Real.Gamma_add_one (ne_of_gt hα)]
        have hGne : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
        have hαne : α ≠ 0 := ne_of_gt hα
        field_simp
      have hdct' := hdct.const_mul α
      rwa [hval] at hdct'
    refine (hfac_lim.mul hint_lim).congr' ?_ |>.trans (by simp)
    filter_upwards [hW2_eq] with u hu
    exact hu.symm
  -- Evaluate at `u₀ = arsinh (s / a) > 0`: `W2 u₀ = 1`, hence `h u₀ = exp(-α u₀)`.
  let u₀ : ℝ := Real.arsinh (s / a)
  have hu₀ : 0 < u₀ := by
    have : 0 < s / a := div_pos hs ha
    dsimp [u₀]
    exact Real.sinh_lt_sinh.mp (by rw [Real.sinh_zero, Real.sinh_arsinh]; exact this)
  have hW2_u0 : W2 u₀ = 1 := by
    have hconst_lim : Tendsto W2 atTop (𝓝 (W2 u₀)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v hv
        exact hW2_const u₀ v hu₀ hv)
    exact tendsto_nhds_unique hconst_lim hW2_lim
  have hsinh_u0 : a * Real.sinh u₀ = s := by
    dsimp [u₀]; rw [Real.sinh_arsinh]; field_simp
  have hEq : Real.exp (α * u₀) * Phi s = 1 := by
    simpa [W2, h, hsinh_u0] using hW2_u0
  calc Phi s = Real.exp (-α * u₀) * (Real.exp (α * u₀) * Phi s) := by
        rw [← mul_assoc, ← Real.exp_add, show -α * u₀ + α * u₀ = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (-α * Real.arsinh (s / a)) := by rw [hEq, mul_one]

/-! ## Section 6: Finite Telescoping Sum, Fubini, and `|J_ν(x)| ≤ 1` for all `ν ≥ 0, x ≥ 0` -/

lemma besselJ_sq_le_integral {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    besselJ ν x ^ 2 ≤ ∫ t in (0 : ℝ)..x, (2 * ν / t) * besselJ ν t ^ 2 := by
  -- For any `N ≥ 1`, let `T_N(t) = J_ν(t)² + 2 ∑_{k=1}^N J_{ν+k}(t)²`.
  -- Differentiating on `(0, x]` gives `T_N'(t) = (2ν/t) J_ν(t)² - 2 J_{ν+N}(t) J_{ν+N+1}(t)`.
  have hJ_cont : ∀ μ : ℝ, 0 < μ → ContinuousOn (fun t : ℝ => besselJ μ t) (Set.Icc 0 x) := fun μ hμ => by
    have hGcont : Continuous (besselG μ) :=
      continuous_iff_continuousAt.mpr fun z => (hasDerivAt_besselG (le_of_lt hμ) z).continuousAt
    have hprod : ContinuousOn (fun t : ℝ => (t / 2) ^ μ * besselG μ t) (Set.Icc 0 x) :=
      ((continuousOn_id.div_const 2).rpow_const fun _ _ => Or.inr (le_of_lt hμ)).mul hGcont.continuousOn
    refine hprod.congr fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · dsimp only
      rw [zero_div, Real.zero_rpow (ne_of_gt hμ), zero_mul]
      unfold besselJ
      have h0 : ∀ m : ℕ, (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + μ + 1)) *
          ((0 : ℝ) / 2) ^ (2 * (m : ℝ) + μ) = 0 := fun m => by
        rw [zero_div, Real.zero_rpow (by positivity : 2 * (m : ℝ) + μ ≠ 0), mul_zero]
      simp_rw [h0]
      exact tsum_zero
    · exact besselJ_eq_rpow_mul_besselG ht0
  have hJ_zero : ∀ μ : ℝ, 0 < μ → besselJ μ 0 = 0 := fun μ hμ => by
    unfold besselJ
    have h0 : ∀ m : ℕ, (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + μ + 1)) *
        ((0 : ℝ) / 2) ^ (2 * (m : ℝ) + μ) = 0 := fun m => by
      rw [zero_div, Real.zero_rpow (by positivity : 2 * (m : ℝ) + μ ≠ 0), mul_zero]
    simp_rw [h0]
    exact tsum_zero
  -- Continuity of `(2ν/t) J_ν(t)² = ν * 2^(1-2ν) * t^(2ν-1) * g_ν(t)²` is integrable on `[0, x]`.
  have hmain_int : IntervalIntegrable (fun t : ℝ => (2 * ν / t) * besselJ ν t ^ 2) volume 0 x := by
    have hGcont : Continuous (besselG ν) :=
      continuous_iff_continuousAt.mpr fun z => (hasDerivAt_besselG (le_of_lt hν) z).continuousAt
    have hpow_int : IntervalIntegrable (fun t : ℝ => t ^ (2 * ν - 1)) volume 0 x :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h1 : IntervalIntegrable
        (fun t : ℝ => (2 * ν * (1 / 2) ^ (2 * ν) * besselG ν t ^ 2) * t ^ (2 * ν - 1)) volume 0 x :=
      hpow_int.continuousOn_mul ((continuous_const.mul (hGcont.pow 2)).continuousOn)
    refine h1.congr fun t ht => ?_
    rw [Set.uIoc_of_le (le_of_lt hx)] at ht
    have ht0 : 0 < t := ht.1
    rw [besselJ_eq_rpow_mul_besselG ht0, mul_pow,
      ← Real.rpow_natCast ((t / 2) ^ ν) 2, ← Real.rpow_mul (by linarith),
      show ν * (2 : ℕ) = 2 * ν by push_cast; ring,
      show t / 2 = (1 / 2) * t by ring, Real.mul_rpow (by norm_num) (le_of_lt ht0)]
    have hdiv : t ^ (2 * ν) / t = t ^ (2 * ν - 1) := by
      rw [Real.rpow_sub ht0, Real.rpow_one]
    calc 2 * ν * (1 / 2) ^ (2 * ν) * besselG ν t ^ 2 * t ^ (2 * ν - 1)
        = 2 * ν * (1 / 2) ^ (2 * ν) * besselG ν t ^ 2 * (t ^ (2 * ν) / t) := by rw [hdiv]
      _ = 2 * ν / t * ((1 / 2) ^ (2 * ν) * t ^ (2 * ν) * besselG ν t ^ 2) := by ring
  -- Finite telescoping identity for each `N : ℕ`:
  have hfin : ∀ N : ℕ, besselJ ν x ^ 2 ≤
      (∫ t in (0 : ℝ)..x, (2 * ν / t) * besselJ ν t ^ 2) -
      2 * ∫ t in (0 : ℝ)..x, besselJ (ν + N) t * besselJ (ν + N + 1) t := by
    intro N
    let T : ℝ → ℝ := fun t =>
      besselJ ν t ^ 2 + 2 * ∑ k ∈ Finset.range N, besselJ (ν + (k : ℝ) + 1) t ^ 2
    have hT0 : T 0 = 0 := by
      simp [T, hJ_zero ν hν, fun k : ℕ => hJ_zero (ν + (k : ℝ) + 1) (by positivity)]
    have hT_cont : ContinuousOn T (Set.Icc 0 x) := by
      refine ((hJ_cont ν hν).pow 2).add (continuousOn_const.mul ?_)
      exact continuousOn_finsetSum _ fun k _ => (hJ_cont (ν + (k : ℝ) + 1) (by positivity)).pow 2
    have hT_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) x,
        HasDerivAt T ((2 * ν / t) * besselJ ν t ^ 2 -
          2 * (besselJ (ν + N) t * besselJ (ν + N + 1) t)) t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have h0 : HasDerivAt (fun u => besselJ ν u ^ 2)
          (2 * besselJ ν t * ((ν / t) * besselJ ν t - besselJ (ν + 1) t)) t := by
        have hd := (hasDerivAt_besselJ (le_of_lt hν) ht0).pow 2
        have hval : (2 : ℕ) * besselJ ν t ^ (2 - 1) * (ν / t * besselJ ν t - besselJ (ν + 1) t) =
            2 * besselJ ν t * (ν / t * besselJ ν t - besselJ (ν + 1) t) := by norm_num
        rwa [hval] at hd
      have hk : ∀ k ∈ Finset.range N,
          HasDerivAt (fun u => besselJ (ν + (k : ℝ) + 1) u ^ 2)
            (besselJ (ν + (k : ℝ) + 1) t *
              (besselJ (ν + (k : ℝ)) t - besselJ (ν + ((k + 1 : ℕ) : ℝ) + 1) t)) t := by
        intro k _
        have hd := (hasDerivAt_besselJ_two (μ := ν + (k : ℝ)) (by positivity) ht0).pow 2
        have hval : (2 : ℕ) * besselJ (ν + (k : ℝ) + 1) t ^ (2 - 1) *
            ((besselJ (ν + (k : ℝ)) t - besselJ (ν + (k : ℝ) + 2) t) / 2) =
            besselJ (ν + (k : ℝ) + 1) t *
              (besselJ (ν + (k : ℝ)) t - besselJ (ν + ((k + 1 : ℕ) : ℝ) + 1) t) := by
          rw [show ν + ((k + 1 : ℕ) : ℝ) + 1 = ν + (k : ℝ) + 2 by push_cast; ring]
          norm_num; ring
        rwa [hval] at hd
      have hsum_d := HasDerivAt.fun_sum hk
      have hfull := h0.add (hsum_d.const_mul 2)
      -- Telescope `∑ k ∈ range N, J_{ν+k+1}(J_{ν+k} - J_{ν+k+2}) = J_ν J_{ν+1} - J_{ν+N} J_{ν+N+1}`!
      have htele : ∑ k ∈ Finset.range N,
          besselJ (ν + (k : ℝ) + 1) t *
            (besselJ (ν + (k : ℝ)) t - besselJ (ν + ((k + 1 : ℕ) : ℝ) + 1) t) =
          besselJ ν t * besselJ (ν + 1) t - besselJ (ν + N) t * besselJ (ν + N + 1) t := by
        let a_seq : ℕ → ℝ := fun k => besselJ (ν + (k : ℝ)) t * besselJ (ν + (k : ℝ) + 1) t
        have hstep : ∀ k : ℕ,
            besselJ (ν + (k : ℝ) + 1) t *
              (besselJ (ν + (k : ℝ)) t - besselJ (ν + ((k + 1 : ℕ) : ℝ) + 1) t) =
            a_seq k - a_seq (k + 1) := fun k => by
          dsimp [a_seq]
          rw [show ν + ((k + 1 : ℕ) : ℝ) = ν + (k : ℝ) + 1 by push_cast; ring]
          ring
        simp_rw [hstep]
        rw [Finset.sum_range_sub']
        simp [a_seq]
      have hval : 2 * besselJ ν t * (ν / t * besselJ ν t - besselJ (ν + 1) t) +
          2 * ∑ k ∈ Finset.range N,
            besselJ (ν + (k : ℝ) + 1) t *
              (besselJ (ν + (k : ℝ)) t - besselJ (ν + ((k + 1 : ℕ) : ℝ) + 1) t) =
          2 * ν / t * besselJ ν t ^ 2 - 2 * (besselJ (ν + N) t * besselJ (ν + N + 1) t) := by
        rw [htele]; ring
      rwa [hval] at hfull
    have hrem_int : IntervalIntegrable
        (fun t : ℝ => besselJ (ν + N) t * besselJ (ν + N + 1) t) volume 0 x :=
      ((hJ_cont (ν + N) (by positivity)).mul
        (hJ_cont (ν + N + 1) (by positivity))).intervalIntegrable_of_Icc (le_of_lt hx)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hx)
      hT_cont hT_deriv (hmain_int.sub (hrem_int.const_mul 2))
    rw [hT0, sub_zero, intervalIntegral.integral_sub hmain_int (hrem_int.const_mul 2),
      intervalIntegral.integral_const_mul] at hftc
    have hsum_nn : 0 ≤ 2 * ∑ k ∈ Finset.range N, besselJ (ν + (k : ℝ) + 1) x ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hle : besselJ ν x ^ 2 ≤ T x := by dsimp [T]; linarith
    linarith
  -- Show the remainder `∫₀^x J_{ν+N}(t) J_{ν+N+1}(t) dt → 0` as `N → ∞`.
  have hrem_lim : Tendsto
      (fun N : ℕ => 2 * ∫ t in (0 : ℝ)..x, besselJ (ν + N) t * besselJ (ν + N + 1) t)
      atTop (𝓝 0) := by
    have hJ_ub : ∀ (N : ℕ) (t : ℝ), t ∈ Set.Icc 0 x →
        |besselJ (ν + N) t| ≤ (x / 2) ^ ν * ((x / 2) ^ N / (N.factorial : ℝ)) / Real.Gamma (ν + 1) := by
      intro N t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [hJ_zero (ν + N) (by positivity), abs_zero]
        have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
        positivity
      · rw [besselJ_eq_rpow_mul_besselG ht0, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
        have h1 := abs_besselG_le_inv_Gamma (show 0 < ν + N by positivity) t
        have h2 := gamma_add_nat_ge (le_of_lt hν) N
        rw [show (N : ℝ) + ν + 1 = ν + N + 1 by ring] at h2
        have hpow : (t / 2) ^ (ν + N) ≤ (x / 2) ^ ν * (x / 2) ^ N := by
          rw [Real.rpow_add (by linarith), Real.rpow_natCast]
          exact mul_le_mul (Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) (le_of_lt hν))
            (pow_le_pow_left₀ (by linarith) (by linarith [ht.2]) N) (by positivity) (by positivity)
        have hGpos := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
        have hGdiv : 1 / Real.Gamma (ν + N + 1) ≤ 1 / ((N.factorial : ℝ) * Real.Gamma (ν + 1)) :=
          one_div_le_one_div_of_le (by positivity) h2
        calc (t / 2) ^ (ν + N) * |besselG (ν + N) t|
            ≤ ((x / 2) ^ ν * (x / 2) ^ N) * (1 / ((N.factorial : ℝ) * Real.Gamma (ν + 1))) :=
              mul_le_mul hpow (h1.trans hGdiv) (abs_nonneg _) (by positivity)
          _ = (x / 2) ^ ν * ((x / 2) ^ N / (N.factorial : ℝ)) / Real.Gamma (ν + 1) := by ring
    let C : ℝ := 2 * x * ((x / 2) ^ ν / Real.Gamma (ν + 1)) ^ 2
    refine squeeze_zero_norm (a := fun N =>
        C * ((x / 2) ^ N / (N.factorial : ℝ)) * ((x / 2) ^ (N + 1) / ((N + 1).factorial : ℝ))) ?_ ?_
    · intro N
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hbd : |∫ t in (0 : ℝ)..x, besselJ (ν + N) t * besselJ (ν + N + 1) t| ≤
          ((x / 2) ^ ν * ((x / 2) ^ N / (N.factorial : ℝ)) / Real.Gamma (ν + 1)) *
          ((x / 2) ^ ν * ((x / 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) / Real.Gamma (ν + 1)) * x := by
        have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) x,
            ‖besselJ (ν + N) t * besselJ (ν + N + 1) t‖ ≤
              ((x / 2) ^ ν * ((x / 2) ^ N / (N.factorial : ℝ)) / Real.Gamma (ν + 1)) *
              ((x / 2) ^ ν * ((x / 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) / Real.Gamma (ν + 1)) := by
          intro t ht
          rw [Set.uIoc_of_le (le_of_lt hx)] at ht
          have htI : t ∈ Set.Icc 0 x := ⟨le_of_lt ht.1, ht.2⟩
          rw [Real.norm_eq_abs, abs_mul]
          have h1 := hJ_ub N t htI
          have h2 := hJ_ub (N + 1) t htI
          rw [show ν + ((N + 1 : ℕ) : ℝ) = ν + N + 1 by push_cast; ring] at h2
          exact mul_le_mul h1 h2 (abs_nonneg _) (by
            have := Real.Gamma_pos_of_pos (show 0 < ν + 1 by linarith); positivity)
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hx] at hle
        exact hle
      calc 2 * |∫ t in (0 : ℝ)..x, besselJ (ν + N) t * besselJ (ν + N + 1) t|
          ≤ 2 * (((x / 2) ^ ν * ((x / 2) ^ N / (N.factorial : ℝ)) / Real.Gamma (ν + 1)) *
            ((x / 2) ^ ν * ((x / 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) / Real.Gamma (ν + 1)) * x) :=
            mul_le_mul_of_nonneg_left hbd (by norm_num)
        _ = C * ((x / 2) ^ N / (N.factorial : ℝ)) * ((x / 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
            dsimp [C]; ring
    · have h0 : Tendsto (fun N : ℕ => (x / 2) ^ N / (N.factorial : ℝ)) atTop (𝓝 0) :=
        (Real.summable_pow_div_factorial (x / 2)).tendsto_atTop_zero
      have h1 : Tendsto (fun N : ℕ => (x / 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) atTop (𝓝 0) :=
        h0.comp (tendsto_add_atTop_nat 1)
      simpa using (h0.const_mul C).mul h1
  have hlim_rhs : Tendsto
      (fun N : ℕ => (∫ t in (0 : ℝ)..x, (2 * ν / t) * besselJ ν t ^ 2) -
        2 * ∫ t in (0 : ℝ)..x, besselJ (ν + N) t * besselJ (ν + N + 1) t)
      atTop (𝓝 (∫ t in (0 : ℝ)..x, (2 * ν / t) * besselJ ν t ^ 2)) := by
    simpa using tendsto_const_nhds.sub hrem_lim
  exact ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall hfin)

/-- Main theorem (MathOverflow 468032): `|J_ν(x)| ≤ 1` for all real `ν ≥ 0` and `x ≥ 0`. -/
theorem abs_besselJ_le_one (ν x : ℝ) (hν : 0 ≤ ν) (hx : 0 ≤ x) :
    |besselJ ν x| ≤ 1 := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · exact abs_besselJ_zero_le_one hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have h0 : besselJ ν 0 = 0 := by
      unfold besselJ
      have hz : ∀ m : ℕ, (-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1)) *
          ((0 : ℝ) / 2) ^ (2 * (m : ℝ) + ν) = 0 := fun m => by
        rw [zero_div, Real.zero_rpow (by positivity : 2 * (m : ℝ) + ν ≠ 0), mul_zero]
      simp_rw [hz]
      exact tsum_zero
    rw [h0, abs_zero]; exact zero_le_one
  -- For `ν > 0` and `x > 0`, show `exp(-s * x) * J_ν(x)² ≤ 1` for every `s > 0`, then let `s → 0⁺`.
  have hsq_le : ∀ s : ℝ, 0 < s → Real.exp (-s * x) * besselJ ν x ^ 2 ≤ 1 := by
    intro s hs
    have hstep1 : Real.exp (-s * x) * besselJ ν x ^ 2 ≤
        ∫ t in (0 : ℝ)..x, Real.exp (-s * t) * ((2 * ν / t) * besselJ ν t ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (besselJ_sq_le_integral hν_pos hx_pos)
        (le_of_lt (Real.exp_pos (-s * x)))
      rw [← intervalIntegral.integral_const_mul] at h1
      refine h1.trans ?_
      -- Monotonicity on `(0, x]`: `exp(-s * x) ≤ exp(-s * t)` and `(2ν/t) J_ν(t)² ≥ 0`.
      have hint_main : IntervalIntegrable (fun t : ℝ => (2 * ν / t) * besselJ ν t ^ 2) volume 0 x := by
        have hGcont : Continuous (besselG ν) :=
          continuous_iff_continuousAt.mpr fun z => (hasDerivAt_besselG (le_of_lt hν_pos) z).continuousAt
        have h1' : IntervalIntegrable
            (fun t : ℝ => (2 * ν * (1 / 2) ^ (2 * ν) * besselG ν t ^ 2) * t ^ (2 * ν - 1)) volume 0 x :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)).continuousOn_mul
            ((continuous_const.mul (hGcont.pow 2)).continuousOn)
        refine h1'.congr fun t ht => ?_
        rw [Set.uIoc_of_le (le_of_lt hx_pos)] at ht
        rw [besselJ_eq_rpow_mul_besselG ht.1, mul_pow,
          ← Real.rpow_natCast ((t / 2) ^ ν) 2, ← Real.rpow_mul (by linarith [ht.1]),
          show ν * (2 : ℕ) = 2 * ν by push_cast; ring,
          show t / 2 = (1 / 2) * t by ring, Real.mul_rpow (by norm_num) (le_of_lt ht.1)]
        have hdiv : t ^ (2 * ν) / t = t ^ (2 * ν - 1) := by
          rw [Real.rpow_sub ht.1, Real.rpow_one]
        calc 2 * ν * (1 / 2) ^ (2 * ν) * besselG ν t ^ 2 * t ^ (2 * ν - 1)
            = 2 * ν * (1 / 2) ^ (2 * ν) * besselG ν t ^ 2 * (t ^ (2 * ν) / t) := by rw [hdiv]
          _ = 2 * ν / t * ((1 / 2) ^ (2 * ν) * t ^ (2 * ν) * besselG ν t ^ 2) := by ring
      have hint_exp : IntervalIntegrable
          (fun t : ℝ => Real.exp (-s * t) * ((2 * ν / t) * besselJ ν t ^ 2)) volume 0 x :=
        hint_main.continuousOn_mul ((continuous_const.mul continuous_id).rexp.continuousOn)
      refine intervalIntegral.integral_mono_on (le_of_lt hx_pos)
        (hint_main.const_mul _) hint_exp fun t ht => ?_
      have hexp : Real.exp (-s * x) ≤ Real.exp (-s * t) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      have hnn : 0 ≤ (2 * ν / t) * besselJ ν t ^ 2 := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp
        · positivity
      exact mul_le_mul_of_nonneg_right hexp hnn
    have hint_Ioi : IntegrableOn
        (fun t : ℝ => Real.exp (-s * t) * ((2 * ν / t) * besselJ ν t ^ 2)) (Set.Ioi 0) := by
      have hdom := (integrableOn_exp_neg_mul_rpow hs (show 0 < 2 * ν by linarith)).const_mul
        (2 * ν * (1 / 2) ^ (2 * ν) * (1 / Real.Gamma (ν + 1)) ^ 2)
      refine hdom.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        have hGcont : Continuous (besselG ν) :=
          continuous_iff_continuousAt.mpr fun z => (hasDerivAt_besselG (le_of_lt hν_pos) z).continuousAt
        have hJcont : ContinuousOn (besselJ ν) (Set.Ioi 0) := by
          refine (((continuousOn_id.div_const 2).rpow_const fun t ht =>
              Or.inl (by have : 0 < t := ht; simp only [id_eq]; linarith)).mul
            hGcont.continuousOn).congr fun t ht => besselJ_eq_rpow_mul_besselG ht
        exact ((continuous_const.mul continuous_id).rexp.continuousOn).mul
          ((continuousOn_const.div continuousOn_id fun t ht => ne_of_gt ht).mul (hJcont.pow 2))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [besselJ_eq_rpow_mul_besselG ht0, mul_pow,
          ← Real.rpow_natCast ((t / 2) ^ ν) 2, ← Real.rpow_mul (by linarith),
          show ν * (2 : ℕ) = 2 * ν by push_cast; ring,
          show t / 2 = (1 / 2) * t by ring, Real.mul_rpow (by norm_num) (le_of_lt ht0)]
        have hdiv : t ^ (2 * ν) / t = t ^ (2 * ν - 1) := by
          rw [Real.rpow_sub ht0, Real.rpow_one]
        have hg2 : besselG ν t ^ 2 ≤ (1 / Real.Gamma (ν + 1)) ^ 2 := by
          have := abs_besselG_le_inv_Gamma hν_pos t
          nlinarith [sq_abs (besselG ν t), abs_nonneg (besselG ν t)]
        calc Real.exp (-s * t) * (2 * ν / t * ((1 / 2) ^ (2 * ν) * t ^ (2 * ν) * besselG ν t ^ 2))
            = 2 * ν * (1 / 2) ^ (2 * ν) * besselG ν t ^ 2 * (Real.exp (-s * t) * t ^ (2 * ν - 1)) := by
              rw [← hdiv]; ring
          _ ≤ 2 * ν * (1 / 2) ^ (2 * ν) * (1 / Real.Gamma (ν + 1)) ^ 2 *
                (Real.exp (-s * t) * t ^ (2 * ν - 1)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hg2 (by positivity)) (by positivity)
    have hstep2 : ∫ t in (0 : ℝ)..x, Real.exp (-s * t) * ((2 * ν / t) * besselJ ν t ^ 2) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * ((2 * ν / t) * besselJ ν t ^ 2) := by
      rw [intervalIntegral.integral_of_le (le_of_lt hx_pos)]
      exact MeasureTheory.setIntegral_mono_set hint_Ioi
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; have : 0 < t := ht; positivity)
        (Filter.Eventually.of_forall fun t ht => ht.1)
    -- Apply Neumann's integral + Fubini + Laplace transform!
    have hstep3 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * ((2 * ν / t) * besselJ ν t ^ 2) =
        (2 / π) * ∫ θ in Set.Ioo (0 : ℝ) (π / 2), Real.exp (-2 * ν * Real.arsinh (s / (2 * Real.cos θ))) := by
      have hcongr_t : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * ((2 * ν / t) * besselJ ν t ^ 2) =
          (2 / π) * ∫ t in Set.Ioi (0 : ℝ),
            ∫ θ in Set.Ioo (0 : ℝ) (π / 2),
              Real.exp (-s * t) * (2 * ν / t) * besselJ (2 * ν) (2 * t * Real.cos θ) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [besselJ_sq_eq_neumann hν_pos ht, intervalIntegral.integral_of_le (by positivity),
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have h1 : Real.exp (-s * t) * (2 * ν / t * (2 / π *
            ∫ θ in Set.Ioo (0 : ℝ) (π / 2), besselJ (2 * ν) (2 * t * Real.cos θ))) =
            2 / π * (Real.exp (-s * t) * (2 * ν / t) *
            ∫ θ in Set.Ioo (0 : ℝ) (π / 2), besselJ (2 * ν) (2 * t * Real.cos θ)) := by ring
        rw [h1, ← MeasureTheory.integral_const_mul]
      rw [hcongr_t]
      congr 1
      -- Fubini on `Ioi 0 × Ioo 0 (π/2)`!
      let F2 : ℝ × ℝ → ℝ := fun p =>
        Real.exp (-s * p.1) * (2 * ν / p.1) * besselJ (2 * ν) (2 * p.1 * Real.cos p.2)
      have hF2_int : Integrable F2 ((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (0 : ℝ) (π / 2)))) := by
        have hGcont : Continuous (besselG (2 * ν)) :=
          continuous_iff_continuousAt.mpr fun z =>
            (hasDerivAt_besselG (by linarith) z).continuousAt
        have hdom_t : IntegrableOn (fun t : ℝ =>
            (2 * ν / Real.Gamma (2 * ν + 1)) * (Real.exp (-s * t) * t ^ (2 * ν - 1))) (Set.Ioi 0) :=
          (integrableOn_exp_neg_mul_rpow hs (by linarith)).const_mul _
        have hdom_θ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 (π / 2)) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne)
        have hdom_prod := hdom_t.mul_prod hdom_θ
        refine hdom_prod.mono' ?_ ?_
        · have hset_meas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (π / 2)) :=
            measurableSet_Ioi.prod measurableSet_Ioo
          rw [MeasureTheory.Measure.prod_restrict]
          refine ContinuousOn.aestronglyMeasurable ?_ hset_meas
          have hJ2 : ContinuousOn (fun p : ℝ × ℝ => besselJ (2 * ν) (2 * p.1 * Real.cos p.2))
              (Set.Ioi 0 ×ˢ Set.Ioo 0 (π / 2)) := by
            have hbase : ContinuousOn (fun p : ℝ × ℝ => (p.1 * Real.cos p.2) ^ (2 * ν))
                (Set.Ioi 0 ×ˢ Set.Ioo 0 (π / 2)) := by
              refine (continuousOn_fst.mul (Real.continuous_cos.comp continuous_snd).continuousOn).rpow_const
                (p := 2 * ν) fun p hp => Or.inl ?_
              have h1 : 0 < p.1 := hp.1
              have h2 : 0 < Real.cos p.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
              dsimp only [Function.comp_def]
              exact ne_of_gt (mul_pos h1 h2)
            have hG2 : ContinuousOn (fun p : ℝ × ℝ => besselG (2 * ν) (2 * p.1 * Real.cos p.2))
                (Set.Ioi 0 ×ˢ Set.Ioo 0 (π / 2)) :=
              (hGcont.comp ((continuous_const.mul continuous_fst).mul
                (Real.continuous_cos.comp continuous_snd))).continuousOn
            refine (hbase.mul hG2).congr fun p hp => ?_
            have h1 : 0 < p.1 := hp.1
            have h2 : 0 < Real.cos p.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
            rw [besselJ_eq_rpow_mul_besselG (by positivity : 0 < 2 * p.1 * Real.cos p.2),
              show 2 * p.1 * Real.cos p.2 / 2 = p.1 * Real.cos p.2 by ring]
            rfl
          exact (((continuous_const.mul continuous_fst).rexp.continuousOn).mul
            (continuousOn_const.div continuousOn_fst fun p hp => ne_of_gt hp.1)).mul hJ2
        · rw [MeasureTheory.Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
          have ht0 : 0 < p.1 := hp.1
          have hc0 : 0 < Real.cos p.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.2.1, Real.pi_pos], hp.2.2⟩
          dsimp [F2]
          rw [besselJ_eq_rpow_mul_besselG (by positivity : 0 < 2 * p.1 * Real.cos p.2),
            show 2 * p.1 * Real.cos p.2 / 2 = p.1 * Real.cos p.2 by ring,
            Real.mul_rpow (le_of_lt ht0) (le_of_lt hc0),
            abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 2 * ν / p.1),
            abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos (Real.rpow_pos_of_pos hc0 _)]
          have hc_le : Real.cos p.2 ^ (2 * ν) ≤ 1 :=
            Real.rpow_le_one (le_of_lt hc0) (Real.cos_le_one p.2) (by positivity)
          have hg_le := abs_besselG_le_inv_Gamma (show 0 < 2 * ν by linarith) (2 * p.1 * Real.cos p.2)
          have hdiv : p.1 ^ (2 * ν) / p.1 = p.1 ^ (2 * ν - 1) := by
            rw [Real.rpow_sub ht0, Real.rpow_one]
          have hprod_le : Real.cos p.2 ^ (2 * ν) * |besselG (2 * ν) (2 * p.1 * Real.cos p.2)| ≤
              1 / Real.Gamma (2 * ν + 1) := by
            simpa using mul_le_mul hc_le hg_le (abs_nonneg _) zero_le_one
          calc Real.exp (-s * p.1) * (2 * ν / p.1) *
                (p.1 ^ (2 * ν) * Real.cos p.2 ^ (2 * ν) * |besselG (2 * ν) (2 * p.1 * Real.cos p.2)|)
              = (Real.exp (-s * p.1) * (2 * ν * p.1 ^ (2 * ν - 1))) *
                  (Real.cos p.2 ^ (2 * ν) * |besselG (2 * ν) (2 * p.1 * Real.cos p.2)|) := by
                rw [← hdiv]; ring
            _ ≤ (Real.exp (-s * p.1) * (2 * ν * p.1 ^ (2 * ν - 1))) * (1 / Real.Gamma (2 * ν + 1)) :=
                mul_le_mul_of_nonneg_left hprod_le (by positivity)
            _ = 2 * ν / Real.Gamma (2 * ν + 1) * (Real.exp (-s * p.1) * p.1 ^ (2 * ν - 1)) * 1 := by ring
      rw [MeasureTheory.integral_integral_swap hF2_int]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hlap := laplace_besselJ_div_t (α := 2 * ν) (a := 2 * Real.cos θ) (s := s)
        (by linarith) (by positivity) hs
      have hneg : -(2 * ν) * Real.arsinh (s / (2 * Real.cos θ)) =
          -2 * ν * Real.arsinh (s / (2 * Real.cos θ)) := by ring
      rw [hneg] at hlap
      convert hlap using 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [show 2 * t * Real.cos θ = 2 * Real.cos θ * t by ring]
    have hstep4 : (2 / π) * ∫ θ in Set.Ioo (0 : ℝ) (π / 2),
        Real.exp (-2 * ν * Real.arsinh (s / (2 * Real.cos θ))) ≤ 1 := by
      have hint_le : ∫ θ in Set.Ioo (0 : ℝ) (π / 2),
          Real.exp (-2 * ν * Real.arsinh (s / (2 * Real.cos θ))) ≤
          ∫ _ in Set.Ioo (0 : ℝ) (π / 2), (1 : ℝ) := by
        refine MeasureTheory.setIntegral_mono_on ?_
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun θ hθ => ?_
        · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono' ?_ ?_
          · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
            refine ((continuousOn_const.mul ?_)).rexp
            exact Real.continuous_arsinh.continuousOn.comp
              (continuousOn_const.div (continuousOn_const.mul Real.continuous_cos.continuousOn)
                fun θ hθ => ne_of_gt (mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)))
              (Set.mapsTo_univ _ _)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
            have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
            have hars : 0 ≤ Real.arsinh (s / (2 * Real.cos θ)) :=
              le_of_lt (Real.sinh_lt_sinh.mp (by rw [Real.sinh_zero, Real.sinh_arsinh]; positivity))
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (by nlinarith)
        · have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
          have hars : 0 ≤ Real.arsinh (s / (2 * Real.cos θ)) :=
            le_of_lt (Real.sinh_lt_sinh.mp (by rw [Real.sinh_zero, Real.sinh_arsinh]; positivity))
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 : ∫ _ in Set.Ioo (0 : ℝ) (π / 2), (1 : ℝ) = π / 2 := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
          MeasureTheory.Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]
      rw [h1] at hint_le
      calc (2 / π) * ∫ θ in Set.Ioo (0 : ℝ) (π / 2),
            Real.exp (-2 * ν * Real.arsinh (s / (2 * Real.cos θ)))
          ≤ (2 / π) * (π / 2) := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 1 := by field_simp
    linarith
  -- Let `s → 0⁺`: `exp(-s * x) * J_ν(x)² → J_ν(x)²`, hence `J_ν(x)² ≤ 1` and `|J_ν(x)| ≤ 1`.
  have hsq : besselJ ν x ^ 2 ≤ 1 := by
    have hlim : Tendsto (fun n : ℕ => Real.exp (-(1 / ((n : ℝ) + 1)) * x) * besselJ ν x ^ 2)
        atTop (𝓝 (besselJ ν x ^ 2)) := by
      have h0 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * x) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.neg).mul_const x
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp h0).mul_const (besselJ ν x ^ 2)
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
      hsq_le (1 / ((n : ℝ) + 1)) (by positivity))
  nlinarith [sq_abs (besselJ ν x), abs_nonneg (besselJ ν x)]

end OMABessel468032

theorem OMA.solution : type_of% @OMA.S_mo_468032.main :=
  OMABessel468032.abs_besselJ_le_one

