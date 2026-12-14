import OMAStatements.S_mo_277085
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
Disproof of `mo-277085` (Flat Riemannian metrics adapted to quadratic vector fields with center).

Counterexample: the Lotka–Volterra quadratic center shifted to the origin,
  `P₀(x, y) = (x + 1/4)(2x + 3y)`,
  `Q₀(x, y) = -(y + 1/2)(2x + y)`,
with exact polynomial first integral
  `H₀(x, y) = (x + 1/4)(y + 1/2)²(1/4 - x - y)`
on the open triangle `Δ = {x + 1/4 > 0, y + 1/2 > 0, 1/4 - x - y > 0}`.

Proof outline:
1. Sum-of-squares identity `4 (y P₀ - x Q₀) = u(v - 2w)² + v(u - w)² + w(2u - v)²` shows
   `Δ \ {0}` and the two boundary points `p₁ = (-1/4, 0)` and `p₂ = (0, -1/2)` lie in
   `U = ℝ² \ C`.
2. Along every ray from `0`, `t ↦ H₀(t cos θ, t sin θ)` is strictly decreasing from `1/64`
   to `0`, giving explicit polar closed orbits `γ_h` (`0 < h < 1/64`) passing through both
   `q₁(h) → p₁` and `q₂(h) → p₂`, and verifying `HasCenterAtOrigin P₀ Q₀`.
3. If `g` is a smooth flat (`K_g = 0`) Riemannian metric on `U` making every closed orbit in `U`
   an unparametrized geodesic, then for the `g`-orthonormal frame `(T, N)` with `T = X₀ / |X₀|_g`:
   - the geodesic equation yields `∇_T T = 0` and hence `∇_T N = 0`, `∇_N T = κ N`, `∇_N N = -κ T`,
     `[T, N] = -κ N` on `Δ \ {0}`;
   - the 2D curvature identity yields `-(T · κ + κ²) = K_g = 0`;
   - integrating `d/dt (κ ∘ γ_h) = -|X₀|_g κ² ≤ 0` over one period forces `κ ≡ 0`, hence
     `[T, N] = 0` on `Δ \ {0}`;
   - since `T · H₀ = 0`, we get `T · (N · H₀) = [T, N] · H₀ = 0`, so `N · H₀` is constant on
     every closed orbit `γ_h`, whence `(N · H₀)(q₁(h)) = (N · H₀)(q₂(h))`;
   - letting `h → 0⁺` by continuity of `N · H₀` at `p₁, p₂ ∈ U` yields
     `-(1/8) √(g₁₁(p₁) / det g(p₁)) = (N · H₀)(p₁) = (N · H₀)(p₂) = 0`, contradiction.
-/

namespace OMA.Disproof_mo_277085

noncomputable section

open OMA.S_mo_277085
open Set Filter Topology MeasureTheory

/-! ### Section 1: The Lotka–Volterra quadratic center `(P₀, Q₀)` and first integral `H₀` -/

def P₀ (p : Fin 2 → ℝ) : ℝ := (p 0 + 1 / 4) * (2 * p 0 + 3 * p 1)
def Q₀ (p : Fin 2 → ℝ) : ℝ := -(p 1 + 1 / 2) * (2 * p 0 + p 1)
def X₀ (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![P₀ p, Q₀ p]
def H₀ (p : Fin 2 → ℝ) : ℝ := (p 0 + 1 / 4) * (p 1 + 1 / 2) ^ 2 * (1 / 4 - p 0 - p 1)
def F₀ (p : Fin 2 → ℝ) : ℝ := p 1 * P₀ p - p 0 * Q₀ p

def H₀x (p : Fin 2 → ℝ) : ℝ := (p 1 + 1 / 2) ^ 2 * (-(2 * p 0 + p 1))
def H₀y (p : Fin 2 → ℝ) : ℝ := (p 0 + 1 / 4) * (p 1 + 1 / 2) * (-(2 * p 0 + 3 * p 1))

def Δ : Set (Fin 2 → ℝ) :=
  {p | 0 < p 0 + 1 / 4 ∧ 0 < p 1 + 1 / 2 ∧ 0 < 1 / 4 - p 0 - p 1}

def Δ₀ : Set (Fin 2 → ℝ) := Δ \ {(0 : Fin 2 → ℝ)}

def U₀ : Set (Fin 2 → ℝ) := domainComplement P₀ Q₀

def p₁ : Fin 2 → ℝ := ![-1 / 4, 0]
def p₂ : Fin 2 → ℝ := ![0, -1 / 2]

lemma P₀_deg2 : IsDegreeTwoZeroAtOrigin P₀ := by
  refine ⟨1 / 2, 3 / 4, 2, 3, 0, Or.inl (by norm_num), fun p => ?_⟩
  simp only [P₀]; ring

lemma Q₀_deg2 : IsDegreeTwoZeroAtOrigin Q₀ := by
  refine ⟨-1, -1 / 2, 0, -2, -1, Or.inr (Or.inl (by norm_num)), fun p => ?_⟩
  simp only [Q₀]; ring

lemma F₀_sos (p : Fin 2 → ℝ) :
    4 * F₀ p =
      (p 0 + 1 / 4) * ((p 1 + 1 / 2) - 2 * (1 / 4 - p 0 - p 1)) ^ 2 +
      (p 1 + 1 / 2) * ((p 0 + 1 / 4) - (1 / 4 - p 0 - p 1)) ^ 2 +
      (1 / 4 - p 0 - p 1) * (2 * (p 0 + 1 / 4) - (p 1 + 1 / 2)) ^ 2 := by
  simp only [F₀, P₀, Q₀]; ring

lemma F₀_pos_of_mem_Δ₀ {p : Fin 2 → ℝ} (hp : p ∈ Δ₀) : 0 < F₀ p := by
  rcases hp with ⟨⟨hu, hv, hw⟩, hne⟩
  have hs := F₀_sos p
  have h1 : 0 ≤ (p 0 + 1 / 4) * ((p 1 + 1 / 2) - 2 * (1 / 4 - p 0 - p 1)) ^ 2 := by positivity
  have h2 : 0 ≤ (p 1 + 1 / 2) * ((p 0 + 1 / 4) - (1 / 4 - p 0 - p 1)) ^ 2 := by positivity
  have h3 : 0 ≤ (1 / 4 - p 0 - p 1) * (2 * (p 0 + 1 / 4) - (p 1 + 1 / 2)) ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have hsum : 4 * F₀ p = 0 := by linarith
  have hz1 : (p 0 + 1 / 4) * ((p 1 + 1 / 2) - 2 * (1 / 4 - p 0 - p 1)) ^ 2 = 0 := by linarith
  have hz2 : (p 1 + 1 / 2) * ((p 0 + 1 / 4) - (1 / 4 - p 0 - p 1)) ^ 2 = 0 := by linarith
  have hz3 : (1 / 4 - p 0 - p 1) * (2 * (p 0 + 1 / 4) - (p 1 + 1 / 2)) ^ 2 = 0 := by linarith
  have e1 : (p 1 + 1 / 2) - 2 * (1 / 4 - p 0 - p 1) = 0 := by
    rcases mul_eq_zero.mp hz1 with h | h
    · linarith
    · exact sq_eq_zero_iff.mp h
  have e2 : (p 0 + 1 / 4) - (1 / 4 - p 0 - p 1) = 0 := by
    rcases mul_eq_zero.mp hz2 with h | h
    · linarith
    · exact sq_eq_zero_iff.mp h
  apply hne
  ext i
  fin_cases i <;> simp <;> linarith

lemma Δ₀_subset_U₀ : Δ₀ ⊆ U₀ := fun _ hp => (F₀_pos_of_mem_Δ₀ hp).ne'

lemma X₀_ne_zero_of_mem_U₀ {p : Fin 2 → ℝ} (hp : p ∈ U₀) : X₀ p ≠ 0 := by
  intro h
  have h0 : P₀ p = 0 := by simpa [X₀] using congrFun h 0
  have h1 : Q₀ p = 0 := by simpa [X₀] using congrFun h 1
  apply hp
  change p 1 * P₀ p - p 0 * Q₀ p = 0
  rw [h0, h1]; ring

lemma p₁_mem_U₀ : p₁ ∈ U₀ := by
  change p₁ 1 * P₀ p₁ - p₁ 0 * Q₀ p₁ ≠ 0
  simp [p₁, P₀, Q₀]

lemma p₂_mem_U₀ : p₂ ∈ U₀ := by
  change p₂ 1 * P₀ p₂ - p₂ 0 * Q₀ p₂ ≠ 0
  simp [p₂, P₀, Q₀]

lemma isOpen_Δ : IsOpen Δ := by
  have h1 : IsOpen {p : Fin 2 → ℝ | 0 < p 0 + 1 / 4} :=
    isOpen_lt continuous_const ((continuous_apply 0).add continuous_const)
  have h2 : IsOpen {p : Fin 2 → ℝ | 0 < p 1 + 1 / 2} :=
    isOpen_lt continuous_const ((continuous_apply 1).add continuous_const)
  have h3 : IsOpen {p : Fin 2 → ℝ | 0 < 1 / 4 - p 0 - p 1} :=
    isOpen_lt continuous_const
      ((continuous_const.sub (continuous_apply 0)).sub (continuous_apply 1))
  exact h1.inter (h2.inter h3)

lemma isOpen_Δ₀ : IsOpen Δ₀ := isOpen_Δ.sdiff isClosed_singleton

lemma isOpen_U₀ : IsOpen U₀ := by
  have hF : Continuous F₀ := by
    unfold F₀ P₀ Q₀; fun_prop
  exact isOpen_ne_fun hF continuous_const

lemma H₀_bounds {p : Fin 2 → ℝ} (hp : p ∈ Δ₀) : 0 < H₀ p ∧ H₀ p < 1 / 64 := by
  rcases hp with ⟨⟨hu, hv, hw⟩, hne⟩
  set u := p 0 + 1 / 4
  set v := p 1 + 1 / 2
  set w := 1 / 4 - p 0 - p 1
  have huvw : u + v + w = 1 := by simp only [u, v, w]; ring
  have hpos : 0 < H₀ p := by
    change 0 < u * v ^ 2 * w; positivity
  have hlt : H₀ p < 1 / 64 := by
    change u * v ^ 2 * w < 1 / 64
    have h4uw : 4 * u * w ≤ (1 - v) ^ 2 := by
      have : 0 ≤ (u - w) ^ 2 := sq_nonneg _
      nlinarith
    have h4v : 4 * v * (1 - v) ≤ 1 := by
      have : 0 ≤ (2 * v - 1) ^ 2 := sq_nonneg _
      nlinarith
    have h16v : 16 * v ^ 2 * (1 - v) ^ 2 ≤ 1 := by
      have hnn : 0 ≤ 4 * v * (1 - v) := by nlinarith
      nlinarith
    have h64 : 64 * (u * v ^ 2 * w) ≤ 1 := by nlinarith [sq_nonneg v]
    by_contra hge
    push Not at hge
    have heq64 : 64 * (u * v ^ 2 * w) = 1 := by linarith
    have heq16 : 16 * v ^ 2 * (1 - v) ^ 2 = 1 := by nlinarith [sq_nonneg v]
    have h2v : 2 * v - 1 = 0 := by
      have h1v : 0 < 1 - v := by linarith
      have hpos4 : 0 < 4 * v * (1 - v) := by positivity
      have hsq1 : (4 * v * (1 - v)) ^ 2 = 1 := by linarith
      have : 4 * v * (1 - v) = 1 := by nlinarith
      nlinarith [sq_nonneg (2 * v - 1)]
    have huw : u - w = 0 := by
      have : 4 * u * w = (1 - v) ^ 2 := by nlinarith [sq_nonneg v]
      nlinarith [sq_nonneg (u - w)]
    apply hne
    ext i
    have hu_def : u = p 0 + 1 / 4 := rfl
    have hv_def : v = p 1 + 1 / 2 := rfl
    have hw_def : w = 1 / 4 - p 0 - p 1 := rfl
    match i with
    | 0 => simp; linarith
    | 1 => simp; linarith
  exact ⟨hpos, hlt⟩

lemma H₀_contDiff : ContDiff ℝ (⊤ : ℕ∞) H₀ := by
  unfold H₀; fun_prop

lemma P₀_contDiff : ContDiff ℝ (⊤ : ℕ∞) P₀ := by
  unfold P₀; fun_prop

lemma Q₀_contDiff : ContDiff ℝ (⊤ : ℕ∞) Q₀ := by
  unfold Q₀; fun_prop

lemma X₀_contDiff : ContDiff ℝ (⊤ : ℕ∞) X₀ := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact P₀_contDiff
  · exact Q₀_contDiff

lemma H₀_hasFDerivAt (p : Fin 2 → ℝ) :
    HasFDerivAt H₀
      (H₀x p • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
       H₀y p • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) p := by
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hp0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0) pr0 p := hasFDerivAt_apply 0 p
  have hp1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1) pr1 p := hasFDerivAt_apply 1 p
  have hu : HasFDerivAt (fun q : Fin 2 → ℝ => q 0 + 1 / 4) pr0 p := by
    simpa using hp0.fun_add (hasFDerivAt_const (1 / 4 : ℝ) p)
  have hv : HasFDerivAt (fun q : Fin 2 → ℝ => q 1 + 1 / 2) pr1 p := by
    simpa using hp1.fun_add (hasFDerivAt_const (1 / 2 : ℝ) p)
  have hv2 : HasFDerivAt (fun q : Fin 2 → ℝ => (q 1 + 1 / 2) ^ 2)
      ((2 * (p 1 + 1 / 2)) • pr1) p := by
    have h := hv.fun_mul hv
    have hfun : (fun q : Fin 2 → ℝ => (q 1 + 1 / 2) * (q 1 + 1 / 2)) =
        (fun q : Fin 2 → ℝ => (q 1 + 1 / 2) ^ 2) := by ext q; ring
    have heq : (p 1 + 1 / 2) • pr1 + (p 1 + 1 / 2) • pr1 = (2 * (p 1 + 1 / 2)) • pr1 := by
      ext v; simp [pr1]; ring
    rwa [hfun, heq] at h
  have hw : HasFDerivAt (fun q : Fin 2 → ℝ => 1 / 4 - q 0 - q 1) (-pr0 - pr1) p := by
    simpa using ((hasFDerivAt_const (1 / 4 : ℝ) p).fun_sub hp0).fun_sub hp1
  have htot := (hu.fun_mul hv2).fun_mul hw
  have heq : ((p 0 + 1 / 4) * (p 1 + 1 / 2) ^ 2) • (-pr0 - pr1) +
      (1 / 4 - p 0 - p 1) • ((p 0 + 1 / 4) • ((2 * (p 1 + 1 / 2)) • pr1) +
        (p 1 + 1 / 2) ^ 2 • pr0) =
      H₀x p • pr0 + H₀y p • pr1 := by
    ext v
    simp only [pr0, pr1, add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, H₀x, H₀y]
    ring
  rwa [heq] at htot

lemma partialDeriv_H₀_zero (p : Fin 2 → ℝ) : partialDeriv 0 H₀ p = H₀x p := by
  simp only [partialDeriv, (H₀_hasFDerivAt p).fderiv]
  simp

lemma partialDeriv_H₀_one (p : Fin 2 → ℝ) : partialDeriv 1 H₀ p = H₀y p := by
  simp only [partialDeriv, (H₀_hasFDerivAt p).fderiv]
  simp

lemma H₀_first_integral (p : Fin 2 → ℝ) : P₀ p * H₀x p + Q₀ p * H₀y p = 0 := by
  simp only [P₀, Q₀, H₀x, H₀y]; ring

/-! ### Section 2: Explicit polar parametrization of closed orbits `γ_h` in `Δ₀` -/

def rayDir (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

def rayMaxCoeff (θ : ℝ) : ℝ :=
  max (max (-4 * Real.cos θ) (-2 * Real.sin θ)) (4 * (Real.cos θ + Real.sin θ))

lemma rayMaxCoeff_pos (θ : ℝ) : 0 < rayMaxCoeff θ := by
  unfold rayMaxCoeff
  by_contra hle
  push Not at hle
  have h1 : -4 * Real.cos θ ≤ 0 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hle)
  have h2 : -2 * Real.sin θ ≤ 0 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hle)
  have h3 : 4 * (Real.cos θ + Real.sin θ) ≤ 0 := le_trans (le_max_right _ _) hle
  have hc : Real.cos θ = 0 := by linarith
  have hs : Real.sin θ = 0 := by linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [hs, hc] at hsc; norm_num at hsc

noncomputable def rayExit (θ : ℝ) : ℝ := 1 / rayMaxCoeff θ

lemma rayExit_pos (θ : ℝ) : 0 < rayExit θ := div_pos zero_lt_one (rayMaxCoeff_pos θ)

lemma rayExit_periodic (θ : ℝ) : rayExit (θ + 2 * Real.pi) = rayExit θ := by
  simp only [rayExit, rayMaxCoeff, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma ray_mem_Δ {θ t : ℝ} (ht0 : 0 ≤ t) (ht : t < rayExit θ) : t • rayDir θ ∈ Δ := by
  have hM := rayMaxCoeff_pos θ
  have hlt : t * rayMaxCoeff θ < 1 := by
    have := mul_lt_mul_of_pos_right ht hM
    rwa [rayExit, one_div_mul_cancel hM.ne'] at this
  have h1 : t * (-4 * Real.cos θ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_trans (le_max_left _ _) (le_max_left _ _)) ht0) hlt
  have h2 : t * (-2 * Real.sin θ) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_trans (le_max_right _ _) (le_max_left _ _)) ht0) hlt
  have h3 : t * (4 * (Real.cos θ + Real.sin θ)) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0) hlt
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.smul_apply, rayDir, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith

lemma ray_mem_Δ₀ {θ t : ℝ} (ht0 : 0 < t) (ht : t < rayExit θ) : t • rayDir θ ∈ Δ₀ := by
  refine ⟨ray_mem_Δ ht0.le ht, ?_⟩
  intro h
  have h0 : t * Real.cos θ = 0 := by simpa [rayDir] using congrFun h 0
  have h1 : t * Real.sin θ = 0 := by simpa [rayDir] using congrFun h 1
  have hc : Real.cos θ = 0 := (mul_eq_zero.mp h0).resolve_left ht0.ne'
  have hs : Real.sin θ = 0 := (mul_eq_zero.mp h1).resolve_left ht0.ne'
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [hs, hc] at hsc; norm_num at hsc

lemma H₀_rayExit_eq_zero (θ : ℝ) : H₀ (rayExit θ • rayDir θ) = 0 := by
  have hM := rayMaxCoeff_pos θ
  have hprod : rayExit θ * rayMaxCoeff θ = 1 := by
    rw [rayExit, one_div_mul_cancel hM.ne']
  unfold rayMaxCoeff at hprod
  simp only [H₀, Pi.smul_apply, rayDir, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases max_choice (max (-4 * Real.cos θ) (-2 * Real.sin θ)) (4 * (Real.cos θ + Real.sin θ)) with
    hm | hm
  · rw [hm] at hprod
    rcases max_choice (-4 * Real.cos θ) (-2 * Real.sin θ) with hm2 | hm2
    · rw [hm2] at hprod
      have : rayExit θ * Real.cos θ + 1 / 4 = 0 := by linarith
      rw [this]; ring
    · rw [hm2] at hprod
      have : rayExit θ * Real.sin θ + 1 / 2 = 0 := by linarith
      rw [this]; ring
  · rw [hm] at hprod
    have : 1 / 4 - rayExit θ * Real.cos θ - rayExit θ * Real.sin θ = 0 := by linarith
    rw [this]; ring

lemma H₀_ray_hasDerivAt (θ t : ℝ) :
    HasDerivAt (fun s => H₀ (s • rayDir θ))
      (Real.cos θ * H₀x (t • rayDir θ) + Real.sin θ * H₀y (t • rayDir θ)) t := by
  have hray : HasDerivAt (fun s : ℝ => s • rayDir θ) (rayDir θ) t := by
    simpa using (hasDerivAt_id t).smul_const (rayDir θ)
  have hcomp := (H₀_hasFDerivAt (t • rayDir θ)).comp_hasDerivAt t hray
  have heq : ((H₀x (t • rayDir θ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
      H₀y (t • rayDir θ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) :
        (Fin 2 → ℝ) →L[ℝ] ℝ) (rayDir θ)) =
      Real.cos θ * H₀x (t • rayDir θ) + Real.sin θ * H₀y (t • rayDir θ) := by
    simp [rayDir]; ring
  rw [← heq]
  exact hcomp

lemma H₀_ray_deriv_neg {θ t : ℝ} (ht0 : 0 < t) (ht : t < rayExit θ) :
    Real.cos θ * H₀x (t • rayDir θ) + Real.sin θ * H₀y (t • rayDir θ) < 0 := by
  have hmem := ray_mem_Δ ht0.le ht
  set u := t * Real.cos θ + 1 / 4
  set v := t * Real.sin θ + 1 / 2
  set w := 1 / 4 - t * Real.cos θ - t * Real.sin θ
  have hu : 0 < u := by simpa [u, rayDir] using hmem.1
  have hv : 0 < v := by simpa [v, rayDir] using hmem.2.1
  have hw : 0 < w := by simpa [w, rayDir] using hmem.2.2
  have hHpos : 0 < u * v ^ 2 * w := by positivity
  -- Compute derivative of log H₀ along the ray via explicit algebraic factorization
  -- Let g(s) = cos θ / u(s) + 2 sin θ / v(s) - (cos θ + sin θ) / w(s).
  -- g(0) = 0 and g'(s) = -(cos²θ / u² + 2 sin²θ / v² + (cos θ + sin θ)² / w²) < 0.
  let g : ℝ → ℝ := fun s =>
    Real.cos θ / (s * Real.cos θ + 1 / 4) +
    2 * Real.sin θ / (s * Real.sin θ + 1 / 2) -
    (Real.cos θ + Real.sin θ) / (1 / 4 - s * Real.cos θ - s * Real.sin θ)
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    simp only [zero_mul, zero_add, sub_zero]
    ring
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt g
        (-(Real.cos θ ^ 2 / (s * Real.cos θ + 1 / 4) ^ 2 +
           2 * Real.sin θ ^ 2 / (s * Real.sin θ + 1 / 2) ^ 2 +
           (Real.cos θ + Real.sin θ) ^ 2 / (1 / 4 - s * Real.cos θ - s * Real.sin θ) ^ 2)) s := by
    intro s hs
    have hms := ray_mem_Δ hs.1 (lt_of_le_of_lt hs.2 ht)
    have hus : 0 < s * Real.cos θ + 1 / 4 := by simpa [rayDir] using hms.1
    have hvs : 0 < s * Real.sin θ + 1 / 2 := by simpa [rayDir] using hms.2.1
    have hws : 0 < 1 / 4 - s * Real.cos θ - s * Real.sin θ := by simpa [rayDir] using hms.2.2
    have d1 : HasDerivAt (fun r => r * Real.cos θ + 1 / 4) (Real.cos θ) s := by
      simpa using ((hasDerivAt_id s).mul_const (Real.cos θ)).add_const (1 / 4 : ℝ)
    have d2 : HasDerivAt (fun r => r * Real.sin θ + 1 / 2) (Real.sin θ) s := by
      simpa using ((hasDerivAt_id s).mul_const (Real.sin θ)).add_const (1 / 2 : ℝ)
    have d3 : HasDerivAt (fun r => 1 / 4 - r * Real.cos θ - r * Real.sin θ)
        (-(Real.cos θ + Real.sin θ)) s := by
      have h := ((hasDerivAt_const s (1 / 4 : ℝ)).fun_sub
        ((hasDerivAt_id s).mul_const (Real.cos θ))).fun_sub
        ((hasDerivAt_id s).mul_const (Real.sin θ))
      have heq : 0 - 1 * Real.cos θ - 1 * Real.sin θ = -(Real.cos θ + Real.sin θ) := by ring
      rwa [heq] at h
    have q1 := (hasDerivAt_const s (Real.cos θ)).fun_div d1 hus.ne'
    have q2 := (hasDerivAt_const s (2 * Real.sin θ)).fun_div d2 hvs.ne'
    have q3 := (hasDerivAt_const s (Real.cos θ + Real.sin θ)).fun_div d3 hws.ne'
    have htot := (q1.fun_add q2).fun_sub q3
    have heq : (0 * (s * Real.cos θ + 1 / 4) - Real.cos θ * Real.cos θ) /
          (s * Real.cos θ + 1 / 4) ^ 2 +
        (0 * (s * Real.sin θ + 1 / 2) - 2 * Real.sin θ * Real.sin θ) /
          (s * Real.sin θ + 1 / 2) ^ 2 -
        (0 * (1 / 4 - s * Real.cos θ - s * Real.sin θ) -
          (Real.cos θ + Real.sin θ) * -(Real.cos θ + Real.sin θ)) /
          (1 / 4 - s * Real.cos θ - s * Real.sin θ) ^ 2 =
        -(Real.cos θ ^ 2 / (s * Real.cos θ + 1 / 4) ^ 2 +
           2 * Real.sin θ ^ 2 / (s * Real.sin θ + 1 / 2) ^ 2 +
           (Real.cos θ + Real.sin θ) ^ 2 / (1 / 4 - s * Real.cos θ - s * Real.sin θ) ^ 2) := by
      field_simp [hus.ne', hvs.ne', hws.ne']
      ring
    rwa [heq] at htot
  have hgt_neg : g t < 0 := by
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g _ ht0
      (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hg_deriv s ⟨hs.1.le, hs.2.le⟩)
    have hms := ray_mem_Δ hξ.1.le (lt_trans hξ.2 ht)
    have hus : 0 < ξ * Real.cos θ + 1 / 4 := by simpa [rayDir] using hms.1
    have hvs : 0 < ξ * Real.sin θ + 1 / 2 := by simpa [rayDir] using hms.2.1
    have hws : 0 < 1 / 4 - ξ * Real.cos θ - ξ * Real.sin θ := by simpa [rayDir] using hms.2.2
    have hpos_sum : 0 < Real.cos θ ^ 2 / (ξ * Real.cos θ + 1 / 4) ^ 2 +
        2 * Real.sin θ ^ 2 / (ξ * Real.sin θ + 1 / 2) ^ 2 +
        (Real.cos θ + Real.sin θ) ^ 2 / (1 / 4 - ξ * Real.cos θ - ξ * Real.sin θ) ^ 2 := by
      have ha : 0 ≤ Real.cos θ ^ 2 / (ξ * Real.cos θ + 1 / 4) ^ 2 := by positivity
      have hb : 0 ≤ 2 * Real.sin θ ^ 2 / (ξ * Real.sin θ + 1 / 2) ^ 2 := by positivity
      have hc : 0 ≤ (Real.cos θ + Real.sin θ) ^ 2 /
          (1 / 4 - ξ * Real.cos θ - ξ * Real.sin θ) ^ 2 := by positivity
      by_cases hc0 : Real.cos θ = 0
      · have hs1 : Real.sin θ ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq θ; rw [hc0] at this; linarith
        have : 0 < 2 * Real.sin θ ^ 2 / (ξ * Real.sin θ + 1 / 2) ^ 2 := by
          rw [hs1]; positivity
        linarith
      · have : 0 < Real.cos θ ^ 2 / (ξ * Real.cos θ + 1 / 4) ^ 2 := by positivity
        linarith
    rw [hg0, sub_zero, sub_zero] at hmv
    have hdiv_neg : g t / t < 0 := by linarith
    have hgt_eq : g t = t * (g t / t) := (mul_div_cancel₀ (g t) ht0.ne').symm
    nlinarith
  have hrel : Real.cos θ * H₀x (t • rayDir θ) + Real.sin θ * H₀y (t • rayDir θ) =
      (u * v ^ 2 * w) * g t := by
    have hgt_def : g t = Real.cos θ / u + 2 * Real.sin θ / v - (Real.cos θ + Real.sin θ) / w := rfl
    rw [hgt_def, mul_sub, mul_add]
    have h1 : u * v ^ 2 * w * (Real.cos θ / u) = Real.cos θ * v ^ 2 * w := by
      have : u * v ^ 2 * w * (Real.cos θ / u) = (Real.cos θ * v ^ 2 * w) * (u / u) := by ring
      rw [this, div_self hu.ne', mul_one]
    have h2 : u * v ^ 2 * w * (2 * Real.sin θ / v) = 2 * Real.sin θ * u * v * w := by
      have : u * v ^ 2 * w * (2 * Real.sin θ / v) = (2 * Real.sin θ * u * v * w) * (v / v) := by ring
      rw [this, div_self hv.ne', mul_one]
    have h3 : u * v ^ 2 * w * ((Real.cos θ + Real.sin θ) / w) = (Real.cos θ + Real.sin θ) * u * v ^ 2 := by
      have : u * v ^ 2 * w * ((Real.cos θ + Real.sin θ) / w) =
          ((Real.cos θ + Real.sin θ) * u * v ^ 2) * (w / w) := by ring
      rw [this, div_self hw.ne', mul_one]
    rw [h1, h2, h3]
    simp only [u, v, w, H₀x, H₀y, rayDir, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hrel]
  exact mul_neg_of_pos_of_neg hHpos hgt_neg

lemma H₀_ray_strictAntiOn (θ : ℝ) :
    StrictAntiOn (fun s => H₀ (s • rayDir θ)) (Icc 0 (rayExit θ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (rayExit θ))
  · exact (H₀_contDiff.continuous.comp
      (continuous_id.smul continuous_const)).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(H₀_ray_hasDerivAt θ t).deriv]
    exact H₀_ray_deriv_neg ht.1 ht.2

lemma exists_unique_ray_radius {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) (θ : ℝ) :
    ∃! r : ℝ, r ∈ Ioo 0 (rayExit θ) ∧ H₀ (r • rayDir θ) = h := by
  have hcont : ContinuousOn (fun s => H₀ (s • rayDir θ)) (Icc 0 (rayExit θ)) :=
    (H₀_contDiff.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  have h0 : H₀ ((0 : ℝ) • rayDir θ) = 1 / 64 := by simp [H₀]; norm_num
  have hE : H₀ (rayExit θ • rayDir θ) = 0 := H₀_rayExit_eq_zero θ
  have himg := intermediate_value_Icc' (rayExit_pos θ).le hcont
  have hmem : h ∈ Icc (H₀ (rayExit θ • rayDir θ)) (H₀ ((0 : ℝ) • rayDir θ)) := by
    rw [h0, hE]; exact ⟨hh0.le, hh1.le⟩
  obtain ⟨r, hr_icc, hr_eq⟩ := himg hmem
  have hr_pos : 0 < r := by
    rcases lt_or_eq_of_le hr_icc.1 with hlt | rfl
    · exact hlt
    · change H₀ ((0 : ℝ) • rayDir θ) = h at hr_eq; rw [h0] at hr_eq; linarith
  have hr_lt : r < rayExit θ := by
    rcases lt_or_eq_of_le hr_icc.2 with hlt | rfl
    · exact hlt
    · change H₀ (rayExit θ • rayDir θ) = h at hr_eq; rw [hE] at hr_eq; linarith
  refine ⟨r, ⟨⟨hr_pos, hr_lt⟩, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'_ioo, hr'_eq⟩
  exact (H₀_ray_strictAntiOn θ).injOn ⟨hr'_ioo.1.le, hr'_ioo.2.le⟩ hr_icc (hr'_eq.trans hr_eq.symm)

noncomputable def orbitRadius (h : ℝ) (θ : ℝ) : ℝ :=
  if hh : 0 < h ∧ h < 1 / 64 then
    Classical.choose (exists_unique_ray_radius hh.1 hh.2 θ)
  else 0

lemma orbitRadius_spec {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) (θ : ℝ) :
    orbitRadius h θ ∈ Ioo 0 (rayExit θ) ∧ H₀ (orbitRadius h θ • rayDir θ) = h := by
  unfold orbitRadius
  rw [dif_pos ⟨hh0, hh1⟩]
  exact (Classical.choose_spec (exists_unique_ray_radius hh0 hh1 θ)).1

lemma orbitRadius_unique {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) {θ r : ℝ}
    (hr : r ∈ Ioo 0 (rayExit θ)) (hH : H₀ (r • rayDir θ) = h) :
    r = orbitRadius h θ := by
  unfold orbitRadius
  rw [dif_pos ⟨hh0, hh1⟩]
  exact (Classical.choose_spec (exists_unique_ray_radius hh0 hh1 θ)).2 r ⟨hr, hH⟩

lemma orbitRadius_periodic {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) (θ : ℝ) :
    orbitRadius h (θ + 2 * Real.pi) = orbitRadius h θ := by
  have hs := orbitRadius_spec hh0 hh1 θ
  symm
  refine orbitRadius_unique hh0 hh1 ?_ ?_
  · rw [rayExit_periodic]; exact hs.1
  · simpa [rayDir, Real.cos_add_two_pi, Real.sin_add_two_pi] using hs.2

noncomputable def orbitCurve (h : ℝ) (θ : ℝ) : Fin 2 → ℝ :=
  orbitRadius h θ • rayDir θ

lemma orbitCurve_mem_Δ₀ {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) (θ : ℝ) :
    orbitCurve h θ ∈ Δ₀ := by
  have hs := orbitRadius_spec hh0 hh1 θ
  exact ray_mem_Δ₀ hs.1.1 hs.1.2

lemma orbitCurve_H₀ {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) (θ : ℝ) :
    H₀ (orbitCurve h θ) = h :=
  (orbitRadius_spec hh0 hh1 θ).2

lemma orbitCurve_periodic {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) (θ : ℝ) :
    orbitCurve h (θ + 2 * Real.pi) = orbitCurve h θ := by
  simp only [orbitCurve, orbitRadius_periodic hh0 hh1 θ, rayDir,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma orbitRadius_continuous {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) :
    Continuous (orbitRadius h) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hs0 := orbitRadius_spec hh0 hh1 θ₀
  set r₀ := orbitRadius h θ₀
  set δ₀ := min (min (ε / 2) (r₀ / 2)) ((rayExit θ₀ - r₀) / 2)
  have hδ₀_pos : 0 < δ₀ := by
    have := hs0.1.1; have := hs0.1.2; positivity
  have hr_minus_mem : r₀ - δ₀ ∈ Icc 0 (rayExit θ₀) := by
    constructor <;> linarith [min_le_right (ε / 2) (r₀ / 2), min_le_left (min (ε / 2) (r₀ / 2)) ((rayExit θ₀ - r₀) / 2), hs0.1.2]
  have hr_plus_mem : r₀ + δ₀ ∈ Icc 0 (rayExit θ₀) := by
    constructor <;> linarith [min_le_right (min (ε / 2) (r₀ / 2)) ((rayExit θ₀ - r₀) / 2), hs0.1.1]
  have hgt : h < H₀ ((r₀ - δ₀) • rayDir θ₀) := by
    rw [← hs0.2]
    exact H₀_ray_strictAntiOn θ₀ hr_minus_mem ⟨hs0.1.1.le, hs0.1.2.le⟩ (by linarith)
  have hlt : H₀ ((r₀ + δ₀) • rayDir θ₀) < h := by
    rw [← hs0.2]
    exact H₀_ray_strictAntiOn θ₀ ⟨hs0.1.1.le, hs0.1.2.le⟩ hr_plus_mem (by linarith)
  have hray_cont : Continuous rayDir :=
    continuous_pi fun i : Fin 2 => by
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
  have hcont_m : Continuous (fun θ => H₀ ((r₀ - δ₀) • rayDir θ)) :=
    H₀_contDiff.continuous.comp (continuous_const.fun_smul hray_cont)
  have hcont_p : Continuous (fun θ => H₀ ((r₀ + δ₀) • rayDir θ)) :=
    H₀_contDiff.continuous.comp (continuous_const.fun_smul hray_cont)
  have hcont_E : Continuous rayExit := by
    refine continuous_const.div ?_ (fun θ => (rayMaxCoeff_pos θ).ne')
    unfold rayMaxCoeff; fun_prop
  have hE_gt : r₀ + δ₀ < rayExit θ₀ := by
    linarith [min_le_right (min (ε / 2) (r₀ / 2)) ((rayExit θ₀ - r₀) / 2)]
  have hev1 : ∀ᶠ θ in 𝓝 θ₀, h < H₀ ((r₀ - δ₀) • rayDir θ) :=
    hcont_m.continuousAt.eventually (Ioi_mem_nhds hgt)
  have hev2 : ∀ᶠ θ in 𝓝 θ₀, H₀ ((r₀ + δ₀) • rayDir θ) < h :=
    hcont_p.continuousAt.eventually (Iio_mem_nhds hlt)
  have hev3 : ∀ᶠ θ in 𝓝 θ₀, r₀ + δ₀ < rayExit θ :=
    hcont_E.continuousAt.eventually (Ioi_mem_nhds hE_gt)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and (hev2.and hev3))
  refine ⟨δ, hδ_pos, fun θ hθ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hball hθ
  have hs := orbitRadius_spec hh0 hh1 θ
  have hanti := H₀_ray_strictAntiOn θ
  have hlower : r₀ - δ₀ < orbitRadius h θ := by
    by_contra hle; push Not at hle
    have := hanti.antitoneOn ⟨hs.1.1.le, hs.1.2.le⟩ ⟨hr_minus_mem.1, by linarith⟩ hle
    rw [hs.2] at this; linarith
  have hupper : orbitRadius h θ < r₀ + δ₀ := by
    by_contra hle; push Not at hle
    have := hanti.antitoneOn ⟨hr_plus_mem.1, h3.le⟩ ⟨hs.1.1.le, hs.1.2.le⟩ hle
    rw [hs.2] at this; linarith
  rw [Real.dist_eq, abs_lt]
  have hδ₀_le : δ₀ ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  constructor <;> linarith

lemma orbitRadius_hasDerivAt {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) (θ₀ : ℝ) :
    HasDerivAt (orbitRadius h)
      (-(orbitRadius h θ₀ * (-Real.sin θ₀ * H₀x (orbitCurve h θ₀) +
          Real.cos θ₀ * H₀y (orbitCurve h θ₀))) /
        (Real.cos θ₀ * H₀x (orbitCurve h θ₀) + Real.sin θ₀ * H₀y (orbitCurve h θ₀))) θ₀ := by
  set r₀ := orbitRadius h θ₀
  set Φ : ℝ × ℝ → ℝ := fun p => H₀ (p.1 • rayDir p.2)
  set a := Real.cos θ₀ * H₀x (r₀ • rayDir θ₀) + Real.sin θ₀ * H₀y (r₀ • rayDir θ₀)
  set b := r₀ * (-Real.sin θ₀ * H₀x (r₀ • rayDir θ₀) + Real.cos θ₀ * H₀y (r₀ • rayDir θ₀))
  have hs0 := orbitRadius_spec hh0 hh1 θ₀
  have ha_neg : a < 0 := H₀_ray_deriv_neg hs0.1.1 hs0.1.2
  have ha_ne : a ≠ 0 := ha_neg.ne
  -- Total derivative of Φ at (r₀, θ₀)
  have hΦ_fderiv : HasFDerivAt Φ
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, θ₀) := by
    let L₀ : ℝ × ℝ →L[ℝ] ℝ :=
      Real.cos θ₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (r₀ * -Real.sin θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
    let L₁ : ℝ × ℝ →L[ℝ] ℝ :=
      Real.sin θ₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (r₀ * Real.cos θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ
    let L : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i =>
      match i with | 0 => L₀ | 1 => L₁
    have hmap : HasFDerivAt (fun p : ℝ × ℝ => p.1 • rayDir p.2) L (r₀, θ₀) := by
      rw [hasFDerivAt_pi]
      intro i
      match i with
      | 0 =>
        have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, θ₀))
        have h2 := (Real.hasDerivAt_cos θ₀).comp_hasFDerivAt (r₀, θ₀)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
        have hm := h1.fun_mul h2
        have heq : r₀ • (-Real.sin θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            Real.cos θ₀ • ContinuousLinearMap.fst ℝ ℝ ℝ = L₀ := by
          apply ContinuousLinearMap.ext; rintro ⟨dr, dθ⟩; simp [L₀]; ring
        simpa only [Function.comp_def, rayDir, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          heq] using hm
      | 1 =>
        have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r₀, θ₀))
        have h2 := (Real.hasDerivAt_sin θ₀).comp_hasFDerivAt (r₀, θ₀)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
        have hm := h1.fun_mul h2
        have heq : r₀ • (Real.cos θ₀) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            Real.sin θ₀ • ContinuousLinearMap.fst ℝ ℝ ℝ = L₁ := by
          apply ContinuousLinearMap.ext; rintro ⟨dr, dθ⟩; simp [L₁]; ring
        simpa only [Function.comp_def, rayDir, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, heq] using hm
    have hcomp := (H₀_hasFDerivAt (r₀ • rayDir θ₀)).comp (r₀, θ₀) hmap
    let LH : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      H₀x (r₀ • rayDir θ₀) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
      H₀y (r₀ • rayDir θ₀) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
    have heq : LH.comp L =
        a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; rintro ⟨dr, dθ⟩; simp [LH, L, L₀, L₁, a, b]; ring
    change HasFDerivAt Φ (LH.comp L) (r₀, θ₀) at hcomp
    rwa [heq] at hcomp
  -- Apply little-o definition of hΦ_fderiv along θ ↦ (orbitRadius h θ, θ)
  have hlo := hΦ_fderiv.isLittleO
  have hcont_pair : Tendsto (fun θ => (orbitRadius h θ, θ)) (𝓝 θ₀) (𝓝 (r₀, θ₀)) :=
    (orbitRadius_continuous hh0 hh1).continuousAt.prodMk continuousAt_id
  have hlo_comp : (fun θ => -(a * (orbitRadius h θ - r₀) + b * (θ - θ₀))) =o[𝓝 θ₀]
      (fun θ => (orbitRadius h θ, θ) - (r₀, θ₀)) := by
    have hcomp := hlo.comp_tendsto hcont_pair
    refine hcomp.congr' ?_ (Eventually.of_forall fun _ => rfl)
    refine Eventually.of_forall fun θ => ?_
    have h1 : Φ (orbitRadius h θ, θ) = h := (orbitRadius_spec hh0 hh1 θ).2
    have h2 : Φ (r₀, θ₀) = h := hs0.2
    dsimp only [Function.comp_apply]
    rw [h1, h2, sub_self, zero_sub]
    simp [smul_eq_mul]
  -- Deduce HasDerivAt via norm bound
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set c' : ℝ := min (|a| / 2) (c * |a| / (1 + (|b| + |a|) / (|a| / 2)))
  have hc'_pos : 0 < c' := by
    have ha_pos : 0 < |a| := abs_pos.mpr ha_ne
    have hden : 0 < 1 + (|b| + |a|) / (|a| / 2) := by positivity
    exact lt_min (by positivity) (by positivity)
  have hev := (Asymptotics.isLittleO_iff.mp hlo_comp) hc'_pos
  refine hev.mono fun θ hθ => ?_
  have hnorm_pair : ‖(orbitRadius h θ, θ) - (r₀, θ₀)‖ ≤ |orbitRadius h θ - r₀| + |θ - θ₀| := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have hbound : |a * (orbitRadius h θ - r₀) + b * (θ - θ₀)| ≤
      c' * (|orbitRadius h θ - r₀| + |θ - θ₀|) := by
    have := le_trans hθ (mul_le_mul_of_nonneg_left hnorm_pair hc'_pos.le)
    rw [Real.norm_eq_abs, abs_neg] at this
    exact this
  have hc'_le_half : c' ≤ |a| / 2 := min_le_left _ _
  have hr_lip : |orbitRadius h θ - r₀| ≤ ((|b| + |a|) / (|a| / 2)) * |θ - θ₀| := by
    have h1 : |a| * |orbitRadius h θ - r₀| - |b| * |θ - θ₀| ≤
        |a * (orbitRadius h θ - r₀) + b * (θ - θ₀)| := by
      have := abs_sub_abs_le_abs_sub (a * (orbitRadius h θ - r₀)) (-(b * (θ - θ₀)))
      simpa [abs_mul, abs_neg, sub_neg_eq_add] using this
    have h2 : c' * |orbitRadius h θ - r₀| ≤ (|a| / 2) * |orbitRadius h θ - r₀| :=
      mul_le_mul_of_nonneg_right hc'_le_half (abs_nonneg _)
    have h3 : c' * |θ - θ₀| ≤ |a| * |θ - θ₀| :=
      mul_le_mul_of_nonneg_right (by linarith [abs_pos.mpr ha_ne]) (abs_nonneg _)
    have h4 : (|a| / 2) * |orbitRadius h θ - r₀| ≤ (|b| + |a|) * |θ - θ₀| := by linarith
    have ha2 : 0 < |a| / 2 := by have := abs_pos.mpr ha_ne; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ ha2]; linarith
  have hsum_le : |orbitRadius h θ - r₀| + |θ - θ₀| ≤
      (1 + (|b| + |a|) / (|a| / 2)) * |θ - θ₀| := by linarith
  have hgoal_eq : orbitRadius h θ - r₀ - (θ - θ₀) * (-b / a) =
      (a * (orbitRadius h θ - r₀) + b * (θ - θ₀)) / a := by
    field_simp [ha_ne]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  change |orbitRadius h θ - r₀ - (θ - θ₀) * (-b / a)| ≤ c * |θ - θ₀|
  rw [hgoal_eq, abs_div]
  have ha_pos : 0 < |a| := abs_pos.mpr ha_ne
  rw [div_le_iff₀ ha_pos]
  have hc'_le_c : c' * (1 + (|b| + |a|) / (|a| / 2)) ≤ c * |a| := by
    have hden : 0 < 1 + (|b| + |a|) / (|a| / 2) := by positivity
    have hle := min_le_right (|a| / 2) (c * |a| / (1 + (|b| + |a|) / (|a| / 2)))
    exact (le_div_iff₀ hden).mp hle
  calc |a * (orbitRadius h θ - r₀) + b * (θ - θ₀)|
      ≤ c' * (|orbitRadius h θ - r₀| + |θ - θ₀|) := hbound
    _ ≤ c' * ((1 + (|b| + |a|) / (|a| / 2)) * |θ - θ₀|) :=
        mul_le_mul_of_nonneg_left hsum_le hc'_pos.le
    _ = (c' * (1 + (|b| + |a|) / (|a| / 2))) * |θ - θ₀| := by ring
    _ ≤ (c * |a|) * |θ - θ₀| := mul_le_mul_of_nonneg_right hc'_le_c (abs_nonneg _)
    _ = c * |θ - θ₀| * |a| := by ring

lemma orbitCurve_hasDerivAt {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) (θ : ℝ) :
    HasDerivAt (orbitCurve h)
      ((-(orbitRadius h θ ^ 2 / F₀ (orbitCurve h θ))) • X₀ (orbitCurve h θ)) θ := by
  have hr := orbitRadius_hasDerivAt hh0 hh1 θ
  have hs := orbitRadius_spec hh0 hh1 θ
  have hmem := orbitCurve_mem_Δ₀ hh0 hh1 θ
  have hF_pos := F₀_pos_of_mem_Δ₀ hmem
  have hden_neg : Real.cos θ * H₀x (orbitCurve h θ) + Real.sin θ * H₀y (orbitCurve h θ) < 0 :=
    H₀_ray_deriv_neg hs.1.1 hs.1.2
  have hFI := H₀_first_integral (orbitCurve h θ)
  rw [hasDerivAt_pi]
  intro i
  set r := orbitRadius h θ
  set hx := H₀x (orbitCurve h θ)
  set hy := H₀y (orbitCurve h θ)
  set P := P₀ (orbitCurve h θ)
  set Q := Q₀ (orbitCurve h θ)
  have hF_eq : F₀ (orbitCurve h θ) = r * Real.sin θ * P - r * Real.cos θ * Q := by
    simp [F₀, orbitCurve, rayDir, P, Q, r]
  have hden_ne : Real.cos θ * hx + Real.sin θ * hy ≠ 0 := hden_neg.ne
  have hFI' : P * hx + Q * hy = 0 := hFI
  match i with
  | 0 =>
    have hd := hr.fun_mul (Real.hasDerivAt_cos θ)
    have heq : (-(r * (-Real.sin θ * hx + Real.cos θ * hy)) /
          (Real.cos θ * hx + Real.sin θ * hy)) * Real.cos θ + r * -Real.sin θ =
        -(r ^ 2 / F₀ (orbitCurve h θ)) * P := by
      have hmul_ne : (Real.cos θ * hx + Real.sin θ * hy) * F₀ (orbitCurve h θ) ≠ 0 :=
        mul_ne_zero hden_ne hF_pos.ne'
      apply mul_right_cancel₀ hmul_ne
      have hL : (-(r * (-Real.sin θ * hx + Real.cos θ * hy)) /
            (Real.cos θ * hx + Real.sin θ * hy) * Real.cos θ + r * -Real.sin θ) *
            ((Real.cos θ * hx + Real.sin θ * hy) * F₀ (orbitCurve h θ)) =
          (-(r * (-Real.sin θ * hx + Real.cos θ * hy)) * Real.cos θ +
            r * -Real.sin θ * (Real.cos θ * hx + Real.sin θ * hy)) * F₀ (orbitCurve h θ) := by
        have h1 : (-(r * (-Real.sin θ * hx + Real.cos θ * hy)) /
            (Real.cos θ * hx + Real.sin θ * hy)) * (Real.cos θ * hx + Real.sin θ * hy) =
            -(r * (-Real.sin θ * hx + Real.cos θ * hy)) := div_mul_cancel₀ _ hden_ne
        calc _ = ((-(r * (-Real.sin θ * hx + Real.cos θ * hy)) /
              (Real.cos θ * hx + Real.sin θ * hy)) * (Real.cos θ * hx + Real.sin θ * hy)) *
              Real.cos θ * F₀ (orbitCurve h θ) +
              r * -Real.sin θ * (Real.cos θ * hx + Real.sin θ * hy) * F₀ (orbitCurve h θ) := by ring
          _ = _ := by rw [h1]; ring
      have hR : (-(r ^ 2 / F₀ (orbitCurve h θ)) * P) *
            ((Real.cos θ * hx + Real.sin θ * hy) * F₀ (orbitCurve h θ)) =
          -(r ^ 2 * P) * (Real.cos θ * hx + Real.sin θ * hy) := by
        have h2 : (r ^ 2 / F₀ (orbitCurve h θ)) * F₀ (orbitCurve h θ) = r ^ 2 :=
          div_mul_cancel₀ _ hF_pos.ne'
        calc _ = -((r ^ 2 / F₀ (orbitCurve h θ)) * F₀ (orbitCurve h θ)) * P *
              (Real.cos θ * hx + Real.sin θ * hy) := by ring
          _ = _ := by rw [h2]; ring
      rw [hL, hR, hF_eq]
      linear_combination
        -r ^ 2 * hy * (Real.sin θ * P - Real.cos θ * Q) * Real.sin_sq_add_cos_sq θ +
        r ^ 2 * Real.cos θ * hFI'
    simpa only [orbitCurve, rayDir, Pi.smul_apply, X₀, smul_eq_mul, Matrix.cons_val_zero,
      r, hx, hy, P] using heq ▸ hd
  | 1 =>
    have hd := hr.fun_mul (Real.hasDerivAt_sin θ)
    have heq : (-(r * (-Real.sin θ * hx + Real.cos θ * hy)) /
          (Real.cos θ * hx + Real.sin θ * hy)) * Real.sin θ + r * Real.cos θ =
        -(r ^ 2 / F₀ (orbitCurve h θ)) * Q := by
      have hmul_ne : (Real.cos θ * hx + Real.sin θ * hy) * F₀ (orbitCurve h θ) ≠ 0 :=
        mul_ne_zero hden_ne hF_pos.ne'
      apply mul_right_cancel₀ hmul_ne
      have hL : (-(r * (-Real.sin θ * hx + Real.cos θ * hy)) /
            (Real.cos θ * hx + Real.sin θ * hy) * Real.sin θ + r * Real.cos θ) *
            ((Real.cos θ * hx + Real.sin θ * hy) * F₀ (orbitCurve h θ)) =
          (-(r * (-Real.sin θ * hx + Real.cos θ * hy)) * Real.sin θ +
            r * Real.cos θ * (Real.cos θ * hx + Real.sin θ * hy)) * F₀ (orbitCurve h θ) := by
        have h1 : (-(r * (-Real.sin θ * hx + Real.cos θ * hy)) /
            (Real.cos θ * hx + Real.sin θ * hy)) * (Real.cos θ * hx + Real.sin θ * hy) =
            -(r * (-Real.sin θ * hx + Real.cos θ * hy)) := div_mul_cancel₀ _ hden_ne
        calc _ = ((-(r * (-Real.sin θ * hx + Real.cos θ * hy)) /
              (Real.cos θ * hx + Real.sin θ * hy)) * (Real.cos θ * hx + Real.sin θ * hy)) *
              Real.sin θ * F₀ (orbitCurve h θ) +
              r * Real.cos θ * (Real.cos θ * hx + Real.sin θ * hy) * F₀ (orbitCurve h θ) := by ring
          _ = _ := by rw [h1]; ring
      have hR : (-(r ^ 2 / F₀ (orbitCurve h θ)) * Q) *
            ((Real.cos θ * hx + Real.sin θ * hy) * F₀ (orbitCurve h θ)) =
          -(r ^ 2 * Q) * (Real.cos θ * hx + Real.sin θ * hy) := by
        have h2 : (r ^ 2 / F₀ (orbitCurve h θ)) * F₀ (orbitCurve h θ) = r ^ 2 :=
          div_mul_cancel₀ _ hF_pos.ne'
        calc _ = -((r ^ 2 / F₀ (orbitCurve h θ)) * F₀ (orbitCurve h θ)) * Q *
              (Real.cos θ * hx + Real.sin θ * hy) := by ring
          _ = _ := by rw [h2]; ring
      rw [hL, hR, hF_eq]
      linear_combination
        r ^ 2 * hx * (Real.sin θ * P - Real.cos θ * Q) * Real.sin_sq_add_cos_sq θ +
        r ^ 2 * Real.sin θ * hFI'
    simpa only [orbitCurve, rayDir, Pi.smul_apply, X₀, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, r, hx, hy, Q] using heq ▸ hd

/-- Exact periodic integral curve `γ_h` of `(P₀, Q₀)` on level set `H₀ = h` (`0 < h < 1/64`). -/
lemma exists_closedOrbit_level {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) :
    ∃ γ : ℝ → Fin 2 → ℝ,
      IsClosedOrbit P₀ Q₀ γ ∧
      (∀ t : ℝ, γ t ∈ Δ₀) ∧
      (∀ θ : ℝ, ∃ t : ℝ, γ t = orbitCurve h θ) := by
  let w : ℝ → ℝ := fun β => orbitRadius h (-β) ^ 2 / F₀ (orbitCurve h (-β))
  have hw_cont : Continuous w := by
    have hr_c : Continuous (fun β => orbitRadius h (-β)) :=
      (orbitRadius_continuous hh0 hh1).comp continuous_neg
    have hF_c : Continuous (fun β => F₀ (orbitCurve h (-β))) := by
      have hF : Continuous F₀ := by unfold F₀ P₀ Q₀; fun_prop
      have hc : Continuous (fun β => orbitCurve h (-β)) := by
        refine hr_c.smul ?_
        exact continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos.comp continuous_neg; exact Real.continuous_sin.comp continuous_neg]
      exact hF.comp hc
    exact (hr_c.pow 2).div hF_c fun β => (F₀_pos_of_mem_Δ₀ (orbitCurve_mem_Δ₀ hh0 hh1 (-β))).ne'
  have hw_pos : ∀ β : ℝ, 0 < w β := fun β =>
    div_pos (sq_pos_of_pos (orbitRadius_spec hh0 hh1 (-β)).1.1)
      (F₀_pos_of_mem_Δ₀ (orbitCurve_mem_Δ₀ hh0 hh1 (-β)))
  have hw_per : ∀ β : ℝ, w (β + 2 * Real.pi) = w β := by
    intro β
    have h1 : -(β + 2 * Real.pi) = -β - 2 * Real.pi := by ring
    have hrp : orbitRadius h (-β - 2 * Real.pi) = orbitRadius h (-β) := by
      have := orbitRadius_periodic hh0 hh1 (-β - 2 * Real.pi)
      simpa [sub_add_cancel] using this.symm
    have hcp : orbitCurve h (-β - 2 * Real.pi) = orbitCurve h (-β) := by
      have := orbitCurve_periodic hh0 hh1 (-β - 2 * Real.pi)
      simpa [sub_add_cancel] using this.symm
    simp only [w, h1, hrp, hcp]
  let τ : ℝ → ℝ := fun α => ∫ β in (0 : ℝ)..α, w β
  have hτ_deriv : ∀ α : ℝ, HasDerivAt τ (w α) α := fun α =>
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable (μ := volume) 0 α)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 α)) hw_cont.continuousAt
  have hτ_smono : StrictMono τ :=
    strictMono_of_deriv_pos fun α => by rw [(hτ_deriv α).deriv]; exact hw_pos α
  let T : ℝ := τ (2 * Real.pi)
  have hT_pos : 0 < T := by
    have : τ 0 < τ (2 * Real.pi) := hτ_smono (by positivity)
    simpa [T, τ] using this
  have hτ_shift : ∀ α : ℝ, τ (α + 2 * Real.pi) = τ α + T := by
    intro α
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 α)
      (hw_cont.intervalIntegrable (μ := volume) α (α + 2 * Real.pi))
    have hshift : ∫ β in α..(α + 2 * Real.pi), w β = T := by
      have hper : Function.Periodic w (2 * Real.pi) := hw_per
      simpa [T, τ] using hper.intervalIntegral_add_eq α 0
    simp only [τ] at *; linarith
  have hτ_shift_z : ∀ (k : ℤ) (α : ℝ), τ (α + k * (2 * Real.pi)) = τ α + k * T := by
    intro k
    induction k using Int.induction_on with
    | zero => intro α; simp
    | succ n ih =>
      intro α
      have h1 : α + ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) =
          (α + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [show α + ↑((n : ℤ) + 1) * (2 * Real.pi) = (α + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi
        by push_cast; ring, hτ_shift, ih]
      push_cast; ring
    | pred n ih =>
      intro α
      have h1 : (α + ↑(-(n : ℤ) - 1) * (2 * Real.pi)) + 2 * Real.pi =
          α + ↑(-(n : ℤ)) * (2 * Real.pi) := by push_cast; ring
      have := hτ_shift (α + ↑(-(n : ℤ) - 1) * (2 * Real.pi))
      rw [h1, ih] at this
      push_cast at *; linarith
  have hτ_surj : Function.Surjective τ := by
    intro t
    let k : ℤ := ⌊t / T⌋
    have hk_le : (k : ℝ) * T ≤ t := by
      have := Int.floor_le (t / T)
      exact (le_div_iff₀ hT_pos).mp this
    have hk_lt : t < ((k : ℝ) + 1) * T := by
      have := Int.lt_floor_add_one (t / T)
      exact (div_lt_iff₀ hT_pos).mp this
    have hcont' : Continuous τ := continuous_iff_continuousAt.mpr fun α => (hτ_deriv α).continuousAt
    have hτ0 : τ 0 = 0 := by simp [τ]
    have ha : τ ((k : ℝ) * (2 * Real.pi)) ≤ t := by
      have := hτ_shift_z k 0; simp only [zero_add, hτ0] at this; linarith
    have hb : t ≤ τ (((k : ℝ) + 1) * (2 * Real.pi)) := by
      have := hτ_shift_z (k + 1) 0; simp only [zero_add, hτ0] at this; push_cast at this; linarith
    have hle : (k : ℝ) * (2 * Real.pi) ≤ ((k : ℝ) + 1) * (2 * Real.pi) := by
      linarith [Real.pi_pos]
    obtain ⟨α, _, hα⟩ := intermediate_value_Icc hle hcont'.continuousOn ⟨ha, hb⟩
    exact ⟨α, hα⟩
  let e := hτ_smono.orderIsoOfSurjective τ hτ_surj
  let α : ℝ → ℝ := e.symm
  have hτα : ∀ t : ℝ, τ (α t) = t := fun t => e.apply_symm_apply t
  have hατ : ∀ x : ℝ, α (τ x) = x := fun x => e.symm_apply_apply x
  have hα_cont : Continuous α := e.symm.continuous
  have hα_shift : ∀ t : ℝ, α (t + T) = α t + 2 * Real.pi := by
    intro t
    apply hτ_smono.injective
    rw [hτα, hτ_shift, hτα]
  have hα_deriv : ∀ t : ℝ, HasDerivAt α (1 / w (α t)) t := by
    intro t
    have hinv := (hτ_deriv (α t)).of_local_left_inverse hα_cont.continuousAt
      (hw_pos (α t)).ne' (Eventually.of_forall hτα)
    simpa [one_div] using hinv
  let γ : ℝ → Fin 2 → ℝ := fun t => orbitCurve h (-(α t))
  refine ⟨γ, ⟨⟨T, hT_pos, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    simp only [γ, hα_shift]
    have h1 : -(α t + 2 * Real.pi) = -α t - 2 * Real.pi := by ring
    rw [h1]
    have := orbitCurve_periodic hh0 hh1 (-α t - 2 * Real.pi)
    simpa [sub_add_cancel] using this.symm
  · intro t
    have hd1 : HasDerivAt (fun s => -(α s)) (-(1 / w (α t))) t := (hα_deriv t).neg
    have hd2 := (orbitCurve_hasDerivAt hh0 hh1 (-(α t))).scomp t hd1
    have hr_ne : orbitRadius h (-(α t)) ≠ 0 := (orbitRadius_spec hh0 hh1 (-(α t))).1.1.ne'
    have hF_ne : F₀ (orbitCurve h (-(α t))) ≠ 0 :=
      (F₀_pos_of_mem_Δ₀ (orbitCurve_mem_Δ₀ hh0 hh1 (-(α t)))).ne'
    have hcoef : -(1 / (orbitRadius h (-(α t)) ^ 2 / F₀ (orbitCurve h (-(α t))))) *
        -(orbitRadius h (-(α t)) ^ 2 / F₀ (orbitCurve h (-(α t)))) = 1 := by
      field_simp [hr_ne, hF_ne]
    have heq : -(1 / w (α t)) • (-(orbitRadius h (-(α t)) ^ 2 / F₀ (orbitCurve h (-(α t)))) •
        X₀ (orbitCurve h (-(α t)))) = ![P₀ (γ t), Q₀ (γ t)] := by
      simp only [w, smul_smul, hcoef, one_smul, X₀, γ]
    simpa only [Function.comp_def, heq] using hd2
  · intro t
    exact X₀_ne_zero_of_mem_U₀ (Δ₀_subset_U₀ (orbitCurve_mem_Δ₀ hh0 hh1 (-(α t))))
  · intro t
    exact orbitCurve_mem_Δ₀ hh0 hh1 (-(α t))
  · intro θ
    refine ⟨τ (-θ), ?_⟩
    simp only [γ, hατ, neg_neg]

lemma point_on_orbitCurve {p : Fin 2 → ℝ} (hp : p ∈ Δ₀) :
    ∃ θ : ℝ, orbitCurve (H₀ p) θ = p := by
  have hne : p ≠ 0 := hp.2
  have hnorm_pos : 0 < Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
    apply Real.sqrt_pos.mpr
    by_contra hle; push Not at hle
    have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact hne (by ext i; fin_cases i <;> simp [h0, h1])
  set r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  set z : ℂ := ⟨p 0, p 1⟩
  have hz_ne : z ≠ 0 := by
    intro h
    apply hne; ext i; fin_cases i
    · simpa [z] using congrArg Complex.re h
    · simpa [z] using congrArg Complex.im h
  have hnorm_z : ‖z‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, r, sq]
  let θ := Complex.arg z
  have hre : r * Real.cos θ = p 0 := by
    have h := Complex.cos_arg hz_ne
    rw [hnorm_z] at h
    have hm := (eq_div_iff hnorm_pos.ne').mp h
    simpa [z, mul_comm] using hm
  have him : r * Real.sin θ = p 1 := by
    have h := Complex.sin_arg z
    rw [hnorm_z] at h
    have hm := (eq_div_iff hnorm_pos.ne').mp h
    simpa [z, mul_comm] using hm
  have hr_dir : r • rayDir θ = p := by
    ext i; fin_cases i <;> simp [rayDir, hre, him]
  have hr_lt : r < rayExit θ := by
    have hM := rayMaxCoeff_pos θ
    rw [rayExit, lt_div_iff₀ hM]
    have h1 : r * (-4 * Real.cos θ) < 1 := by linarith [hp.1.1, hre]
    have h2 : r * (-2 * Real.sin θ) < 1 := by linarith [hp.1.2.1, him]
    have h3 : r * (4 * (Real.cos θ + Real.sin θ)) < 1 := by linarith [hp.1.2.2, hre, him]
    unfold rayMaxCoeff
    rw [mul_max_of_nonneg _ _ hnorm_pos.le, mul_max_of_nonneg _ _ hnorm_pos.le]
    exact max_lt (max_lt h1 h2) h3
  have ⟨hh0, hh1⟩ := H₀_bounds hp
  have hr_eq : r = orbitRadius (H₀ p) θ :=
    orbitRadius_unique hh0 hh1 ⟨hnorm_pos, hr_lt⟩ (by rw [hr_dir])
  exact ⟨θ, by rw [orbitCurve, ← hr_eq, hr_dir]⟩

lemma hasCenterAtOrigin_P₀_Q₀ : HasCenterAtOrigin P₀ Q₀ := by
  refine ⟨1 / 8, by norm_num, fun p hp_ne hp_norm => ?_⟩
  have hp0 : |p 0| < 1 / 8 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p 0) hp_norm
  have hp1 : |p 1| < 1 / 8 := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p 1) hp_norm
  have hpΔ₀ : p ∈ Δ₀ := by
    refine ⟨⟨?_, ?_, ?_⟩, hp_ne⟩ <;> linarith [(abs_lt.mp hp0).1, (abs_lt.mp hp0).2,
      (abs_lt.mp hp1).1, (abs_lt.mp hp1).2]
  have ⟨hh0, hh1⟩ := H₀_bounds hpΔ₀
  obtain ⟨γ, hγ_orb, hγ_Δ₀, hγ_hit⟩ := exists_closedOrbit_level hh0 hh1
  obtain ⟨θ, hθ⟩ := point_on_orbitCurve hpΔ₀
  obtain ⟨t₀, ht₀⟩ := hγ_hit θ
  refine ⟨fun t => γ (t + t₀), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨T, hT, hper⟩ := hγ_orb.1
    exact ⟨T, hT, fun t => by
      dsimp only
      rw [show t + T + t₀ = (t + t₀) + T by ring]
      exact hper (t + t₀)⟩
  · intro t
    have hshift : HasDerivAt (fun s => s + t₀) 1 t := by
      simpa using (hasDerivAt_id t).add_const t₀
    simpa [Function.comp_def] using (hγ_orb.2.1 (t + t₀)).scomp t hshift
  · intro t; exact hγ_orb.2.2 (t + t₀)
  · simp [ht₀, hθ]
  · intro t; exact (hγ_Δ₀ (t + t₀)).2

/-! ### Section 3: 2D Riemannian geometry helpers (Levi-Civita connection and curvature) -/

def gInner (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (u v : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, g x i j * u i * v j

noncomputable def dirDeriv (X : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 2, X x i * partialDeriv i f x

noncomputable def covDeriv (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (X Y : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  ∑ i : Fin 2, X x i * partialDeriv i (fun y => Y y k) x +
  ∑ i : Fin 2, ∑ j : Fin 2, christoffelUpper g x k i j * X x i * Y x j

noncomputable def lieBracket (X Y : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (x : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  ∑ i : Fin 2,
    (X x i * partialDeriv i (fun y => Y y k) x -
     Y x i * partialDeriv i (fun y => X y k) x)

lemma gInner_symm {U : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U) (u v : Fin 2 → ℝ) :
    gInner g x u v = gInner g x v u := by
  simp only [gInner, Fin.sum_univ_two, hg.2.1 x hx 0 1]
  ring

lemma gInner_add_left (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x u₁ u₂ v : Fin 2 → ℝ) :
    gInner g x (u₁ + u₂) v = gInner g x u₁ v + gInner g x u₂ v := by
  simp only [gInner, Fin.sum_univ_two, Pi.add_apply]; ring

lemma gInner_smul_left (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (c : ℝ) (u v : Fin 2 → ℝ) :
    gInner g x (c • u) v = c * gInner g x u v := by
  simp only [gInner, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring

lemma gInner_smul_right (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (c : ℝ) (u v : Fin 2 → ℝ) :
    gInner g x u (c • v) = c * gInner g x u v := by
  simp only [gInner, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring

lemma metric_g00_pos {U : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U) :
    0 < g x 0 0 := by
  have h := hg.2.2 x hx ![1, 0] (by intro h0; have := congrFun h0 0; norm_num at this)
  simpa [Fin.sum_univ_two] using h

lemma metric_g11_pos {U : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U) :
    0 < g x 1 1 := by
  have h := hg.2.2 x hx ![0, 1] (by intro h0; have := congrFun h0 1; norm_num at this)
  simpa [Fin.sum_univ_two] using h

lemma metricDet_pos {U : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U) :
    0 < metricDet g x := by
  have h00 := metric_g00_pos hg hx
  have hsym := hg.2.1 x hx 0 1
  have hne : ![-(g x 0 1), g x 0 0] ≠ (0 : Fin 2 → ℝ) := by
    intro h0; have := congrFun h0 1; simp at this; linarith
  have hpos := hg.2.2 x hx ![-(g x 0 1), g x 0 0] hne
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at hpos
  have hfact : g x 0 0 * -(g x 1 0) * -(g x 1 0) + g x 1 0 * -(g x 1 0) * g x 0 0 +
      (g x 1 0 * g x 0 0 * -(g x 1 0) + g x 1 1 * g x 0 0 * g x 0 0) =
      g x 0 0 * metricDet g x := by
    simp only [metricDet, hsym]; ring
  rw [hfact] at hpos
  exact (mul_pos_iff_of_pos_left h00).mp hpos

lemma metric_mul_inv {U : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U) (i j : Fin 2) :
    ∑ l : Fin 2, g x i l * metricInv g x l j = if i = j then 1 else 0 := by
  have hsym := hg.2.1 x hx 0 1
  have hD : g x 0 0 * g x 1 1 - g x 1 0 ^ 2 ≠ 0 := by
    have := (metricDet_pos hg hx).ne'
    simp only [metricDet, hsym] at this
    rwa [← sq] at this
  have hD' : -g x 1 0 ^ 2 + g x 0 0 * g x 1 1 ≠ 0 := by
    intro h; apply hD; linarith
  match i, j with
  | 0, 0 =>
    simp only [Fin.sum_univ_two, metricInv, Matrix.of_apply, metricDet, hsym, ↓reduceIte]
    have : g x 0 0 * (g x 1 1 / (g x 0 0 * g x 1 1 - g x 1 0 * g x 1 0)) +
        g x 1 0 * (-g x 1 0 / (g x 0 0 * g x 1 1 - g x 1 0 * g x 1 0)) =
        (g x 0 0 * g x 1 1 - g x 1 0 ^ 2) / (g x 0 0 * g x 1 1 - g x 1 0 ^ 2) := by ring
    rw [this, div_self hD]
  | 0, 1 =>
    simp only [Fin.sum_univ_two, metricInv, Matrix.of_apply, metricDet, hsym, Fin.reduceEq,
      ↓reduceIte]
    ring
  | 1, 0 =>
    simp only [Fin.sum_univ_two, metricInv, Matrix.of_apply, metricDet, hsym, Fin.reduceEq,
      ↓reduceIte]
    ring
  | 1, 1 =>
    simp only [Fin.sum_univ_two, metricInv, Matrix.of_apply, metricDet, hsym, ↓reduceIte]
    have : g x 1 0 * (-g x 1 0 / (g x 0 0 * g x 1 1 - g x 1 0 * g x 1 0)) +
        g x 1 1 * (g x 0 0 / (g x 0 0 * g x 1 1 - g x 1 0 * g x 1 0)) =
        (g x 0 0 * g x 1 1 - g x 1 0 ^ 2) / (g x 0 0 * g x 1 1 - g x 1 0 ^ 2) := by ring
    rw [this, div_self hD]

lemma partialDeriv_add {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 2) :
    partialDeriv i (fun y => f₁ y + f₂ y) x = partialDeriv i f₁ x + partialDeriv i f₂ x := by
  simp only [partialDeriv, fderiv_fun_add h₁ h₂, add_apply]

lemma partialDeriv_sub {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 2) :
    partialDeriv i (fun y => f₁ y - f₂ y) x = partialDeriv i f₁ x - partialDeriv i f₂ x := by
  simp only [partialDeriv, fderiv_fun_sub h₁ h₂, sub_apply]

lemma partialDeriv_mul {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 2) :
    partialDeriv i (fun y => f₁ y * f₂ y) x =
      partialDeriv i f₁ x * f₂ x + f₁ x * partialDeriv i f₂ x := by
  simp only [partialDeriv, fderiv_fun_mul h₁ h₂, add_apply, smul_apply, smul_eq_mul]
  ring

lemma partialDeriv_const (c : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    partialDeriv i (fun _ => c) x = 0 := by
  simp [partialDeriv]

lemma partialDeriv_congr_nhds {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h : f₁ =ᶠ[𝓝 x] f₂) (i : Fin 2) :
    partialDeriv i f₁ x = partialDeriv i f₂ x := by
  simp only [partialDeriv, h.fderiv_eq]

lemma partialDeriv_comm {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    partialDeriv 0 (partialDeriv 1 f) x = partialDeriv 1 (partialDeriv 0 f) x := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have hclm : ∀ (e : Fin 2 → ℝ),
      fderiv ℝ (fun y => fderiv ℝ f y e) x =
      (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ f) x) := by
    intro e
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
  unfold partialDeriv
  rw [hclm (Pi.single 1 1), hclm (Pi.single 0 1)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsym (Pi.single 0 1) (Pi.single 1 1)

lemma partialDeriv_contDiffOn {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (i : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partialDeriv i f) U := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp_contDiffOn hfd)

lemma christoffelLower_symm {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U) (k i j : Fin 2) :
    christoffelLower g x k i j = christoffelLower g x k j i := by
  simp only [christoffelLower]
  have hEq : (fun y => g y i j) =ᶠ[𝓝 x] (fun y => g y j i) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => hg.2.1 y hy i j)
  rw [partialDeriv_congr_nhds hEq k]
  ring

lemma christoffelUpper_symm {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U) (k i j : Fin 2) :
    christoffelUpper g x k i j = christoffelUpper g x k j i := by
  simp only [christoffelUpper]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [christoffelLower_symm hU hg hx l i j]

lemma g_mul_christoffelUpper {U : Set (Fin 2 → ℝ)}
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U) (l i j : Fin 2) :
    ∑ k : Fin 2, g x l k * christoffelUpper g x k i j = christoffelLower g x l i j := by
  simp only [christoffelUpper, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m : Fin 2,
      ∑ k : Fin 2, g x l k * (metricInv g x k m * christoffelLower g x m i j) =
      (if l = m then 1 else 0) * christoffelLower g x m i j := by
    intro m
    calc ∑ k : Fin 2, g x l k * (metricInv g x k m * christoffelLower g x m i j)
        = (∑ k : Fin 2, g x l k * metricInv g x k m) * christoffelLower g x m i j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (if l = m then 1 else 0) * christoffelLower g x m i j := by
            rw [metric_mul_inv hg hx l m]
  simp_rw [hterm]
  simp

lemma metricDet_contDiffOn {U : Set (Fin 2 → ℝ)}
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (metricDet g) U :=
  ((hg.1 0 0).mul (hg.1 1 1)).sub ((hg.1 0 1).mul (hg.1 1 0))

lemma metricInv_contDiffOn {U : Set (Fin 2 → ℝ)}
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) (i j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => metricInv g x i j) U := by
  have hD := metricDet_contDiffOn hg
  have hDne : ∀ x ∈ U, metricDet g x ≠ 0 := fun x hx => (metricDet_pos hg hx).ne'
  fin_cases i <;> fin_cases j
  · exact (hg.1 1 1).div hD hDne
  · exact (hg.1 0 1).neg.div hD hDne
  · exact (hg.1 1 0).neg.div hD hDne
  · exact (hg.1 0 0).div hD hDne

lemma christoffelLower_contDiffOn {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) (k i j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffelLower g x k i j) U := by
  unfold christoffelLower
  exact contDiffOn_const.mul
    (((partialDeriv_contDiffOn hU (hg.1 k j) i).add
      (partialDeriv_contDiffOn hU (hg.1 k i) j)).sub
      (partialDeriv_contDiffOn hU (hg.1 i j) k))

lemma christoffelUpper_contDiffOn {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) (k i j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffelUpper g x k i j) U := by
  unfold christoffelUpper
  refine ContDiffOn.sum fun l _ =>
    (metricInv_contDiffOn hg k l).mul (christoffelLower_contDiffOn hU hg l i j)

lemma covDeriv_contDiffOn {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g)
    {X Y : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hX : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => X x i) U)
    (hY : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Y x i) U) (k : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDeriv g X Y x k) U := by
  unfold covDeriv
  refine (ContDiffOn.sum fun i _ => (hX i).mul (partialDeriv_contDiffOn hU (hY k) i)).add ?_
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((christoffelUpper_contDiffOn hU hg k i j).mul (hX i)).mul (hY j)

lemma fderiv_apply_eq_sum {f : (Fin 2 → ℝ) → ℝ} {x v : Fin 2 → ℝ} :
    fderiv ℝ f x v = ∑ i : Fin 2, v i * partialDeriv i f x := by
  have hvec : v = v 0 • Pi.single (0 : Fin 2) (1 : ℝ) +
      v 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_two, partialDeriv]

lemma dirDeriv_comp_curve {f : (Fin 2 → ℝ) → ℝ} {γ : ℝ → Fin 2 → ℝ} {X : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {t : ℝ} (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ (X (γ t)) t) :
    HasDerivAt (fun s => f (γ s)) (dirDeriv X f (γ t)) t := by
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt t hγ
  have heq : fderiv ℝ f (γ t) (X (γ t)) = dirDeriv X f (γ t) := by
    rw [fderiv_apply_eq_sum]; rfl
  simpa only [Function.comp_def, heq] using hcomp

lemma covDeriv_metric_compat {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g)
    {X Y Z : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hY : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Y y i) U)
    (hZ : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y i) U)
    {x : Fin 2 → ℝ} (hx : x ∈ U) :
    dirDeriv X (fun y => gInner g y (Y y) (Z y)) x =
      gInner g x (covDeriv g X Y x) (Z x) + gInner g x (Y x) (covDeriv g X Z x) := by
  have hgd : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    ((hg.1 a b).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hYd : ∀ a, DifferentiableAt ℝ (fun y => Y y a) x := fun a =>
    ((hY a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hZd : ∀ a, DifferentiableAt ℝ (fun y => Z y a) x := fun a =>
    ((hZ a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  -- Express g(∇_X Y, Z) using christoffelLower
  have hcov_pair : ∀ (A B : (Fin 2 → ℝ) → Fin 2 → ℝ),
      gInner g x (covDeriv g X A x) (B x) =
      ∑ l : Fin 2, ∑ k : Fin 2, ∑ i : Fin 2,
        g x l k * X x i * partialDeriv i (fun y => A y k) x * B x l +
      ∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        christoffelLower g x l i j * X x i * A x j * B x l := by
    intro A B
    have h1 : gInner g x (covDeriv g X A x) (B x) =
        ∑ l : Fin 2, (∑ k : Fin 2, g x l k * covDeriv g X A x k) * B x l := by
      simp only [gInner, Fin.sum_univ_two, hg.2.1 x hx 0 1]; ring
    rw [h1]
    have h2 : ∀ l : Fin 2, ∑ k : Fin 2, g x l k * covDeriv g X A x k =
        (∑ k : Fin 2, ∑ i : Fin 2, g x l k * X x i * partialDeriv i (fun y => A y k) x) +
        (∑ i : Fin 2, ∑ j : Fin 2, christoffelLower g x l i j * X x i * A x j) := by
      intro l
      simp only [covDeriv, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · calc ∑ k : Fin 2, g x l k * ∑ i : Fin 2, ∑ j : Fin 2,
                christoffelUpper g x k i j * X x i * A x j
            = ∑ i : Fin 2, ∑ j : Fin 2,
                (∑ k : Fin 2, g x l k * christoffelUpper g x k i j) * X x i * A x j := by
                simp only [Fin.sum_univ_two]; ring
          _ = ∑ i : Fin 2, ∑ j : Fin 2, christoffelLower g x l i j * X x i * A x j := by
                simp_rw [g_mul_christoffelUpper hg hx]
    simp_rw [h2, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hcov_pair Y Z, gInner_symm hg hx (Y x) (covDeriv g X Z x), hcov_pair Z Y]
  -- Expand LHS using product rule
  have hLHS : dirDeriv X (fun y => gInner g y (Y y) (Z y)) x =
      ∑ i : Fin 2, X x i * ∑ a : Fin 2, ∑ b : Fin 2,
        (partialDeriv i (fun y => g y a b) x * Y x a * Z x b +
         g x a b * partialDeriv i (fun y => Y y a) x * Z x b +
         g x a b * Y x a * partialDeriv i (fun y => Z y b) x) := by
    simp only [dirDeriv]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have ht : ∀ a b, partialDeriv i (fun y => g y a b * Y y a * Z y b) x =
        partialDeriv i (fun y => g y a b) x * Y x a * Z x b +
        g x a b * partialDeriv i (fun y => Y y a) x * Z x b +
        g x a b * Y x a * partialDeriv i (fun y => Z y b) x := by
      intro a b
      rw [partialDeriv_mul ((hgd a b).fun_mul (hYd a)) (hZd b),
        partialDeriv_mul (hgd a b) (hYd a)]
      ring
    simp only [gInner, Fin.sum_univ_two]
    rw [partialDeriv_add
          ((((hgd 0 0).fun_mul (hYd 0)).fun_mul (hZd 0)).fun_add
            (((hgd 0 1).fun_mul (hYd 0)).fun_mul (hZd 1)))
          ((((hgd 1 0).fun_mul (hYd 1)).fun_mul (hZd 0)).fun_add
            (((hgd 1 1).fun_mul (hYd 1)).fun_mul (hZd 1))),
        partialDeriv_add (((hgd 0 0).fun_mul (hYd 0)).fun_mul (hZd 0))
          (((hgd 0 1).fun_mul (hYd 0)).fun_mul (hZd 1)),
        partialDeriv_add (((hgd 1 0).fun_mul (hYd 1)).fun_mul (hZd 0))
          (((hgd 1 1).fun_mul (hYd 1)).fun_mul (hZd 1)),
        ht 0 0, ht 0 1, ht 1 0, ht 1 1]
  rw [hLHS]
  -- Symmetry of partial derivatives of g_{01} and g_{10}
  have hdg01 : ∀ i : Fin 2, partialDeriv i (fun y => g y 0 1) x =
      partialDeriv i (fun y => g y 1 0) x := fun i =>
    partialDeriv_congr_nhds (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hg.2.1 y hy 0 1) i
  simp only [Fin.sum_univ_two, christoffelLower, hg.2.1 x hx 0 1, hdg01 0, hdg01 1]
  ring

lemma covDeriv_torsion_free {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) (X Y : (Fin 2 → ℝ) → Fin 2 → ℝ)
    {x : Fin 2 → ℝ} (hx : x ∈ U) (k : Fin 2) :
    covDeriv g X Y x k - covDeriv g Y X x k = lieBracket X Y x k := by
  simp only [covDeriv, lieBracket, Fin.sum_univ_two, christoffelUpper_symm hU hg hx k 0 1]
  ring

lemma covDeriv_curv_identity {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g)
    {X Y Z : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hX : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => X y i) U)
    (hY : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Y y i) U)
    (hZ : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z y i) U)
    {x : Fin 2 → ℝ} (hx : x ∈ U) (k : Fin 2) :
    covDeriv g X (covDeriv g Y Z) x k -
    covDeriv g Y (covDeriv g X Z) x k -
    covDeriv g (lieBracket X Y) Z x k =
      ∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        riemannUpper g x k l i j * Z x l * X x i * Y x j := by
  have hXd : ∀ a, DifferentiableAt ℝ (fun y => X y a) x := fun a =>
    ((hX a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hYd : ∀ a, DifferentiableAt ℝ (fun y => Y y a) x := fun a =>
    ((hY a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hZd : ∀ a, DifferentiableAt ℝ (fun y => Z y a) x := fun a =>
    ((hZ a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdZd : ∀ a b, DifferentiableAt ℝ (partialDeriv a (fun y => Z y b)) x := fun a b =>
    ((partialDeriv_contDiffOn hU (hZ b) a).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hGd : ∀ a b c, DifferentiableAt ℝ (fun y => christoffelUpper g y a b c) x := fun a b c =>
    ((christoffelUpper_contDiffOn hU hg a b c).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hZcomm : partialDeriv 0 (partialDeriv 1 (fun y => Z y k)) x =
      partialDeriv 1 (partialDeriv 0 (fun y => Z y k)) x :=
    partialDeriv_comm (((hZ k).contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top))
  -- Expand partial derivative of covDeriv g A Z · k
  have hd_cov : ∀ (A : (Fin 2 → ℝ) → Fin 2 → ℝ),
      (∀ a, DifferentiableAt ℝ (fun y => A y a) x) → ∀ p : Fin 2,
      partialDeriv p (fun y => covDeriv g A Z y k) x =
        (partialDeriv p (fun y => A y 0) x * partialDeriv 0 (fun y => Z y k) x +
         A x 0 * partialDeriv p (partialDeriv 0 (fun y => Z y k)) x) +
        (partialDeriv p (fun y => A y 1) x * partialDeriv 1 (fun y => Z y k) x +
         A x 1 * partialDeriv p (partialDeriv 1 (fun y => Z y k)) x) +
        ((partialDeriv p (fun y => christoffelUpper g y k 0 0) x * A x 0 +
          christoffelUpper g x k 0 0 * partialDeriv p (fun y => A y 0) x) * Z x 0 +
         christoffelUpper g x k 0 0 * A x 0 * partialDeriv p (fun y => Z y 0) x) +
        ((partialDeriv p (fun y => christoffelUpper g y k 0 1) x * A x 0 +
          christoffelUpper g x k 0 1 * partialDeriv p (fun y => A y 0) x) * Z x 1 +
         christoffelUpper g x k 0 1 * A x 0 * partialDeriv p (fun y => Z y 1) x) +
        ((partialDeriv p (fun y => christoffelUpper g y k 1 0) x * A x 1 +
          christoffelUpper g x k 1 0 * partialDeriv p (fun y => A y 1) x) * Z x 0 +
         christoffelUpper g x k 1 0 * A x 1 * partialDeriv p (fun y => Z y 0) x) +
        ((partialDeriv p (fun y => christoffelUpper g y k 1 1) x * A x 1 +
          christoffelUpper g x k 1 1 * partialDeriv p (fun y => A y 1) x) * Z x 1 +
         christoffelUpper g x k 1 1 * A x 1 * partialDeriv p (fun y => Z y 1) x) := by
    intro A hAd p
    have hterm : ∀ i j,
        partialDeriv p (fun y => christoffelUpper g y k i j * A y i * Z y j) x =
        (partialDeriv p (fun y => christoffelUpper g y k i j) x * A x i +
         christoffelUpper g x k i j * partialDeriv p (fun y => A y i) x) * Z x j +
        christoffelUpper g x k i j * A x i * partialDeriv p (fun y => Z y j) x := by
      intro i j
      rw [partialDeriv_mul ((hGd k i j).fun_mul (hAd i)) (hZd j),
        partialDeriv_mul (hGd k i j) (hAd i)]
    simp only [covDeriv, Fin.sum_univ_two]
    rw [partialDeriv_add
          (((hAd 0).fun_mul (hdZd 0 k)).fun_add ((hAd 1).fun_mul (hdZd 1 k)))
          (((((hGd k 0 0).fun_mul (hAd 0)).fun_mul (hZd 0)).fun_add
            (((hGd k 0 1).fun_mul (hAd 0)).fun_mul (hZd 1))).fun_add
            ((((hGd k 1 0).fun_mul (hAd 1)).fun_mul (hZd 0)).fun_add
              (((hGd k 1 1).fun_mul (hAd 1)).fun_mul (hZd 1)))),
        partialDeriv_add ((hAd 0).fun_mul (hdZd 0 k)) ((hAd 1).fun_mul (hdZd 1 k)),
        partialDeriv_add
          ((((hGd k 0 0).fun_mul (hAd 0)).fun_mul (hZd 0)).fun_add
            (((hGd k 0 1).fun_mul (hAd 0)).fun_mul (hZd 1)))
          ((((hGd k 1 0).fun_mul (hAd 1)).fun_mul (hZd 0)).fun_add
            (((hGd k 1 1).fun_mul (hAd 1)).fun_mul (hZd 1))),
        partialDeriv_add (((hGd k 0 0).fun_mul (hAd 0)).fun_mul (hZd 0))
          (((hGd k 0 1).fun_mul (hAd 0)).fun_mul (hZd 1)),
        partialDeriv_add (((hGd k 1 0).fun_mul (hAd 1)).fun_mul (hZd 0))
          (((hGd k 1 1).fun_mul (hAd 1)).fun_mul (hZd 1)),
        partialDeriv_mul (hAd 0) (hdZd 0 k),
        partialDeriv_mul (hAd 1) (hdZd 1 k),
        hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
    ring
  conv_lhs =>
    rw [covDeriv, covDeriv, covDeriv]
    simp only [Fin.sum_univ_two]
    rw [hd_cov Y hYd 0, hd_cov Y hYd 1, hd_cov X hXd 0, hd_cov X hXd 1]
  simp only [covDeriv, lieBracket, riemannUpper, Fin.sum_univ_two, hZcomm]
  ring

lemma riemannLower_skew {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U) (a b : Fin 2) :
    (∑ k : Fin 2, g x b k * riemannUpper g x k a 0 1) +
    (∑ k : Fin 2, g x a k * riemannUpper g x k b 0 1) = 0 := by
  let E : Fin 2 → (Fin 2 → ℝ) → Fin 2 → ℝ := fun idx _ => Pi.single idx (1 : ℝ)
  have hE_cd : ∀ idx i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => E idx y i) U := fun _ _ => contDiffOn_const
  have hE_br : ∀ y, lieBracket (E 0) (E 1) y = 0 := by
    intro y; ext k; simp [lieBracket, E, partialDeriv_const]
  have hdir_E : ∀ idx (f : (Fin 2 → ℝ) → ℝ) y, dirDeriv (E idx) f y = partialDeriv idx f y := by
    intro idx f y
    fin_cases idx <;> simp [dirDeriv, E, Pi.single_apply]
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => gInner g y (E a y) (E b y)) U := by
    unfold gInner
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((hg.1 i j).mul (hE_cd a i)).mul (hE_cd b j)
  have hcomm : partialDeriv 0 (partialDeriv 1 (fun y => gInner g y (E a y) (E b y))) x -
      partialDeriv 1 (partialDeriv 0 (fun y => gInner g y (E a y) (E b y))) x = 0 := by
    rw [partialDeriv_comm ((hg_cd.contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)),
      sub_self]
  have hstep : ∀ i j : Fin 2,
      partialDeriv i (partialDeriv j (fun y => gInner g y (E a y) (E b y))) x =
      gInner g x (covDeriv g (E i) (covDeriv g (E j) (E a)) x) (E b x) +
      gInner g x (covDeriv g (E j) (E a) x) (covDeriv g (E i) (E b) x) +
      gInner g x (covDeriv g (E i) (E a) x) (covDeriv g (E j) (E b) x) +
      gInner g x (E a x) (covDeriv g (E i) (covDeriv g (E j) (E b)) x) := by
    intro i j
    have heq : partialDeriv j (fun y => gInner g y (E a y) (E b y)) =ᶠ[𝓝 x]
        fun y => gInner g y (covDeriv g (E j) (E a) y) (E b y) +
                 gInner g y (E a y) (covDeriv g (E j) (E b) y) := by
      refine Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ?_
      rw [← hdir_E j _ y]
      exact covDeriv_metric_compat hU hg (hE_cd a) (hE_cd b) hy
    rw [partialDeriv_congr_nhds heq i]
    have h1_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => gInner g y (covDeriv g (E j) (E a) y) (E b y)) U := by
      unfold gInner
      refine ContDiffOn.sum fun r _ => ContDiffOn.sum fun s _ =>
        ((hg.1 r s).mul (covDeriv_contDiffOn hU hg (hE_cd j) (hE_cd a) r)).mul (hE_cd b s)
    have h2_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => gInner g y (E a y) (covDeriv g (E j) (E b) y)) U := by
      unfold gInner
      refine ContDiffOn.sum fun r _ => ContDiffOn.sum fun s _ =>
        ((hg.1 r s).mul (hE_cd a r)).mul (covDeriv_contDiffOn hU hg (hE_cd j) (hE_cd b) s)
    rw [partialDeriv_add
          ((h1_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
          ((h2_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)),
        ← hdir_E i _ x, ← hdir_E i _ x,
        covDeriv_metric_compat hU hg (covDeriv_contDiffOn hU hg (hE_cd j) (hE_cd a)) (hE_cd b) hx,
        covDeriv_metric_compat hU hg (hE_cd a) (covDeriv_contDiffOn hU hg (hE_cd j) (hE_cd b)) hx]
    ring
  rw [hstep 0 1, hstep 1 0] at hcomm
  -- Pair terms with curvature identity
  have hcurv : ∀ c : Fin 2, ∀ k : Fin 2,
      covDeriv g (E 0) (covDeriv g (E 1) (E c)) x k -
      covDeriv g (E 1) (covDeriv g (E 0) (E c)) x k =
      riemannUpper g x k c 0 1 := by
    intro c k
    have hc := covDeriv_curv_identity hU hg (hE_cd 0) (hE_cd 1) (hE_cd c) hx k
    have hzero : covDeriv g (lieBracket (E 0) (E 1)) (E c) x k = 0 := by
      simp [covDeriv, hE_br]
    rw [hzero, sub_zero] at hc
    rw [hc]
    have hskew : ∀ l : Fin 2, riemannUpper g x k l 0 0 = 0 ∧ riemannUpper g x k l 1 1 = 0 ∧
        riemannUpper g x k l 1 0 = -riemannUpper g x k l 0 1 := by
      intro l; refine ⟨by simp [riemannUpper], by simp [riemannUpper], by simp [riemannUpper]; ring⟩
    fin_cases c <;> simp [E, Pi.single_apply]
  have hpair1 : gInner g x (covDeriv g (E 0) (covDeriv g (E 1) (E a)) x) (E b x) -
      gInner g x (covDeriv g (E 1) (covDeriv g (E 0) (E a)) x) (E b x) =
      ∑ k : Fin 2, g x b k * riemannUpper g x k a 0 1 := by
    have h1 : ∀ u v : Fin 2 → ℝ,
        gInner g x u (E b x) - gInner g x v (E b x) =
        ∑ k : Fin 2, g x b k * (u k - v k) := by
      intro u v
      fin_cases b <;> simp [gInner, E, Fin.sum_univ_two, Pi.single_apply, hg.2.1 x hx 0 1] <;> ring
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => by rw [hcurv a k]
  have hpair2 : gInner g x (E a x) (covDeriv g (E 0) (covDeriv g (E 1) (E b)) x) -
      gInner g x (E a x) (covDeriv g (E 1) (covDeriv g (E 0) (E b)) x) =
      ∑ k : Fin 2, g x a k * riemannUpper g x k b 0 1 := by
    have h1 : ∀ u v : Fin 2 → ℝ,
        gInner g x (E a x) u - gInner g x (E a x) v =
        ∑ k : Fin 2, g x a k * (u k - v k) := by
      intro u v
      fin_cases a <;> simp [gInner, E, Fin.sum_univ_two, Pi.single_apply] <;> ring
    rw [h1]
    refine Finset.sum_congr rfl fun k _ => by rw [hcurv b k]
  have hsym1 := gInner_symm hg hx (covDeriv g (E 1) (E a) x) (covDeriv g (E 0) (E b) x)
  have hsym2 := gInner_symm hg hx (covDeriv g (E 0) (E a) x) (covDeriv g (E 1) (E b) x)
  linarith

lemma gInner_curv_eq_K {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U g) {x : Fin 2 → ℝ} (hx : x ∈ U)
    (u v : Fin 2 → ℝ) :
    gInner g x
      (fun k => ∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        riemannUpper g x k l i j * v l * u i * v j) u =
      (u 0 * v 1 - u 1 * v 0) ^ 2 * (metricDet g x * gaussianCurvature g x) := by
  have hR00 : ∑ k : Fin 2, g x 0 k * riemannUpper g x k 0 0 1 = 0 := by
    have := riemannLower_skew hU hg hx 0 0; linarith
  have hR11 : ∑ k : Fin 2, g x 1 k * riemannUpper g x k 1 0 1 = 0 := by
    have := riemannLower_skew hU hg hx 1 1; linarith
  have hR10 : ∑ k : Fin 2, g x 1 k * riemannUpper g x k 0 0 1 =
      -(∑ k : Fin 2, g x 0 k * riemannUpper g x k 1 0 1) := by
    have := riemannLower_skew hU hg hx 0 1; linarith
  have hskew_ij : ∀ k l : Fin 2,
      riemannUpper g x k l 0 0 = 0 ∧
      riemannUpper g x k l 1 1 = 0 ∧
      riemannUpper g x k l 1 0 = -riemannUpper g x k l 0 1 := by
    intro k l; refine ⟨by simp [riemannUpper], by simp [riemannUpper], by simp [riemannUpper]; ring⟩
  have hDne : metricDet g x ≠ 0 := (metricDet_pos hg hx).ne'
  have hK : metricDet g x * gaussianCurvature g x =
      ∑ k : Fin 2, g x 0 k * riemannUpper g x k 1 0 1 := by
    simp only [gaussianCurvature]; field_simp [hDne]
  rw [hK]
  simp only [gInner, Fin.sum_univ_two, hg.2.1 x hx 0 1,
    (hskew_ij 0 0).1, (hskew_ij 0 0).2.1, (hskew_ij 0 0).2.2,
    (hskew_ij 0 1).1, (hskew_ij 0 1).2.1, (hskew_ij 0 1).2.2,
    (hskew_ij 1 0).1, (hskew_ij 1 0).2.1, (hskew_ij 1 0).2.2,
    (hskew_ij 1 1).1, (hskew_ij 1 1).2.1, (hskew_ij 1 1).2.2]
  simp only [Fin.sum_univ_two, hg.2.1 x hx 0 1] at hR00 hR11 hR10
  linear_combination
    (u 0 * v 1 - u 1 * v 0) * (u 0 * v 0) * hR00 +
    (u 0 * v 1 - u 1 * v 0) * (u 1 * v 1) * hR11 +
    (u 0 * v 1 - u 1 * v 0) * (u 1 * v 0) * hR10

/-! ### Section 4: Orthonormal frame `(T, N)` and geodesic equation `∇_T T = 0` on `Δ₀` -/

noncomputable def speedSq (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) : ℝ :=
  gInner g p (X₀ p) (X₀ p)

noncomputable def unitT (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (1 / Real.sqrt (speedSq g p)) • X₀ p

noncomputable def unitOmega (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (p : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  ∑ j : Fin 2, g p i j * unitT g p j

noncomputable def unitN (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(unitOmega g p 1) / Real.sqrt (metricDet g p),
    unitOmega g p 0 / Real.sqrt (metricDet g p)]

lemma speedSq_pos {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g) {p : Fin 2 → ℝ} (hp : p ∈ U₀) :
    0 < speedSq g p :=
  hg.2.2 p hp (X₀ p) (X₀_ne_zero_of_mem_U₀ hp)

lemma unitT_contDiffOn {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g) (i : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => unitT g p i) U₀ := by
  have hX : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => X₀ p j) U₀ := fun j =>
    (contDiff_pi.mp X₀_contDiff j).contDiffOn
  have hsq : ContDiffOn ℝ (⊤ : ℕ∞) (speedSq g) U₀ := by
    unfold speedSq gInner
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((hg.1 a b).mul (hX a)).mul (hX b)
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (speedSq g p)) U₀ :=
    ContDiffOn.sqrt hsq fun p hp => (speedSq_pos hg hp).ne'
  exact (contDiffOn_const.div hsqrt fun p hp => (Real.sqrt_pos.mpr (speedSq_pos hg hp)).ne').mul
    (hX i)

lemma unitN_contDiffOn {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g) (i : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => unitN g p i) U₀ := by
  have hω : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (fun p => unitOmega g p a) U₀ := fun a =>
    ContDiffOn.sum fun b _ => (hg.1 a b).mul (unitT_contDiffOn hg b)
  have hsD : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (metricDet g p)) U₀ :=
    ContDiffOn.sqrt (metricDet_contDiffOn hg) fun p hp => (metricDet_pos hg hp).ne'
  have hsDne : ∀ p ∈ U₀, Real.sqrt (metricDet g p) ≠ 0 := fun p hp =>
    (Real.sqrt_pos.mpr (metricDet_pos hg hp)).ne'
  fin_cases i
  · exact (hω 1).neg.div hsD hsDne
  · exact (hω 0).div hsD hsDne

lemma frame_orthonormal {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g) {p : Fin 2 → ℝ} (hp : p ∈ U₀) :
    gInner g p (unitT g p) (unitT g p) = 1 ∧
    gInner g p (unitN g p) (unitN g p) = 1 ∧
    gInner g p (unitT g p) (unitN g p) = 0 ∧
    unitT g p 0 * unitN g p 1 - unitT g p 1 * unitN g p 0 = 1 / Real.sqrt (metricDet g p) := by
  have hsp := speedSq_pos hg hp
  have hD := metricDet_pos hg hp
  have hTT : gInner g p (unitT g p) (unitT g p) = 1 := by
    rw [unitT, gInner_smul_left, gInner_smul_right]
    change (1 / Real.sqrt (speedSq g p)) * ((1 / Real.sqrt (speedSq g p)) * speedSq g p) = 1
    have hsq : Real.sqrt (speedSq g p) * Real.sqrt (speedSq g p) = speedSq g p :=
      Real.mul_self_sqrt hsp.le
    have hne : Real.sqrt (speedSq g p) ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
    field_simp [hne]; linarith
  have hωT : unitOmega g p 0 * unitT g p 0 + unitOmega g p 1 * unitT g p 1 = 1 := by
    rw [← hTT]
    simp only [gInner, unitOmega, Fin.sum_univ_two, hg.2.1 p hp 0 1]; ring
  have hsD_ne : Real.sqrt (metricDet g p) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsD_sq : Real.sqrt (metricDet g p) ^ 2 = metricDet g p := Real.sq_sqrt hD.le
  have hTN : gInner g p (unitT g p) (unitN g p) = 0 := by
    simp only [gInner, unitN, unitOmega, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hg.2.1 p hp 0 1]
    field_simp [hsD_ne]; ring
  have hdet : unitT g p 0 * unitN g p 1 - unitT g p 1 * unitN g p 0 =
      1 / Real.sqrt (metricDet g p) := by
    simp only [unitN, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hsD_ne]; linarith
  have hNN : gInner g p (unitN g p) (unitN g p) = 1 := by
    have hsym := hg.2.1 p hp 0 1
    simp only [gInner, unitN, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hsym]
    have hnum : unitOmega g p 1 * (g p 0 0 * unitOmega g p 1 + -(g p 1 0 * unitOmega g p 0)) +
        unitOmega g p 0 * (-(unitOmega g p 1 * g p 1 0) + unitOmega g p 0 * g p 1 1) =
        metricDet g p * gInner g p (unitT g p) (unitT g p) := by
      simp only [metricDet, gInner, unitOmega, Fin.sum_univ_two, hsym]; ring
    field_simp [hsD_ne]
    rw [hnum, hTT, mul_one, hsD_sq]
  exact ⟨hTT, hNN, hTN, hdet⟩

lemma expand_in_frame {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g) {p : Fin 2 → ℝ} (hp : p ∈ U₀) (w : Fin 2 → ℝ) :
    w = gInner g p w (unitT g p) • unitT g p + gInner g p w (unitN g p) • unitN g p := by
  have ⟨hTT, hNN, hTN, hdet⟩ := frame_orthonormal hg hp
  have hDne : Real.sqrt (metricDet g p) ≠ 0 := (Real.sqrt_pos.mpr (metricDet_pos hg hp)).ne'
  set d := w - (gInner g p w (unitT g p) • unitT g p + gInner g p w (unitN g p) • unitN g p)
  have hdT : gInner g p d (unitT g p) = 0 := by
    have h1 : gInner g p d (unitT g p) = gInner g p w (unitT g p) -
        (gInner g p w (unitT g p) * gInner g p (unitT g p) (unitT g p) +
         gInner g p w (unitN g p) * gInner g p (unitN g p) (unitT g p)) := by
      simp only [d, gInner, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, hTT, gInner_symm hg hp (unitN g p) (unitT g p), hTN]; ring
  have hdN : gInner g p d (unitN g p) = 0 := by
    have h1 : gInner g p d (unitN g p) = gInner g p w (unitN g p) -
        (gInner g p w (unitT g p) * gInner g p (unitT g p) (unitN g p) +
         gInner g p w (unitN g p) * gInner g p (unitN g p) (unitN g p)) := by
      simp only [d, gInner, Fin.sum_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, hTN, hNN]; ring
  -- Since (T, N) is linearly independent (det = 1/√D ≠ 0), d = a•T + b•N gives g(d, d) = 0 ⇒ d = 0
  have hd_zero : d = 0 := by
    have hlin : ∃ a b : ℝ, d = a • unitT g p + b • unitN g p := by
      refine ⟨Real.sqrt (metricDet g p) * (d 0 * unitN g p 1 - d 1 * unitN g p 0),
              Real.sqrt (metricDet g p) * (unitT g p 0 * d 1 - unitT g p 1 * d 0), ?_⟩
      ext i
      have hdet' : Real.sqrt (metricDet g p) *
          (unitT g p 0 * unitN g p 1 - unitT g p 1 * unitN g p 0) = 1 := by
        rw [hdet, mul_one_div_cancel hDne]
      match i with
      | 0 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination d 0 * hdet'.symm
      | 1 =>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination d 1 * hdet'.symm
    obtain ⟨a, b, hab⟩ := hlin
    by_contra hne
    have hpos := hg.2.2 p hp d hne
    have hzero : gInner g p d d = 0 := by
      calc gInner g p d d
          = gInner g p (a • unitT g p + b • unitN g p) d := by rw [← hab]
        _ = a * gInner g p (unitT g p) d + b * gInner g p (unitN g p) d := by
            rw [gInner_add_left, gInner_smul_left, gInner_smul_left]
        _ = 0 := by
            rw [gInner_symm hg hp (unitT g p) d, gInner_symm hg hp (unitN g p) d, hdT, hdN]
            ring
    exact (ne_of_gt hpos) hzero
  exact sub_eq_zero.mp hd_zero

/-- From the local geodesic reparametrization hypothesis on closed orbits, `∇_T T = 0` on `Δ₀`. -/
lemma covDeriv_T_T_eq_zero {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g)
    (hgeo : ∀ γ : ℝ → Fin 2 → ℝ,
      IsClosedOrbit P₀ Q₀ γ → (∀ t : ℝ, γ t ∈ U₀) →
      ∀ t₀ : ℝ, ∃ (ε : ℝ) (τ : ℝ → ℝ),
        0 < ε ∧ ContDiffOn ℝ 2 τ (Ioo (-ε) ε) ∧ τ 0 = t₀ ∧
        (∀ s ∈ Ioo (-ε) ε, deriv τ s ≠ 0) ∧
        IsGeodesicOn U₀ g (γ ∘ τ) (Ioo (-ε) ε))
    {p : Fin 2 → ℝ} (hp : p ∈ Δ₀) :
    covDeriv g (unitT g) (unitT g) p = 0 := by
  have ⟨hh0, hh1⟩ := H₀_bounds hp
  obtain ⟨γ, hγ_orb, hγ_Δ₀, hγ_hit⟩ := exists_closedOrbit_level hh0 hh1
  obtain ⟨θ, hθ⟩ := point_on_orbitCurve hp
  obtain ⟨t₀, ht₀⟩ := hγ_hit θ
  have hγt₀ : γ t₀ = p := by rw [ht₀, hθ]
  obtain ⟨ε, τ, hε, hτ_cd, hτ0, hτ'_ne, hgc_cd, hgc_U, hgc_eq⟩ :=
    hgeo γ hγ_orb (fun t => Δ₀_subset_U₀ (hγ_Δ₀ t)) t₀
  set c := γ ∘ τ
  have hc0 : c 0 = p := by simp [c, hτ0, hγt₀]
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  -- For every s ∈ (-ε, ε), c'(s) = τ'(s) • X₀(c(s))
  have hc_deriv : ∀ s ∈ Ioo (-ε) ε, HasDerivAt c (deriv τ s • X₀ (c s)) s := by
    intro s hs
    have hτd : HasDerivAt τ (deriv τ s) s :=
      ((hτ_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    exact (hγ_orb.2.1 (τ s)).scomp s hτd
  have hc_deriv_comp : ∀ s ∈ Ioo (-ε) ε, ∀ j : Fin 2,
      deriv (fun u => c u j) s = deriv τ s * X₀ (c s) j := by
    intro s hs j
    exact ((hasDerivAt_pi.mp (hc_deriv s hs)) j).deriv
  -- Speed squared E(s) = g(c(s))(c'(s), c'(s)) has zero derivative on (-ε, ε)
  let E : ℝ → ℝ := fun s => gInner g (c s) (fun j => deriv (fun u => c u j) s)
      (fun j => deriv (fun u => c u j) s)
  have hE_deriv : ∀ s ∈ Ioo (-ε) ε, HasDerivAt E 0 s := by
    intro s hs
    have hcd_j : ∀ j : Fin 2, ContDiffOn ℝ 2 (fun u => c u j) (Ioo (-ε) ε) := fun j =>
      (contDiffOn_pi.mp hgc_cd) j
    have h1d : ∀ j : Fin 2, HasDerivAt (fun u => c u j) (deriv (fun u => c u j) s) s := fun j =>
      (((hcd_j j).contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have h2d : ∀ j : Fin 2, HasDerivAt (fun u => deriv (fun w => c w j) u)
        (iteratedDeriv 2 (fun u => c u j) s) s := by
      intro j
      have hd1 : ContDiffAt ℝ 1 (deriv (fun u => c u j)) s :=
        ((hcd_j j).deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hs)
      have hhas := (hd1.differentiableAt (by norm_num)).hasDerivAt
      have heq : deriv (deriv fun u => c u j) s = iteratedDeriv 2 (fun u => c u j) s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rwa [heq] at hhas
    have hgc_d : ∀ i j : Fin 2,
        HasDerivAt (fun u => g (c u) i j)
          (∑ k : Fin 2, deriv (fun u => c u k) s * partialDeriv k (fun y => g y i j) (c s)) s := by
      intro i j
      have hgd : DifferentiableAt ℝ (fun y => g y i j) (c s) :=
        ((hg.1 i j).contDiffAt (isOpen_U₀.mem_nhds (hgc_U s hs))).differentiableAt (by simp)
      have hc_d : HasDerivAt c (fun k => deriv (fun u => c u k) s) s := by
        rw [hasDerivAt_pi]; exact h1d
      have hcomp := hgd.hasFDerivAt.comp_hasDerivAt s hc_d
      have heq : fderiv ℝ (fun y => g y i j) (c s) (fun k => deriv (fun u => c u k) s) =
          ∑ k : Fin 2, deriv (fun u => c u k) s * partialDeriv k (fun y => g y i j) (c s) :=
        fderiv_apply_eq_sum
      simpa only [Function.comp_def, heq] using hcomp
    have hterm : ∀ i j : Fin 2,
        HasDerivAt (fun u => g (c u) i j * deriv (fun w => c w i) u * deriv (fun w => c w j) u)
          ((∑ k : Fin 2, deriv (fun u => c u k) s * partialDeriv k (fun y => g y i j) (c s)) *
            deriv (fun u => c u i) s * deriv (fun u => c u j) s +
           g (c s) i j * iteratedDeriv 2 (fun u => c u i) s * deriv (fun u => c u j) s +
           g (c s) i j * deriv (fun u => c u i) s * iteratedDeriv 2 (fun u => c u j) s) s := by
      intro i j
      have h := ((hgc_d i j).fun_mul (h2d i)).fun_mul (h2d j)
      have heq : (((∑ k : Fin 2, deriv (fun u => c u k) s * partialDeriv k (fun y => g y i j) (c s)) *
            deriv (fun u => c u i) s + g (c s) i j * iteratedDeriv 2 (fun u => c u i) s) *
            deriv (fun u => c u j) s +
            g (c s) i j * deriv (fun u => c u i) s * iteratedDeriv 2 (fun u => c u j) s) =
          ((∑ k : Fin 2, deriv (fun u => c u k) s * partialDeriv k (fun y => g y i j) (c s)) *
            deriv (fun u => c u i) s * deriv (fun u => c u j) s +
           g (c s) i j * iteratedDeriv 2 (fun u => c u i) s * deriv (fun u => c u j) s +
           g (c s) i j * deriv (fun u => c u i) s * iteratedDeriv 2 (fun u => c u j) s) := by ring
      rwa [heq] at h
    have hsum : HasDerivAt E
        (∑ i : Fin 2, ∑ j : Fin 2,
          ((∑ k : Fin 2, deriv (fun u => c u k) s * partialDeriv k (fun y => g y i j) (c s)) *
            deriv (fun u => c u i) s * deriv (fun u => c u j) s +
           g (c s) i j * iteratedDeriv 2 (fun u => c u i) s * deriv (fun u => c u j) s +
           g (c s) i j * deriv (fun u => c u i) s * iteratedDeriv 2 (fun u => c u j) s)) s := by
      have hEfun : E = fun u =>
          (g (c u) 0 0 * deriv (fun w => c w 0) u * deriv (fun w => c w 0) u +
           g (c u) 0 1 * deriv (fun w => c w 0) u * deriv (fun w => c w 1) u) +
          (g (c u) 1 0 * deriv (fun w => c w 1) u * deriv (fun w => c w 0) u +
           g (c u) 1 1 * deriv (fun w => c w 1) u * deriv (fun w => c w 1) u) := by
        ext u; simp only [E, gInner, Fin.sum_univ_two]
      rw [hEfun]
      simpa only [Fin.sum_univ_two] using
        ((hterm 0 0).fun_add (hterm 0 1)).fun_add ((hterm 1 0).fun_add (hterm 1 1))
    have hzero : (∑ i : Fin 2, ∑ j : Fin 2,
          ((∑ k : Fin 2, deriv (fun u => c u k) s * partialDeriv k (fun y => g y i j) (c s)) *
            deriv (fun u => c u i) s * deriv (fun u => c u j) s +
           g (c s) i j * iteratedDeriv 2 (fun u => c u i) s * deriv (fun u => c u j) s +
           g (c s) i j * deriv (fun u => c u i) s * iteratedDeriv 2 (fun u => c u j) s)) = 0 := by
      have hge0 := hgc_eq s hs 0
      have hge1 := hgc_eq s hs 1
      have hsym := hg.2.1 (c s) (hgc_U s hs) 0 1
      have hdg01 : ∀ k : Fin 2, partialDeriv k (fun y => g y 0 1) (c s) =
          partialDeriv k (fun y => g y 1 0) (c s) := fun k =>
        partialDeriv_congr_nhds
          (Filter.eventually_of_mem (isOpen_U₀.mem_nhds (hgc_U s hs)) fun y hy => hg.2.1 y hy 0 1) k
      simp only [Fin.sum_univ_two, christoffelLower, hsym, hdg01 0, hdg01 1] at hge0 hge1 ⊢
      linear_combination 2 * deriv (fun u => c u 0) s * hge0 + 2 * deriv (fun u => c u 1) s * hge1
    rwa [hzero] at hsum
  have hE_const : ∀ s ∈ Ioo (-ε) ε, E s = E 0 := fun s hs =>
    (convex_Ioo (-ε) ε).is_const_of_fderivWithin_eq_zero
      (fun u hu => (hE_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hu, (hE_deriv u hu).hasFDerivAt.fderiv]; simp)
      hs h0_mem
  -- Compute E(s) = (deriv τ s)^2 * speedSq g (c s)
  have hE_eq : ∀ s ∈ Ioo (-ε) ε, E s = (deriv τ s) ^ 2 * speedSq g (c s) := by
    intro s hs
    simp only [E, speedSq, gInner, Fin.sum_univ_two, hc_deriv_comp s hs 0, hc_deriv_comp s hs 1]
    ring
  set C₀ := E 0
  have hC₀_pos : 0 < C₀ := by
    change 0 < E 0
    rw [hE_eq 0 h0_mem]
    exact mul_pos (sq_pos_of_ne_zero (hτ'_ne 0 h0_mem)) (speedSq_pos hg (hgc_U 0 h0_mem))
  -- Determine constant sign σ = sign(deriv τ 0) on (-ε, ε)
  have hτ'_cont : ContinuousOn (deriv τ) (Ioo (-ε) ε) :=
    (hτ_cd.deriv_of_isOpen (m := 1) isOpen_Ioo (by norm_num)).continuousOn
  have hsign : ∀ s ∈ Ioo (-ε) ε,
      deriv τ s = (if 0 < deriv τ 0 then 1 else -1) *
        (Real.sqrt C₀ / Real.sqrt (speedSq g (c s))) := by
    intro s hs
    have hsq_eq : (deriv τ s) ^ 2 = (Real.sqrt C₀ / Real.sqrt (speedSq g (c s))) ^ 2 := by
      have h1 := hE_const s hs
      rw [hE_eq s hs] at h1
      have hsp := speedSq_pos hg (hgc_U s hs)
      rw [div_pow, Real.sq_sqrt hC₀_pos.le, Real.sq_sqrt hsp.le]
      exact (eq_div_iff hsp.ne').mpr h1
    have habs : |deriv τ s| = Real.sqrt C₀ / Real.sqrt (speedSq g (c s)) := by
      have hpos : 0 ≤ Real.sqrt C₀ / Real.sqrt (speedSq g (c s)) := by positivity
      have hsq_abs : |deriv τ s| ^ 2 = (Real.sqrt C₀ / Real.sqrt (speedSq g (c s))) ^ 2 := by
        rwa [sq_abs]
      exact (sq_eq_sq₀ (abs_nonneg _) hpos).mp hsq_abs
    -- Same sign as deriv τ 0 by IVT on connected Ioo (-ε) ε
    by_cases h0p : 0 < deriv τ 0
    · rw [if_pos h0p, one_mul]
      have hsp : 0 < deriv τ s := by
        by_contra hle; push Not at hle
        have hlt : deriv τ s < 0 := lt_of_le_of_ne hle (hτ'_ne s hs)
        have hmem0 : (0 : ℝ) ∈ uIcc (deriv τ s) (deriv τ 0) := by
          rw [uIcc_of_le (hlt.le.trans h0p.le)]; exact ⟨hlt.le, h0p.le⟩
        have hsub : uIcc s 0 ⊆ Ioo (-ε) ε := (convex_Ioo (-ε) ε).ordConnected.uIcc_subset hs h0_mem
        obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (hτ'_cont.mono hsub) hmem0
        exact hτ'_ne u (hsub hu) hu0
      rwa [abs_of_pos hsp] at habs
    · rw [if_neg h0p]
      have h0n : deriv τ 0 < 0 := lt_of_le_of_ne (le_of_not_gt h0p) (hτ'_ne 0 h0_mem)
      have hsn : deriv τ s < 0 := by
        by_contra hge; push Not at hge
        have hgt : 0 < deriv τ s := lt_of_le_of_ne hge (hτ'_ne s hs).symm
        have hmem0 : (0 : ℝ) ∈ uIcc (deriv τ 0) (deriv τ s) := by
          rw [uIcc_of_le (h0n.le.trans hgt.le)]; exact ⟨h0n.le, hgt.le⟩
        have hsub : uIcc 0 s ⊆ Ioo (-ε) ε := (convex_Ioo (-ε) ε).ordConnected.uIcc_subset h0_mem hs
        obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (hτ'_cont.mono hsub) hmem0
        exact hτ'_ne u (hsub hu) hu0
      rw [abs_of_neg hsn] at habs
      linarith
  set σ : ℝ := if 0 < deriv τ 0 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  -- Hence c'(s) = (σ * √C₀) • unitT g (c s) on (-ε, ε)
  have hc'_T : ∀ s ∈ Ioo (-ε) ε, ∀ j : Fin 2,
      deriv (fun u => c u j) s = (σ * Real.sqrt C₀) * unitT g (c s) j := by
    intro s hs j
    rw [hc_deriv_comp s hs j, hsign s hs]
    simp only [unitT, Pi.smul_apply, smul_eq_mul, σ]
    ring
  -- Differentiate c'_j at s = 0 to get c''_j(0) = C₀ * ∑ i, T_i(p) ∂_i T_j(p)
  have hc''_0 : ∀ j : Fin 2,
      iteratedDeriv 2 (fun u => c u j) 0 =
        C₀ * ∑ i : Fin 2, unitT g p i * partialDeriv i (fun y => unitT g y j) p := by
    intro j
    have hev : deriv (fun u => c u j) =ᶠ[𝓝 (0 : ℝ)]
        fun s => (σ * Real.sqrt C₀) * unitT g (c s) j :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) fun s hs => hc'_T s hs j
    have hTd : DifferentiableAt ℝ (fun y => unitT g y j) p :=
      ((unitT_contDiffOn hg j).contDiffAt (isOpen_U₀.mem_nhds (Δ₀_subset_U₀ hp))).differentiableAt
        (by simp)
    have hcd0 : HasDerivAt c ((σ * Real.sqrt C₀) • unitT g p) 0 := by
      rw [hasDerivAt_pi]
      intro i
      have hd := (hasDerivAt_pi.mp (hc_deriv 0 h0_mem)) i
      have heq := hc'_T 0 h0_mem i
      rw [hc0] at heq
      rw [hd.deriv] at heq
      simpa [heq] using hd
    have hcomp : HasDerivAt (fun s => (σ * Real.sqrt C₀) * unitT g (c s) j)
        ((σ * Real.sqrt C₀) * fderiv ℝ (fun y => unitT g y j) p ((σ * Real.sqrt C₀) • unitT g p)) 0 :=
      (hTd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcd0 hc0.symm).const_mul (σ * Real.sqrt C₀)
    have hiter : iteratedDeriv 2 (fun u => c u j) 0 = deriv (deriv (fun u => c u j)) 0 := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    rw [hiter, hev.deriv_eq, hcomp.deriv, fderiv_apply_eq_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    have hCsq : (σ * Real.sqrt C₀) * (σ * Real.sqrt C₀) = C₀ := by
      have : σ * Real.sqrt C₀ * (σ * Real.sqrt C₀) = σ ^ 2 * (Real.sqrt C₀) ^ 2 := by ring
      rw [this, hσ_sq, Real.sq_sqrt hC₀_pos.le, one_mul]
    linear_combination (unitT g p 0 * partialDeriv 0 (fun y => unitT g y j) p +
      unitT g p 1 * partialDeriv 1 (fun y => unitT g y j) p) * hCsq
  -- Plug into the geodesic equation at s = 0, divide by C₀ > 0, and raise index with g⁻¹
  have hlow : ∀ k : Fin 2,
      (∑ j : Fin 2, g p k j * ∑ i : Fin 2, unitT g p i * partialDeriv i (fun y => unitT g y j) p) +
      (∑ i : Fin 2, ∑ j : Fin 2, christoffelLower g p k i j * unitT g p i * unitT g p j) = 0 := by
    intro k
    have hge := hgc_eq 0 h0_mem k
    rw [hc0] at hge
    have h1 : ∀ j : Fin 2, deriv (fun u => c u j) 0 = (σ * Real.sqrt C₀) * unitT g p j := fun j => by
      simpa [hc0] using hc'_T 0 h0_mem j
    have hCsq : (σ * Real.sqrt C₀) * (σ * Real.sqrt C₀) = C₀ := by
      have : σ * Real.sqrt C₀ * (σ * Real.sqrt C₀) = σ ^ 2 * (Real.sqrt C₀) ^ 2 := by ring
      rw [this, hσ_sq, Real.sq_sqrt hC₀_pos.le, one_mul]
    simp_rw [hc''_0, h1] at hge
    have hfact : C₀ * ((∑ j : Fin 2, g p k j *
        ∑ i : Fin 2, unitT g p i * partialDeriv i (fun y => unitT g y j) p) +
        (∑ i : Fin 2, ∑ j : Fin 2, christoffelLower g p k i j * unitT g p i * unitT g p j)) = 0 := by
      rw [← hge]
      simp only [Fin.sum_univ_two]
      linear_combination
        (christoffelLower g p k 0 0 * unitT g p 0 * unitT g p 0 +
         christoffelLower g p k 0 1 * unitT g p 0 * unitT g p 1 +
         christoffelLower g p k 1 0 * unitT g p 1 * unitT g p 0 +
         christoffelLower g p k 1 1 * unitT g p 1 * unitT g p 1) * (-hCsq)
    exact (mul_eq_zero.mp hfact).resolve_left hC₀_pos.ne'
  ext m
  simp only [Pi.zero_apply]
  have hsum : ∑ k : Fin 2, metricInv g p m k *
      ((∑ j : Fin 2, g p k j * ∑ i : Fin 2, unitT g p i * partialDeriv i (fun y => unitT g y j) p) +
       (∑ i : Fin 2, ∑ j : Fin 2, christoffelLower g p k i j * unitT g p i * unitT g p j)) = 0 := by
    simp_rw [hlow, mul_zero, Finset.sum_const_zero]
  rw [← hsum]
  have hinv_sym : ∀ a b : Fin 2, metricInv g p a b = metricInv g p b a := by
    intro a b
    have hsym := hg.2.1 p (Δ₀_subset_U₀ hp) 0 1
    fin_cases a <;> fin_cases b <;> simp [metricInv, hsym]
  have hmul : ∀ j : Fin 2, ∑ k : Fin 2, metricInv g p m k * g p k j = if j = m then 1 else 0 := by
    intro j
    calc ∑ k : Fin 2, metricInv g p m k * g p k j
        = ∑ k : Fin 2, g p j k * metricInv g p k m := by
            refine Finset.sum_congr rfl fun k _ => by
              rw [hg.2.1 p (Δ₀_subset_U₀ hp) k j, hinv_sym m k, mul_comm]
      _ = if j = m then 1 else 0 := metric_mul_inv hg (Δ₀_subset_U₀ hp) j m
  have hm0 := hmul 0
  have hm1 := hmul 1
  match m with
  | 0 =>
    have h00 : metricInv g p 0 0 * g p 0 0 + metricInv g p 0 1 * g p 1 0 = 1 := by
      simpa [Fin.sum_univ_two] using hm0
    have h01 : metricInv g p 0 0 * g p 0 1 + metricInv g p 0 1 * g p 1 1 = 0 := by
      simpa [Fin.sum_univ_two] using hm1
    simp only [covDeriv, christoffelUpper, Fin.sum_univ_two]
    linear_combination
      -(unitT g p 0 * partialDeriv 0 (fun y => unitT g y 0) p +
        unitT g p 1 * partialDeriv 1 (fun y => unitT g y 0) p) * h00 -
      (unitT g p 0 * partialDeriv 0 (fun y => unitT g y 1) p +
       unitT g p 1 * partialDeriv 1 (fun y => unitT g y 1) p) * h01
  | 1 =>
    have h10 : metricInv g p 1 0 * g p 0 0 + metricInv g p 1 1 * g p 1 0 = 0 := by
      simpa [Fin.sum_univ_two] using hm0
    have h11 : metricInv g p 1 0 * g p 0 1 + metricInv g p 1 1 * g p 1 1 = 1 := by
      simpa [Fin.sum_univ_two] using hm1
    simp only [covDeriv, christoffelUpper, Fin.sum_univ_two]
    linear_combination
      -(unitT g p 0 * partialDeriv 0 (fun y => unitT g y 0) p +
        unitT g p 1 * partialDeriv 1 (fun y => unitT g y 0) p) * h10 -
      (unitT g p 0 * partialDeriv 0 (fun y => unitT g y 1) p +
       unitT g p 1 * partialDeriv 1 (fun y => unitT g y 1) p) * h11

/-! ### Section 5: Flatness + periodicity ⇒ `κ ≡ 0` ⇒ `[T, N] = 0` on `Δ₀` -/

noncomputable def kappa (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) : ℝ :=
  gInner g p (unitN g p) (covDeriv g (unitN g) (unitT g) p)

lemma kappa_contDiffOn {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kappa g) U₀ := by
  unfold kappa gInner
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    ((hg.1 a b).mul (unitN_contDiffOn hg a)).mul
      (covDeriv_contDiffOn isOpen_U₀ hg (unitN_contDiffOn hg) (unitT_contDiffOn hg) b)

lemma frame_covDerivs_on_Δ₀ {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g)
    (hTT0 : ∀ p ∈ Δ₀, covDeriv g (unitT g) (unitT g) p = 0)
    {p : Fin 2 → ℝ} (hp : p ∈ Δ₀) :
    covDeriv g (unitT g) (unitN g) p = 0 ∧
    covDeriv g (unitN g) (unitT g) p = kappa g p • unitN g p ∧
    covDeriv g (unitN g) (unitN g) p = (-kappa g p) • unitT g p ∧
    lieBracket (unitT g) (unitN g) p = (-kappa g p) • unitN g p := by
  have hpU := Δ₀_subset_U₀ hp
  have hT_cd := unitT_contDiffOn hg
  have hN_cd := unitN_contDiffOn hg
  have hdir_const : ∀ (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ) (c : ℝ),
      (∀ q ∈ U₀, f q = c) → dirDeriv A f p = 0 := by
    intro A f c hfc
    have heq : f =ᶠ[𝓝 p] fun _ => c := Filter.eventually_of_mem (isOpen_U₀.mem_nhds hpU) hfc
    simp only [dirDeriv, Fin.sum_univ_two, partialDeriv_congr_nhds heq 0,
      partialDeriv_congr_nhds heq 1, partialDeriv_const, mul_zero, add_zero]
  -- g(∇_T N, T) = 0 and g(∇_T N, N) = 0 ⇒ ∇_T N = 0
  have hTNT : gInner g p (covDeriv g (unitT g) (unitN g) p) (unitT g p) = 0 := by
    have h0 := hdir_const (unitT g) (fun q => gInner g q (unitT g q) (unitN g q)) 0
      fun q hq => (frame_orthonormal hg hq).2.2.1
    rw [covDeriv_metric_compat isOpen_U₀ hg hT_cd hN_cd hpU, hTT0 p hp] at h0
    have hzero : gInner g p 0 (unitN g p) = 0 := by simp [gInner]
    rw [hzero, zero_add, gInner_symm hg hpU] at h0
    exact h0
  have hTNN : gInner g p (covDeriv g (unitT g) (unitN g) p) (unitN g p) = 0 := by
    have h0 := hdir_const (unitT g) (fun q => gInner g q (unitN g q) (unitN g q)) 1
      fun q hq => (frame_orthonormal hg hq).2.1
    rw [covDeriv_metric_compat isOpen_U₀ hg hN_cd hN_cd hpU,
      gInner_symm hg hpU (unitN g p) (covDeriv g (unitT g) (unitN g) p)] at h0
    linarith
  have hTN0 : covDeriv g (unitT g) (unitN g) p = 0 := by
    rw [expand_in_frame hg hpU (covDeriv g (unitT g) (unitN g) p), hTNT, hTNN]
    simp
  -- g(∇_N T, T) = 0 and g(∇_N T, N) = κ ⇒ ∇_N T = κ • N
  have hNTT : gInner g p (covDeriv g (unitN g) (unitT g) p) (unitT g p) = 0 := by
    have h0 := hdir_const (unitN g) (fun q => gInner g q (unitT g q) (unitT g q)) 1
      fun q hq => (frame_orthonormal hg hq).1
    rw [covDeriv_metric_compat isOpen_U₀ hg hT_cd hT_cd hpU,
      gInner_symm hg hpU (unitT g p) (covDeriv g (unitN g) (unitT g) p)] at h0
    linarith
  have hNTN : gInner g p (covDeriv g (unitN g) (unitT g) p) (unitN g p) = kappa g p := by
    rw [kappa, gInner_symm hg hpU]
  have hNT_eq : covDeriv g (unitN g) (unitT g) p = kappa g p • unitN g p := by
    rw [expand_in_frame hg hpU (covDeriv g (unitN g) (unitT g) p), hNTT, hNTN]
    simp
  -- g(∇_N N, N) = 0 and g(∇_N N, T) = -κ ⇒ ∇_N N = (-κ) • T
  have hNNN : gInner g p (covDeriv g (unitN g) (unitN g) p) (unitN g p) = 0 := by
    have h0 := hdir_const (unitN g) (fun q => gInner g q (unitN g q) (unitN g q)) 1
      fun q hq => (frame_orthonormal hg hq).2.1
    rw [covDeriv_metric_compat isOpen_U₀ hg hN_cd hN_cd hpU,
      gInner_symm hg hpU (unitN g p) (covDeriv g (unitN g) (unitN g) p)] at h0
    linarith
  have hNNT : gInner g p (covDeriv g (unitN g) (unitN g) p) (unitT g p) = -kappa g p := by
    have h0 := hdir_const (unitN g) (fun q => gInner g q (unitT g q) (unitN g q)) 0
      fun q hq => (frame_orthonormal hg hq).2.2.1
    rw [covDeriv_metric_compat isOpen_U₀ hg hT_cd hN_cd hpU, hNTN,
      gInner_symm hg hpU (unitT g p) (covDeriv g (unitN g) (unitN g) p)] at h0
    linarith
  have hNN_eq : covDeriv g (unitN g) (unitN g) p = (-kappa g p) • unitT g p := by
    rw [expand_in_frame hg hpU (covDeriv g (unitN g) (unitN g) p), hNNT, hNNN]
    simp
  have hbr_eq : lieBracket (unitT g) (unitN g) p = (-kappa g p) • unitN g p := by
    ext k
    rw [← covDeriv_torsion_free isOpen_U₀ hg (unitT g) (unitN g) hpU k, hTN0, hNT_eq]
    simp
  exact ⟨hTN0, hNT_eq, hNN_eq, hbr_eq⟩

lemma riccati_on_Δ₀ {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g)
    (hflat : ∀ x ∈ U₀, gaussianCurvature g x = 0)
    (hTT0 : ∀ p ∈ Δ₀, covDeriv g (unitT g) (unitT g) p = 0)
    {p : Fin 2 → ℝ} (hp : p ∈ Δ₀) :
    dirDeriv (unitT g) (kappa g) p = -(kappa g p) ^ 2 := by
  have hpU := Δ₀_subset_U₀ hp
  have hT_cd := unitT_contDiffOn hg
  have hN_cd := unitN_contDiffOn hg
  have hκ_cd := kappa_contDiffOn hg
  -- Compute ∇_T (∇_N N) at p using ∇_N N = (-κ) • T on open Δ₀
  have h1 : covDeriv g (unitT g) (covDeriv g (unitN g) (unitN g)) p =
      (-(dirDeriv (unitT g) (kappa g) p)) • unitT g p := by
    have hNN_ev : ∀ k : Fin 2,
        (fun q => covDeriv g (unitN g) (unitN g) q k) =ᶠ[𝓝 p]
        (fun q => -(kappa g q) * unitT g q k) := fun k =>
      Filter.eventually_of_mem (isOpen_Δ₀.mem_nhds hp) fun q hq => by
        simpa using congrFun (frame_covDerivs_on_Δ₀ hg hTT0 hq).2.2.1 k
    have hκd : DifferentiableAt ℝ (kappa g) p :=
      (hκ_cd.contDiffAt (isOpen_U₀.mem_nhds hpU)).differentiableAt (by simp)
    have hTd : ∀ k, DifferentiableAt ℝ (fun q => unitT g q k) p := fun k =>
      ((hT_cd k).contDiffAt (isOpen_U₀.mem_nhds hpU)).differentiableAt (by simp)
    ext k
    have hTTk : covDeriv g (unitT g) (unitT g) p k = 0 := by rw [hTT0 p hp]; rfl
    have hneg : ∀ i, partialDeriv i (fun q => -kappa g q) p = -partialDeriv i (kappa g) p := by
      intro i
      have := partialDeriv_sub (differentiableAt_const (0 : ℝ)) hκd i
      simpa [partialDeriv_const] using this
    have hp0 : partialDeriv 0 (fun q => covDeriv g (unitN g) (unitN g) q k) p =
        -partialDeriv 0 (kappa g) p * unitT g p k + -kappa g p * partialDeriv 0 (fun q => unitT g q k) p := by
      rw [partialDeriv_congr_nhds (hNN_ev k) 0, partialDeriv_mul hκd.fun_neg (hTd k) 0, hneg 0]
    have hp1 : partialDeriv 1 (fun q => covDeriv g (unitN g) (unitN g) q k) p =
        -partialDeriv 1 (kappa g) p * unitT g p k + -kappa g p * partialDeriv 1 (fun q => unitT g q k) p := by
      rw [partialDeriv_congr_nhds (hNN_ev k) 1, partialDeriv_mul hκd.fun_neg (hTd k) 1, hneg 1]
    conv_lhs =>
      rw [covDeriv]
      simp only [Fin.sum_univ_two]
      rw [hp0, hp1]
    simp only [(frame_covDerivs_on_Δ₀ hg hTT0 hp).2.2.1, Pi.smul_apply, smul_eq_mul, dirDeriv,
      Fin.sum_univ_two]
    simp only [covDeriv, Fin.sum_univ_two] at hTTk
    linear_combination -(kappa g p) * hTTk
  -- Compute ∇_N (∇_T N) at p = 0 since ∇_T N = 0 on open Δ₀
  have h2 : covDeriv g (unitN g) (covDeriv g (unitT g) (unitN g)) p = 0 := by
    have hTN_ev : ∀ k : Fin 2,
        (fun q => covDeriv g (unitT g) (unitN g) q k) =ᶠ[𝓝 p] fun _ => 0 := fun k =>
      Filter.eventually_of_mem (isOpen_Δ₀.mem_nhds hp) fun q hq => by
        simpa using congrFun (frame_covDerivs_on_Δ₀ hg hTT0 hq).1 k
    ext k
    have hp0 : partialDeriv 0 (fun q => covDeriv g (unitT g) (unitN g) q k) p = 0 := by
      rw [partialDeriv_congr_nhds (hTN_ev k) 0, partialDeriv_const]
    have hp1 : partialDeriv 1 (fun q => covDeriv g (unitT g) (unitN g) q k) p = 0 := by
      rw [partialDeriv_congr_nhds (hTN_ev k) 1, partialDeriv_const]
    conv_lhs =>
      rw [covDeriv]
      simp only [Fin.sum_univ_two]
      rw [hp0, hp1]
    simp only [(frame_covDerivs_on_Δ₀ hg hTT0 hp).1, Pi.zero_apply]
    ring
  -- Compute ∇_{[T, N]} N at p = (-κ) • ∇_N N = κ² • T
  have h3 : covDeriv g (lieBracket (unitT g) (unitN g)) (unitN g) p =
      (kappa g p ^ 2) • unitT g p := by
    have hbr := (frame_covDerivs_on_Δ₀ hg hTT0 hp).2.2.2
    have hNN := (frame_covDerivs_on_Δ₀ hg hTT0 hp).2.2.1
    ext k
    have hNNk := congrFun hNN k
    simp only [covDeriv, Fin.sum_univ_two, hbr, Pi.smul_apply, smul_eq_mul] at hNNk ⊢
    linear_combination -(kappa g p) * hNNk
  -- Combine with curvature identity and take g(·, T)
  have hcurv : ∀ k, covDeriv g (unitT g) (covDeriv g (unitN g) (unitN g)) p k -
      covDeriv g (unitN g) (covDeriv g (unitT g) (unitN g)) p k -
      covDeriv g (lieBracket (unitT g) (unitN g)) (unitN g) p k =
      ∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        riemannUpper g p k l i j * unitN g p l * unitT g p i * unitN g p j := fun k =>
    covDeriv_curv_identity isOpen_U₀ hg hT_cd hN_cd hN_cd hpU k
  have hlhs_vec : (fun k => ∑ l : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
      riemannUpper g p k l i j * unitN g p l * unitT g p i * unitN g p j) =
      (-(dirDeriv (unitT g) (kappa g) p + kappa g p ^ 2)) • unitT g p := by
    ext k
    rw [← hcurv k, h1, h2, h3]
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring
  have hgK := gInner_curv_eq_K isOpen_U₀ hg hpU (unitT g p) (unitN g p)
  rw [hlhs_vec, gInner_smul_left, (frame_orthonormal hg hpU).1, hflat p hpU] at hgK
  linarith

lemma kappa_eq_zero_on_Δ₀ {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g)
    (hflat : ∀ x ∈ U₀, gaussianCurvature g x = 0)
    (hTT0 : ∀ p ∈ Δ₀, covDeriv g (unitT g) (unitT g) p = 0)
    {p : Fin 2 → ℝ} (hp : p ∈ Δ₀) :
    kappa g p = 0 := by
  have ⟨hh0, hh1⟩ := H₀_bounds hp
  obtain ⟨γ, hγ_orb, hγ_Δ₀, hγ_hit⟩ := exists_closedOrbit_level hh0 hh1
  obtain ⟨T, hT_pos, hT_per⟩ := hγ_orb.1
  let f : ℝ → ℝ := fun t => kappa g (γ t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-Real.sqrt (speedSq g (γ t)) * (kappa g (γ t)) ^ 2) t := by
    intro t
    have hγU := Δ₀_subset_U₀ (hγ_Δ₀ t)
    have hκd : DifferentiableAt ℝ (kappa g) (γ t) :=
      ((kappa_contDiffOn hg).contDiffAt (isOpen_U₀.mem_nhds hγU)).differentiableAt (by simp)
    have hcomp := dirDeriv_comp_curve (X := X₀) hκd (hγ_orb.2.1 t)
    have hX_eq : X₀ (γ t) = Real.sqrt (speedSq g (γ t)) • unitT g (γ t) := by
      rw [unitT, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr (speedSq_pos hg hγU)).ne', one_smul]
    have hdir : dirDeriv X₀ (kappa g) (γ t) =
        -Real.sqrt (speedSq g (γ t)) * (kappa g (γ t)) ^ 2 := by
      have h1 : dirDeriv X₀ (kappa g) (γ t) =
          Real.sqrt (speedSq g (γ t)) * dirDeriv (unitT g) (kappa g) (γ t) := by
        simp only [dirDeriv, Fin.sum_univ_two, hX_eq, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, riccati_on_Δ₀ hg hflat hTT0 (hγ_Δ₀ t)]; ring
    rwa [hdir] at hcomp
  have hf_anti : Antitone f :=
    antitone_of_deriv_nonpos (fun t => (hf_deriv t).differentiableAt) fun t => by
      rw [(hf_deriv t).deriv]
      have : 0 ≤ Real.sqrt (speedSq g (γ t)) * (kappa g (γ t)) ^ 2 := by positivity
      linarith
  have hf_const : ∀ t : ℝ, f t = f 0 := by
    intro t
    have hper_z : ∀ k : ℤ, f (k * T) = f 0 := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [show ↑((n : ℤ) + 1) * T = (n : ℤ) * T + T by push_cast; ring]
        change kappa g (γ ((n : ℤ) * T + T)) = f 0
        rw [hT_per]; exact ih
      | pred n ih =>
        have h1 : f (↑(-(n : ℤ) - 1) * T + T) = f (↑(-(n : ℤ) - 1) * T) := by
          change kappa g (γ _) = kappa g (γ _); rw [hT_per]
        rw [← h1, show ↑(-(n : ℤ) - 1) * T + T = ↑(-(n : ℤ)) * T by push_cast; ring]
        exact ih
    let k : ℤ := ⌊t / T⌋
    have hle1 : (k : ℝ) * T ≤ t := (le_div_iff₀ hT_pos).mp (Int.floor_le (t / T))
    have hle2 : t ≤ ((k + 1 : ℤ) : ℝ) * T := by
      push_cast; exact ((div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (t / T))).le
    have h1 := hf_anti hle1
    have h2 := hf_anti hle2
    rw [hper_z k] at h1
    rw [hper_z (k + 1)] at h2
    linarith
  obtain ⟨θ, hθ⟩ := point_on_orbitCurve hp
  obtain ⟨t₀, ht₀⟩ := hγ_hit θ
  have hγt₀ : γ t₀ = p := by rw [ht₀, hθ]
  have hd0 : HasDerivAt f 0 t₀ := by
    have : f = fun _ => f 0 := funext hf_const
    rw [this]; exact hasDerivAt_const t₀ (f 0)
  have heq := (hf_deriv t₀).unique hd0
  rw [hγt₀] at heq
  have hs_pos : 0 < Real.sqrt (speedSq g p) := Real.sqrt_pos.mpr (speedSq_pos hg (Δ₀_subset_U₀ hp))
  have hsq0 : (kappa g p) ^ 2 = 0 := by nlinarith
  exact sq_eq_zero_iff.mp hsq0

/-! ### Section 6: `[T, N] = 0` ⇒ `N · H₀` is constant on every closed orbit `γ_h` -/

noncomputable def normalDerivH₀ (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) : ℝ :=
  dirDeriv (unitN g) H₀ p

lemma normalDerivH₀_const_on_level {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g)
    (hflat : ∀ x ∈ U₀, gaussianCurvature g x = 0)
    (hTT0 : ∀ p ∈ Δ₀, covDeriv g (unitT g) (unitT g) p = 0)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 64) :
    normalDerivH₀ g (orbitCurve h Real.pi) = normalDerivH₀ g (orbitCurve h (-Real.pi / 2)) := by
  obtain ⟨γ, hγ_orb, hγ_Δ₀, hγ_hit⟩ := exists_closedOrbit_level hh0 hh1
  have hT_cd := unitT_contDiffOn hg
  have hN_cd := unitN_contDiffOn hg
  -- First show T · (N · H₀) = 0 on Δ₀
  have hT_NH₀ : ∀ p ∈ Δ₀, dirDeriv (unitT g) (normalDerivH₀ g) p = 0 := by
    intro p hp
    have hpU := Δ₀_subset_U₀ hp
    have hTH₀ : ∀ q ∈ U₀, dirDeriv (unitT g) H₀ q = 0 := by
      intro q hq
      simp only [dirDeriv, unitT, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, X₀,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        partialDeriv_H₀_zero, partialDeriv_H₀_one]
      linear_combination (1 / Real.sqrt (speedSq g q)) * H₀_first_integral q
    have hN_TH₀ : dirDeriv (unitN g) (dirDeriv (unitT g) H₀) p = 0 := by
      have hev : dirDeriv (unitT g) H₀ =ᶠ[𝓝 p] fun _ => 0 :=
        Filter.eventually_of_mem (isOpen_U₀.mem_nhds hpU) hTH₀
      simp only [dirDeriv, Fin.sum_univ_two, partialDeriv_congr_nhds hev 0,
        partialDeriv_congr_nhds hev 1, partialDeriv_const, mul_zero, add_zero]
    have hHcomm : partialDeriv 0 (partialDeriv 1 H₀) p = partialDeriv 1 (partialDeriv 0 H₀) p :=
      partialDeriv_comm (H₀_contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    have hTd : ∀ i, DifferentiableAt ℝ (fun q => unitT g q i) p := fun i =>
      ((hT_cd i).contDiffAt (isOpen_U₀.mem_nhds hpU)).differentiableAt (by simp)
    have hNd : ∀ i, DifferentiableAt ℝ (fun q => unitN g q i) p := fun i =>
      ((hN_cd i).contDiffAt (isOpen_U₀.mem_nhds hpU)).differentiableAt (by simp)
    have hdHd : ∀ i, DifferentiableAt ℝ (partialDeriv i H₀) p := fun i =>
      ((partialDeriv_contDiffOn isOpen_univ H₀_contDiff.contDiffOn i).contDiffAt
        (isOpen_univ.mem_nhds (mem_univ p))).differentiableAt (by simp)
    have hd_dir : ∀ (A : (Fin 2 → ℝ) → Fin 2 → ℝ),
        (∀ i, DifferentiableAt ℝ (fun q => A q i) p) → ∀ j : Fin 2,
        partialDeriv j (dirDeriv A H₀) p =
          partialDeriv j (fun q => A q 0) p * partialDeriv 0 H₀ p +
          A p 0 * partialDeriv j (partialDeriv 0 H₀) p +
          partialDeriv j (fun q => A q 1) p * partialDeriv 1 H₀ p +
          A p 1 * partialDeriv j (partialDeriv 1 H₀) p := by
      intro A hAd j
      have hfun : dirDeriv A H₀ = fun q => A q 0 * partialDeriv 0 H₀ q + A q 1 * partialDeriv 1 H₀ q := by
        ext q; simp only [dirDeriv, Fin.sum_univ_two]
      rw [hfun, partialDeriv_add ((hAd 0).fun_mul (hdHd 0)) ((hAd 1).fun_mul (hdHd 1)) j,
        partialDeriv_mul (hAd 0) (hdHd 0) j, partialDeriv_mul (hAd 1) (hdHd 1) j]
      ring
    have hcomm_br : dirDeriv (unitT g) (dirDeriv (unitN g) H₀) p -
        dirDeriv (unitN g) (dirDeriv (unitT g) H₀) p =
        dirDeriv (lieBracket (unitT g) (unitN g)) H₀ p := by
      conv_lhs =>
        rw [dirDeriv, dirDeriv]
        simp only [Fin.sum_univ_two]
        rw [hd_dir (unitN g) hNd 0, hd_dir (unitN g) hNd 1,
            hd_dir (unitT g) hTd 0, hd_dir (unitT g) hTd 1]
      simp only [dirDeriv, lieBracket, Fin.sum_univ_two, hHcomm]
      ring
    have hbr0 : lieBracket (unitT g) (unitN g) p = 0 := by
      rw [(frame_covDerivs_on_Δ₀ hg hTT0 hp).2.2.2, kappa_eq_zero_on_Δ₀ hg hflat hTT0 hp]
      simp
    have hbr_dir : dirDeriv (lieBracket (unitT g) (unitN g)) H₀ p = 0 := by
      simp [dirDeriv, hbr0]
    unfold normalDerivH₀
    linarith
  -- Hence t ↦ normalDerivH₀ g (γ t) has zero derivative everywhere, so it is constant
  have hNH_cd : ContDiffOn ℝ (⊤ : ℕ∞) (normalDerivH₀ g) U₀ := by
    unfold normalDerivH₀ dirDeriv
    refine ContDiffOn.sum fun i _ =>
      (hN_cd i).mul (partialDeriv_contDiffOn isOpen_U₀ H₀_contDiff.contDiffOn i)
  have hderiv0 : ∀ t : ℝ, HasDerivAt (fun s => normalDerivH₀ g (γ s)) 0 t := by
    intro t
    have hγU := Δ₀_subset_U₀ (hγ_Δ₀ t)
    have hd : DifferentiableAt ℝ (normalDerivH₀ g) (γ t) :=
      (hNH_cd.contDiffAt (isOpen_U₀.mem_nhds hγU)).differentiableAt (by simp)
    have hcomp := dirDeriv_comp_curve (X := X₀) hd (hγ_orb.2.1 t)
    have hX_eq : X₀ (γ t) = Real.sqrt (speedSq g (γ t)) • unitT g (γ t) := by
      rw [unitT, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr (speedSq_pos hg hγU)).ne', one_smul]
    have hdir : dirDeriv X₀ (normalDerivH₀ g) (γ t) = 0 := by
      have h1 : dirDeriv X₀ (normalDerivH₀ g) (γ t) =
          Real.sqrt (speedSq g (γ t)) * dirDeriv (unitT g) (normalDerivH₀ g) (γ t) := by
        simp only [dirDeriv, Fin.sum_univ_two, hX_eq, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, hT_NH₀ (γ t) (hγ_Δ₀ t), mul_zero]
    rwa [hdir] at hcomp
  have hconst : ∀ t₁ t₂ : ℝ, normalDerivH₀ g (γ t₁) = normalDerivH₀ g (γ t₂) :=
    fun t₁ t₂ => is_const_of_deriv_eq_zero (fun t => (hderiv0 t).differentiableAt)
      (fun t => (hderiv0 t).deriv) t₁ t₂
  obtain ⟨t₁, ht₁⟩ := hγ_hit Real.pi
  obtain ⟨t₂, ht₂⟩ := hγ_hit (-Real.pi / 2)
  rw [← ht₁, ← ht₂]
  exact hconst t₁ t₂

/-! ### Section 7: Boundary limits `q₁(h) → p₁`, `q₂(h) → p₂` and contradiction -/

lemma q₁_tendsto_p₁ :
    Tendsto (fun n : ℕ => orbitCurve (1 / (100 * ((n : ℝ) + 1))) Real.pi) atTop (𝓝 p₁) := by
  have hray : rayDir Real.pi = ![-1, 0] := by
    ext i; fin_cases i <;> simp [rayDir]
  have hexit : rayExit Real.pi = 1 / 4 := by
    simp only [rayExit, rayMaxCoeff, Real.cos_pi, Real.sin_pi]
    norm_num
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / (100 * ε))
  refine ⟨N, fun n hn => ?_⟩
  set h : ℝ := 1 / (100 * ((n : ℝ) + 1))
  have hh0 : 0 < h := by positivity
  have hh1 : h < 1 / 64 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (64 : ℝ) < 100 * ((n : ℝ) + 1) := by linarith
    exact one_div_lt_one_div_of_lt (by norm_num) this
  have hs := orbitRadius_spec hh0 hh1 Real.pi
  rw [hexit] at hs
  set r := orbitRadius h Real.pi
  set δ := 1 / 4 - r
  have hδ0 : 0 < δ := by
    have hlt : r < 1 / 4 := hs.1.2
    simp only [δ]; linarith
  have hδlt : δ < 1 / 4 := by
    have hpos : 0 < r := hs.1.1
    simp only [δ]; linarith
  have hH_eq : δ * (1 / 4) * (1 / 2 - δ) = h := by
    have h2 := hs.2
    simp only [H₀, hray, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h2
    have hr_eq : r = 1 / 4 - δ := by simp [δ]
    rw [hr_eq] at h2
    linarith
  have hδ_le : δ ≤ 16 * h := by nlinarith
  have habs0 : |-r - -(1 / 4 : ℝ)| = δ := by
    rw [show -r - -(1 / 4 : ℝ) = δ by simp only [δ]; ring, abs_of_pos hδ0]
  have hdist : dist (orbitCurve h Real.pi) p₁ = δ := by
    rw [dist_eq_norm]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hδ0.le]
      intro i
      match i with
      | 0 =>
        simp only [Pi.sub_apply, orbitCurve, hray, p₁, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, mul_neg, mul_one, Real.norm_eq_abs]
        have : |-orbitRadius h Real.pi - -1 / 4| = δ := by
          rw [show -orbitRadius h Real.pi - -1 / 4 = -r - -(1 / 4 : ℝ) by simp only [r]; ring]
          exact habs0
        exact le_of_eq this
      | 1 => simp [orbitCurve, hray, p₁, hδ0.le]
    · have h0 := norm_le_pi_norm (orbitCurve h Real.pi - p₁) 0
      have h0' : ‖(orbitCurve h Real.pi - p₁) 0‖ = δ := by
        simp only [Pi.sub_apply, orbitCurve, hray, p₁, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, mul_neg, mul_one, Real.norm_eq_abs]
        rw [show -orbitRadius h Real.pi - -1 / 4 = -r - -(1 / 4 : ℝ) by simp only [r]; ring]
        exact habs0
      linarith
  rw [hdist]
  have hhn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h16h : 16 * h < ε := by
    simp only [h]
    have hden : 0 < 100 * ((n : ℝ) + 1) := by positivity
    rw [mul_one_div, div_lt_iff₀ hden]
    have hN' : 16 < 100 * ε * (N : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 100 * ε)).mp hN
      linarith
    nlinarith
  linarith

lemma q₂_tendsto_p₂ :
    Tendsto (fun n : ℕ => orbitCurve (1 / (100 * ((n : ℝ) + 1))) (-Real.pi / 2)) atTop (𝓝 p₂) := by
  have hcos : Real.cos (-Real.pi / 2) = 0 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (-Real.pi / 2) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hray : rayDir (-Real.pi / 2) = ![0, -1] := by
    ext i; fin_cases i <;> simp [rayDir, hcos, hsin]
  have hexit : rayExit (-Real.pi / 2) = 1 / 2 := by
    simp only [rayExit, rayMaxCoeff, hcos, hsin]
    norm_num
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / (100 * ε ^ 2))
  refine ⟨N, fun n hn => ?_⟩
  set h : ℝ := 1 / (100 * ((n : ℝ) + 1))
  have hh0 : 0 < h := by positivity
  have hh1 : h < 1 / 64 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (64 : ℝ) < 100 * ((n : ℝ) + 1) := by linarith
    exact one_div_lt_one_div_of_lt (by norm_num) this
  have hs := orbitRadius_spec hh0 hh1 (-Real.pi / 2)
  rw [hexit] at hs
  set r := orbitRadius h (-Real.pi / 2)
  set δ := 1 / 2 - r
  have hδ0 : 0 < δ := by
    have hlt : r < 1 / 2 := hs.1.2
    simp only [δ]; linarith
  have hδlt : δ < 1 / 2 := by
    have hpos : 0 < r := hs.1.1
    simp only [δ]; linarith
  have hH_eq : (1 / 4) * δ ^ 2 * (3 / 4 - δ) = h := by
    have h2 := hs.2
    simp only [H₀, hray, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h2
    have hr_eq : r = 1 / 2 - δ := by simp [δ]
    rw [hr_eq] at h2
    linarith
  have hδsq_le : δ ^ 2 ≤ 16 * h := by nlinarith
  have habs1 : |-r - -(1 / 2 : ℝ)| = δ := by
    rw [show -r - -(1 / 2 : ℝ) = δ by simp only [δ]; ring, abs_of_pos hδ0]
  have hdist : dist (orbitCurve h (-Real.pi / 2)) p₂ = δ := by
    rw [dist_eq_norm]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hδ0.le]
      intro i
      match i with
      | 0 => simp [orbitCurve, hray, p₂, hδ0.le]
      | 1 =>
        simp only [Pi.sub_apply, orbitCurve, hray, p₂, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, mul_one, Real.norm_eq_abs]
        have : |-orbitRadius h (-Real.pi / 2) - -1 / 2| = δ := by
          rw [show -orbitRadius h (-Real.pi / 2) - -1 / 2 = -r - -(1 / 2 : ℝ) by simp only [r]; ring]
          exact habs1
        exact le_of_eq this
    · have h1 := norm_le_pi_norm (orbitCurve h (-Real.pi / 2) - p₂) 1
      have h1' : ‖(orbitCurve h (-Real.pi / 2) - p₂) 1‖ = δ := by
        simp only [Pi.sub_apply, orbitCurve, hray, p₂, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, mul_one, Real.norm_eq_abs]
        rw [show -orbitRadius h (-Real.pi / 2) - -1 / 2 = -r - -(1 / 2 : ℝ) by simp only [r]; ring]
        exact habs1
      linarith
  rw [hdist]
  have hhn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h16h : 16 * h < ε ^ 2 := by
    simp only [h]
    have hden : 0 < 100 * ((n : ℝ) + 1) := by positivity
    rw [mul_one_div, div_lt_iff₀ hden]
    have hN' : 16 < 100 * ε ^ 2 * (N : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 100 * ε ^ 2)).mp hN
      linarith
    nlinarith [sq_pos_of_pos hε]
  nlinarith

lemma normalDerivH₀_p₂ {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} :
    normalDerivH₀ g p₂ = 0 := by
  simp only [normalDerivH₀, dirDeriv, Fin.sum_univ_two, partialDeriv_H₀_zero, partialDeriv_H₀_one,
    H₀x, H₀y, p₂, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma normalDerivH₀_p₁_neg {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetricOn U₀ g) :
    normalDerivH₀ g p₁ < 0 := by
  have hp₁U := p₁_mem_U₀
  have hg11 := metric_g11_pos hg hp₁U
  have hD := metricDet_pos hg hp₁U
  have hX₁ : X₀ p₁ = ![0, 1 / 4] := by
    ext i; fin_cases i <;> simp [X₀, P₀, Q₀, p₁] <;> norm_num
  have hsp : speedSq g p₁ = (1 / 16 : ℝ) * g p₁ 1 1 := by
    simp only [speedSq, gInner, hX₁, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hs_eq : Real.sqrt (speedSq g p₁) = (1 / 4 : ℝ) * Real.sqrt (g p₁ 1 1) := by
    rw [hsp, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
    rw [this]
  have hT₁ : unitT g p₁ = ![0, 1 / Real.sqrt (g p₁ 1 1)] := by
    ext i
    match i with
    | 0 => simp [unitT, hX₁]
    | 1 =>
      simp only [unitT, hX₁, hs_eq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hne : Real.sqrt (g p₁ 1 1) ≠ 0 := (Real.sqrt_pos.mpr hg11).ne'
      field_simp [hne]
  have hω₁ : unitOmega g p₁ 1 = Real.sqrt (g p₁ 1 1) := by
    simp only [unitOmega, hT₁, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add]
    have hne : Real.sqrt (g p₁ 1 1) ≠ 0 := (Real.sqrt_pos.mpr hg11).ne'
    have hsq : Real.sqrt (g p₁ 1 1) ^ 2 = g p₁ 1 1 := Real.sq_sqrt hg11.le
    field_simp [hne]; exact hsq.symm
  have hH₁x : H₀x p₁ = 1 / 8 := by simp [H₀x, p₁]; norm_num
  have hH₁y : H₀y p₁ = 0 := by simp [H₀y, p₁]; ring
  have hval : normalDerivH₀ g p₁ =
      -(Real.sqrt (g p₁ 1 1) / Real.sqrt (metricDet g p₁)) * (1 / 8) := by
    simp only [normalDerivH₀, dirDeriv, Fin.sum_univ_two, partialDeriv_H₀_zero, partialDeriv_H₀_one,
      hH₁x, hH₁y, mul_zero, add_zero, unitN, hω₁, Matrix.cons_val_zero]
    ring
  rw [hval]
  have hpos : 0 < Real.sqrt (g p₁ 1 1) / Real.sqrt (metricDet g p₁) * (1 / 8) := by
    have := Real.sqrt_pos.mpr hg11
    have := Real.sqrt_pos.mpr hD
    positivity
  linarith

end

end OMA.Disproof_mo_277085

/-! ### Main Disproof Theorem -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277085.main) := by
  intro hmain
  open OMA.Disproof_mo_277085 OMA.S_mo_277085 Filter Topology in
  obtain ⟨g, hg, hflat, hgeo⟩ := hmain P₀ Q₀ P₀_deg2 Q₀_deg2 hasCenterAtOrigin_P₀_Q₀
  have hTT0 : ∀ p ∈ Δ₀, covDeriv g (unitT g) (unitT g) p = 0 := fun p hp =>
    covDeriv_T_T_eq_zero hg hgeo hp
  have hNH_cont : ContinuousOn (normalDerivH₀ g) U₀ := by
    have hN_cd := unitN_contDiffOn hg
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (normalDerivH₀ g) U₀ := by
      unfold normalDerivH₀ dirDeriv
      exact ContDiffOn.sum fun i _ =>
        (hN_cd i).mul (partialDeriv_contDiffOn isOpen_U₀ H₀_contDiff.contDiffOn i)
    exact hcd.continuousOn
  have htend1 : Tendsto (fun n : ℕ => normalDerivH₀ g (orbitCurve (1 / (100 * ((n : ℝ) + 1))) Real.pi))
      atTop (𝓝 (normalDerivH₀ g p₁)) :=
    (hNH_cont.continuousAt (isOpen_U₀.mem_nhds p₁_mem_U₀)).tendsto.comp q₁_tendsto_p₁
  have htend2 : Tendsto
      (fun n : ℕ => normalDerivH₀ g (orbitCurve (1 / (100 * ((n : ℝ) + 1))) (-Real.pi / 2)))
      atTop (𝓝 (normalDerivH₀ g p₂)) :=
    (hNH_cont.continuousAt (isOpen_U₀.mem_nhds p₂_mem_U₀)).tendsto.comp q₂_tendsto_p₂
  have heq_seq : ∀ n : ℕ,
      normalDerivH₀ g (orbitCurve (1 / (100 * ((n : ℝ) + 1))) Real.pi) =
      normalDerivH₀ g (orbitCurve (1 / (100 * ((n : ℝ) + 1))) (-Real.pi / 2)) := by
    intro n
    have hh0 : 0 < (1 : ℝ) / (100 * ((n : ℝ) + 1)) := by positivity
    have hh1 : (1 : ℝ) / (100 * ((n : ℝ) + 1)) < 1 / 64 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (64 : ℝ) < 100 * ((n : ℝ) + 1) := by linarith
      exact one_div_lt_one_div_of_lt (by norm_num) this
    exact normalDerivH₀_const_on_level hg hflat hTT0 hh0 hh1
  have htend1' : Tendsto
      (fun n : ℕ => normalDerivH₀ g (orbitCurve (1 / (100 * ((n : ℝ) + 1))) (-Real.pi / 2)))
      atTop (𝓝 (normalDerivH₀ g p₁)) := htend1.congr heq_seq
  have hp_eq : normalDerivH₀ g p₁ = normalDerivH₀ g p₂ := tendsto_nhds_unique htend1' htend2
  rw [normalDerivH₀_p₂] at hp_eq
  linarith [normalDerivH₀_p₁_neg hg]

