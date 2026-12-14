import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H1.R1.H1
(Short-Arc Straightening and Curvature Transfer, `n ≥ 6`, `0 < τ ≤ 1/1000`)

Follows Teng Zhang (arXiv:2611.12830, Sections 3 and 6):
- `H1`: Finite 1D Hausdorff length of the lemniscate `{z : ℂ | ‖p.eval z‖ = 1}` for every
  monic nonconstant polynomial `p : ℂ[X]`.
- `H2`: Short-arc Möbius normalization (`lem:short-arc-normalization`) for centered monic
  degree-`n` (`6 ≤ n`) polynomials `p` with unit critical values and critical-value diameter
  `4τ / (1 + τ²)` (`0 < τ ≤ 1/1000`), producing `F`, the Möbius continuation `P : ℝ → ℂ[X]`,
  and `σ` (`σ^n = 2iτ`) preserving `lemniscateLength p`.
- `H3`: Curvature transfer bound (`lem:curvature256`) comparing the line deficit `Δ(F, ℝ)` to
  `(2τ)^(-1/n) * (ℓ(X^n - 1) - ℓ(1 + 2iτ (P 1)(z / σ)))`.

In `main`, `lemniscateLength` finiteness from `H1` converts the real difference inequality in `H3`
into the `ENNReal` inequality required by `OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1.H1`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1

open Polynomial Complex MeasureTheory Set
open scoped ENNReal

section Helpers

private lemma line_ncard_le_natDegree {n : ℕ} {F : ℂ[X]} (hFd : F.natDegree = n)
    (θ h : ℝ) :
    ({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard ≤ n := by
  classical
  let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let L : ℂ[X] := C e * (X + C ((h : ℂ) * Complex.I))
  let q : ℂ[X] := F.comp L
  have hL_deg : L.natDegree ≤ 1 := by
    have h1 : (X + C ((h : ℂ) * Complex.I) : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_X_add_C ((h : ℂ) * Complex.I)).le
    exact (natDegree_C_mul_le e _).trans h1
  have hq_deg : q.natDegree ≤ n := by
    calc q.natDegree ≤ F.natDegree * L.natDegree := natDegree_comp_le
      _ ≤ n * 1 := by rw [hFd]; exact Nat.mul_le_mul_left n hL_deg
      _ = n := mul_one n
  let v : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (q.coeff k).im * X ^ k
  have hv_deg : v.natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  have hv_eval : ∀ x : ℝ,
      v.eval x = (F.eval (e * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
    intro x
    have hL_eval : L.eval (x : ℂ) = e * ((x : ℂ) + (h : ℂ) * Complex.I) := by
      simp [L]
    have hq_eval : q.eval (x : ℂ) = F.eval (e * ((x : ℂ) + (h : ℂ) * Complex.I)) := by
      simp [q, eval_comp, hL_eval]
    rw [← hq_eval, eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg), Complex.im_sum]
    simp only [v, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_pow, mul_comm (q.coeff k) (((x ^ k : ℝ) : ℂ)), Complex.im_ofReal_mul,
      mul_comm]
  have hset : {x : ℝ | (F.eval (e * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {x : ℝ | v.eval x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, hv_eval]
  rw [hset]
  by_cases hv0 : v = 0
  · have huniv : {x : ℝ | v.eval x = 0} = Set.univ := by simp [hv0]
    rw [huniv, Set.infinite_univ.ncard]
    exact Nat.zero_le n
  · have hsub : {x : ℝ | v.eval x = 0} ⊆ (v.roots.toFinset : Set ℝ) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hv0]
      exact hx
    calc ({x : ℝ | v.eval x = 0}).ncard
        ≤ (v.roots.toFinset : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub (v.roots.toFinset.finite_toSet)
      _ = v.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ v.roots.card := Multiset.toFinset_card_le _
      _ ≤ v.natDegree := Polynomial.card_roots' _
      _ ≤ n := hv_deg

private lemma line_deficit_nonneg {n : ℕ} {F : ℂ[X]} (hFd : F.natDegree = n) :
    0 ≤ (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
  refine mul_nonneg (by norm_num) ?_
  refine MeasureTheory.integral_nonneg fun θ => ?_
  refine MeasureTheory.integral_nonneg fun h => ?_
  have hle : (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast line_ncard_le_natDegree hFd θ h
  simp only [Pi.zero_apply]
  exact sub_nonneg.mpr hle

end Helpers

/-- Finite 1D Hausdorff measure of the lemniscate of any monic nonconstant polynomial. -/
def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → 1 ≤ p.natDegree → Erdos114.lemniscateLength p ≠ ⊤

/-- Short-arc Möbius normalization (`lem:short-arc-normalization`) for `6 ≤ n`, `0 < τ ≤ 1/1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
    (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    ∀ τ : ℝ, 0 < τ → τ ≤ (1 / 1000 : ℝ) →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧
        ‖p.eval x - p.eval y‖ = 4 * τ / (1 + τ ^ 2)) →
      (∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
        ‖p.eval x - p.eval y‖ ≤ 4 * τ / (1 + τ ^ 2)) →
      ∃ (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
        F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
        (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
        (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
        (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
        P 0 = F ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
          ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
            (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) ∧
        σ ^ n = 2 * Complex.I * (τ : ℂ) ∧
        Erdos114.lemniscateLength p = Erdos114.lemniscateLength
          (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X))

/-- Curvature transfer bound (`lem:curvature256`) for `6 ≤ n`, `0 < τ ≤ 1/1000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
    0 < τ → τ ≤ (1 / 1000 : ℝ) →
    F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    σ ^ n = 2 * Complex.I * (τ : ℂ) →
    ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) -
      (2 * τ) ^ (-(n : ℝ)⁻¹) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        (Erdos114.lemniscateLength
          (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X))).toReal) ≤
      64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - (n : ℝ)⁻¹)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hn p hp hdp hcp hp_unit τ hτ0 hτ1000 hdiam_eq hdiam_le
  obtain ⟨F, P, σ, hFm, hFd, hFc, hFre, ⟨a, ha, hFa⟩, ⟨b, hb, hFb⟩, hP0, hflow, hσ, hlen⟩ :=
    h2 n hn p hp hdp hcp hp_unit τ hτ0 hτ1000 hdiam_eq hdiam_le
  have hF_diam : ∃ x y : ℂ, F.derivative.IsRoot x ∧ F.derivative.IsRoot y ∧
      ‖F.eval x - F.eval y‖ = 2 := ⟨a, b, ha, hb, by rw [hFa, hFb]; norm_num⟩
  have hF_le : ∀ x y : ℂ, F.derivative.IsRoot x → F.derivative.IsRoot y →
      ‖F.eval x - F.eval y‖ ≤ 2 := by
    intro x y hx hy
    obtain ⟨hxi, hxr⟩ := hFre x hx
    obtain ⟨hyi, hyr⟩ := hFre y hy
    have hxy : F.eval x - F.eval y = (((F.eval x).re - (F.eval y).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hxi, hyi]
    rw [hxy, Complex.norm_real, Real.norm_eq_abs]
    have hx' := abs_le.mp hxr
    have hy' := abs_le.mp hyr
    rw [abs_le]
    constructor <;> linarith
  have hcurv := h3 n hn τ F P σ hτ0 hτ1000 hFm hFd hFc hFre hP0 hflow hσ
  rw [← hlen] at hcurv
  set Δ : ℝ := (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
    (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))
  set E : ℝ := 64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - (n : ℝ)⁻¹)
  set c : ℝ := (2 * τ) ^ ((n : ℝ)⁻¹)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_mul : c * (2 * τ) ^ (-(n : ℝ)⁻¹) = 1 := by
    dsimp only [c]
    rw [← Real.rpow_add (by positivity : 0 < 2 * τ), add_neg_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left hcurv hc_pos.le
  have hmul_eq : c * (Δ - (2 * τ) ^ (-(n : ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        (Erdos114.lemniscateLength p).toReal)) =
      c * Δ - ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
        (Erdos114.lemniscateLength p).toReal) := by
    calc c * (Δ - (2 * τ) ^ (-(n : ℝ)⁻¹) *
          ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
            (Erdos114.lemniscateLength p).toReal))
        = c * Δ - (c * (2 * τ) ^ (-(n : ℝ)⁻¹)) *
            ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
              (Erdos114.lemniscateLength p).toReal) := by ring
      _ = c * Δ - ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
            (Erdos114.lemniscateLength p).toReal) := by rw [hc_mul, one_mul]
  rw [hmul_eq] at hmul
  have hreal_ineq : (Erdos114.lemniscateLength p).toReal + c * Δ ≤
      (Erdos114.lemniscateLength (X ^ n - 1)).toReal + c * E := by
    linarith
  have hp_fin : Erdos114.lemniscateLength p ≠ ⊤ := h1 p hp (by omega)
  have hmod_mon : (X ^ n - 1 : ℂ[X]).Monic := by
    simpa [Polynomial.C_1] using monic_X_pow_sub_C (1 : ℂ) (by omega : n ≠ 0)
  have hmod_deg : (X ^ n - 1 : ℂ[X]).natDegree = n := by
    simpa [Polynomial.C_1] using natDegree_X_pow_sub_C (R := ℂ) (n := n) (r := (1 : ℂ))
  have hmod_fin : Erdos114.lemniscateLength (X ^ n - 1) ≠ ⊤ :=
    h1 (X ^ n - 1) hmod_mon (by omega)
  have hΔ_nn : 0 ≤ c * Δ := mul_nonneg hc_pos.le (line_deficit_nonneg hFd)
  have hE_nn : 0 ≤ c * E := by dsimp only [c, E]; positivity
  refine ⟨F, hFm, hFd, hFc, hF_diam, hF_le, ?_⟩
  rw [← ENNReal.ofReal_toReal hp_fin, ← ENNReal.ofReal_toReal hmod_fin,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hΔ_nn,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hE_nn]
  exact ENNReal.ofReal_le_ofReal hreal_ineq

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R1_H1_R1
