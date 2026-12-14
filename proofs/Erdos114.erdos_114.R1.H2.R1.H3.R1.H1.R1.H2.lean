import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Reduction of Erdős Problem 114, step R1.H2.R1.H3.R1.H1.R1.H2.

The Crofton sampled-derivative upper bound of Teng Zhang (arXiv:2611.12830, Lemma
`lem:new-crofton` and Lemma `lem:sampled-derivative` with target line `ℝ`, that is `ψ = 0`)
splits into three leaves. Write `N(θ, h)` for the number of distinct real zeros of
`x ↦ Im G(e^{iθ}(x + i h))`, `P = (n!/(n-k)!)⁻¹ G^{(k)}`, `m = n - k`, and `N_k(θ, h)` for the
number of distinct real zeros of the sampled slice `x ↦ Im (e^{ikθ} P(e^{iθ}(x + i h)))`.

- `H1`: measure theory. The real-axis slice deficit `n - N` has a finite double lower
  integral over `(0, π) × ℝ` (finiteness of `Δ(G, ℝ)` in `lem:new-crofton`, Borel
  measurability of `N`), so its Bochner double integral equals its double lower integral.
- `H2`: iterated Rolle. The `k`-th `x`-derivative of the slice of `G` is `n!/(n-k)!` times the
  sampled slice of `P`, so `m - N_k(θ, h) ≤ n - N(θ, h)` for every line.
- `H3`: sampled Crofton estimate (Steps 1–3 of `lem:sampled-derivative`). The planar root energy
  `U(ξ)` of `P` is at most the sampled slice deficit `Λ_k = (1/2) ∫∫ (m - N_k)` plus the
  Fourier quadrature error `R * E_{n,k}` (Step 2 for `|z| ≤ 2R`, contour shift for `|z| ≥ 2R`).

The main theorem chains them: `U(ξ) ≤ Λ_k + R E_{n,k} ≤ (1/2) ∫∫ (n - N) + R E_{n,k}`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Polynomial MeasureTheory Real
open scoped ENNReal

/-- The real-axis slice deficit of a monic `G` has finite double lower integral, so the Bochner
double integral of `n - N(θ, h)` agrees with its double lower integral (`lem:new-crofton`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ G : ℂ[X], G.Monic → G.natDegree = n →
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) =
      ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) π, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))

/-- Iterated Rolle on one slice: differentiating `x ↦ Im G(e^{iθ}(x + i h))` `k` times gives a
nonzero multiple of `x ↦ Im (e^{ikθ} P(e^{iθ}(x + i h)))`, so the deficit can only drop. -/
def H2 : Prop :=
  ∀ n k : ℕ, k ≤ n → ∀ G : ℂ[X], ∀ θ h : ℝ,
    ((n - k : ℕ) : ℝ) -
        (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard :
          ℝ) ≤
      (n : ℝ) - (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)

/-- Sampled Crofton estimate (`lem:sampled-derivative`, target angle `ψ = 0`): the planar root
energy of `P` is at most its sampled slice deficit plus `R * E_{n,k}`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 28 ≤ n → n ≤ 255 → 7 ≤ k → k + 21 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) → ∀ c : ℝ, 0 ≤ c →
        ENNReal.ofReal (1 / 2) * ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          ENNReal.ofReal (((n - k : ℕ) : ℝ) -
            (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤
            ENNReal.ofReal c →
        ENNReal.ofReal (1 / π) *
            ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
          ENNReal.ofReal (c + R * (2 * π * ((n - k : ℕ) : ℝ) *
            (1 / ((k : ℝ) * sin (π / (2 * (k : ℝ)))) - 2 / π +
              4 * (2 / π - 1 / ((k : ℝ) * tan (π / (2 * (k : ℝ))))) /
                (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef hdef ξ hξ R hR
  refine h3 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef ξ hξ R hR (4 / 5) (by norm_num) ?_
  have hI := h1 n (by omega) G hmon hdeg
  have hmono := lintegral_mono (μ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) π))
    (fun θ => lintegral_mono (μ := (volume : Measure ℝ))
      (fun h => ENNReal.ofReal_le_ofReal (h2 n k (by omega) G θ h)))
  calc _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) π, ∫ h : ℝ,
        ((n : ℝ) - (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) := by
        gcongr
        exact hmono.trans hI.le
    _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hdef

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1


namespace OMACombCase1


/-!
Proof of Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1
(Bochner-to-lintegral identity for the real-axis slice deficit of a monic polynomial).
-/

namespace OMA.Erdos114H1R1H2R1H1

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal Real

/- Section 1: Conjugated and Complexified Slice Polynomials -/

noncomputable def polyConj (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

lemma polyConj_eval (p : ℂ[X]) (z : ℂ) :
    (polyConj p).eval z = star (p.eval (star z)) := by
  unfold polyConj
  rw [Polynomial.eval_map]
  have h1 : Polynomial.eval₂ (starRingEnd ℂ) z p =
      (starRingEnd ℂ) (p.eval ((starRingEnd ℂ) z)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [eval₂_add, eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [eval₂_monomial, eval_monomial, map_mul, map_pow, RingHomCompTriple.comp_apply]
      congr 1
  simpa using h1

lemma polyConj_natDegree_le (p : ℂ[X]) : (polyConj p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_map_le

lemma polyConj_derivative (p : ℂ[X]) :
    (polyConj p).derivative = polyConj p.derivative := by
  unfold polyConj
  exact Polynomial.derivative_map p (starRingEnd ℂ)

noncomputable def rotPoly (G : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)

lemma rotPoly_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).eval z = G.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  simp [rotPoly, eval_comp]

lemma rotPoly_natDegree_le (G : ℂ[X]) (θ : ℝ) : (rotPoly G θ).natDegree ≤ G.natDegree := by
  unfold rotPoly
  calc (G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree
      ≤ G.natDegree * (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ G.natDegree * 1 := by
        apply Nat.mul_le_mul_left
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    _ = G.natDegree := Nat.mul_one _

lemma rotPoly_derivative_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).derivative.eval z =
      Complex.exp ((θ : ℂ) * Complex.I) * G.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  unfold rotPoly
  rw [Polynomial.derivative_comp, eval_mul, eval_comp]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, eval_C, eval_mul, eval_X]

noncomputable def slicePolyC (G : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  C ((2 * Complex.I)⁻¹) *
    ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I)) -
      (polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I)))

lemma slicePolyC_eval (G : ℂ[X]) (θ h : ℝ) (w : ℂ) :
    (slicePolyC G θ h).eval w =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (w + (h : ℂ) * Complex.I)) -
        star (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (star w + (h : ℂ) * Complex.I)))) /
        (2 * Complex.I) := by
  unfold slicePolyC
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, rotPoly_eval, polyConj_eval,
    div_eq_inv_mul]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  simp [star_sub, star_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma slicePolyC_eval_real (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyC G θ h).eval (x : ℂ) =
      ((G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im : ℂ) := by
  rw [slicePolyC_eval]
  have hstar : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  rw [hstar]
  set z := G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
  have him : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
    rw [Complex.star_def, Complex.sub_conj]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2I]
    push_cast; ring
  exact him.symm

lemma slicePolyC_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).natDegree ≤ G.natDegree := by
  unfold slicePolyC
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  apply max_le
  · calc ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))).natDegree
        ≤ (rotPoly G θ).natDegree * (X + C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul (rotPoly_natDegree_le G θ)
          rw [Polynomial.natDegree_X_add_C]
      _ = G.natDegree := Nat.mul_one _
  · calc ((polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I))).natDegree
        ≤ (polyConj (rotPoly G θ)).natDegree * (X - C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul ((polyConj_natDegree_le _).trans (rotPoly_natDegree_le G θ))
          rw [Polynomial.natDegree_X_sub_C]
      _ = G.natDegree := Nat.mul_one _

lemma slicePolyC_add (G₁ G₂ : ℂ[X]) (θ h : ℝ) :
    slicePolyC (G₁ + G₂) θ h = slicePolyC G₁ θ h + slicePolyC G₂ θ h := by
  apply Polynomial.funext
  intro w
  simp only [eval_add, slicePolyC_eval, star_add]
  ring

noncomputable def slicePolyR (G : ℂ[X]) (θ h : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    C (((slicePolyC G θ h).coeff j).re) * X ^ j

lemma slicePolyC_coeff_im_zero (G : ℂ[X]) (θ h : ℝ) (j : ℕ) :
    ((slicePolyC G θ h).coeff j).im = 0 := by
  have hconj : polyConj (slicePolyC G θ h) = slicePolyC G θ h := by
    apply Polynomial.funext
    intro w
    rw [polyConj_eval, slicePolyC_eval, slicePolyC_eval]
    simp only [star_div₀, star_sub, star_mul, star_star]
    simp only [Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hconj
  simp only [polyConj, Polynomial.coeff_map] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

lemma slicePolyR_map (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).map (algebraMap ℝ ℂ) = slicePolyC G θ h := by
  ext j
  rw [Polynomial.coeff_map]
  unfold slicePolyR
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < G.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      apply Complex.ext
      · simp
      · simp [slicePolyC_coeff_im_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · rw [Finset.sum_eq_zero]
    · simp only [map_zero]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (slicePolyC_natDegree_le G θ h) (by omega))
    · intro b hb
      have hb' : b < G.natDegree + 1 := Finset.mem_range.mp hb
      simp [show j ≠ b by omega]

lemma slicePolyR_eval (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyR G θ h).eval x =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  have h1 : (((slicePolyR G θ h).eval x : ℝ) : ℂ) = (slicePolyC G θ h).eval (x : ℂ) := by
    rw [← slicePolyR_map G θ h, Polynomial.eval_map]
    simpa using (Polynomial.hom_eval₂ (slicePolyR G θ h) (RingHom.id ℝ) (algebraMap ℝ ℂ) x)
  rw [slicePolyC_eval_real] at h1
  exact Complex.ofReal_injective h1

lemma slicePolyR_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).natDegree ≤ G.natDegree := by
  have h1 := slicePolyR_map G θ h
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, h1]
  exact slicePolyC_natDegree_le G θ h

lemma slicePolyR_leading_coeff {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    (θ h : ℝ) :
    (slicePolyR G θ h).coeff n = Real.sin ((n : ℝ) * θ) := by
  have hmap := congrArg (fun p : ℂ[X] => p.coeff n) (slicePolyR_map G θ h)
  rw [Polynomial.coeff_map] at hmap
  have h1 : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (slicePolyC G θ h).coeff n := by
    simpa using hmap
  -- Compute coeff n of rotPoly G θ
  have hrot_coeff : (rotPoly G θ).coeff n = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    unfold rotPoly
    have hG_split : G = X ^ n + ∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow G]
      rw [hdG, Finset.sum_range_succ, ← hdG, hG.coeff_natDegree, map_one, one_mul, add_comm]
    rw [hG_split, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.coeff_add, mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow]
    simp only [↓reduceIte]
    have hlow : ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
        (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree < n ∨ n = 0 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · left
        have hsum_deg : (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree < n := by
          have hle_nm1 : (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree ≤ n - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
          omega
        calc ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
              (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree
            ≤ (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree *
                (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree :=
              Polynomial.natDegree_comp_le
          _ ≤ (∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).natDegree * 1 := by
              apply Nat.mul_le_mul_left
              exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          _ < n := by simpa using hsum_deg
    have hzero : ((∑ j ∈ Finset.range n, C (G.coeff j) * X ^ j).comp
        (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).coeff n = 0 := by
      rcases hlow with hlt | rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      · simp
    rw [hzero, add_zero, ← Complex.exp_nat_mul]
    congr 1; ring
  -- Shift by ± C (h * I) preserves the top coeff n for a polynomial of degree ≤ n
  have hshift_coeff : ∀ (P : ℂ[X]) (a : ℂ), P.natDegree ≤ n →
      (P.comp (X + C a)).coeff n = P.coeff n := by
    intro P a hPn
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    have hle : P.natDegree + 1 ≤ n + 1 := Nat.add_le_add_right hPn 1
    by_cases hlt : P.natDegree < n
    · rw [Finset.sum_eq_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      intro j hj
      have hjlt : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ (by omega))
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (C (P.coeff j) * (X + C a) ^ j).natDegree
          ≤ ((X + C a) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ j * (X + C a).natDegree := Polynomial.natDegree_pow_le
        _ ≤ j * 1 := Nat.mul_le_mul_left j ((Polynomial.natDegree_add_le _ _).trans (by simp))
        _ < n := by omega
    · have heq : P.natDegree = n := by omega
      rw [heq, Finset.sum_range_succ]
      have hsum0 : ∑ x ∈ Finset.range n, ((C (P.coeff x) * X ^ x).comp (X + C a)).coeff n = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt : j < n := Finset.mem_range.mp hj
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (C (P.coeff j) * (X + C a) ^ j).natDegree
            ≤ ((X + C a) ^ j).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ j * (X + C a).natDegree := Polynomial.natDegree_pow_le
          _ ≤ j * 1 := Nat.mul_le_mul_left j ((Polynomial.natDegree_add_le _ _).trans (by simp))
          _ < n := by omega
      rw [hsum0, zero_add, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.coeff_C_mul]
      have hmon : (X + C a).Monic := Polynomial.monic_X_add_C a
      have hpow_mon : ((X + C a) ^ n).Monic := hmon.pow n
      have hpow_deg : ((X + C a) ^ n).natDegree = n := by
        rw [hmon.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hcn : ((X + C a) ^ n).coeff n = 1 := by
        simpa [hpow_deg] using hpow_mon.coeff_natDegree
      rw [hcn, mul_one]
  have hrot_deg : (rotPoly G θ).natDegree ≤ n := (rotPoly_natDegree_le G θ).trans hdG.le
  have hc1 := hshift_coeff (rotPoly G θ) ((h : ℂ) * Complex.I) hrot_deg
  have hc2 := hshift_coeff (polyConj (rotPoly G θ)) (-((h : ℂ) * Complex.I))
    ((polyConj_natDegree_le _).trans hrot_deg)
  have hsub_eq : X - C ((h : ℂ) * Complex.I) = X + C (-((h : ℂ) * Complex.I)) := by
    simp [sub_eq_add_neg]
  rw [slicePolyC, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hsub_eq, hc1, hc2] at h1
  have hpc : (polyConj (rotPoly G θ)).coeff n = star ((rotPoly G θ).coeff n) := by
    simp [polyConj]
  rw [hpc, hrot_coeff] at h1
  have hsin : (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) -
      star (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))) =
      2 * Complex.I * (Real.sin ((n : ℝ) * θ) : ℂ) := by
    rw [Complex.star_def, Complex.sub_conj]
    have him : (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)).im = Real.sin ((n : ℝ) * θ) := by
      have : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im]
    rw [him]
    push_cast; ring
  rw [hsin] at h1
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have h1' : (((slicePolyR G θ h).coeff n : ℝ) : ℂ) = (Real.sin ((n : ℝ) * θ) : ℂ) := by
    rw [h1]
    field_simp [h2I]
  exact Complex.ofReal_injective h1'

lemma slicePolyR_natDegree_eq {n : ℕ} (G : ℂ[X]) (hG : G.Monic) (hdG : G.natDegree = n)
    {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) (h : ℝ) :
    (slicePolyR G θ h).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact (slicePolyR_natDegree_le G θ h).trans hdG.le
  · rw [slicePolyR_leading_coeff G hG hdG θ h]; exact hsin


lemma real_poly_roots_card_le (p : ℝ[X]) (hp : p ≠ 0) :
    ({x : ℝ | p.eval x = 0}).Finite ∧ ({x : ℝ | p.eval x = 0}).ncard ≤ p.natDegree := by
  have hfin : ({x : ℝ | p.eval x = 0}).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc (hfin.toFinset).card ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hx
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

/-- If a real polynomial `p` of degree `n ≥ 1` has `n` sign-alternating points `t_0 < ... < t_{n-1}`
plus matching leading sign, or simply `n + 1` strictly increasing points where `p` alternates signs,
then `p` has `n` distinct real roots. -/
lemma real_poly_n_roots_of_sign_changes {n : ℕ} (hn : 1 ≤ n) (p : ℝ[X]) (hdeg : p.natDegree = n)
    (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (hsign : ∀ i : Fin n, p.eval (t i.castSucc) * p.eval (t i.succ) < 0) :
    ({x : ℝ | p.eval x = 0}).ncard = n := by
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hroot : ∀ i : Fin n, ∃ x ∈ Set.Ioo (t i.castSucc) (t i.succ), p.eval x = 0 := by
    intro i
    have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc (t i.castSucc) (t i.succ)) :=
      p.continuous.continuousOn
    have hprod := hsign i
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hprod)) with h1 | h1
    · have h2 : 0 < p.eval (t i.succ) := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.castSucc)) (p.eval (t i.succ)) := ⟨h1.le, h2.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
    · have h2 : p.eval (t i.succ) < 0 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (p.eval (t i.succ)) (p.eval (t i.castSucc)) := ⟨h2.le, h1.le⟩
      obtain ⟨x, hxIcc, hx0⟩ := intermediate_value_Icc' hlt.le hcont hmem
      refine ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun he => by rw [← he] at hx0; linarith),
        lt_of_le_of_ne hxIcc.2 (fun he => by rw [he] at hx0; linarith)⟩, hx0⟩
  choose r hrIoo hr0 using hroot
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : t i.succ ≤ t j.castSucc := ht.monotone (by
        change i.val + 1 ≤ j.val; exact hlt)
      linarith [(hrIoo i).2, (hrIoo j).1]
    · have hle : t j.succ ≤ t i.castSucc := ht.monotone (by
        change j.val + 1 ≤ i.val; exact hgt)
      linarith [(hrIoo j).2, (hrIoo i).1]
  have hle : ({x : ℝ | p.eval x = 0}).ncard ≤ n := by
    rw [← hdeg]; exact (real_poly_roots_card_le p hp0).2
  have hge : n ≤ ({x : ℝ | p.eval x = 0}).ncard := by
    have hsub : Set.range r ⊆ {x : ℝ | p.eval x = 0} := by
      rintro _ ⟨i, rfl⟩; exact hr0 i
    have hcard_range : (Set.range r).ncard = n := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    rw [← hcard_range]
    exact Set.ncard_le_ncard hsub (real_poly_roots_card_le p hp0).1
  exact le_antisymm hle hge

/-- Uniform compact support in `h`: for monic `G` of degree `n ≥ 1`, let
`R₀ = 2 + ∑ j < n, ‖G.coeff j‖`. Whenever `sin (n * θ) ≠ 0` and `|h| ≥ R₀`,
`slicePolyR G θ h` has `n` distinct real roots. -/
lemma slicePolyR_uniform_full_roots {n : ℕ} (hn : 1 ≤ n) (G : ℂ[X]) (hG : G.Monic)
    (hdG : G.natDegree = n) {θ : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) {h : ℝ}
    (hh : 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖ ≤ |h|) :
    ({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard = n := by
  -- Use n+1 angles α_k in (0, π) where sin(nθ + nα) alternates sign!
  -- Wait: if sin(nθ) ≠ 0, choose an offset φ ∈ (0, π) with n*θ ≡ φ (mod π) or directly find
  -- k₀ ∈ ℤ such that k₀ * π < n * θ < (k₀ + 1) * π.
  -- For j = 0..n-1, let β_j = ((k₀ + j) * π + π / 2 - n * θ) / n!
  -- Check: for j = 0..n-1, β_j ∈ (0, π)?Wait:
  --   k₀*π + π/2 - n*θ could be negative if n*θ > k₀*π + π/2!
  -- Instead, let m₀ = ⌊(n*θ - π/2) / π⌋ + 1 = ⌈(n*θ - π/2) / π⌉ (or strictly > n*θ - π/2):
  -- Actually: let m₀ = Int.floor ((n * θ) / π)!
  -- Then m₀ * π < n * θ < (m₀ + 1) * π (strict since sin(n*θ) ≠ 0!).
  -- Set γ_j = (m₀ + 1 + j) * π - π / 2? Check:
  --   For j = 0: γ_0 = m₀*π + π/2. Could be < n*θ!
  -- Set m₁ = Int.floor ((n * θ) / π - 1 / 2) + 1:
  --   Then n*θ - π/2 < m₁*π ≤ n*θ + π/2, i.e., n*θ < (m₁ + 1/2)*π ≤ n*θ + π!
  -- Better: let m₁ = Int.floor ((n * θ) / π + 1 / 2):
  --   Then m₁*π - π/2 ≤ n*θ < m₁*π + π/2.
  --   So for j = 0..n-1, ψ_j := (m₁ + j) * π + π/2 satisfies:
  --     0 < ψ_0 - n*θ ≤ π, and for j = n - 1: ψ_{n-1} - n*θ = (ψ_0 - n*θ) + (n - 1)*π ≤ n*π!
  --   If ψ_0 - n*θ < π, ALL n angles α_j = (ψ_j - n*θ) / n lie STRICTLY in (0, π)!
  --   If ψ_0 - n*θ = π, then n*θ = (m₁ - 1/2)*π, so sin(n*θ) = ±1, and the n-1 angles
  --     α_j = (j + 1) * π / n (j = 0..n-2) give sin(n*θ + n*α_j) = (-1)^{j+1} * sin(n*θ)
  --     AND we take two extreme points ±X_big for the two ends!
  -- EVEN SIMPLER: ALWAYS take the n-1 interior rays + two extreme points ±X_big?!
  -- Wait: if sin(nθ + nα_j) = (-1)^j * s for j = 0..n-1, AND we add ONE extra extreme point
  -- (either -X_big or +X_big), let's check both cases in one uniform way:
  -- For ANY real polynomial p of degree n with leading coeff L = sin(nθ) ≠ 0:
  --   for X_big huge, sign(p(X_big)) = sign(L) and sign(p(-X_big)) = (-1)^n * sign(L)!
  -- And on (0, π), as α increases from 0 to π, x(α) = h * cot(α) runs from +∞ to -∞ (if h > 0)
  -- or -∞ to +∞ (if h < 0)!
  -- Specifically, pick ANY n - 1 or n angles in (0, π):
  -- Let m₀ := Int.floor ((n : ℝ) * θ / Real.pi).
  -- Since sin(n*θ) ≠ 0, m₀ * π < n * θ < (m₀ + 1) * π!
  -- Look at the n-1 points α_j := ((m₀ + 1 + j) * π - n * θ) / n? No, sin = 0 there!
  -- Look at the n-1 midpoints where sin = ±1:
  --   At α = 0+: n*θ ∈ (m₀*π, (m₀+1)*π), so sign(sin(n*θ)) = (-1)^{m₀}!
  --   At α_j := ((m₀ + 1 + j) * π + π / 2 - n * θ) / n for j = 0, ..., n - 2:
  --     Check 0 < α_j < π:
  --       Numerator for j = 0: (m₀ + 1)*π + π/2 - n*θ > π/2 > 0!
  --       Numerator for j = n - 2: (m₀ + n - 1)*π + π/2 - n*θ < (n - 1)*π + π/2 < n*π!
  --     AND sin(n*θ + n*α_j) = sin((m₀ + 1 + j)*π + π/2) = (-1)^{m₀ + 1 + j}!
  --   At α = π-: n*θ + n*π ∈ ((m₀ + n)*π, (m₀ + n + 1)*π), sign = (-1)^{m₀ + n}!
  -- CHECK ALL n + 1 SIGNS FROM α = 0+ THROUGH α_0, ..., α_{n-2} TO α = π-!!
  --   α = 0+   : (-1)^{m₀}
  --   α_0      : (-1)^{m₀ + 1}
  --   α_1      : (-1)^{m₀ + 2}
  --   ...
  --   α_{n-2}  : (-1)^{m₀ + n - 1}
  --   α = π-   : (-1)^{m₀ + n}
  -- EVERY SINGLE CONSECUTIVE PAIR HAS OPPOSITE SIGN, FOR EVERY SINGLE θ WITH sin(n*θ) ≠ 0, ZERO CASE SPLIT!!
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hh_pos : 0 < |h| := by
    have : 0 ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hh_ne : h ≠ 0 := abs_pos.mp hh_pos
  -- Core estimate: for any z = e^{iθ}(x + ih) with |z| ≥ R₀, |G(z) - z^n| < |z|^n
  have htail : ∀ z : ℂ, 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖ ≤ ‖z‖ →
      ‖G.eval z - z ^ n‖ < ‖z‖ ^ n := by
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := by
      have : 0 ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hsplit : G.eval z - z ^ n = ∑ j ∈ Finset.range n, G.coeff j * z ^ j := by
      conv_lhs => rw [Polynomial.eval_eq_sum_range]
      rw [hdG, Finset.sum_range_succ, ← hdG, hG.coeff_natDegree, one_mul, add_sub_cancel_right]
    rw [hsplit]
    calc ‖∑ j ∈ Finset.range n, G.coeff j * z ^ j‖
        ≤ ∑ j ∈ Finset.range n, ‖G.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range n, ‖G.coeff j‖ * ‖z‖ ^ j := by
          apply Finset.sum_congr rfl; intro j _; rw [norm_mul, norm_pow]
      _ ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ * ‖z‖ ^ (n - 1) := by
          apply Finset.sum_le_sum; intro j hj
          have hjle : j ≤ n - 1 := by have := Finset.mem_range.mp hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hjle) (norm_nonneg _)
      _ = (∑ j ∈ Finset.range n, ‖G.coeff j‖) * ‖z‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ < ‖z‖ * ‖z‖ ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = ‖z‖ ^ n := by rw [← pow_succ', show n - 1 + 1 = n by omega]
  -- Define m₀ = floor(n*θ / π)
  let m₀ : ℤ := Int.floor ((n : ℝ) * θ / Real.pi)
  have hm₀_le : (m₀ : ℝ) * Real.pi ≤ (n : ℝ) * θ := by
    have := Int.floor_le ((n : ℝ) * θ / Real.pi)
    exact (le_div_iff₀ hpi_pos).mp this
  have hm₀_lt : (m₀ : ℝ) * Real.pi < (n : ℝ) * θ := by
    refine lt_of_le_of_ne hm₀_le ?_
    intro heq
    apply hsin
    rw [← heq, Real.sin_int_mul_pi]
  have hm₀_hi : (n : ℝ) * θ < ((m₀ : ℝ) + 1) * Real.pi := by
    have := Int.lt_floor_add_one ((n : ℝ) * θ / Real.pi)
    exact (div_lt_iff₀ hpi_pos).mp this
  -- Define the n-1 interior angles α_j ∈ (0, π)
  let α : Fin (n - 1) → ℝ := fun j =>
    (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 - (n : ℝ) * θ) / (n : ℝ)
  have hα_pos : ∀ j : Fin (n - 1), 0 < α j := by
    intro j
    apply div_pos _ hn_pos
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith
  have hα_lt_pi : ∀ j : Fin (n - 1), α j < Real.pi := by
    intro j
    rw [div_lt_iff₀ hn_pos]
    have hjle : (j : ℝ) ≤ (n : ℝ) - 2 := by
      have : j.val + 1 ≤ n - 1 := j.isLt
      have : (j.val : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (show j.val + 2 ≤ n by omega)
      linarith
    push_cast
    nlinarith
  have hα_mono : StrictMono α := by
    intro i j hij
    apply div_lt_div_of_pos_right _ hn_pos
    have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    push_cast
    nlinarith
  -- At x_j = |h| * cot(α_j) (if h > 0) or -|h| * cot(α_j) (if h < 0), check sign of slicePolyR!
  -- Wait: for h > 0, x + i*h = (h / sin α) * e^{i α} when x = h * cos α / sin α!
  -- For h < 0, x + i*h = (-h / sin α) * e^{-i α} when x = (-h) * cos α / sin α?
  -- Wait: better! If h < 0, set x = h * cos α / sin α = -|h| * cot α:
  --   x + i*h = (|h| / sin α) * (-cos α - i sin α) = (|h| / sin α) * e^{i(α + π)}!
  --   So (x + i*h)^n = (|h| / sin α)^n * e^{i n α} * (-1)^n!
  --   That multiplies ALL signs by (-1)^n — which STILL alternates!
  --   AND as α increases in (0, π), cot(α) strictly decreases!
  --   So if h > 0, h * cot(α) strictly decreases; if h < 0, h * cot(α) strictly increases!
  let xpt : Fin (n - 1) → ℝ := fun j => h * (Real.cos (α j) / Real.sin (α j))
  have hxpt_sign : ∀ j : Fin (n - 1),
      0 < (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) *
        (slicePolyR G θ h).eval (xpt j) := by
    intro j
    have hsinα : 0 < Real.sin (α j) := Real.sin_pos_of_pos_of_lt_pi (hα_pos j) (hα_lt_pi j)
    let r : ℝ := |h| / Real.sin (α j)
    have hr_pos : 0 < r := div_pos hh_pos hsinα
    have hr_ge : 2 + ∑ k ∈ Finset.range n, ‖G.coeff k‖ ≤ r := by
      have hs1 : Real.sin (α j) ≤ 1 := Real.sin_le_one _
      exact hh.trans (le_div_iff₀ hsinα |>.mpr (mul_le_of_le_one_right hh_pos.le hs1))
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)
    have hz_eq : z = (if h < 0 then (-1 : ℂ) else 1) * (r : ℂ) *
        Complex.exp (((θ + α j : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z, xpt, r]
      have hfactor : ((h * (Real.cos (α j) / Real.sin (α j)) : ℝ) : ℂ) + (h : ℂ) * Complex.I =
          (if h < 0 then (-1 : ℂ) else 1) * ((|h| / Real.sin (α j) : ℝ) : ℂ) *
            Complex.exp ((α j : ℂ) * Complex.I) := by
        have hsne : (Real.sin (α j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinα.ne'
        split_ifs with hneg
        · rw [abs_of_neg hneg]; push_cast
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          field_simp [hsne]
        · rw [abs_of_nonneg (not_lt.mp hneg)]; push_cast
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          field_simp [hsne]
      rw [hfactor]
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((α j : ℂ) * Complex.I) =
          Complex.exp (((θ + α j : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((if h < 0 then (-1 : ℂ) else 1) * ((|h| / Real.sin (α j) : ℝ) : ℂ)) * hexp
    have hz_norm : ‖z‖ = r := by
      rw [hz_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      split_ifs <;> simp
    have hzn_im : (z ^ n).im =
        (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) * r ^ n := by
      rw [hz_eq, mul_pow, mul_pow, ← Complex.exp_nat_mul]
      have hang : (n : ℂ) * (((θ + α j : ℝ) : ℂ) * Complex.I) =
          ((((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]
        push_cast
        have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hne]
        ring
      rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsin_val : Real.sin (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) =
          (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
        rw [Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
      have hcos_val : Real.cos (((m₀ + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
      rw [hcos_val, hsin_val, Complex.ofReal_zero, zero_add]
      split_ifs with hneg
      · have heq : ((-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            (-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (-1 : ℂ) ^ n * (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              ((((-1 : ℝ) ^ n * r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [heq]; ring
      · simp only [one_pow, one_mul, pow_zero]
        have heq : ((r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I)).im =
            r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) := by
          have : (r : ℂ) ^ n * (((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) * Complex.I) =
              (((r ^ n * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ)) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [heq]; ring
    have hdiff : |(slicePolyR G θ h).eval (xpt j) - (z ^ n).im| < r ^ n := by
      rw [slicePolyR_eval]
      change |(G.eval z).im - (z ^ n).im| < r ^ n
      rw [← Complex.sub_im]
      calc |(G.eval z - z ^ n).im| ≤ ‖G.eval z - z ^ n‖ := Complex.abs_im_le_norm _
        _ < ‖z‖ ^ n := htail z (by rw [hz_norm]; exact hr_ge)
        _ = r ^ n := by rw [hz_norm]
    set sg : ℝ := (-1 : ℝ) ^ (if h < 0 then n else 0) * (-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))
    have hsg_sq : sg * sg = 1 := by
      dsimp only [sg]
      have h1 : ((-1 : ℝ) ^ (if h < 0 then n else 0)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h2 : ((-1 : ℝ) ^ (m₀ + 1 + (j : ℤ))) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      nlinarith
    have hsg_abs : |sg| = 1 := by
      have : |sg| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg sg]
    have hprod_diff : |sg * (slicePolyR G θ h).eval (xpt j) - r ^ n| < r ^ n := by
      have heq : sg * (slicePolyR G θ h).eval (xpt j) - r ^ n =
          sg * ((slicePolyR G θ h).eval (xpt j) - (z ^ n).im) := by
        have hzn' : (z ^ n).im = sg * r ^ n := hzn_im
        rw [hzn']
        calc sg * (slicePolyR G θ h).eval (xpt j) - r ^ n
            = sg * (slicePolyR G θ h).eval (xpt j) - (sg * sg) * r ^ n := by rw [hsg_sq, one_mul]
          _ = sg * ((slicePolyR G θ h).eval (xpt j) - sg * r ^ n) := by ring
      rw [heq, abs_mul, hsg_abs, one_mul]
      exact hdiff
    linarith [(abs_lt.mp hprod_diff).1]
  -- Also find a huge X > max |xpt j| where slicePolyR(±X) has the leading-term sign!
  let p := slicePolyR G θ h
  have hp_deg : p.natDegree = n := slicePolyR_natDegree_eq G hG hdG hsin h
  have hp_lead : p.leadingCoeff = Real.sin ((n : ℝ) * θ) := by
    rw [Polynomial.leadingCoeff, hp_deg, slicePolyR_leading_coeff G hG hdG θ h]
  have hlead_sign : 0 < (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) := by
    have h1 : Real.sin ((n : ℝ) * θ) = (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) := by
      have : (n : ℝ) * θ = ((n : ℝ) * θ - (m₀ : ℝ) * Real.pi) + (m₀ : ℝ) * Real.pi := by ring
      conv_lhs => rw [this]
      rw [Real.sin_add_int_mul_pi, mul_comm]
    rw [h1, ← mul_assoc]
    have hsq : ((-1 : ℝ) ^ m₀) * ((-1 : ℝ) ^ m₀) = 1 := by
      have : ((-1 : ℝ) ^ m₀) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
      nlinarith
    rw [hsq, one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- Pick X large enough that X > |xpt j| for all j, and leading term dominates at ±X!
  let M_pts : ℝ := 1 + ∑ j : Fin (n - 1), |xpt j|
  have hM_pts : ∀ j : Fin (n - 1), |xpt j| < M_pts := by
    intro j
    have hle : |xpt j| ≤ ∑ i : Fin (n - 1), |xpt i| :=
      Finset.single_le_sum (f := fun i => |xpt i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  let X : ℝ := max M_pts (1 + (1 + ∑ j ∈ Finset.range n, |p.coeff j|) / |Real.sin ((n : ℝ) * θ)|)
  have hX_gt : ∀ j : Fin (n - 1), |xpt j| < X := fun j => lt_of_lt_of_le (hM_pts j) (le_max_left _ _)
  have hX_pos : 1 ≤ X := le_trans (by
    have : 0 ≤ ∑ j : Fin (n - 1), |xpt j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith) (le_max_left _ _)
  have hX_dom : ∀ u : ℝ, |u| = X → |p.eval u - Real.sin ((n : ℝ) * θ) * u ^ n| <
      |Real.sin ((n : ℝ) * θ)| * X ^ n := by
    intro u hu
    have hsplit : p.eval u - Real.sin ((n : ℝ) * θ) * u ^ n =
        ∑ j ∈ Finset.range n, p.coeff j * u ^ j := by
      conv_lhs =>
        arg 1
        rw [Polynomial.eval_eq_sum_range, hp_deg, Finset.sum_range_succ,
          ← hp_deg, ← Polynomial.leadingCoeff, hp_lead, hp_deg]
      ring
    rw [hsplit]
    have hX_bd : (1 + ∑ j ∈ Finset.range n, |p.coeff j|) / |Real.sin ((n : ℝ) * θ)| < X := by
      have := le_max_right M_pts
        (1 + (1 + ∑ j ∈ Finset.range n, |p.coeff j|) / |Real.sin ((n : ℝ) * θ)|)
      linarith
    have hsin_pos : 0 < |Real.sin ((n : ℝ) * θ)| := abs_pos.mpr hsin
    have hmul : 1 + ∑ j ∈ Finset.range n, |p.coeff j| < |Real.sin ((n : ℝ) * θ)| * X := by
      rw [div_lt_iff₀ hsin_pos] at hX_bd; linarith
    calc |∑ j ∈ Finset.range n, p.coeff j * u ^ j|
        ≤ ∑ j ∈ Finset.range n, |p.coeff j * u ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range n, |p.coeff j| * X ^ j := by
          apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_pow, hu]
      _ ≤ ∑ j ∈ Finset.range n, |p.coeff j| * X ^ (n - 1) := by
          apply Finset.sum_le_sum; intro j hj
          have hjle : j ≤ n - 1 := by have := Finset.mem_range.mp hj; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX_pos hjle) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range n, |p.coeff j|) * X ^ (n - 1) := (Finset.sum_mul _ _ _).symm
      _ < (|Real.sin ((n : ℝ) * θ)| * X) * X ^ (n - 1) := by
          apply mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith) _)
      _ = |Real.sin ((n : ℝ) * θ)| * X ^ n := by
          rw [mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega]
  have hp_posX : 0 < (-1 : ℝ) ^ m₀ * p.eval X := by
    have hd := hX_dom X (abs_of_pos (by linarith))
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have h1 : |(-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * p.eval X - (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (p.eval X - Real.sin ((n : ℝ) * θ) * X ^ n) := by ring
      rw [heq, abs_mul, hsm, one_mul]
      have habs : |Real.sin ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith [(abs_lt.mp h1).1]
  have hp_negX : 0 < (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) := by
    have hd := hX_dom (-X) (by rw [abs_neg, abs_of_pos (by linarith)])
    have hsm : |(-1 : ℝ) ^ m₀| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have hsn : |(-1 : ℝ) ^ n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    have hneg_pow : (-X) ^ n = (-1 : ℝ) ^ n * X ^ n := by rw [neg_eq_neg_one_mul, mul_pow]
    have hsqn : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : |(-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
        (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n| <
        (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n := by
      have heq : (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * p.eval (-X) -
          (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n =
          (-1 : ℝ) ^ m₀ * (-1 : ℝ) ^ n * (p.eval (-X) - Real.sin ((n : ℝ) * θ) * (-X) ^ n) := by
        rw [hneg_pow]; linear_combination (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) * X ^ n * hsqn
      rw [heq, abs_mul, abs_mul, hsm, hsn, one_mul, one_mul]
      have habs : |Real.sin ((n : ℝ) * θ)| = (-1 : ℝ) ^ m₀ * Real.sin ((n : ℝ) * θ) := by
        rw [← abs_of_pos hlead_sign, abs_mul, hsm, one_mul]
      rw [← habs]; exact hd
    linarith only [(abs_lt.mp h1).1]
  -- Assemble the n + 1 strictly increasing points t : Fin (n + 1) → ℝ!
  have hcot_anti : StrictAnti (fun j : Fin (n - 1) => Real.cos (α j) / Real.sin (α j)) := by
    intro i j hij
    have hlt := hα_mono hij
    have hi_pos := Real.sin_pos_of_pos_of_lt_pi (hα_pos i) (hα_lt_pi i)
    have hj_pos := Real.sin_pos_of_pos_of_lt_pi (hα_pos j) (hα_lt_pi j)
    rw [div_lt_div_iff₀ hj_pos hi_pos]
    have hsub : Real.cos (α j) * Real.sin (α i) - Real.cos (α i) * Real.sin (α j) =
        -Real.sin (α j - α i) := by
      rw [Real.sin_sub]; ring
    have hdiff_pos : 0 < Real.sin (α j - α i) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα_pos i, hα_lt_pi j])
    linarith
  rcases lt_or_gt_of_ne hh_ne with hneg | hpos
  · -- h < 0: xpt is strictly INCREASING! Order: -X < xpt 0 < ... < xpt (n-2) < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨i.val - 1, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨j.val - 1, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨i.val - 1, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_neg_left (hcot_anti (show (⟨i.val - 1, by omega⟩ : Fin (n - 1)) <
          ⟨j.val - 1, by omega⟩ by change i.val - 1 < j.val - 1; omega)) hneg
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    -- Sign at t i is (-1)^(m₀ + n + i)!!
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [Nat.cast_zero, add_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]
        have heven : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (n : ℤ)) = (-1 : ℝ) ^ m₀ := by
          rw [show m₀ + (n : ℤ) + (n : ℤ) = m₀ + (2 : ℤ) * (n : ℤ) by ring,
            zpow_add₀ (by norm_num), zpow_mul]
          norm_num
        rw [heven]; exact hp_posX
      · have hx := hxpt_sign ⟨r.val - 1, by omega⟩
        rw [if_pos hneg] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (r : ℤ)) =
            (-1 : ℝ) ^ n * (-1 : ℝ) ^ (m₀ + 1 + ((r.val - 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast (-1 : ℝ) n, ← zpow_add₀ (by norm_num)]
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) + (i.succ : ℤ)) = (m₀ + (n : ℤ) + (i.castSucc : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) + (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith
  · -- h > 0: xpt is strictly DECREASING! Order: -X < xpt (n-2) < ... < xpt 0 < X
    let t : Fin (n + 1) → ℝ := fun i =>
      if h0 : i.val = 0 then -X
      else if hlast : i.val = n then X
      else xpt ⟨n - 1 - i.val, by omega⟩
    have ht_mono : StrictMono t := by
      intro i j hij
      dsimp only [t]
      split_ifs with h1 h2 h3 h4 h5 h6
      · omega
      · linarith
      · have := hX_gt ⟨n - 1 - j.val, by omega⟩; linarith [(abs_lt.mp this).1]
      · omega
      · omega
      · omega
      · omega
      · have := hX_gt ⟨n - 1 - i.val, by omega⟩; linarith [(abs_lt.mp this).2]
      · dsimp only [xpt]
        exact mul_lt_mul_of_pos_left (hcot_anti (show (⟨n - 1 - j.val, by omega⟩ : Fin (n - 1)) <
          ⟨n - 1 - i.val, by omega⟩ by change n - 1 - j.val < n - 1 - i.val; omega)) hpos
    apply real_poly_n_roots_of_sign_changes hn p hp_deg t ht_mono
    intro i
    have hts : ∀ r : Fin (n + 1), 0 < (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) * p.eval (t r) := by
      intro r
      dsimp only [t]
      split_ifs with h0 hlast
      · rw [h0]; simp only [Nat.cast_zero, sub_zero]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
        exact hp_negX
      · rw [hlast]; simp only [add_sub_cancel_right]
        exact hp_posX
      · have hx := hxpt_sign ⟨n - 1 - r.val, by omega⟩
        rw [if_neg (not_lt.mpr hpos.le), pow_zero, one_mul] at hx
        have heq : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (r : ℤ)) =
            (-1 : ℝ) ^ (m₀ + 1 + ((n - 1 - r.val : ℕ) : ℤ)) := by
          congr 1; omega
        rw [heq]; exact hx
    have h1 := hts i.castSucc
    have h2 := hts i.succ
    have hflip : (-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.succ : ℤ)) =
        -((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) := by
      have : (m₀ + (n : ℤ) - (i.castSucc : ℤ)) = (m₀ + (n : ℤ) - (i.succ : ℤ)) + 1 := by
        simp; ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [hflip] at h2
    have hsq : ((-1 : ℝ) ^ (m₀ + (n : ℤ) - (i.castSucc : ℤ))) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    nlinarith

/-- Borel measurability of root count `y ↦ ({x : ℝ | F y x = 0}).ncard` for continuous `F`
whose zero sets are finite of size `≤ n` (away from a null set, or everywhere on `U`). -/
lemma measurableSet_ncard_ge {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {F : Y → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (m : ℕ) :
    MeasurableSet {y : Y | ∃ x : Fin m → ℝ, Function.Injective x ∧ ∀ i, F y (x i) = 0} := by
  have heq : {y : Y | ∃ x : Fin m → ℝ, Function.Injective x ∧ ∀ i, F y (x i) = 0} =
      ⋃ (M : ℕ) (q : ℕ), {y : Y | ∃ x : Fin m → ℝ,
        (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
        (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
        ∀ i, F y (x i) = 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hinj, hx0⟩
      -- Choose M ≥ max |x i| and q large enough that 1/(q+1) ≤ min_{i≠j} |x i - x j|
      obtain ⟨M, hM⟩ := exists_nat_gt (∑ i : Fin m, |x i|)
      have hmin : ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin m, i ≠ j → δ ≤ |x i - x j| := by
        by_cases hemp : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).Nonempty
        · obtain ⟨p₀, hp₀, hminp⟩ := Finset.exists_min_image _ (fun p : Fin m × Fin m => |x p.1 - x p.2|) hemp
          have hpne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
          refine ⟨|x p₀.1 - x p₀.2|, abs_pos.mpr (sub_ne_zero.mpr fun h => hpne (hinj h)), ?_⟩
          intro i j hij
          exact hminp (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        · refine ⟨1, zero_lt_one, fun i j hij => absurd ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩ hemp⟩
      obtain ⟨δ, hδpos, hδ⟩ := hmin
      obtain ⟨q, hq⟩ := exists_nat_gt (1 / δ)
      refine ⟨M, q, x, fun i => ?_, fun i j hij => ?_, hx0⟩
      · have hle : |x i| ≤ ∑ k : Fin m, |x k| :=
          Finset.single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        have habs : |x i| ≤ (M : ℝ) := le_trans hle hM.le
        exact abs_le.mp habs
      · have h1 : 1 / ((q : ℝ) + 1) ≤ δ := by
          rw [div_le_iff₀ (by positivity)]
          have h2 : 1 < (q : ℝ) * δ := (div_lt_iff₀ hδpos).mp hq
          nlinarith
        exact h1.trans (hδ i j hij)
    · rintro ⟨M, q, x, _, hsep, hx0⟩
      refine ⟨x, fun i j hij => ?_, hx0⟩
      by_contra hne
      have h1 := hsep i j hne
      rw [hij, sub_self, abs_zero] at h1
      have h2 : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  refine MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q => ?_
  apply IsClosed.measurableSet
  -- Projection of a closed subset of Y × K onto Y where K = (Icc (-M) M)^m is compact!
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-(M : ℝ)) (M : ℝ)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let Cset : Set (Y × (Fin m → ℝ)) :=
    {p | p.2 ∈ K ∧ (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|) ∧
      ∀ i : Fin m, F p.1 (p.2 i) = 0}
  have hC_closed : IsClosed Cset := by
    have h1 : IsClosed {p : Y × (Fin m → ℝ) | p.2 ∈ K} :=
      hK.isClosed.preimage continuous_snd
    have h2 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i j : Fin m, i ≠ j →
        (1 : ℝ) / ((q : ℝ) + 1) ≤ |p.2 i - p.2 j|} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const
        (((continuous_apply i).comp continuous_snd).sub ((continuous_apply j).comp continuous_snd)).abs
    have h3 : IsClosed {p : Y × (Fin m → ℝ) | ∀ i : Fin m, F p.1 (p.2 i) = 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => ?_
      exact isClosed_eq (hF.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
        continuous_const
    exact h1.inter (h2.inter h3)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let emb : Y × K → Y × (Fin m → ℝ) := fun p => (p.1, p.2.1)
  have hemb_cont : Continuous emb :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hS_closed : IsClosed (emb ⁻¹' Cset) := hC_closed.preimage hemb_cont
  have hproj : {y : Y | ∃ x : Fin m → ℝ,
      (∀ i, x i ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) ∧
      (∀ i j : Fin m, i ≠ j → (1 : ℝ) / ((q : ℝ) + 1) ≤ |x i - x j|) ∧
      ∀ i, F y (x i) = 0} = Prod.fst '' (emb ⁻¹' Cset) := by
    ext y
    constructor
    · rintro ⟨x, h1, h2, h3⟩
      have hxK : x ∈ K := fun i _ => h1 i
      exact ⟨(y, ⟨x, hxK⟩), ⟨hxK, h2, h3⟩, rfl⟩
    · rintro ⟨⟨y', ⟨x, hxK⟩⟩, ⟨_, h2, h3⟩, hfst⟩
      dsimp at hfst; subst hfst
      exact ⟨x, fun i => hxK i (Set.mem_univ i), h2, h3⟩
  rw [hproj]
  exact isClosedMap_fst_of_compactSpace _ hS_closed



end OMA.Erdos114H1R1H2R1H1

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_case1Proof : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  open Polynomial MeasureTheory Real OMA.Erdos114H1R1H2R1H1 in
  intro n hn G hG hdG
  let D : ℝ → ℝ → ℝ := fun θ h =>
    (n : ℝ) - (({x : ℝ | (slicePolyR G θ h).eval x = 0}).ncard : ℝ)
  have hD_eq : ∀ θ h : ℝ,
      (n : ℝ) - (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ) = D θ h := by
    intro θ h
    simp only [D, ← slicePolyR_eval]
  simp_rw [hD_eq]
  let goodAng : Set ℝ := {θ : ℝ | Real.sin ((n : ℝ) * θ) ≠ 0}
  have hgoodAng_meas : MeasurableSet goodAng := by
    have hcont : Continuous (fun θ : ℝ => Real.sin ((n : ℝ) * θ)) := by fun_prop
    exact (isClosed_eq hcont continuous_const).measurableSet.compl
  have hbadAng_null : volume (goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi) = 0 := by
    have hfin : (goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi).Finite := by
      have hsub : goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi ⊆
          (fun k : ℕ => (k : ℝ) * Real.pi / (n : ℝ)) '' (Finset.range n : Set ℕ) := by
        intro θ ⟨hsin0, h0, hpi⟩
        have hsin : Real.sin ((n : ℝ) * θ) = 0 := by simpa [goodAng] using hsin0
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hm_pos : 0 < m := by
          by_contra hle; push Not at hle
          have : (m : ℝ) * Real.pi ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
          nlinarith only [hm, h0, this, hn_pos]
        have hm_lt : m < (n : ℤ) := by
          by_contra hge; push Not at hge
          have : (n : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hge) Real.pi_pos.le
          nlinarith only [hm, hpi, this, hn_pos]
        refine ⟨m.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
        have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        dsimp only
        rw [hm_cast, hm, mul_div_cancel_left₀ _ hn_pos.ne']
      exact ((Finset.finite_toSet _).image _).subset hsub
    exact hfin.measure_zero _
  have hae_good : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), θ ∈ goodAng := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
    have hset : {θ : ℝ | ¬(θ ∈ Set.Ioo (0 : ℝ) Real.pi → θ ∈ goodAng)} =
        goodAngᶜ ∩ Set.Ioo (0 : ℝ) Real.pi := by
      ext θ; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    rw [hset]
    exact hbadAng_null
  let D_good : ℝ × ℝ → ℝ := fun p => if p.1 ∈ goodAng then D p.1 p.2 else 0
  have hD_good_meas : Measurable D_good := by
    have hF_cont : Continuous (Function.uncurry fun p : ℝ × ℝ => fun x : ℝ =>
        (G.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x : ℂ) + (p.2 : ℂ) * Complex.I))).im) := by
      have hc1 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I)) := by fun_prop
      exact Complex.continuous_im.comp (G.continuous.comp hc1)
    have hncard_meas : ∀ m : ℕ, MeasurableSet
        {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard} := by
      intro m
      have heq : {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard} =
          (goodAng ×ˢ Set.univ) ∩ {p : ℝ × ℝ | ∃ x : Fin m → ℝ, Function.Injective x ∧
            ∀ i, (G.eval (Complex.exp ((p.1 : ℂ) * Complex.I) * ((x i : ℂ) + (p.2 : ℂ) * Complex.I))).im = 0} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, ← slicePolyR_eval]
        constructor
        · rintro ⟨hg, hge⟩
          refine ⟨hg, ?_⟩
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
          have hfin := (real_poly_roots_card_le _ hp_ne).1
          rw [Set.ncard_eq_toFinset_card _ hfin] at hge
          obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge
          let e := t.equivFinOfCardEq ht_card
          refine ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij), fun i => ?_⟩
          exact (Set.Finite.mem_toFinset hfin).mp (ht_sub (e.symm i).2)
        · rintro ⟨hg, x, hinj, hx0⟩
          refine ⟨hg, ?_⟩
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
          have hfin := (real_poly_roots_card_le _ hp_ne).1
          have hsub : Set.range x ⊆ {r : ℝ | (slicePolyR G p.1 p.2).eval r = 0} := by
            rintro _ ⟨i, rfl⟩; exact hx0 i
          calc m = Nat.card (Fin m) := (Nat.card_fin m).symm
            _ = (Set.range x).ncard := (Set.ncard_range_of_injective hinj).symm
            _ ≤ ({r : ℝ | (slicePolyR G p.1 p.2).eval r = 0}).ncard := Set.ncard_le_ncard hsub hfin
      rw [heq]
      exact (hgoodAng_meas.prod MeasurableSet.univ).inter (measurableSet_ncard_ge hF_cont m)
    have hD_sum : D_good = fun p =>
        (goodAng ×ˢ Set.univ).indicator (fun _ => (n : ℝ)) p -
        ∑ m ∈ Finset.Icc 1 n,
          {p : ℝ × ℝ | p.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard}.indicator
            (fun _ => (1 : ℝ)) p := by
      ext p
      by_cases hg : p.1 ∈ goodAng
      · simp only [D_good, D, if_pos hg, Set.indicator_of_mem (show p ∈ goodAng ×ˢ Set.univ from ⟨hg, trivial⟩)]
        have hle_n : ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard ≤ n := by
          have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
            intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
            rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
          exact (real_poly_roots_card_le _ hp_ne).2.trans ((slicePolyR_natDegree_le G p.1 p.2).trans hdG.le)
        have hsum_eq : ∑ m ∈ Finset.Icc 1 n,
            {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
              (fun _ => (1 : ℝ)) p =
            (({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard : ℝ) := by
          set c := ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard
          have h1 : ∀ m ∈ Finset.Icc 1 n,
              {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
                (fun _ => (1 : ℝ)) p = if m ≤ c then (1 : ℝ) else 0 := by
            intro m _; by_cases hm : m ≤ c
            · rw [if_pos hm]
              exact Set.indicator_of_mem
                (show p ∈ {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}
                  from ⟨hg, hm⟩) _
            · rw [if_neg hm]
              exact Set.indicator_of_notMem
                (show p ∉ {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}
                  from fun h => hm h.2) _
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
          have hfilt : (Finset.Icc 1 n).filter (fun m => m ≤ c) = Finset.Icc 1 c := by
            ext m; simp; omega
          rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          simp
        rw [hsum_eq]
      · simp only [D_good, if_neg hg, Set.indicator_of_notMem (show p ∉ goodAng ×ˢ Set.univ from fun h => hg h.1)]
        have h0 : ∑ m ∈ Finset.Icc 1 n,
            {q : ℝ × ℝ | q.1 ∈ goodAng ∧ m ≤ ({x : ℝ | (slicePolyR G q.1 q.2).eval x = 0}).ncard}.indicator
              (fun _ => (1 : ℝ)) p = 0 :=
          Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (fun h => hg h.1) _
        rw [h0, sub_zero]
    rw [hD_sum]
    exact (measurable_const.indicator (hgoodAng_meas.prod MeasurableSet.univ)).sub
      (Finset.measurable_sum _ fun m _ => measurable_const.indicator (hncard_meas m))
  have hD_good_bounds : ∀ p : ℝ × ℝ, 0 ≤ D_good p ∧ D_good p ≤ (n : ℝ) := by
    intro p
    dsimp only [D_good]
    split_ifs with hg
    · have hp_ne : slicePolyR G p.1 p.2 ≠ 0 := by
        intro h0; have := slicePolyR_leading_coeff G hG hdG p.1 p.2
        rw [h0, Polynomial.coeff_zero] at this; exact hg this.symm
      have hle_n : ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard ≤ n :=
        (real_poly_roots_card_le _ hp_ne).2.trans ((slicePolyR_natDegree_le G p.1 p.2).trans hdG.le)
      dsimp only [D]
      constructor
      · have : (({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard : ℝ) ≤ n := by exact_mod_cast hle_n
        linarith
      · linarith [Nat.cast_nonneg (α := ℝ) ({x : ℝ | (slicePolyR G p.1 p.2).eval x = 0}).ncard]
    · exact ⟨le_rfl, Nat.cast_nonneg n⟩
  let R₀ : ℝ := 2 + ∑ j ∈ Finset.range n, ‖G.coeff j‖
  have hR₀_nonneg : 0 ≤ R₀ := by
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, ‖G.coeff j‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hD_good_supp : ∀ θ h, R₀ ≤ |h| → D_good (θ, h) = 0 := by
    intro θ h hh
    dsimp only [D_good]
    split_ifs with hg
    · dsimp only [D]
      rw [slicePolyR_uniform_full_roots hn G hG hdG hg hh, sub_self]
    · rfl
  let g : ℝ → ℝ := (Set.Icc (-R₀) R₀).indicator (fun _ => (n : ℝ))
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hD_good_le_g : ∀ θ h, D_good (θ, h) ≤ g h := by
    intro θ h
    dsimp only [g]
    by_cases hh : h ∈ Set.Icc (-R₀) R₀
    · rw [Set.indicator_of_mem hh]; exact (hD_good_bounds (θ, h)).2
    · rw [Set.indicator_of_notMem hh]
      have habs : R₀ ≤ |h| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hh
        rcases hh with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hD_good_supp θ h habs]
  have hD_good_int_h : ∀ θ : ℝ, Integrable (fun h : ℝ => D_good (θ, h)) volume := by
    intro θ
    have hmeas_h : Measurable (fun h : ℝ => D_good (θ, h)) :=
      hD_good_meas.comp (measurable_const.prodMk measurable_id)
    refine hg_int.mono' hmeas_h.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (hD_good_bounds (θ, h)).1]
    exact hD_good_le_g θ h
  let F : ℝ → ℝ := fun θ => ∫ h : ℝ, D_good (θ, h)
  have hF_sm : StronglyMeasurable F := hD_good_meas.stronglyMeasurable.integral_prod_right'
  have hF_nonneg : ∀ θ : ℝ, 0 ≤ F θ := fun θ =>
    integral_nonneg fun h => (hD_good_bounds (θ, h)).1
  have hF_le : ∀ θ : ℝ, F θ ≤ ∫ h : ℝ, g h := fun θ =>
    integral_mono (hD_good_int_h θ) hg_int (hD_good_le_g θ)
  have hF_int : Integrable F (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) := by
    have hconst : Integrable (fun _ : ℝ => ∫ h : ℝ, g h) (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hF_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (hF_nonneg θ)]
    exact hF_le θ
  have h1 : (∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ∫⁻ h : ℝ, ENNReal.ofReal (D θ h)) =
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (F θ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_good] with θ hθ
    have heq : (fun h => ENNReal.ofReal (D θ h)) = (fun h => ENNReal.ofReal (D_good (θ, h))) := by
      ext h; simp [D_good, hθ]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hD_good_int_h θ)
      (Filter.Eventually.of_forall fun h => (hD_good_bounds (θ, h)).1)]
  have h2 : (∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (F θ)) =
      ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) Real.pi, F θ) :=
    (ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall hF_nonneg)).symm
  have h3 : (∫ θ in Set.Ioo (0 : ℝ) Real.pi, F θ) =
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, D θ h := by
    refine integral_congr_ae ?_
    filter_upwards [hae_good] with θ hθ
    have heq : (fun h => D_good (θ, h)) = (fun h => D θ h) := by
      ext h; simp [D_good, hθ]
    simp only [F, heq]
  rw [h1, h2, h3]

end OMACombCase1


namespace OMACombCase2


/-!
Proof of Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2
(Pointwise Iterated Rolle Inequality on Parallel Slices).
-/

namespace OMA.Erdos114H1H2H2

open Polynomial Complex Set

private noncomputable def polyConj (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

private lemma polyConj_eval (p : ℂ[X]) (z : ℂ) :
    (polyConj p).eval z = star (p.eval (star z)) := by
  unfold polyConj
  rw [Polynomial.eval_map]
  have h1 : Polynomial.eval₂ (starRingEnd ℂ) z p =
      (starRingEnd ℂ) (p.eval ((starRingEnd ℂ) z)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [eval₂_add, eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [eval₂_monomial, eval_monomial, map_mul, map_pow, RingHomCompTriple.comp_apply]
      congr 1
  simpa using h1

private lemma polyConj_natDegree_le (p : ℂ[X]) : (polyConj p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_map_le

private lemma polyConj_derivative (p : ℂ[X]) :
    (polyConj p).derivative = polyConj p.derivative := by
  unfold polyConj
  exact Polynomial.derivative_map p (starRingEnd ℂ)

private noncomputable def rotPoly (G : ℂ[X]) (θ : ℝ) : ℂ[X] :=
  G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)

private lemma rotPoly_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).eval z = G.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  simp [rotPoly, eval_comp]

private lemma rotPoly_natDegree_le (G : ℂ[X]) (θ : ℝ) : (rotPoly G θ).natDegree ≤ G.natDegree := by
  unfold rotPoly
  calc (G.comp (C (Complex.exp ((θ : ℂ) * Complex.I)) * X)).natDegree
      ≤ G.natDegree * (C (Complex.exp ((θ : ℂ) * Complex.I)) * X).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ G.natDegree * 1 := by
        apply Nat.mul_le_mul_left
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    _ = G.natDegree := Nat.mul_one _

private lemma rotPoly_derivative_eval (G : ℂ[X]) (θ : ℝ) (z : ℂ) :
    (rotPoly G θ).derivative.eval z =
      Complex.exp ((θ : ℂ) * Complex.I) *
        G.derivative.eval (Complex.exp ((θ : ℂ) * Complex.I) * z) := by
  unfold rotPoly
  rw [Polynomial.derivative_comp, eval_mul, eval_comp]
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, eval_C, eval_mul,
    eval_X]

private noncomputable def slicePolyC (G : ℂ[X]) (θ h : ℝ) : ℂ[X] :=
  C ((2 * Complex.I)⁻¹) *
    ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I)) -
      (polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I)))

private lemma slicePolyC_eval (G : ℂ[X]) (θ h : ℝ) (w : ℂ) :
    (slicePolyC G θ h).eval w =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (w + (h : ℂ) * Complex.I)) -
        star (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * (star w + (h : ℂ) * Complex.I)))) /
        (2 * Complex.I) := by
  unfold slicePolyC
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, rotPoly_eval, polyConj_eval,
    div_eq_inv_mul]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  simp [star_sub, star_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma slicePolyC_eval_real (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyC G θ h).eval (x : ℂ) =
      ((G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im : ℂ) := by
  rw [slicePolyC_eval]
  have hstar : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  rw [hstar]
  set z := G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))
  have him : (z.im : ℂ) = (z - star z) / (2 * Complex.I) := by
    rw [Complex.star_def, Complex.sub_conj]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2I]
    push_cast; ring
  exact him.symm

private lemma slicePolyC_natDegree_le (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).natDegree ≤ G.natDegree := by
  unfold slicePolyC
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  apply max_le
  · calc ((rotPoly G θ).comp (X + C ((h : ℂ) * Complex.I))).natDegree
        ≤ (rotPoly G θ).natDegree * (X + C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul (rotPoly_natDegree_le G θ)
          rw [Polynomial.natDegree_X_add_C]
      _ = G.natDegree := Nat.mul_one _
  · calc ((polyConj (rotPoly G θ)).comp (X - C ((h : ℂ) * Complex.I))).natDegree
        ≤ (polyConj (rotPoly G θ)).natDegree * (X - C ((h : ℂ) * Complex.I)).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ G.natDegree * 1 := by
          apply Nat.mul_le_mul ((polyConj_natDegree_le _).trans (rotPoly_natDegree_le G θ))
          rw [Polynomial.natDegree_X_sub_C]
      _ = G.natDegree := Nat.mul_one _

private noncomputable def slicePolyR (G : ℂ[X]) (θ h : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    C (((slicePolyC G θ h).coeff j).re) * X ^ j

private lemma slicePolyC_coeff_im_zero (G : ℂ[X]) (θ h : ℝ) (j : ℕ) :
    ((slicePolyC G θ h).coeff j).im = 0 := by
  have hconj : polyConj (slicePolyC G θ h) = slicePolyC G θ h := by
    apply Polynomial.funext
    intro w
    rw [polyConj_eval, slicePolyC_eval, slicePolyC_eval]
    simp only [star_div₀, star_sub, star_mul, star_star]
    simp only [Complex.star_def, map_ofNat, Complex.conj_I]
    ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hconj
  simp only [polyConj, Polynomial.coeff_map] at hc
  have him := congrArg Complex.im hc
  simp only [Complex.conj_im] at him
  linarith

private lemma slicePolyR_map (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).map (algebraMap ℝ ℂ) = slicePolyC G θ h := by
  ext j
  rw [Polynomial.coeff_map]
  unfold slicePolyR
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < G.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      apply Complex.ext
      · simp
      · simp [slicePolyC_coeff_im_zero]
    · intro b _ hb; simp [Ne.symm hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
  · rw [Finset.sum_eq_zero]
    · simp only [map_zero]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (slicePolyC_natDegree_le G θ h) (by omega))
    · intro b hb
      have hb' : b < G.natDegree + 1 := Finset.mem_range.mp hb
      simp [show j ≠ b by omega]

private lemma slicePolyR_eval (G : ℂ[X]) (θ h x : ℝ) :
    (slicePolyR G θ h).eval x =
      (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  have h1 : (((slicePolyR G θ h).eval x : ℝ) : ℂ) = (slicePolyC G θ h).eval (x : ℂ) := by
    rw [← slicePolyR_map G θ h, Polynomial.eval_map]
    simpa using (Polynomial.hom_eval₂ (slicePolyR G θ h) (RingHom.id ℝ) (algebraMap ℝ ℂ) x)
  rw [slicePolyC_eval_real] at h1
  exact Complex.ofReal_injective h1

private lemma slicePolyC_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyC G θ h).derivative =
      slicePolyC (C (Complex.exp ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply Polynomial.funext
  intro w
  unfold slicePolyC
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_comp, Polynomial.derivative_comp]
  have hst : star (w - (h : ℂ) * Complex.I) = star w + (h : ℂ) * Complex.I := by
    simp [star_sub, star_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, sub_zero, eval_mul, eval_C, eval_sub, eval_comp,
    eval_add, eval_X, one_mul, polyConj_derivative, rotPoly_derivative_eval,
    polyConj_eval, rotPoly_eval, hst]

private lemma slicePolyR_derivative (G : ℂ[X]) (θ h : ℝ) :
    (slicePolyR G θ h).derivative =
      slicePolyR (C (Complex.exp ((θ : ℂ) * Complex.I)) * G.derivative) θ h := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [← Polynomial.derivative_map, slicePolyR_map, slicePolyC_derivative, ← slicePolyR_map]

private lemma slicePolyR_iterate_derivative (G : ℂ[X]) (θ h : ℝ) :
    ∀ k : ℕ, (Polynomial.derivative^[k] (slicePolyR G θ h)) =
      slicePolyR
        (C (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * (Polynomial.derivative^[k] G)) θ h := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, slicePolyR_derivative]
    congr 1
    rw [Polynomial.derivative_C_mul, ← mul_assoc, ← C_mul, ← Complex.exp_add,
      Function.iterate_succ_apply']
    congr 2
    push_cast; ring

private lemma slicePolyR_iterate_derivative_eval (G : ℂ[X]) (θ h : ℝ) (k : ℕ) (x : ℝ) :
    ((Polynomial.derivative^[k] (slicePolyR G θ h))).eval x =
      (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        (Polynomial.derivative^[k] G).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [slicePolyR_iterate_derivative, slicePolyR_eval]
  simp [eval_mul, eval_C]

private lemma real_poly_roots_card_le (p : ℝ[X]) (hp : p ≠ 0) :
    ({x : ℝ | p.eval x = 0}).Finite ∧ ({x : ℝ | p.eval x = 0}).ncard ≤ p.natDegree := by
  have hfin : ({x : ℝ | p.eval x = 0}).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc (hfin.toFinset).card ≤ p.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hx
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

private lemma real_poly_roots_ncard_le_derivative_succ (q : ℝ[X]) (hq' : q.derivative ≠ 0) :
    ({x : ℝ | q.eval x = 0}).ncard ≤ ({x : ℝ | q.derivative.eval x = 0}).ncard + 1 := by
  have hq : q ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero] at hq'; exact hq' rfl
  have hfin_q := (real_poly_roots_card_le q hq).1
  have hfin_q' := (real_poly_roots_card_le q.derivative hq').1
  let S : Finset ℝ := hfin_q.toFinset
  have hScard : ({x : ℝ | q.eval x = 0}).ncard = S.card := Set.ncard_eq_toFinset_card _ hfin_q
  rw [hScard]
  by_cases hS0 : S.card = 0
  · omega
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have he_root : ∀ i : Fin S.card, q.eval (e i) = 0 := fun i =>
    (Set.Finite.mem_toFinset hfin_q).mp (S.orderEmbOfFin_mem rfl i)
  have hrolle : ∀ i : Fin (S.card - 1),
      ∃ c ∈ Set.Ioo (e ⟨i.val, by omega⟩) (e ⟨i.val + 1, by omega⟩),
        q.derivative.eval c = 0 := by
    intro i
    have hlt : e ⟨i.val, by omega⟩ < e ⟨i.val + 1, by omega⟩ :=
      e.strictMono (show (⟨i.val, by omega⟩ : Fin S.card) < ⟨i.val + 1, by omega⟩ by
        simp [Fin.lt_def])
    have heq : q.eval (e ⟨i.val, by omega⟩) = q.eval (e ⟨i.val + 1, by omega⟩) := by
      rw [he_root, he_root]
    obtain ⟨c, hcIoo, hderiv⟩ := exists_deriv_eq_zero hlt q.continuous.continuousOn heq
    refine ⟨c, hcIoo, ?_⟩
    rw [Polynomial.deriv] at hderiv
    exact hderiv
  choose c hcIoo hc0 using hrolle
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
        e.monotone (show (⟨i.val + 1, by omega⟩ : Fin S.card) ≤ ⟨j.val, by omega⟩ by
          exact hlt)
      linarith [(hcIoo i).2, (hcIoo j).1]
    · have hle : e ⟨j.val + 1, by omega⟩ ≤ e ⟨i.val, by omega⟩ :=
        e.monotone (show (⟨j.val + 1, by omega⟩ : Fin S.card) ≤ ⟨i.val, by omega⟩ by
          exact hgt)
      linarith [(hcIoo j).2, (hcIoo i).1]
  have hsub : Set.range c ⊆ {x : ℝ | q.derivative.eval x = 0} := by
    rintro _ ⟨i, rfl⟩; exact hc0 i
  have hcard_range : (Set.range c).ncard = S.card - 1 := by
    rw [Set.ncard_range_of_injective hc_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle : S.card - 1 ≤ ({x : ℝ | q.derivative.eval x = 0}).ncard := by
    rw [← hcard_range]
    exact Set.ncard_le_ncard hsub hfin_q'
  omega

private lemma real_poly_natDegree_lt_of_iterate_derivative_eq_zero (p : ℝ[X]) (k : ℕ)
    (hp : p ≠ 0) (hk : Polynomial.derivative^[k] p = 0) : p.natDegree < k := by
  induction k generalizing p with
  | zero => exact absurd hk hp
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    by_cases hp' : p.derivative = 0
    · have hdeg0 : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp hp'
      omega
    · have hlt := ih p.derivative hp' hk
      have hdeg_deriv : p.derivative.natDegree = p.natDegree - 1 := Polynomial.natDegree_derivative p
      omega

private lemma real_poly_roots_ncard_le_iterate_derivative (p : ℝ[X]) (k : ℕ) :
    ({x : ℝ | p.eval x = 0}).ncard ≤
      ({x : ℝ | (Polynomial.derivative^[k] p).eval x = 0}).ncard + k := by
  by_cases hp : p = 0
  · subst hp
    have huniv : ({x : ℝ | (0 : ℝ[X]).eval x = 0} : Set ℝ) = Set.univ := by
      ext x; simp
    rw [huniv, Set.Infinite.ncard Set.infinite_univ]
    exact Nat.zero_le _
  by_cases hpk : Polynomial.derivative^[k] p = 0
  · have hdeg := real_poly_natDegree_lt_of_iterate_derivative_eq_zero p k hp hpk
    have hcard := (real_poly_roots_card_le p hp).2
    omega
  · induction k with
    | zero => simp
    | succ k ih =>
      have hpk' : Polynomial.derivative^[k] p ≠ 0 := by
        intro h0
        rw [Function.iterate_succ_apply', h0, Polynomial.derivative_zero] at hpk
        exact hpk rfl
      have h1 := ih hpk'
      have h2 := real_poly_roots_ncard_le_derivative_succ (Polynomial.derivative^[k] p)
        (by rw [← Function.iterate_succ_apply' Polynomial.derivative k p]; exact hpk)
      rw [← Function.iterate_succ_apply' Polynomial.derivative k p] at h2
      dsimp only [Nat.succ_eq_add_one] at h2
      omega

end OMA.Erdos114H1H2H2

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_case2Proof : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro n k hk G θ h
  let p : Polynomial ℝ := OMA.Erdos114H1H2H2.slicePolyR G θ h
  have hset0 :
      {x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {x : ℝ | p.eval x = 0} := by
    ext x
    simp [p, OMA.Erdos114H1H2H2.slicePolyR_eval]
  have hdf_pos : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr hk
  have hdf_ne : (n.descFactorial k : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr hdf_pos.ne')
  have hsetk :
      {x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        (Polynomial.C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
      {x : ℝ | (Polynomial.derivative^[k] p).eval x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C]
    rw [OMA.Erdos114H1H2H2.slicePolyR_iterate_derivative_eval]
    have hmul :
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
          ((n.descFactorial k : ℂ)⁻¹ *
            (Polynomial.derivative^[k] G).eval
              (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) =
        (((n.descFactorial k : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            (Polynomial.derivative^[k] G).eval
              (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))) := by
      push_cast; ring
    rw [hmul, Complex.im_ofReal_mul]
    exact mul_eq_zero_iff_left hdf_ne
  rw [hset0, hsetk]
  have hcard : ({x : ℝ | p.eval x = 0}).ncard ≤
      ({x : ℝ | (Polynomial.derivative^[k] p).eval x = 0}).ncard + k :=
    OMA.Erdos114H1H2H2.real_poly_roots_ncard_le_iterate_derivative p k
  have hcard_real : (({x : ℝ | p.eval x = 0}).ncard : ℝ) ≤
      (({x : ℝ | (Polynomial.derivative^[k] p).eval x = 0}).ncard : ℝ) + (k : ℝ) := by
    exact_mod_cast hcard
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
  linarith

end OMACombCase2


namespace OMACombCase3


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Reduction of Erdős Problem 114, step R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.

Steps 1–3 of Lemma `lem:sampled-derivative` (Teng Zhang, arXiv:2611.12830) at target angle `ψ = 0`.
Let `P = (n!/(n-k)!)⁻¹ G^{(k)} = ∏ (X - ξ j)`, `m = n - k`, `V(z) = ∑ (z - ξ j)⁻¹ = P'/P`, and
`P_k(v) = k⁻¹ ∑_{j<k} |sin((v + jπ)/k)|`, a `π`-periodic function of `v`. For `T ≥ 0` put
`W(T) = (1/2) ∫_{|z| ≤ T} |V| P_k(k arg V - arg P)` and `M(T) = (1/π) ∫_{|z| ≤ T} |V|`.

- `H1` (Step 1, area formula / Crofton for the sampled slices): the sampled slice deficit
  `Λ_k = (1/2) ∫∫ (m - N_k)` is the limit of `2 m T - W(T)`; only the upper half is kept.
- `H2` (angular mean): the planar root energy `U` of `P` is the limit from below of
  `2 m T - M(T)`, by monotone convergence, `∑ |z - ξ j|⁻¹ - |V| = O(|z|⁻³)` (`P` centred), and
  `∫_{|z| ≤ T} |z - ξ|⁻¹ ≤ 2 π T` (circular rearrangement).
- `H3` (Steps 2 and 3, Fourier sampling): `W(T) - M(T) = (1/2) ∫_{|z| ≤ T} |V| (P_k - 2/π)` is at
  most `2 π m R α_k` on `|z| ≤ 2R` and, through the cosine series of `P_k` and the contour shift
  bound for the circular modes `C_q(r)`, at most `8 π m R β_k (95/117)^n / (2n - 1)` on the annulus.

The main theorem chains them: `U ≤ 2 m T - M(T) + ε ≤ 2 m T - W(T) + R E + ε ≤ c + R E + 2 ε`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

open Polynomial MeasureTheory Real
open scoped ENNReal

/-- Step 1: the sampled slice deficit is the limit of `2 m T - W(T)` (upper bound kept). -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ c : ℝ, 0 ≤ c →
        ENNReal.ofReal (1 / 2) * ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          ENNReal.ofReal (((n - k : ℕ) : ℝ) -
            (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤
            ENNReal.ofReal c →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
          2 * ((n - k : ℕ) : ℝ) * T -
            1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
              (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
                Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤ c + ε

/-- Angular mean: the planar root energy is the limit from below of `2 m T - M(T)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (1 / π) *
            ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖) ≤
          ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T -
            1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) + ε)

/-- Steps 2 and 3: `W(T) - M(T) ≤ R E_{n,k}` for every radius `T ≥ 0`. -/
def H3 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) → ∀ T : ℝ, 0 ≤ T →
        1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
            (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
              Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤
          1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) +
            R * (2 * π * ((n - k : ℕ) : ℝ) *
              (1 / ((k : ℝ) * sin (π / (2 * (k : ℝ)))) - 2 / π +
                4 * (2 / π - 1 / ((k : ℝ) * tan (π / (2 * (k : ℝ))))) /
                  (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n))

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 n k hn28 hn255 hk7 hkn G hmon hdeg hcoef ξ hξ R hR c hc hΛ
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
  obtain ⟨T₁, hT₁⟩ := h1 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ c hc hΛ _ hε2
  obtain ⟨T₂, hT₂⟩ := h2 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ _ hε2
  have hA := hT₁ (max (max T₁ T₂) 0) (le_max_of_le_left (le_max_left _ _))
  have hB := hT₂ (max (max T₁ T₂) 0) (le_max_of_le_left (le_max_right _ _))
  have hC := h3 n k (by omega) (by omega) G hmon hdeg hcoef ξ hξ R hR (max (max T₁ T₂) 0)
    (le_max_right _ _)
  rw [← ENNReal.ofReal_coe_nnreal]
  have key : ∀ a W M X e : ℝ, a - W ≤ c + e / 2 → W ≤ M + X → a - M + e / 2 ≤ c + X + e := by
    intro a W M X e h₁ h₂
    linarith
  refine hB.trans ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le)
  exact key _ _ _ _ _ hA hC

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1


namespace OMACombCase1


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Reduction of Erdős Problem 114, step R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.

Step 1 of Lemma `lem:sampled-derivative` (Teng Zhang, arXiv:2611.12830) at target angle `ψ = 0`.
Let `P = (n!/(n-k)!)⁻¹ G^{(k)}`, `m = n - k`, and for a line `ℓ(θ, h) = e^{iθ}(ℝ + i h)` let
`N_k(θ, h)` count the real zeros `x` of `Im(e^{ikθ} P(e^{iθ}(x + i h)))` and `N_T(θ, h)` count
those zeros with `x^2 + h^2 ≤ T^2`, that is with `‖e^{iθ}(x + i h)‖ ≤ T`.

- `H1` (Crofton on the disk, area formula): `(1/2) ∫∫ N_T = W(T)`, the length of the zero
  set of `Im(e^{ikθ} P)` in the closed disk `|z| ≤ T`, written through `|V| P_k(k arg V - arg P)`.
- `H2` (tail count): `2 m T ≤ (1/2) ∫∫ (m - N_k) + (1/2) ∫∫ N_T + ε` for all large `T`.

The main theorem chains them with the bound `Λ_k ≤ c`: `2 m T ≤ c + W(T) + ε`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

open Polynomial MeasureTheory Real
open scoped ENNReal

private lemma key {a c W e : ℝ} {L X : ℝ≥0∞} (hc : 0 ≤ c) (hW : 0 ≤ W) (he : 0 < e)
    (hL : L ≤ ENNReal.ofReal c) (hX : X = ENNReal.ofReal W)
    (h : ENNReal.ofReal a ≤ L + X + ENNReal.ofReal e) : a - W ≤ c + e := by
  subst hX
  have h' : ENNReal.ofReal a ≤ ENNReal.ofReal (c + W + e) := by
    rw [ENNReal.ofReal_add (by linarith) he.le, ENNReal.ofReal_add hc hW]
    exact h.trans (by gcongr)
  have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h'
  linarith

/-- Crofton on the disk: the sampled slice count inside `|z| ≤ T` integrates to `W(T)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ T : ℝ, 0 ≤ T →
        ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
          ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
              (Complex.exp ((θ : ℂ) * Complex.I) *
                ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) =
          ENNReal.ofReal (1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
            (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
              Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)))

/-- Tail count: `2 m T` is at most the slice deficit plus the disk count, up to `ε`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
      ∀ ξ : Fin (n - k) → ℂ,
        (List.ofFn ξ : Multiset ℂ) =
          (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
      ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T) ≤
          ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            ENNReal.ofReal (((n - k : ℕ) : ℝ) -
              (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                  (Complex.exp ((θ : ℂ) * Complex.I) *
                    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
          ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
            ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                (Complex.exp ((θ : ℂ) * Complex.I) *
                  ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) +
          ENNReal.ofReal ε

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 n k hk hkn G hmon hdeg hcoef ξ hξ c hc hΛ ε hε
  obtain ⟨T₀, hT₀⟩ := h2 n k hk hkn G hmon hdeg hcoef ξ hξ ε hε
  refine ⟨max T₀ 0, fun T hT => ?_⟩
  have hB := hT₀ T (le_trans (le_max_left _ _) hT)
  have hW := h1 n k hk hkn G hmon hdeg hcoef ξ hξ T (le_trans (le_max_right _ _) hT)
  refine key hc ?_ hε hΛ hW hB
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_closedBall fun z _ => ?_)
  positivity

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1



/-!
Proof of `Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1`: the disk Crofton
(area) formula for the sampled slice count.

For `0 ≤ l ≤ k` the map `Phi l z = θ_l(z) + i Im(e^{-i θ_l(z)} z)`, with
`θ_l(z) = (l π - arg P(z)) / k`, is strictly differentiable where `P(z)` lies in the slit plane,
with Jacobian determinant `-(1/k) Im(e^{i θ_l} P'/P)`. A countable injective cover from the
inverse function theorem plus Mathlib's injective change of variables gives the area formula
with multiplicity. The fibres of the `Phi l` over `θ + i h` are exactly the zeros on the line,
and the set where `Im P = 0` is null, so the sum of the Jacobians is the stated integrand.
-/

open MeasureTheory Set Metric Topology Polynomial Real
open scoped ENNReal

namespace Erdos114CroftonDisk

theorem det_complex (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI]

theorem im_exp_mul (t : ℝ) (w : ℂ) :
    (Complex.exp (t * Complex.I) * w).im = ‖w‖ * Real.sin (t + Complex.arg w) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [show Complex.exp (t * Complex.I) * (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) =
      (‖w‖ : ℂ) * Complex.exp ((t + Complex.arg w : ℝ) * Complex.I) by
    push_cast
    rw [add_mul, Complex.exp_add]
    ring]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem volume_im_eq_zero : volume {y : ℂ | y.im = 0} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet
  have hpre : Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) =
      {y : ℂ | y.im = 0} := by
    ext y
    simp [Complex.measurableEquivRealProd]
  rw [hpre] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem poly_facts {n k : ℕ} (hkn : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n)
    {ξ : Fin (n - k) → ℂ}
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots) :
    (∀ z, (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval z =
      ∏ i, (z - ξ i)) ∧
    (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).derivative ≠ 0 ∧
    (∀ z, (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval z ≠ 0 →
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).derivative.eval z /
        (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval z =
        ∑ i, (z - ξ i)⁻¹) := by
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  have hkle : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkle).ne'
  have htop : (Polynomial.derivative^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hkle, ← hdG, hG.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hdeg : P.natDegree = n - k := by
    dsimp [P]
    rw [natDegree_C_mul (inv_ne_zero hdf_ne)]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa [hdG] using natDegree_iterate_derivative G k
    · rw [htop]; exact hdf_ne
  have hmonic : P.Monic := by
    change P.leadingCoeff = 1
    rw [← coeff_natDegree, hdeg]
    dsimp [P]
    rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf_ne]
  have hcard : P.roots.card = n - k := by
    rw [← hdeg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hprod : (P.roots.map fun a => X - C a).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hcard, hdeg])
  refine ⟨fun z => ?_, ?_, fun z hz => ?_⟩
  · rw [← hprod, eval_multiset_prod, Multiset.map_map, ← hξ]
    simp [List.map_ofFn, List.prod_ofFn]
  · intro h0
    have := derivative_eq_zero.1 h0
    omega
  · rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz, ← hξ]
    simp [List.map_ofFn, List.sum_ofFn]


noncomputable def ang (Q : ℂ → ℂ) (k l : ℕ) (z : ℂ) : ℝ :=
  ((l : ℝ) * π - Complex.arg (Q z)) / k

noncomputable def Phi (Q : ℂ → ℂ) (k l : ℕ) (z : ℂ) : ℂ :=
  (ang Q k l z : ℂ) +
    ((Complex.exp (-(ang Q k l z : ℂ) * Complex.I) * z).im : ℂ) * Complex.I

def U (Q : ℂ → ℂ) (k l : ℕ) : Set ℂ :=
  Q ⁻¹' (Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo ((l : ℝ) * π - k * π) ((l : ℝ) * π))

theorem re_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

theorem im_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

theorem Phi_eq_iff {Q : ℂ → ℂ} {k l : ℕ} {z : ℂ} {θ h : ℝ} :
    Phi Q k l z = (θ : ℂ) + (h : ℂ) * Complex.I ↔
      ang Q k l z = θ ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h := by
  constructor
  · intro H
    have h1 := congrArg Complex.re H
    have h2 := congrArg Complex.im H
    simp only [Phi, re_mk, im_mk] at h1 h2
    refine ⟨h1, ?_⟩
    rw [← h1]
    exact h2
  · rintro ⟨h1, h2⟩
    simp only [Phi, h1, h2]

theorem fibre_disjoint {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) (p : ℂ) {l l' : ℕ} (hll : l ≠ l') :
    Disjoint (Phi Q k l ⁻¹' {p}) (Phi Q k l' ⁻¹' {p}) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have H := congrArg Complex.re ((show Phi Q k l z = p from h1).trans
    (show Phi Q k l' z = p from h2).symm)
  simp only [Phi, re_mk, ang] at H
  have H2 := (div_left_inj' hkpos.ne').1 H
  have H3 : (l : ℝ) * π = l' * π := by linarith
  have H4 : (l : ℝ) = l' := mul_right_cancel₀ pi_ne_zero H3
  exact hll (by exact_mod_cast H4)

theorem encard_biUnion_range {α : Type*} (A : ℕ → Set α)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (N : ℕ) :
    (((⋃ l ∈ Finset.range N, A l).encard : ℕ∞) : ℝ≥0∞) =
      ∑ l ∈ Finset.range N, (((A l).encard : ℕ∞) : ℝ≥0∞) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.range_add_one, Finset.set_biUnion_insert, union_comm,
      encard_union_eq, ENat.toENNReal_add]
    exact Set.disjoint_iUnion₂_left.2 fun l hl => hd l N (by
      rw [Finset.mem_range] at hl
      omega)

theorem mem_fibre_iff {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) {T θ h : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hs : Real.sin (k * θ) ≠ 0)
    (hzero : ∀ z, Q z = 0 → (Complex.exp (-(θ : ℂ) * Complex.I) * z).im ≠ h) (z : ℂ) :
    (z ∈ closedBall (0 : ℂ) T ∧ (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) * Q z).im = 0 ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h) ↔
    ∃ l ∈ Finset.range (k + 1), z ∈ Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I} ∩
      (closedBall (0 : ℂ) T ∩ U Q k l) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  · rintro ⟨hzb, hzq, hzh⟩
    have hQ0 : Q z ≠ 0 := fun h0 => hzero z h0 hzh
    have him := im_exp_mul ((k : ℝ) * θ) (Q z)
    rw [hzq] at him
    have hsin : Real.sin ((k : ℝ) * θ + Complex.arg (Q z)) = 0 := by
      have hn : ‖Q z‖ ≠ 0 := norm_ne_zero_iff.2 hQ0
      rcases mul_eq_zero.1 him.symm with h' | h'
      · exact absurd h' hn
      · exact h'
    have hslit : Q z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun hpi => ?_, hQ0⟩
      rw [hpi, Real.sin_add_pi] at hsin
      exact hs (neg_eq_zero.1 hsin)
    have hlt : Complex.arg (Q z) < π :=
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hslit).1
    have hgt := Complex.neg_pi_lt_arg (Q z)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
    have hkθ0 : 0 < (k : ℝ) * θ := mul_pos hkpos hθ.1
    have hkθ1 : (k : ℝ) * θ < k * π := mul_lt_mul_of_pos_left hθ.2 hkpos
    have hn0 : (0 : ℤ) ≤ n := by
      have h1 : (-1 : ℝ) < n := by
        by_contra hc
        rw [not_lt] at hc
        have : (n : ℝ) * π ≤ -1 * π := mul_le_mul_of_nonneg_right hc pi_pos.le
        linarith
      have h2 : (-1 : ℤ) < n := by exact_mod_cast h1
      omega
    have hnk : n ≤ (k : ℤ) := by
      have h1 : (n : ℝ) < k + 1 := by
        by_contra hc
        rw [not_lt] at hc
        have : ((k : ℝ) + 1) * π ≤ n * π := mul_le_mul_of_nonneg_right hc pi_pos.le
        nlinarith
      have h2 : n < (k : ℤ) + 1 := by exact_mod_cast h1
      omega
    have hl : ((n.toNat : ℕ) : ℝ) = n := by
      have := Int.toNat_of_nonneg hn0
      exact_mod_cast this
    refine ⟨n.toNat, Finset.mem_range.2 (by omega), ?_, hzb, hslit, ?_, ?_⟩
    · show Phi Q k n.toNat z = _
      rw [Phi_eq_iff]
      refine ⟨?_, hzh⟩
      rw [ang, hl, div_eq_iff hkpos.ne']
      have := mul_comm θ (k : ℝ)
      linarith
    · rw [hl]
      linarith
    · rw [hl]
      linarith
  · rintro ⟨l, -, hΦ, hzb, -, -, -⟩
    obtain ⟨hang, hh⟩ := Phi_eq_iff.1 hΦ
    refine ⟨hzb, ?_, hh⟩
    rw [im_exp_mul]
    have : (k : ℝ) * θ + Complex.arg (Q z) = l * π := by
      rw [← hang, ang]
      field_simp
      ring
    rw [this, Real.sin_nat_mul_pi, mul_zero]

theorem line_count {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) {T θ h : ℝ} (hT : 0 ≤ T)
    (hθ : θ ∈ Ioo 0 π) (hs : Real.sin (k * θ) ≠ 0)
    (hzero : ∀ z, Q z = 0 → (Complex.exp (-(θ : ℂ) * Complex.I) * z).im ≠ h)
    (hfin : ∑ l ∈ Finset.range (k + 1), ((((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
      (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) < ⊤) :
    ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
      Q (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
        x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ) =
      ∑ l ∈ Finset.range (k + 1), ((((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
        (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) := by
  set A : ℕ → Set ℂ := fun l => (Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
    (closedBall (0 : ℂ) T ∩ U Q k l) with hA
  set Y : Set ℂ := {z : ℂ | z ∈ closedBall (0 : ℂ) T ∧
    (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) * Q z).im = 0 ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h} with hYdef
  have hY : Y = ⋃ l ∈ Finset.range (k + 1), A l := by
    ext z
    simp only [mem_iUnion, exists_prop]
    exact mem_fibre_iff hk hθ hs hzero z
  have hYe : ((Y.encard : ℕ∞) : ℝ≥0∞) = ∑ l ∈ Finset.range (k + 1), (((A l).encard : ℕ∞) : ℝ≥0∞) := by
    rw [hY]
    exact encard_biUnion_range A (fun i j hij =>
      (fibre_disjoint hk _ hij).mono inter_subset_left inter_subset_left) (k + 1)
  have hYfin : Y.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    rw [hinf.encard_eq, ENat.toENNReal_top] at hYe
    rw [← hYe] at hfin
    exact lt_irrefl _ hfin
  have hexp1 : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
    intro t
    rw [← Complex.exp_add, show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
    intro t
    rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsq : ∀ x : ℝ, ‖(x : ℂ) + (h : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + h ^ 2 := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hk' : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  let φ : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) hxy
    have h2 := congrArg Complex.re h1
    simpa using h2
  have himg : φ '' {x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
      Q (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
        x ^ 2 + h ^ 2 ≤ T ^ 2} = Y := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have := hsq x
        nlinarith [norm_nonneg ((x : ℂ) + (h : ℂ) * Complex.I)]
      · rw [← hk']
        exact hx1
      · simp only [φ]
        rw [← mul_assoc, mul_comm (Complex.exp (-(θ : ℂ) * Complex.I)), hexp1, one_mul]
        simp
    · rintro ⟨hzb, hzq, hzh⟩
      set w := Complex.exp (-(θ : ℂ) * Complex.I) * z with hwdef
      have hw : (w.re : ℂ) + (h : ℂ) * Complex.I = w := by
        rw [← hzh]
        exact Complex.re_add_im w
      have hφ : φ w.re = z := by
        simp only [φ]
        rw [hw, hwdef, ← mul_assoc, hexp1, one_mul]
      refine ⟨w.re, ⟨?_, ?_⟩, hφ⟩
      · change (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * Q (φ w.re)).im = 0
        rw [hφ, hk']
        exact hzq
      · rw [← hsq, hw, hwdef, norm_mul, hnorm, one_mul]
        rw [mem_closedBall_zero_iff] at hzb
        exact pow_le_pow_left₀ (norm_nonneg _) hzb 2
  rw [← ncard_image_of_injective _ hinj, himg, ENNReal.ofReal_natCast, ← ENat.toENNReal_coe,
    hYfin.cast_ncard_eq, hYe]


theorem hasStrictFDerivAt_Phi {Q Q' : ℂ → ℂ} {k : ℕ} (l : ℕ) {z : ℂ}
    (hQ : HasStrictDerivAt Q (Q' z) z) (hz : Q z ∈ Complex.slitPlane) :
    ∃ D : ℂ →L[ℝ] ℂ, HasStrictFDerivAt (Phi Q k l) D z ∧
      D.det = -(1 / (k : ℝ)) *
        (Complex.exp ((ang Q k l z : ℂ) * Complex.I) * (Q' z / Q z)).im := by
  have hA := ((hQ.clog hz).hasStrictFDerivAt).restrictScalars ℝ
  have hθ0 := (Complex.imCLM.hasStrictFDerivAt.comp z hA)
  have hθ1 := (hθ0.const_mul (-(1 / (k : ℝ)))).const_add ((l : ℝ) * π / k)
  have hfun : ang Q k l = fun z => (l : ℝ) * π / k + -(1 / (k : ℝ)) * (Complex.log (Q z)).im := by
    funext w
    simp only [ang, Complex.log_im]
    ring
  have hθ : HasStrictFDerivAt (ang Q k l) (-(1 / (k : ℝ)) • (Complex.imCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (Q' z / Q z)).restrictScalars ℝ))) z := by
    rw [hfun]
    exact hθ1
  have hc := Complex.ofRealCLM.hasStrictFDerivAt.comp z hθ
  have he := ((hc.neg).mul_const Complex.I).cexp
  have hm := he.mul (hasStrictFDerivAt_id z)
  have hh := Complex.ofRealCLM.hasStrictFDerivAt.comp z (Complex.imCLM.hasStrictFDerivAt.comp z hm)
  have hΦ := hc.add (hh.mul_const Complex.I)
  refine ⟨_, hΦ, ?_⟩
  rw [det_complex]
  have e3 : Complex.exp (-((ang Q k l z : ℂ) * Complex.I)) = ⟨Real.cos (ang Q k l z), -Real.sin (ang Q k l z)⟩ := by
    have : -((ang Q k l z : ℂ) * Complex.I) = ((-ang Q k l z : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have e3b : Complex.exp (-(ang Q k l z : ℂ) * Complex.I) = ⟨Real.cos (ang Q k l z), -Real.sin (ang Q k l z)⟩ := by
    rw [neg_mul, e3]
  have e2 : Complex.exp ((ang Q k l z : ℂ) * Complex.I) = ⟨Real.cos (ang Q k l z), Real.sin (ang Q k l z)⟩ := by
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
  simp [Complex.mul_re, Complex.mul_im, e2, e3, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring


theorem area_formula {f : ℂ → ℂ} {f' : ℂ → ℂ →L[ℝ] ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, (f' x).det ≠ 0 → HasStrictFDerivAt f (f' x) x) :
    ∃ g : ℂ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℂ
  have hbne : b.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hb.sUnion_eq
    rw [h, sUnion_empty] at this
    exact (empty_ne_univ this)
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  classical
  let W : ℕ → Set ℂ := fun n => if InjOn f (s ∩ e n) then e n else ∅
  let D := disjointed W
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    simp only [W]
    split_ifs
    · exact (hb.isOpen (mem_range_self n)).measurableSet
    · exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hWm
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed W
  have inj : ∀ n, InjOn f (s ∩ D n) := by
    intro n
    have hsub : D n ⊆ W n := disjointed_subset W n
    simp only [W] at hsub
    split_ifs at hsub with h
    · exact h.mono (inter_subset_inter_right _ hsub)
    · rw [subset_empty_iff] at hsub
      rw [hsub, inter_empty]
      exact injOn_empty f
  have cover : ∀ x ∈ s, (f' x).det ≠ 0 → x ∈ ⋃ n, D n := by
    intro x hx hdet
    rw [iUnion_disjointed]
    let L := LinearMap.equivOfDetNeZero (f' x : ℂ →ₗ[ℝ] ℂ) hdet
    let Lc : ℂ ≃L[ℝ] ℂ := L.toContinuousLinearEquiv
    have hL : (Lc : ℂ →L[ℝ] ℂ) = f' x := by
      ext v
      rfl
    have hst' : HasStrictFDerivAt f (Lc : ℂ →L[ℝ] ℂ) x := hL ▸ hst x hx hdet
    obtain ⟨v, ⟨n, rfl⟩, hxv, hvs⟩ := hb.exists_subset_of_mem_open
      hst'.mem_toOpenPartialHomeomorph_source (hst'.toOpenPartialHomeomorph f).open_source
    have hinj : InjOn f (s ∩ e n) := by
      have := (hst'.toOpenPartialHomeomorph f).injOn
      rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
      exact this.mono (inter_subset_right.trans hvs)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [W, if_pos hinj]
    exact hxv
  let s0 := s \ ⋃ n, D n
  have hs0 : ∀ x ∈ s0, (f' x).det = 0 := by
    intro x hx
    by_contra h
    exact hx.2 (cover x hx.1 h)
  have hnull : volume (f '' s0) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hd x hx.1).mono sdiff_subset) hs0
  have himm : ∀ n, MeasurableSet (f '' (s ∩ D n)) := fun n =>
    measurable_image_of_fderivWithin (hs.inter (hDm n))
      (fun x hx => (hd x hx.1).mono inter_subset_left) (inj n)
  refine ⟨fun y => ∑' n, (f '' (s ∩ D n)).indicator 1 y, ?_, ?_, ?_⟩
  · exact Measurable.tsum fun n => measurable_one.indicator (himm n)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hpiece : ∀ n, ((f ⁻¹' {y} ∩ (s ∩ D n)).encard : ℝ≥0∞) =
        (f '' (s ∩ D n)).indicator 1 y := by
      intro n
      by_cases hyn : y ∈ f '' (s ∩ D n)
      · obtain ⟨x, hx, rfl⟩ := hyn
        have : f ⁻¹' {f x} ∩ (s ∩ D n) = {x} := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨hz, hzs⟩
            exact inj n hzs hx hz
          · rintro rfl
            exact ⟨rfl, hx⟩
        rw [this, indicator_of_mem (mem_image_of_mem f hx)]
        simp
      · have : f ⁻¹' {y} ∩ (s ∩ D n) = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hz hzs hzD
          exact hyn ⟨z, ⟨hzs, hzD⟩, hz⟩
        rw [this, indicator_of_notMem hyn]
        simp
    have hfin : ∀ n, (f ⁻¹' {y} ∩ (s ∩ D n)).Finite := by
      intro n
      refine Set.Subsingleton.finite ?_
      intro a ha c hc
      exact inj n ha.2 hc.2 (ha.1.trans hc.1.symm)
    have hU : f ⁻¹' {y} ∩ s = ⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · rintro ⟨hxy, hxs⟩
        by_cases hx : x ∈ ⋃ n, D n
        · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
          exact ⟨n, hxy, hxs, hn⟩
        · exact absurd ⟨x, ⟨hxs, hx⟩, hxy⟩ hy
      · rintro ⟨n, hxy, hxs, -⟩
        exact ⟨hxy, hxs⟩
    have hUm : MeasurableSet (⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n))) :=
      MeasurableSet.iUnion fun n => (hfin n).measurableSet
    rw [hU, ← Measure.count_apply hUm, measure_iUnion _ fun n => (hfin n).measurableSet]
    · refine tsum_congr fun n => ?_
      rw [Measure.count_apply (hfin n).measurableSet, hpiece]
    · intro i j hij
      exact (hDd hij).mono (fun z hz => hz.2.2) (fun z hz => hz.2.2)
  · rw [lintegral_tsum fun n => (measurable_one.indicator (himm n)).aemeasurable]
    simp_rw [lintegral_indicator_one (himm _)]
    rw [← lintegral_inter_add_sdiff _ s (MeasurableSet.iUnion hDm)]
    have h0 : ∫⁻ x in s \ ⋃ n, D n, ENNReal.ofReal |(f' x).det| = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by simp [hs0 x hx])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    · refine tsum_congr fun n => ?_
      rw [lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter (hDm n))
        (fun x hx => (hd x hx.1).mono inter_subset_left) (inj n)]
    · intro i j hij
      exact (hDd hij).mono inter_subset_right inter_subset_right



theorem null_im {Q Q' : ℂ → ℂ} (hQ : ∀ z, HasStrictDerivAt Q (Q' z) z) (hQ'c : Continuous Q')
    (hQ'fin : {z | Q' z = 0}.Countable) : volume {z | (Q z).im = 0} = 0 := by
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQ z).hasDerivAt.continuousAt
  have hs : MeasurableSet {z | (Q z).im = 0} :=
    (isClosed_eq (Complex.continuous_im.comp hQc) continuous_const).measurableSet
  have hd : ∀ x, HasStrictFDerivAt Q
      ((ContinuousLinearMap.toSpanSingleton ℂ (Q' x)).restrictScalars ℝ) x := fun x =>
    (hQ x).hasStrictFDerivAt.restrictScalars ℝ
  obtain ⟨g, -, hgae, hgint⟩ := area_formula hs
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) (fun x _ _ => hd x)
  have hg0 : ∀ᵐ y, g y = 0 := by
    filter_upwards [hgae, measure_eq_zero_iff_ae_notMem.1 volume_im_eq_zero] with y h1 h2
    rw [h1]
    have : Q ⁻¹' {y} ∩ {z | (Q z).im = 0} = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_and]
      intro hz him
      exact h2 (by rw [← hz]; exact him)
    rw [this]
    simp
  have hdet : ∀ x, ((ContinuousLinearMap.toSpanSingleton ℂ (Q' x)).restrictScalars ℝ).det =
      Complex.normSq (Q' x) := by
    intro x
    rw [det_complex]
    simp [Complex.normSq_apply]
  have h0 : ∫⁻ x in {z | (Q z).im = 0}, ENNReal.ofReal |Complex.normSq (Q' x)| = 0 := by
    simp_rw [← hdet]
    rw [← hgint, lintegral_congr_ae hg0, lintegral_zero]
  have hmeas : Measurable fun x => ENNReal.ofReal |Complex.normSq (Q' x)| :=
    ENNReal.measurable_ofReal.comp
      ((Complex.continuous_normSq.comp hQ'c).abs.measurable)
  rw [lintegral_eq_zero_iff hmeas, Filter.EventuallyEq, ae_restrict_iff' hs] at h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0, hQ'fin.ae_notMem volume] with x hx1 hx2 hx3
  have := hx1 hx3
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff,
    Complex.normSq_eq_zero] at this
  exact hx2 this

theorem lintegral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal ‖z‖⁻¹ = ENNReal.ofReal (2 * π * T) := by
  rw [← lintegral_indicator measurableSet_closedBall, ← Complex.lintegral_comp_polarCoord_symm]
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        (Metric.closedBall (0 : ℂ) T).indicator (fun z => ENNReal.ofReal ‖z‖⁻¹)
          (Complex.polarCoord.symm p))
      ((Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π).indicator fun _ => (1 : ℝ≥0∞))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    dsimp only
    by_cases hle : r ≤ T
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∈ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := ⟨⟨hr0, hle⟩, hθ⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∉ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∉ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, setLIntegral_one, Set.inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
    sub_zero, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul hT, mul_comm]

theorem integrableOn_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume := by
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ‖‖z‖⁻¹‖ₑ =
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal ‖z‖⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg z))]
  rw [hcongr, lintegral_inv_norm_closedBall hT]
  exact ENNReal.ofReal_lt_top

theorem integrableOn_inv_norm_sub_closedBall (a : ℂ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun z : ℂ => ‖(z - a)⁻¹‖) (Metric.closedBall (0 : ℂ) T) volume := by
  have htrans : IntegrableOn (fun z : ℂ => ‖z - a‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume ↔
      IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (Metric.closedBall (-a) T) volume := by
    have hmp := measurePreserving_sub_right (volume : Measure ℂ) a
    have hpre : (fun z : ℂ => z - a) ⁻¹' Metric.closedBall (-a) T =
        Metric.closedBall (0 : ℂ) T := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
    have h := hmp.integrableOn_comp_preimage (Homeomorph.subRight a).measurableEmbedding
      (s := Metric.closedBall (-a) T) (f := fun w : ℂ => ‖w‖⁻¹)
    rw [hpre] at h
    exact h
  simp_rw [norm_inv]
  rw [htrans]
  set S₁ : Set ℂ := Metric.closedBall (-a) T
  set S₂ : Set ℂ := Metric.closedBall (0 : ℂ) T
  have hunion : S₁ = (S₁ ∩ S₂) ∪ (S₁ \ S₂) := (Set.inter_union_sdiff S₁ S₂).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_inv_norm_closedBall hT.le).mono_set Set.inter_subset_right
  · have hfin : volume (S₁ \ S₂) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top
    refine (integrableOn_const (C := T⁻¹) hfin.ne).mono'
      continuous_norm.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)]
      with w hw
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by
        simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
    exact inv_anti₀ hT hgt.le

theorem ang_mem {Q : ℂ → ℂ} {k l : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ∈ U Q k l) :
    ang Q k l z ∈ Ioo 0 π := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨-, h1, h2⟩ := hz
  constructor
  · rw [ang]
    apply div_pos _ hkpos
    linarith
  · rw [ang, div_lt_iff₀ hkpos]
    linarith

theorem rhs_sum {k : ℕ} (a : ℝ) (ha1 : -π < a) (ha2 : a < π) (ha0 : a ≠ 0)
    (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) (hper : f k = f 0) (ind : ℕ → ℝ≥0∞)
    (hind : ∀ l, ind l =
      if a ∈ Ioo ((l : ℝ) * π - k * π) ((l : ℝ) * π) then ENNReal.ofReal (f l) else 0) :
    ∑ l ∈ Finset.range (k + 1), ind l = ENNReal.ofReal (∑ l ∈ Finset.range k, f l) := by
  rw [Finset.sum_congr rfl fun l _ => hind l, ENNReal.ofReal_sum_of_nonneg fun l _ => hf l]
  have hpi := pi_pos
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · rw [Finset.sum_range_succ, if_neg (fun h => by
      have := h.1
      linarith), add_zero]
    refine Finset.sum_congr rfl fun l hl => if_pos ⟨?_, ?_⟩
    · have hl' : (l : ℝ) + 1 ≤ k := by
        have := Finset.mem_range.1 hl
        exact_mod_cast this
      nlinarith
    · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith
  · rw [Finset.sum_range_succ', if_neg (fun h => by
      have := h.2
      simp only [Nat.cast_zero, zero_mul] at this
      linarith), add_zero]
    have hc : ∀ l ∈ Finset.range k,
        (if a ∈ Ioo (((l + 1 : ℕ) : ℝ) * π - k * π) (((l + 1 : ℕ) : ℝ) * π) then
          ENNReal.ofReal (f (l + 1)) else 0) = ENNReal.ofReal (f (l + 1)) := by
      intro l hl
      have hl' : ((l + 1 : ℕ) : ℝ) ≤ k := by
        have := Finset.mem_range.1 hl
        exact_mod_cast this
      have hl1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      refine if_pos ⟨?_, ?_⟩
      · nlinarith
      · nlinarith
    rw [Finset.sum_congr rfl hc]
    have h1 := Finset.sum_range_succ' (fun l => ENNReal.ofReal (f l)) k
    have h2 := Finset.sum_range_succ (fun l => ENNReal.ofReal (f l)) k
    rw [hper] at h2
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (h1.symm.trans h2)

theorem solution_aux :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n k hk hkn G hmon hdeg hcoef ξ hξ T hT
  obtain ⟨hPQ, hP'ne, hlogd⟩ := poly_facts hkn hmon hdeg hξ
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G) with hPdef
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℂ → ℂ, Q = fun z => ∏ i, (z - ξ i) := ⟨_, rfl⟩
  have hQz : ∀ z, ∏ i, (z - ξ i) = Q z := fun z => by rw [hQdef]
  have hPQ' : ∀ z, P.eval z = Q z := fun z => by rw [hPQ, hQz]
  simp_rw [hPQ']
  have hQzero : ∀ z, Q z = 0 → ∃ i, z = ξ i := by
    intro z hz
    rw [← hQz, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz
    exact ⟨i, sub_eq_zero.1 hi⟩
  set Q' : ℂ → ℂ := fun z => P.derivative.eval z with hQ'def
  have hQfun : (fun x => P.eval x) = Q := funext hPQ'
  have hQd : ∀ z, HasStrictDerivAt Q (Q' z) z := fun z => hQfun ▸ P.hasStrictDerivAt z
  have hQc : Continuous Q := hQfun ▸ P.continuous
  have hQ'c : Continuous Q' := P.derivative.continuous
  have hV : ∀ z, Q z ≠ 0 → Q' z / Q z = ∑ i, (z - ξ i)⁻¹ := by
    intro z hz
    have := hlogd z (by rwa [hPQ'])
    rwa [hPQ'] at this
  have hkpos : 0 < k := hk
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hnull : ∀ᵐ z, (Q z).im ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1
      (null_im hQd hQ'c (by exact (Polynomial.finite_setOfPred_isRoot hP'ne).countable))
  let F : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun l z => fderiv ℝ (Phi Q k l) z
  have hderiv : ∀ l, ∀ z ∈ U Q k l, HasStrictFDerivAt (Phi Q k l) (F l z) z ∧
      (F l z).det = -(1 / (k : ℝ)) *
        (Complex.exp ((ang Q k l z : ℂ) * Complex.I) * (Q' z / Q z)).im := by
    intro l z hz
    obtain ⟨D, hD, hdet⟩ := hasStrictFDerivAt_Phi l (hQd z) hz.1
    have hF : F l z = D := hD.hasFDerivAt.fderiv
    rw [hF]
    exact ⟨hD, hdet⟩
  have hUo : ∀ l, IsOpen (U Q k l) := fun l =>
    (Complex.continuousOn_arg.isOpen_inter_preimage Complex.isOpen_slitPlane
      isOpen_Ioo).preimage hQc
  have hSm : ∀ l, MeasurableSet (closedBall (0 : ℂ) T ∩ U Q k l) := fun l =>
    measurableSet_closedBall.inter (hUo l).measurableSet
  have harea : ∀ l, ∃ g : ℂ → ℝ≥0∞, Measurable g ∧
      (∀ᵐ y, g y = (((Phi Q k l ⁻¹' {y} ∩ (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) :
        ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in closedBall (0 : ℂ) T ∩ U Q k l, ENNReal.ofReal |(F l x).det| :=
    fun l => area_formula (hSm l)
      (fun x hx => (hderiv l x hx.2).1.hasFDerivAt.hasFDerivWithinAt)
      (fun x hx _ => (hderiv l x hx.2).1)
  choose g hgm hgae hgint using harea
  set gs : ℂ → ℝ≥0∞ := fun y => ∑ l ∈ Finset.range (k + 1), g l y with hgs
  have hgsm : Measurable gs := Finset.measurable_sum _ fun l _ => hgm l
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℝ, R = fun z => ‖∑ j, (z - ξ j)⁻¹‖ *
      (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
        Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|) := ⟨_, rfl⟩
  have hpt : ∀ z, (Q z).im ≠ 0 → ∑ l ∈ Finset.range (k + 1),
      (U Q k l).indicator (fun x => ENNReal.ofReal |(F l x).det|) z = ENNReal.ofReal (R z) := by
    intro z hz
    have hQ0 : Q z ≠ 0 := fun h => hz (by rw [h]; rfl)
    have hslit : Q z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hz)
    have ha0 : Complex.arg (Q z) ≠ 0 := fun h => hz (Complex.arg_eq_zero_iff.1 h).2
    have ha1 : -π < Complex.arg (Q z) := Complex.neg_pi_lt_arg _
    have ha2 : Complex.arg (Q z) < π :=
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hslit).1
    set V := ∑ i, (z - ξ i)⁻¹ with hVdef
    have hRz : R z = ∑ l ∈ Finset.range k, 1 / (k : ℝ) * ‖V‖ *
        |Real.sin (((k : ℝ) * Complex.arg V - Complex.arg (Q z) + (l : ℝ) * π) / k)| := by
      rw [hR]
      dsimp only
      rw [hQz, Fin.sum_univ_eq_sum_range (fun j => |Real.sin (((k : ℝ) * Complex.arg V -
        Complex.arg (Q z) + (j : ℝ) * π) / k)|) k, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hRz]
    apply rhs_sum (Complex.arg (Q z)) ha1 ha2 ha0
      (fun l => 1 / (k : ℝ) * ‖V‖ *
        |Real.sin (((k : ℝ) * Complex.arg V - Complex.arg (Q z) + (l : ℝ) * π) / k)|)
      (fun l => by positivity)
    · have : ((k : ℝ) * Complex.arg V - Complex.arg (Q z) + (k : ℝ) * π) / k =
          ((k : ℝ) * Complex.arg V - Complex.arg (Q z) + ((0 : ℕ) : ℝ) * π) / k + π := by
        field_simp
        ring
      rw [this, Real.sin_add_pi, abs_neg]
    · intro l
      by_cases hl : z ∈ U Q k l
      · rw [indicator_of_mem hl, if_pos (show Complex.arg (Q z) ∈ _ from hl.2), (hderiv l z hl).2, hV z hQ0, im_exp_mul]
        have hang : ang Q k l z + Complex.arg V =
            ((k : ℝ) * Complex.arg V - Complex.arg (Q z) + (l : ℝ) * π) / k := by
          simp only [ang]
          field_simp
          ring
        rw [hang, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / k), abs_mul,
          abs_of_nonneg (norm_nonneg _), mul_assoc]
      · rw [indicator_of_notMem hl, if_neg (show Complex.arg (Q z) ∉ _ from fun h => hl ⟨hslit, h⟩)]
  have hRmeas : Measurable R := by
    rw [hR]
    fun_prop
  have hRnn : ∀ z, 0 ≤ R z := by
    intro z
    rw [hR]
    positivity
  have hRint : IntegrableOn R (closedBall (0 : ℂ) T) := by
    have hdom : IntegrableOn (fun z => ∑ i, ‖(z - ξ i)⁻¹‖) (closedBall (0 : ℂ) T) :=
      integrable_finsetSum _ fun i _ =>
        (integrableOn_inv_norm_sub_closedBall (ξ i) (by linarith : (0 : ℝ) < T + 1)).mono_set
          (closedBall_subset_closedBall (by linarith))
    refine hdom.mono' hRmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hRnn z), hR]
    dsimp only
    have hs : 1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
        Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| ≤ 1 := by
      have h1 : ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| ≤ ∑ _j : Fin k, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Real.abs_sin_le_one _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h1
      calc 1 / (k : ℝ) * _ ≤ 1 / (k : ℝ) * k := by gcongr
        _ = 1 := by field_simp
    calc ‖∑ j, (z - ξ j)⁻¹‖ * _ ≤ ‖∑ j, (z - ξ j)⁻¹‖ * 1 :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ ≤ ∑ i, ‖(z - ξ i)⁻¹‖ := by
          rw [mul_one]
          exact norm_sum_le _ _
  have hlin : ∫⁻ y, gs y = ∫⁻ z in closedBall (0 : ℂ) T, ENNReal.ofReal (R z) := by
    rw [lintegral_finsetSum _ (fun l _ => hgm l)]
    simp_rw [hgint]
    have hdetm : ∀ l, Measurable fun x => ENNReal.ofReal |(F l x).det| := fun l =>
      ENNReal.measurable_ofReal.comp
        ((ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ (Phi Q k l))).abs)
    have hind : ∀ l, ∫⁻ x in closedBall (0 : ℂ) T ∩ U Q k l, ENNReal.ofReal |(F l x).det| =
        ∫⁻ x in closedBall (0 : ℂ) T,
          (U Q k l).indicator (fun x => ENNReal.ofReal |(F l x).det|) x := by
      intro l
      rw [lintegral_indicator (hUo l).measurableSet,
        Measure.restrict_restrict (hUo l).measurableSet, inter_comm]
    simp_rw [hind]
    rw [← lintegral_finsetSum _ (fun l _ => (hdetm l).indicator (hUo l).measurableSet)]
    apply lintegral_congr_ae
    exact (ae_restrict_of_ae hnull).mono fun z hz => hpt z hz
  have hfin : ∫⁻ y, gs y ≠ ⊤ := by
    rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hRint (Filter.Eventually.of_forall hRnn)]
    exact ENNReal.ofReal_ne_top
  have hgsE : ∀ᵐ y, gs y = ∑ l ∈ Finset.range (k + 1),
      (((Phi Q k l ⁻¹' {y} ∩ (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) ∧
      gs y < ⊤ := by
    filter_upwards [ae_all_iff.2 hgae, ae_lt_top hgsm hfin] with y h1 h2
    exact ⟨Finset.sum_congr rfl fun l _ => h1 l, h2⟩
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hsymm : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p =
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    intro p
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      gs ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = ∑ l ∈ Finset.range (k + 1),
      (((Phi Q k l ⁻¹' {(p.1 : ℂ) + (p.2 : ℂ) * Complex.I} ∩
        (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) ∧
      gs ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) < ⊤ := by
    rw [← Measure.volume_eq_prod]
    have := hmp.quasiMeasurePreserving.ae hgsE
    filter_upwards [this] with p hp
    rw [hsymm] at hp
    exact hp
  have hae3 := Measure.ae_ae_of_ae_prod hae2
  have hint : ∫⁻ y, gs y = ∫⁻ θ : ℝ, ∫⁻ h : ℝ, gs ((θ : ℂ) + (h : ℂ) * Complex.I) := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [hsymm]
    rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
    try rfl
  have hsinae : ∀ᵐ θ : ℝ, Real.sin (k * θ) ≠ 0 := by
    have hc : {θ : ℝ | Real.sin (k * θ) = 0}.Countable := by
      refine (countable_range fun n : ℤ => (n : ℝ) * π / k).mono ?_
      intro θ hθ
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hθ
      refine ⟨n, ?_⟩
      show (n : ℝ) * π / k = θ
      rw [div_eq_iff hkR.ne', hn]
      ring
    filter_upwards [hc.ae_notMem volume] with θ hθ
    exact hθ
  have hzeroae : ∀ θ : ℝ, ∀ᵐ h : ℝ,
      ∀ z, Q z = 0 → (Complex.exp (-(θ : ℂ) * Complex.I) * z).im ≠ h := by
    intro θ
    have hc : (range fun i => (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im).Countable :=
      (finite_range _).countable
    filter_upwards [hc.ae_notMem volume] with h hh z hz heq
    obtain ⟨i, rfl⟩ := hQzero z hz
    exact hh ⟨i, heq⟩
  rw [hR.symm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ofReal_integral_eq_lintegral_ofReal hRint (Filter.Eventually.of_forall hRnn), ← hlin, hint]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [hae3, hsinae] with θ hθ1 hθ2
  by_cases hθI : θ ∈ Ioo 0 π
  · rw [indicator_of_mem hθI]
    apply lintegral_congr_ae
    filter_upwards [hθ1, hzeroae θ] with h hh1 hh2
    rw [hh1.1]
    exact line_count hkpos hT hθI hθ2 hh2 (hh1.1 ▸ hh1.2)
  · rw [indicator_of_notMem hθI]
    symm
    rw [lintegral_congr_ae (hθ1.mono fun h hh => hh.1)]
    have hE : ∀ h : ℝ, ∑ l ∈ Finset.range (k + 1),
        (((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I} ∩
          (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) = 0 := by
      intro h
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Set.encard_eq_zero.2 ?_]
      · exact ENat.toENNReal_zero
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hz1, -, hz3⟩
        have := (Phi_eq_iff.1 hz1).1
        exact hθI (this ▸ ang_mem hkpos hz3)
    simp only [hE, lintegral_zero]

end Erdos114CroftonDisk

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case1Proof :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 :=
  Erdos114CroftonDisk.solution_aux




open Polynomial MeasureTheory Real
open scoped ENNReal

namespace Erdos114H2Work

private lemma complex_eq_norm_mul_exp_arctan {w : ℂ} (hw : 0 < w.re) :
    w = (‖w‖ : ℂ) * Complex.exp ((Real.arctan (w.im / w.re) : ℂ) * Complex.I) := by
  have hnorm : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    ring_nf
  have hsq : Real.sqrt (1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
    have h1 : 1 + (w.im / w.re) ^ 2 = (w.re ^ 2 + w.im ^ 2) / w.re ^ 2 := by
      field_simp [hw.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hw.le, ← hnorm]
  have hnorm_pos : 0 < ‖w‖ := by
    have : 0 < w.re ^ 2 + w.im ^ 2 := by positivity
    rw [hnorm]; exact Real.sqrt_pos.2 this
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    rw [Real.cos_arctan, hsq]
    field_simp [hw.ne', hnorm_pos.ne']
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
    rw [Real.sin_arctan, hsq]
    field_simp [hw.ne', hnorm_pos.ne']
    ring

private lemma arctan_div_sqrt_eq_arcsin {h T : ℝ} (hT : 0 < T) (hh : |h| < T) :
    Real.arctan (h / Real.sqrt (T ^ 2 - h ^ 2)) = Real.arcsin (h / T) := by
  have hsub : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh]
  have hrt : 0 < Real.sqrt (T ^ 2 - h ^ 2) := Real.sqrt_pos.2 hsub
  have h1 : Real.sin (Real.arctan (h / Real.sqrt (T ^ 2 - h ^ 2))) = h / T := by
    rw [Real.sin_arctan]
    have hsq : Real.sqrt (1 + (h / Real.sqrt (T ^ 2 - h ^ 2)) ^ 2) =
        T / Real.sqrt (T ^ 2 - h ^ 2) := by
      have h2 : 1 + (h / Real.sqrt (T ^ 2 - h ^ 2)) ^ 2 = T ^ 2 / (T ^ 2 - h ^ 2) := by
        field_simp [hrt.ne']
        rw [Real.sq_sqrt hsub.le]
        ring
      rw [h2, Real.sqrt_div (by positivity), Real.sqrt_sq hT.le]
    rw [hsq]
    field_simp [hrt.ne', hT.ne']
  rw [← h1, Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le]

private lemma abs_arctan_le_abs (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := by
    intro x hx
    have hmono : MonotoneOn (fun y => y - Real.arctan y) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.sub Real.continuous_arctan).continuousOn
      · intro y _
        exact ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)).differentiableAt.differentiableWithinAt
      · intro y _
        have hd : HasDerivAt (fun z => z - Real.arctan z) (1 - 1 / (1 + y ^ 2)) y :=
          (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
        rw [hd.deriv]
        have : 1 / (1 + y ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ (by nlinarith) (by positivity)
        linarith
    have := hmono (Set.mem_Ici.2 le_rfl) hx hx
    simp only [Real.arctan_zero, sub_zero] at this
    linarith
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (Real.arctan_nonneg.2 ht), abs_of_nonneg ht]
    exact hnonneg t ht
  · have hnt : 0 ≤ -t := by linarith
    have hat_np : Real.arctan t ≤ 0 := by
      have h := Real.arctan_strictMono.monotone ht
      simpa [Real.arctan_zero] using h
    rw [abs_of_nonpos hat_np, abs_of_nonpos ht, ← Real.arctan_neg]
    exact hnonneg (-t) hnt

private lemma integral_arcsin_abs_div {T : ℝ} (hT : 0 < T) :
    ∫ h in Set.Ioo (-T) T, Real.arcsin (|h| / T) = (π - 2) * T := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcont : Continuous (fun h : ℝ => Real.arcsin (|h| / T)) :=
    Real.continuous_arcsin.comp (continuous_abs.div_const T)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
  have hleft : ∫ h in (-T)..0, Real.arcsin (|h| / T) = ∫ h in (0 : ℝ)..T, Real.arcsin (|h| / T) := by
    have := intervalIntegral.integral_comp_neg
      (f := fun h : ℝ => Real.arcsin (|h| / T)) (a := -T) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at this
    exact this
  rw [hleft, ← two_mul]
  have heq : ∫ h in (0 : ℝ)..T, Real.arcsin (|h| / T) = ∫ h in (0 : ℝ)..T, Real.arcsin (h / T) := by
    apply intervalIntegral.integral_congr
    intro h hh
    rw [Set.uIcc_of_le hT.le] at hh
    dsimp only
    rw [abs_of_nonneg hh.1]
  rw [heq]
  let F : ℝ → ℝ := fun h => h * Real.arcsin (h / T) + T * Real.sqrt (1 - (h / T) ^ 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    have h1 : Continuous F :=
      (continuous_id.mul (Real.continuous_arcsin.comp (continuous_id.div_const T))).add
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_id.div_const T).pow 2))))
    exact h1.continuousOn
  have hF_deriv : ∀ h ∈ Set.Ioo 0 T, HasDerivAt F (Real.arcsin (h / T)) h := by
    intro h hh
    have hsub : 0 < 1 - (h / T) ^ 2 := by
      have hlt : h / T < 1 := (div_lt_one hT).2 hh.2
      have hpos : 0 < h / T := div_pos hh.1 hT
      nlinarith
    have hd1 : HasDerivAt (fun x => x / T) (1 / T) h := by
      simpa using (hasDerivAt_id h).div_const T
    have hd_arcsin : HasDerivAt (fun x => Real.arcsin (x / T))
        (1 / Real.sqrt (1 - (h / T) ^ 2) * (1 / T)) h :=
      (Real.hasDerivAt_arcsin (by
        have hpos : 0 < h / T := div_pos hh.1 hT
        linarith) (by
        have hlt : h / T < 1 := (div_lt_one hT).2 hh.2
        linarith)).comp h hd1
    have hd_left : HasDerivAt (fun x => x * Real.arcsin (x / T))
        (1 * Real.arcsin (h / T) + h * (1 / Real.sqrt (1 - (h / T) ^ 2) * (1 / T))) h :=
      (hasDerivAt_id h).fun_mul hd_arcsin
    have hd_sq : HasDerivAt (fun x => 1 - (x / T) ^ 2) (0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) h :=
      (hasDerivAt_const h (1 : ℝ)).fun_sub (hd1.pow 2)
    have hd_sqrt : HasDerivAt (fun x => Real.sqrt (1 - (x / T) ^ 2))
        ((0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) / (2 * Real.sqrt (1 - (h / T) ^ 2))) h :=
      hd_sq.sqrt hsub.ne'
    have hd_right : HasDerivAt (fun x => T * Real.sqrt (1 - (x / T) ^ 2))
        (T * ((0 - 2 * (h / T) ^ (2 - 1) * (1 / T)) / (2 * Real.sqrt (1 - (h / T) ^ 2)))) h :=
      hd_sqrt.const_mul T
    have hd_tot := hd_left.fun_add hd_right
    have hrt_ne : Real.sqrt (1 - (h / T) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hsub).ne'
    refine hd_tot.congr_deriv ?_
    have hpow1 : (h / T) ^ (2 - 1) = h / T := pow_one _
    rw [hpow1]
    field_simp [hT.ne', hrt_ne]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cont hF_deriv
    ((Real.continuous_arcsin.comp (continuous_id.div_const T)).intervalIntegrable 0 T)
  rw [hFTC]
  simp only [F, div_self hT.ne', one_pow, sub_self, Real.sqrt_zero, mul_zero, add_zero,
    zero_div, Real.arcsin_zero, Real.arcsin_one]
  norm_num
  ring

private lemma int_mul_pi_mem_Ioo_finite (a b : ℝ) :
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}).Finite := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hsub : {j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b} ⊆
      Set.Icc (Int.floor (a / π)) (Int.ceil (b / π)) := by
    intro j hj
    constructor
    · have h1 : (Int.floor (a / π) : ℝ) < (j : ℝ) :=
        lt_of_le_of_lt (Int.floor_le (a / π)) ((div_lt_iff₀ hpi).2 hj.1)
      exact (Int.cast_lt (R := ℝ).1 h1).le
    · have h2 : (j : ℝ) < (Int.ceil (b / π) : ℝ) :=
        lt_of_lt_of_le ((lt_div_iff₀ hpi).2 hj.2) (Int.le_ceil (b / π))
      exact (Int.cast_lt (R := ℝ).1 h2).le
  exact (Set.finite_Icc _ _).subset hsub

private lemma ncard_int_mul_pi_eq_tsum (a b : ℝ) :
    (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}).ncard : ℝ≥0∞) =
    ∑' j : ℤ, if (j : ℝ) * π ∈ Set.Ioo a b then (1 : ℝ≥0∞) else 0 := by
  let S : Set ℤ := {j : ℤ | (j : ℝ) * π ∈ Set.Ioo a b}
  have hSfin := int_mul_pi_mem_Ioo_finite a b
  rw [tsum_eq_sum (s := hSfin.toFinset)]
  · have hsum : ∑ j ∈ hSfin.toFinset, (if (j : ℝ) * π ∈ Set.Ioo a b then (1 : ℝ≥0∞) else 0) =
        ∑ _j ∈ hSfin.toFinset, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjS : (j : ℝ) * π ∈ Set.Ioo a b := (Set.Finite.mem_toFinset hSfin).1 hj
      rw [if_pos hjS]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card S hSfin]
  · intro j hj
    have hjS : ¬ ((j : ℝ) * π ∈ Set.Ioo a b) := fun h => hj ((Set.Finite.mem_toFinset hSfin).2 h)
    rw [if_neg hjS]

private lemma measurable_lattice_count {n : ℕ} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Measurable (fun p : ℝ × ℝ =>
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * p.1 + u p.2) ((n : ℝ) * p.1 + v p.2)}).ncard : ℝ≥0∞)) := by
  have heq : (fun p : ℝ × ℝ =>
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * p.1 + u p.2) ((n : ℝ) * p.1 + v p.2)}).ncard : ℝ≥0∞)) =
      fun p : ℝ × ℝ => ∑' j : ℤ, Set.indicator
        {q : ℝ × ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * q.1 + u q.2) ((n : ℝ) * q.1 + v q.2)}
        (fun _ => (1 : ℝ≥0∞)) p := by
    ext p
    rw [ncard_int_mul_pi_eq_tsum]
    congr 1; ext j
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [heq]
  refine Measurable.tsum fun j => measurable_const.indicator ?_
  have ho1 : IsOpen {q : ℝ × ℝ | (n : ℝ) * q.1 + u q.2 < (j : ℝ) * π} :=
    isOpen_lt ((continuous_const.mul continuous_fst).add (hu.comp continuous_snd)) continuous_const
  have ho2 : IsOpen {q : ℝ × ℝ | (j : ℝ) * π < (n : ℝ) * q.1 + v q.2} :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_fst).add (hv.comp continuous_snd))
  exact (ho1.inter ho2).measurableSet

private lemma lintegral_int_mul_pi_mem_Ioo {n : ℕ} (hn : 0 < n) {u v : ℝ} (_huv : u ≤ v) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) π,
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + u) ((n : ℝ) * θ + v)}).ncard : ℝ≥0∞) =
      ENNReal.ofReal (v - u) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hpt : ∀ θ : ℝ,
      (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + u) ((n : ℝ) * θ + v)}).ncard : ℝ≥0∞) =
      ∑' j : ℤ, Set.indicator
        {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)}
        (fun _ => (1 : ℝ≥0∞)) θ := by
    intro θ
    rw [ncard_int_mul_pi_eq_tsum]
    congr 1; ext j
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [hpt]
  rw [MeasureTheory.lintegral_tsum]
  · have hterm : ∀ j : ℤ,
        ∫⁻ θ in Set.Ioo (0 : ℝ) π,
          Set.indicator {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)}
            (fun _ => (1 : ℝ≥0∞)) θ =
        ENNReal.ofReal ((n : ℝ)⁻¹) *
          volume (Set.Ico (0 : ℝ) ((n : ℝ) * π) ∩ Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) := by
      intro j
      have hset : {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)} =
          (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_preimage]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, MeasureTheory.lintegral_indicator (measurableSet_Ioo.preimage (measurable_const_mul _))]
      simp only [MeasureTheory.lintegral_const, one_mul, Measure.restrict_apply_univ,
        Measure.restrict_apply (measurableSet_Ioo.preimage (measurable_const_mul _))]
      have hpre : Set.Ioo (0 : ℝ) π =
          (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo (0 : ℝ) ((n : ℝ) * π) := by
        ext t
        simp only [Set.mem_Ioo, Set.mem_preimage]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨mul_pos hnR h1, mul_lt_mul_of_pos_left h2 hnR⟩
        · rintro ⟨h1, h2⟩
          exact ⟨(mul_pos_iff_of_pos_left hnR).1 h1, (mul_lt_mul_iff_right₀ hnR).1 h2⟩
      rw [hpre, Set.inter_comm, ← Set.preimage_inter, Real.volume_preimage_mul_left hnR.ne']
      rw [abs_of_pos (inv_pos.2 hnR)]
      congr 1
      apply MeasureTheory.measure_congr
      have hnull : (Set.Ioo (0 : ℝ) ((n : ℝ) * π) : Set ℝ) =ᵐ[volume]
          Set.Ico (0 : ℝ) ((n : ℝ) * π) := MeasureTheory.Ioo_ae_eq_Ico
      filter_upwards [hnull] with x hx
      exact propext (and_congr_left' (eq_iff_iff.1 hx))
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    have hsplit : ∀ j : ℤ,
        volume (Set.Ico (0 : ℝ) ((n : ℝ) * π) ∩ Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) =
        ∑ r ∈ Finset.range n,
          volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
            Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) := by
      intro j
      have hunion : Set.Ico (0 : ℝ) ((n : ℝ) * π) =
          ⋃ r ∈ Finset.range n, Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) := by
        ext x
        simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨hx0, hxn⟩
          refine ⟨Nat.floor (x / π), ?_, ?_, ?_⟩
          · have : x / π < (n : ℝ) := (div_lt_iff₀ hpi).2 hxn
            exact (Nat.floor_lt (div_nonneg hx0 hpi.le)).2 this
          · exact (le_div_iff₀ hpi).1 (Nat.floor_le (div_nonneg hx0 hpi.le))
          · exact (div_lt_iff₀ hpi).1 (Nat.lt_floor_add_one (x / π))
        · rintro ⟨r, hr, h1, h2⟩
          refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
          have hr1 : ((r : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hr
          nlinarith
      rw [hunion, Set.iUnion₂_inter, MeasureTheory.measure_biUnion_finset]
      · intro r₁ _ r₂ _ hne
        apply Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((r₁ : ℝ) + 1) ≤ (r₂ : ℝ) := by exact_mod_cast hlt
          nlinarith [hx₁.2, hx₂.1]
        · have : ((r₂ : ℝ) + 1) ≤ (r₁ : ℝ) := by exact_mod_cast hgt
          nlinarith [hx₂.2, hx₁.1]
      · intro r _
        exact measurableSet_Ico.inter measurableSet_Ioo
    simp_rw [hsplit]
    have htsum_sum : ∀ (s : Finset ℕ) (F : ℕ → ℤ → ℝ≥0∞),
        (∑' j : ℤ, ∑ r ∈ s, F r j) = ∑ r ∈ s, ∑' j : ℤ, F r j := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp_rw [Finset.sum_cons, ENNReal.tsum_add, ih]
    rw [htsum_sum]
    have hinner : ∀ r ∈ Finset.range n,
        ∑' j : ℤ, volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
          Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) = ENNReal.ofReal (v - u) := by
      intro r _
      have hshift : ∀ j : ℤ,
          volume (Set.Ico ((r : ℝ) * π) (((r : ℝ) + 1) * π) ∩
            Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u)) =
          volume (Set.Ico ((((r : ℤ) - j : ℤ) : ℝ) * π) (((((r : ℤ) - j : ℤ) : ℝ) + 1) * π) ∩
            Set.Ioo (-v) (-u)) := by
        intro j
        rw [← MeasureTheory.measure_preimage_add volume ((j : ℝ) * π)]
        congr 1
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo, Int.cast_sub,
          Int.cast_natCast]
        constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      simp_rw [hshift]
      have heq_tsum :
          (∑' j : ℤ, volume (Set.Ico ((((r : ℤ) - j : ℤ) : ℝ) * π)
            (((((r : ℤ) - j : ℤ) : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u))) =
          ∑' k : ℤ, volume (Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)) :=
        Equiv.tsum_eq (Equiv.subLeft (r : ℤ))
          (fun k : ℤ => volume (Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)))
      rw [heq_tsum, ← MeasureTheory.measure_iUnion]
      · have hcov : (⋃ k : ℤ, Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π) ∩ Set.Ioo (-v) (-u)) =
            Set.Ioo (-v) (-u) := by
          rw [← Set.iUnion_inter]
          have huniv : (⋃ k : ℤ, Set.Ico ((k : ℝ) * π) (((k : ℝ) + 1) * π)) = Set.univ := by
            ext x
            simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
            refine ⟨Int.floor (x / π), ?_, ?_⟩
            · exact (le_div_iff₀ hpi).1 (Int.floor_le (x / π))
            · exact (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (x / π))
          rw [huniv, Set.univ_inter]
        rw [hcov, Real.volume_Ioo]
        ring_nf
      · intro k₁ k₂ hne
        apply Disjoint.mono Set.inter_subset_left Set.inter_subset_left
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((k₁ : ℝ) + 1) ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
          nlinarith [hx₁.2, hx₂.1]
        · have : ((k₂ : ℝ) + 1) ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
          nlinarith [hx₂.2, hx₁.1]
      · intro k
        exact measurableSet_Ico.inter measurableSet_Ioo
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    rw [inv_mul_cancel₀ hnR.ne', ENNReal.ofReal_one, one_mul]
  · intro j
    have hset : {t : ℝ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * t + u) ((n : ℝ) * t + v)} =
        (fun t : ℝ => (n : ℝ) * t) ⁻¹' Set.Ioo ((j : ℝ) * π - v) ((j : ℝ) * π - u) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_preimage]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset]
    exact (measurable_const.indicator (measurableSet_Ioo.preimage (measurable_const_mul _))).aemeasurable

private noncomputable def imPoly (q : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff j).im * Polynomial.X ^ j

private lemma imPoly_eval (q : ℂ[X]) (x : ℝ) : (imPoly q).eval x = (q.eval (x : ℂ)).im := by
  rw [imPoly, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private lemma imPoly_natDegree_le (q : ℂ[X]) : (imPoly q).natDegree ≤ q.natDegree := by
  rw [imPoly]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

private lemma imPoly_coeff (q : ℂ[X]) {j : ℕ} (hj : j ≤ q.natDegree) :
    (imPoly q).coeff j = (q.coeff j).im := by
  rw [imPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (q.natDegree + 1)) j]
  simp [Finset.mem_range.2 (Nat.lt_succ_of_le hj)]

private lemma scaled_deriv_props {n k : ℕ} (hkn : k + 2 ≤ n) {G : ℂ[X]}
    (hmon : G.Monic) (hdeg : G.natDegree = n) (hcoef : G.coeff (n - 1) = 0) :
    let P := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
    P.Monic ∧ P.natDegree = n - k ∧ P.coeff (n - k - 1) = 0 := by
  intro P
  have hk_le : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 hk_le).ne'
  have hP_coeff : ∀ j : ℕ, P.coeff j =
      (n.descFactorial k : ℂ)⁻¹ * (((j + k).descFactorial k : ℂ) * G.coeff (j + k)) := by
    intro j
    simp only [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative]
    ring
  have hP_top : P.coeff (n - k) = 1 := by
    rw [hP_coeff (n - k), Nat.sub_add_cancel hk_le]
    have hGn : G.coeff n = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    rw [hGn, mul_one, inv_mul_cancel₀ hdf_ne]
  have hP_above : ∀ j : ℕ, n - k < j → P.coeff j = 0 := by
    intro j hj
    rw [hP_coeff j]
    have hgt : G.natDegree < j + k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, mul_zero]
  have hP_deg : P.natDegree = n - k := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hP_above
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hP_top]; exact one_ne_zero)
  have hP_mon : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_top]
  have hP_pred : P.coeff (n - k - 1) = 0 := by
    rw [hP_coeff (n - k - 1)]
    have hidx : n - k - 1 + k = n - 1 := by omega
    rw [hidx, hcoef, mul_zero, mul_zero]
  exact ⟨hP_mon, hP_deg, hP_pred⟩

private noncomputable def sliceIm (P : ℂ[X]) (k : ℕ) (θ h x : ℝ) : ℝ :=
  (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
    P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im

private lemma continuous_sliceIm (P : ℂ[X]) (k : ℕ) :
    Continuous (fun t : (ℝ × ℝ) × ℝ => sliceIm P k t.1.1 t.1.2 t.2) := by
  have h1 : Continuous (fun t : (ℝ × ℝ) × ℝ =>
      Complex.exp ((k : ℂ) * (t.1.1 : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.comp continuous_fst))).mul continuous_const)
  have h2 : Continuous (fun t : (ℝ × ℝ) × ℝ =>
      Complex.exp ((t.1.1 : ℂ) * Complex.I) *
        ((t.2 : ℂ) + (t.1.2 : ℂ) * Complex.I)) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).mul
        continuous_const)).mul
      ((Complex.continuous_ofReal.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul
          continuous_const))
  exact Complex.continuous_im.comp (h1.mul (P.continuous_aeval.comp h2))

private lemma slice_zeros_finite_and_card {n k : ℕ} (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (θ h : ℝ)
    (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    ({x : ℝ | sliceIm P k θ h x = 0}).Finite ∧
    ({x : ℝ | sliceIm P k θ h x = 0}).ncard ≤ n - k := by
  let L : ℂ[X] := Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) *
    (Polynomial.X + Polynomial.C ((h : ℂ) * Complex.I))
  let q : ℂ[X] := Polynomial.C (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) * P.comp L
  have hL_deg : L.natDegree = 1 := by
    have h2 : (Polynomial.X + Polynomial.C ((h : ℂ) * Complex.I)).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    rw [Polynomial.natDegree_C_mul (Complex.exp_ne_zero _), h2]
  have hL_lc : L.leadingCoeff = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h1 : (Polynomial.X + Polynomial.C ((h : ℂ) * Complex.I)).Monic :=
      Polynomial.monic_X_add_C _
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, h1.leadingCoeff, mul_one]
  have hcomp_deg : (P.comp L).natDegree = n - k := by
    rw [Polynomial.natDegree_comp, hdeg, hL_deg, mul_one]
  have hcomp_lc : (P.comp L).leadingCoeff = (Complex.exp ((θ : ℂ) * Complex.I)) ^ (n - k) := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega), hmon.leadingCoeff, one_mul,
      hdeg, hL_lc]
  have hq_deg : q.natDegree = n - k := by
    rw [Polynomial.natDegree_C_mul (Complex.exp_ne_zero _), hcomp_deg]
  have hq_top : q.coeff (n - k) = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← hq_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      hcomp_lc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hkm : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n)
    push_cast
    linear_combination (θ : ℂ) * Complex.I * hkm
  have him_eval : ∀ x : ℝ, (imPoly q).eval x = sliceIm P k θ h x := by
    intro x
    rw [imPoly_eval]
    simp [sliceIm, q, L, Polynomial.eval_comp]
  have him_ne : imPoly q ≠ 0 := by
    intro h0
    have hc : (imPoly q).coeff (n - k) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [imPoly_coeff q (by rw [hq_deg]), hq_top, Complex.exp_ofReal_mul_I_im] at hc
    exact hsin hc
  have hsub : {x : ℝ | sliceIm P k θ h x = 0} ⊆ ((imPoly q).roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots him_ne,
      Polynomial.IsRoot.def]
    rw [him_eval]
    exact hx
  have hfin : ({x : ℝ | sliceIm P k θ h x = 0}).Finite :=
    ((imPoly q).roots.toFinset.finite_toSet).subset hsub
  refine ⟨hfin, ?_⟩
  calc
    ({x : ℝ | sliceIm P k θ h x = 0}).ncard
        ≤ ((imPoly q).roots.toFinset : Set ℝ).ncard :=
      Set.ncard_le_ncard hsub (imPoly q).roots.toFinset.finite_toSet
    _ = (imPoly q).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (imPoly q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (imPoly q).natDegree := Polynomial.card_roots' _
    _ ≤ q.natDegree := imPoly_natDegree_le q
    _ = n - k := hq_deg

private lemma ae_sin_nat_mul_ne_zero {n : ℕ} (hn : 0 < n) :
    ∀ᵐ θ : ℝ ∂volume, Real.sin ((n : ℝ) * θ) ≠ 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hset : {θ : ℝ | ¬ Real.sin ((n : ℝ) * θ) ≠ 0} =
      Set.range (fun j : ℤ => (j : ℝ) * π / (n : ℝ)) := by
    ext θ
    simp only [Set.mem_ofPred_eq, not_not, Real.sin_eq_zero_iff, Set.mem_range]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, by field_simp [hnR]; linarith⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by field_simp [hnR] at hj; linarith⟩
  rw [MeasureTheory.ae_iff, hset]
  exact (Set.countable_range _).measure_zero volume

private lemma isCompact_disk_zeros_tuple (P : ℂ[X]) (k : ℕ) (T : ℝ) (r M q : ℕ) :
    IsCompact {u : (ℝ × ℝ) × (Fin r → ℝ) |
      |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
      (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
      (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)} := by
  let B : Set ((ℝ × ℝ) × (Fin r → ℝ)) :=
    (Set.Icc (-(M : ℝ)) (M : ℝ) ×ˢ Set.Icc (-(M : ℝ)) (M : ℝ)) ×ˢ
      Set.pi Set.univ (fun _ : Fin r => Set.Icc (-T) T)
  have hB_compact : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hsub : {u : (ℝ × ℝ) × (Fin r → ℝ) |
      |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
      (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
      (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)} ⊆ B := by
    intro u hu
    exact ⟨⟨abs_le.1 hu.1, abs_le.1 hu.2.1⟩, fun i _ => abs_le.1 (hu.2.2.1 i)⟩
  have hf_cont := continuous_sliceIm P k
  have hc1 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | |u.1.1| ≤ (M : ℝ)} :=
    isClosed_le (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const
  have hc2 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | |u.1.2| ≤ (M : ℝ)} :=
    isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_fst)) continuous_const
  have hc3 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | ∀ i : Fin r, |u.2 i| ≤ T} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_abs.comp ((continuous_apply i).comp continuous_snd)) continuous_const
  have hc4 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) |
      ∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (((continuous_apply i).comp continuous_snd).add continuous_const)
      ((continuous_apply j).comp continuous_snd)
  have hc5 : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) |
      ∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    have hmap : Continuous (fun u : (ℝ × ℝ) × (Fin r → ℝ) => (u.1, u.2 i)) := by fun_prop
    have ha : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | sliceIm P k u.1.1 u.1.2 (u.2 i) = 0} :=
      isClosed_singleton.preimage (hf_cont.comp hmap)
    have hsq_cont : Continuous (fun u : (ℝ × ℝ) × (Fin r → ℝ) => (u.2 i) ^ 2 + u.1.2 ^ 2) := by
      fun_prop
    have hb : IsClosed {u : (ℝ × ℝ) × (Fin r → ℝ) | (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2} :=
      isClosed_Iic.preimage hsq_cont
    exact ha.inter hb
  exact hB_compact.of_isClosed_subset (hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))) hsub

private lemma measurable_disk_count {n k : ℕ} (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (T : ℝ) (hT : 0 ≤ T) :
    Measurable (fun p : ℝ × ℝ =>
      if Real.sin ((n : ℝ) * p.1) ≠ 0 then
        (({x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}).ncard : ℕ)
      else 0) := by
  let g : ℝ × ℝ → ℕ := fun p =>
    if Real.sin ((n : ℝ) * p.1) ≠ 0 then
      ({x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}).ncard
    else 0
  have hge : ∀ r : ℕ, MeasurableSet {p : ℝ × ℝ | r ≤ g p} := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [Nat.zero_le, Set.ofPred_true]; exact MeasurableSet.univ
    · let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | Real.sin ((n : ℝ) * p.1) ≠ 0}
      have hA_meas : MeasurableSet A :=
        (isClosed_eq (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
          continuous_const).isOpen_compl.measurableSet
      let K : ℕ → ℕ → Set ((ℝ × ℝ) × (Fin r → ℝ)) := fun M q =>
        {u | |u.1.1| ≤ (M : ℝ) ∧ |u.1.2| ≤ (M : ℝ) ∧ (∀ i : Fin r, |u.2 i| ≤ T) ∧
          (∀ i j : Fin r, i < j → u.2 i + 1 / ((q : ℝ) + 1) ≤ u.2 j) ∧
          (∀ i : Fin r, sliceIm P k u.1.1 u.1.2 (u.2 i) = 0 ∧ (u.2 i) ^ 2 + u.1.2 ^ 2 ≤ T ^ 2)}
      have heq : {p : ℝ × ℝ | r ≤ g p} = A ∩ ⋃ M : ℕ, ⋃ q : ℕ, Prod.fst '' K M q := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, A, g]
        constructor
        · intro hgp
          have hsin : Real.sin ((n : ℝ) * p.1) ≠ 0 := by
            intro h0
            rw [if_neg (not_not.2 h0)] at hgp
            omega
          rw [if_pos hsin] at hgp
          refine ⟨hsin, ?_⟩
          let S : Set ℝ := {x : ℝ | sliceIm P k p.1 p.2 x = 0 ∧ x ^ 2 + p.2 ^ 2 ≤ T ^ 2}
          have hSfin : S.Finite :=
            ((slice_zeros_finite_and_card hkn hmon hdeg p.1 p.2 hsin).1).subset
              (fun x hx => hx.1)
          have hcard : r ≤ hSfin.toFinset.card := by
            rwa [← Set.ncard_eq_toFinset_card S hSfin]
          let e := hSfin.toFinset.orderIsoOfFin rfl
          let x : Fin r → ℝ := fun i => (e ⟨i.1, lt_of_lt_of_le i.2 hcard⟩).1
          have hx_mono : StrictMono x := fun i j hij => e.strictMono (by exact hij)
          have hx_mem : ∀ i : Fin r, x i ∈ S := fun i =>
            (Set.Finite.mem_toFinset hSfin).1 (e ⟨i.1, lt_of_lt_of_le i.2 hcard⟩).2
          obtain ⟨M, hM⟩ := exists_nat_ge (max |p.1| |p.2|)
          have hgap : ∃ q : ℕ, ∀ i j : Fin r, i < j → x i + 1 / ((q : ℝ) + 1) ≤ x j := by
            by_cases hpair : ∃ i j : Fin r, i < j
            · let P_fin : Finset (Fin r × Fin r) :=
                Finset.univ.filter (fun ij => ij.1 < ij.2)
              have hne : P_fin.Nonempty := by
                rcases hpair with ⟨i, j, hij⟩
                exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩
              let δ : ℝ := P_fin.inf' hne (fun ij => x ij.2 - x ij.1)
              have hδ_pos : 0 < δ := by
                rw [Finset.lt_inf'_iff]
                intro ij hij
                have hlt : ij.1 < ij.2 := (Finset.mem_filter.1 hij).2
                linarith [hx_mono hlt]
              obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ_pos
              refine ⟨q, fun i j hij => ?_⟩
              have hle : δ ≤ x j - x i :=
                Finset.inf'_le (fun ij : Fin r × Fin r => x ij.2 - x ij.1)
                  (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩)
              linarith
            · refine ⟨0, fun i j hij => (hpair ⟨i, j, hij⟩).elim⟩
          rcases hgap with ⟨q, hq⟩
          refine ⟨M, q, (p, x), ?_, rfl⟩
          refine ⟨le_trans (le_max_left _ _) hM, le_trans (le_max_right _ _) hM, ?_, hq, hx_mem⟩
          intro i
          have hsq : (x i) ^ 2 ≤ T ^ 2 := by nlinarith [(hx_mem i).2]
          exact abs_le_of_sq_le_sq hsq hT
        · rintro ⟨hsin, M, q, ⟨p', x⟩, hu, rfl⟩
          dsimp only at hsin
          rw [if_pos hsin]
          let S : Set ℝ := {x : ℝ | sliceIm P k p'.1 p'.2 x = 0 ∧ x ^ 2 + p'.2 ^ 2 ≤ T ^ 2}
          have hSfin : S.Finite :=
            ((slice_zeros_finite_and_card hkn hmon hdeg p'.1 p'.2 hsin).1).subset
              (fun x hx => hx.1)
          have hinj : Function.Injective x := by
            intro i j hij
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hu.2.2.2.1 i j hlt
              have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
              linarith
            · have := hu.2.2.2.1 j i hgt
              have hpos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
              linarith
          have hsub : Set.range x ⊆ S := by
            rintro _ ⟨i, rfl⟩
            exact hu.2.2.2.2 i
          calc
            r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
            _ = (Set.range x).ncard := by
              rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
            _ ≤ S.ncard := Set.ncard_le_ncard hsub hSfin
      rw [heq]
      exact hA_meas.inter (MeasurableSet.iUnion fun M => MeasurableSet.iUnion fun q =>
        ((isCompact_disk_zeros_tuple P k T r M q).image continuous_fst).isClosed.measurableSet)
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun r _ => ?_
  have heq : g ⁻¹' {r} = {p : ℝ × ℝ | r ≤ g p} \ {p : ℝ × ℝ | r + 1 ≤ g p} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  rw [heq]
  exact (hge r).diff (hge (r + 1))

private lemma arctan_perturbation_deriv {u : ℝ → ℂ} {u' : ℂ} {x B : ℝ}
    (hu_deriv : HasDerivAt u u' x) (hu_re : 1 / 2 ≤ (u x).re) (hB : 0 ≤ B)
    (hu'_bound : ‖u'‖ ≤ B) :
    ∃ δ' : ℝ, HasDerivAt (fun t => Real.arctan ((u t).im / (u t).re)) δ' x ∧ |δ'| ≤ 2 * B := by
  have hre_pos : 0 < (u x).re := by linarith
  have hu_norm : 1 / 2 ≤ ‖u x‖ := le_trans hu_re (Complex.re_le_norm (u x))
  have hun_pos : 0 < ‖u x‖ := by linarith
  have hu_re_deriv : HasDerivAt (fun t => (u t).re) u'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hu_deriv
  have hu_im_deriv : HasDerivAt (fun t => (u t).im) u'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hu_deriv
  have hdiv_deriv : HasDerivAt (fun t => (u t).im / (u t).re)
      ((u'.im * (u x).re - (u x).im * u'.re) / (u x).re ^ 2) x :=
    hu_im_deriv.div hu_re_deriv hre_pos.ne'
  have hδ_deriv : HasDerivAt (fun t => Real.arctan ((u t).im / (u t).re))
      (1 / (1 + ((u x).im / (u x).re) ^ 2) *
        ((u'.im * (u x).re - (u x).im * u'.re) / (u x).re ^ 2)) x :=
    (Real.hasDerivAt_arctan _).comp x hdiv_deriv
  let δ' : ℝ := (u'.im * (u x).re - (u x).im * u'.re) / ((u x).re ^ 2 + (u x).im ^ 2)
  have hδ_deriv' : HasDerivAt (fun t => Real.arctan ((u t).im / (u t).re)) δ' x := by
    convert hδ_deriv using 1
    have hden : (u x).re ^ 2 + (u x).im ^ 2 ≠ 0 := by positivity
    simp only [δ']
    field_simp [hre_pos.ne', hden]
  have hδ'_bound : |δ'| ≤ 2 * B := by
    have hsq_norm : (u x).re ^ 2 + (u x).im ^ 2 = ‖u x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hnum : |u'.im * (u x).re - (u x).im * u'.re| ≤ ‖u'‖ * ‖u x‖ := by
      have him_eq : u'.im * (u x).re - (u x).im * u'.re = (u' * starRingEnd ℂ (u x)).im := by
        simp [Complex.mul_im]; ring
      rw [him_eq]
      calc
        |(u' * starRingEnd ℂ (u x)).im| ≤ ‖u' * starRingEnd ℂ (u x)‖ := Complex.abs_im_le_norm _
        _ = ‖u'‖ * ‖u x‖ := by rw [norm_mul, Complex.norm_conj]
    calc
      |δ'| = |u'.im * (u x).re - (u x).im * u'.re| / ‖u x‖ ^ 2 := by
        simp only [δ', abs_div, hsq_norm, abs_of_pos (sq_pos_of_pos hun_pos)]
      _ ≤ (‖u'‖ * ‖u x‖) / ‖u x‖ ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = ‖u'‖ / ‖u x‖ := by field_simp [hun_pos.ne']
      _ ≤ B / (1 / 2) := div_le_div₀ hB hu'_bound (by positivity) hu_norm
      _ = 2 * B := by ring
  exact ⟨δ', hδ_deriv', hδ'_bound⟩

private lemma injOn_of_phase_deriv_bound {Φ : ℝ → ℝ} {x₀ mR A T h : ℝ}
    (hm : 0 < mR) (hA : 0 < A) (hT : 0 < T) (hh_lo : 2 * A / T < |h|)
    (hgt : ∀ x : ℝ, x₀ < x → T < Real.sqrt (x ^ 2 + h ^ 2))
    (hderiv : ∀ x : ℝ, x₀ < x →
      ∃ d : ℝ, HasDerivAt Φ d x ∧
        |d - (-mR * h / (x ^ 2 + h ^ 2))| ≤ 2 * mR * A / (Real.sqrt (x ^ 2 + h ^ 2)) ^ 3) :
    Set.InjOn Φ (Set.Ioi x₀) := by
  have hdom : ∀ x ∈ Set.Ioi x₀,
      2 * mR * A / (Real.sqrt (x ^ 2 + h ^ 2)) ^ 3 < mR * |h| / (x ^ 2 + h ^ 2) := by
    intro x hx
    have hrT : T < Real.sqrt (x ^ 2 + h ^ 2) := hgt x hx
    have hr_pos : 0 < Real.sqrt (x ^ 2 + h ^ 2) := lt_trans hT hrT
    have hr_sq : (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2 = x ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : 2 * mR * A / (Real.sqrt (x ^ 2 + h ^ 2)) ^ 3 <
        2 * mR * A / (T * (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2) := by
      apply div_lt_div_of_pos_left (by positivity) (by positivity)
      calc
        T * (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2 <
            Real.sqrt (x ^ 2 + h ^ 2) * (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2 :=
          mul_lt_mul_of_pos_right hrT (by positivity)
        _ = (Real.sqrt (x ^ 2 + h ^ 2)) ^ 3 := by ring
    have h2 : 2 * mR * A / (T * (Real.sqrt (x ^ 2 + h ^ 2)) ^ 2) < mR * |h| / (x ^ 2 + h ^ 2) := by
      rw [hr_sq]
      have hmul : 2 * mR * A / T < mR * |h| := by
        have h' := mul_lt_mul_of_pos_left hh_lo hm
        have heq : 2 * mR * A / T = mR * (2 * A / T) := by ring
        linarith
      calc
        2 * mR * A / (T * (x ^ 2 + h ^ 2)) = (2 * mR * A / T) / (x ^ 2 + h ^ 2) := by rw [div_div]
        _ < mR * |h| / (x ^ 2 + h ^ 2) :=
          div_lt_div_of_pos_right hmul (by nlinarith [sq_pos_of_pos hr_pos])
    exact lt_trans h1 h2
  have hcont : ContinuousOn Φ (Set.Ioi x₀) := fun x hx =>
    let ⟨_, hd, _⟩ := hderiv x hx
    hd.continuousAt.continuousWithinAt
  have hne : h ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hh_lo
    have : (0 : ℝ) < 2 * A / T := by positivity
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hmono : StrictMonoOn Φ (Set.Ioi x₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi x₀) hcont
      intro x hx
      rw [interior_Ioi] at hx
      obtain ⟨d, hd, hbd⟩ := hderiv x hx
      rw [hd.deriv]
      have hdomx := hdom x hx
      rw [abs_of_neg hneg] at hdomx
      have hlo := (abs_le.1 hbd).1
      have heq : mR * -h / (x ^ 2 + h ^ 2) = -mR * h / (x ^ 2 + h ^ 2) := by ring
      linarith
    exact hmono.injOn
  · have hanti : StrictAntiOn Φ (Set.Ioi x₀) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioi x₀) hcont
      intro x hx
      rw [interior_Ioi] at hx
      obtain ⟨d, hd, hbd⟩ := hderiv x hx
      rw [hd.deriv]
      have hdomx := hdom x hx
      rw [abs_of_pos hpos] at hdomx
      have hhi := (abs_le.1 hbd).2
      have heq : -mR * h / (x ^ 2 + h ^ 2) = -(mR * h / (x ^ 2 + h ^ 2)) := by ring
      linarith
    exact hanti.injOn

private lemma right_ray_u_deriv (P : ℂ[X]) (m : ℕ) (θ h x : ℝ)
    (hz1 : 1 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖) :
    let z : ℝ → ℂ := fun t => Complex.exp ((θ : ℂ) * Complex.I) * ((t : ℂ) + (h : ℂ) * Complex.I)
    let A : ℝ := (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) + 1
    ∃ u' : ℂ,
      HasDerivAt (fun t : ℝ => (1 : ℂ) + ∑ j ∈ Finset.range (m - 1), P.coeff j * (z t)⁻¹ ^ (m - j)) u' x ∧
      ‖u'‖ ≤ (m : ℝ) * A / ‖z x‖ ^ 3 := by
  intro z A
  have hzne : z x ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hz_deriv : HasDerivAt z (Complex.exp ((θ : ℂ) * Complex.I)) x := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + (h : ℂ) * Complex.I) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
    simpa using h1.const_mul (Complex.exp ((θ : ℂ) * Complex.I))
  have hz_inv_deriv : HasDerivAt (fun t : ℝ => (z t)⁻¹)
      (-(Complex.exp ((θ : ℂ) * Complex.I)) / (z x) ^ 2) x :=
    hz_deriv.inv hzne
  let u' : ℂ := ∑ j ∈ Finset.range (m - 1),
    P.coeff j * (((m - j : ℕ) : ℂ) * (z x)⁻¹ ^ (m - j - 1) *
      (-(Complex.exp ((θ : ℂ) * Complex.I)) / (z x) ^ 2))
  have hE_deriv : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (m - 1), P.coeff j * (z t)⁻¹ ^ (m - j)) u' x :=
    HasDerivAt.fun_sum (u := Finset.range (m - 1))
      (fun j _ => (hz_inv_deriv.pow (m - j)).const_mul (P.coeff j))
  refine ⟨u', hE_deriv.const_add (1 : ℂ), ?_⟩
  have h1 : ‖u'‖ ≤ ∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖ * ((m : ℝ) / ‖z x‖ ^ 3) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj_lt : j < m - 1 := Finset.mem_range.1 hj
    have hle_m : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m j
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_exp_ofReal_mul_I,
      norm_pow, norm_pow, norm_inv, Complex.norm_natCast]
    have hpow_ge3 : ‖z x‖ ^ 3 ≤ ‖z x‖ ^ (m - j - 1) * ‖z x‖ ^ 2 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hz1 (by omega)
    have hinv_le : ‖z x‖⁻¹ ^ (m - j - 1) * (1 / ‖z x‖ ^ 2) ≤ 1 / ‖z x‖ ^ 3 := by
      rw [inv_pow, one_div, one_div, ← mul_inv]
      exact inv_anti₀ (by positivity) hpow_ge3
    calc
      ‖P.coeff j‖ * (((m - j : ℕ) : ℝ) * ‖z x‖⁻¹ ^ (m - j - 1) * (1 / ‖z x‖ ^ 2))
          = ‖P.coeff j‖ * (((m - j : ℕ) : ℝ) * (‖z x‖⁻¹ ^ (m - j - 1) * (1 / ‖z x‖ ^ 2))) := by ring
      _ ≤ ‖P.coeff j‖ * ((m : ℝ) * (1 / ‖z x‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hle_m hinv_le (by positivity) (Nat.cast_nonneg m)) (norm_nonneg _)
      _ = ‖P.coeff j‖ * ((m : ℝ) / ‖z x‖ ^ 3) := by ring
  rw [← Finset.sum_mul] at h1
  calc
    ‖u'‖ ≤ (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) * ((m : ℝ) / ‖z x‖ ^ 3) := h1
    _ ≤ A * ((m : ℝ) / ‖z x‖ ^ 3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (m : ℝ) * A / ‖z x‖ ^ 3 := by ring

private lemma right_ray_zeros_le {n k : ℕ} (_hk : 1 ≤ k) (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (hpred : P.coeff (n - k - 1) = 0)
    {T : ℝ} (hT1 : 1 ≤ T)
    (hAT : (∑ j ∈ Finset.range (n - k - 1), ‖P.coeff j‖) + 1 ≤ T ^ 2 / 2)
    {θ h : ℝ}
    (hh_lo : 2 * ((∑ j ∈ Finset.range (n - k - 1), ‖P.coeff j‖) + 1) / T < |h|)
    (hh_hi : |h| < T) :
    let m := n - k
    let A := (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) + 1
    let uP := min 0 ((m : ℝ) * Real.arcsin (h / T)) - 2 * A / T ^ 2
    let vP := max 0 ((m : ℝ) * Real.arcsin (h / T)) + 2 * A / T ^ 2
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ Real.sqrt (T ^ 2 - h ^ 2) < x}).ncard ≤
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP)}).ncard := by
  intro m A uP vP
  have hT_pos : 0 < T := by linarith
  have hm_ge2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ ∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hA_pos : 0 < A := by linarith
  have hsubT : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh_hi]
  let x₀ : ℝ := Real.sqrt (T ^ 2 - h ^ 2)
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.2 hsubT
  let z : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
  let E : ℝ → ℂ := fun x => ∑ j ∈ Finset.range (m - 1), P.coeff j * (z x)⁻¹ ^ (m - j)
  let u : ℝ → ℂ := fun x => 1 + E x
  let Φ : ℝ → ℝ := fun x =>
    (n : ℝ) * θ + (m : ℝ) * Real.arctan (h / x) + Real.arctan ((u x).im / (u x).re)
  have hz_norm : ∀ x : ℝ, ‖z x‖ = Real.sqrt (x ^ 2 + h ^ 2) := by
    intro x
    simp only [z, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring_nf
  have hz_gt_T : ∀ x : ℝ, x₀ < x → T < ‖z x‖ := by
    intro x hx
    rw [hz_norm]
    have h1 : T ^ 2 - h ^ 2 < x ^ 2 := by
      have : x₀ ^ 2 < x ^ 2 := by nlinarith
      rwa [Real.sq_sqrt hsubT.le] at this
    rw [← Real.sqrt_sq hT_pos.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hz_ne : ∀ x : ℝ, x₀ < x → z x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 (by linarith [hz_gt_T x hx])
  have hP_decomp : ∀ w : ℂ, P.eval w = w ^ m + ∑ j ∈ Finset.range (m - 1), P.coeff j * w ^ j := by
    intro w
    rw [Polynomial.eval_eq_sum_range, hdeg]
    have hm1 : n - k = (m - 1) + 1 := by omega
    rw [Finset.sum_range_succ]
    conv_lhs => rw [hm1, Finset.sum_range_succ]
    have hPm : P.coeff (m - 1 + 1) = 1 := by rw [← hm1, ← hdeg]; exact hmon.leadingCoeff
    rw [hPm, one_mul, ← hm1]
    have hpred' : P.coeff (m - 1) = 0 := hpred
    rw [hpred', zero_mul, add_zero, add_comm]
  have hP_factor : ∀ x : ℝ, x₀ < x → P.eval (z x) = (z x) ^ m * u x := by
    intro x hx
    have hzne := hz_ne x hx
    rw [hP_decomp (z x), mul_add, mul_one]
    congr 1
    simp only [E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < m := by
      have := Finset.mem_range.1 hj; omega
    have hpow : (z x) ^ m * (z x)⁻¹ ^ (m - j) = (z x) ^ j := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hzne), ← pow_add,
        Nat.add_sub_of_le hj_lt.le]
    calc
      P.coeff j * (z x) ^ j = P.coeff j * ((z x) ^ m * (z x)⁻¹ ^ (m - j)) := by rw [hpow]
      _ = (z x) ^ m * (P.coeff j * (z x)⁻¹ ^ (m - j)) := by ring
  have hE_bound : ∀ x : ℝ, x₀ < x → ‖E x‖ ≤ A / ‖z x‖ ^ 2 := by
    intro x hx
    have hz1 : 1 ≤ ‖z x‖ := by linarith [hz_gt_T x hx]
    have h1 : ‖E x‖ ≤ ∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖ * (‖z x‖ ^ 2)⁻¹ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul, norm_pow, norm_inv]
      have hge2 : 2 ≤ m - j := by
        have := Finset.mem_range.1 hj; omega
      have hpow_le : ‖z x‖ ^ 2 ≤ ‖z x‖ ^ (m - j) := pow_le_pow_right₀ hz1 hge2
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow_le) (norm_nonneg _)
    rw [← Finset.sum_mul] at h1
    calc
      ‖E x‖ ≤ (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) * (‖z x‖ ^ 2)⁻¹ := h1
      _ ≤ A * (‖z x‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = A / ‖z x‖ ^ 2 := by rw [div_eq_mul_inv]
  have hE_half : ∀ x : ℝ, x₀ < x → ‖E x‖ ≤ 1 / 2 := by
    intro x hx
    have hzT := hz_gt_T x hx
    have hsq : T ^ 2 ≤ ‖z x‖ ^ 2 := by nlinarith
    calc
      ‖E x‖ ≤ A / ‖z x‖ ^ 2 := hE_bound x hx
      _ ≤ A / T ^ 2 := div_le_div_of_nonneg_left hA_pos.le (by positivity) hsq
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hu_re : ∀ x : ℝ, x₀ < x → 1 / 2 ≤ (u x).re := by
    intro x hx
    have h1 : |(E x).re| ≤ ‖E x‖ := Complex.abs_re_le_norm (E x)
    have h2 : -(1 / 2 : ℝ) ≤ (E x).re := by linarith [(abs_le.1 h1).1, hE_half x hx]
    simp only [u, Complex.add_re, Complex.one_re]
    linarith
  have hu_norm : ∀ x : ℝ, x₀ < x → 1 / 2 ≤ ‖u x‖ := fun x hx =>
    le_trans (hu_re x hx) (Complex.re_le_norm (u x))
  have hδ_bound : ∀ x : ℝ, x₀ < x → |Real.arctan ((u x).im / (u x).re)| ≤ 2 * A / T ^ 2 := by
    intro x hx
    have hre : 1 / 2 ≤ (u x).re := hu_re x hx
    have hre_pos : 0 < (u x).re := by linarith
    have him : |(u x).im| ≤ ‖E x‖ := by
      simp only [u, Complex.add_im, Complex.one_im, zero_add]
      exact Complex.abs_im_le_norm (E x)
    have hzT := hz_gt_T x hx
    have hsq : T ^ 2 ≤ ‖z x‖ ^ 2 := by nlinarith
    calc
      |Real.arctan ((u x).im / (u x).re)| ≤ |(u x).im / (u x).re| := abs_arctan_le_abs _
      _ = |(u x).im| / (u x).re := by rw [abs_div, abs_of_pos hre_pos]
      _ ≤ ‖E x‖ / (1 / 2) := div_le_div₀ (norm_nonneg _) him (by positivity) hre
      _ = 2 * ‖E x‖ := by ring
      _ ≤ 2 * (A / ‖z x‖ ^ 2) := by linarith [hE_bound x hx]
      _ ≤ 2 * (A / T ^ 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hA_pos.le (by positivity) hsq) (by norm_num)
      _ = 2 * A / T ^ 2 := by ring
  have hΦ_range : ∀ x : ℝ, x₀ < x → Φ x ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    have hδ := abs_le.1 (hδ_bound x hx)
    have harcsin : Real.arctan (h / x₀) = Real.arcsin (h / T) := arctan_div_sqrt_eq_arcsin hT_pos hh_hi
    have h_ne : h ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hh_lo
      have : (0 : ℝ) < 2 * A / T := by positivity
      linarith
    rcases lt_or_gt_of_ne h_ne with hneg | hpos
    · have hdiv_lt : h / x₀ < h / x := by
        rw [div_lt_div_iff₀ hx₀_pos hx_pos]
        nlinarith
      have hdiv_neg : h / x < 0 := div_neg_of_neg_of_pos hneg hx_pos
      have hat_lo : Real.arcsin (h / T) < Real.arctan (h / x) := by
        rw [← harcsin]; exact Real.arctan_strictMono hdiv_lt
      have hat_hi : Real.arctan (h / x) < 0 := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono hdiv_neg
      have hmin : min 0 ((m : ℝ) * Real.arcsin (h / T)) = (m : ℝ) * Real.arcsin (h / T) :=
        min_eq_right (by nlinarith)
      have hmax : max 0 ((m : ℝ) * Real.arcsin (h / T)) = 0 :=
        max_eq_left (by nlinarith)
      simp only [Set.mem_Ioo, Φ, uP, vP, hmin, hmax]
      constructor <;> nlinarith
    · have hdiv_lt : h / x < h / x₀ := by
        rw [div_lt_div_iff₀ hx_pos hx₀_pos]
        nlinarith
      have hdiv_pos : 0 < h / x := div_pos hpos hx_pos
      have hat_lo : 0 < Real.arctan (h / x) := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono hdiv_pos
      have hat_hi : Real.arctan (h / x) < Real.arcsin (h / T) := by
        rw [← harcsin]; exact Real.arctan_strictMono hdiv_lt
      have hmin : min 0 ((m : ℝ) * Real.arcsin (h / T)) = 0 :=
        min_eq_left (by nlinarith)
      have hmax : max 0 ((m : ℝ) * Real.arcsin (h / T)) = (m : ℝ) * Real.arcsin (h / T) :=
        max_eq_right (by nlinarith)
      simp only [Set.mem_Ioo, Φ, uP, vP, hmin, hmax]
      constructor <;> nlinarith
  have hΦ_zero : ∀ x : ℝ, x₀ < x → sliceIm P k θ h x = 0 → ∃ j : ℤ, (j : ℝ) * π = Φ x := by
    intro x hx hzero
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    let r₁ : ℝ := ‖(x : ℂ) + (h : ℂ) * Complex.I‖
    let r₂ : ℝ := ‖u x‖
    have hw1 : (x : ℂ) + (h : ℂ) * Complex.I =
        (r₁ : ℂ) * Complex.exp ((Real.arctan (h / x) : ℂ) * Complex.I) := by
      have hre : 0 < ((x : ℂ) + (h : ℂ) * Complex.I).re := by simp [hx_pos]
      simpa [r₁] using complex_eq_norm_mul_exp_arctan hre
    have hw2 : u x = (r₂ : ℂ) *
        Complex.exp ((Real.arctan ((u x).im / (u x).re) : ℂ) * Complex.I) :=
      complex_eq_norm_mul_exp_arctan (by linarith [hu_re x hx])
    have hz_eq : z x = (r₁ : ℂ) *
        Complex.exp ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I) := by
      calc
        z x = Complex.exp ((θ : ℂ) * Complex.I) *
            ((r₁ : ℂ) * Complex.exp ((Real.arctan (h / x) : ℂ) * Complex.I)) := by
          simp only [z]; rw [hw1]
        _ = (r₁ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) *
            Complex.exp ((Real.arctan (h / x) : ℂ) * Complex.I)) := by ring
        _ = (r₁ : ℂ) * Complex.exp ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hexp_all : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
        Complex.exp ((m : ℂ) * ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((Real.arctan ((u x).im / (u x).re) : ℂ) * Complex.I) =
        Complex.exp ((Φ x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hkm : (k : ℂ) + (m : ℂ) = (n : ℂ) := by
        exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n)
      simp only [Φ]
      push_cast
      linear_combination (θ : ℂ) * Complex.I * hkm
    have hW : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x) =
        (((r₁ ^ m * r₂ : ℝ) : ℂ)) * Complex.exp ((Φ x : ℂ) * Complex.I) := by
      calc
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x)
            = Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (((r₁ : ℂ) * Complex.exp ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I)) ^ m *
                  ((r₂ : ℂ) * Complex.exp ((Real.arctan ((u x).im / (u x).re) : ℂ) * Complex.I))) := by
              rw [hP_factor x hx, hz_eq]
              conv_lhs => rw [hw2]
        _ = (((r₁ ^ m * r₂ : ℝ) : ℂ)) *
              (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp ((m : ℂ) * ((((θ : ℝ) + Real.arctan (h / x) : ℝ) : ℂ) * Complex.I)) *
                Complex.exp ((Real.arctan ((u x).im / (u x).re) : ℂ) * Complex.I)) := by
              rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring
        _ = (((r₁ ^ m * r₂ : ℝ) : ℂ)) * Complex.exp ((Φ x : ℂ) * Complex.I) := by rw [hexp_all]
    have hzero' : (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * P.eval (z x)).im = 0 := hzero
    rw [hW, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hzero'
    have hcoeff_pos : 0 < r₁ ^ m * r₂ := by
      have h1 : 0 < r₁ := by
        have : 0 < ((x : ℂ) + (h : ℂ) * Complex.I).re := by simp [hx_pos]
        exact lt_of_lt_of_le this (Complex.re_le_norm _)
      have h2 : 0 < r₂ := by linarith [hu_norm x hx]
      positivity
    have hsin0 : Real.sin (Φ x) = 0 := (mul_eq_zero.1 hzero').resolve_left hcoeff_pos.ne'
    exact Real.sin_eq_zero_iff.1 hsin0
  -- Derivative of Φ and strict monotonicity on Ioi x₀
  have hΦ_deriv : ∀ x : ℝ, x₀ < x →
      ∃ d : ℝ, HasDerivAt Φ d x ∧
        |d - (-(m : ℝ) * h / (x ^ 2 + h ^ 2))| ≤ 2 * (m : ℝ) * A / ‖z x‖ ^ 3 := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hx₀_pos hx
    obtain ⟨u', hu_deriv, hu'_bound⟩ :=
      right_ray_u_deriv P m θ h x (by linarith [hz_gt_T x hx])
    obtain ⟨δ', hδ_deriv', hδ'_bound⟩ :=
      arctan_perturbation_deriv hu_deriv (hu_re x hx) (by positivity) hu'_bound
    have hat_deriv : HasDerivAt (fun t : ℝ => (m : ℝ) * Real.arctan (h / t))
        (-(m : ℝ) * h / (x ^ 2 + h ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => h / t) ((0 * x - h * 1) / x ^ 2) x :=
        (hasDerivAt_const x h).fun_div (hasDerivAt_id x) hx_pos.ne'
      have h2 := ((Real.hasDerivAt_arctan (h / x)).comp x h1).const_mul (m : ℝ)
      refine h2.congr_deriv ?_
      have hden : x ^ 2 + h ^ 2 ≠ 0 := by positivity
      field_simp [hx_pos.ne', hden]
      ring
    refine ⟨-(m : ℝ) * h / (x ^ 2 + h ^ 2) + δ', ?_, ?_⟩
    · exact (((hasDerivAt_const x ((n : ℝ) * θ)).fun_add hat_deriv).fun_add hδ_deriv').congr_deriv
        (by ring)
    · have hsub_eq : (-(m : ℝ) * h / (x ^ 2 + h ^ 2) + δ') - (-(m : ℝ) * h / (x ^ 2 + h ^ 2)) = δ' := by
        ring
      rw [hsub_eq]
      have hr : 2 * ((m : ℝ) * A / ‖z x‖ ^ 3) = 2 * (m : ℝ) * A / ‖z x‖ ^ 3 := by ring
      linarith [hδ'_bound]
  have hΦ_inj : Set.InjOn Φ (Set.Ioi x₀) :=
    injOn_of_phase_deriv_bound hm_pos hA_pos hT_pos hh_lo
      (fun x hx => by rw [← hz_norm]; exact hz_gt_T x hx)
      (fun x hx => by
        obtain ⟨d, hd, hbd⟩ := hΦ_deriv x hx
        rw [hz_norm] at hbd
        exact ⟨d, hd, hbd⟩)
  let R : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x₀ < x}
  let J : Set ℤ := {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP) ((n : ℝ) * θ + vP)}
  have hJfin : J.Finite := int_mul_pi_mem_Ioo_finite _ _
  let φ : ℝ → ℤ := fun x => Int.floor (Φ x / π)
  have hφ_maps : Set.MapsTo φ R J := by
    intro x hx
    obtain ⟨j, hj⟩ := hΦ_zero x hx.2 hx.1
    have hdiv : Φ x / π = (j : ℝ) := by
      rw [← hj, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hφx : φ x = j := by simp [φ, hdiv]
    rw [Set.mem_ofPred_eq, hφx, hj]
    exact hΦ_range x hx.2
  have hφ_inj : Set.InjOn φ R := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨j₁, hj₁⟩ := hΦ_zero x₁ hx₁.2 hx₁.1
    obtain ⟨j₂, hj₂⟩ := hΦ_zero x₂ hx₂.2 hx₂.1
    have hφ₁ : φ x₁ = j₁ := by
      simp [φ, ← hj₁, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hφ₂ : φ x₂ = j₂ := by
      simp [φ, ← hj₂, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    have hjeq : j₁ = j₂ := by rw [← hφ₁, ← hφ₂, heq]
    exact hΦ_inj hx₁.2 hx₂.2 (by rw [← hj₁, ← hj₂, hjeq])
  exact Set.ncard_le_ncard_of_injOn φ hφ_maps hφ_inj hJfin

private lemma outer_zeros_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) {P : ℂ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = n - k) (hpred : P.coeff (n - k - 1) = 0)
    {T : ℝ} (hT1 : 1 ≤ T)
    (hAT : (∑ j ∈ Finset.range (n - k - 1), ‖P.coeff j‖) + 1 ≤ T ^ 2 / 2)
    {θ h : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0)
    (hh_lo : 2 * ((∑ j ∈ Finset.range (n - k - 1), ‖P.coeff j‖) + 1) / T < |h|)
    (hh_hi : |h| < T) :
    let m := n - k
    let A := (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) + 1
    let uP : ℝ → ℝ := fun y => min 0 ((m : ℝ) * Real.arcsin (y / T)) - 2 * A / T ^ 2
    let vP : ℝ → ℝ := fun y => max 0 ((m : ℝ) * Real.arcsin (y / T)) + 2 * A / T ^ 2
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard ≤
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uP h) ((n : ℝ) * θ + vP h)}).ncard +
    ({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uP (-h)) ((n : ℝ) * (θ + π) + vP (-h))}).ncard := by
  intro m A uP vP
  have hsubT : 0 < T ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hh_hi]
  let x₀ : ℝ := Real.sqrt (T ^ 2 - h ^ 2)
  let R : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x₀ < x}
  let L : Set ℝ := {x : ℝ | sliceIm P k θ h x = 0 ∧ x < -x₀}
  let R' : Set ℝ := {y : ℝ | sliceIm P k (θ + π) (-h) y = 0 ∧ x₀ < y}
  have hsub : {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} ⊆ R ∪ L := by
    intro x ⟨hf, hgt⟩
    have hsq : x₀ ^ 2 < x ^ 2 := by
      rw [Real.sq_sqrt hsubT.le]; linarith
    rcases lt_or_gt_of_ne (show x ≠ 0 by intro h0; rw [h0] at hsq; nlinarith) with hneg | hpos
    · right
      exact ⟨hf, by nlinarith [Real.sqrt_nonneg (T ^ 2 - h ^ 2)]⟩
    · left
      exact ⟨hf, by nlinarith [Real.sqrt_nonneg (T ^ 2 - h ^ 2)]⟩
  have hL_eq : L = (fun y => -y) '' R' := by
    have hsym : ∀ y : ℝ, sliceIm P k θ h (-y) = 0 ↔ sliceIm P k (θ + π) (-h) y = 0 := by
      intro y
      have harg : Complex.exp (((θ + π : ℝ) : ℂ) * Complex.I) *
          ((y : ℂ) + ((-h : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      have hpre : Complex.exp ((k : ℂ) * ((θ + π : ℝ) : ℂ) * Complex.I) =
          (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        have h1 : (k : ℂ) * ((θ + π : ℝ) : ℂ) * Complex.I =
            (k : ℂ) * ((π : ℂ) * Complex.I) + (k : ℂ) * (θ : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
        push_cast; ring
      simp only [sliceIm]
      rw [harg, hpre]
      have hreassoc : ((((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) *
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I)) =
          ((((-1 : ℝ) ^ k : ℝ) : ℂ)) * (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
            P.eval (Complex.exp ((θ : ℂ) * Complex.I) * (((-y : ℝ) : ℂ) + (h : ℂ) * Complex.I))) := by
        ring
      rw [hreassoc, Complex.im_ofReal_mul, mul_eq_zero]
      have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      tauto
    ext x
    simp only [L, R', Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hf, hx⟩
      refine ⟨-x, ⟨(hsym (-x)).1 (by simpa using hf), by linarith⟩, by ring⟩
    · rintro ⟨y, ⟨hf, hy⟩, rfl⟩
      exact ⟨(hsym y).2 hf, by linarith⟩
  have hR_le := right_ray_zeros_le hk hkn hmon hdeg hpred hT1 hAT (θ := θ) (h := h) hh_lo hh_hi
  have hR'_le := right_ray_zeros_le hk hkn hmon hdeg hpred hT1 hAT
    (θ := θ + π) (h := -h) (by simpa using hh_lo) (by simpa using hh_hi)
  have hL_ncard : L.ncard = R'.ncard := by
    rw [hL_eq, Set.ncard_image_of_injective _ neg_injective]
  have hSfin := (slice_zeros_finite_and_card hkn hmon hdeg θ h hsin).1
  have hRL_fin : (R ∪ L).Finite :=
    (hSfin.subset (fun x hx => hx.1)).union (hSfin.subset (fun x hx => hx.1))
  calc
    ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard
        ≤ (R ∪ L).ncard := Set.ncard_le_ncard hsub hRL_fin
    _ ≤ R.ncard + L.ncard := Set.ncard_union_le R L
    _ = R.ncard + R'.ncard := by rw [hL_ncard]
    _ ≤ _ := add_le_add hR_le (by simpa [x₀, neg_sq] using hR'_le)

private noncomputable def uBound (m : ℕ) (A T y : ℝ) : ℝ :=
  min 0 ((m : ℝ) * Real.arcsin (y / T)) - 2 * A / T ^ 2

private noncomputable def vBound (m : ℕ) (A T y : ℝ) : ℝ :=
  max 0 ((m : ℝ) * Real.arcsin (y / T)) + 2 * A / T ^ 2

private noncomputable def latPlus (n m : ℕ) (A T θ h : ℝ) : ℝ≥0∞ :=
  (({j : ℤ | (j : ℝ) * π ∈
    Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ≥0∞)

private noncomputable def latMinus (n m : ℕ) (A T θ h : ℝ) : ℝ≥0∞ :=
  (({j : ℤ | (j : ℝ) * π ∈
    Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ≥0∞)

private lemma continuous_uBound (m : ℕ) (A T : ℝ) : Continuous (uBound m A T) :=
  (continuous_const.min (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const T)))).sub
    continuous_const

private lemma continuous_vBound (m : ℕ) (A T : ℝ) : Continuous (vBound m A T) :=
  (continuous_const.max (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const T)))).add
    continuous_const

private lemma measurable_latPlus (n m : ℕ) (A T : ℝ) :
    Measurable (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) :=
  measurable_lattice_count (continuous_uBound m A T) (continuous_vBound m A T)

private lemma measurable_latMinus (n m : ℕ) (A T : ℝ) :
    Measurable (fun p : ℝ × ℝ => latMinus n m A T p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => latMinus n m A T p.1 p.2) =
      (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun p : ℝ × ℝ => (p.1 + π, -p.2)) := rfl
  rw [heq]
  have hmap : Measurable (fun p : ℝ × ℝ => (p.1 + π, -p.2)) := by fun_prop
  exact (measurable_latPlus n m A T).comp hmap

private lemma lattice_double_lintegral_le {n m : ℕ} (hn_pos : 0 < n) (hm_pos : 0 < m)
    {A T H₀ : ℝ} (hA_pos : 0 < A) (hT_pos : 0 < T) (hH₀_pos : 0 < H₀) (hH₀_lt : H₀ < T) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in (Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T),
      (latPlus n m A T θ h + latMinus n m A T θ h) ≤
      ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hMp_meas := measurable_latPlus n m A T
  have hMm_meas := measurable_latMinus n m A T
  let D : Set ℝ := Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T
  have hD_meas : MeasurableSet D := measurableSet_Ioo.union measurableSet_Ioo
  have hD_sub : D ⊆ Set.Ioo (-T) T := by
    intro h hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩
  rw [MeasureTheory.lintegral_lintegral_swap (hMp_meas.add hMm_meas).aemeasurable]
  have hinner : ∀ h ∈ D,
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, (latPlus n m A T θ h + latMinus n m A T θ h) =
      ENNReal.ofReal (2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2) := by
    intro h hh
    have hh_hi : |h| < T := abs_lt.2 (hD_sub hh)
    have huv : ∀ y : ℝ, |y| < T →
        vBound m A T y - uBound m A T y = (m : ℝ) * Real.arcsin (|y| / T) + 4 * A / T ^ 2 := by
      intro y hy
      rcases le_total 0 y with hy0 | hy0
      · have harc : 0 ≤ Real.arcsin (y / T) := Real.arcsin_nonneg.2 (div_nonneg hy0 hT_pos.le)
        have hmin : min 0 ((m : ℝ) * Real.arcsin (y / T)) = 0 := min_eq_left (by positivity)
        have hmax : max 0 ((m : ℝ) * Real.arcsin (y / T)) = (m : ℝ) * Real.arcsin (y / T) :=
          max_eq_right (by positivity)
        simp only [uBound, vBound, hmin, hmax, abs_of_nonneg hy0]
        ring
      · have harc : Real.arcsin (y / T) ≤ 0 := Real.arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg hy0 hT_pos.le)
        have hmin : min 0 ((m : ℝ) * Real.arcsin (y / T)) = (m : ℝ) * Real.arcsin (y / T) :=
          min_eq_right (by nlinarith)
        have hmax : max 0 ((m : ℝ) * Real.arcsin (y / T)) = 0 := max_eq_left (by nlinarith)
        simp only [uBound, vBound, hmin, hmax, abs_of_nonpos hy0, neg_div, Real.arcsin_neg]
        ring
    have hMp_i : ∫⁻ θ in Set.Ioo (0 : ℝ) π, latPlus n m A T θ h =
        ENNReal.ofReal ((m : ℝ) * Real.arcsin (|h| / T) + 4 * A / T ^ 2) := by
      have hle : uBound m A T h ≤ vBound m A T h := by
        have h1 := huv h hh_hi
        have h2 : 0 ≤ Real.arcsin (|h| / T) := Real.arcsin_nonneg.2 (by positivity)
        have h3 : 0 ≤ (m : ℝ) * Real.arcsin (|h| / T) + 4 * A / T ^ 2 := by positivity
        linarith
      simp only [latPlus]
      rw [lintegral_int_mul_pi_mem_Ioo hn_pos hle, huv h hh_hi]
    have hMm_i : ∫⁻ θ in Set.Ioo (0 : ℝ) π, latMinus n m A T θ h =
        ENNReal.ofReal ((m : ℝ) * Real.arcsin (|h| / T) + 4 * A / T ^ 2) := by
      have hset : ∀ θ : ℝ,
          {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h))
            ((n : ℝ) * (θ + π) + vBound m A T (-h))} =
          {j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + ((n : ℝ) * π + uBound m A T (-h)))
            ((n : ℝ) * θ + ((n : ℝ) * π + vBound m A T (-h)))} := by
        intro θ; ext j
        simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have heq : (fun θ => latMinus n m A T θ h) = fun θ =>
          (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + ((n : ℝ) * π + uBound m A T (-h)))
            ((n : ℝ) * θ + ((n : ℝ) * π + vBound m A T (-h)))}).ncard : ℝ≥0∞) := by
        ext θ; simp only [latMinus, hset θ]
      have hle : (n : ℝ) * π + uBound m A T (-h) ≤ (n : ℝ) * π + vBound m A T (-h) := by
        have h1 := huv (-h) (by simpa using hh_hi)
        have h2 : 0 ≤ Real.arcsin (|-h| / T) := Real.arcsin_nonneg.2 (by positivity)
        have h3 : 0 ≤ (m : ℝ) * Real.arcsin (|-h| / T) + 4 * A / T ^ 2 := by positivity
        linarith
      rw [heq, lintegral_int_mul_pi_mem_Ioo hn_pos hle]
      have hdiff : ((n : ℝ) * π + vBound m A T (-h)) - ((n : ℝ) * π + uBound m A T (-h)) =
          (m : ℝ) * Real.arcsin (|h| / T) + 4 * A / T ^ 2 := by
        have := huv (-h) (by simpa using hh_hi)
        rw [abs_neg] at this
        linarith
      rw [hdiff]
    have hMp_h : Measurable (fun θ : ℝ => latPlus n m A T θ h) := by
      have hcomp : (fun θ : ℝ => latPlus n m A T θ h) =
          (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun θ : ℝ => (θ, h)) := rfl
      rw [hcomp]
      exact hMp_meas.comp (measurable_id.prodMk measurable_const)
    rw [MeasureTheory.lintegral_add_left hMp_h]
    rw [hMp_i, hMm_i, ← ENNReal.ofReal_add
      (by have := Real.arcsin_nonneg.2 (show 0 ≤ |h| / T by positivity); positivity)
      (by have := Real.arcsin_nonneg.2 (show 0 ≤ |h| / T by positivity); positivity)]
    congr 1; ring
  rw [MeasureTheory.setLIntegral_congr_fun hD_meas hinner]
  calc
    ∫⁻ h in D, ENNReal.ofReal (2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2)
        ≤ ∫⁻ h in Set.Ioo (-T) T,
          ENNReal.ofReal (2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2) :=
      MeasureTheory.lintegral_mono_set hD_sub
    _ = ENNReal.ofReal (∫ h in Set.Ioo (-T) T,
          (2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2)) := by
      symm
      apply MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      · have hcont : Continuous (fun h : ℝ => 2 * (m : ℝ) * Real.arcsin (|h| / T) + 8 * A / T ^ 2) :=
          (continuous_const.mul (Real.continuous_arcsin.comp (continuous_abs.div_const T))).add
            continuous_const
        exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      · filter_upwards with h
        have : 0 ≤ Real.arcsin (|h| / T) := Real.arcsin_nonneg.2 (by positivity)
        positivity
    _ = ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
      congr 1
      have hint1 : IntegrableOn (fun h : ℝ => 2 * (m : ℝ) * Real.arcsin (|h| / T)) (Set.Ioo (-T) T) :=
        ((continuous_const.mul (Real.continuous_arcsin.comp (continuous_abs.div_const T))).integrableOn_Icc).mono_set
          Set.Ioo_subset_Icc_self
      have hint2 : IntegrableOn (fun _ : ℝ => 8 * A / T ^ 2) (Set.Ioo (-T) T) :=
        (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
        integral_arcsin_abs_div hT_pos, MeasureTheory.setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioo_of_le (by linarith)]
      field_simp [hT_pos.ne']
      ring

theorem H2_proof :
    ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
      ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
        ∀ ξ : Fin (n - k) → ℂ,
          (List.ofFn ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
        ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
          ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T) ≤
            ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
              ENNReal.ofReal (((n - k : ℕ) : ℝ) -
                (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                  (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                    (Complex.exp ((θ : ℂ) * Complex.I) *
                      ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
            ENNReal.ofReal (1 / 2) * (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ,
              ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval
                  (Complex.exp ((θ : ℂ) * Complex.I) *
                    ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ)) +
            ENNReal.ofReal ε := by
  intro n k hk hkn G hmon hdeg hcoef _ _ ε hε
  let m : ℕ := n - k
  let P : ℂ[X] := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  obtain ⟨hP_mon, hP_deg, hP_pred⟩ := scaled_deriv_props hkn hmon hdeg hcoef
  let A : ℝ := (∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖) + 1
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ ∑ j ∈ Finset.range (m - 1), ‖P.coeff j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hA_pos : 0 < A := by linarith
  have hn_pos : 0 < n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨max (Real.sqrt (2 * A) + 1) ((2 * π * (m : ℝ) * A + 8 * A) / ε + 1), fun T hT => ?_⟩
  have hT_ge1 : Real.sqrt (2 * A) + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_ge2 : (2 * π * (m : ℝ) * A + 8 * A) / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 ≤ T := by linarith [Real.sqrt_nonneg (2 * A)]
  have hT_pos : 0 < T := by linarith
  have hT2 : 2 * A < T ^ 2 := by
    have h1 : Real.sqrt (2 * A) < T := by linarith
    have h2 : (Real.sqrt (2 * A)) ^ 2 < T ^ 2 := by nlinarith [Real.sqrt_nonneg (2 * A)]
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hAT : A ≤ T ^ 2 / 2 := by linarith
  let H₀ : ℝ := 2 * A / T
  have hH₀_pos : 0 < H₀ := by positivity
  have hH₀_lt : H₀ < T := by
    rw [div_lt_iff₀ hT_pos]; linarith
  have herr : (2 * π * (m : ℝ) * A + 8 * A) / T ≤ ε := by
    rw [div_le_iff₀ hT_pos]
    have h1 : (2 * π * (m : ℝ) * A + 8 * A) / ε < T := by linarith
    have h2 := (div_lt_iff₀ hε).1 h1
    linarith
  let N_k : ℝ → ℝ → ℕ := fun θ h => ({x : ℝ | sliceIm P k θ h x = 0}).ncard
  let N_T : ℝ → ℝ → ℕ := fun θ h => ({x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard
  let N_out : ℝ → ℝ → ℕ := fun θ h => ({x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2}).ncard
  let g_T : ℝ × ℝ → ℕ := fun p =>
    if Real.sin ((n : ℝ) * p.1) ≠ 0 then N_T p.1 p.2 else 0
  have hg_T_meas : Measurable g_T := measurable_disk_count hkn hP_mon hP_deg T hT_pos.le
  have hNT_h_meas : ∀ θ : ℝ, Real.sin ((n : ℝ) * θ) ≠ 0 →
      Measurable (fun h : ℝ => ENNReal.ofReal (N_T θ h : ℝ)) := by
    intro θ hsin
    have h1 : Measurable (fun h : ℝ => g_T (θ, h)) :=
      hg_T_meas.comp (measurable_const.prodMk measurable_id)
    have h2 : (fun h : ℝ => ENNReal.ofReal (N_T θ h : ℝ)) =
        fun h : ℝ => ((g_T (θ, h) : ℕ) : ℝ≥0∞) := by
      ext h; simp [g_T, hsin]
    rw [h2]
    exact measurable_from_top.comp h1
  have hNT_outer_aemeas : AEMeasurable (fun θ : ℝ => ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ))
      (volume.restrict (Set.Ioo (0 : ℝ) π)) := by
    have hmeas : Measurable (fun θ : ℝ => ∫⁻ h : ℝ, ((g_T (θ, h) : ℕ) : ℝ≥0∞)) :=
      (measurable_from_top.comp hg_T_meas).lintegral_prod_right'
    refine hmeas.aemeasurable.congr ?_
    filter_upwards [ae_restrict_of_ae (ae_sin_nat_mul_ne_zero hn_pos)] with θ hsin
    congr 1; ext h
    simp [g_T, hsin]
  have hMp_meas := measurable_latPlus n m A T
  have hMm_meas := measurable_latMinus n m A T
  let D : Set ℝ := Set.Ioo (-T) (-H₀) ∪ Set.Ioo H₀ T
  have hD_meas : MeasurableSet D := measurableSet_Ioo.union measurableSet_Ioo
  have hD_sub : D ⊆ Set.Ioo (-T) T := by
    intro h hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩
  have hD_vol : volume D = ENNReal.ofReal (2 * (T - H₀)) := by
    rw [MeasureTheory.measure_union _ measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    · rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    · rw [Set.disjoint_left]
      intro h h1 h2
      linarith [h1.2, h2.1]
  have hM_int_le :
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h) ≤
      ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) :=
    lattice_double_lintegral_le hn_pos (by omega) hA_pos hT_pos hH₀_pos hH₀_lt
  have hmain :
      ENNReal.ofReal (2 * π * (m : ℝ) * (T - H₀)) ≤
      (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
      (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
      ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
    have hconst :
        ENNReal.ofReal (2 * π * (m : ℝ) * (T - H₀)) =
        ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, ENNReal.ofReal (m : ℝ) := by
      simp only [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, hD_vol,
        Real.volume_Ioo, sub_zero]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hconst]
    have hstep1 :
        ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, ENNReal.ofReal (m : ℝ) ≤
        ∫⁻ θ in Set.Ioo (0 : ℝ) π,
          ((∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
           (∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
           (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h))) := by
      apply MeasureTheory.lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (ae_sin_nat_mul_ne_zero hn_pos)] with θ hsin
      have hpoint : ∀ h ∈ D,
          ENNReal.ofReal (m : ℝ) ≤
          ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ)) + ENNReal.ofReal (N_T θ h : ℝ) +
          (latPlus n m A T θ h + latMinus n m A T θ h) := by
        intro h hh
        have hfin_card := slice_zeros_finite_and_card hkn hP_mon hP_deg θ h hsin
        have hdisj : Disjoint {x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2}
            {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} := by
          rw [Set.disjoint_left]
          intro x h1 h2; linarith [h1.2, h2.2]
        have hunion : {x : ℝ | sliceIm P k θ h x = 0} =
            {x : ℝ | sliceIm P k θ h x = 0 ∧ x ^ 2 + h ^ 2 ≤ T ^ 2} ∪
            {x : ℝ | sliceIm P k θ h x = 0 ∧ T ^ 2 < x ^ 2 + h ^ 2} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · intro hx
            rcases le_or_gt (x ^ 2 + h ^ 2) (T ^ 2) with hle | hgt
            · exact Or.inl ⟨hx, hle⟩
            · exact Or.inr ⟨hx, hgt⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have hncard_sum : N_k θ h = N_T θ h + N_out θ h := by
          simp only [N_k, N_T, N_out]
          rw [hunion, Set.ncard_union_eq hdisj
            (hfin_card.1.subset (fun x hx => hx.1))
            (hfin_card.1.subset (fun x hx => hx.1))]
        have hh_lo : 2 * A / T < |h| := by
          rcases hh with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h1
        have hh_hi : |h| < T := abs_lt.2 (hD_sub hh)
        have hout_le := outer_zeros_le hk hkn hP_mon hP_deg hP_pred hT1 hAT hsin hh_lo hh_hi
        have hle_m : (N_k θ h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfin_card.2
        have hreal : (m : ℝ) ≤ ((m : ℝ) - (N_k θ h : ℝ)) + (N_T θ h : ℝ) +
            ((({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
             (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ)) := by
          have h1 : (N_k θ h : ℝ) = (N_T θ h : ℝ) + (N_out θ h : ℝ) := by exact_mod_cast hncard_sum
          have h2 : (N_out θ h : ℝ) ≤
              (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
              (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ) := by
            exact_mod_cast hout_le
          linarith
        calc
          ENNReal.ofReal (m : ℝ)
              ≤ ENNReal.ofReal (((m : ℝ) - (N_k θ h : ℝ)) + (N_T θ h : ℝ) +
                  ((({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * θ + uBound m A T h) ((n : ℝ) * θ + vBound m A T h)}).ncard : ℝ) +
                   (({j : ℤ | (j : ℝ) * π ∈ Set.Ioo ((n : ℝ) * (θ + π) + uBound m A T (-h)) ((n : ℝ) * (θ + π) + vBound m A T (-h))}).ncard : ℝ))) :=
            ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ)) + ENNReal.ofReal (N_T θ h : ℝ) +
              (latPlus n m A T θ h + latMinus n m A T θ h) := by
            rw [ENNReal.ofReal_add (by linarith [Nat.cast_nonneg (α := ℝ) (N_T θ h)]) (by positivity),
              ENNReal.ofReal_add (by linarith) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity)]
            simp [latPlus, latMinus]
      have hM_h_meas : Measurable (fun h : ℝ => latPlus n m A T θ h + latMinus n m A T θ h) := by
        have hp : Measurable (fun h : ℝ => latPlus n m A T θ h) := by
          have hcomp : (fun h : ℝ => latPlus n m A T θ h) =
              (fun p : ℝ × ℝ => latPlus n m A T p.1 p.2) ∘ (fun h : ℝ => (θ, h)) := rfl
          rw [hcomp]
          exact hMp_meas.comp (measurable_const.prodMk measurable_id)
        have hm : Measurable (fun h : ℝ => latMinus n m A T θ h) := by
          have hcomp : (fun h : ℝ => latMinus n m A T θ h) =
              (fun p : ℝ × ℝ => latMinus n m A T p.1 p.2) ∘ (fun h : ℝ => (θ, h)) := rfl
          rw [hcomp]
          exact hMm_meas.comp (measurable_const.prodMk measurable_id)
        exact hp.add hm
      calc
        ∫⁻ h in D, ENNReal.ofReal (m : ℝ)
            ≤ ∫⁻ h in D, (ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ)) + ENNReal.ofReal (N_T θ h : ℝ) +
                (latPlus n m A T θ h + latMinus n m A T θ h)) :=
          MeasureTheory.setLIntegral_mono_ae' hD_meas (ae_of_all _ hpoint)
        _ = (∫⁻ h in D, (ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ)) + ENNReal.ofReal (N_T θ h : ℝ))) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
          MeasureTheory.lintegral_add_right _ hM_h_meas
        _ = (∫⁻ h in D, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
            (∫⁻ h in D, ENNReal.ofReal (N_T θ h : ℝ)) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
          rw [MeasureTheory.lintegral_add_right _ (hNT_h_meas θ hsin)]
        _ ≤ (∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
            (∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
            (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
          gcongr
          · exact Measure.restrict_le_self
          · exact Measure.restrict_le_self
    have hM_outer_meas : Measurable (fun θ : ℝ => ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
      (hMp_meas.add hMm_meas).lintegral_prod_right'
    calc
      ∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, ENNReal.ofReal (m : ℝ)
          ≤ ∫⁻ θ in Set.Ioo (0 : ℝ) π,
              ((∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
               (∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
               (∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h))) := hstep1
      _ = (∫⁻ θ in Set.Ioo (0 : ℝ) π,
              ((∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
               (∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) :=
        MeasureTheory.lintegral_add_right _ hM_outer_meas
      _ = (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h in D, (latPlus n m A T θ h + latMinus n m A T θ h)) := by
        rw [MeasureTheory.lintegral_add_right' _ hNT_outer_aemeas]
      _ ≤ (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
          (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ)) +
          ENNReal.ofReal (2 * (m : ℝ) * (π - 2) * T + 16 * A / T) := by
        gcongr
  let S_int : ℝ≥0∞ :=
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal ((m : ℝ) - (N_k θ h : ℝ))) +
    (∫⁻ θ in Set.Ioo (0 : ℝ) π, ∫⁻ h : ℝ, ENNReal.ofReal (N_T θ h : ℝ))
  let R_err : ℝ := 2 * (m : ℝ) * (π - 2) * T + 16 * A / T
  have hR_nn : 0 ≤ R_err := by
    have hpi2 : 0 ≤ π - 2 := by linarith [Real.pi_gt_three]
    positivity
  have hS_eps : ENNReal.ofReal (4 * (m : ℝ) * T) ≤ S_int + ENNReal.ofReal (2 * ε) := by
    have h1 : ENNReal.ofReal (4 * (m : ℝ) * T) + ENNReal.ofReal R_err ≤
        S_int + ENNReal.ofReal (2 * ε) + ENNReal.ofReal R_err := by
      have hle_lhs : ENNReal.ofReal (4 * (m : ℝ) * T) + ENNReal.ofReal R_err ≤
          ENNReal.ofReal (2 * π * (m : ℝ) * (T - H₀)) + ENNReal.ofReal (2 * ε) := by
        have hsub_nn : 0 ≤ T - H₀ := by linarith
        rw [← ENNReal.ofReal_add (by positivity) hR_nn,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h2err : (4 * π * (m : ℝ) * A + 16 * A) / T ≤ 2 * ε := by
          have : (4 * π * (m : ℝ) * A + 16 * A) / T = 2 * ((2 * π * (m : ℝ) * A + 8 * A) / T) := by ring
          linarith
        have hid : 2 * π * (m : ℝ) * (T - H₀) + (4 * π * (m : ℝ) * A + 16 * A) / T =
            4 * (m : ℝ) * T + R_err := by
          simp only [H₀, R_err]
          field_simp [hT_pos.ne']
          ring
        linarith
      calc
        ENNReal.ofReal (4 * (m : ℝ) * T) + ENNReal.ofReal R_err
            ≤ ENNReal.ofReal (2 * π * (m : ℝ) * (T - H₀)) + ENNReal.ofReal (2 * ε) := hle_lhs
        _ ≤ (S_int + ENNReal.ofReal R_err) + ENNReal.ofReal (2 * ε) := by gcongr
        _ = S_int + ENNReal.ofReal (2 * ε) + ENNReal.ofReal R_err := by ac_rfl
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1
  have hmul : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (4 * (m : ℝ) * T) ≤
      ENNReal.ofReal (1 / 2) * (S_int + ENNReal.ofReal (2 * ε)) := by gcongr
  rw [mul_add, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at hmul
  have hlhs : (1 / 2 : ℝ) * (4 * (m : ℝ) * T) = 2 * (m : ℝ) * T := by ring
  have hrhs : (1 / 2 : ℝ) * (2 * ε) = ε := by ring
  rw [hlhs, hrhs] at hmul
  simpa only [S_int, mul_add, N_k, N_T, sliceIm, P, m] using hmul

end Erdos114H2Work

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case2Proof :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 :=
  Erdos114H2Work.H2_proof


theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case1Proof : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.main Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case1Proof Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_case2Proof

end OMACombCase1


namespace OMACombCase2


/-!
Proof of `Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H2`: angular mean and circular
rearrangement bound for the planar root energy.
-/

open Polynomial MeasureTheory Real
open scoped ENNReal

private lemma coeff_sub_one_prod_X_sub_C (s : Multiset ℂ) (hs : s ≠ 0) :
    (s.map fun a => X - C a).prod.coeff (s.card - 1) = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      simp
    · have hcard : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hs0)
      have hmon : (s.map fun b => X - C b).prod.Monic :=
        monic_multiset_prod_of_monic _ _ fun b _ => monic_X_sub_C b
      have hdeg : (s.map fun b => X - C b).prod.natDegree = s.card := by
        rw [natDegree_multiset_prod_of_monic _ fun p hp => by
          rcases Multiset.mem_map.mp hp with ⟨b, _, rfl⟩
          exact monic_X_sub_C b]
        simp
      have hX : (X * (s.map fun b => X - C b).prod).coeff s.card =
          (s.map fun b => X - C b).prod.coeff (s.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hcard]
        exact coeff_X_mul _ _
      have htop : (s.map fun b => X - C b).prod.coeff s.card = 1 := by
        rw [← hdeg]
        exact hmon.coeff_natDegree
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons,
        Nat.add_sub_cancel, sub_mul, coeff_sub, hX, coeff_C_mul, htop, ih hs0]
      ring

private lemma sum_roots_eq_zero {n k : ℕ} (hkn : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n) (hcG : G.coeff (n - 1) = 0)
    {ξ : Fin (n - k) → ℂ}
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots) :
    ∑ i, ξ i = 0 := by
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  have hkle : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkle).ne'
  have htop : (Polynomial.derivative^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hkle, ← hdG, hG.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hdeg : P.natDegree = n - k := by
    dsimp [P]
    rw [natDegree_C_mul (inv_ne_zero hdf_ne)]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa [hdG] using natDegree_iterate_derivative G k
    · rw [htop]; exact hdf_ne
  have hmonic : P.Monic := by
    change P.leadingCoeff = 1
    rw [← coeff_natDegree, hdeg]
    dsimp [P]
    rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf_ne]
  have hcent : P.coeff (n - k - 1) = 0 := by
    dsimp [P]
    rw [coeff_C_mul, coeff_iterate_derivative, show n - k - 1 + k = n - 1 by omega,
      hcG, smul_zero, mul_zero]
  have hcard : P.roots.card = n - k := by
    rw [← hdeg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hsum : ∑ i, ξ i = P.roots.sum := by
    rw [← hξ, Multiset.sum_coe, List.sum_ofFn]
  rw [hsum]
  have hprod : (P.roots.map fun a => X - C a).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hcard, hdeg])
  have hne : P.roots ≠ 0 := by
    intro h0
    have : P.roots.card = 0 := by rw [h0]; rfl
    omega
  have hcoeff := coeff_sub_one_prod_X_sub_C P.roots hne
  rw [hprod, hcard, hcent] at hcoeff
  exact neg_eq_zero.mp hcoeff.symm

private lemma lintegral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal ‖z‖⁻¹ = ENNReal.ofReal (2 * π * T) := by
  rw [← lintegral_indicator measurableSet_closedBall, ← Complex.lintegral_comp_polarCoord_symm]
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        (Metric.closedBall (0 : ℂ) T).indicator (fun z => ENNReal.ofReal ‖z‖⁻¹)
          (Complex.polarCoord.symm p))
      ((Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π).indicator fun _ => (1 : ℝ≥0∞))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    dsimp only
    by_cases hle : r ≤ T
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∈ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := ⟨⟨hr0, hle⟩, hθ⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∉ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∉ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, setLIntegral_one, Set.inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
    sub_zero, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul hT, mul_comm]

private lemma integrableOn_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume := by
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ‖‖z‖⁻¹‖ₑ =
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal ‖z‖⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg z))]
  rw [hcongr, lintegral_inv_norm_closedBall hT]
  exact ENNReal.ofReal_lt_top

private lemma integral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in Metric.closedBall (0 : ℂ) T, ‖z‖⁻¹ = 2 * π * T := by
  have hint := integrableOn_inv_norm_closedBall hT
  have hnonneg : 0 ≤ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) T)] fun z : ℂ => ‖z‖⁻¹ :=
    Filter.Eventually.of_forall fun z => inv_nonneg.mpr (norm_nonneg z)
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [lintegral_inv_norm_closedBall hT] at h1
  have h2 : 0 ≤ ∫ z in Metric.closedBall (0 : ℂ) T, ‖z‖⁻¹ :=
    integral_nonneg fun z => inv_nonneg.mpr (norm_nonneg z)
  have h3 : 0 ≤ 2 * π * T := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff h2 h3).mp h1

private lemma integrableOn_inv_norm_sub_closedBall (a : ℂ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun z : ℂ => ‖(z - a)⁻¹‖) (Metric.closedBall (0 : ℂ) T) volume := by
  have htrans : IntegrableOn (fun z : ℂ => ‖z - a‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume ↔
      IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (Metric.closedBall (-a) T) volume := by
    have hmp := measurePreserving_sub_right (volume : Measure ℂ) a
    have hpre : (fun z : ℂ => z - a) ⁻¹' Metric.closedBall (-a) T = Metric.closedBall (0 : ℂ) T := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
    have h := hmp.integrableOn_comp_preimage (Homeomorph.subRight a).measurableEmbedding
      (s := Metric.closedBall (-a) T) (f := fun w : ℂ => ‖w‖⁻¹)
    rw [hpre] at h
    exact h
  simp_rw [norm_inv]
  rw [htrans]
  set S₁ : Set ℂ := Metric.closedBall (-a) T
  set S₂ : Set ℂ := Metric.closedBall (0 : ℂ) T
  have hunion : S₁ = (S₁ ∩ S₂) ∪ (S₁ \ S₂) := (Set.inter_union_sdiff S₁ S₂).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_inv_norm_closedBall hT.le).mono_set Set.inter_subset_right
  · have hfin : volume (S₁ \ S₂) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top
    refine (integrableOn_const (C := T⁻¹) hfin.ne).mono'
      continuous_norm.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)] with w hw
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
    exact inv_anti₀ hT hgt.le

private lemma integral_inv_norm_sub_closedBall_le (a : ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - a)⁻¹‖ ≤ 2 * π * T := by
  simp_rw [norm_inv]
  have hmp := measurePreserving_sub_right (volume : Measure ℂ) a
  have hpre : (fun z : ℂ => z - a) ⁻¹' Metric.closedBall (-a) T = Metric.closedBall (0 : ℂ) T := by
    ext z
    simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
  have hshift : ∫ z in Metric.closedBall (0 : ℂ) T, ‖z - a‖⁻¹ =
      ∫ w in Metric.closedBall (-a) T, ‖w‖⁻¹ := by
    simpa [hpre] using
      (hmp.setIntegral_preimage_emb (Homeomorph.subRight a).measurableEmbedding
        (fun w : ℂ => ‖w‖⁻¹) (Metric.closedBall (-a) T))
  rw [hshift]
  set S₁ : Set ℂ := Metric.closedBall (-a) T
  set S₂ : Set ℂ := Metric.closedBall (0 : ℂ) T
  set I : Set ℂ := S₁ ∩ S₂
  set D₁ : Set ℂ := S₁ \ S₂
  set D₂ : Set ℂ := S₂ \ S₁
  have hmeasD₁ : MeasurableSet D₁ := measurableSet_closedBall.diff measurableSet_closedBall
  have hmeasD₂ : MeasurableSet D₂ := measurableSet_closedBall.diff measurableSet_closedBall
  have hdisj₁ : Disjoint I D₁ :=
    Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right
  have hdisj₂ : Disjoint I D₂ :=
    Disjoint.mono_left Set.inter_subset_left disjoint_sdiff_self_right
  have hunion₁ : I ∪ D₁ = S₁ := Set.inter_union_sdiff S₁ S₂
  have hunion₂ : I ∪ D₂ = S₂ := by
    ext x
    simp only [I, D₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hintS₁ : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) S₁ volume := by
    have h1 := integrableOn_inv_norm_sub_closedBall a hT
    simp_rw [norm_inv] at h1
    have h2 := hmp.integrableOn_comp_preimage (Homeomorph.subRight a).measurableEmbedding
      (s := S₁) (f := fun w : ℂ => ‖w‖⁻¹)
    rw [hpre] at h2
    exact h2.mp h1
  have hintS₂ : IntegrableOn (fun w : ℂ => ‖w‖⁻¹) S₂ volume :=
    integrableOn_inv_norm_closedBall hT.le
  have hvol_eq : volume S₁ = volume S₂ := by
    have hmap := hmp.measure_preimage (s := S₁) measurableSet_closedBall.nullMeasurableSet
    rw [hpre] at hmap; exact hmap.symm
  have hvol_fin : volume I ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_closedBall_lt_top).ne
  have hvol_D : volume D₁ = volume D₂ := by
    have h1 : volume S₁ = volume I + volume D₁ := by
      rw [← measure_union hdisj₁ hmeasD₁, hunion₁]
    have h2 : volume S₂ = volume I + volume D₂ := by
      rw [← measure_union hdisj₂ hmeasD₂, hunion₂]
    have h3 : volume I + volume D₁ = volume I + volume D₂ := by rw [← h1, ← h2, hvol_eq]
    exact (ENNReal.add_right_inj hvol_fin).mp h3
  have hsplit₁ : ∫ w in S₁, ‖w‖⁻¹ = (∫ w in I, ‖w‖⁻¹) + (∫ w in D₁, ‖w‖⁻¹) := by
    rw [← setIntegral_union hdisj₁ hmeasD₁
      (hintS₁.mono_set Set.inter_subset_left) (hintS₁.mono_set Set.sdiff_subset), hunion₁]
  have hsplit₂ : ∫ w in S₂, ‖w‖⁻¹ = (∫ w in I, ‖w‖⁻¹) + (∫ w in D₂, ‖w‖⁻¹) := by
    rw [← setIntegral_union hdisj₂ hmeasD₂
      (hintS₂.mono_set Set.inter_subset_right) (hintS₂.mono_set Set.sdiff_subset), hunion₂]
  have hfinD₁ : volume D₁ < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top
  have hfinD₂ : volume D₂ < ⊤ := by rwa [← hvol_D]
  have hD₁ : ∫ w in D₁, ‖w‖⁻¹ ≤ ∫ _ in D₁, T⁻¹ := by
    refine setIntegral_mono_on (hintS₁.mono_set Set.sdiff_subset)
      (integrableOn_const hfinD₁.ne) hmeasD₁ fun w hw => ?_
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    exact inv_anti₀ hT hgt.le
  have hD₂ : ∫ _ in D₂, T⁻¹ ≤ ∫ w in D₂, ‖w‖⁻¹ := by
    refine setIntegral_mono_ae_restrict (integrableOn_const hfinD₂.ne)
      (hintS₂.mono_set Set.sdiff_subset) ?_
    have hne0 : ∀ᵐ w : ℂ ∂volume, w ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem hmeasD₂] with w hw0 hw
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hle : ‖w‖ ≤ T := by simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.1
    exact inv_anti₀ hpos hle
  have hconst : (∫ _ in D₁, T⁻¹) = ∫ _ in D₂, T⁻¹ := by
    rw [setIntegral_const, setIntegral_const, Measure.real, Measure.real, hvol_D]
  rw [hsplit₁, ← integral_inv_norm_closedBall hT.le, hsplit₂]
  linarith

private lemma lintegral_inv_norm_cube_compl {T : ℝ} (hT : 0 < T) :
    ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal ((‖z‖ ^ 3)⁻¹) =
      ENNReal.ofReal (2 * π / T) := by
  rw [← lintegral_indicator measurableSet_closedBall.compl, ← Complex.lintegral_comp_polarCoord_symm]
  have hsub : Set.Ioi T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hT.trans hr, hθ⟩
  have hmeas : MeasurableSet (Set.Ioi T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        (Metric.closedBall (0 : ℂ) T)ᶜ.indicator (fun z => ENNReal.ofReal ((‖z‖ ^ 3)⁻¹))
          (Complex.polarCoord.symm p))
      ((Set.Ioi T ×ˢ Set.Ioo (-π) π).indicator fun p => ENNReal.ofReal ((p.1 ^ 2)⁻¹))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    dsimp only
    by_cases hgt : T < r
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∈ (Metric.closedBall (0 : ℂ) T)ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
        exact hgt
      have hmem2 : (r, θ) ∈ Set.Ioi T ×ˢ Set.Ioo (-π) π := ⟨hgt, hθ⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr0.le]
      congr 1
      have hrne : r ≠ 0 := hr0.ne'
      field_simp
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∉ (Metric.closedBall (0 : ℂ) T)ᶜ := by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hnorm, not_le]
        exact hgt
      have hmem2 : (r, θ) ∉ Set.Ioi T ×ˢ Set.Ioo (-π) π := fun h => hgt h.1
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, Set.inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 ^ 2)⁻¹)) (by fun_prop)]
  simp_rw [lintegral_const, Measure.restrict_apply_univ]
  rw [lintegral_mul_const _ (by fun_prop)]
  have hint_r : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi T) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hval_r : ∫ r in Set.Ioi T, r ^ (-2 : ℝ) = T⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hT]
    have hpow : T ^ ((-2 : ℝ) + 1) = T⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow]
    ring
  have hr_eq : ∫⁻ r in Set.Ioi T, ENNReal.ofReal ((r ^ 2)⁻¹) = ENNReal.ofReal T⁻¹ := by
    have hcongr_r : Set.EqOn (fun r : ℝ => ENNReal.ofReal ((r ^ 2)⁻¹))
        (fun r : ℝ => ENNReal.ofReal (r ^ (-2 : ℝ))) (Set.Ioi T) := by
      intro r hr
      have hr0 : 0 < r := hT.trans hr
      dsimp only
      congr 1
      rw [Real.rpow_neg hr0.le, Real.rpow_two]
    have hnonneg_r : 0 ≤ᵐ[volume.restrict (Set.Ioi T)] fun r : ℝ => r ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact Real.rpow_nonneg (hT.trans hr).le _
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_r,
      ← ofReal_integral_eq_lintegral_ofReal hint_r hnonneg_r, hval_r]
  rw [hr_eq, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hT.le), inv_mul_eq_div]

private lemma norm_one_add_le {w : ℂ} (hre : (1 : ℝ) / 2 ≤ 1 + w.re) :
    ‖(1 : ℂ) + w‖ ≤ 1 + w.re + ‖w‖ ^ 2 := by
  have hrhs : 0 ≤ 1 + w.re + ‖w‖ ^ 2 := by positivity
  have hsq : ‖(1 : ℂ) + w‖ ^ 2 ≤ (1 + w.re + ‖w‖ ^ 2) ^ 2 := by
    have h1 : ‖(1 : ℂ) + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have him : w.im ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg w.re]
    nlinarith [sq_nonneg (‖w‖ ^ 2)]
  nlinarith [norm_nonneg ((1 : ℂ) + w)]

private lemma tail_pointwise_bound {m : ℕ} {ξ : Fin m → ℂ} (hsum : ∑ j, ξ j = 0)
    {z : ℂ} (hz : 3 * (∑ j, ‖ξ j‖) + 1 ≤ ‖z‖) :
    (∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖ ≤
      8 * (m : ℝ) * (∑ j, ‖ξ j‖) ^ 2 * (‖z‖ ^ 3)⁻¹ := by
  set R : ℝ := ∑ j, ‖ξ j‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => norm_nonneg (ξ j)
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hzne : z ≠ 0 := norm_pos_iff.mp hzpos
  have hξle : ∀ j, ‖ξ j‖ ≤ R := fun j =>
    Finset.single_le_sum (fun i _ => norm_nonneg (ξ i)) (Finset.mem_univ j)
  have hsub_ge : ∀ j, ‖z‖ / 2 ≤ ‖z - ξ j‖ := fun j => by
    have h1 : ‖z‖ - ‖ξ j‖ ≤ ‖z - ξ j‖ := norm_sub_norm_le z (ξ j)
    have h2 := hξle j
    linarith
  have hsub_pos : ∀ j, 0 < ‖z - ξ j‖ := fun j => by linarith [hsub_ge j]
  have hsub_ne : ∀ j, z - ξ j ≠ 0 := fun j => norm_pos_iff.mp (hsub_pos j)
  have hupper_j : ∀ j, ‖(z - ξ j)⁻¹‖ ≤
      ‖z‖⁻¹ * (1 + (ξ j / z).re + 6 * R ^ 2 * (‖z‖ ^ 2)⁻¹) := by
    intro j
    set w : ℂ := ξ j / (z - ξ j)
    have hfac : (z - ξ j)⁻¹ = z⁻¹ * (1 + w) := by
      dsimp [w]
      have h1 := hzne
      have h2 := hsub_ne j
      field_simp
      ring
    have hw_le : ‖w‖ ≤ 1 / 2 := by
      dsimp [w]
      rw [norm_div]
      have hden : 2 * R ≤ ‖z - ξ j‖ := by
        have h1 : ‖z‖ - ‖ξ j‖ ≤ ‖z - ξ j‖ := norm_sub_norm_le z (ξ j)
        linarith [hξle j]
      rw [div_le_iff₀ (hsub_pos j)]
      linarith [hξle j]
    have hre : (1 : ℝ) / 2 ≤ 1 + w.re := by
      have h1 : -‖w‖ ≤ w.re := (abs_le.mp (Complex.abs_re_le_norm w)).1
      linarith
    have hw_split : w = ξ j / z + (ξ j) ^ 2 / (z * (z - ξ j)) := by
      dsimp [w]
      have h1 := hzne
      have h2 := hsub_ne j
      field_simp
      ring
    have hterm1 : ((ξ j) ^ 2 / (z * (z - ξ j))).re ≤ 2 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
      calc ((ξ j) ^ 2 / (z * (z - ξ j))).re
          ≤ ‖(ξ j) ^ 2 / (z * (z - ξ j))‖ := Complex.re_le_norm _
        _ = ‖ξ j‖ ^ 2 / (‖z‖ * ‖z - ξ j‖) := by rw [norm_div, norm_pow, norm_mul]
        _ ≤ R ^ 2 / (‖z‖ * (‖z‖ / 2)) := by
            gcongr
            exact hξle j
            exact hsub_ge j
        _ = 2 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by field_simp
    have hterm2 : ‖w‖ ^ 2 ≤ 4 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by
      dsimp [w]
      rw [norm_div, div_pow]
      calc ‖ξ j‖ ^ 2 / ‖z - ξ j‖ ^ 2
          ≤ R ^ 2 / (‖z‖ / 2) ^ 2 := by
            gcongr
            exact hξle j
            exact hsub_ge j
        _ = 4 * R ^ 2 * (‖z‖ ^ 2)⁻¹ := by field_simp; ring
    have hw_re : w.re = (ξ j / z).re + ((ξ j) ^ 2 / (z * (z - ξ j))).re := by
      rw [hw_split, Complex.add_re]
    rw [hfac, norm_mul, norm_inv]
    gcongr
    have h1 := norm_one_add_le hre
    linarith
  have hsum_re : ∑ j : Fin m, (ξ j / z).re = 0 := by
    have h1 : ∑ j : Fin m, (ξ j / z).re = (∑ j : Fin m, ξ j / z).re := by
      rw [Complex.re_sum]
    rw [h1, ← Finset.sum_div, hsum, zero_div, Complex.zero_re]
  have hupper : ∑ j : Fin m, ‖(z - ξ j)⁻¹‖ ≤
      (m : ℝ) * ‖z‖⁻¹ + 6 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
    calc ∑ j : Fin m, ‖(z - ξ j)⁻¹‖
        ≤ ∑ j : Fin m, ‖z‖⁻¹ * (1 + (ξ j / z).re + 6 * R ^ 2 * (‖z‖ ^ 2)⁻¹) :=
          Finset.sum_le_sum fun j _ => hupper_j j
      _ = ‖z‖⁻¹ * ∑ j : Fin m, (1 + (ξ j / z).re + 6 * R ^ 2 * (‖z‖ ^ 2)⁻¹) := by
          rw [← Finset.mul_sum]
      _ = ‖z‖⁻¹ * ((m : ℝ) + 0 + (m : ℝ) * (6 * R ^ 2 * (‖z‖ ^ 2)⁻¹)) := by
          simp [Finset.sum_add_distrib, hsum_re]
      _ = (m : ℝ) * ‖z‖⁻¹ + 6 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
          have hz0 : ‖z‖ ≠ 0 := hzpos.ne'
          field_simp
          ring
  have hident : ∑ j : Fin m, (z - ξ j)⁻¹ =
      (m : ℂ) * z⁻¹ + ∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j)) := by
    have hj : ∀ j : Fin m, (z - ξ j)⁻¹ = z⁻¹ + ξ j / z ^ 2 + (ξ j) ^ 2 / (z ^ 2 * (z - ξ j)) := by
      intro j
      have h1 := hzne
      have h2 := hsub_ne j
      field_simp
      ring
    simp_rw [hj, Finset.sum_add_distrib, ← Finset.sum_div, hsum, zero_div, add_zero]
    simp
  have herr : ‖∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ ≤
      2 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
    calc ‖∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖
        ≤ ∑ j : Fin m, ‖(ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, 2 * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_div, norm_pow, norm_mul, norm_pow]
          calc ‖ξ j‖ ^ 2 / (‖z‖ ^ 2 * ‖z - ξ j‖)
              ≤ R ^ 2 / (‖z‖ ^ 2 * (‖z‖ / 2)) := by
                gcongr
                exact hξle j
                exact hsub_ge j
            _ = 2 * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
                have hz0 : ‖z‖ ≠ 0 := hzpos.ne'
                field_simp
      _ = 2 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ := by
          simp
          ring
  have hlower : (m : ℝ) * ‖z‖⁻¹ - 2 * (m : ℝ) * R ^ 2 * (‖z‖ ^ 3)⁻¹ ≤
      ‖∑ j : Fin m, (z - ξ j)⁻¹‖ := by
    have htri : ‖(m : ℂ) * z⁻¹‖ - ‖∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ ≤
        ‖(m : ℂ) * z⁻¹ + ∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))‖ := by
      have h := norm_add_le ((m : ℂ) * z⁻¹ + ∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j)))
        (-(∑ j : Fin m, (ξ j) ^ 2 / (z ^ 2 * (z - ξ j))))
      rw [add_neg_cancel_right, norm_neg] at h
      linarith
    rw [← hident, norm_mul, Complex.norm_natCast, norm_inv] at htri
    linarith
  linarith

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case2Proof :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro n k _ hkn G hG hdG hcG ξ hξ ε hε
  have hsum : ∑ j : Fin (n - k), ξ j = 0 := sum_roots_eq_zero hkn hG hdG hcG hξ
  set R : ℝ := ∑ j : Fin (n - k), ‖ξ j‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => norm_nonneg (ξ j)
  set T₀ : ℝ := max (3 * R + 1) (16 * ((n - k : ℕ) : ℝ) * R ^ 2 / ε + 1)
  refine ⟨T₀, fun T hT => ?_⟩
  have hT_R : 3 * R + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_ε : 16 * ((n - k : ℕ) : ℝ) * R ^ 2 / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := by linarith
  let f : ℂ → ℝ := fun z => (∑ j, ‖(z - ξ j)⁻¹‖) - ‖∑ j, (z - ξ j)⁻¹‖
  have hf_nonneg : ∀ z : ℂ, 0 ≤ f z := fun z => sub_nonneg.mpr (norm_sum_le _ _)
  have hint_sum : IntegrableOn (fun z : ℂ => ∑ j, ‖(z - ξ j)⁻¹‖)
      (Metric.closedBall (0 : ℂ) T) volume :=
    integrable_finsetSum Finset.univ fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) hT_pos
  have hmeas_V : Measurable (fun z : ℂ => ∑ j, (z - ξ j)⁻¹) :=
    Finset.measurable_sum Finset.univ fun j _ => (measurable_id.sub measurable_const).inv
  have hint_V : IntegrableOn (fun z : ℂ => ‖∑ j, (z - ξ j)⁻¹‖)
      (Metric.closedBall (0 : ℂ) T) volume := by
    refine hint_sum.mono' hmeas_V.norm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sum_le _ _
  have hint_f : IntegrableOn f (Metric.closedBall (0 : ℂ) T) volume :=
    hint_sum.sub hint_V
  have hball_int : ∫ z in Metric.closedBall (0 : ℂ) T, f z ≤
      2 * π * ((n - k : ℕ) : ℝ) * T - ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
    have hsub_int : ∫ z in Metric.closedBall (0 : ℂ) T, f z =
        (∫ z in Metric.closedBall (0 : ℂ) T, ∑ j, ‖(z - ξ j)⁻¹‖) -
          ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ :=
      integral_sub hint_sum hint_V
    have hsum_int : ∫ z in Metric.closedBall (0 : ℂ) T, ∑ j, ‖(z - ξ j)⁻¹‖ =
        ∑ j, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - ξ j)⁻¹‖ :=
      integral_finsetSum Finset.univ fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) hT_pos
    have hsum_le : ∑ j, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - ξ j)⁻¹‖ ≤
        2 * π * ((n - k : ℕ) : ℝ) * T := by
      calc ∑ j, ∫ z in Metric.closedBall (0 : ℂ) T, ‖(z - ξ j)⁻¹‖
          ≤ ∑ _ : Fin (n - k), (2 * π * T) :=
            Finset.sum_le_sum fun j _ => integral_inv_norm_sub_closedBall_le (ξ j) hT_pos
        _ = 2 * π * ((n - k : ℕ) : ℝ) * T := by simp; ring
    linarith
  have hball_nonneg : 0 ≤ 2 * ((n - k : ℕ) : ℝ) * T -
      1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
    have h1 : 0 ≤ ∫ z in Metric.closedBall (0 : ℂ) T, f z := integral_nonneg hf_nonneg
    have h2 : 0 ≤ (1 / π) * (2 * π * ((n - k : ℕ) : ℝ) * T -
        ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) := by
      have hpi : 0 < 1 / π := one_div_pos.mpr Real.pi_pos
      nlinarith
    have h3 : (1 / π) * (2 * π * ((n - k : ℕ) : ℝ) * T -
        ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) =
        2 * ((n - k : ℕ) : ℝ) * T -
          1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp
    linarith
  have hball_lint : ENNReal.ofReal (1 / π) *
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (f z) ≤
      ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * T -
        1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_f (Filter.Eventually.of_forall hf_nonneg),
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr Real.pi_pos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hpi_pos : 0 < 1 / π := one_div_pos.mpr Real.pi_pos
    have hmul : 1 / π * (2 * π * ((n - k : ℕ) : ℝ) * T -
        ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) =
        2 * ((n - k : ℕ) : ℝ) * T -
          1 / π * ∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ := by
      field_simp
    nlinarith
  have htail_lint : ENNReal.ofReal (1 / π) *
      ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal (f z) ≤ ENNReal.ofReal ε := by
    have hle1 : ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal (f z) ≤
        ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ,
          ENNReal.ofReal (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * ENNReal.ofReal ((‖z‖ ^ 3)⁻¹) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
      have hgt : T < ‖z‖ := by
        have hnot : ¬ ‖z‖ ≤ T := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        exact lt_of_not_ge hnot
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (tail_pointwise_bound hsum (by linarith))
    have hle2 : ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ,
          ENNReal.ofReal (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * ENNReal.ofReal ((‖z‖ ^ 3)⁻¹) =
        ENNReal.ofReal (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * ENNReal.ofReal (2 * π / T) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_norm_cube_compl hT_pos]
    calc ENNReal.ofReal (1 / π) *
            ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal (f z)
        ≤ ENNReal.ofReal (1 / π) *
            (ENNReal.ofReal (8 * ((n - k : ℕ) : ℝ) * R ^ 2) * ENNReal.ofReal (2 * π / T)) := by
          gcongr
          exact hle1.trans_eq hle2
      _ = ENNReal.ofReal (16 * ((n - k : ℕ) : ℝ) * R ^ 2 / T) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (one_div_nonneg.mpr Real.pi_pos.le)]
          congr 1
          have hpi : π ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ hT_pos]
          have h1 : 16 * ((n - k : ℕ) : ℝ) * R ^ 2 / ε ≤ T := by linarith
          have h2 := (div_le_iff₀ hε).mp h1
          linarith
  change ENNReal.ofReal (1 / π) * ∫⁻ z : ℂ, ENNReal.ofReal (f z) ≤ _
  have hsplit : ∫⁻ z : ℂ, ENNReal.ofReal (f z) =
      (∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal (f z)) +
        ∫⁻ z in (Metric.closedBall (0 : ℂ) T)ᶜ, ENNReal.ofReal (f z) :=
    (lintegral_add_compl (fun z => ENNReal.ofReal (f z)) measurableSet_closedBall).symm
  rw [hsplit, mul_add, ENNReal.ofReal_add hball_nonneg hε.le]
  exact add_le_add hball_lint htail_lint

end OMACombCase2


namespace OMACombCase3


/-!
Proof of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3`
(Steps 2 and 3 of `lem:sampled-derivative`: Fourier cosine expansion of `P_k`,
circular rearrangement on `|z| ≤ 2 R`, and contour-shift bound on `2 R < |z| ≤ T`).
-/

open Polynomial MeasureTheory Real
open scoped ENNReal

namespace Erdos114H3

/- Module 1: `Pk` properties and Fourier cosine series -/

noncomputable def Pk (k : ℕ) (v : ℝ) : ℝ :=
  1 / (k : ℝ) * ∑ j : Fin k, |Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))|

lemma Pk_periodic (k : ℕ) (hk : 1 ≤ k) : Function.Periodic (Pk k) π := by
  intro v
  unfold Pk
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : Fin k ≃ Fin k :=
    { toFun := fun j => ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun j => ⟨(j.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun j => by
        ext
        dsimp only
        by_cases hj : j.1 + 1 < k
        · rw [Nat.mod_eq_of_lt hj, show j.1 + 1 + k - 1 = j.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        · have hj1 : j.1 + 1 = k := by omega
          rw [hj1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun j => by
        ext
        dsimp only
        by_cases hj : j.1 = 0
        · rw [hj, Nat.zero_add]
          have hmod : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, show k - 1 + 1 = k by omega, Nat.mod_self]
        · have hsub : j.1 + k - 1 = (j.1 - 1) + k := by omega
          have hmod : (j.1 - 1) % k = j.1 - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hsub, Nat.add_mod_right, hmod, show j.1 - 1 + 1 = j.1 by omega,
            Nat.mod_eq_of_lt j.2] }
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  dsimp [e]
  by_cases hj : j.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hj]
    congr 2
    push_cast
    ring
  · have hj1 : j.1 + 1 = k := by omega
    rw [hj1, Nat.mod_self]
    have harg : (v + π + (j.1 : ℝ) * π) / (k : ℝ) = (v + ((0 : ℕ) : ℝ) * π) / (k : ℝ) + π := by
      have hjr : (j.1 : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hj1
      simp only [Nat.cast_zero, zero_mul, add_zero]
      field_simp [hk0]
      linear_combination π * hjr
    rw [harg, Real.sin_add_pi, abs_neg]

lemma Pk_continuous (k : ℕ) : Continuous (Pk k) := by
  unfold Pk
  fun_prop

lemma Pk_nonneg (k : ℕ) (v : ℝ) : 0 ≤ Pk k v := by
  unfold Pk
  positivity

lemma sin_pi_div_two_k_pos (k : ℕ) (hk : 1 ≤ k) : 0 < Real.sin (π / (2 * (k : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2k : (2 : ℝ) ≤ 2 * (k : ℝ) := by linarith
    calc π / (2 * (k : ℝ)) ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le (by positivity) h2k
      _ < π := by linarith [pi_pos]

lemma Pk_eq_cos_div (k : ℕ) (hk : 1 ≤ k) {v : ℝ} (hv0 : 0 ≤ v) (hvπ : v ≤ π) :
    Pk k v = Real.cos ((v - π / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin_pos : 0 < Real.sin (π / (2 * (k : ℝ))) := sin_pi_div_two_k_pos k hk
  have hden : (k : ℝ) * Real.sin (π / (2 * (k : ℝ))) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  unfold Pk
  have habs : ∀ j : Fin k, |Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))| =
      Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ)) := by
    intro j
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < k)]
      have hj : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.2
      nlinarith [pi_pos]
  simp_rw [habs]
  have htel : 2 * Real.sin (π / (2 * (k : ℝ))) *
      ∑ j : Fin k, Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ)) =
      2 * Real.cos ((v - π / 2) / (k : ℝ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : ℕ, 2 * Real.sin (π / (2 * (k : ℝ))) *
        Real.sin ((v + (j : ℝ) * π) / (k : ℝ)) =
        Real.cos ((v + ((j : ℝ) - 1 / 2) * π) / (k : ℝ)) -
        Real.cos ((v + (((j + 1 : ℕ) : ℝ) - 1 / 2) * π) / (k : ℝ)) := by
      intro j
      have h1 : (v + ((j : ℝ) - 1 / 2) * π) / (k : ℝ) =
          (v + (j : ℝ) * π) / (k : ℝ) - π / (2 * (k : ℝ)) := by
        field_simp [hk0]; ring
      have h2 : (v + (((j + 1 : ℕ) : ℝ) - 1 / 2) * π) / (k : ℝ) =
          (v + (j : ℝ) * π) / (k : ℝ) + π / (2 * (k : ℝ)) := by
        push_cast; field_simp [hk0]; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 * Real.sin (π / (2 * (k : ℝ))) *
        Real.sin ((v + (j : ℝ) * π) / (k : ℝ)))]
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun j => Real.cos ((v + ((j : ℝ) - 1 / 2) * π) / (k : ℝ))) k]
    have hlast : (v + ((k : ℝ) - 1 / 2) * π) / (k : ℝ) = (v - π / 2) / (k : ℝ) + π := by
      field_simp [hk0]; ring
    have hfirst : (v + (((0 : ℕ) : ℝ) - 1 / 2) * π) / (k : ℝ) = (v - π / 2) / (k : ℝ) := by
      simp only [Nat.cast_zero]; ring
    rw [hlast, hfirst, Real.cos_add_pi]
    ring
  calc 1 / (k : ℝ) * (∑ j : Fin k, Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))) *
        ((k : ℝ) * Real.sin (π / (2 * (k : ℝ))))
      = (2 * Real.sin (π / (2 * (k : ℝ))) *
          ∑ j : Fin k, Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))) / 2 := by
        have : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk0
        linear_combination (∑ j : Fin k, Real.sin ((v + ((j : ℕ) : ℝ) * π) / (k : ℝ))) *
          Real.sin (π / (2 * (k : ℝ))) * this
    _ = (2 * Real.cos ((v - π / 2) / (k : ℝ))) / 2 := by rw [htel]
    _ = Real.cos ((v - π / 2) / (k : ℝ)) := by ring

lemma Pk_le_max (k : ℕ) (hk : 1 ≤ k) (v : ℝ) :
    Pk k v ≤ 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) := by
  obtain ⟨n, hn0, hnπ⟩ : ∃ n : ℤ, 0 ≤ v - n * π ∧ v - n * π < π := by
    refine ⟨⌊v / π⌋, ?_, ?_⟩
    · have := Int.floor_le (v / π)
      have := (le_div_iff₀ pi_pos).mp this
      linarith
    · have := Int.lt_floor_add_one (v / π)
      have := (div_lt_iff₀ pi_pos).mp this
      linarith
  have hper : Pk k v = Pk k (v - n * π) := by
    have := (Pk_periodic k hk).int_mul (-n) v
    simpa [sub_eq_add_neg, neg_mul] using this.symm
  rw [hper, Pk_eq_cos_div k hk hn0 hnπ.le]
  have hden : 0 < (k : ℝ) * Real.sin (π / (2 * (k : ℝ))) := by
    have := sin_pi_div_two_k_pos k hk
    positivity
  exact div_le_div_of_nonneg_right (Real.cos_le_one _) hden.le

lemma Pk_zero (k : ℕ) (hk : 1 ≤ k) :
    Pk k 0 = 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) := by
  rw [Pk_eq_cos_div k hk le_rfl pi_pos.le]
  have h1 : (0 - π / 2) / (k : ℝ) = -(π / (2 * (k : ℝ))) := by ring
  rw [h1, Real.cos_neg, Real.tan_eq_sin_div_cos]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin : Real.sin (π / (2 * (k : ℝ))) ≠ 0 := (sin_pi_div_two_k_pos k hk).ne'
  field_simp [hk0, hsin]

lemma alpha_nonneg (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hsin_pos : 0 < Real.sin (π / (2 * (k : ℝ))) := sin_pi_div_two_k_pos k hk
  have hsin_le : Real.sin (π / (2 * (k : ℝ))) ≤ π / (2 * (k : ℝ)) :=
    Real.sin_le (by positivity)
  have hmul : (k : ℝ) * Real.sin (π / (2 * (k : ℝ))) ≤ π / 2 := by
    calc (k : ℝ) * Real.sin (π / (2 * (k : ℝ)))
        ≤ (k : ℝ) * (π / (2 * (k : ℝ))) := by gcongr
      _ = π / 2 := by field_simp [hkpos.ne']
  have hdiv : 2 / π ≤ 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) := by
    rw [div_le_div_iff₀ pi_pos (by positivity)]
    linarith
  linarith

lemma integral_cos_mul_cos_Icc (k : ℕ) (hk : 1 ≤ k) (m : ℤ) :
    ∫ v in (0 : ℝ)..π, Real.cos ((v - π / 2) / (k : ℝ)) * Real.cos (2 * (m : ℝ) * v) =
      -(2 * (k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) /
        (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 ≠ 0 := by
    by_cases hm : m = 0
    · simp [hm]
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm with h | h <;> nlinarith
        exact_mod_cast this
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
        exact_mod_cast this
      nlinarith
  have ha : 2 * (m : ℝ) + 1 / (k : ℝ) ≠ 0 := by
    intro h
    have h1 : 2 * (k : ℝ) * (m : ℝ) = -1 := by
      have := congr_arg (fun x => x * (k : ℝ)) h
      field_simp [hk0] at this
      linarith
    have h2 : (2 * ((k : ℤ) * m) : ℤ) = -1 := by
      have : ((2 * ((k : ℤ) * m) : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    omega
  have hb : 2 * (m : ℝ) - 1 / (k : ℝ) ≠ 0 := by
    intro h
    have h1 : 2 * (k : ℝ) * (m : ℝ) = 1 := by
      have := congr_arg (fun x => x * (k : ℝ)) h
      field_simp [hk0] at this
      linarith
    have h2 : (2 * ((k : ℤ) * m) : ℤ) = 1 := by
      have : ((2 * ((k : ℤ) * m) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    omega
  let F : ℝ → ℝ := fun v =>
    (1 / 2) * (Real.sin ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ))) /
        (2 * (m : ℝ) + 1 / (k : ℝ)) +
      Real.sin ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ))) /
        (2 * (m : ℝ) - 1 / (k : ℝ)))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) π,
      HasDerivAt F (Real.cos ((v - π / 2) / (k : ℝ)) * Real.cos (2 * (m : ℝ) * v)) v := by
    intro v _
    have h1 : HasDerivAt (fun v => (2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ)))
        (2 * (m : ℝ) + 1 / (k : ℝ)) v := by
      simpa using ((hasDerivAt_id v).const_mul (2 * (m : ℝ) + 1 / (k : ℝ))).sub_const
        (π / (2 * (k : ℝ)))
    have h2 : HasDerivAt (fun v => (2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)))
        (2 * (m : ℝ) - 1 / (k : ℝ)) v := by
      simpa using ((hasDerivAt_id v).const_mul (2 * (m : ℝ) - 1 / (k : ℝ))).add_const
        (π / (2 * (k : ℝ)))
    have hs1 := (Real.hasDerivAt_sin _).comp v h1
    have hs2 := (Real.hasDerivAt_sin _).comp v h2
    have hd1 : HasDerivAt
        (fun v => Real.sin ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ))) /
          (2 * (m : ℝ) + 1 / (k : ℝ)))
        (Real.cos ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ)))) v := by
      have h := hs1.div_const (2 * (m : ℝ) + 1 / (k : ℝ))
      rwa [mul_div_cancel_right₀ _ ha] at h
    have hd2 : HasDerivAt
        (fun v => Real.sin ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ))) /
          (2 * (m : ℝ) - 1 / (k : ℝ)))
        (Real.cos ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)))) v := by
      have h := hs2.div_const (2 * (m : ℝ) - 1 / (k : ℝ))
      rwa [mul_div_cancel_right₀ _ hb] at h
    have hsum := (hd1.add hd2).const_mul (1 / 2)
    have hval : 1 / 2 * (Real.cos ((2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ))) +
        Real.cos ((2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)))) =
        Real.cos ((v - π / 2) / (k : ℝ)) * Real.cos (2 * (m : ℝ) * v) := by
      have heq1 : (2 * (m : ℝ) + 1 / (k : ℝ)) * v - π / (2 * (k : ℝ)) =
          2 * (m : ℝ) * v + (v - π / 2) / (k : ℝ) := by field_simp [hk0]; ring
      have heq2 : (2 * (m : ℝ) - 1 / (k : ℝ)) * v + π / (2 * (k : ℝ)) =
          2 * (m : ℝ) * v - (v - π / 2) / (k : ℝ) := by field_simp [hk0]; ring
      rw [heq1, heq2, Real.cos_add, Real.cos_sub]
      ring
    rw [hval] at hsum
    exact hsum
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F]
  have hs1 : Real.sin ((2 * (m : ℝ) + 1 / (k : ℝ)) * π - π / (2 * (k : ℝ))) =
      Real.sin (π / (2 * (k : ℝ))) := by
    have : (2 * (m : ℝ) + 1 / (k : ℝ)) * π - π / (2 * (k : ℝ)) =
        π / (2 * (k : ℝ)) + (m : ℝ) * (2 * π) := by field_simp [hk0]; ring
    rw [this, Real.sin_add_int_mul_two_pi]
  have hs2 : Real.sin ((2 * (m : ℝ) - 1 / (k : ℝ)) * π + π / (2 * (k : ℝ))) =
      -Real.sin (π / (2 * (k : ℝ))) := by
    have : (2 * (m : ℝ) - 1 / (k : ℝ)) * π + π / (2 * (k : ℝ)) =
        -(π / (2 * (k : ℝ))) + (m : ℝ) * (2 * π) := by field_simp [hk0]; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  rw [hs1, hs2]
  simp only [mul_zero, zero_sub, zero_add, Real.sin_neg]
  have ha1 : 2 * (k : ℝ) * (m : ℝ) + 1 ≠ 0 := by
    intro h; apply ha; field_simp [hk0]; linarith
  have hb1 : 2 * (k : ℝ) * (m : ℝ) - 1 ≠ 0 := by
    intro h; apply hb; field_simp [hk0]; linarith
  have h1 : 1 / (2 * (m : ℝ) + 1 / (k : ℝ)) - 1 / (2 * (m : ℝ) - 1 / (k : ℝ)) =
      -(2 * (k : ℝ)) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
    have hfa : 2 * (m : ℝ) + 1 / (k : ℝ) = (2 * (k : ℝ) * (m : ℝ) + 1) / (k : ℝ) := by
      field_simp [hk0]
    have hfb : 2 * (m : ℝ) - 1 / (k : ℝ) = (2 * (k : ℝ) * (m : ℝ) - 1) / (k : ℝ) := by
      field_simp [hk0]
    have hfac : 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 =
        (2 * (k : ℝ) * (m : ℝ) + 1) * (2 * (k : ℝ) * (m : ℝ) - 1) := by ring
    rw [hfa, hfb, hfac]
    field_simp [hk0, ha1, hb1]
    ring
  calc 1 / 2 * (Real.sin (π / (2 * (k : ℝ))) / (2 * (m : ℝ) + 1 / (k : ℝ)) +
          -Real.sin (π / (2 * (k : ℝ))) / (2 * (m : ℝ) - 1 / (k : ℝ))) -
        1 / 2 * (-Real.sin (π / (2 * (k : ℝ))) / (2 * (m : ℝ) + 1 / (k : ℝ)) +
          Real.sin (π / (2 * (k : ℝ))) / (2 * (m : ℝ) - 1 / (k : ℝ)))
      = Real.sin (π / (2 * (k : ℝ))) *
          (1 / (2 * (m : ℝ) + 1 / (k : ℝ)) - 1 / (2 * (m : ℝ) - 1 / (k : ℝ))) := by ring
    _ = Real.sin (π / (2 * (k : ℝ))) * (-(2 * (k : ℝ)) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1)) := by
        rw [h1]
    _ = -(2 * (k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
        ring

lemma integral_cos_mul_sin_Icc (k : ℕ) (m : ℤ) :
    ∫ v in (0 : ℝ)..π, Real.cos ((v - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * v) = 0 := by
  have hsym : ∫ v in (0 : ℝ)..π, Real.cos ((v - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * v) =
      ∫ v in (0 : ℝ)..π, Real.cos (((π - v) - π / 2) / (k : ℝ)) *
        Real.sin (2 * (m : ℝ) * (π - v)) := by
    have := intervalIntegral.integral_comp_sub_left
      (fun v => Real.cos ((v - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * v)) π (a := 0) (b := π)
    simpa using this.symm
  have hneg : ∀ v : ℝ, Real.cos (((π - v) - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * (π - v)) =
      -(Real.cos ((v - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * v)) := by
    intro v
    have h1 : ((π - v) - π / 2) / (k : ℝ) = -((v - π / 2) / (k : ℝ)) := by ring
    have h2 : 2 * (m : ℝ) * (π - v) = -(2 * (m : ℝ) * v) + (m : ℝ) * (2 * π) := by ring
    rw [h1, h2, Real.cos_neg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
    ring
  simp_rw [hneg, intervalIntegral.integral_neg] at hsym
  linarith

lemma integral_Pk_zero_pi (k : ℕ) (hk : 1 ≤ k) :
    ∫ v in (0 : ℝ)..π, Pk k v = 2 := by
  have hEq : Set.EqOn (Pk k)
      (fun v => Real.cos ((v - π / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))))
      (Set.uIcc 0 π) := by
    intro v hv
    rw [Set.uIcc_of_le pi_pos.le] at hv
    exact Pk_eq_cos_div k hk hv.1 hv.2
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_div]
  have h0 := integral_cos_mul_cos_Icc k hk 0
  simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, zero_pow two_ne_zero,
    zero_sub, div_neg, div_one, neg_neg] at h0
  rw [h0]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsin : Real.sin (π / (2 * (k : ℝ))) ≠ 0 := (sin_pi_div_two_k_pos k hk).ne'
  field_simp [hk0, hsin]

lemma hasSum_int_even {f : ℤ → ℝ} {s : ℝ} (hs : HasSum f s) (heven : ∀ m : ℤ, f (-m) = f m) :
    HasSum (fun q : ℕ => 2 * f (q + 1 : ℕ)) (s - f 0) := by
  have hpos : Summable (fun q : ℕ => f (q + 1 : ℕ)) :=
    hs.summable.comp_injective (fun a b h => by omega)
  have hneg : Summable (fun q : ℕ => f (-(q + 1 : ℕ))) :=
    hs.summable.comp_injective (fun a b h => by omega)
  have htsum : s = f 0 + (∑' q : ℕ, f (q + 1 : ℕ)) + (∑' q : ℕ, f (-(q + 1 : ℕ))) := by
    have hpart : HasSum f (f 0 + (∑' q : ℕ, f (q + 1 : ℕ)) + (∑' q : ℕ, f (-(q + 1 : ℕ)))) := by
      have h1 : HasSum (fun n : ℕ => f (n : ℤ)) (f 0 + ∑' q : ℕ, f (q + 1 : ℕ)) := by
        rw [← hasSum_nat_add_iff' 1]
        simpa using hpos.hasSum
      have h2 : HasSum (fun n : ℕ => f (Int.negSucc n)) (∑' q : ℕ, f (-(q + 1 : ℕ))) := by
        simpa [Int.negSucc_eq] using hneg.hasSum
      have hsum_sum : HasSum (Sum.elim (fun n : ℕ => f (n : ℤ)) (fun n : ℕ => f (Int.negSucc n)))
          ((f 0 + ∑' q : ℕ, f (q + 1 : ℕ)) + ∑' q : ℕ, f (-(q + 1 : ℕ))) :=
        h1.sum h2
      let e : ℕ ⊕ ℕ ≃ ℤ :=
        { toFun := Sum.elim Int.ofNat Int.negSucc
          invFun := fun z => match z with
            | Int.ofNat n => Sum.inl n
            | Int.negSucc n => Sum.inr n
          left_inv := fun x => by cases x <;> rfl
          right_inv := fun z => by cases z <;> rfl }
      rw [← e.hasSum_iff]
      convert hsum_sum using 1
      ext x
      cases x <;> rfl
    exact hs.unique hpart
  have heq : (∑' q : ℕ, f (-(q + 1 : ℕ))) = ∑' q : ℕ, f (q + 1 : ℕ) := by
    congr 1; ext q; exact heven (q + 1 : ℕ)
  have h2 : HasSum (fun q : ℕ => 2 * f (q + 1 : ℕ)) (2 * ∑' q : ℕ, f (q + 1 : ℕ)) :=
    hpos.hasSum.mul_left 2
  convert h2 using 1
  linarith

lemma Pk_hasSum_fourier (k : ℕ) (hk : 1 ≤ k) (v : ℝ) :
    HasSum (fun q : ℕ => -(4 / π) *
      (Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v) /
        (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
      (Pk k v - 2 / π) := by
  have : Fact (0 < π) := ⟨pi_pos⟩
  let g : C(AddCircle π, ℂ) :=
    ⟨((Pk_periodic k hk).comp (Complex.ofReal : ℝ → ℂ)).lift,
      continuous_quot_lift _ (Complex.continuous_ofReal.comp (Pk_continuous k))⟩
  have hg_apply : ∀ x : ℝ, g (x : AddCircle π) = (Pk k x : ℂ) := fun _ => rfl
  have hfc : ∀ m : ℤ, fourierCoeff g m =
      ((-2 / (π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral g m 0, zero_add]
    have hEq : Set.EqOn (fun x : ℝ => (fourier (-m)) (x : AddCircle π) • g (x : AddCircle π))
        (fun x : ℝ => ((Pk k x * Real.cos (2 * (m : ℝ) * x) : ℝ) : ℂ) -
          ((Pk k x * Real.sin (2 * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I)
        (Set.uIcc 0 π) := by
      intro x _
      dsimp only
      rw [hg_apply, fourier_coe_apply]
      have harg : 2 * (π : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ) / (π : ℂ) =
          (-(2 * (m : ℝ) * x) : ℝ) * Complex.I := by
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
        push_cast
        field_simp [hpi]
      rw [harg, Complex.exp_mul_I]
      simp only [smul_eq_mul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]
      ring
    rw [intervalIntegral.integral_congr hEq]
    have hEq2 : Set.EqOn
        (fun x : ℝ => ((Pk k x * Real.cos (2 * (m : ℝ) * x) : ℝ) : ℂ) -
          ((Pk k x * Real.sin (2 * (m : ℝ) * x) : ℝ) : ℂ) * Complex.I)
        (fun x : ℝ => (((Real.cos ((x - π / 2) / (k : ℝ)) * Real.cos (2 * (m : ℝ) * x)) /
            ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) : ℝ) : ℂ) -
          (((Real.cos ((x - π / 2) / (k : ℝ)) * Real.sin (2 * (m : ℝ) * x)) /
            ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) : ℝ) : ℂ) * Complex.I)
        (Set.uIcc 0 π) := by
      intro x hx
      dsimp only
      rw [Set.uIcc_of_le pi_pos.le] at hx
      rw [Pk_eq_cos_div k hk hx.1 hx.2]
      simp only [div_mul_eq_mul_div]
    rw [intervalIntegral.integral_congr hEq2]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_div]
    rw [integral_cos_mul_cos_Icc k hk m, integral_cos_mul_sin_Icc k m]
    simp only [zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsin : Real.sin (π / (2 * (k : ℝ))) ≠ 0 := (sin_pi_div_two_k_pos k hk).ne'
    have hpi : π ≠ 0 := pi_pos.ne'
    field_simp [hk0, hsin, hpi]
  have hsumm : Summable (fourierCoeff g) := by
    have hnorm : Summable (fun m : ℤ => ‖fourierCoeff g m‖) := by
      have h1 : Summable (fun m : ℤ => (2 / π) / ((m : ℝ) ^ 2)) := by
        have := Real.summable_one_div_int_pow.mpr (show 1 < (2 : ℕ) by norm_num)
        simpa [div_eq_mul_inv] using this.mul_left (2 / π)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
        (h1.add (summable_of_ne_finset_zero (s := {0})
          (f := fun m : ℤ => if m = 0 then 2 / π else 0)
          (fun m hm => by simp at hm; simp [hm])))
      intro m
      rw [hfc m, Complex.norm_real, Real.norm_eq_abs]
      by_cases hm : m = 0
      · subst hm
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_sub, mul_neg, mul_one, div_neg, neg_div, neg_neg, div_zero, ↓reduceIte,
          zero_add]
        rw [abs_of_pos (by positivity)]
      · simp only [hm, ↓reduceIte, add_zero]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm with h | h <;> nlinarith
          exact_mod_cast this
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
          exact_mod_cast this
        have hpos : 0 < 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 := by nlinarith
        have hle : (m : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1 := by nlinarith
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos (mul_pos pi_pos hpos)]
        rw [div_div, div_le_div_iff₀ (mul_pos pi_pos hpos) (mul_pos pi_pos (by positivity))]
        have hmul_le : π * (m : ℝ) ^ 2 ≤ π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
          nlinarith [pi_pos]
        linarith
    exact hnorm.of_norm
  have hsumC : HasSum (fun m : ℤ => fourierCoeff g m • fourier m (v : AddCircle π))
      (g (v : AddCircle π)) := by
    have := hasSum_fourier_series_of_summable hsumm
    exact (ContinuousMap.evalCLM ℂ (v : AddCircle π)).hasSum this
  have hsumR : HasSum (fun m : ℤ => (fourierCoeff g m • fourier m (v : AddCircle π)).re)
      (Pk k v) := by
    simpa [hg_apply] using Complex.reCLM.hasSum hsumC
  have htermR : ∀ m : ℤ, (fourierCoeff g m • fourier m (v : AddCircle π)).re =
      (-2 / (π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1))) * Real.cos (2 * (m : ℝ) * v) := by
    intro m
    rw [hfc m, fourier_coe_apply]
    have harg : 2 * (π : ℂ) * Complex.I * (m : ℂ) * (v : ℂ) / (π : ℂ) =
        ((2 * (m : ℝ) * v : ℝ) : ℂ) * Complex.I := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
      push_cast; field_simp [hpi]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero, mul_one]
  simp_rw [htermR] at hsumR
  have heven : ∀ m : ℤ,
      (-2 / (π * (4 * (k : ℝ) ^ 2 * ((-m : ℤ) : ℝ) ^ 2 - 1))) * Real.cos (2 * ((-m : ℤ) : ℝ) * v) =
      (-2 / (π * (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1))) * Real.cos (2 * (m : ℝ) * v) := by
    intro m
    push_cast
    rw [neg_sq, show 2 * -(m : ℝ) * v = -(2 * (m : ℝ) * v) by ring, Real.cos_neg]
  have hnat := hasSum_int_even hsumR heven
  have h0 : (-2 / (π * (4 * (k : ℝ) ^ 2 * ((0 : ℤ) : ℝ) ^ 2 - 1))) *
      Real.cos (2 * ((0 : ℤ) : ℝ) * v) = 2 / π := by
    simp [neg_div, div_neg]
  rw [h0] at hnat
  refine hnat.congr_fun fun q => ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
    exact_mod_cast this
  have hden : 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hpi : π ≠ 0 := pi_pos.ne'
  simp only [Int.cast_natCast]
  field_simp [hden, hpi]
  ring

lemma beta_hasSum (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun q : ℕ => (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))
      (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) := by
  have h := (Pk_hasSum_fourier k hk 0).neg
  rw [Pk_zero k hk] at h
  have hsum : -(1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) - 2 / π) =
      2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) := by ring
  rw [hsum] at h
  refine h.congr_fun fun q => ?_
  simp only [mul_zero, Real.cos_zero, neg_mul, neg_neg, one_div]
  ring

lemma beta_nonneg (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ 2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) := by
  rw [← (beta_hasSum k hk).tsum_eq]
  apply tsum_nonneg
  intro q
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
    exact_mod_cast this
  have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/- Module 2: Polar coordinates on ℂ and Circular Rearrangement -/

lemma polar_symm_eq_exp (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm (polarCoord.symm p) =
      (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp [polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma integral_complex_polar (f : ℂ → ℝ) :
    ∫ z : ℂ, f z =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
  have h1 : ∫ z : ℂ, f z = ∫ p : ℝ × ℝ, f (Complex.measurableEquivRealProd.symm p) := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    exact (hmp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding f).symm
  rw [h1, ← integral_comp_polarCoord_symm]
  simp_rw [polarCoord_target, smul_eq_mul, polar_symm_eq_exp]

lemma hasFiniteIntegral_complex_polar (f : ℂ → ℝ) :
    HasFiniteIntegral f volume ↔
      HasFiniteIntegral (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)) := by
  have h1 : ∫⁻ z : ℂ, ‖f z‖ₑ =
      ∫⁻ p : ℝ × ℝ, ‖f (Complex.measurableEquivRealProd.symm p)‖ₑ := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    exact (hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding
      (fun z => ‖f z‖ₑ)).symm
  have h2 := lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ => ‖f (Complex.measurableEquivRealProd.symm p)‖ₑ)
  rw [HasFiniteIntegral, HasFiniteIntegral, h1, ← h2, polarCoord_target]
  have heq : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        ENNReal.ofReal p.1 • ‖f (Complex.measurableEquivRealProd.symm (polarCoord.symm p))‖ₑ =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
        ‖p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ₑ := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => ?_)
    rw [polar_symm_eq_exp, enorm_mul, Real.enorm_eq_ofReal hp.1.le, smul_eq_mul]
  rw [heq]

lemma setIntegral_annulus_polar (f : ℂ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hfm : Measurable f)
    (hf : IntegrableOn f {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ b} volume) :
    ∫ z in {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ b}, f z =
      ∫ r in a..b, r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let S : Set ℂ := {z : ℂ | a < ‖z‖ ∧ ‖z‖ ≤ b}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  rw [← integral_indicator hSm, integral_complex_polar]
  have hind : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π,
      p.1 * S.indicator f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) =
        (Set.Ioc a b ×ˢ Set.Ioo (-π) π).indicator
          (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) p := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hnorm : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
        mul_one]
    by_cases hmem : p ∈ Set.Ioc a b ×ˢ Set.Ioo (-π) π
    · have hS : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ S := by
        change a < ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ≤ b
        rw [hnorm]; exact hmem.1
      rw [Set.indicator_of_mem hS, Set.indicator_of_mem hmem]
    · have hS : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∉ S := by
        intro h
        apply hmem
        change a < ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ≤ b at h
        rw [hnorm] at h
        exact ⟨h, hp.2⟩
      rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hmem, mul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hind]
  rw [setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
  have hinter : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π) ∩ (Set.Ioc a b ×ˢ Set.Ioo (-π) π) =
      Set.Ioc a b ×ˢ Set.Ioo (-π) π := by
    ext ⟨r, θ⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨⟨lt_of_le_of_lt ha h.1.1, h.2⟩, h⟩
  rw [hinter]
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
      (Set.Ioc a b ×ˢ Set.Ioo (-π) π) volume := by
    have hfin1 : HasFiniteIntegral (S.indicator f) volume :=
      (hf.integrable_indicator hSm).2
    have hfin2 : HasFiniteIntegral
        (fun p : ℝ × ℝ => p.1 * S.indicator f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)) :=
      (hasFiniteIntegral_complex_polar (S.indicator f)).mp hfin1
    have hfin3 : HasFiniteIntegral
        (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ioc a b ×ˢ Set.Ioo (-π) π)) := by
      have hmono : HasFiniteIntegral
          (fun p : ℝ × ℝ => p.1 * S.indicator f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
          (volume.restrict (Set.Ioc a b ×ˢ Set.Ioo (-π) π)) :=
        hfin2.mono_measure (Measure.restrict_mono (fun ⟨r, θ⟩ h => ⟨lt_of_le_of_lt ha h.1.1, h.2⟩) le_rfl)
      refine hmono.congr ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
      have hr : 0 < p.1 := lt_of_le_of_lt ha hp.1.1
      have hnorm : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
          mul_one]
      have hS : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ S := by
        change a < ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ∧
          ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ≤ b
        rw [hnorm]; exact hp.1
      rw [Set.indicator_of_mem hS]
    refine ⟨?_, hfin3⟩
    have hmeas : Measurable (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) :=
      measurable_fst.mul (hfm.comp (by fun_prop))
    exact hmeas.aestronglyMeasurable
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r _ => ?_)
  dsimp only
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]

lemma integrableOn_inv_norm_closedBall {S : ℝ} (_hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) S) volume := by
  have hmeas : Measurable ((Metric.closedBall (0 : ℂ) S).indicator (fun z : ℂ => ‖z‖⁻¹)) :=
    (continuous_norm.measurable.inv).indicator measurableSet_closedBall
  rw [← integrable_indicator_iff measurableSet_closedBall]
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_complex_polar]
  have h1 : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Set.Ioc 0 S ×ˢ Set.Ioo (-π) π) volume := by
    refine integrableOn_const (hs := ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hfin : HasFiniteIntegral
      ((Set.Ioc 0 S ×ˢ Set.Ioo (-π) π).indicator (fun _ : ℝ × ℝ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)) :=
    (h1.integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioo)).integrableOn.2
  refine hfin.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hr : 0 < p.1 := hp.1
  have hnorm : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  by_cases hle : p.1 ≤ S
  · have hm1 : p ∈ Set.Ioc 0 S ×ˢ Set.Ioo (-π) π := ⟨⟨hr, hle⟩, hp.2⟩
    have hm2 : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) S := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hle
    rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, hnorm, mul_inv_cancel₀ hr.ne']
  · have hm1 : p ∉ Set.Ioc 0 S ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
    have hm2 : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∉ Metric.closedBall (0 : ℂ) S := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hle
    rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, mul_zero]

lemma integral_inv_norm_closedBall {S : ℝ} (hS : 0 ≤ S) :
    ∫ z in Metric.closedBall (0 : ℂ) S, ‖z‖⁻¹ = 2 * π * S := by
  have hae : (Metric.closedBall (0 : ℂ) S : Set ℂ) =ᵐ[volume] {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S} := by
    have hdiff : (Metric.closedBall (0 : ℂ) S \ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S}) ⊆ {(0 : ℂ)} := by
      intro z hz
      rw [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right] at hz
      have h0 : ‖z‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne)
        exact hz.2 ⟨hpos, hz.1⟩
      exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp h0)
    have hsub : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S} ⊆ Metric.closedBall (0 : ℂ) S := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hz.2
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null hdiff (measure_singleton (0 : ℂ)),
      by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
  rw [setIntegral_congr_set hae]
  have hint : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ S} volume :=
    (integrableOn_inv_norm_closedBall hS).congr_set_ae hae.symm
  rw [setIntegral_annulus_polar (fun z : ℂ => ‖z‖⁻¹) le_rfl hS continuous_norm.measurable.inv hint]
  have hinner : ∀ r ∈ Set.uIoc (0 : ℝ) S,
      r * ∫ θ in (-π)..π, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹ = 2 * π := by
    intro r hr
    rw [Set.uIoc_of_le hS] at hr
    have hrpos : 0 < r := hr.1
    have hnorm : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹ = r⁻¹ := by
      intro θ
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    simp_rw [hnorm, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hrpos.ne']
    ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => hinner r hr)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

lemma integrableOn_inv_norm_sub_closedBall (ξ : ℂ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) (Metric.closedBall (0 : ℂ) S) volume := by
  have h1 : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) (S + ‖ξ‖)) volume :=
    integrableOn_inv_norm_closedBall (by positivity)
  have h2 : IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) (Metric.closedBall ξ (S + ‖ξ‖)) volume := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' Metric.closedBall (0 : ℂ) (S + ‖ξ‖) =
        Metric.closedBall ξ (S + ‖ξ‖) := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre]
    have hmp : MeasurePreserving (fun z : ℂ => z - ξ) volume volume :=
      measurePreserving_sub_right volume ξ
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subRight ξ).measurableEmbedding).mpr h1
  refine h2.mono_set (fun z hz => ?_)
  simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz ⊢
  calc ‖z - ξ‖ ≤ ‖z‖ + ‖ξ‖ := norm_sub_le z ξ
    _ ≤ S + ‖ξ‖ := by linarith

lemma integral_inv_norm_sub_le (ξ : ℂ) {S : ℝ} (hS : 0 ≤ S) :
    ∫ z in Metric.closedBall (0 : ℂ) S, ‖z - ξ‖⁻¹ ≤ 2 * π * S := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [Metric.closedBall_zero, mul_zero]
    rw [MeasureTheory.setIntegral_measure_zero _ (measure_singleton (0 : ℂ))]
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  let B : Set ℂ := Metric.closedBall (0 : ℂ) S
  let Bξ : Set ℂ := Metric.closedBall ξ S
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBξm : MeasurableSet Bξ := measurableSet_closedBall
  have hintB : IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) B volume :=
    integrableOn_inv_norm_sub_closedBall ξ hS
  have hintBξ : IntegrableOn (fun z : ℂ => ‖z - ξ‖⁻¹) Bξ volume := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' B = Bξ := by
      ext z; simp [B, Bξ, Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre]
    exact ((measurePreserving_sub_right volume ξ).integrableOn_comp_preimage
      (MeasurableEquiv.subRight ξ).measurableEmbedding).mpr (integrableOn_inv_norm_closedBall hS)
  have hvol_eq : volume B = volume Bξ := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' B = Bξ := by
      ext z; simp [B, Bξ, Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre, (measurePreserving_sub_right volume ξ).measure_preimage hBm.nullMeasurableSet]
  have hvol_lt : volume B < ⊤ := by
    rw [Complex.volume_closedBall]; exact ENNReal.mul_lt_top (by simp) (by simp)
  have hdisj1 : Disjoint (B \ Bξ) (B ∩ Bξ) :=
    disjoint_sdiff_self_left.mono_right Set.inter_subset_right
  have hdisj2 : Disjoint (Bξ \ B) (Bξ ∩ B) :=
    disjoint_sdiff_self_left.mono_right Set.inter_subset_right
  have hvol_diff : volume (B \ Bξ) = volume (Bξ \ B) := by
    have h1 : volume (B ∩ Bξ) + volume (B \ Bξ) = volume B := by
      rw [add_comm, ← measure_union hdisj1 (hBm.inter hBξm), Set.sdiff_union_inter]
    have h2 : volume (B ∩ Bξ) + volume (Bξ \ B) = volume Bξ := by
      rw [add_comm, Set.inter_comm B Bξ, ← measure_union hdisj2 (hBξm.inter hBm), Set.sdiff_union_inter]
    have hfin : volume (B ∩ Bξ) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hvol_lt).ne
    exact (ENNReal.add_right_inj hfin).mp (h1.trans (hvol_eq.trans h2.symm))
  have hvol_diff_lt : volume (B \ Bξ) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) hvol_lt
  have hle1 : ∫ z in B \ Bξ, ‖z - ξ‖⁻¹ ≤ S⁻¹ * (volume (B \ Bξ)).toReal := by
    have hbd : ∀ z ∈ B \ Bξ, ‖z - ξ‖⁻¹ ≤ S⁻¹ := by
      intro z hz
      have hznot : ¬‖z - ξ‖ ≤ S := by simpa [Bξ, Metric.mem_closedBall, dist_eq_norm] using hz.2
      exact inv_anti₀ hSpos (le_of_not_ge hznot)
    calc ∫ z in B \ Bξ, ‖z - ξ‖⁻¹
        ≤ ∫ _ in B \ Bξ, S⁻¹ :=
          setIntegral_mono_on (hintB.mono_set Set.sdiff_subset)
            (integrableOn_const hvol_diff_lt.ne) (hBm.diff hBξm) hbd
      _ = S⁻¹ * (volume (B \ Bξ)).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
  have hle2 : S⁻¹ * (volume (Bξ \ B)).toReal ≤ ∫ z in Bξ \ B, ‖z - ξ‖⁻¹ := by
    have hbd : ∀ᵐ z ∂(volume.restrict (Bξ \ B)), S⁻¹ ≤ ‖z - ξ‖⁻¹ := by
      have hae_ne : ∀ᵐ z ∂(volume.restrict (Bξ \ B)), z ≠ ξ := by
        rw [ae_iff]
        have : {z : ℂ | ¬z ≠ ξ} = {ξ} := by ext z; simp
        rw [this, Measure.restrict_apply (measurableSet_singleton ξ)]
        exact measure_mono_null Set.inter_subset_left (measure_singleton ξ)
      filter_upwards [ae_restrict_mem (hBξm.diff hBm), hae_ne] with z hz hne
      have hle : ‖z - ξ‖ ≤ S := by simpa [Bξ, Metric.mem_closedBall, dist_eq_norm] using hz.1
      have hpos : 0 < ‖z - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact inv_anti₀ hpos hle
    calc S⁻¹ * (volume (Bξ \ B)).toReal
        = ∫ _ in Bξ \ B, S⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ ≤ ∫ z in Bξ \ B, ‖z - ξ‖⁻¹ :=
          integral_mono_ae (integrableOn_const (by rw [← hvol_diff]; exact hvol_diff_lt.ne))
            (hintBξ.mono_set Set.sdiff_subset) hbd
  have hsplitB : ∫ z in B, ‖z - ξ‖⁻¹ = (∫ z in B \ Bξ, ‖z - ξ‖⁻¹) + ∫ z in B ∩ Bξ, ‖z - ξ‖⁻¹ := by
    rw [← setIntegral_union hdisj1 (hBm.inter hBξm)
      (hintB.mono_set Set.sdiff_subset) (hintB.mono_set Set.inter_subset_left), Set.sdiff_union_inter]
  have hsplitBξ : ∫ z in Bξ, ‖z - ξ‖⁻¹ = (∫ z in Bξ \ B, ‖z - ξ‖⁻¹) + ∫ z in B ∩ Bξ, ‖z - ξ‖⁻¹ := by
    rw [Set.inter_comm B Bξ, ← setIntegral_union hdisj2 (hBξm.inter hBm)
      (hintBξ.mono_set Set.sdiff_subset) (hintBξ.mono_set Set.inter_subset_left),
      Set.sdiff_union_inter]
  have htrans : ∫ z in Bξ, ‖z - ξ‖⁻¹ = 2 * π * S := by
    have hpre : (fun z : ℂ => z - ξ) ⁻¹' B = Bξ := by
      ext z; simp [B, Bξ, Metric.mem_closedBall, dist_eq_norm]
    rw [← hpre, (measurePreserving_sub_right volume ξ).setIntegral_preimage_emb
      (MeasurableEquiv.subRight ξ).measurableEmbedding (fun z : ℂ => ‖z‖⁻¹) B]
    exact integral_inv_norm_closedBall hS
  rw [hsplitB, ← htrans, hsplitBξ]
  rw [hvol_diff] at hle1
  linarith

/- Module 3: Integrability of V and the R = 0 case -/

lemma integrableOn_V_norm {m : ℕ} (ξ : Fin m → ℂ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖) (Metric.closedBall (0 : ℂ) S) volume := by
  have hsum : IntegrableOn (fun z : ℂ => ∑ j : Fin m, ‖z - ξ j‖⁻¹)
      (Metric.closedBall (0 : ℂ) S) volume :=
    integrable_finsetSum _ (fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) hS)
  refine hsum.mono' ?_ ?_
  · have hm : Measurable (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖) := by fun_prop
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖∑ j : Fin m, (z - ξ j)⁻¹‖ ≤ ∑ j : Fin m, ‖(z - ξ j)⁻¹‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖z - ξ j‖⁻¹ := by simp_rw [norm_inv]

lemma measurable_phase {m : ℕ} (k : ℕ) (ξ : Fin m → ℂ) :
    Measurable (fun z : ℂ =>
      (k : ℝ) * Complex.arg (∑ i : Fin m, (z - ξ i)⁻¹) - Complex.arg (∏ i : Fin m, (z - ξ i))) := by
  have h1 : Measurable (fun z : ℂ => ∑ i : Fin m, (z - ξ i)⁻¹) := by fun_prop
  have h2 : Measurable (fun z : ℂ => ∏ i : Fin m, (z - ξ i)) := by fun_prop
  exact (measurable_const.mul (Complex.measurable_arg.comp h1)).sub (Complex.measurable_arg.comp h2)

lemma integrableOn_V_mul_Pk {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (ξ : Fin m → ℂ) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖ *
        Pk k ((k : ℝ) * Complex.arg (∑ i : Fin m, (z - ξ i)⁻¹) -
          Complex.arg (∏ i : Fin m, (z - ξ i))))
      (Metric.closedBall (0 : ℂ) S) volume := by
  let M : ℝ := 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ))))
  have hM : 0 ≤ M := by have := sin_pi_div_two_k_pos k hk; positivity
  refine ((integrableOn_V_norm ξ hS).const_mul M).mono' ?_ ?_
  · have hm : Measurable (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖ *
        Pk k ((k : ℝ) * Complex.arg (∑ i : Fin m, (z - ξ i)⁻¹) -
          Complex.arg (∏ i : Fin m, (z - ξ i)))) :=
      (by fun_prop : Measurable (fun z : ℂ => ‖∑ j : Fin m, (z - ξ j)⁻¹‖)).mul
        ((Pk_continuous k).measurable.comp (measurable_phase k ξ))
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Pk_nonneg k _)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (Pk_le_max k hk _) (norm_nonneg _)

lemma integral_Pk_mul_neg_int (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∫ θ in (-π)..π, Pk k (-(n : ℝ) * θ) = 4 := by
  have hn0 : -(n : ℝ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have h1 := intervalIntegral.integral_comp_mul_left (f := Pk k) (a := -π) (b := π) hn0
  have hsub : ∫ θ in (-π)..π, Pk k (-(n : ℝ) * θ) =
      (n : ℝ)⁻¹ * ∫ u in (-(n : ℝ) * π)..((n : ℝ) * π), Pk k u := by
    have h2 : -(n : ℝ) * -π = (n : ℝ) * π := by ring
    rw [h2, intervalIntegral.integral_symm (-(n : ℝ) * π) ((n : ℝ) * π), smul_eq_mul] at h1
    have h3 : (-(n : ℝ))⁻¹ * -(∫ u in (-(n : ℝ) * π)..((n : ℝ) * π), Pk k u) =
        (n : ℝ)⁻¹ * ∫ u in (-(n : ℝ) * π)..((n : ℝ) * π), Pk k u := by ring
    linarith
  rw [hsub]
  have hper : ∀ N : ℕ, ∫ u in (-(n : ℝ) * π)..(-(n : ℝ) * π + (N : ℝ) * π), Pk k u =
      (N : ℝ) * 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((Pk_continuous k).intervalIntegrable (-(n : ℝ) * π) (-(n : ℝ) * π + (N : ℝ) * π))
        ((Pk_continuous k).intervalIntegrable (-(n : ℝ) * π + (N : ℝ) * π)
          (-(n : ℝ) * π + ((N + 1 : ℕ) : ℝ) * π))).symm
      rw [hsplit, ih]
      have hshift : -(n : ℝ) * π + ((N + 1 : ℕ) : ℝ) * π =
          (-(n : ℝ) * π + (N : ℝ) * π) + π := by push_cast; ring
      rw [hshift, (Pk_periodic k hk).intervalIntegral_add_eq (-(n : ℝ) * π + (N : ℝ) * π) 0,
        zero_add, integral_Pk_zero_pi k hk]
      push_cast; ring
  have h2n := hper (2 * n)
  have hend : -(n : ℝ) * π + ((2 * n : ℕ) : ℝ) * π = (n : ℝ) * π := by push_cast; ring
  rw [hend] at h2n
  rw [h2n]
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hnpos]
  ring

lemma H3_zero_case {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {ξ : Fin (n - k) → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in Metric.closedBall (0 : ℂ) T,
      ‖∑ j, (z - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i))) - 2 / π) = 0 := by
  have hξ0 : ∀ i, ξ i = 0 := fun i => norm_eq_zero.mp (le_antisymm (hξ i) (norm_nonneg _))
  have hm_ge : 2 ≤ n - k := by omega
  have hae : (Metric.closedBall (0 : ℂ) T : Set ℂ) =ᵐ[volume] {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ T} := by
    have hdiff : (Metric.closedBall (0 : ℂ) T \ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ T}) ⊆ {(0 : ℂ)} := by
      intro z hz
      rw [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right] at hz
      have h0 : ‖z‖ = 0 := by
        by_contra hne
        exact hz.2 ⟨lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne), hz.1⟩
      exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp h0)
    have hsub : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ ≤ T} ⊆ Metric.closedBall (0 : ℂ) T := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null hdiff (measure_singleton (0 : ℂ)),
      by rw [Set.sdiff_eq_empty.mpr hsub]; simp⟩
  let f : ℂ → ℝ := fun z =>
    ‖∑ j, (z - ξ j)⁻¹‖ *
      (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i))) - 2 / π)
  have hf_int : IntegrableOn f (Metric.closedBall (0 : ℂ) T) volume := by
    have h1 := integrableOn_V_mul_Pk k hk ξ hT
    have h2 := (integrableOn_V_norm ξ hT).mul_const (2 / π)
    refine (h1.sub h2).congr_fun (fun z _ => ?_) measurableSet_closedBall
    dsimp [f]; ring
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun z : ℂ => ‖∑ j, (z - ξ j)⁻¹‖) := by fun_prop
    have h2 : Measurable (fun z : ℂ => Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
        Complex.arg (∏ i, (z - ξ i))) - 2 / π) :=
      ((Pk_continuous k).measurable.comp (measurable_phase k ξ)).sub measurable_const
    exact h1.mul h2
  change ∫ z in Metric.closedBall (0 : ℂ) T, f z = 0
  rw [setIntegral_congr_set hae,
    setIntegral_annulus_polar f le_rfl hT hf_meas (hf_int.congr_set_ae hae.symm)]
  have hinner : ∀ r ∈ Set.uIoc (0 : ℝ) T,
      r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
    intro r hr
    rw [Set.uIoc_of_le hT] at hr
    have hrpos : 0 < r := hr.1
    have hfeq : ∀ θ : ℝ, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (((n - k : ℕ) : ℝ) / r) * (Pk k (-(n : ℝ) * θ) - 2 / π) := by
      intro θ
      let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_ne : z ≠ 0 := by
        simp only [z, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero, or_false]
        exact hrpos.ne'
      have hV : ∑ j : Fin (n - k), (z - ξ j)⁻¹ = ((n - k : ℕ) : ℂ) * z⁻¹ := by
        simp_rw [hξ0, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hP : ∏ j : Fin (n - k), (z - ξ j) = z ^ (n - k) := by
        simp_rw [hξ0, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hnormV : ‖∑ j : Fin (n - k), (z - ξ j)⁻¹‖ = ((n - k : ℕ) : ℝ) / r := by
        rw [hV, norm_mul, Complex.norm_natCast, norm_inv, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hrpos.le, Complex.norm_exp_ofReal_mul_I, mul_one, div_eq_mul_inv]
      have harg_eq : Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i))) = Pk k (-(n : ℝ) * θ) := by
        rw [hV, hP]
        have hexpV : Complex.exp ((Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) : ℂ) * Complex.I) =
            Complex.exp ((-(θ : ℂ)) * Complex.I) := by
          have h1 := Complex.norm_mul_exp_arg_mul_I (((n - k : ℕ) : ℂ) * z⁻¹)
          have h2 : (‖((n - k : ℕ) : ℂ) * z⁻¹‖ : ℂ) = ((n - k : ℕ) : ℂ) * (r : ℂ)⁻¹ := by
            rw [norm_mul, Complex.norm_natCast, norm_inv, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hrpos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            push_cast; rfl
          have h3 : ((n - k : ℕ) : ℂ) * z⁻¹ =
              ((n - k : ℕ) : ℂ) * (r : ℂ)⁻¹ * Complex.exp ((-(θ : ℂ)) * Complex.I) := by
            simp only [z, mul_inv, ← Complex.exp_neg, neg_mul]
            ring
          rw [h2] at h1
          have hc : ((n - k : ℕ) : ℂ) * (r : ℂ)⁻¹ ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
              (inv_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne'))
          exact mul_left_cancel₀ hc (h1.trans h3)
        have hexpP : Complex.exp ((Complex.arg (z ^ (n - k)) : ℂ) * Complex.I) =
            Complex.exp ((((n - k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          have h1 := Complex.norm_mul_exp_arg_mul_I (z ^ (n - k))
          have h2 : (‖z ^ (n - k)‖ : ℂ) = (r : ℂ) ^ (n - k) := by
            rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            push_cast; rfl
          have h3 : z ^ (n - k) =
              (r : ℂ) ^ (n - k) * Complex.exp ((((n - k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
            simp only [z, mul_pow, ← Complex.exp_nat_mul]
            congr 2; ring
          rw [h2] at h1
          have hc : (r : ℂ) ^ (n - k) ≠ 0 :=
            pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hrpos.ne')
          exact mul_left_cancel₀ hc (h1.trans h3)
        have hexp_comb : Complex.exp
            ((((k : ℝ) * Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) -
              Complex.arg (z ^ (n - k)) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-(n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          have hL : Complex.exp
              ((((k : ℝ) * Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) -
                Complex.arg (z ^ (n - k)) : ℝ) : ℂ) * Complex.I) =
              (Complex.exp ((Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) : ℂ) * Complex.I)) ^ k *
                (Complex.exp ((Complex.arg (z ^ (n - k)) : ℂ) * Complex.I))⁻¹ := by
            rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [hL, hexpV, hexpP, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1
          have hn_eq : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
            exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n)
          push_cast
          linear_combination -θ * Complex.I * hn_eq
        rw [Complex.exp_eq_exp_iff_exists_int] at hexp_comb
        obtain ⟨l, hl⟩ := hexp_comb
        have hlR : (k : ℝ) * Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) - Complex.arg (z ^ (n - k)) =
            -(n : ℝ) * θ + (2 * l : ℤ) * π := by
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have hl2 : (((k : ℝ) * Complex.arg (((n - k : ℕ) : ℂ) * z⁻¹) -
              Complex.arg (z ^ (n - k)) : ℝ) : ℂ) =
              ((-(n : ℝ) * θ + (2 * l : ℤ) * π : ℝ) : ℂ) := by
            apply mul_right_cancel₀ hI
            rw [hl]
            push_cast
            ring
          exact Complex.ofReal_injective hl2
        rw [hlR]
        exact (Pk_periodic k hk).int_mul (2 * l) (-(n : ℝ) * θ)
      dsimp only [f]
      rw [hnormV, harg_eq]
    simp_rw [hfeq, intervalIntegral.integral_const_mul]
    have hPk_int : IntervalIntegrable (fun θ : ℝ => Pk k (-(n : ℝ) * θ)) volume (-π) π :=
      ((Pk_continuous k).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hPk_int intervalIntegrable_const]
    rw [integral_Pk_mul_neg_int k n hk (by omega), intervalIntegral.integral_const, smul_eq_mul]
    have h4 : (π - -π) * (2 / π) = 4 := by
      have hpi : π ≠ 0 := pi_pos.ne'
      field_simp [hpi]; ring
    rw [h4, sub_self, mul_zero, mul_zero]
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => hinner r hr)]
  simp

/- Module 4: Holomorphic disk bounds and Contour Shift -/

noncomputable def Bfun {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  ∏ i : Fin m, (1 - ξ i * t)

noncomputable def Afun {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ i : Fin m, (1 - ξ i * t)⁻¹

noncomputable def Sfun {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) : ℂ :=
  Complex.exp (Complex.log (Afun ξ t) / 2)

def schwarz (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  starRingEnd ℂ (f (starRingEnd ℂ t))

lemma hasDerivAt_schwarz {f : ℂ → ℂ} {d t : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ t)) :
    HasDerivAt (schwarz f) (starRingEnd ℂ d) t := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have hcont : Filter.Tendsto (fun w : ℂ => starRingEnd ℂ w) (nhds t) (nhds (starRingEnd ℂ t)) :=
    Complex.continuous_conj.continuousAt.tendsto
  have hcomp := hf.comp hcont
  refine hcomp.congr fun w => ?_
  dsimp only [Function.comp_def, schwarz]
  rw [← map_sub, Complex.norm_conj]
  congr 1
  simp only [smul_eq_mul]
  have h1 : starRingEnd ℂ (f (starRingEnd ℂ w)) - starRingEnd ℂ (f (starRingEnd ℂ t)) -
      (w - t) * starRingEnd ℂ d =
      starRingEnd ℂ (f (starRingEnd ℂ w) - f (starRingEnd ℂ t) -
        (starRingEnd ℂ w - starRingEnd ℂ t) * d) := by
    simp [map_sub, map_mul]
  rw [h1, Complex.norm_conj, map_sub]

lemma inv_sub_disk_bound {v : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hv : ‖v‖ ≤ p) :
    ‖(1 - v)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ ≤ p / (1 - p ^ 2) := by
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have h1v_ne : 1 - v ≠ 0 := by
    intro h
    have hv1 : v = 1 := by linear_combination -h
    rw [hv1, norm_one] at hv
    linarith
  have h1p2_ne : ((1 - p ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1p2.ne'
  have hdiff : (1 - v)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹ =
      (v - ((p ^ 2 : ℝ) : ℂ)) / ((1 - v) * ((1 - p ^ 2 : ℝ) : ℂ)) := by
    field_simp [h1v_ne, h1p2_ne]
    push_cast
    ring
  rw [hdiff, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1p2.le]
  rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr h1v_ne) h1p2) h1p2]
  have hnum : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ≤ p * ‖1 - v‖ := by
    have hsq : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ (p * ‖1 - v‖) ^ 2 := by
      have hL : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖v‖ ^ 2 - 2 * p ^ 2 * v.re + p ^ 4 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hvn : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        nlinarith [hvn]
      have hR : (p * ‖1 - v‖) ^ 2 = p ^ 2 * (1 - 2 * v.re + ‖v‖ ^ 2) := by
        rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hvn : ‖v‖ ^ 2 = v.re * v.re + v.im * v.im := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        nlinarith [hvn]
      rw [hL, hR]
      have hvp : ‖v‖ ^ 2 ≤ p ^ 2 := by nlinarith [norm_nonneg v]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg hp0 (norm_nonneg _))
  nlinarith

lemma Afun_disk_bound {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    ‖Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ ≤ p / (1 - p ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹ =
      (m : ℂ)⁻¹ * ∑ i : Fin m, ((1 - ξ i * t)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹) := by
    unfold Afun
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, inv_mul_cancel_left₀ hmC]
  rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
  calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, ((1 - ξ i * t)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹)‖
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖(1 - ξ i * t)⁻¹ - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (p / (1 - p ^ 2)) := by
        gcongr with i
        refine inv_sub_disk_bound hp0 hp1 ?_
        calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
          _ ≤ 1 * p := mul_le_mul (hξ i) ht (norm_nonneg t) zero_le_one
          _ = p := one_mul p
    _ = p / (1 - p ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm0]

lemma Afun_bounds {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    (1 + p)⁻¹ ≤ (Afun ξ t).re ∧ (1 + p)⁻¹ ≤ ‖Afun ξ t‖ ∧ ‖Afun ξ t‖ ≤ (1 - p)⁻¹ := by
  have hdisk := Afun_disk_bound hm hξ hp0 hp1 ht
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have h1mp : 0 < 1 - p := by linarith
  have h1pp : 0 < 1 + p := by linarith
  have hre : (1 + p)⁻¹ ≤ (Afun ξ t).re := by
    have h1 : |(Afun ξ t).re - (1 - p ^ 2)⁻¹| ≤ p / (1 - p ^ 2) := by
      have hsub : (Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹).re = (Afun ξ t).re - (1 - p ^ 2)⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.sub_re, Complex.ofReal_re]
      rw [← hsub]
      exact (Complex.abs_re_le_norm _).trans hdisk
    have h2 := (abs_le.mp h1).1
    have h3 : (1 - p ^ 2)⁻¹ - p / (1 - p ^ 2) = (1 + p)⁻¹ := by
      have hfac : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
      rw [hfac]; field_simp [h1mp.ne', h1pp.ne']
    linarith
  have hlow : (1 + p)⁻¹ ≤ ‖Afun ξ t‖ := hre.trans (Complex.re_le_norm _)
  have hup : ‖Afun ξ t‖ ≤ (1 - p)⁻¹ := by
    have htri : ‖Afun ξ t‖ ≤ ‖Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ + ‖((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ := by
      have := norm_add_le (Afun ξ t - ((1 - p ^ 2 : ℝ) : ℂ)⁻¹) ((1 - p ^ 2 : ℝ) : ℂ)⁻¹
      rwa [sub_add_cancel] at this
    have hnormc : ‖((1 - p ^ 2 : ℝ) : ℂ)⁻¹‖ = (1 - p ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h1p2.le]
    have h3 : p / (1 - p ^ 2) + (1 - p ^ 2)⁻¹ = (1 - p)⁻¹ := by
      have hfac : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
      rw [hfac]; field_simp [h1mp.ne', h1pp.ne']; ring
    linarith
  exact ⟨hre, hlow, hup⟩

lemma Bfun_bounds {m : ℕ} {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    (1 - p) ^ m ≤ ‖Bfun ξ t‖ ∧ ‖Bfun ξ t‖ ≤ (1 + p) ^ m := by
  unfold Bfun
  rw [norm_prod]
  constructor
  · calc (1 - p) ^ m = ∏ _i : Fin m, (1 - p) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin m, ‖1 - ξ i * t‖ := by
          refine Finset.prod_le_prod (fun _ _ => by linarith) (fun i _ => ?_)
          have h1 : ‖ξ i * t‖ ≤ p := by
            calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
              _ ≤ 1 * p := mul_le_mul (hξ i) ht (norm_nonneg t) zero_le_one
              _ = p := one_mul p
          have h2 := norm_sub_norm_le (1 : ℂ) (ξ i * t)
          rw [norm_one] at h2
          linarith
  · calc ∏ i : Fin m, ‖1 - ξ i * t‖
        ≤ ∏ _i : Fin m, (1 + p) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ?_)
          have h1 : ‖ξ i * t‖ ≤ p := by
            calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
              _ ≤ 1 * p := mul_le_mul (hξ i) ht (norm_nonneg t) zero_le_one
              _ = p := one_mul p
          calc ‖1 - ξ i * t‖ ≤ ‖(1 : ℂ)‖ + ‖ξ i * t‖ := norm_sub_le _ _
            _ = 1 + ‖ξ i * t‖ := by rw [norm_one]
            _ ≤ 1 + p := by linarith
      _ = (1 + p) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma Sfun_norm {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ < 1) :
    ‖Sfun ξ t‖ = Real.sqrt ‖Afun ξ t‖ := by
  have hre := (Afun_bounds hm hξ (norm_nonneg t) ht le_rfl).2.1
  have hpos : 0 < ‖Afun ξ t‖ := lt_of_lt_of_le (by positivity) hre
  unfold Sfun
  rw [Complex.norm_exp]
  have hre_log : (Complex.log (Afun ξ t) / 2).re = Real.log ‖Afun ξ t‖ / 2 := by
    simp [Complex.log_re]
  rw [hre_log, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
  ring_nf

lemma Sfun_mul_conj {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ < 1) :
    Sfun ξ t * starRingEnd ℂ (Sfun ξ t) = (‖Afun ξ t‖ : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Sfun_norm hm hξ ht,
    Real.sq_sqrt (norm_nonneg _)]

lemma differentiableOn_Bfun {m : ℕ} (ξ : Fin m → ℂ) :
    DifferentiableOn ℂ (Bfun ξ) (Metric.ball 0 1) := by
  unfold Bfun
  fun_prop

lemma differentiableOn_Afun {m : ℕ} {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) :
    DifferentiableOn ℂ (Afun ξ) (Metric.ball 0 1) := by
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  unfold Afun
  refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
  refine DifferentiableAt.fun_sum (fun i _ => ?_)
  have hne : 1 - ξ i * t ≠ 0 := by
    intro h
    have h1 : ‖ξ i * t‖ = 1 := by
      have : ξ i * t = 1 := by linear_combination -h
      rw [this, norm_one]
    have h2 : ‖ξ i * t‖ < 1 := by
      calc ‖ξ i * t‖ = ‖ξ i‖ * ‖t‖ := norm_mul _ _
        _ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right (hξ i) (norm_nonneg t)
        _ = ‖t‖ := one_mul _
        _ < 1 := ht
    linarith
  exact ((differentiableAt_const 1).sub ((differentiableAt_const (ξ i)).mul differentiableAt_id)).inv hne

lemma differentiableOn_Sfun {m : ℕ} (hm : 1 ≤ m) {ξ : Fin m → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) :
    DifferentiableOn ℂ (Sfun ξ) (Metric.ball 0 1) := by
  intro t ht
  have ht' : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hslit : Afun ξ t ∈ Complex.slitPlane := by
    left
    have hre := (Afun_bounds hm hξ (norm_nonneg t) ht' le_rfl).1
    exact lt_of_lt_of_le (by positivity) hre
  have hA : DifferentiableAt ℂ (Afun ξ) t :=
    (differentiableOn_Afun hξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht)
  have hlog : DifferentiableAt ℂ (fun w => Complex.log (Afun ξ w)) t :=
    (Complex.hasDerivAt_log hslit).differentiableAt.comp t hA
  exact ((hlog.div_const 2).cexp).differentiableWithinAt

lemma differentiableOn_schwarz {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (schwarz f) (Metric.ball 0 1) := by
  intro t ht
  have hct : starRingEnd ℂ t ∈ Metric.ball 0 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using ht
  have hd : DifferentiableAt ℂ f (starRingEnd ℂ t) :=
    hf.differentiableAt (Metric.isOpen_ball.mem_nhds hct)
  exact (hasDerivAt_schwarz hd.hasDerivAt).differentiableAt.differentiableWithinAt

lemma circle_mean_eq_of_differentiableOn_annulus {F : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a)
    (hF : DifferentiableOn ℂ F {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b})
    {R₁ R₂ : ℝ} (hR₁ : R₁ ∈ Set.Ioo a b) (hR₂ : R₂ ∈ Set.Ioo a b) :
    ∫ θ in (0 : ℝ)..(2 * π), F ((R₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * π), F ((R₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let U : Set ℂ := {ω : ℂ | a < ‖ω‖ ∧ ‖ω‖ < b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hderivF_cont : ContinuousOn (deriv F) U :=
    (hF.deriv hU_open).continuousOn
  let g : ℝ → ℂ := fun R =>
    ∫ θ in Set.Ioc (0 : ℝ) (2 * π), F ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg_deriv : ∀ R₀ ∈ Set.Ioo a b, HasDerivAt g 0 R₀ := by
    intro R₀ hR₀
    let δ : ℝ := min (R₀ - a) (b - R₀) / 2
    have hδ : 0 < δ := by
      have : 0 < min (R₀ - a) (b - R₀) := lt_min (by linarith [hR₀.1]) (by linarith [hR₀.2])
      dsimp [δ]; linarith
    let K : Set ℂ := {ω : ℂ | R₀ - δ ≤ ‖ω‖ ∧ ‖ω‖ ≤ R₀ + δ}
    have hKU : K ⊆ U := by
      intro ω hω
      have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
      have h2 : δ ≤ (b - R₀) / 2 := by dsimp [δ]; linarith [min_le_right (R₀ - a) (b - R₀)]
      exact ⟨by linarith [hω.1, hR₀.1], by linarith [hω.2, hR₀.2]⟩
    have hK_compact : IsCompact K := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (R₀ + δ)) ?_ ?_
      · exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      · intro ω hω; rw [Metric.mem_closedBall, dist_zero_right]; exact hω.2
    obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hderivF_cont.mono hKU)
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
    have hmemK : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ K := by
      intro x hx θ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hxpos : 0 < x := by
        have h1 : δ ≤ (R₀ - a) / 2 := by dsimp [δ]; linarith [min_le_left (R₀ - a) (b - R₀)]
        linarith [hR₀.1]
      have hnorm : ‖(x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = x := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hxpos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by rw [hnorm]; linarith, by rw [hnorm]; linarith⟩
    have hhasDeriv : ∀ x ∈ Metric.ball R₀ δ, ∀ θ : ℝ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) x := by
      intro x hx θ
      have hUmem : (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U := hKU (hmemK x hx θ)
      have hFd : HasDerivAt F (deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
      have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (Complex.exp ((θ : ℂ) * Complex.I))
      have hcomp2 := (hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
      exact hcomp2.congr_deriv (by
        change (ContinuousLinearMap.toSpanSingleton ℂ
          (deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (Complex.exp ((θ : ℂ) * Complex.I)) = _
        simp [ContinuousLinearMap.toSpanSingleton_apply])
    have hball_nhds : Metric.ball R₀ δ ∈ nhds R₀ := Metric.ball_mem_nhds R₀ hδ
    have hF_meas : ∀ᶠ (x : ℝ) in nhds R₀,
        AEStronglyMeasurable (fun θ : ℝ => F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      filter_upwards [hball_nhds] with x hx
      have hcont : Continuous (fun θ : ℝ => F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop) (fun θ => hKU (hmemK x hx θ))
      exact hcont.aestronglyMeasurable
    have hF_int : Integrable (fun θ : ℝ => F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        hF.continuousOn.comp_continuous (by fun_prop)
          (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ))
      exact hcont.integrableOn_Ioc
    have hF'_meas : AEStronglyMeasurable
        (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) μ := by
      have hcont : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      exact hcont.aestronglyMeasurable
    have h_bound : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        ‖Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ M := by
      refine ae_of_all _ fun θ x hx => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hM _ (hmemK x hx θ)
    have hbound_int : Integrable (fun _ : ℝ => M) μ :=
      continuous_const.integrableOn_Ioc
    have hdiff_ae : ∀ᵐ (θ : ℝ) ∂μ, ∀ x ∈ Metric.ball R₀ δ,
        HasDerivAt (fun r : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) x :=
      ae_of_all _ fun θ x hx => hhasDeriv x hx θ
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hF_meas hF_int
      hF'_meas h_bound hbound_int hdiff_ae).2
    have hzero : ∫ θ in Set.Ioc (0 : ℝ) (2 * π),
        Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      have hR0_pos : 0 < R₀ := lt_trans ha hR₀.1
      have hR0_ne : (R₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0_pos.ne'
      let G : ℝ → ℂ := fun θ =>
        (Complex.I * (R₀ : ℂ))⁻¹ * F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hGd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
          HasDerivAt G (Complex.exp ((θ : ℂ) * Complex.I) *
            deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
        intro θ _
        have hUmem : (R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ U :=
          hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)
        have hFd : HasDerivAt F (deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          (hF.differentiableAt (hU_open.mem_nhds hUmem)).hasDerivAt
        have hexp : HasDerivAt (fun t : ℝ => (R₀ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
            ((R₀ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
          have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
            have hc := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ h1
            exact hc.congr_deriv (by
              change (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((θ : ℂ) * Complex.I))) Complex.I = _
              simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm])
          exact h2.const_mul (R₀ : ℂ)
        have hcomp := ((hFd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hexp).const_mul (Complex.I * (R₀ : ℂ))⁻¹
        exact hcomp.congr_deriv (by
          change (Complex.I * (R₀ : ℂ))⁻¹ *
            ((ContinuousLinearMap.toSpanSingleton ℂ
              (deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
              ((R₀ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) = _
          simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          field_simp [hI, hR0_ne])
      have hcont_int : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) *
          deriv F ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (by fun_prop : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))).mul
          (hderivF_cont.comp_continuous (by fun_prop)
            (fun θ => hKU (hmemK R₀ (Metric.mem_ball_self hδ) θ)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
        (hcont_int.intervalIntegrable _ _)]
      simp only [G, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
      have hexp2pi : Complex.exp (2 * (π : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
      rw [show (2 : ℂ) * (π : ℂ) * Complex.I = 2 * (π : ℂ) * Complex.I from rfl, hexp2pi, sub_self]
    rw [hzero] at hmain
    exact hmain
  have hconst : g R₁ = g R₂ := by
    have hftc : ∫ _x in R₁..R₂, (0 : ℂ) = g R₂ - g R₁ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) intervalIntegrable_const
      have hx_in : x ∈ Set.Ioo a b := by
        rw [Set.uIcc] at hx
        exact ⟨lt_of_lt_of_le (lt_min hR₁.1 hR₂.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hR₁.2 hR₂.2)⟩
      exact hg_deriv x hx_in
    simp only [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm).symm
  simpa only [g, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] using hconst

lemma exp_two_arg_eq_div_conj {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (2 * (Complex.arg w : ℂ) * Complex.I) = w / starRingEnd ℂ w := by
  have h1 := Complex.norm_mul_exp_arg_mul_I w
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have hexp : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
    rw [eq_div_iff hn, mul_comm]; exact h1
  have hsq : Complex.exp (2 * (Complex.arg w : ℂ) * Complex.I) =
      (Complex.exp ((Complex.arg w : ℂ) * Complex.I)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq, hexp, div_pow]
  have hmul : w * starRingEnd ℂ w = (‖w‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [← hmul, sq, mul_div_mul_left _ _ hw]

lemma Cq_bound {n k q : ℕ} (_hk : 1 ≤ k) (hkn : k + 2 ≤ n) (_hq : 1 ≤ q)
    {ξ : Fin (n - k) → ℂ} (hξ : ∀ i, ‖ξ i‖ ≤ 1) {r : ℝ} (hr : 2 ≤ r) :
    ‖∫ θ in (-π)..π,
      (‖∑ j, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ : ℂ) *
        Complex.exp (2 * (q : ℂ) *
          (((k : ℝ) * Complex.arg (∑ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
            Complex.arg (∏ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)) : ℝ) : ℂ) *
          Complex.I)‖ ≤
      2 * π * (4 * ((n - k : ℕ) : ℝ) / r * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) := by
  let m := n - k
  have hm1 : 1 ≤ m := by omega
  have hnm : k + m = n := by omega
  have hrpos : 0 < r := by linarith
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Hplus : ℂ → ℂ := fun t => (Afun ξ t) ^ (k * q) * Sfun ξ t * (Bfun ξ t)⁻¹ ^ q
  let HminusS : ℂ → ℂ := fun t =>
    (schwarz (Afun ξ) t)⁻¹ ^ (k * q) * schwarz (Sfun ξ) t * (schwarz (Bfun ξ) t) ^ q
  let F : ℂ → ℂ := fun ω =>
    ω⁻¹ ^ (2 * n * q) * Hplus (1 / ((r : ℂ) * ω)) * HminusS (ω / (r : ℂ))
  have hF_diff : DifferentiableOn ℂ F {ω : ℂ | r⁻¹ < ‖ω‖ ∧ ‖ω‖ < r} := by
    intro ω hω
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans (inv_pos.mpr hrpos) hω.1))
    have ht1 : 1 / ((r : ℂ) * ω) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, one_div, norm_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le]
      rw [inv_lt_one_iff₀]; right
      have := (inv_lt_iff_one_lt_mul₀ hrpos).mp hω.1
      linarith
    have ht2 : ω / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le, div_lt_one hrpos]
      exact hω.2
    have hB_ne : Bfun ξ (1 / ((r : ℂ) * ω)) ≠ 0 := by
      have ht1' : ‖1 / ((r : ℂ) * ω)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht1
      have hbl := (Bfun_bounds hξ ht1' le_rfl).1
      have hpos : 0 < (1 - ‖1 / ((r : ℂ) * ω)‖) ^ m := pow_pos (by linarith) m
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos hbl))
    have hAs_ne : schwarz (Afun ξ) (ω / (r : ℂ)) ≠ 0 := by
      have ht2' : ‖starRingEnd ℂ (ω / (r : ℂ))‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using ht2
      have hal := (Afun_bounds hm1 hξ (norm_nonneg _) ht2' le_rfl).2.1
      have hpos : 0 < (1 + ‖starRingEnd ℂ (ω / (r : ℂ))‖)⁻¹ := by positivity
      have hne : Afun ξ (starRingEnd ℂ (ω / (r : ℂ))) ≠ 0 :=
        norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le hpos hal))
      dsimp only [schwarz]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hne
    have hHplus_at : DifferentiableAt ℂ Hplus (1 / ((r : ℂ) * ω)) := by
      have hA := (differentiableOn_Afun hξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht1)
      have hS := (differentiableOn_Sfun hm1 hξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht1)
      have hB := (differentiableOn_Bfun ξ).differentiableAt (Metric.isOpen_ball.mem_nhds ht1)
      exact ((hA.pow _).mul hS).mul ((hB.inv hB_ne).pow _)
    have hHminus_at : DifferentiableAt ℂ HminusS (ω / (r : ℂ)) := by
      have hA := (differentiableOn_schwarz (differentiableOn_Afun hξ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht2)
      have hS := (differentiableOn_schwarz (differentiableOn_Sfun hm1 hξ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht2)
      have hB := (differentiableOn_schwarz (differentiableOn_Bfun ξ)).differentiableAt
        (Metric.isOpen_ball.mem_nhds ht2)
      exact (((hA.inv hAs_ne).pow _).mul hS).mul (hB.pow _)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w⁻¹ ^ (2 * n * q)) ω :=
      (differentiableAt_id.inv hω_ne).pow _
    have h2 : DifferentiableAt ℂ (fun w : ℂ => 1 / ((r : ℂ) * w)) ω := by
      have : (r : ℂ) * ω ≠ 0 := mul_ne_zero hrC hω_ne
      exact (differentiableAt_const 1).div ((differentiableAt_const (r : ℂ)).mul differentiableAt_id) this
    have h3 : DifferentiableAt ℂ (fun w : ℂ => w / (r : ℂ)) ω :=
      differentiableAt_id.div_const (r : ℂ)
    exact ((h1.mul (hHplus_at.comp ω h2)).mul (hHminus_at.comp ω h3)).differentiableWithinAt
  have hEq_circle : ∀ θ : ℝ,
      (‖∑ j, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ : ℂ) *
        Complex.exp (2 * (q : ℂ) *
          (((k : ℝ) * Complex.arg (∑ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
            Complex.arg (∏ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)) : ℝ) : ℂ) *
          Complex.I) =
      ((m : ℂ) / (r : ℂ)) * F ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro θ
    set ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
    have hω_conj : starRingEnd ℂ ω = ω⁻¹ := by
      have hmul : ω * starRingEnd ℂ ω = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    set z : ℂ := (r : ℂ) * ω
    have hz_ne : z ≠ 0 := mul_ne_zero hrC hω_ne
    have ht_norm : ‖1 / z‖ < 1 := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        hω_norm, mul_one, inv_lt_one_iff₀]
      right; linarith
    have ht_conj : starRingEnd ℂ (1 / z) = ω / (r : ℂ) := by
      simp only [z, one_div, map_inv₀, map_mul, Complex.conj_ofReal, hω_conj]
      field_simp [hrC, hω_ne]
    have hV_eq : ∑ j : Fin m, (z - ξ j)⁻¹ = ((m : ℂ) / z) * Afun ξ (1 / z) := by
      unfold Afun
      have hterm : ∀ j : Fin m, (z - ξ j)⁻¹ = z⁻¹ * (1 - ξ j * (1 / z))⁻¹ := by
        intro j
        have : z - ξ j = z * (1 - ξ j * (1 / z)) := by field_simp [hz_ne]
        rw [this, mul_inv]
      simp_rw [hterm, ← Finset.mul_sum]
      dsimp only [m] at hmC ⊢
      field_simp [hmC, hz_ne]
    have hP_eq : ∏ j : Fin m, (z - ξ j) = z ^ m * Bfun ξ (1 / z) := by
      unfold Bfun
      have hterm : ∀ j : Fin m, z - ξ j = z * (1 - ξ j * (1 / z)) := by
        intro j; field_simp [hz_ne]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    have hA_ne : Afun ξ (1 / z) ≠ 0 := by
      have hal := (Afun_bounds hm1 hξ (norm_nonneg _) ht_norm le_rfl).2.1
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity) hal))
    have hB_ne : Bfun ξ (1 / z) ≠ 0 := by
      have hbl := (Bfun_bounds hξ ht_norm le_rfl).1
      exact norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (pow_pos (by linarith) m) hbl))
    have hV_ne : ∑ j : Fin m, (z - ξ j)⁻¹ ≠ 0 := by
      rw [hV_eq]; exact mul_ne_zero (div_ne_zero hmC hz_ne) hA_ne
    have hP_ne : ∏ j : Fin m, (z - ξ j) ≠ 0 := by
      rw [hP_eq]; exact mul_ne_zero (pow_ne_zero m hz_ne) hB_ne
    have hexp_split : Complex.exp (2 * (q : ℂ) *
        (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)) : ℝ) : ℂ) *
        Complex.I) =
        ((∑ i, (z - ξ i)⁻¹) / starRingEnd ℂ (∑ i, (z - ξ i)⁻¹)) ^ (k * q) *
          ((∏ i, (z - ξ i)) / starRingEnd ℂ (∏ i, (z - ξ i)))⁻¹ ^ q := by
      have h1 : Complex.exp (2 * (q : ℂ) *
          (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)) : ℝ) : ℂ) *
          Complex.I) =
          (Complex.exp (2 * (Complex.arg (∑ i, (z - ξ i)⁻¹) : ℂ) * Complex.I)) ^ (k * q) *
            ((Complex.exp (2 * (Complex.arg (∏ i, (z - ξ i)) : ℂ) * Complex.I))⁻¹) ^ q := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h1, exp_two_arg_eq_div_conj hV_ne, exp_two_arg_eq_div_conj hP_ne]
    rw [hexp_split]
    have hnormV : (‖∑ j : Fin m, (z - ξ j)⁻¹‖ : ℂ) =
        ((m : ℂ) / (r : ℂ)) * (Sfun ξ (1 / z) * schwarz (Sfun ξ) (ω / (r : ℂ))) := by
      rw [hV_eq, norm_mul, norm_div, Complex.norm_natCast, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrpos.le, hω_norm, mul_one]
      push_cast
      rw [← Sfun_mul_conj hm1 hξ ht_norm]
      have hSconj : starRingEnd ℂ (Sfun ξ (1 / z)) = schwarz (Sfun ξ) (ω / (r : ℂ)) := by
        dsimp only [schwarz]
        rw [← ht_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [hSconj]
    have hVdiv : (∑ j : Fin m, (z - ξ j)⁻¹) / starRingEnd ℂ (∑ j : Fin m, (z - ξ j)⁻¹) =
        ω⁻¹ ^ 2 * (Afun ξ (1 / z) * (schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹) := by
      rw [hV_eq]
      have hAconj : starRingEnd ℂ (Afun ξ (1 / z)) = schwarz (Afun ξ) (ω / (r : ℂ)) := by
        dsimp only [schwarz]; rw [← ht_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp only [z, map_mul, map_div₀, map_natCast, Complex.conj_ofReal, hω_conj, hAconj]
      field_simp [hmC, hrC, hω_ne]
    have hPdiv : ((∏ j : Fin m, (z - ξ j)) / starRingEnd ℂ (∏ j : Fin m, (z - ξ j)))⁻¹ =
        (ω⁻¹ ^ (2 * m)) * ((Bfun ξ (1 / z))⁻¹ * schwarz (Bfun ξ) (ω / (r : ℂ))) := by
      rw [hP_eq]
      have hBconj : starRingEnd ℂ (Bfun ξ (1 / z)) = schwarz (Bfun ξ) (ω / (r : ℂ)) := by
        dsimp only [schwarz]; rw [← ht_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp only [z, map_mul, map_pow, Complex.conj_ofReal, hω_conj, hBconj]
      have h1 : ((r : ℂ) * ω) ^ m = (r : ℂ) ^ m * ω ^ m := mul_pow _ _ _
      have h2 : ((r : ℂ) * ω⁻¹) ^ m = (r : ℂ) ^ m * ω⁻¹ ^ m := mul_pow _ _ _
      rw [h1, h2, pow_mul, sq]
      field_simp [hrC, hω_ne, hB_ne]
      simp only [div_pow, one_pow, ← pow_mul]
      field_simp [hω_ne]
      rw [← pow_mul, mul_comm m 2]
      ring
    rw [hnormV, hVdiv, hPdiv]
    simp only [F, Hplus, HminusS, Complex.ofReal_one, one_mul, z]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hexp_ω : ω⁻¹ ^ (2 * (k * q)) * ω⁻¹ ^ (2 * m * q) = ω⁻¹ ^ (2 * n * q) := by
      rw [← pow_add]
      congr 1
      have : 2 * (k * q) + 2 * m * q = 2 * (k + m) * q := by ring
      rw [this, hnm]
    calc ((m : ℂ) / (r : ℂ)) * (Sfun ξ (1 / ((r : ℂ) * ω)) * schwarz (Sfun ξ) (ω / (r : ℂ))) *
          (ω⁻¹ ^ (2 * (k * q)) * (Afun ξ (1 / ((r : ℂ) * ω)) ^ (k * q) *
              (schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹ ^ (k * q)) *
            (ω⁻¹ ^ (2 * m * q) * ((Bfun ξ (1 / ((r : ℂ) * ω)))⁻¹ ^ q *
              schwarz (Bfun ξ) (ω / (r : ℂ)) ^ q)))
        = ((m : ℂ) / (r : ℂ)) *
            ((ω⁻¹ ^ (2 * (k * q)) * ω⁻¹ ^ (2 * m * q)) *
              (Afun ξ (1 / ((r : ℂ) * ω)) ^ (k * q) * Sfun ξ (1 / ((r : ℂ) * ω)) *
                (Bfun ξ (1 / ((r : ℂ) * ω)))⁻¹ ^ q) *
              ((schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹ ^ (k * q) * schwarz (Sfun ξ) (ω / (r : ℂ)) *
                schwarz (Bfun ξ) (ω / (r : ℂ)) ^ q)) := by ring
      _ = ((m : ℂ) / (r : ℂ)) *
            (ω⁻¹ ^ (2 * n * q) *
              (Afun ξ (1 / ((r : ℂ) * ω)) ^ (k * q) * Sfun ξ (1 / ((r : ℂ) * ω)) *
                (Bfun ξ (1 / ((r : ℂ) * ω)))⁻¹ ^ q) *
              ((schwarz (Afun ξ) (ω / (r : ℂ)))⁻¹ ^ (k * q) * schwarz (Sfun ξ) (ω / (r : ℂ)) *
                schwarz (Bfun ξ) (ω / (r : ℂ)) ^ q)) := by rw [hexp_ω]
  simp_rw [hEq_circle, intervalIntegral.integral_const_mul]
  have hper : Function.Periodic (fun θ : ℝ => F ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (2 * π) := by
    intro θ
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift_int : ∫ θ in (-π)..π, F ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * π), F ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have := hper.intervalIntegral_add_eq (-π) 0
    have h1 : -π + 2 * π = π := by ring
    have h2 : (0 : ℝ) + 2 * π = 2 * π := by ring
    rw [h1, h2] at this
    exact this
  rw [hshift_int]
  set c : ℝ := 9 / 10
  have hR1 : (1 : ℝ) ∈ Set.Ioo r⁻¹ r := by
    refine ⟨?_, by linarith⟩
    rw [inv_lt_one_iff₀]; right; linarith
  have hR2 : c * r ∈ Set.Ioo r⁻¹ r := by
    refine ⟨?_, by dsimp [c]; linarith⟩
    have : r⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    have : 1 < c * r := by dsimp [c]; linarith
    linarith
  rw [circle_mean_eq_of_differentiableOn_annulus (inv_pos.mpr hrpos) hF_diff hR1 hR2]
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
  have hF_bd : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * π),
      ‖F (((c * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
    intro θ _
    set ω : ℂ := ((c * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hcr_pos : 0 < c * r := by dsimp [c]; linarith
    have hω_norm : ‖ω‖ = c * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcr_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    set p1 : ℝ := (c * r ^ 2)⁻¹
    have hp1_nonneg : 0 ≤ p1 := by dsimp [p1, c]; positivity
    have hp1_le : p1 ≤ 5 / 18 := by
      dsimp [p1, c]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    have hp1_lt1 : p1 < 1 := by linarith
    have ht1_norm : ‖1 / ((r : ℂ) * ω)‖ = p1 := by
      rw [one_div, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrpos.le, hω_norm]
      dsimp [p1]; ring_nf
    have ht2_norm : ‖starRingEnd ℂ (ω / (r : ℂ))‖ = c := by
      rw [Complex.norm_conj, norm_div, hω_norm, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
      field_simp [hrpos.ne']
    have hA1 := (Afun_bounds hm1 hξ hp1_nonneg hp1_lt1 ht1_norm.le).2.2
    have hB1 := (Bfun_bounds hξ hp1_lt1 ht1_norm.le).1
    have hS1 : ‖Sfun ξ (1 / ((r : ℂ) * ω))‖ ≤ (Real.sqrt (1 - p1))⁻¹ := by
      rw [Sfun_norm hm1 hξ (by rw [ht1_norm]; exact hp1_lt1), ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hA1
    have hA2_low := (Afun_bounds hm1 hξ (by dsimp [c]; norm_num) (by dsimp [c]; norm_num) ht2_norm.le).2.1
    have hA2_up := (Afun_bounds hm1 hξ (by dsimp [c]; norm_num) (by dsimp [c]; norm_num) ht2_norm.le).2.2
    have hB2 := (Bfun_bounds hξ (by dsimp [c]; norm_num) ht2_norm.le).2
    have hS2 : ‖schwarz (Sfun ξ) (ω / (r : ℂ))‖ ≤ (Real.sqrt (1 - c))⁻¹ := by
      dsimp only [schwarz]
      rw [Complex.norm_conj, Sfun_norm hm1 hξ (by rw [ht2_norm]; dsimp [c]; norm_num), ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hA2_up
    have hHp_bd : ‖Hplus (1 / ((r : ℂ) * ω))‖ ≤
        (Real.sqrt (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (n * q) := by
      dsimp only [Hplus]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
      have h1 : ‖Afun ξ (1 / ((r : ℂ) * ω))‖ ^ (k * q) ≤ ((1 - p1)⁻¹) ^ (k * q) :=
        pow_le_pow_left₀ (norm_nonneg _) hA1 _
      have h2 : ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ^ q ≤ ((1 - p1)⁻¹) ^ (m * q) := by
        have hinv : ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ≤ ((1 - p1) ^ m)⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) m) hB1
        calc ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ^ q
            ≤ (((1 - p1) ^ m)⁻¹) ^ q := pow_le_pow_left₀ (by positivity) hinv _
          _ = ((1 - p1)⁻¹) ^ (m * q) := by rw [← inv_pow, ← pow_mul, inv_pow]
      calc ‖Afun ξ (1 / ((r : ℂ) * ω))‖ ^ (k * q) * ‖Sfun ξ (1 / ((r : ℂ) * ω))‖ *
            ‖Bfun ξ (1 / ((r : ℂ) * ω))‖⁻¹ ^ q
          ≤ ((1 - p1)⁻¹) ^ (k * q) * (Real.sqrt (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (m * q) := by
            gcongr
        _ = (Real.sqrt (1 - p1))⁻¹ * (((1 - p1)⁻¹) ^ (k * q) * ((1 - p1)⁻¹) ^ (m * q)) := by ring
        _ = (Real.sqrt (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (n * q) := by
            rw [← pow_add, ← add_mul, hnm]
    have hHm_bd : ‖HminusS (ω / (r : ℂ))‖ ≤
        (Real.sqrt (1 - c))⁻¹ * (1 + c) ^ (n * q) := by
      dsimp only [HminusS, schwarz]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_conj,
        Complex.norm_conj, Complex.norm_conj]
      have h1 : ‖Afun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖⁻¹ ^ (k * q) ≤ (1 + c) ^ (k * q) := by
        have hinv : ‖Afun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖⁻¹ ≤ 1 + c := by
          have := inv_anti₀ (by dsimp [c]; positivity : (0 : ℝ) < (1 + c)⁻¹) hA2_low
          rwa [inv_inv] at this
        exact pow_le_pow_left₀ (by positivity) hinv _
      have h2 : ‖Bfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ^ q ≤ (1 + c) ^ (m * q) := by
        calc ‖Bfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ^ q
            ≤ ((1 + c) ^ m) ^ q := pow_le_pow_left₀ (norm_nonneg _) hB2 _
          _ = (1 + c) ^ (m * q) := by rw [← pow_mul]
      have hS2' : ‖Sfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ≤ (Real.sqrt (1 - c))⁻¹ := by
        simpa [schwarz, Complex.norm_conj] using hS2
      calc ‖Afun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖⁻¹ ^ (k * q) *
            ‖Sfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ *
            ‖Bfun ξ (starRingEnd ℂ (ω / (r : ℂ)))‖ ^ q
          ≤ (1 + c) ^ (k * q) * (Real.sqrt (1 - c))⁻¹ * (1 + c) ^ (m * q) := by gcongr
        _ = (Real.sqrt (1 - c))⁻¹ * ((1 + c) ^ (k * q) * (1 + c) ^ (m * q)) := by ring
        _ = (Real.sqrt (1 - c))⁻¹ * (1 + c) ^ (n * q) := by rw [← pow_add, ← add_mul, hnm]
    have hsqrt_le : (Real.sqrt (1 - p1))⁻¹ * (Real.sqrt (1 - c))⁻¹ ≤ 4 := by
      rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
      have hprod : (1 / 16 : ℝ) ≤ (1 - p1) * (1 - c) := by
        have : 13 / 18 ≤ 1 - p1 := by linarith
        dsimp [c]; nlinarith
      have hsq : (1 / 4 : ℝ) ≤ Real.sqrt ((1 - p1) * (1 - c)) := by
        calc (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by norm_num
          _ ≤ Real.sqrt ((1 - p1) * (1 - c)) := Real.sqrt_le_sqrt hprod
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq
      have h4 : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
      linarith [hinv, h4]
    have hbase_le : (c * r)⁻¹ ^ 2 * (1 - p1)⁻¹ * (1 + c) ≤ (95 / 117 : ℝ) * (2 / r) ^ 2 := by
      have hden : 0 < c ^ 2 * r ^ 2 - c := by dsimp [c]; nlinarith
      have heq : (c * r)⁻¹ ^ 2 * (1 - p1)⁻¹ * (1 + c) = (1 + c) / (c ^ 2 * r ^ 2 - c) := by
        dsimp [p1]
        have hc0 : c ≠ 0 := by dsimp [c]; norm_num
        have h1mp1 : 1 - (c * r ^ 2)⁻¹ ≠ 0 := by linarith
        field_simp [hc0, hrpos.ne', h1mp1, hden.ne']
      rw [heq]
      have hR : (95 / 117 : ℝ) * (2 / r) ^ 2 = 380 / (117 * r ^ 2) := by ring
      rw [hR, div_le_div_iff₀ hden (by positivity)]
      dsimp [c]
      nlinarith
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, norm_inv, hω_norm]
    calc (c * r)⁻¹ ^ (2 * n * q) * ‖Hplus (1 / ((r : ℂ) * ω))‖ * ‖HminusS (ω / (r : ℂ))‖
        ≤ (c * r)⁻¹ ^ (2 * n * q) * ((Real.sqrt (1 - p1))⁻¹ * ((1 - p1)⁻¹) ^ (n * q)) *
            ((Real.sqrt (1 - c))⁻¹ * (1 + c) ^ (n * q)) := by gcongr
      _ = ((Real.sqrt (1 - p1))⁻¹ * (Real.sqrt (1 - c))⁻¹) *
            (((c * r)⁻¹ ^ 2 * (1 - p1)⁻¹ * (1 + c)) ^ (n * q)) := by
          rw [mul_pow, mul_pow, ← pow_mul, show 2 * (n * q) = 2 * n * q by ring]
          ring
      _ ≤ 4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
          gcongr
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π)
    (f := fun θ : ℝ => F (((c * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    (C := 4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) hF_bd
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hint_norm
  calc (m : ℝ) / r * ‖∫ θ in (0 : ℝ)..(2 * π), F (((c * r : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
      ≤ (m : ℝ) / r * (4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) * (2 * π)) := by gcongr
    _ = 2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) := by ring

/- Module 5: Putting Step 2 + Step 3 together -/

lemma outer_circle_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {ξ : Fin (n - k) → ℂ} {R : ℝ} (hR : 0 < R) (hξ : ∀ i, ‖ξ i‖ ≤ R)
    {r : ℝ} (hr : 2 * R < r) :
    ∫ θ in (-π)..π,
      ‖∑ j, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
          Complex.arg (∏ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i))) - 2 / π) ≤
      ∑' q : ℕ, (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
        (2 * π * (4 * ((n - k : ℕ) : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
  let ξ' : Fin (n - k) → ℂ := fun i => ξ i / (R : ℂ)
  have hξ' : ∀ i, ‖ξ' i‖ ≤ 1 := by
    intro i
    dsimp [ξ']
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
    exact hξ i
  set r' : ℝ := r / R
  have hr' : 2 ≤ r' := by
    dsimp [r']
    rw [le_div_iff₀ hR]
    linarith
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let m := n - k
  have hscale : ∀ θ : ℝ,
      ‖∑ j, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i)⁻¹) -
          Complex.arg (∏ i, ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ i))) - 2 / π) =
      R⁻¹ * (‖∑ j, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' i)⁻¹) -
          Complex.arg (∏ i, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' i))) - 2 / π)) := by
    intro θ
    set w : ℂ := (r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hRw : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = (R : ℂ) * w := by
      simp only [w, r', Complex.ofReal_div]
      field_simp [hR_ne]
    have hV : ∑ j : Fin m, ((R : ℂ) * w - ξ j)⁻¹ = (R : ℂ)⁻¹ * ∑ j : Fin m, (w - ξ' j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [ξ']
      have : (R : ℂ) * w - ξ j = (R : ℂ) * (w - ξ j / (R : ℂ)) := by field_simp [hR_ne]
      rw [this, mul_inv]
    have hP : ∏ j : Fin m, ((R : ℂ) * w - ξ j) = ((R ^ m : ℝ) : ℂ) * ∏ j : Fin m, (w - ξ' j) := by
      have hterm : ∀ j : Fin m, (R : ℂ) * w - ξ j = (R : ℂ) * (w - ξ' j) := by
        intro j; dsimp [ξ']; field_simp [hR_ne]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    rw [hRw, hV, hP]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [show (R : ℂ)⁻¹ = ((R⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.arg_real_mul _ (inv_pos.mpr hR), Complex.arg_real_mul _ (pow_pos hR m)]
    ring
  simp_rw [hscale, intervalIntegral.integral_const_mul]
  let V' : ℝ → ℂ := fun θ => ∑ j : Fin m, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j)⁻¹
  let P' : ℝ → ℂ := fun θ => ∏ j : Fin m, ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j)
  let v' : ℝ → ℝ := fun θ => (k : ℝ) * Complex.arg (V' θ) - Complex.arg (P' θ)
  have hV'_bd : ∀ θ : ℝ, ‖V' θ‖ ≤ (m : ℝ) := by
    intro θ
    calc ‖V' θ‖ ≤ ∑ j : Fin m, ‖((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j)⁻¹‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_inv]
          have h1 : 1 ≤ ‖(r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ' j‖ := by
            have hnorm : ‖(r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r' := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
                Complex.norm_exp_ofReal_mul_I, mul_one]
            have htri := norm_sub_norm_le ((r' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (ξ' j)
            rw [hnorm] at htri
            linarith [hξ' j]
          exact inv_le_one_of_one_le₀ h1
      _ = (m : ℝ) := by simp
  let term : ℕ → ℝ → ℝ := fun q θ =>
    ‖V' θ‖ * (-(4 / π) * (Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ) /
      (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
  have htsum_pt : ∀ θ : ℝ, ‖V' θ‖ * (Pk k (v' θ) - 2 / π) = ∑' q : ℕ, term q θ := by
    intro θ
    exact ((Pk_hasSum_fourier k hk (v' θ)).mul_left ‖V' θ‖).tsum_eq.symm
  have hterm_meas : ∀ q : ℕ, Measurable (term q) := by
    intro q
    have hV'm : Measurable V' := by unfold V'; fun_prop
    have hP'm : Measurable P' := by unfold P'; fun_prop
    have hv'm : Measurable v' :=
      (measurable_const.mul (Complex.measurable_arg.comp hV'm)).sub (Complex.measurable_arg.comp hP'm)
    have hcos : Measurable (fun θ => Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) :=
      Real.continuous_cos.measurable.comp (measurable_const.mul hv'm)
    exact (continuous_norm.measurable.comp hV'm).mul
      (measurable_const.mul (hcos.div measurable_const))
  have hterm_bound : ∀ q : ℕ, ∀ θ : ℝ, ‖term q θ‖ ≤
      (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    intro q θ
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
      exact_mod_cast this
    have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < 4 / π),
      abs_div, abs_of_pos hden]
    calc ‖V' θ‖ * (4 / π * (|Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)| /
          (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
        ≤ (m : ℝ) * (4 / π * (1 / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
          gcongr
          · exact hV'_bd θ
          · exact Real.abs_cos_le_one _
      _ = (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) := by ring
  have hterm_int : ∀ q : ℕ, IntervalIntegrable (term q) volume (-π) π := by
    intro q
    refine IntervalIntegrable.mono_fun' (g := fun _ =>
        (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))
      intervalIntegrable_const (hterm_meas q).aestronglyMeasurable
      (ae_of_all _ fun θ => hterm_bound q θ)
  have hsum_int : Summable (fun q : ℕ => ∫ θ in Set.Ioc (-π) π, ‖term q θ‖) := by
    have hbd_sum : Summable (fun q : ℕ =>
        (2 * π) * ((m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)))) :=
      ((beta_hasSum k hk).summable.mul_left (m : ℝ)).mul_left (2 * π)
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg (fun _ => norm_nonneg _)) ?_ hbd_sum
    intro q
    calc ∫ θ in Set.Ioc (-π) π, ‖term q θ‖
        ≤ ∫ _ in Set.Ioc (-π) π,
            (m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
          refine setIntegral_mono_on (hterm_int q).norm.1 (continuous_const.integrableOn_Ioc)
            measurableSet_Ioc (fun θ _ => hterm_bound q θ)
      _ = (2 * π) * ((m : ℝ) * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith [pi_pos])]
          ring
  have hswap : ∫ θ in (-π)..π, ‖V' θ‖ * (Pk k (v' θ) - 2 / π) =
      ∑' q : ℕ, ∫ θ in (-π)..π, term q θ := by
    simp_rw [htsum_pt, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
    exact integral_tsum (fun q => (hterm_meas q).aestronglyMeasurable)
      (by
        have : ∑' q : ℕ, ∫⁻ θ in Set.Ioc (-π) π, ‖term q θ‖ₑ =
            ∑' q : ℕ, ENNReal.ofReal (∫ θ in Set.Ioc (-π) π, ‖term q θ‖) := by
          congr 1; ext q
          exact (ofReal_integral_norm_eq_lintegral_enorm (hterm_int q).1).symm
        rw [this, ← ENNReal.ofReal_tsum_of_nonneg (fun q => integral_nonneg (fun _ => norm_nonneg _)) hsum_int]
        exact ENNReal.ofReal_ne_top)
  change R⁻¹ * (∫ θ in (-π)..π, ‖V' θ‖ * (Pk k (v' θ) - 2 / π)) ≤ _
  rw [hswap, ← tsum_mul_left]
  have hq_le : ∀ q : ℕ,
      R⁻¹ * (∫ θ in (-π)..π, term q θ) ≤
        (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
          (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
    intro q
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
      exact_mod_cast this
    have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hpull : ∫ θ in (-π)..π, term q θ =
        -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
          ∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ) := by
      have hterm_eq : ∀ θ : ℝ, term q θ =
          -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) := by
        intro θ; dsimp only [term]; ring
      simp_rw [hterm_eq, intervalIntegral.integral_const_mul]
    rw [hpull]
    have hcos_le : |∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)| ≤
        2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1))) := by
      have hre : (∫ θ in (-π)..π, (‖V' θ‖ : ℂ) *
          Complex.exp (2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I)).re =
          ∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ) := by
        have hintC : IntervalIntegrable
            (fun θ : ℝ => (‖V' θ‖ : ℂ) * Complex.exp (2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I))
            volume (-π) π := by
          have hV'm : Measurable V' := by unfold V'; fun_prop
          have hP'm : Measurable P' := by unfold P'; fun_prop
          have hv'm : Measurable v' :=
            (measurable_const.mul (Complex.measurable_arg.comp hV'm)).sub
              (Complex.measurable_arg.comp hP'm)
          have hmeasC : Measurable (fun θ : ℝ =>
              (‖V' θ‖ : ℂ) * Complex.exp (2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I)) :=
            (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hV'm)).mul
              (Complex.continuous_exp.measurable.comp
                ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hv'm)).mul
                  measurable_const))
          refine IntervalIntegrable.mono_fun' (g := fun _ => (m : ℝ)) intervalIntegrable_const
            hmeasC.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            show 2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I =
              ((2 * ((q + 1 : ℕ) : ℝ) * v' θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hV'_bd θ
        rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hintC]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [Complex.reCLM_apply,
          show 2 * ((q + 1 : ℕ) : ℂ) * (v' θ : ℂ) * Complex.I =
            ((2 * ((q + 1 : ℕ) : ℝ) * v' θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero, mul_one]
      rw [← hre]
      exact (Complex.abs_re_le_norm _).trans (Cq_bound hk hkn (Nat.succ_pos q) hξ' hr')
    have hcoeff_pos : 0 ≤ (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) := by positivity
    have hneg_le : -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
        (∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) ≤
        (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
          (2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1)))) := by
      have h1 : -(∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)) ≤
          |∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)| := neg_le_abs _
      calc -((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ))
          = (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
              (-(∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ))) := by ring
        _ ≤ (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
              (2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1)))) := by
            gcongr; exact h1.trans hcos_le
    calc R⁻¹ * (-((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (∫ θ in (-π)..π, ‖V' θ‖ * Real.cos (2 * ((q + 1 : ℕ) : ℝ) * v' θ)))
        ≤ R⁻¹ * ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r' * ((95 / 117 : ℝ) * (2 / r') ^ 2) ^ (n * (q + 1))))) := by
          gcongr
      _ = (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
          have h2r : 2 / r' = 2 * R / r := by dsimp [r']; field_simp [hR.ne', (by linarith : r ≠ 0)]
          have hmr : R⁻¹ * (4 * (m : ℝ) / r') = 4 * (m : ℝ) / r := by
            dsimp [r']; field_simp [hR.ne', (by linarith : r ≠ 0)]
          rw [h2r]
          linear_combination ((4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)) *
            (2 * π) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) * hmr
  have hsumL : Summable (fun q : ℕ => R⁻¹ * ∫ θ in (-π)..π, term q θ) := by
    have h1 : Summable (fun q : ℕ => ∫ θ in (-π)..π, term q θ) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hsum_int
      intro q
      rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
      exact norm_integral_le_integral_norm _
    exact h1.mul_left R⁻¹
  have hsumR : Summable (fun q : ℕ =>
      (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
        (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1))))) := by
    have hconst : Summable (fun q : ℕ =>
        (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
          (2 * π * (4 * (m : ℝ) / r))) :=
      (beta_hasSum k hk).summable.mul_right _
    refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hconst
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
        exact_mod_cast this
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
        exact_mod_cast this
      have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      have hrpos : 0 < r := by linarith
      positivity
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
        exact_mod_cast this
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
        exact_mod_cast this
      have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      have hrpos : 0 < r := by linarith
      have hpow_le : ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        have h2Rr : 2 * R / r ≤ 1 := (div_le_one hrpos).mpr hr.le
        have hsq : (2 * R / r) ^ 2 ≤ 1 := by nlinarith [div_nonneg (by linarith : 0 ≤ 2 * R) hrpos.le]
        nlinarith
      calc (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1))))
          ≤ (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r * 1)) := by gcongr
        _ = (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1) *
            (2 * π * (4 * (m : ℝ) / r)) := by ring
  exact Summable.tsum_le_tsum hq_le hsumL hsumR

lemma H3_outer_annulus {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n)
    {ξ : Fin (n - k) → ℂ} {R : ℝ} (hR : 0 < R) (hξ : ∀ i, ‖ξ i‖ ≤ R)
    {T : ℝ} (hT : 2 * R < T) :
    1 / 2 * (∫ z in {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T},
      ‖∑ j, (z - ξ j)⁻¹‖ *
        (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i))) - 2 / π)) ≤
      R * (2 * π * ((n - k : ℕ) : ℝ) *
        (4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
          (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
  let m := n - k
  let f : ℂ → ℝ := fun z =>
    ‖∑ j, (z - ξ j)⁻¹‖ *
      (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i))) - 2 / π)
  have hfm : Measurable f := by
    have h1 : Measurable (fun z : ℂ => ‖∑ j, (z - ξ j)⁻¹‖) := by fun_prop
    have h2 : Measurable (fun z : ℂ => Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
        Complex.arg (∏ i, (z - ξ i))) - 2 / π) :=
      ((Pk_continuous k).measurable.comp (measurable_phase k ξ)).sub measurable_const
    exact h1.mul h2
  have hf_int_ball : IntegrableOn f (Metric.closedBall (0 : ℂ) T) volume := by
    have h1 := integrableOn_V_mul_Pk k hk ξ (by linarith)
    have h2 := (integrableOn_V_norm ξ (by linarith)).mul_const (2 / π)
    refine (h1.sub h2).congr_fun (fun z _ => ?_) measurableSet_closedBall
    dsimp [f]; ring
  have hf_int : IntegrableOn f {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} volume :=
    hf_int_ball.mono_set (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2)
  change 1 / 2 * (∫ z in {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T}, f z) ≤ _
  rw [setIntegral_annulus_polar f (by linarith) hT.le hfm hf_int]
  let c_q : ℕ → ℝ := fun q => (4 / π) / (4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1)
  let G : ℕ → ℝ → ℝ := fun q r =>
    c_q q * (8 * π * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))
  have hc_pos : ∀ q : ℕ, 0 < c_q q := by
    intro q
    dsimp [c_q]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ k ^ 2 := by nlinarith
      exact_mod_cast this
    have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℕ) ≤ (q + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos q)
      exact_mod_cast this
    have hden : 0 < 4 * (k : ℝ) ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hpt : ∀ r ∈ Set.Ioc (2 * R) T,
      r * (∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ≤ ∑' q : ℕ, G q r := by
    intro r hr
    have hrpos : 0 < r := lt_trans (by linarith) hr.1
    calc r * (∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        ≤ r * ∑' q : ℕ, c_q q *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))) := by
          gcongr
          exact outer_circle_bound hk hkn hR hξ hr.1
      _ = ∑' q : ℕ, r * (c_q q *
            (2 * π * (4 * (m : ℝ) / r * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1))))) :=
          tsum_mul_left.symm
      _ = ∑' q : ℕ, G q r := by
          congr 1; ext q; dsimp [G]; field_simp [hrpos.ne']; ring
  have hG_int_bound : ∀ q : ℕ,
      ∫ r in (2 * R)..T, G q r ≤
        c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
    intro q
    let N : ℕ := 2 * (n * (q + 1))
    have hN_cast : (N : ℝ) = 2 * (n : ℝ) * ((q + 1 : ℕ) : ℝ) := by
      dsimp [N]; push_cast; ring
    have hpow_int : ∫ r in (2 * R)..T, (r : ℝ) ^ (-(N : ℤ)) ≤
        (2 * R) ^ (1 - (N : ℤ)) / ((N : ℝ) - 1) := by
      have hne : -(N : ℤ) ≠ -1 := by dsimp [N]; omega
      have h0 : (0 : ℝ) ∉ Set.uIcc (2 * R) T := by
        rw [Set.uIcc_of_le hT.le, Set.mem_Icc]
        intro h; linarith
      rw [integral_zpow (Or.inr ⟨hne, h0⟩)]
      have hexp_eq : -(N : ℤ) + 1 = 1 - (N : ℤ) := by omega
      rw [hexp_eq, Int.cast_neg, Int.cast_natCast, show -(N : ℝ) + 1 = -((N : ℝ) - 1) by ring]
      have hden_pos : 0 < (N : ℝ) - 1 := by
        rw [hN_cast]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
        nlinarith
      have hTpow : 0 ≤ T ^ (1 - (N : ℤ)) := zpow_nonneg (by linarith) _
      rw [div_neg, neg_le_iff_add_nonneg]
      have : (T ^ (1 - (N : ℤ)) - (2 * R) ^ (1 - (N : ℤ))) / ((N : ℝ) - 1) +
          (2 * R) ^ (1 - (N : ℤ)) / ((N : ℝ) - 1) =
          T ^ (1 - (N : ℤ)) / ((N : ℝ) - 1) := by
        rw [← add_div, sub_add_cancel]
      rw [add_comm, this]
      exact div_nonneg hTpow hden_pos.le
    have hG_eq : ∀ r ∈ Set.uIcc (2 * R) T, G q r =
        (c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) * (2 * R) ^ N) *
          r ^ (-(N : ℤ)) := by
      intro r hr
      rw [Set.uIcc_of_le hT.le] at hr
      dsimp only [G, N]
      rw [mul_pow, ← pow_mul, div_pow, zpow_neg, zpow_natCast]
      ring
    rw [intervalIntegral.integral_congr hG_eq, intervalIntegral.integral_const_mul]
    have hpow_cancel : (2 * R) ^ N * (2 * R) ^ (1 - (N : ℤ)) = 2 * R := by
      rw [← zpow_natCast (2 * R), ← zpow_add₀ (by linarith : 2 * R ≠ 0)]
      have : (N : ℤ) + (1 - (N : ℤ)) = 1 := by omega
      rw [this, zpow_one]
    have hden_le : 2 * (n : ℝ) - 1 ≤ (N : ℝ) - 1 := by
      rw [hN_cast]
      have hq1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
      nlinarith
    have hden_pos : 0 < 2 * (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    have hfrac_le : (95 / 117 : ℝ) ^ (n * (q + 1)) ≤ (95 / 117 : ℝ) ^ n := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right n (Nat.succ_pos q))
    calc (c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) * (2 * R) ^ N) *
          ∫ r in (2 * R)..T, r ^ (-(N : ℤ))
        ≤ (c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) * (2 * R) ^ N) *
          ((2 * R) ^ (1 - (N : ℤ)) / ((N : ℝ) - 1)) := by
          gcongr
          have := hc_pos q
          positivity
      _ = c_q q * 8 * π * (m : ℝ) * (95 / 117 : ℝ) ^ (n * (q + 1)) *
          ((2 * R) ^ N * (2 * R) ^ (1 - (N : ℤ))) / ((N : ℝ) - 1) := by ring
      _ = c_q q * (16 * π * (m : ℝ) * R / ((N : ℝ) - 1) *
          (95 / 117 : ℝ) ^ (n * (q + 1))) := by rw [hpow_cancel]; ring
      _ ≤ c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
          have := hc_pos q
          gcongr
  have hG_int_sum : Summable (fun q : ℕ => ∫ r in Set.Ioc (2 * R) T, ‖G q r‖) := by
    have hRsum : Summable (fun q : ℕ =>
        c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) :=
      (beta_hasSum k hk).summable.mul_right _
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg (fun _ => norm_nonneg _)) ?_ hRsum
    intro q
    have hG_nn : ∀ r ∈ Set.Ioc (2 * R) T, ‖G q r‖ = G q r := by
      intro r hr
      rw [Real.norm_of_nonneg]
      have := hc_pos q
      dsimp [G]; positivity
    rw [setIntegral_congr_fun measurableSet_Ioc hG_nn,
      ← intervalIntegral.integral_of_le hT.le]
    exact hG_int_bound q
  have hG_meas : ∀ q : ℕ, AEStronglyMeasurable (G q) (volume.restrict (Set.Ioc (2 * R) T)) := by
    intro q
    have hcont : ContinuousOn (G q) (Set.Ioc (2 * R) T) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.div continuousOn_const continuousOn_id (fun r hr => ?_)
      linarith [hr.1]
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hG_int : ∀ q : ℕ, IntegrableOn (G q) (Set.Ioc (2 * R) T) volume := by
    intro q
    have hcont : ContinuousOn (G q) (Set.Icc (2 * R) T) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.pow ?_ _
      refine ContinuousOn.div continuousOn_const continuousOn_id (fun r hr => ?_)
      linarith [hr.1]
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hswapG : ∫ r in (2 * R)..T, ∑' q : ℕ, G q r = ∑' q : ℕ, ∫ r in (2 * R)..T, G q r := by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    exact integral_tsum hG_meas (by
      have : ∑' q : ℕ, ∫⁻ r in Set.Ioc (2 * R) T, ‖G q r‖ₑ =
          ∑' q : ℕ, ENNReal.ofReal (∫ r in Set.Ioc (2 * R) T, ‖G q r‖) := by
        congr 1; ext q
        exact (ofReal_integral_norm_eq_lintegral_enorm (hG_int q)).symm
      rw [this, ← ENNReal.ofReal_tsum_of_nonneg (fun q => integral_nonneg (fun _ => norm_nonneg _)) hG_int_sum]
      exact ENNReal.ofReal_ne_top)
  have hrad_int : IntegrableOn
      (fun (r : ℝ) => r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Set.Ioc (2 * R) T) volume := by
    have hfin1 : HasFiniteIntegral ({z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T}.indicator f) volume := by
      have hSm : MeasurableSet {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} :=
        (measurableSet_lt measurable_const continuous_norm.measurable).inter
          (measurableSet_le continuous_norm.measurable measurable_const)
      exact (hf_int.integrable_indicator hSm).2
    have hfin2 := (hasFiniteIntegral_complex_polar _).mp hfin1
    have hint_prod : IntegrableOn
        (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-π) π) volume := by
      have hsub_set : Set.Ioc (2 * R) T ×ˢ Set.Ioo (-π) π ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π :=
        fun p h => ⟨lt_trans (by linarith) h.1.1, h.2⟩
      have hmono := hfin2.mono_measure (Measure.restrict_mono hsub_set le_rfl)
      have hfin3 : HasFiniteIntegral
          (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
          (volume.restrict (Set.Ioc (2 * R) T ×ˢ Set.Ioo (-π) π)) := by
        refine hmono.congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
        have hr : 0 < p.1 := lt_trans (by linarith) hp.1.1
        have hnorm : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
            mul_one]
        have hS : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈
            {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} := by
          change 2 * R < ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ∧
            ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ≤ T
          rw [hnorm]; exact hp.1
        rw [Set.indicator_of_mem hS]
      exact ⟨(measurable_fst.mul (hfm.comp (by fun_prop))).aestronglyMeasurable, hfin3⟩
    have hint_prod' : Integrable
        (fun p : ℝ × ℝ => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        ((volume.restrict (Set.Ioc (2 * R) T)).prod (volume.restrict (Set.Ioo (-π) π))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hint_prod
    have hprod_int : IntegrableOn
        (fun x : ℝ => ∫ y in Set.Ioo (-π) π,
          (x, y).1 * f (((x, y).1 : ℂ) * Complex.exp (((x, y).2 : ℂ) * Complex.I)))
        (Set.Ioc (2 * R) T) volume :=
      hint_prod'.integral_prod_left
    refine hprod_int.congr_fun (fun r _ => ?_) measurableSet_Ioc
    dsimp only
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  have htsumG_int : IntegrableOn (fun r => ∑' q : ℕ, G q r) (Set.Ioc (2 * R) T) volume := by
    have hbd_const : ∀ r ∈ Set.Ioc (2 * R) T, ∀ q : ℕ, G q r ≤ c_q q * (8 * π * (m : ℝ)) := by
      intro r hr q
      have hrpos : 0 < r := lt_trans (by linarith) hr.1
      have hpow_le : ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)) ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        have h2Rr : 2 * R / r ≤ 1 := (div_le_one hrpos).mpr hr.1.le
        have hsq : (2 * R / r) ^ 2 ≤ 1 := by nlinarith [div_nonneg (by linarith : 0 ≤ 2 * R) hrpos.le]
        nlinarith
      have hcq := hc_pos q
      dsimp only [G]
      calc c_q q * (8 * π * (m : ℝ) * ((95 / 117 : ℝ) * (2 * R / r) ^ 2) ^ (n * (q + 1)))
          ≤ c_q q * (8 * π * (m : ℝ) * 1) := by gcongr
        _ = c_q q * (8 * π * (m : ℝ)) := by ring
    have hG_summ : ∀ r ∈ Set.Ioc (2 * R) T, Summable (fun q : ℕ => G q r) := fun r hr =>
      Summable.of_nonneg_of_le (fun q => by have := hc_pos q; dsimp [G]; positivity)
        (hbd_const r hr) ((beta_hasSum k hk).summable.mul_right _)
    have hmeas_tsum : AEStronglyMeasurable (fun r => ∑' q : ℕ, G q r)
        (volume.restrict (Set.Ioc (2 * R) T)) := by
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (f := fun N r => ∑ q ∈ Finset.range N, G q r)
        (fun N => Finset.aestronglyMeasurable_fun_sum _ (fun q _ => hG_meas q)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hG_summ r hr).hasSum.tendsto_sum_nat
    refine (continuous_const (y := (∑' q : ℕ, c_q q) * (8 * π * (m : ℝ)))).integrableOn_Ioc.mono'
      hmeas_tsum ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (tsum_nonneg fun q => by have := hc_pos q; dsimp [G]; positivity),
      ← tsum_mul_right]
    exact Summable.tsum_le_tsum (hbd_const r hr) (hG_summ r hr)
      ((beta_hasSum k hk).summable.mul_right _)
  have hle_int : ∫ r in (2 * R)..T,
        r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
      ∫ r in (2 * R)..T, ∑' q : ℕ, G q r := by
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_on hrad_int htsumG_int measurableSet_Ioc hpt
  have hsum_le : ∑' q : ℕ, ∫ r in (2 * R)..T, G q r ≤
      ∑' q : ℕ, c_q q * (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n) := by
    refine Summable.tsum_le_tsum hG_int_bound ?_ ((beta_hasSum k hk).summable.mul_right _)
    have : Summable (fun q : ℕ => ∫ r in Set.Ioc (2 * R) T, G q r) := by
      refine Summable.of_nonneg_of_le (fun q => integral_nonneg (fun r => ?_)) ?_ hG_int_sum
      · have := hc_pos q
        dsimp [G]; positivity
      · intro q
        exact setIntegral_mono_on (hG_int q) (hG_int q).norm measurableSet_Ioc
          (fun r _ => le_abs_self _)
    simpa only [intervalIntegral.integral_of_le hT.le] using this
  have hbeta := (beta_hasSum k hk).tsum_eq
  calc 1 / 2 * (∫ r in (2 * R)..T,
          r * ∫ θ in (-π)..π, f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      ≤ 1 / 2 * (∫ r in (2 * R)..T, ∑' q : ℕ, G q r) := by gcongr
    _ = 1 / 2 * (∑' q : ℕ, ∫ r in (2 * R)..T, G q r) := by rw [hswapG]
    _ ≤ 1 / 2 * (∑' q : ℕ, c_q q *
          (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by gcongr
    _ = 1 / 2 * ((∑' q : ℕ, c_q q) *
          (16 * π * (m : ℝ) * R / (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
        rw [tsum_mul_right]
    _ = R * (2 * π * (m : ℝ) *
          (4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
            (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
        rw [show (∑' q : ℕ, c_q q) = 2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ)))) from hbeta]
        ring

theorem H3_main :
    ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
      ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
        ∀ ξ : Fin (n - k) → ℂ,
          (List.ofFn ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots →
        ∀ R : ℝ, (∀ i, ‖ξ i‖ ≤ R) → ∀ T : ℝ, 0 ≤ T →
          1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
              (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
                Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|)) ≤
            1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) +
              R * (2 * π * ((n - k : ℕ) : ℝ) *
                (1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π +
                  4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
                    (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by
  intro n k hk hkn _G _hmon _hdeg _hcoef ξ _hξ R hR T hT
  have hm_pos : 0 < n - k := by omega
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg (ξ ⟨0, hm_pos⟩)) (hR ⟨0, hm_pos⟩)
  let f : ℂ → ℝ := fun z =>
    ‖∑ j, (z - ξ j)⁻¹‖ *
      (Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i))) - 2 / π)
  have hsub : 1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
        Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)))) -
      1 / π * (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) =
      1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, f z) := by
    have h1 := integrableOn_V_mul_Pk k hk ξ hT
    have h2 := (integrableOn_V_norm ξ hT).mul_const (2 / π)
    have hdiff : ∫ z in Metric.closedBall (0 : ℂ) T, f z =
        (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖ *
          Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)))) -
        (∫ z in Metric.closedBall (0 : ℂ) T, ‖∑ j, (z - ξ j)⁻¹‖) * (2 / π) := by
      rw [← integral_mul_const, ← integral_sub h1 h2]
      refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
      dsimp [f]; ring
    rw [hdiff]; ring
  suffices hgoal : 1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) T, f z) ≤
      R * (2 * π * ((n - k : ℕ) : ℝ) *
        (1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π +
          4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
            (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) by
    have hPk_eq : ∀ z : ℂ,
        1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| =
        Pk k ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i))) :=
      fun _ => rfl
    simp_rw [hPk_eq]
    linarith
  by_cases hR0 : R = 0
  · subst hR0
    rw [H3_zero_case hk hkn hR hT]
    simp
  have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
  have hf_int : ∀ S : ℝ, 0 ≤ S → IntegrableOn f (Metric.closedBall (0 : ℂ) S) volume := by
    intro S hS
    have h1 := integrableOn_V_mul_Pk k hk ξ hS
    have h2 := (integrableOn_V_norm ξ hS).mul_const (2 / π)
    refine (h1.sub h2).congr_fun (fun z _ => ?_) measurableSet_closedBall
    dsimp [f]; ring
  have hinner_bd : ∀ S : ℝ, 0 ≤ S → S ≤ 2 * R →
      1 / 2 * (∫ z in Metric.closedBall (0 : ℂ) S, f z) ≤
        R * (2 * π * ((n - k : ℕ) : ℝ) *
          (1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π)) := by
    intro S hS hS2R
    set α : ℝ := 1 / ((k : ℝ) * Real.sin (π / (2 * (k : ℝ)))) - 2 / π
    have hα : 0 ≤ α := alpha_nonneg k hk
    have h1 : ∫ z in Metric.closedBall (0 : ℂ) S, f z ≤
        α * ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ := by
      calc ∫ z in Metric.closedBall (0 : ℂ) S, f z
          ≤ ∫ z in Metric.closedBall (0 : ℂ) S, α * ‖∑ j, (z - ξ j)⁻¹‖ := by
            refine setIntegral_mono_on (hf_int S hS) ((integrableOn_V_norm ξ hS).const_mul α)
              measurableSet_closedBall (fun z _ => ?_)
            dsimp only [f]
            rw [mul_comm α]
            have hpk := Pk_le_max k hk
              ((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) - Complex.arg (∏ i, (z - ξ i)))
            exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = α * ∫ z in Metric.closedBall (0 : ℂ) S, ‖∑ j, (z - ξ j)⁻¹‖ :=
            integral_const_mul α _
        _ ≤ α * ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set (integrableOn_V_norm ξ (by linarith))
                (ae_of_all _ fun _ => norm_nonneg _)
                (Filter.Eventually.of_forall (Metric.closedBall_subset_closedBall hS2R))) hα
    have h2 : ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ ≤
        ((n - k : ℕ) : ℝ) * (4 * π * R) := by
      calc ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖
          ≤ ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ∑ j, ‖z - ξ j‖⁻¹ := by
            refine setIntegral_mono_on (integrableOn_V_norm ξ (by linarith))
              (integrable_finsetSum _ (fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) (by linarith)))
              measurableSet_closedBall (fun z _ => ?_)
            calc ‖∑ j, (z - ξ j)⁻¹‖ ≤ ∑ j, ‖(z - ξ j)⁻¹‖ := norm_sum_le _ _
              _ = ∑ j, ‖z - ξ j‖⁻¹ := by simp_rw [norm_inv]
        _ = ∑ j, ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖z - ξ j‖⁻¹ :=
            integral_finsetSum _ (fun j _ => integrableOn_inv_norm_sub_closedBall (ξ j) (by linarith))
        _ ≤ ∑ _j : Fin (n - k), (2 * π * (2 * R)) :=
            Finset.sum_le_sum (fun j _ => integral_inv_norm_sub_le (ξ j) (by linarith))
        _ = ((n - k : ℕ) : ℝ) * (4 * π * R) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h3 : α * ∫ z in Metric.closedBall (0 : ℂ) (2 * R), ‖∑ j, (z - ξ j)⁻¹‖ ≤
        α * (((n - k : ℕ) : ℝ) * (4 * π * R)) := by gcongr
    linarith
  by_cases hTle : T ≤ 2 * R
  · have hbeta_nn : 0 ≤ 4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
        (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n := by
      have hb := beta_nonneg k hk
      have hden : 0 < 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      positivity
    have h1 := hinner_bd T hT hTle
    have h2 : 0 ≤ R * (2 * π * ((n - k : ℕ) : ℝ) *
        (4 * (2 / π - 1 / ((k : ℝ) * Real.tan (π / (2 * (k : ℝ))))) /
          (2 * (n : ℝ) - 1) * (95 / 117 : ℝ) ^ n)) := by positivity
    linarith
  · push Not at hTle
    have hdisj : Disjoint (Metric.closedBall (0 : ℂ) (2 * R)) {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Metric.mem_closedBall, dist_zero_right] at hz1
      linarith [hz2.1]
    have hunion : Metric.closedBall (0 : ℂ) (2 * R) ∪ {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} =
        Metric.closedBall (0 : ℂ) T := by
      ext z
      simp only [Set.mem_union, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro (h | h)
        · linarith
        · exact h.2
      · intro h
        by_cases hle : ‖z‖ ≤ 2 * R
        · exact Or.inl hle
        · exact Or.inr ⟨lt_of_not_ge hle, h⟩
    have hSm : MeasurableSet {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T} :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hsplit : ∫ z in Metric.closedBall (0 : ℂ) T, f z =
        (∫ z in Metric.closedBall (0 : ℂ) (2 * R), f z) +
        (∫ z in {z : ℂ | 2 * R < ‖z‖ ∧ ‖z‖ ≤ T}, f z) := by
      rw [← hunion, setIntegral_union hdisj hSm (hf_int (2 * R) (by linarith))
        ((hf_int T hT).mono_set (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2))]
    rw [hsplit, mul_add]
    have h1 := hinner_bd (2 * R) (by linarith) le_rfl
    have h2 := H3_outer_annulus hk hkn hR_pos hR hTle
    linarith

end Erdos114H3

theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case3Proof : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 :=
  Erdos114H3.H3_main

end OMACombCase3


theorem Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_case3Proof : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.main OMACombCase1.Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case1Proof OMACombCase2.Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case2Proof OMACombCase3.Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_case3Proof

end OMACombCase3


theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1.main OMACombCase1.Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_case1Proof OMACombCase2.Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_case2Proof OMACombCase3.Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_case3Proof
