import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H4.R2.H4.R1.H3.R1.H1.R1.H2.R1.H2 (the boundary mass bound along
a Möbius polynomial flow).

Follows Zhang (arXiv:2611.12830) and the Lean development `EHP` (`boundary_mass_of_scalar_limit`,
`boundary_mass_with_length_of_scalar_limit`, `mobius_boundary_mass_bound`). Notation as in the
parent: F is the flow, N(r, ξ) the renormalized length deficit, P the normalized arclength
probability on the unit circle, and E(F 0) the first coefficient excess. R_n(r) is the scalar
remainder (1 - r^2)^(-1/n) length(X^n - 1) - Σ_k r^(2k) 2π c_k^2, with c_k = ((n+1)/(2n))_k / k!.
- H1 (`mass_balance_before_boundary` with the terms of index 0 and 1 of the coefficient mass,
  `sourceCoefficientExcess_zero`, `sourceCoefficientExcess_one_eq`, `length_lt_top`, and
  `aemeasurable_normalizedLengthDeficit`): for 0 < r < 1, N(r, ·) is a.e. measurable and
  length(F 0) + r^2 E(F 0) + ∫ N(r)⁺ dP ≤ 2π + R_n(r) + ∫ N(r)⁻ dP.
- H2 (`exists_exceptional_direction_support`): N(r, ξ) < 0 only when ξ is within R (1 - r^2) of the
  conjugate of a critical value of F 0.
- H3 (`tendsto_negative_boundary_average`, with H2 as a premise): ∫ N(r)⁻ dP tends to 0 as
  r tends to 1.
- H4 (`scalarMassRemainder_limit`): R_n(r) tends to -2π Γ(-1/n) / Γ((1 - 1/n)/2)^2 as r tends to 1.
The main theorem is Fatou's lemma along r_k = 1 - 1/(k + 2) (the boundary deficit is the liminf of
N(r_k)), followed by the limit of the coefficient term and the identity 2π + lim R_n = U_n.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology BigOperators

private lemma gamma_neg_inv (n : ℕ) (hn : 2 ≤ n) : Real.Gamma (-(1 / (n : ℝ))) < 0 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : 0 < 1 / (n : ℝ) := by positivity
  have hx1 : 1 / (n : ℝ) < 1 := by rw [div_lt_one hn0]; linarith
  have hpos := Real.Gamma_pos_of_pos (show 0 < 1 - 1 / (n : ℝ) by linarith)
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  rw [show -(1 / (n : ℝ)) + 1 = 1 - 1 / (n : ℝ) by ring] at hrec
  rw [hrec] at hpos
  nlinarith

private lemma radius_tendsto :
    Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝[Set.Ioo (0:ℝ) 1] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun k => ?_⟩
  · have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    have H' := (tendsto_const_nhds (x := (1 : ℝ))).sub H
    simp only [sub_zero] at H'
    refine H'.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdiv : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hlt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    constructor <;> linarith

def H1 :Prop :=
  ∀ n :ℕ, 2 ≤ n → ∀ F :ℂ → ℂ[X],
  (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree=n ∧ (F β).coeff (n-1)=0)  → 
  (∀ j :ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
    (((F β) ^ 2 % (F β).derivative).coeff j) β)  → 
  (∀ z :ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖=1)  → 
  ∀ P :ℕ → ℂ → ℂ[X], (∀ t, P 0 t=1)  → 
  (∀ k t, P (k+1) t =
    (∑ j ∈ Finset.range (n*k+1), monomial j (deriv (fun u => (P k u).coeff j) t)) +
    (((F t)^2 / (F t).derivative)*(P k t).derivative+Polynomial.C (1/2:ℂ)*(((F t)^2 / (F t).derivative)).derivative*P k t))  → 
  ∀ N :ℝ → ℂ → ℝ, (∀ r ξ, N r ξ=(1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
    ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
    (C ((((1 - ‖(r:ℂ)*ξ‖ ^ 2) ^ (n:ℝ)⁻¹ :ℝ) :ℂ)⁻¹ ^ (F ((r:ℂ)*ξ)).natDegree)⁻¹ *
      (F ((r:ℂ)*ξ)).comp (C (((1 - ‖(r:ℂ)*ξ‖ ^ 2) ^ (n:ℝ)⁻¹ :ℝ) :ℂ)⁻¹*X+C 0) -
      C (star ((r:ℂ)*ξ)))).toReal))  → 
  ∀ s :Finset ℕ, ∀ r :ℝ, 0 < r → r < 1  → 
    AEMeasurable (N r)
    ((ENNReal.ofReal (2*Real.pi))⁻¹ • (μH[1] :Measure ℂ).restrict (sphere (0:ℂ) 1)) ∧
    Erdos114.lemniscateLength (F 0)+(∑ k ∈ s, ENNReal.ofReal (r^(2*(k+1)))*ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
    (‖(Polynomial.C (((k+1).factorial:ℂ)⁻¹)*P (k+1) 0).eval z‖^2) ∂(μH[1] :Measure ℂ)).toReal -
    2*Real.pi*((ascPochhammer ℝ (k+1)).eval (((n:ℝ)+1)/(2*n))/((k+1).factorial:ℝ))^2)) +
      ∫⁻ ξ, ENNReal.ofReal (N r ξ)
      ∂((ENNReal.ofReal (2*Real.pi))⁻¹ • (μH[1] :Measure ℂ).restrict (sphere (0:ℂ) 1)) ≤
    ENNReal.ofReal (2*Real.pi)+(ENNReal.ofReal ((1 - r ^ 2) ^ (-(n:ℝ)⁻¹)) *
      Erdos114.lemniscateLength (X ^ n - 1) - ∑' k :ℕ, ENNReal.ofReal (r ^ (2*k)) *
      ENNReal.ofReal (2*Real.pi*((ascPochhammer ℝ k).eval (((n :ℝ)+1) / (2*n)) /
        (k.factorial :ℝ)) ^ 2)) +
      ∫⁻ ξ, ENNReal.ofReal (-N r ξ)
      ∂((ENNReal.ofReal (2*Real.pi))⁻¹ • (μH[1] :Measure ℂ).restrict (sphere (0:ℂ) 1))

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
      (((F β) ^ 2 % (F β).derivative).coeff j) β) →
    (∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
        (C ((((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ^ (F ((r:ℂ) * ξ)).natDegree)⁻¹ *
          (F ((r:ℂ) * ξ)).comp (C (((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
          C (star ((r:ℂ) * ξ)))).toReal)) →
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ ξ : ℂ, ‖ξ‖ = 1 → N r ξ < 0 →
      ∃ x : ℂ, (F 0).derivative.IsRoot x ∧ dist ξ (starRingEnd ℂ ((F 0).eval x)) ≤ R * (1 - r ^ 2)

/-- The negative part of the deficit has vanishing mean
(Zhang `tendsto_negative_boundary_average`). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
      (((F β) ^ 2 % (F β).derivative).coeff j) β) →
    (∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
        (C ((((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ^ (F ((r:ℂ) * ξ)).natDegree)⁻¹ *
          (F ((r:ℂ) * ξ)).comp (C (((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
          C (star ((r:ℂ) * ξ)))).toReal)) →
    ∀ R : ℝ, 0 ≤ R →
    (∀ r : ℝ, 0 ≤ r → r < 1 → ∀ ξ : ℂ, ‖ξ‖ = 1 → N r ξ < 0 →
      ∃ x : ℂ, (F 0).derivative.IsRoot x ∧ dist ξ (starRingEnd ℂ ((F 0).eval x)) ≤ R * (1 - r ^ 2)) →
    Tendsto (fun r : ℝ => ∫⁻ ξ, ENNReal.ofReal (-N r ξ)
        ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)))
      (𝓝[Set.Ioo (0:ℝ) 1] 1) (𝓝 0)

/-- The scalar remainder limit (Zhang `scalarMassRemainder_limit`). -/
def H4 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Tendsto (fun r : ℝ => ENNReal.ofReal ((1 - r ^ 2) ^ (-(n:ℝ)⁻¹)) *
          Erdos114.lemniscateLength (X ^ n - 1) - ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
            ENNReal.ofReal (2 * Real.pi * ((ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) /
              (k.factorial : ℝ)) ^ 2))
      (𝓝[<] (1:ℝ))
      (𝓝 (ENNReal.ofReal (-(2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2))))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn F hF hder hu P hp0 hpS N hN_eq
  have hN (r : ℝ) (ξ : ℂ) := congrFun (congrFun hN_eq r) ξ
  set μ : Measure ℂ :=
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1) with hμ
  let E : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
      (‖(Polynomial.C (((k+1).factorial:ℂ)⁻¹) * P (k+1) 0).eval z‖^2) ∂(μH[1] : Measure ℂ)).toReal -
      2*Real.pi*((ascPochhammer ℝ (k+1)).eval (((n:ℝ)+1)/(2*n))/((k+1).factorial:ℝ))^2)
  set ρ : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2) with hρ
  have hρt : Tendsto ρ atTop (𝓝[Set.Ioo (0:ℝ) 1] 1) := radius_tendsto
  have hρmem : ∀ k, 0 < ρ k ∧ ρ k < 1 := fun k =>
    (hρt.eventually self_mem_nhdsWithin).exists_forall_of_atTop.elim fun _ _ => by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hdiv : 0 < 1 / ((k : ℝ) + 2) := by positivity
      have hlt : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      constructor <;> simp only [hρ] <;> linarith
  have hρmono : Monotone ρ := by
    intro a b hab
    have ha : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h2 : 0 < (a : ℝ) + 2 := by positivity
    simp only [hρ]
    have := one_div_le_one_div_of_le h2 (by linarith : (a : ℝ) + 2 ≤ b + 2)
    linarith
  have hfinite : ∀ s : Finset ℕ, Erdos114.lemniscateLength (F 0) + (∑ k ∈ s, E k) +
      (∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (ρ k) ξ)) atTop ∂μ) ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) := by
    intro s
    have hmb := fun k => h1 n hn F hF hder hu P hp0 hpS N hN s (ρ k) (hρmem k).1 (hρmem k).2
    obtain ⟨R, hR, hsup⟩ := h2 n hn F hF hder hu N hN
    have hneg := (h3 n hn F hF hder hu N hN R hR.le hsup).comp hρt
    have hsc := (h4 n hn).comp (hρt.mono_right (nhdsWithin_mono _ Set.Ioo_subset_Iio_self))
    set A : ℕ → ℝ≥0∞ := fun k => Erdos114.lemniscateLength (F 0) +
      (∑ j ∈ s, ENNReal.ofReal (ρ k ^ (2*(j+1))) * E j) with hA
    set f : ℕ → ℂ → ℝ≥0∞ := fun k ξ => ENNReal.ofReal (N (ρ k) ξ) with hf
    set b : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (-(2 * Real.pi *
      Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)) with hb
    have hB : Tendsto (fun k => ENNReal.ofReal (2 * Real.pi) + (ENNReal.ofReal ((1 - ρ k ^ 2) ^
        (-(n:ℝ)⁻¹)) * Erdos114.lemniscateLength (X ^ n - 1) - ∑' j : ℕ,
          ENNReal.ofReal (ρ k ^ (2 * j)) * ENNReal.ofReal (2 * Real.pi *
            ((ascPochhammer ℝ j).eval (((n : ℝ) + 1) / (2 * n)) / (j.factorial : ℝ)) ^ 2)) +
        ∫⁻ ξ, ENNReal.ofReal (-N (ρ k) ξ) ∂μ) atTop (𝓝 b) := by
      have H := (tendsto_const_nhds (x := ENNReal.ofReal (2 * Real.pi))).add hsc
      have H2 := H.add hneg
      simp only [Function.comp_def, add_zero] at H2
      exact H2
    have hfatou : ∫⁻ ξ, liminf (fun k => f k ξ) atTop ∂μ ≤
        liminf (fun k => ∫⁻ ξ, f k ξ ∂μ) atTop :=
      lintegral_liminf_le' (fun k => (hmb k).1.ennreal_ofReal)
    have hstep : ∀ m, A m + ∫⁻ ξ, liminf (fun k => f k ξ) atTop ∂μ ≤ b := by
      intro m
      have hcont : ContinuousAt (fun x : ℝ≥0∞ => A m + x)
          (liminf (fun k => ∫⁻ ξ, f k ξ ∂μ) atTop) :=
        (continuous_const.add continuous_id).continuousAt
      have hmap := Monotone.map_liminf_of_continuousAt (F := atTop)
        (f := fun x : ℝ≥0∞ => A m + x)
        (fun x y hxy => add_le_add le_rfl hxy) (fun k => ∫⁻ ξ, f k ξ ∂μ) hcont
      calc A m + ∫⁻ ξ, liminf (fun k => f k ξ) atTop ∂μ
          ≤ A m + liminf (fun k => ∫⁻ ξ, f k ξ ∂μ) atTop := add_le_add le_rfl hfatou
        _ = liminf (fun k => A m + ∫⁻ ξ, f k ξ ∂μ) atTop := by rw [hmap]; rfl
        _ ≤ liminf (fun k => ENNReal.ofReal (2 * Real.pi) + (ENNReal.ofReal ((1 - ρ k ^ 2) ^
              (-(n:ℝ)⁻¹)) * Erdos114.lemniscateLength (X ^ n - 1) - ∑' j : ℕ,
                ENNReal.ofReal (ρ k ^ (2 * j)) * ENNReal.ofReal (2 * Real.pi *
                  ((ascPochhammer ℝ j).eval (((n : ℝ) + 1) / (2 * n)) /
                    (j.factorial : ℝ)) ^ 2)) +
              ∫⁻ ξ, ENNReal.ofReal (-N (ρ k) ξ) ∂μ) atTop := by
            refine liminf_le_liminf ?_
            filter_upwards [eventually_ge_atTop m] with k hk
            refine le_trans ?_ (hmb k).2
            have hAk : A m ≤ A k := by
              simp only [hA]
              refine add_le_add le_rfl ?_
              apply Finset.sum_le_sum
              intro j hj
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal
                (pow_le_pow_left₀ (hρmem m).1.le (hρmono hk) _)) le_rfl
            exact add_le_add hAk le_rfl
        _ = b := hB.liminf_eq
    have hAt : Tendsto A atTop (𝓝 (Erdos114.lemniscateLength (F 0) + (∑ j ∈ s,E j))) := by
      refine tendsto_const_nhds.add ?_
      apply tendsto_finset_sum
      intro j hj
      have hr : Tendsto (fun k => ENNReal.ofReal (ρ k ^ (2*(j+1)))) atTop (𝓝 1) := by
        have H := (ENNReal.continuous_ofReal.tendsto _).comp
          ((hρt.mono_right nhdsWithin_le_nhds).pow (2*(j+1)))
        simpa only [Function.comp_def, one_pow, ENNReal.ofReal_one] using H
      have hr' := ENNReal.Tendsto.mul_const (b := E j) hr (Or.inr (by dsimp [E]; exact ENNReal.ofReal_ne_top))
      simpa only [one_mul] using hr'
    have hfin : Erdos114.lemniscateLength (F 0) + (∑ j ∈ s,E j) +
        ∫⁻ ξ, liminf (fun k => f k ξ) atTop ∂μ ≤ b :=
      le_of_tendsto' (hAt.add tendsto_const_nhds) hstep
    refine hfin.trans (le_of_eq ?_)
    have hΓ := gamma_neg_inv n hn
    have hX : 0 ≤ -(2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) := by
      rw [neg_nonneg]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hΓ.le
    rw [hb, ← ENNReal.ofReal_add (by positivity) hX]
    congr 1

  change Erdos114.lemniscateLength (F 0) + (∑' k, E k) + _ ≤ _
  rw [ENNReal.tsum_eq_iSup_sum, ENNReal.add_iSup, ENNReal.iSup_add]
  exact iSup_le hfinite
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
