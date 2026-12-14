import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H4.R2.H4.R1.H2 (degrees 16 to 27, small diameters).

This follows Step 1 of the proof of Proposition prop:uniform-circle-transfer in Zhang
(arXiv:2611.12830), as in the accepted large-degree step R1.H2.R1.H1.R1.H2, but for
16 ≤ n. Put tau0 = 1/(128 n^2). The critical values of p lie on the unit circle, and half of
their diameter is at most tau0. So any two critical values are at most 1/(64 n^2) apart.

- H1 (finite length): the lemniscate of a monic nonconstant polynomial has finite
  one-dimensional Hausdorff measure.
- H2 (lem:short-arc-normalization with lem:curvature256, for n at least 16): rotate a farthest
  pair of critical values of q to exp(+-i gamma) and put tau = tan(gamma/2). Straightening the
  arc gives a centered monic F of degree n with real critical values in [-1, 1], both endpoints
  included. The Crofton line deficit of F, minus (2 tau)^(-1/n) times the length gap of q to
  z^n - 1, is at most 64 n^2 tau + 8 n^(3/2) tau^(1 - 1/n).
- H3 (Crofton formula for the line deficit, `centered_lineDeficit_crofton` of the EHP
  development): for a centered monic F, the Crofton integral of n minus the number of real
  points of F on a line equals twice the limit of 2 n R minus the length of the preimage of the
  real segment [-R^n, R^n].

The main theorem applies the line-deficit hypothesis of the target to F with the real line
(w = 0, u = 1). H3 turns it into the Crofton form, which is above 49/60. Since 128 n^2 is at
most 2^n for n at least 16, the error term of H2 is at most 5/8. Hence the length of p is below
that of z^n - 1 in the real form, and H1 turns this into the inequality of lengths.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1

open Polynomial MeasureTheory Filter Set

/-- Finite length of the lemniscate of a monic nonconstant polynomial. -/
def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → 1 ≤ p.natDegree → Erdos114.lemniscateLength p ≠ ⊤

/-- Short-arc normalization and the curvature bound eq:curvature256, for n at least 16. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 1 / (64 * (n : ℝ) ^ 2)) →
    ∃ (τ : ℝ) (F : ℂ[X]), 0 < τ ∧ τ ≤ 1 / (128 * (n : ℝ) ^ 2) ∧
      F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
      (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
      (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
      ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
            ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) -
        (2 * τ) ^ (-(1 / (n : ℝ))) * ((Erdos114.lemniscateLength (X ^ n - 1)).toReal -
          (Erdos114.lemniscateLength q).toReal) ≤
        64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))

/-- Crofton formula for the line deficit of a centered monic polynomial. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) =
      limUnder atTop (fun R : ℝ => 2 * (n : ℝ) * R -
        (μH[1] (F.eval ⁻¹' ((fun t : ℝ => (0 : ℂ) + 1 * (t : ℂ)) ''
          Set.Icc (-(R ^ n)) (R ^ n)))).toReal)

lemma pow_bound (n : ℕ) (hn : 16 ≤ n) : 128 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show 2 ^ (m + 1) = 2 ^ m * 2 from pow_succ 2 m]
    nlinarith [ih, Nat.mul_le_mul hm hm]

lemma err_bound (n : ℕ) (hn : 16 ≤ n) (τ : ℝ) (hτ : 0 < τ)
    (hτ0 : τ ≤ 1 / (128 * (n : ℝ) ^ 2)) :
    64 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) ≤ 5 / 8 := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hτ0pos : (0 : ℝ) < 1 / (128 * (n : ℝ) ^ 2) := by positivity
  have h2pow : (128 : ℝ) * (n : ℝ) ^ 2 ≤ 2 ^ n := by exact_mod_cast pow_bound n hn
  have hhalf : ((1 : ℝ) / 2) ^ n ≤ 1 / (128 * (n : ℝ) ^ 2) := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) h2pow
  have hτ0x : (1 : ℝ) / 2 ≤ (1 / (128 * (n : ℝ) ^ 2)) ^ (1 / (n : ℝ)) := by
    have h := Real.rpow_le_rpow (by positivity) hhalf (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    rw [one_div (n : ℝ)] at h ⊢
    rwa [Real.pow_rpow_inv_natCast (by norm_num) (by omega)] at h
  have hx1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]
    linarith
  have hpow1 : τ ^ (1 - 1 / (n : ℝ)) ≤ 2 * (1 / (128 * (n : ℝ) ^ 2)) := by
    calc τ ^ (1 - 1 / (n : ℝ)) ≤ (1 / (128 * (n : ℝ) ^ 2)) ^ (1 - 1 / (n : ℝ)) :=
          Real.rpow_le_rpow hτ.le hτ0 (by linarith)
      _ = (1 / (128 * (n : ℝ) ^ 2)) / (1 / (128 * (n : ℝ) ^ 2)) ^ (1 / (n : ℝ)) := by
          rw [Real.rpow_sub hτ0pos, Real.rpow_one]
      _ ≤ (1 / (128 * (n : ℝ) ^ 2)) / (1 / 2) := by gcongr
      _ = 2 * (1 / (128 * (n : ℝ) ^ 2)) := by ring
  have hn32 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by linarith)
      (show (3 : ℝ) / 2 ≤ 2 by norm_num)
    rw [Real.rpow_two] at h
    exact h
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have e1 : 64 * (n : ℝ) ^ 2 * τ ≤ 1 / 2 := by
    calc 64 * (n : ℝ) ^ 2 * τ ≤ 64 * (n : ℝ) ^ 2 * (1 / (128 * (n : ℝ) ^ 2)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  have e2 : 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) ≤ 1 / 8 := by
    calc 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ))
        ≤ 8 * (n : ℝ) ^ 2 * (2 * (1 / (128 * (n : ℝ) ^ 2))) := by gcongr
      _ = 1 / 8 := by field_simp; ring
  linarith

/-- The critical values of a polynomial whose critical values are real in [-1, 1], with both
endpoints, have diameter 2 and lie on the real line. -/
lemma real_critical_values_diam {F : ℂ[X]}
    (hre : ∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1)
    (hp : ∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1)
    (hm : ∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) :
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 ∧
      F.eval '' {z | F.derivative.IsRoot z} ⊆
        Set.range (fun t : ℝ => (0 : ℂ) + 1 * (t : ℂ)) := by
  have hmem : ∀ w ∈ F.eval '' {z | F.derivative.IsRoot z}, w.im = 0 ∧ |w.re| ≤ 1 := by
    rintro w ⟨z, hz, rfl⟩
    exact hre z hz
  have hdist : ∀ v ∈ F.eval '' {z | F.derivative.IsRoot z},
      ∀ w ∈ F.eval '' {z | F.derivative.IsRoot z}, dist v w ≤ 2 := by
    intro v hv w hw
    obtain ⟨hvi, hvr⟩ := hmem v hv
    obtain ⟨hwi, hwr⟩ := hmem w hw
    have hvw : v - w = ((v.re - w.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hvi, hwi]
    rw [dist_eq_norm, hvw, Complex.norm_real, Real.norm_eq_abs]
    have hv' := abs_le.mp hvr
    have hw' := abs_le.mp hwr
    rw [abs_le]
    constructor <;> linarith
  have hbdd : Bornology.IsBounded (F.eval '' {z | F.derivative.IsRoot z}) := by
    rw [Metric.isBounded_iff]
    exact ⟨2, fun v hv w hw => hdist v hv w hw⟩
  obtain ⟨a, ha, hFa⟩ := hp
  obtain ⟨b, hb, hFb⟩ := hm
  have hamem : (1 : ℂ) ∈ F.eval '' {z | F.derivative.IsRoot z} := ⟨a, ha, hFa⟩
  have hbmem : (-1 : ℂ) ∈ F.eval '' {z | F.derivative.IsRoot z} := ⟨b, hb, hFb⟩
  refine ⟨le_antisymm (Metric.diam_le_of_forall_dist_le (by norm_num) hdist) ?_, ?_⟩
  · have h := Metric.dist_le_diam_of_mem hbdd hamem hbmem
    have h2 : dist (1 : ℂ) (-1) = 2 := by
      rw [dist_eq_norm]
      norm_num
    linarith
  · intro w hw
    obtain ⟨hwi, _⟩ := hmem w hw
    refine ⟨w.re, ?_⟩
    apply Complex.ext <;> simp [hwi]

/-- Half the diameter of unit critical values bounds every pairwise distance. -/
lemma pairwise_of_half_diam {n : ℕ} {p : ℂ[X]}
    (hu : ∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1)
    (hs : Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 ≤ 1 / (128 * (n : ℝ) ^ 2)) :
    ∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
      ‖p.eval x - p.eval y‖ ≤ 1 / (64 * (n : ℝ) ^ 2) := by
  intro x y hx hy
  have hbdd : Bornology.IsBounded (p.eval '' {z | p.derivative.IsRoot z}) := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro w ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hu z hz).le
  have h := Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rw [dist_eq_norm] at h
  have h64 : (1 : ℝ) / (64 * (n : ℝ) ^ 2) = 2 * (1 / (128 * (n : ℝ) ^ 2)) := by
    ring
  rw [h64]
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1.H2 := by
  intro h1 h2 h3 n hn hn27 hline p hp hd hu ht hs
  have hsmall := pairwise_of_half_diam hu hs
  obtain ⟨τ, F, hτ, hτ0, hFm, hFd, hFc, hFre, hFp, hFm1, hineq⟩ :=
    h2 n hn p hp hd hu ht hsmall
  obtain ⟨hdiam, hincl⟩ := real_critical_values_diam hFre hFp hFm1
  have hΔ := hline F hFm hFd hFc hdiam 0 1 (by simp) hincl
  have hcr := h3 n (by omega) F hFm hFd hFc
  rw [← hcr] at hΔ
  have hcut : (49 / 60 : ℝ) ≤ (if n = 16 then (21 / 25 : ℝ) else 49 / 60) := by
    split_ifs <;> norm_num
  have herr := err_bound n hn τ hτ hτ0
  have hc : 0 < (2 * τ) ^ (-(1 / (n : ℝ))) := Real.rpow_pos_of_pos (by linarith) _
  have hAB : (Erdos114.lemniscateLength p).toReal <
      (Erdos114.lemniscateLength (X ^ n - 1)).toReal := by
    by_contra hneg'
    have hneg := not_lt.mp hneg'
    have hprod := mul_nonneg hc.le (sub_nonneg.mpr hneg)
    rw [mul_sub] at hprod hineq
    linarith
  by_cases htop : Erdos114.lemniscateLength (X ^ n - 1) = ⊤
  · rw [htop]
    exact le_top
  · have hpfin := h1 p hp (by omega)
    exact (ENNReal.toReal_le_toReal hpfin htop).mp hAB.le

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1
