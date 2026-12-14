import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1 (lem:exterior-parseval,
exterior Parseval lower bound on lemniscate length via the degree-n exterior coefficient).

For n >= 28 and a monic degree-n polynomial Q whose critical values all lie in the closed unit
disk, put Q_r(z) = r^(-n) * Q(r * z) for r > 1.
- H1 (exterior conformal map and Parseval on regular level |Q(z)| = r^n): for every r > 1,
  the exterior conformal map f_Q with Q(f_Q(w)) = w^n and sqrt(f_Q'(w)) = 1 + sum_{j>=1} h_j w^(-j)
  gives 2 pi (1 + |h_n|^2 / r^(2n)) <= lemniscateLength Q_r, where |h_n| = norm(hInt n Q) / (2 pi).
- H2 (lemniscate-length upper semicontinuity as r -> 1^+):
  liminf_{r -> 1^+} lemniscateLength Q_r <= lemniscateLength Q.

Taking liminf as r -> 1^+ in H1 and combining with H2 yields 2 pi (1 + |h_n|^2) <= lemniscateLength Q.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Polynomial MeasureTheory Set Filter

/-- Exterior Parseval lower bound on the dilated regular lemniscate Q_r(z) = r^(-n) Q(r z)
for every r > 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    ∀ r : ℝ, 1 < r →
      ENNReal.ofReal (2 * Real.pi * (1 + (‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
        (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
        (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
        (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)) ^ 2 /
        r ^ (2 * n))) ≤
      Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X))

/-- Upper semicontinuity of lemniscate length along the exterior dilation r -> 1^+. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∀ Q : ℂ[X], Q.Monic → Q.natDegree = n →
    (∀ x : ℂ, Q.derivative.IsRoot x → ‖Q.eval x‖ ≤ 1) →
    Filter.liminf (fun r : ℝ =>
      Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X)))
      (nhdsWithin 1 (Set.Ioi 1)) ≤
    Erdos114.lemniscateLength Q

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn Q hQ hdQ hcrit
  set y : ℝ := ‖circleIntegral (fun z : ℂ => z ^ (n - 1) *
      (Q.eval z / z ^ n) ^ ((1 - 1 / (n : ℂ)) / 2) *
      (Q.derivative.eval z / (n * z ^ (n - 1))) ^ (1 / 2 : ℂ)) 0
      (∑ k ∈ Finset.range (n + 1), ‖Q.coeff k‖ + 1)‖ / (2 * Real.pi)
  let f : ℝ → ENNReal := fun r => ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2 / r ^ (2 * n)))
  let g : ℝ → ENNReal := fun r =>
    Erdos114.lemniscateLength (C ((r : ℂ) ^ n)⁻¹ * Q.comp (C (r : ℂ) * X))
  haveI : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hle : f ≤ᶠ[nhdsWithin 1 (Set.Ioi 1)] g := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact h1 n hn Q hQ hdQ hcrit r hr
  have hcont : ContinuousAt f 1 := by
    have hpow : ContinuousAt (fun r : ℝ => r ^ (2 * n)) 1 :=
      (continuous_pow (2 * n)).continuousAt
    have hdiv : ContinuousAt (fun r : ℝ => y ^ 2 / r ^ (2 * n)) 1 :=
      continuousAt_const.div hpow (by norm_num)
    have hinner : ContinuousAt (fun r : ℝ => 2 * Real.pi * (1 + y ^ 2 / r ^ (2 * n))) 1 :=
      continuousAt_const.mul (continuousAt_const.add hdiv)
    exact ENNReal.continuous_ofReal.continuousAt.comp hinner
  have htend : Filter.Tendsto f (nhdsWithin 1 (Set.Ioi 1))
      (nhds (ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)))) := by
    have h1val : f 1 = ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2)) := by
      simp [f]
    rw [← h1val]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  calc
    ENNReal.ofReal (2 * Real.pi * (1 + y ^ 2))
      = Filter.liminf f (nhdsWithin 1 (Set.Ioi 1)) := htend.liminf_eq.symm
    _ ≤ Filter.liminf g (nhdsWithin 1 (Set.Ioi 1)) := Filter.liminf_le_liminf hle
    _ ≤ Erdos114.lemniscateLength Q := h2 n hn Q hQ hdQ hcrit

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
