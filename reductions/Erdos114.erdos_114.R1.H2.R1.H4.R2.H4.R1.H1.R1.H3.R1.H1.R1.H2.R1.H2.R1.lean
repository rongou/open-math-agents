import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

private lemma diam_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    have h : dist x y ≤ dist v.1 v.2 := hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)
    simpa only [dist_eq_norm] using h


def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ ≤ 1) →
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) ∧
      ∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
        (((F β) ^ 2 % (F β).derivative).coeff j) β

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
    Erdos114.lemniscateLength (F 0) +
        ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
          (‖(C (1 / 2 : ℂ) * ((F 0) ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
          ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2) +
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1 - 1 / ((k:ℝ) + 2)) ξ)) atTop
          ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)) ≤
      ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ, 0 ≤ L →
    (∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      ∀ w u : ℂ, ‖u‖ = 1 →
        p.eval '' {z | p.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L * (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
          limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
            (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
              Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
      (((F β) ^ 2 % (F β).derivative).coeff j) β) →
    (∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
        (C ((((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ^ (F ((r:ℂ) * ξ)).natDegree)⁻¹ *
          (F ((r:ℂ) * ξ)).comp (C (((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
          C (star ((r:ℂ) * ξ)))).toReal)) →
    ∀ x y : ℂ, (F 0).derivative.IsRoot x → (F 0).derivative.IsRoot y →
      (F 0).eval x ≠ (F 0).eval y →
      ENNReal.ofReal (L * (‖(F 0).eval x - (F 0).eval y‖ / 2) ^ (n:ℝ)⁻¹) * (∫⁻ ξ : ℂ, ENNReal.ofReal ((‖1-ξ*((F 0).eval x)‖*‖1-ξ*((F 0).eval y)‖)^(-(n:ℝ)⁻¹)) ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1))) ≤
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1 - 1 / ((k:ℝ) + 2)) ξ)) atTop
          ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1))

def H4 : Prop :=
  ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 → ∀ t : ℝ, 0 ≤ t →
    ENNReal.ofReal (1+t^2*(1-(‖a-b‖/2)^2)) ≤
      ∫⁻ ξ : ℂ, ENNReal.ofReal ((‖1-ξ*a‖*‖1-ξ*b‖)^(-t)) ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1))


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn L hL hline q hq hd hc hu hpos
  obtain ⟨F, hF0, hF, hder⟩ := h1 n hn q hq hd hc (fun z hz => (hu z hz).le)
  subst hF0
  have Hmass := h2 n hn F hF hder hu _ (fun _ _ => rfl)
  set S := (F 0).eval '' {z | (F 0).derivative.IsRoot z} with hS
  have hdiam : Metric.diam S ≠ 0 := by intro h; rw [h] at hpos; norm_num at hpos
  have hd0 : (F 0).derivative ≠ 0 := by
    intro h0
    have h1' := Polynomial.derivative_eq_zero.mp h0
    omega
  have hfin : S.Finite := (Polynomial.finite_setOfPred_isRoot hd0).image _
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hdiam (by rw [h, Metric.diam_empty])
  obtain ⟨v₁, ⟨x, hx, rfl⟩, v₂, ⟨y, hy, rfl⟩, hdist⟩ := diam_pair S hfin.isCompact hne
  have hxy : (F 0).eval x ≠ (F 0).eval y := by
    intro he
    apply hdiam
    rw [← hdist]
    simp only [he, sub_self, norm_zero]
  have H := h3 n hn L hL hline F hF hder hu _ (fun _ _ => rfl) x y hx hy hxy
  have hpair := h4 _ _ (hu x hx) (hu y hy) (n:ℝ)⁻¹ (by positivity)
  have hfactor : 0 ≤ L * (‖(F 0).eval x - (F 0).eval y‖ / 2) ^ (n:ℝ)⁻¹ :=
    mul_nonneg hL (Real.rpow_nonneg (by positivity) _)
  have hbound := (mul_le_mul' (le_refl (ENNReal.ofReal (L * (‖(F 0).eval x - (F 0).eval y‖ / 2) ^ (n:ℝ)⁻¹))) hpair).trans H
  rw [← ENNReal.ofReal_mul hfactor, hdist] at hbound
  exact (add_le_add (le_add_right le_rfl) hbound).trans Hmass

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
