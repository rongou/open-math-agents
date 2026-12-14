import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
open Polynomial MeasureTheory Set

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    (∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 2 * (1/1700 : ℝ)) →
    ∃ (τ : ℝ) (G : ℂ[X]) (σ : ℂ), 0 < τ ∧ τ ≤ (1/3390 : ℝ) ∧
      G.Monic ∧ G.natDegree = n ∧ G.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, G.derivative.IsRoot x → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
        G.eval x = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))) ∧
      (∃ x : ℂ, G.derivative.IsRoot x ∧ G.eval x = 1 / (1 - Complex.I * (τ : ℂ))) ∧
      (∃ y : ℂ, G.derivative.IsRoot y ∧ G.eval y = -1 / (1 + Complex.I * (τ : ℂ))) ∧
      σ ^ n = 2 * Complex.I * (τ : ℂ) ∧
      Erdos114.lemniscateLength q = Erdos114.lemniscateLength
        (1 + C (2 * Complex.I * (τ : ℂ)) * G.comp (C σ⁻¹ * X))

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (τ : ℝ) (G : ℂ[X]), 0 < τ → τ ≤ (1/3390 : ℝ) →
    G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
    (∀ x : ℂ, G.derivative.IsRoot x → ∃ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 ∧
      G.eval x = (r : ℂ) / (1 - Complex.I * (τ : ℂ) * (r : ℂ))) →
    (∃ x : ℂ, G.derivative.IsRoot x ∧ G.eval x = 1 / (1 - Complex.I * (τ : ℂ))) →
    (∃ y : ℂ, G.derivative.IsRoot y ∧ G.eval y = -1 / (1 + Complex.I * (τ : ℂ))) →
    ∃ (F : ℂ[X]) (P : ℝ → ℂ[X]), F.Monic ∧ F.natDegree = n ∧ F.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) ∧
      (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) ∧
      (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) ∧
      P 0 = F ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = n ∧
        ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
          (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) ∧
      P 1 = G

def H3 : Prop :=
  ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
    0 < τ → τ ≤ 1/3390 →
    F.Monic → F.natDegree = 9 → F.coeff (9-1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) →
    (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = 9 ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    σ ^ 9 = 2 * Complex.I * (τ : ℂ) →
    Erdos114.lemniscateLength
        (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X)) ≤
      Erdos114.lemniscateLength (X ^ 9 - 1)


theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 q hq hd hunit hpos hsmall
  have hder : q.derivative ≠ 0 := by
    intro he
    have hd' := Polynomial.natDegree_derivative (p := q)
    rw [he, natDegree_zero, hd] at hd'
    omega
  have hfin : (q.eval '' {z | q.derivative.IsRoot z}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hder).image _
  have hm : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y := by
    by_contra! h
    have hzero : Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) ≤ 0 := by
      apply Metric.diam_le_of_forall_dist_le le_rfl
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      change dist (q.eval x) (q.eval y) ≤ 0
      rw [h x y hx hy, dist_self]
    linarith
  have hs : ∀ x y : ℂ, q.derivative.IsRoot x → q.derivative.IsRoot y →
      ‖q.eval x - q.eval y‖ ≤ 2 * (1/1700:ℝ) := by
    intro x y hx hy
    have hh := Metric.dist_le_diam_of_mem hfin.isBounded
      (show q.eval x ∈ q.eval '' {z | q.derivative.IsRoot z} from ⟨x,hx,rfl⟩)
      (show q.eval y ∈ q.eval '' {z | q.derivative.IsRoot z} from ⟨y,hy,rfl⟩)
    rw [dist_eq_norm] at hh
    linarith
  obtain ⟨τ,G,σ,hτ,hτ0,hGm,hGd,hGc,hGcv,hGp,hGn,hσ,hlen⟩ :=
    h1 9 (by norm_num) q hq hd hunit hm hs
  obtain ⟨F,P,hFm,hFd,hFc,hFre,hp1,hm1,hP0,hflow,hP1⟩ :=
    h2 9 (by norm_num) τ G hτ hτ0 hGm hGd hGc hGcv hGp hGn
  rw [hlen, ← hP1]
  exact h3 τ F P σ hτ hτ0 hFm hFd hFc hFre hp1 hm1 hP0 hflow hσ

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
