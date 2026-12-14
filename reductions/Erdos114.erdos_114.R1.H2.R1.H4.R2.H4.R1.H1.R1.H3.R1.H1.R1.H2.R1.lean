import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ,
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
            Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      ∀ w u : ℂ, ‖u‖ = 1 →
        p.eval '' {z | p.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L * (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
          limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
            (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
              Set.Icc (-(R^n)) (R^n)))).toReal)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ, 0 ≤ L →
    (∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      ∀ w u : ℂ, ‖u‖ = 1 →
        p.eval '' {z | p.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L * (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹ ≤
          limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
            (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
              Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
      (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
      0 < Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 →
      Erdos114.lemniscateLength q + ENNReal.ofReal
        (L * (Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2) ^ (n : ℝ)⁻¹ *
          (1 + ((n : ℝ)⁻¹) ^ 2 *
            (1 - (Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2) ^ 2))) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
          Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)


theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro hl hm n hn L hL hline p hp hd hu hpos
  -- Centre `p` by a Taylor shift.
  obtain ⟨a, ha⟩ : ∃ a : ℂ, (taylor a p).coeff (n - 1) = 0 := by
    have hdeg : (hasseDeriv (n - 1) p).natDegree = 1 := by
      rw [natDegree_hasseDeriv, hd]; omega
    have hne : hasseDeriv (n - 1) p ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; exact zero_ne_one hdeg
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (hasseDeriv (n - 1) p)
      (by rw [degree_eq_natDegree hne, hdeg]; exact one_ne_zero)
    exact ⟨a, by rw [taylor_coeff]; exact ha⟩
  set q := taylor a p with hqdef
  have hqd : q.natDegree = n := by rw [hqdef, natDegree_taylor, hd]
  have hqm : q.Monic := by
    rw [Monic, hqdef, leadingCoeff_taylor]; exact hp
  have heval : ∀ z, q.eval z = p.eval (z + a) := by
    intro z; rw [hqdef, taylor_eval]
  have hder : ∀ z, q.derivative.IsRoot z ↔ p.derivative.IsRoot (z + a) := by
    intro z
    rw [hqdef, taylor_apply, derivative_comp, IsRoot.def, IsRoot.def, eval_mul, eval_comp]
    simp
  have hcv : q.eval '' {z | q.derivative.IsRoot z} = p.eval '' {z | p.derivative.IsRoot z} := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z + a, (hder z).1 hz, (heval z).symm⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w - a, (hder _).2 (by simpa using hw), ?_⟩
      show q.eval (w - a) = p.eval w
      rw [heval, sub_add_cancel]
  have hlenq : Erdos114.lemniscateLength q = Erdos114.lemniscateLength p := by
    have hset : Erdos114.lemniscate q =
        (IsometryEquiv.addRight a) ⁻¹' Erdos114.lemniscate p := by
      ext z
      simp [Erdos114.lemniscate, heval]
    rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, hset,
      IsometryEquiv.hausdorffMeasure_preimage]
  have hqu : ∀ z, q.derivative.IsRoot z → ‖q.eval z‖ = 1 := fun z hz => by
    rw [heval]; exact hu _ ((hder z).1 hz)
  have hposq : 0 < Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 := by rwa [hcv]
  have h := hm n hn L hL (hl n hn L hline) q hqm hqd ha hqu hposq
  rwa [hlenq, hcv] at h

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
