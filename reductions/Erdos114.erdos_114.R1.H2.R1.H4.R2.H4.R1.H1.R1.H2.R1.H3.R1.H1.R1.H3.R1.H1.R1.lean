import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section


def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 15 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
    ∀ w u : ℂ, ‖u‖ = 1 →
      F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
      (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else if n = 10 then 841/1000 else
        if n = 11 then 431/500 else if n = 12 then 43/50 else if n = 13 then 827/1000 else
        if n = 14 then 33/40 else 2047/2500) <
      limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
        (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n - 1) = 0 →
    (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) =
      limUnder atTop (fun R : ℝ => 2 * (n : ℝ) * R -
        (μH[1] (F.eval ⁻¹' ((fun t : ℝ => (0 : ℂ) + 1 * (t : ℂ)) ''
          Set.Icc (-(R ^ n)) (R ^ n)))).toReal)


theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro hline hcro F hF hd hc hreal hp hm
  let n : ℕ := 8
  have hn : 8 ≤ n := by decide
  have hn15 : n ≤ 15 := by decide
  change F.natDegree = n at hd
  change F.coeff (n-1) = 0 at hc
  have hsubset : F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => (0 : ℂ) + 1 * (t : ℂ)) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨(F.eval z).re, ?_⟩
    apply Complex.ext <;> simp [(hreal z hz).1]
  have hdiam : Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (by norm_num)
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [dist_eq_norm]
      have hx' : ‖F.eval x‖ ≤ 1 := by
        rw [← Complex.re_add_im (F.eval x), (hreal x hx).1]
        simpa using (hreal x hx).2
      have hy' : ‖F.eval y‖ ≤ 1 := by
        rw [← Complex.re_add_im (F.eval y), (hreal y hy).1]
        simpa using (hreal y hy).2
      exact (norm_sub_le _ _).trans (by linarith)
    · obtain ⟨x,hx,hxv⟩ := hp
      obtain ⟨y,hy,hyv⟩ := hm
      have hder : F.derivative ≠ 0 := by
        intro he
        have hdeg := Polynomial.natDegree_derivative (p := F)
        rw [he, natDegree_zero, hd] at hdeg
        omega
      have hf : (F.eval '' {z | F.derivative.IsRoot z}).Finite :=
        (Polynomial.finite_setOfPred_isRoot hder).image _
      have h := Metric.dist_le_diam_of_mem hf.isBounded
        (show (1:ℂ) ∈ F.eval '' {z | F.derivative.IsRoot z} from ⟨x,hx,hxv⟩)
        (show (-1:ℂ) ∈ F.eval '' {z | F.derivative.IsRoot z} from ⟨y,hy,hyv⟩)
      have hdist : dist (1 : ℂ) (-1) = 2 := by rw [dist_eq_norm]; norm_num
      rwa [hdist] at h
  change (77/100:ℝ) ≤ (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))
  rw [hcro n (by omega) F hF hd hc]
  have h := hline n (by omega) hn15 F hF hd hc hdiam 0 1 (by simp) hsubset
  exact le_of_lt (by simpa [n] using h)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
