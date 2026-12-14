import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

private theorem budget_of_mass (A ℓ g L c U J E X : ℝ) (len : ℝ≥0∞)
    (hA : 0 < A) (hE : 0 ≤ E) (hLXc : 0 ≤ L * X * c) (hX : 0 ≤ X) (hJ : 0 < J)
    (hJl : ENNReal.ofReal J ≤ len)
    (hmass : len + ENNReal.ofReal (A * E) + ENNReal.ofReal (L * X * c) ≤ ENNReal.ofReal U)
    (hgap : U - J < A * g) (hlL : A * ℓ ≤ L * c) : ℓ * X + E < g := by
  have hAE : 0 ≤ A * E := mul_nonneg hA.le hE
  have h1 : ENNReal.ofReal (J + A * E + L * X * c) ≤ ENNReal.ofReal U := by
    rw [ENNReal.ofReal_add (add_nonneg hJ.le hAE) hLXc, ENNReal.ofReal_add hJ.le hAE]
    calc _ ≤ len + ENNReal.ofReal (A * E) + ENNReal.ofReal (L * X * c) := by gcongr
      _ ≤ _ := hmass
  have h2 : J + A * E + L * X * c ≤ U := by
    rcases ENNReal.ofReal_le_ofReal_iff'.mp h1 with h | h
    · exact h
    · linarith
  have h3 : A * ℓ * X ≤ L * c * X := mul_le_mul_of_nonneg_right hlL hX
  have h4 : A * (ℓ * X + E) < A * g := by nlinarith
  exact lt_of_mul_lt_mul_left h4 hA.le


/-- Selected circle mass with eight exterior modes, after centering the maximizer. -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 8 → q.coeff (8-1) = 0 →
    (∀ r : ℂ[X], r.Monic → r.natDegree = 8 → Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q) →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 → 0 < δ →
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ C : ℝ, 0 ≤ C → C^2+δ^2 ≤ 1 → δ ≤ 4/5 →
        (157/25:ℝ)*((1-(8:ℝ)⁻¹)/2)^2*(max 0 (((1-(8:ℝ)⁻¹)/2)*C-(53/100:ℝ)*δ))^2 ≤ E) ∧
      Erdos114.lemniscateLength q + ENNReal.ofReal ((1589/1000:ℝ)*E) +
        ENNReal.ofReal ((77/100:ℝ)*δ^(8:ℝ)⁻¹*(1 + ((8:ℝ)⁻¹)^2 * (1 - δ^2))) ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)

/-- Model lower bound and gamma gap. -/
def H2 : Prop :=
  ENNReal.ofReal (2 ^ (1 / (8 : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (8 : ℝ))) / Real.Gamma ((1 + 1 / (8 : ℝ)) / 2)) ≤ Erdos114.lemniscateLength (X ^ 8 - 1) ∧
  0 < (2 ^ (1 / (8 : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (8 : ℝ))) / Real.Gamma ((1 + 1 / (8 : ℝ)) / 2)) ∧
  (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2) - (2 ^ (1 / (8 : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (8 : ℝ))) / Real.Gamma ((1 + 1 / (8 : ℝ)) / 2)) < 72713/100000

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro hm hn p hp hd hmax hu δ hδ hlo hhi
  -- Centre `p` by a Taylor shift.
  obtain ⟨a, ha⟩ : ∃ a : ℂ, (taylor a p).coeff (8 - 1) = 0 := by
    have hdeg : (hasseDeriv (8 - 1) p).natDegree = 1 := by
      rw [natDegree_hasseDeriv, hd] <;> omega
    have hne : hasseDeriv (8 - 1) p ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; exact zero_ne_one hdeg
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (hasseDeriv (8 - 1) p)
      (by rw [degree_eq_natDegree hne, hdeg]; exact one_ne_zero)
    exact ⟨a, by rw [taylor_coeff]; exact ha⟩
  set q := taylor a p with hqdef
  have hqd : q.natDegree = 8 := by rw [hqdef, natDegree_taylor, hd]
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
  have hqmax : ∀ r : ℂ[X], r.Monic → r.natDegree = 8 →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q := fun r hr hrd => by
    rw [hlenq]; exact hmax r hr hrd
  have hδq : δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 := by rw [hcv]; exact hδ
  have hpos : 0 < δ := by linarith
  obtain ⟨E,hE,hW,hmass⟩ := hm q hqm hqd ha hqmax hqu δ hδq hpos
  obtain ⟨hJl,hJ,hUJ⟩ := hn
  have hlen : Erdos114.lemniscateLength (X ^ 8 - 1) ≤ Erdos114.lemniscateLength p :=
    hmax _ (monic_X_pow_sub_C 1 (by decide)) natDegree_X_pow_sub_C
  have hJq := hJl.trans (hlen.trans hlenq.ge)
  have hX : 0 ≤ δ ^ (8:ℝ)⁻¹ := Real.rpow_nonneg hpos.le _
  have hsq : δ^2 ≤ (3/25:ℝ)^2 := pow_le_pow_left₀ hpos.le hhi 2
  have hc : 0 ≤ (1 + ((8:ℝ)⁻¹)^2 * (1 - δ^2)) := by norm_num <;> linarith
  have hLXc : 0 ≤ (77/100:ℝ)*δ^(8:ℝ)⁻¹*(1 + ((8:ℝ)⁻¹)^2 * (1 - δ^2)) :=
    mul_nonneg (mul_nonneg (by norm_num) hX) hc
  have hlL : (1589/1000:ℝ)*(55847/113500:ℝ) ≤ (77/100:ℝ)*(1 + ((8:ℝ)⁻¹)^2 * (1 - δ^2)) := by norm_num <;> linarith
  refine ⟨E, ?_, ?_⟩
  · apply budget_of_mass (1589/1000) (55847/113500) (72713/158900) (77/100) (1 + ((8:ℝ)⁻¹)^2 * (1 - δ^2)) (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2) (2 ^ (1 / (8 : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (8 : ℝ))) / Real.Gamma ((1 + 1 / (8 : ℝ)) / 2)) E (δ^(8:ℝ)⁻¹)
      (Erdos114.lemniscateLength q) (by norm_num) hE hLXc hX hJ hJq hmass ?_ hlL
    norm_num at hUJ ⊢
    exact hUJ
  · intro C hC hCδ hsmall
    have hw := hW C hC hCδ hsmall
    have hmax' : max 0 (((1-(8:ℝ)⁻¹)/2)*C-(1459/1000:ℝ)*δ) ≤
        max 0 (((1-(8:ℝ)⁻¹)/2)*C-(53/100:ℝ)*δ) :=
      max_le_max le_rfl (by norm_num <;> linarith)
    have hpow := pow_le_pow_left₀ (le_max_left _ _) hmax' 2
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hw

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
