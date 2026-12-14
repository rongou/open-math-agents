import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1
import Mathlib

/-!
# Exterior-coefficient budget in degrees 8 to 15 (Erdős 114)

Reduction of `OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1.H4`. It follows
Teng Zhang, arXiv:2611.12830, Sections 10 to 13, in the form of the Lean development
`EHP` (`SelectedCircleIntervals.not_maximizing_of_diameter_cover_with_chord_mean`,
`StationaryCircleTransfer.comparison_and_equality_of_stationary_arc_row`).

Notation: `x = 1/n`, `B = (1 - x)/2`, `δ` is half the diameter of the critical values,
`U_n = 2π - 2π Γ(-x)/Γ(B)²` (`mobiusUniversalBound`), `J_n = 2^x √π Γ(x/2)/Γ((1+x)/2)` (the
length of the lemniscate of `zⁿ - 1`), and the chord weight with slope `K` is
`W_K(C, δ) = (157/25) B² max(0, B C - K δ)²`. The line deficit of a monic centered `F` with
collinear critical values on the line `w + u ℝ` is
`lim_{R→∞} (2 n R - length(F⁻¹(w + u [-Rⁿ, Rⁿ])))` (`affineLineDeficit`).

* `H1` (`collinear_line_bound_eight` ... `collinear_line_bound_fifteen`): the collinear line
  bound `CollinearLineBound n L_n` with Zhang's constants
  `L = 77/100, 41/50, 841/1000, 431/500, 43/50, 827/1000, 33/40, 2047/2500`.
* `H2` (selected route, degrees 8 to 10: `selected_circle_mass_at_maximizer_with_chord_mean`
  with `J = 8, 8, 3`, `T = 21263/10000, 2443/1000, 2759/1000`, the chord coefficient bounds
  `octic_chord_exterior_coefficient`, `nonic_chord_lower` and, in degree 10, the energy bound
  with slope `166102379/100000000`): for a centered maximizer with unit critical values there
  is `E ≥ 0` with `W_K ≤ E` for every admissible `C` and
  `length + A E + L δ^x c(δ) ≤ U_n`, where `A = 1589/1000, 61/40, 729/500` and `c(δ)` is the
  chord-mean factor `1 + x²(1 - δ²)` in degree 8 and `1` in degrees 9 and 10.
* `H3` (stationary route, every degree `n ≥ 2`: `maximizer_circle_excess_on_chord` and
  `collinear_circle_mass`): if `U_n/(2π) - 1 ≤ T ≤ K²` and the collinear line bound holds with
  `L ≥ 0`, a centered maximizer with unit critical values has `E ≥ 0` with `W_K ≤ E` and
  `length + (1 + 1/T) E + L δ^x ≤ U_n`.
* `H4` (beta numerics, `octic_universal_gap` ... `fifteen_universal_energy`, and the model
  length `2^x B(1/2, x/2) ≤ length(zⁿ - 1)`): `J_n > 0`, `U_n - J_n` is below `A_n g_n`
  (`72713/100000, 7295/10000, 7311/10000, 3681/5000, 1473/2000, 7367/10000, 737/1000,
  7371/10000`), and in degrees 11 to 15 `U_n/(2π) - 1 ≤ T_n` with
  `T = 77/25, 17/5, 93/25, 81/20, 9/2`.

`main` centres the maximizer by a Taylor shift (critical values, length and maximality are
unchanged) and combines the four statements: with `len ≥ J_n`,
`A (ℓ_n δ^x + E) ≤ A E + L δ^x c(δ) ≤ U_n - J_n < A g_n`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1

open Polynomial MeasureTheory Filter Metric
open scoped ENNReal Topology

/-- Collinear line bound in degrees 8 to 15 (Zhang `collinear_line_bound_eight` to
`collinear_line_bound_fifteen`). -/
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

/-- Selected circle mass with the chord exterior coefficient in degrees 8 to 10 (Zhang
`selected_circle_mass_at_maximizer_with_chord_mean`, `octic_chord_exterior_coefficient`,
`nonic_chord_lower`, `chordExteriorCoefficientBound_of_energy`). -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 10 →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) <
        limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q) →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 → 0 < δ →
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ C : ℝ, 0 ≤ C → C ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4/5 →
        (157/25:ℝ) * ((1-(n:ℝ)⁻¹)/2) ^ 2 * (max 0 (((1-(n:ℝ)⁻¹)/2) * C -
          (if n = 8 then (53/100:ℝ) else if n = 9 then 28/25 else 166102379/100000000) * δ)) ^ 2
          ≤ E) ∧
      Erdos114.lemniscateLength q +
          ENNReal.ofReal ((if n = 8 then (1589/1000:ℝ) else if n = 9 then 61/40 else 729/500) * E) +
          ENNReal.ofReal ((if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) *
            δ ^ (n:ℝ)⁻¹ * (if n = 8 then 1 + ((n:ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) else 1)) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
          Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

/-- Stationary circle mass for a maximizer (Zhang `maximizer_circle_excess_on_chord` and
`collinear_circle_mass`). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L T K : ℝ, 0 ≤ L → 0 < T → 0 ≤ K → T ≤ K ^ 2 →
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ T →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        L < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
    (∀ r : ℂ[X], r.Monic → r.natDegree = n →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q) →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 → 0 < δ →
    ∃ E : ℝ, 0 ≤ E ∧
      (∀ C : ℝ, 0 ≤ C → C ^ 2 + δ ^ 2 ≤ 1 → δ ≤ 4/5 →
        (157/25:ℝ) * ((1-(n:ℝ)⁻¹)/2) ^ 2 * (max 0 (((1-(n:ℝ)⁻¹)/2) * C - K * δ)) ^ 2 ≤ E) ∧
      Erdos114.lemniscateLength q + ENNReal.ofReal ((1 + 1/T) * E) +
          ENNReal.ofReal (L * δ ^ (n:ℝ)⁻¹) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
          Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

/-- Model length and beta numerics in degrees 8 to 15 (Zhang `length_model_beta_diagonal`,
`octic_universal_gap` to `fifteen_universal_gap`, `eleven_universal_energy` to
`fifteen_universal_energy`). -/
def H4 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 15 →
    ENNReal.ofReal (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) ≤ Erdos114.lemniscateLength (X ^ n - 1) ∧
    0 < 2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2) ∧
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 -
      2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) <
      (if n = 8 then (72713/100000:ℝ) else if n = 9 then 7295/10000 else
        if n = 10 then 7311/10000 else if n = 11 then 3681/5000 else
        if n = 12 then 1473/2000 else if n = 13 then 7367/10000 else
        if n = 14 then 737/1000 else 7371/10000) ∧
    (11 ≤ n → -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤
      (if n = 11 then (77/25:ℝ) else if n = 12 then 17/5 else if n = 13 then 93/25 else
        if n = 14 then 81/20 else 9/2))

/-- The budget inequality: `len ≥ J`, `len + A E + L X c ≤ U`, `U - J < A g` and `A ℓ ≤ L c`
give `ℓ X + E < g`. -/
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n hn hh p hp hd hmax hu hlen δ hδ hlo h8 h9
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
  have hqmax : ∀ r : ℂ[X], r.Monic → r.natDegree = n →
      Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q := fun r hr hrd => by
    rw [hlenq]; exact hmax r hr hrd
  have hδq : δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 := by rw [hcv]; exact hδ
  have hcut : 0 < (if n = 8 then (3/25:ℝ) else if n = 9 then 1/6 else if n = 10 then 1/4401
      else if n = 11 then 2/15609 else 1/(128*(n:ℝ)^2)) := by
    split_ifs <;> positivity
  have hδpos : 0 < δ := hcut.trans_le hlo
  have hX : 0 ≤ δ ^ (n:ℝ)⁻¹ := Real.rpow_nonneg hδpos.le _
  obtain ⟨hJl, hJ, hUJ, hT⟩ := h4 n hn hh
  have hJq := hJl.trans (hlen.trans hlenq.ge)
  by_cases hsel : n ≤ 10
  · -- Selected route, degrees 8 to 10.
    have hLeq : (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else if n = 10 then 841/1000
        else if n = 11 then 431/500 else if n = 12 then 43/50 else if n = 13 then 827/1000
        else if n = 14 then 33/40 else 2047/2500) =
        (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) := by
      interval_cases n <;> norm_num
    have hKeq : (if n = 8 then (53/100:ℝ) else if n = 9 then 28/25 else 166102379/100000000) =
        (if n = 8 then (53/100:ℝ) else if n = 9 then (28/25:ℝ) else if n = 10 then
          (166102379/100000000:ℝ) else if n = 11 then (21937411/12500000:ℝ) else if n = 12 then
          (18439089/10000000:ℝ) else if n = 13 then (24109127/12500000:ℝ) else if n = 14 then
          (100623059/50000000:ℝ) else (42426407/20000000:ℝ)) := by
      interval_cases n <;> norm_num
    obtain ⟨E, hE, hW, hmass⟩ := h2 n hn hsel
      (fun F hF hdF hcF hdiam w u hu' hcol => by
        rw [← hLeq]; exact h1 n hn hh F hF hdF hcF hdiam w u hu' hcol)
      q hqm hqd ha hqmax hqu δ hδq hδpos
    refine ⟨E, hE, ?_, fun C hC hCδ hsmall => by rw [← hKeq]; exact hW C hC hCδ hsmall⟩
    have hA : 0 < (if n = 8 then (1589/1000:ℝ) else if n = 9 then 61/40 else 729/500) := by
      split_ifs <;> norm_num
    have hc : 0 ≤ (if n = 8 then 1 + ((n:ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) else (1:ℝ)) := by
      split_ifs with h
      · subst h
        have h7 := h8 rfl
        have hsq : δ ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ((8:ℝ)⁻¹)]
      · norm_num
    have hL : 0 ≤ (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) := by
      split_ifs <;> norm_num
    have hgap : (if n = 8 then (72713/100000:ℝ) else if n = 9 then 7295/10000 else
        if n = 10 then 7311/10000 else if n = 11 then 3681/5000 else
        if n = 12 then 1473/2000 else if n = 13 then 7367/10000 else
        if n = 14 then 737/1000 else 7371/10000) =
        (if n = 8 then (1589/1000:ℝ) else if n = 9 then 61/40 else 729/500) *
        (if n = 8 then (72713/158900:ℝ) else if n = 9 then (1459/3050:ℝ) else if n = 10 then
          (2437/4860:ℝ) else if n = 11 then (94479/170000:ℝ) else if n = 12 then (25041/44000:ℝ)
          else if n = 13 then (685131/1180000:ℝ) else if n = 14 then (59697/101000:ℝ)
          else (66339/110000:ℝ)) := by
      interval_cases n <;> norm_num
    have hlL : (if n = 8 then (1589/1000:ℝ) else if n = 9 then 61/40 else 729/500) *
        (if n = 8 then (512105/1046016:ℝ) else if n = 9 then (164/305:ℝ) else if n = 10 then
          (841/1458:ℝ) else if n = 11 then (33187/51000:ℝ) else if n = 12 then (731/1100:ℝ)
          else if n = 13 then (76911/118000:ℝ) else if n = 14 then (2673/4040:ℝ)
          else (18423/27500:ℝ)) ≤
        (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else 841/1000) *
        (if n = 8 then 1 + ((n:ℝ)⁻¹) ^ 2 * (1 - δ ^ 2) else (1:ℝ)) := by
      rcases (show n = 8 ∨ n = 9 ∨ n = 10 by omega) with h | h | h
      · subst h
        have h7 := h8 rfl
        have hsq : δ ^ 2 ≤ 49/144 := by nlinarith
        norm_num
        nlinarith
      · subst h; norm_num
      · subst h; norm_num
    rw [hgap] at hUJ
    exact budget_of_mass _ _ _ _ _ _ _ E _ _ hA hE
      (mul_nonneg (mul_nonneg hL hX) hc) hX hJ hJq hmass hUJ hlL
  · -- Stationary route, degrees 11 to 15.
    have hn11 : 11 ≤ n := by omega
    have hTn := hT hn11
    have hTpos : 0 < (if n = 11 then (77/25:ℝ) else if n = 12 then 17/5 else if n = 13 then 93/25
        else if n = 14 then 81/20 else 9/2) := by
      split_ifs <;> norm_num
    have hKpos : 0 ≤ (if n = 8 then (53/100:ℝ) else if n = 9 then (28/25:ℝ) else if n = 10 then
        (166102379/100000000:ℝ) else if n = 11 then (21937411/12500000:ℝ) else if n = 12 then
        (18439089/10000000:ℝ) else if n = 13 then (24109127/12500000:ℝ) else if n = 14 then
        (100623059/50000000:ℝ) else (42426407/20000000:ℝ)) := by
      split_ifs <;> norm_num
    have hTK : (if n = 11 then (77/25:ℝ) else if n = 12 then 17/5 else if n = 13 then 93/25
        else if n = 14 then 81/20 else 9/2) ≤
        (if n = 8 then (53/100:ℝ) else if n = 9 then (28/25:ℝ) else if n = 10 then
        (166102379/100000000:ℝ) else if n = 11 then (21937411/12500000:ℝ) else if n = 12 then
        (18439089/10000000:ℝ) else if n = 13 then (24109127/12500000:ℝ) else if n = 14 then
        (100623059/50000000:ℝ) else (42426407/20000000:ℝ)) ^ 2 := by
      interval_cases n <;> norm_num
    have hL : 0 ≤ (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else if n = 10 then 841/1000
        else if n = 11 then 431/500 else if n = 12 then 43/50 else if n = 13 then 827/1000
        else if n = 14 then 33/40 else 2047/2500) := by
      split_ifs <;> norm_num
    obtain ⟨E, hE, hW, hmass⟩ := h3 n (by omega) _ _ _ hL hTpos hKpos hTK hTn (h1 n hn hh)
      q hqm hqd ha hqmax hqu δ hδq hδpos
    refine ⟨E, hE, ?_, hW⟩
    have hgap : (if n = 8 then (72713/100000:ℝ) else if n = 9 then 7295/10000 else
        if n = 10 then 7311/10000 else if n = 11 then 3681/5000 else
        if n = 12 then 1473/2000 else if n = 13 then 7367/10000 else
        if n = 14 then 737/1000 else 7371/10000) =
        (1 + 1 / (if n = 11 then (77/25:ℝ) else if n = 12 then 17/5 else if n = 13 then 93/25
          else if n = 14 then 81/20 else 9/2)) *
        (if n = 8 then (72713/158900:ℝ) else if n = 9 then (1459/3050:ℝ) else if n = 10 then
          (2437/4860:ℝ) else if n = 11 then (94479/170000:ℝ) else if n = 12 then (25041/44000:ℝ)
          else if n = 13 then (685131/1180000:ℝ) else if n = 14 then (59697/101000:ℝ)
          else (66339/110000:ℝ)) := by
      interval_cases n <;> norm_num
    have hlL : (1 + 1 / (if n = 11 then (77/25:ℝ) else if n = 12 then 17/5 else if n = 13 then
          93/25 else if n = 14 then 81/20 else 9/2)) *
        (if n = 8 then (512105/1046016:ℝ) else if n = 9 then (164/305:ℝ) else if n = 10 then
          (841/1458:ℝ) else if n = 11 then (33187/51000:ℝ) else if n = 12 then (731/1100:ℝ)
          else if n = 13 then (76911/118000:ℝ) else if n = 14 then (2673/4040:ℝ)
          else (18423/27500:ℝ)) ≤
        (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else if n = 10 then 841/1000
          else if n = 11 then 431/500 else if n = 12 then 43/50 else if n = 13 then 827/1000
          else if n = 14 then 33/40 else 2047/2500) * 1 := by
      interval_cases n <;> norm_num
    rw [hgap] at hUJ
    exact budget_of_mass _ _ _ _ 1 _ _ E _ _ (by positivity) hE
      (by rw [mul_one]; exact mul_nonneg hL hX) hX hJ hJq (by rw [mul_one]; exact hmass) hUJ hlL

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1
