import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H4.R2.H4.R1.H3 (Möbius mass budget and first exterior
coefficient bound, degrees 16 through 27).

Follows Zhang (arXiv:2611.12830), Proposition `prop:new-mass`, Lemma `lem:exterior-coefficients`
at k = 1 and Section 14, in the form of the Lean development `EHP.FiniteCircleTransfer`
(`collinear_circle_mass`, `circle_excess_lower_on_chord`, `DiameterChordDisk`,
`UniversalModelGap`). Put x = 1/n, b = (1 - x)/2, the constant
U_n = 2 pi - 2 pi Gamma(-x)/Gamma(b)^2 of eq:universal-constant, the squared constant
H^2 = -Gamma(-x)/Gamma(b)^2, and the model length J_n = 2^x sqrt(pi) Gamma(x/2)/Gamma((1+x)/2).
Let L_n be the line constant (21/25 for n = 16, else 49/60), and delta half the diameter of the
critical values.
- H1 (analytic core: `prop:new-mass` with the collinear line bound, Zhang
  `collinear_circle_mass`, and the first exterior coefficient, Zhang
  `disk_exterior_coefficient_lower` and `first_exterior_coefficient_energy`): for a centered
  monic q of degree n from 16 to 27 with critical values on the unit circle, not all equal,
  there are E (the first coefficient excess) and y (the norm of the degree-n exterior
  coefficient) with 2 pi b^2 y^2 at most E, length(q) + E + L_n delta^x at most U_n, and
  b |c| - K rho at most y for every closed disk D(c, rho) with rho at most 1 that contains the
  critical values and every K at least H.
- H2 (model length; the same statement as step R1.H2.R1.H1.R1.H1.R1.H2): J_n is at most the
  length of the lemniscate of z^n - 1.
- H3 (Gamma numerics, eq:beta-gap; the statement of step R1.H2.R1.H1.R1.H1.R1.H3 for n from
  16 to 27): J_n is positive, U_n - J_n is below 739/1000, and H^2 is at most n/pi.
The main theorem centres p by a Taylor shift (this keeps the critical values and the length),
takes the chord disk of the critical values (Zhang `unit_circle_diameter_disk_of_sq_lt_three`,
diameter at most 8/5) and combines the three statements.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology ComplexConjugate

private theorem compact_diameter_pair (S : Set ℂ) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ v₁ ∈ S, ∃ v₂ ∈ S, ‖v₁ - v₂‖ = Metric.diam S := by
  obtain ⟨v, hv, hmax⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨v.1, hv.1, v.2, hv.2, ?_⟩
  apply le_antisymm
  · simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hv.1 hv.2
  · apply diam_le_of_forall_dist_le (norm_nonneg _)
    intro x hx y hy
    have h := hmax (show (x, y) ∈ S ×ˢ S from ⟨hx, hy⟩)
    simp only [Set.mem_ofPred_eq] at h
    simpa only [dist_eq_norm] using h

private theorem three_unit_chords (w a b : ℂ)
    (hw : ‖w‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |‖w - a‖ ^ 2 + ‖w - b‖ ^ 2 - ‖a - b‖ ^ 2| = ‖w - a‖ * ‖w - b‖ * ‖a + b‖ := by
  let Y : ℝ := ‖w - a‖ ^ 2 + ‖w - b‖ ^ 2 - ‖a - b‖ ^ 2
  have hY : (Y : ℂ) = (w - a) * conj (w - b) + (w - b) * conj (w - a) := by
    dsimp only [Y]
    push_cast
    simp only [← Complex.mul_conj', map_sub]
    ring
  have hs (z : ℂ) (hz : ‖z‖ = 1) : w * z * conj (w - z) = z - w := by
    calc
      _ = z * (w * conj w) - w * (z * conj z) := by rw [map_sub]; ring
      _ = z - w := by simp [Complex.mul_conj', hw, hz]
  have h : (w * a * b) * (Y : ℂ) = -(w - a) * (w - b) * (a + b) := by
    rw [hY]
    linear_combination a * (w - a) * (hs b hb) + b * (w - b) * (hs a ha)
  have hn := congrArg norm h
  simpa only [norm_mul, norm_neg, hw, ha, hb, one_mul, Complex.norm_real,
    Real.norm_eq_abs] using hn

private theorem complex_parallelogram (u v : ℂ) :
    ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Zhang `unit_circle_diameter_disk_of_sq_lt_three`: a compact subset of the unit circle
whose diameter squared is below 3 lies in the closed disk on a diameter chord. -/
private theorem unit_circle_diameter_disk (S : Set ℂ) (hS : IsCompact S)
    (hne : S.Nonempty) (hu : ∀ w ∈ S, ‖w‖ = 1) (hsmall : (diam S) ^ 2 < 3) :
    ∃ c : ℂ, ‖c‖ ^ 2 + (diam S / 2) ^ 2 = 1 ∧ ∀ w ∈ S, ‖w - c‖ ≤ diam S / 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := compact_diameter_pair S hS hne
  have ha' := hu a ha
  have hb' := hu b hb
  have hP := complex_parallelogram a b
  rw [ha', hb', hab] at hP
  have hs : 1 < ‖a + b‖ ^ 2 := by linarith only [hP, hsmall]
  let c : ℂ := (a + b) / 2
  have hc : ‖c‖ = ‖a + b‖ / 2 := by simp [c]
  refine ⟨c, by rw [hc]; linarith only [hP], ?_⟩
  intro w hw
  have hA := pow_le_pow_left₀ (norm_nonneg _) (show ‖w - a‖ ≤ diam S by
    simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hw ha) 2
  have hB := pow_le_pow_left₀ (norm_nonneg _) (show ‖w - b‖ ≤ diam S by
    simpa only [dist_eq_norm] using dist_le_diam_of_mem hS.isBounded hw hb) 2
  let x : ℝ := ‖w - a‖ ^ 2 + ‖w - b‖ ^ 2 - (diam S) ^ 2
  have hx : x ≤ 0 := by
    by_contra! h
    have hxA : x ≤ ‖w - a‖ ^ 2 := by dsimp only [x]; linarith only [hB]
    have hxB : x ≤ ‖w - b‖ ^ 2 := by dsimp only [x]; linarith only [hA]
    have hxprod := mul_le_mul hxA hxB h.le (sq_nonneg _)
    have hp := mul_pos (h.trans_le hxA) (h.trans_le hxB)
    have he := three_unit_chords w a b (hu _ hw) ha' hb'
    rw [hab] at he
    change |x| = _ at he
    rw [abs_of_pos h] at he
    have hsq : x ^ 2 = (‖w - a‖ ^ 2 * ‖w - b‖ ^ 2) * ‖a + b‖ ^ 2 := by rw [he]; ring
    nlinarith only [hxprod, hsq, mul_pos hp (sub_pos.mpr hs)]
  have hm : w - c = ((w - a) + (w - b)) / 2 := by dsimp only [c]; ring
  have hdiff : (w - a) - (w - b) = b - a := by ring
  have hpara := complex_parallelogram (w - a) (w - b)
  rw [hdiff, norm_sub_rev b a, hab] at hpara
  rw [hm, norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (sq_le_sq₀ (by positivity)
    (div_nonneg (diam_nonneg : 0 ≤ diam S) (by norm_num : (0 : ℝ) ≤ 2))).mp
  dsimp only [x] at hx
  nlinarith only [hx, hpara]

/-- `prop:new-mass` with the collinear line bound and the first exterior coefficient
(Zhang `collinear_circle_mass` and `disk_exterior_coefficient_lower`), degrees 16 to 27. -/
def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 27 →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
        F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
        (if n = 16 then (21/25:ℝ) else 49/60) < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
          (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) ''
            Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n → q.coeff (n-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
    ∃ E y : ℝ, 0 ≤ y ∧ 2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2) ^ 2 * y ^ 2 ≤ E ∧
      Erdos114.lemniscateLength q + ENNReal.ofReal E +
          ENNReal.ofReal ((if n = 16 then (21/25:ℝ) else 49/60) *
            (Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2) ^ (n:ℝ)⁻¹) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
          Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ∧
      ∀ (c : ℂ) (ρ K : ℝ), 0 < ρ → ρ ≤ 1 →
        (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z - c‖ ≤ ρ) → 0 ≤ K →
        -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ K ^ 2 →
        (1 - 1 / (n : ℝ)) / 2 * ‖c‖ - K * ρ ≤ y

/-- The lemniscate of z^n - 1 has length at least 2^(1/n) B(1/2, 1/(2n)). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ENNReal.ofReal (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Gamma numerics for n from 16 to 27: J positive, U_n - J below 739/1000, H^2 at most n/pi. -/
def H3 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 27 →
    0 < 2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
      Real.Gamma ((1 + 1 / (n : ℝ)) / 2) ∧
    2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2 -
      2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi * Real.Gamma (1 / (2 * (n : ℝ))) /
        Real.Gamma ((1 + 1 / (n : ℝ)) / 2) < 739 / 1000 ∧
    -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤ n / Real.pi

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1.H3 := by
  intro h1 h2 h3 n hn hh hline p hp hd hu ht hlen δ K hδ hK hKs
  have hn1 : 1 ≤ n := by omega
  -- Centre p by a Taylor shift.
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
  have hqt : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y := by
    obtain ⟨x, y, hx, hy, hxy⟩ := ht
    refine ⟨x - a, y - a, (hder _).2 (by simpa using hx), (hder _).2 (by simpa using hy), ?_⟩
    simpa [heval] using hxy
  obtain ⟨E, y, hy0, hyE, hmass, hdisk⟩ := h1 n hn hh hline q hqm hqd ha hqu hqt
  rw [hcv, hlenq, ← hδ] at hmass
  obtain ⟨hJ, hUJ, hH⟩ := h3 n hn hh
  have hJl := h2 n hn1
  -- Basic signs.
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hb : (1 - (n : ℝ)⁻¹) / 2 = (1 - 1 / (n : ℝ)) / 2 := by rw [one_div]
  have hb0 : 0 ≤ (1 - 1 / (n : ℝ)) / 2 := by
    have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hnpos]; linarith
    linarith
  have hE0 : 0 ≤ E := le_trans (by positivity) hyE
  have hL0 : (0 : ℝ) ≤ (if n = 16 then (21/25:ℝ) else 49/60) := by
    split_ifs <;> norm_num
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg diam_nonneg (by norm_num)
  have hLd : 0 ≤ (if n = 16 then (21/25:ℝ) else 49/60) * δ ^ (n:ℝ)⁻¹ :=
    mul_nonneg hL0 (Real.rpow_nonneg hδ0 _)
  refine ⟨E, hE0, ?_, ?_⟩
  · -- The mass budget.
    have hstep : ENNReal.ofReal (2 ^ (1 / (n : ℝ)) * Real.sqrt Real.pi *
          Real.Gamma (1 / (2 * (n : ℝ))) / Real.Gamma ((1 + 1 / (n : ℝ)) / 2)) +
          ENNReal.ofReal E + ENNReal.ofReal ((if n = 16 then (21/25:ℝ) else 49/60) *
            δ ^ (n:ℝ)⁻¹) ≤
        Erdos114.lemniscateLength p + ENNReal.ofReal E +
          ENNReal.ofReal ((if n = 16 then (21/25:ℝ) else 49/60) * δ ^ (n:ℝ)⁻¹) := by
      gcongr
      exact hJl.trans hlen
    have hchain := hstep.trans hmass
    rw [← ENNReal.ofReal_add hJ.le hE0, ← ENNReal.ofReal_add (add_nonneg hJ.le hE0) hLd,
      ENNReal.ofReal_le_ofReal_iff'] at hchain
    rcases hchain with hc | hc
    · linarith
    · linarith
  · -- The first exterior coefficient on the chord disk.
    intro C hC hsize hsmall
    set S := p.eval '' {z | p.derivative.IsRoot z} with hSdef
    have hp0 : p.derivative ≠ 0 := by
      intro h0
      have := derivative_eq_zero.mp h0
      omega
    have hSc : IsCompact S := ((Polynomial.finite_setOfPred_isRoot hp0).image _).isCompact
    obtain ⟨x0, y0, hx0, hy0', hxy0⟩ := ht
    have hSne : S.Nonempty := ⟨_, x0, hx0, rfl⟩
    have hSu : ∀ w ∈ S, ‖w‖ = 1 := by
      rintro _ ⟨z, hz, rfl⟩; exact hu z hz
    have hdiam : diam S = 2 * δ := by rw [hδ]; ring
    have hsq3 : (diam S) ^ 2 < 3 := by
      rw [hdiam]; nlinarith
    obtain ⟨c, hc1, hball⟩ := unit_circle_diameter_disk S hSc hSne hSu hsq3
    rw [hdiam, show 2 * δ / 2 = δ by ring] at hc1 hball
    have hδpos : 0 < δ := by
      have h1 : 0 < ‖p.eval x0 - p.eval y0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy0)
      have h2 : ‖p.eval x0 - p.eval y0‖ ≤ diam S := by
        simpa only [dist_eq_norm] using
          dist_le_diam_of_mem hSc.isBounded ⟨x0, hx0, rfl⟩ ⟨y0, hy0', rfl⟩
      linarith
    have hCc : C ≤ ‖c‖ := (sq_le_sq₀ hC (norm_nonneg _)).mp (by linarith only [hsize, hc1])
    have hKH : -(Real.Gamma (-(1 / (n : ℝ))) / Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2) ≤
        K ^ 2 := by
      have h3' : (n : ℝ) / Real.pi ≤ (n : ℝ) / 3 :=
        div_le_div_of_nonneg_left hnpos.le (by norm_num) Real.pi_gt_three.le
      linarith
    have hyb := hdisk c δ K hδpos (by linarith)
      (fun z hz => by
        rw [heval]
        exact hball _ ⟨z + a, (hder z).1 hz, rfl⟩) hK hKH
    rw [hb]
    have hm : max 0 ((1 - 1 / (n : ℝ)) / 2 * C - K * δ) ≤ y := by
      refine max_le hy0 ?_
      have := mul_le_mul_of_nonneg_left hCc hb0
      linarith
    have hsq := pow_le_pow_left₀ (le_max_left _ _) hm 2
    have hpi : (157 / 25 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
    calc (157 / 25 : ℝ) * ((1 - 1 / (n : ℝ)) / 2) ^ 2 *
          (max 0 ((1 - 1 / (n : ℝ)) / 2 * C - K * δ)) ^ 2
        ≤ 2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2) ^ 2 *
          (max 0 ((1 - 1 / (n : ℝ)) / 2 * C - K * δ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (sq_nonneg _))
            (sq_nonneg _)
      _ ≤ 2 * Real.pi * ((1 - 1 / (n : ℝ)) / 2) ^ 2 * y ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ E := hyE

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H3_R1
