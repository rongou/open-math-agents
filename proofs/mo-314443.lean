import OMAStatements.S_mo_314443
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_314443

open OMA.S_mo_314443

private lemma decreasingRearrangement_antitone {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) : Antitone (decreasingRearrangement μ f) := by
  intro t₁ t₂ ht
  refine sInf_le_sInf fun s hs => ?_
  exact le_trans hs ht

private lemma decreasingRearrangement_ofReal_antitone {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) :
    Antitone (fun t : ℝ => decreasingRearrangement μ f (ENNReal.ofReal t)) :=
  fun _ _ h => decreasingRearrangement_antitone μ f (ENNReal.ofReal_le_ofReal h)

private lemma decreasingRearrangement_ofReal_measurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) :
    Measurable (fun t : ℝ => decreasingRearrangement μ f (ENNReal.ofReal t)) :=
  (decreasingRearrangement_ofReal_antitone μ f).measurable

private lemma measure_support_le_of_decreasingRearrangement_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) {t : ℝ≥0∞} (hf : decreasingRearrangement μ f t = 0) :
    μ {x | (0 : ℝ≥0∞) < ENNReal.ofReal |f x|} ≤ t := by
  have hset : {x | (0 : ℝ≥0∞) < ENNReal.ofReal |f x|} =
      ⋃ n : ℕ, {x | ((n + 1 : ℝ≥0∞)⁻¹) < ENNReal.ofReal |f x|} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      have hfx : 0 < |f x| := ENNReal.ofReal_pos.mp hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hfx
      refine ⟨n, ?_⟩
      have h1 : ((n + 1 : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [h1]
      exact (ENNReal.ofReal_lt_ofReal_iff hfx).mpr hn
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt bot_le hn
  have hmono : Monotone (fun n : ℕ => {x | ((n + 1 : ℝ≥0∞)⁻¹) < ENNReal.ofReal |f x|}) := by
    intro m n hmn x hx
    change ((n + 1 : ℝ≥0∞)⁻¹) < ENNReal.ofReal |f x|
    change ((m + 1 : ℝ≥0∞)⁻¹) < ENNReal.ofReal |f x| at hx
    refine lt_of_le_of_lt ?_ hx
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.add_le_add_right hmn 1)
  rw [hset, hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℝ≥0∞)⁻¹) := by
    rw [ENNReal.inv_pos]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
  have hlt : decreasingRearrangement μ f t < ((n + 1 : ℝ≥0∞)⁻¹) := by
    rwa [hf]
  rcases sInf_lt_iff.mp hlt with ⟨s, hs_mem, hs_lt⟩
  refine le_trans (measure_mono fun x hx => lt_trans hs_lt hx) hs_mem

private lemma decreasingRearrangement_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ) (t₁ t₂ : ℝ≥0∞) :
    decreasingRearrangement μ (fun x => f x * g x) (t₁ + t₂) ≤
      decreasingRearrangement μ f t₁ * decreasingRearrangement μ g t₂ := by
  by_cases hf0 : decreasingRearrangement μ f t₁ = 0
  · rw [hf0, zero_mul, nonpos_iff_eq_zero]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε _ _ => ?_
    rw [zero_add]
    refine sInf_le ?_
    have hsub : {x | (ε : ℝ≥0∞) < ENNReal.ofReal |f x * g x|} ⊆
        {x | (0 : ℝ≥0∞) < ENNReal.ofReal |f x|} := by
      intro x hx
      have hpos : 0 < |f x * g x| := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hx)
      rw [abs_mul] at hpos
      exact ENNReal.ofReal_pos.mpr (pos_of_mul_pos_left hpos (abs_nonneg _))
    exact le_trans (measure_mono hsub)
      (le_trans (measure_support_le_of_decreasingRearrangement_eq_zero μ f hf0) le_self_add)
  by_cases hg0 : decreasingRearrangement μ g t₂ = 0
  · rw [hg0, mul_zero, nonpos_iff_eq_zero]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε _ _ => ?_
    rw [zero_add]
    refine sInf_le ?_
    have hsub : {x | (ε : ℝ≥0∞) < ENNReal.ofReal |f x * g x|} ⊆
        {x | (0 : ℝ≥0∞) < ENNReal.ofReal |g x|} := by
      intro x hx
      have hpos : 0 < |f x * g x| := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hx)
      rw [abs_mul] at hpos
      exact ENNReal.ofReal_pos.mpr (pos_of_mul_pos_right hpos (abs_nonneg _))
    exact le_trans (measure_mono hsub)
      (le_trans (measure_support_le_of_decreasingRearrangement_eq_zero μ g hg0) le_add_self)
  by_cases hfT : decreasingRearrangement μ f t₁ = ⊤
  · rw [hfT, ENNReal.top_mul hg0]
    exact le_top
  by_cases hgT : decreasingRearrangement μ g t₂ = ⊤
  · rw [hgT, ENNReal.mul_top hf0]
    exact le_top
  have hle : ∀ s₁ s₂ : ℝ≥0∞,
      μ {x | s₁ < ENNReal.ofReal |f x|} ≤ t₁ →
      μ {x | s₂ < ENNReal.ofReal |g x|} ≤ t₂ →
      decreasingRearrangement μ (fun x => f x * g x) (t₁ + t₂) ≤ s₁ * s₂ := by
    intro s₁ s₂ hs₁ hs₂
    refine sInf_le ?_
    have hsub : {x | s₁ * s₂ < ENNReal.ofReal |f x * g x|} ⊆
        {x | s₁ < ENNReal.ofReal |f x|} ∪ {x | s₂ < ENNReal.ofReal |g x|} := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hmul : ENNReal.ofReal |f x * g x| ≤ s₁ * s₂ := by
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
        exact mul_le_mul' hnot.1 hnot.2
      exact not_lt_of_ge hmul hx
    exact le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) (add_le_add hs₁ hs₂))
  have hstep1 : ∀ s₁ : ℝ≥0∞, μ {x | s₁ < ENNReal.ofReal |f x|} ≤ t₁ →
      decreasingRearrangement μ (fun x => f x * g x) (t₁ + t₂) ≤
        s₁ * decreasingRearrangement μ g t₂ := by
    intro s₁ hs₁
    by_cases hs₁T : s₁ = ⊤
    · rw [hs₁T, ENNReal.top_mul hg0]
      exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    by_cases hs₁0 : s₁ = 0
    · have hgt : decreasingRearrangement μ g t₂ < decreasingRearrangement μ g t₂ + 1 :=
        ENNReal.lt_add_right hgT one_ne_zero
      rcases sInf_lt_iff.mp hgt with ⟨s₂, hs₂, _⟩
      have h := hle s₁ s₂ hs₁ hs₂
      rw [hs₁0, zero_mul] at h ⊢
      exact le_trans h bot_le
    have hδ_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / s₁ := by
      rw [ENNReal.div_pos_iff]
      exact ⟨by exact_mod_cast hε.ne', hs₁T⟩
    have hgt : decreasingRearrangement μ g t₂ <
        decreasingRearrangement μ g t₂ + (ε : ℝ≥0∞) / s₁ :=
      ENNReal.lt_add_right hgT hδ_pos.ne'
    rcases sInf_lt_iff.mp hgt with ⟨s₂, hs₂, hs₂_lt⟩
    calc decreasingRearrangement μ (fun x => f x * g x) (t₁ + t₂)
        ≤ s₁ * s₂ := hle s₁ s₂ hs₁ hs₂
      _ ≤ s₁ * (decreasingRearrangement μ g t₂ + (ε : ℝ≥0∞) / s₁) :=
          mul_le_mul' le_rfl hs₂_lt.le
      _ = s₁ * decreasingRearrangement μ g t₂ + s₁ * ((ε : ℝ≥0∞) / s₁) := mul_add _ _ _
      _ = s₁ * decreasingRearrangement μ g t₂ + (ε : ℝ≥0∞) := by
          rw [ENNReal.mul_div_cancel hs₁0 hs₁T]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hδ_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / decreasingRearrangement μ g t₂ := by
    rw [ENNReal.div_pos_iff]
    exact ⟨by exact_mod_cast hε.ne', hgT⟩
  have hgt : decreasingRearrangement μ f t₁ <
      decreasingRearrangement μ f t₁ + (ε : ℝ≥0∞) / decreasingRearrangement μ g t₂ :=
    ENNReal.lt_add_right hfT hδ_pos.ne'
  rcases sInf_lt_iff.mp hgt with ⟨s₁, hs₁, hs₁_lt⟩
  calc decreasingRearrangement μ (fun x => f x * g x) (t₁ + t₂)
      ≤ s₁ * decreasingRearrangement μ g t₂ := hstep1 s₁ hs₁
    _ ≤ (decreasingRearrangement μ f t₁ + (ε : ℝ≥0∞) / decreasingRearrangement μ g t₂) *
          decreasingRearrangement μ g t₂ := mul_le_mul' hs₁_lt.le le_rfl
    _ = decreasingRearrangement μ f t₁ * decreasingRearrangement μ g t₂ +
          ((ε : ℝ≥0∞) / decreasingRearrangement μ g t₂) * decreasingRearrangement μ g t₂ :=
        add_mul _ _ _
    _ = decreasingRearrangement μ f t₁ * decreasingRearrangement μ g t₂ + (ε : ℝ≥0∞) := by
        rw [ENNReal.div_mul_cancel hg0 hgT]

private lemma lintegral_Ioi_scale_inv {c : ℝ} (hc : 0 < c) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ t in Set.Ioi (0 : ℝ), F (c * t) * ENNReal.ofReal t⁻¹ ∂volume =
      ∫⁻ u in Set.Ioi (0 : ℝ), F u * ENNReal.ofReal u⁻¹ ∂volume := by
  let G : ℝ → ℝ≥0∞ :=
    (Set.Ioi (0 : ℝ)).indicator (fun u => F u * ENNReal.ofReal u⁻¹)
  let H : ℝ → ℝ≥0∞ :=
    (Set.Ioi (0 : ℝ)).indicator (fun t => F (c * t) * ENNReal.ofReal t⁻¹)
  have hG : Measurable G :=
    (hF.mul (ENNReal.measurable_ofReal.comp measurable_inv)).indicator measurableSet_Ioi
  have hH : Measurable H :=
    ((hF.comp (measurable_const.mul measurable_id)).mul
      (ENNReal.measurable_ofReal.comp measurable_inv)).indicator measurableSet_Ioi
  have hmap : Measure.map (fun t : ℝ => c * t) volume = ENNReal.ofReal c⁻¹ • volume := by
    rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc)]
  have h1 : ∫⁻ u, G u ∂(Measure.map (fun t : ℝ => c * t) volume) =
      ∫⁻ t, G (c * t) ∂volume :=
    lintegral_map hG (measurable_const.mul measurable_id)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
  have h2 : ∀ t : ℝ, G (c * t) = ENNReal.ofReal c⁻¹ * H t := by
    intro t
    by_cases ht : 0 < t
    · have hct : 0 < c * t := mul_pos hc ht
      simp only [G, H, Set.indicator_of_mem (Set.mem_Ioi.mpr hct),
        Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      rw [mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      ring
    · have hct : ¬ 0 < c * t := by
        intro h
        exact ht (pos_of_mul_pos_right h hc.le)
      simp only [G, H, Set.indicator_of_notMem (show c * t ∉ Set.Ioi (0 : ℝ) from hct),
        Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht), mul_zero]
  simp_rw [h2] at h1
  rw [lintegral_const_mul _ hH] at h1
  have hc_ne0 : ENNReal.ofReal c⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).ne'
  have hc_neT : ENNReal.ofReal c⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have h3 := (ENNReal.mul_right_inj hc_ne0 hc_neT).mp h1
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  exact h3.symm

private lemma lorentzHolderConst_pos {p₁ p₂ : ℝ} (hp1 : 0 < p₁) (hp2 : 0 < p₂) :
    0 < lorentzHolderConst p₁ p₂ := by
  unfold lorentzHolderConst
  have h1 : 0 < 1 + p₁ / p₂ := by positivity
  have h2 : 0 < 1 + p₂ / p₁ := by positivity
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

private lemma lorentzHolderConst_eq_rpow_theta {p p₁ p₂ : ℝ} (hp : 0 < p) (hp1 : 0 < p₁)
    (hp2 : 0 < p₂) (hpeq : p⁻¹ = p₁⁻¹ + p₂⁻¹) :
    (p / p₁) ^ (-p₁⁻¹) * (p / p₂) ^ (-p₂⁻¹) = lorentzHolderConst p₁ p₂ := by
  have h1 : (p / p₁)⁻¹ = 1 + p₁ / p₂ := by
    rw [inv_div, div_eq_mul_inv, hpeq, mul_add, mul_inv_cancel₀ hp1.ne', ← div_eq_mul_inv]
  have h2 : (p / p₂)⁻¹ = 1 + p₂ / p₁ := by
    rw [inv_div, div_eq_mul_inv, hpeq, mul_add, mul_inv_cancel₀ hp2.ne', add_comm, ← div_eq_mul_inv]
  unfold lorentzHolderConst
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), h1,
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), h2]

private lemma decreasingRearrangement_eq_zero_of_lorentzNorm_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {p : ℝ} {q : ℝ≥0∞} {f : α → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : lorentzNorm μ p q f = 0) :
    ∀ t : ℝ, 0 < t → decreasingRearrangement μ f (ENNReal.ofReal t) = 0 := by
  intro t₀ ht₀
  unfold lorentzNorm at hf
  split_ifs at hf with hqT
  · have hle : ENNReal.ofReal (t₀ ^ p⁻¹) * decreasingRearrangement μ f (ENNReal.ofReal t₀) ≤ 0 := by
      rw [← hf]
      exact le_iSup
        (fun t : Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal (t.1 ^ p⁻¹) * decreasingRearrangement μ f (ENNReal.ofReal t.1))
        ⟨t₀, ht₀⟩
    have heq : ENNReal.ofReal (t₀ ^ p⁻¹) * decreasingRearrangement μ f (ENNReal.ofReal t₀) = 0 :=
      nonpos_iff_eq_zero.mp hle
    rcases mul_eq_zero.mp heq with h | h
    · exact absurd h (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht₀ _)).ne'
    · exact h
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqT
    have hint0 :
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (t ^ p⁻¹) * decreasingRearrangement μ f (ENNReal.ofReal t)) ^ q.toReal *
            ENNReal.ofReal t⁻¹ ∂volume = 0 := by
      rcases ENNReal.rpow_eq_zero_iff.mp hf with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith [inv_pos.mpr hq_pos]
    let c : ℝ≥0∞ :=
      (ENNReal.ofReal ((t₀ / 2) ^ p⁻¹) * decreasingRearrangement μ f (ENNReal.ofReal t₀)) ^
        q.toReal * ENNReal.ofReal t₀⁻¹
    have hsub : Set.Ioo (t₀ / 2) t₀ ⊆ Set.Ioi (0 : ℝ) := by
      intro x hx
      exact Set.mem_Ioi.mpr (by linarith [hx.1])
    have hbound : c * volume (Set.Ioo (t₀ / 2) t₀) ≤ 0 := by
      rw [← hint0, ← setLIntegral_const]
      refine le_trans ?_ (lintegral_mono_set hsub)
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      refine mul_le_mul' ?_ ?_
      · refine ENNReal.rpow_le_rpow ?_ hq_pos.le
        refine mul_le_mul' ?_ (decreasingRearrangement_ofReal_antitone μ f ht.2.le)
        refine ENNReal.ofReal_le_ofReal ?_
        exact Real.rpow_le_rpow (by linarith) ht.1.le (inv_nonneg.mpr hp.le)
      · exact ENNReal.ofReal_le_ofReal (inv_anti₀ ht_pos ht.2.le)
    have hvol : volume (Set.Ioo (t₀ / 2) t₀) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hc0 : c = 0 := (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hbound)).resolve_right hvol
    have h1 : (ENNReal.ofReal ((t₀ / 2) ^ p⁻¹) *
        decreasingRearrangement μ f (ENNReal.ofReal t₀)) ^ q.toReal = 0 :=
      (mul_eq_zero.mp hc0).resolve_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr ht₀)).ne'
    have h2 : ENNReal.ofReal ((t₀ / 2) ^ p⁻¹) *
        decreasingRearrangement μ f (ENNReal.ofReal t₀) = 0 := by
      rcases ENNReal.rpow_eq_zero_iff.mp h1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith
    exact (mul_eq_zero.mp h2).resolve_left
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)).ne'

private lemma lorentzNorm_eq_zero_of_forall_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {p : ℝ} {q : ℝ≥0∞} {f : α → ℝ} (hq : 0 < q)
    (hf : ∀ t : ℝ, 0 < t → decreasingRearrangement μ f (ENNReal.ofReal t) = 0) :
    lorentzNorm μ p q f = 0 := by
  unfold lorentzNorm
  split_ifs with hqT
  · refine le_antisymm ?_ bot_le
    refine iSup_le fun t => ?_
    rw [hf t.1 t.2, mul_zero]
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqT
    have hint : ∫⁻ t in Set.Ioi (0 : ℝ),
        (ENNReal.ofReal (t ^ p⁻¹) * decreasingRearrangement μ f (ENNReal.ofReal t)) ^ q.toReal *
          ENNReal.ofReal t⁻¹ ∂volume = 0 := by
      have hzero : ∫⁻ _t in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) ∂volume = 0 := lintegral_zero
      rw [← hzero]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hf t ht, mul_zero, ENNReal.zero_rpow_of_pos hq_pos, zero_mul]
    rw [hint, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq_pos)]

private lemma lorentz_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p p₁ p₂ : ℝ) (hp : 0 < p) (hp1 : 0 < p₁) (hp2 : 0 < p₂)
    (hpeq : p⁻¹ = p₁⁻¹ + p₂⁻¹)
    (q q₁ q₂ : ℝ≥0∞) (hq : 0 < q) (hq1 : 0 < q₁) (hq2 : 0 < q₂)
    (hqeq : q⁻¹ = q₁⁻¹ + q₂⁻¹)
    (f g : α → ℝ) :
    lorentzNorm μ p q (fun x => f x * g x) ≤
      ENNReal.ofReal (lorentzHolderConst p₁ p₂) *
        lorentzNorm μ p₁ q₁ f * lorentzNorm μ p₂ q₂ g := by
  have hC_pos : 0 < lorentzHolderConst p₁ p₂ := lorentzHolderConst_pos hp1 hp2
  have hC_ne0 : ENNReal.ofReal (lorentzHolderConst p₁ p₂) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hC_pos).ne'
  let θ : ℝ := p / p₁
  let η : ℝ := p / p₂
  have hθ : 0 < θ := div_pos hp hp1
  have hη : 0 < η := div_pos hp hp2
  have hθη : θ + η = 1 := by
    dsimp only [θ, η]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← hpeq, mul_inv_cancel₀ hp.ne']
  by_cases hf0 : lorentzNorm μ p₁ q₁ f = 0
  · have hfz := decreasingRearrangement_eq_zero_of_lorentzNorm_eq_zero μ hp1 hq1 hf0
    have hfg0 : lorentzNorm μ p q (fun x => f x * g x) = 0 := by
      refine lorentzNorm_eq_zero_of_forall_eq_zero μ hq fun t ht => ?_
      have htsplit : ENNReal.ofReal t = ENNReal.ofReal (θ * t) + ENNReal.ofReal (η * t) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, hθη, one_mul]
      rw [htsplit]
      have hle := decreasingRearrangement_mul_le μ f g (ENNReal.ofReal (θ * t))
        (ENNReal.ofReal (η * t))
      rw [hfz (θ * t) (mul_pos hθ ht), zero_mul] at hle
      exact nonpos_iff_eq_zero.mp hle
    rw [hfg0]
    exact bot_le
  by_cases hg0 : lorentzNorm μ p₂ q₂ g = 0
  · have hgz := decreasingRearrangement_eq_zero_of_lorentzNorm_eq_zero μ hp2 hq2 hg0
    have hfg0 : lorentzNorm μ p q (fun x => f x * g x) = 0 := by
      refine lorentzNorm_eq_zero_of_forall_eq_zero μ hq fun t ht => ?_
      have htsplit : ENNReal.ofReal t = ENNReal.ofReal (θ * t) + ENNReal.ofReal (η * t) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, hθη, one_mul]
      rw [htsplit]
      have hle := decreasingRearrangement_mul_le μ f g (ENNReal.ofReal (θ * t))
        (ENNReal.ofReal (η * t))
      rw [hgz (η * t) (mul_pos hη ht), mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    rw [hfg0]
    exact bot_le
  by_cases hfT : lorentzNorm μ p₁ q₁ f = ⊤
  · rw [hfT, ENNReal.mul_top hC_ne0, ENNReal.top_mul hg0]
    exact le_top
  by_cases hgT : lorentzNorm μ p₂ q₂ g = ⊤
  · rw [hgT, ENNReal.mul_top (mul_ne_zero hC_ne0 hf0)]
    exact le_top
  let F : ℝ → ℝ≥0∞ :=
    fun t => ENNReal.ofReal (t ^ p⁻¹) *
      decreasingRearrangement μ (fun x => f x * g x) (ENNReal.ofReal t)
  let F₁ : ℝ → ℝ≥0∞ :=
    fun t => ENNReal.ofReal (t ^ p₁⁻¹) * decreasingRearrangement μ f (ENNReal.ofReal t)
  let F₂ : ℝ → ℝ≥0∞ :=
    fun t => ENNReal.ofReal (t ^ p₂⁻¹) * decreasingRearrangement μ g (ENNReal.ofReal t)
  let C : ℝ≥0∞ := ENNReal.ofReal (lorentzHolderConst p₁ p₂)
  have hF₁_meas : Measurable F₁ :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (decreasingRearrangement_ofReal_measurable μ f)
  have hF₂_meas : Measurable F₂ :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (decreasingRearrangement_ofReal_measurable μ g)
  have hpt : ∀ t : ℝ, 0 < t → F t ≤ C * F₁ (θ * t) * F₂ (η * t) := by
    intro t ht
    have htsplit : ENNReal.ofReal t = ENNReal.ofReal (θ * t) + ENNReal.ofReal (η * t) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, hθη, one_mul]
    have hrearr : decreasingRearrangement μ (fun x => f x * g x) (ENNReal.ofReal t) ≤
        decreasingRearrangement μ f (ENNReal.ofReal (θ * t)) *
          decreasingRearrangement μ g (ENNReal.ofReal (η * t)) := by
      rw [htsplit]
      exact decreasingRearrangement_mul_le μ f g _ _
    have hpow : t ^ p⁻¹ =
        lorentzHolderConst p₁ p₂ * (θ * t) ^ p₁⁻¹ * (η * t) ^ p₂⁻¹ := by
      rw [← lorentzHolderConst_eq_rpow_theta hp hp1 hp2 hpeq,
        Real.mul_rpow hθ.le ht.le, Real.mul_rpow hη.le ht.le, hpeq, Real.rpow_add ht]
      have hθc : θ ^ (-p₁⁻¹) * θ ^ p₁⁻¹ = 1 := by
        rw [← Real.rpow_add hθ, neg_add_cancel, Real.rpow_zero]
      have hηc : η ^ (-p₂⁻¹) * η ^ p₂⁻¹ = 1 := by
        rw [← Real.rpow_add hη, neg_add_cancel, Real.rpow_zero]
      calc t ^ p₁⁻¹ * t ^ p₂⁻¹
          = (θ ^ (-p₁⁻¹) * θ ^ p₁⁻¹) * t ^ p₁⁻¹ * ((η ^ (-p₂⁻¹) * η ^ p₂⁻¹) * t ^ p₂⁻¹) := by
            rw [hθc, hηc, one_mul, one_mul]
        _ = θ ^ (-p₁⁻¹) * η ^ (-p₂⁻¹) * (θ ^ p₁⁻¹ * t ^ p₁⁻¹) * (η ^ p₂⁻¹ * t ^ p₂⁻¹) := by ring
    dsimp only [F, F₁, F₂, C]
    calc ENNReal.ofReal (t ^ p⁻¹) *
          decreasingRearrangement μ (fun x => f x * g x) (ENNReal.ofReal t)
        ≤ ENNReal.ofReal (t ^ p⁻¹) *
            (decreasingRearrangement μ f (ENNReal.ofReal (θ * t)) *
              decreasingRearrangement μ g (ENNReal.ofReal (η * t))) :=
          mul_le_mul' le_rfl hrearr
      _ = ENNReal.ofReal (lorentzHolderConst p₁ p₂) *
            ENNReal.ofReal ((θ * t) ^ p₁⁻¹) * ENNReal.ofReal ((η * t) ^ p₂⁻¹) *
            (decreasingRearrangement μ f (ENNReal.ofReal (θ * t)) *
              decreasingRearrangement μ g (ENNReal.ofReal (η * t))) := by
          rw [hpow, ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg (by positivity) _)),
            ENNReal.ofReal_mul hC_pos.le]
      _ = ENNReal.ofReal (lorentzHolderConst p₁ p₂) *
            (ENNReal.ofReal ((θ * t) ^ p₁⁻¹) *
              decreasingRearrangement μ f (ENNReal.ofReal (θ * t))) *
            (ENNReal.ofReal ((η * t) ^ p₂⁻¹) *
              decreasingRearrangement μ g (ENNReal.ofReal (η * t))) := by ring
  by_cases hq1T : q₁ = ⊤ <;> by_cases hq2T : q₂ = ⊤
  · -- Case 1: q₁ = ⊤, q₂ = ⊤ (hence q = ⊤)
    have hqT : q = ⊤ := by
      rw [hq1T, hq2T, ENNReal.inv_top, add_zero] at hqeq
      exact ENNReal.inv_eq_zero.mp hqeq
    simp only [lorentzNorm, hqT, hq1T, hq2T, ↓reduceIte]
    refine iSup_le fun t => ?_
    have h1 : F₁ (θ * t.1) ≤ ⨆ s : Set.Ioi (0 : ℝ), F₁ s.1 :=
      le_iSup (fun s : Set.Ioi (0 : ℝ) => F₁ s.1) ⟨θ * t.1, mul_pos hθ t.2⟩
    have h2 : F₂ (η * t.1) ≤ ⨆ s : Set.Ioi (0 : ℝ), F₂ s.1 :=
      le_iSup (fun s : Set.Ioi (0 : ℝ) => F₂ s.1) ⟨η * t.1, mul_pos hη t.2⟩
    exact le_trans (hpt t.1 t.2) (mul_le_mul' (mul_le_mul' le_rfl h1) h2)
  · -- Case 2: q₁ = ⊤, q₂ ≠ ⊤ (hence q = q₂ ≠ ⊤)
    have hqq2 : q = q₂ := by
      rw [hq1T, ENNReal.inv_top, zero_add] at hqeq
      exact inv_injective hqeq
    have hr_pos : 0 < q₂.toReal := ENNReal.toReal_pos hq2.ne' hq2T
    let N₁ : ℝ≥0∞ := lorentzNorm μ p₁ ⊤ f
    have hN₁_eq : N₁ = ⨆ s : Set.Ioi (0 : ℝ), F₁ s.1 := by
      simp [N₁, lorentzNorm, F₁]
    have hint_le :
        ∫⁻ t in Set.Ioi (0 : ℝ), F t ^ q₂.toReal * ENNReal.ofReal t⁻¹ ∂volume ≤
          (C * N₁) ^ q₂.toReal *
            ∫⁻ u in Set.Ioi (0 : ℝ), F₂ u ^ q₂.toReal * ENNReal.ofReal u⁻¹ ∂volume := by
      calc ∫⁻ t in Set.Ioi (0 : ℝ), F t ^ q₂.toReal * ENNReal.ofReal t⁻¹ ∂volume
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
              ((C * N₁) ^ q₂.toReal * (F₂ (η * t) ^ q₂.toReal * ENNReal.ofReal t⁻¹)) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
            have h1 : F₁ (θ * t) ≤ N₁ := by
              rw [hN₁_eq]
              exact le_iSup (fun s : Set.Ioi (0 : ℝ) => F₁ s.1) ⟨θ * t, mul_pos hθ ht⟩
            have h2 : F t ≤ (C * N₁) * F₂ (η * t) :=
              le_trans (hpt t ht) (mul_le_mul' (mul_le_mul' le_rfl h1) le_rfl)
            calc F t ^ q₂.toReal * ENNReal.ofReal t⁻¹
                ≤ ((C * N₁) * F₂ (η * t)) ^ q₂.toReal * ENNReal.ofReal t⁻¹ :=
                  mul_le_mul' (ENNReal.rpow_le_rpow h2 hr_pos.le) le_rfl
              _ = (C * N₁) ^ q₂.toReal * (F₂ (η * t) ^ q₂.toReal * ENNReal.ofReal t⁻¹) := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, mul_assoc]
        _ = (C * N₁) ^ q₂.toReal *
              ∫⁻ t in Set.Ioi (0 : ℝ), F₂ (η * t) ^ q₂.toReal * ENNReal.ofReal t⁻¹ ∂volume := by
            refine lintegral_const_mul _ ?_
            exact ((hF₂_meas.comp (measurable_const.mul measurable_id)).pow_const _).mul
              (ENNReal.measurable_ofReal.comp measurable_inv)
        _ = (C * N₁) ^ q₂.toReal *
              ∫⁻ u in Set.Ioi (0 : ℝ), F₂ u ^ q₂.toReal * ENNReal.ofReal u⁻¹ ∂volume := by
            rw [lintegral_Ioi_scale_inv hη (hF₂_meas.pow_const _)]
    have hmain := ENNReal.rpow_le_rpow hint_le (inv_nonneg.mpr hr_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr_pos.le),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one] at hmain
    simpa only [lorentzNorm, hqq2, hq1T, hq2T, ↓reduceIte, N₁, F, F₂, C] using hmain
  · -- Case 3: q₁ ≠ ⊤, q₂ = ⊤ (hence q = q₁ ≠ ⊤)
    have hqq1 : q = q₁ := by
      rw [hq2T, ENNReal.inv_top, add_zero] at hqeq
      exact inv_injective hqeq
    have hr_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq1.ne' hq1T
    let N₂ : ℝ≥0∞ := lorentzNorm μ p₂ ⊤ g
    have hN₂_eq : N₂ = ⨆ s : Set.Ioi (0 : ℝ), F₂ s.1 := by
      simp [N₂, lorentzNorm, F₂]
    have hint_le :
        ∫⁻ t in Set.Ioi (0 : ℝ), F t ^ q₁.toReal * ENNReal.ofReal t⁻¹ ∂volume ≤
          (C * N₂) ^ q₁.toReal *
            ∫⁻ u in Set.Ioi (0 : ℝ), F₁ u ^ q₁.toReal * ENNReal.ofReal u⁻¹ ∂volume := by
      calc ∫⁻ t in Set.Ioi (0 : ℝ), F t ^ q₁.toReal * ENNReal.ofReal t⁻¹ ∂volume
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
              ((C * N₂) ^ q₁.toReal * (F₁ (θ * t) ^ q₁.toReal * ENNReal.ofReal t⁻¹)) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
            have h2 : F₂ (η * t) ≤ N₂ := by
              rw [hN₂_eq]
              exact le_iSup (fun s : Set.Ioi (0 : ℝ) => F₂ s.1) ⟨η * t, mul_pos hη ht⟩
            have h1 : F t ≤ (C * N₂) * F₁ (θ * t) := by
              calc F t ≤ C * F₁ (θ * t) * F₂ (η * t) := hpt t ht
                _ ≤ C * F₁ (θ * t) * N₂ := mul_le_mul' le_rfl h2
                _ = (C * N₂) * F₁ (θ * t) := by ring
            calc F t ^ q₁.toReal * ENNReal.ofReal t⁻¹
                ≤ ((C * N₂) * F₁ (θ * t)) ^ q₁.toReal * ENNReal.ofReal t⁻¹ :=
                  mul_le_mul' (ENNReal.rpow_le_rpow h1 hr_pos.le) le_rfl
              _ = (C * N₂) ^ q₁.toReal * (F₁ (θ * t) ^ q₁.toReal * ENNReal.ofReal t⁻¹) := by
                  rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, mul_assoc]
        _ = (C * N₂) ^ q₁.toReal *
              ∫⁻ t in Set.Ioi (0 : ℝ), F₁ (θ * t) ^ q₁.toReal * ENNReal.ofReal t⁻¹ ∂volume := by
            refine lintegral_const_mul _ ?_
            exact ((hF₁_meas.comp (measurable_const.mul measurable_id)).pow_const _).mul
              (ENNReal.measurable_ofReal.comp measurable_inv)
        _ = (C * N₂) ^ q₁.toReal *
              ∫⁻ u in Set.Ioi (0 : ℝ), F₁ u ^ q₁.toReal * ENNReal.ofReal u⁻¹ ∂volume := by
            rw [lintegral_Ioi_scale_inv hθ (hF₁_meas.pow_const _)]
    have hmain := ENNReal.rpow_le_rpow hint_le (inv_nonneg.mpr hr_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr_pos.le),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one] at hmain
    have hcomm : C * N₂ *
        (∫⁻ u in Set.Ioi (0 : ℝ), F₁ u ^ q₁.toReal * ENNReal.ofReal u⁻¹ ∂volume) ^ q₁.toReal⁻¹ =
        C * (∫⁻ u in Set.Ioi (0 : ℝ), F₁ u ^ q₁.toReal * ENNReal.ofReal u⁻¹ ∂volume) ^ q₁.toReal⁻¹ *
          N₂ := by ring
    rw [hcomm] at hmain
    simpa only [lorentzNorm, hqq1, hq1T, hq2T, ↓reduceIte, N₂, F, F₁, C] using hmain
  · -- Case 4: q₁ ≠ ⊤, q₂ ≠ ⊤ (hence q ≠ ⊤)
    have hqT : q ≠ ⊤ := by
      intro hT
      rw [hT, ENNReal.inv_top] at hqeq
      have h1 : q₁⁻¹ = 0 := (add_eq_zero.mp hqeq.symm).1
      exact hq1T (ENNReal.inv_eq_zero.mp h1)
    have hr_pos : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqT
    have hr1_pos : 0 < q₁.toReal := ENNReal.toReal_pos hq1.ne' hq1T
    have hr2_pos : 0 < q₂.toReal := ENNReal.toReal_pos hq2.ne' hq2T
    have hreq : q.toReal⁻¹ = q₁.toReal⁻¹ + q₂.toReal⁻¹ := by
      have h1 := congrArg ENNReal.toReal hqeq
      rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hq1.ne')
        (ENNReal.inv_ne_top.mpr hq2.ne'), ENNReal.toReal_inv, ENNReal.toReal_inv] at h1
      exact h1
    let a₁ : ℝ := q₁.toReal / q.toReal
    let a₂ : ℝ := q₂.toReal / q.toReal
    have ha₁_pos : 0 < a₁ := div_pos hr1_pos hr_pos
    have ha₂_pos : 0 < a₂ := div_pos hr2_pos hr_pos
    have ha₁₂ : a₁.HolderConjugate a₂ := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, ?_⟩
      · dsimp only [a₁]
        rw [one_lt_div hr_pos]
        have : q₁.toReal⁻¹ < q.toReal⁻¹ := by linarith [inv_pos.mpr hr2_pos]
        exact (inv_lt_inv₀ hr1_pos hr_pos).mp this
      · dsimp only [a₁, a₂]
        rw [inv_div, inv_div, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← hreq,
          mul_inv_cancel₀ hr_pos.ne']
    let G₁ : ℝ → ℝ≥0∞ := fun t => F₁ (θ * t) ^ q.toReal * (ENNReal.ofReal t⁻¹) ^ (1 / a₁)
    let G₂ : ℝ → ℝ≥0∞ := fun t => F₂ (η * t) ^ q.toReal * (ENNReal.ofReal t⁻¹) ^ (1 / a₂)
    have hG₁_meas : Measurable G₁ :=
      ((hF₁_meas.comp (measurable_const.mul measurable_id)).pow_const _).mul
        ((ENNReal.measurable_ofReal.comp measurable_inv).pow_const _)
    have hG₂_meas : Measurable G₂ :=
      ((hF₂_meas.comp (measurable_const.mul measurable_id)).pow_const _).mul
        ((ENNReal.measurable_ofReal.comp measurable_inv).pow_const _)
    have hG_mul : ∀ t : ℝ,
        (F₁ (θ * t) ^ q.toReal * F₂ (η * t) ^ q.toReal) * ENNReal.ofReal t⁻¹ =
          (G₁ * G₂) t := by
      intro t
      dsimp only [Pi.mul_apply, G₁, G₂]
      have hpow_inv : (ENNReal.ofReal t⁻¹) ^ (1 / a₁) * (ENNReal.ofReal t⁻¹) ^ (1 / a₂) =
          ENNReal.ofReal t⁻¹ := by
        rw [← ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal t⁻¹) (1 / a₁) (1 / a₂)
            (by positivity) (by positivity),
          one_div, one_div, ha₁₂.inv_add_inv_eq_one, ENNReal.rpow_one]
      calc (F₁ (θ * t) ^ q.toReal * F₂ (η * t) ^ q.toReal) * ENNReal.ofReal t⁻¹
          = (F₁ (θ * t) ^ q.toReal * F₂ (η * t) ^ q.toReal) *
              ((ENNReal.ofReal t⁻¹) ^ (1 / a₁) * (ENNReal.ofReal t⁻¹) ^ (1 / a₂)) := by
            rw [hpow_inv]
        _ = (F₁ (θ * t) ^ q.toReal * (ENNReal.ofReal t⁻¹) ^ (1 / a₁)) *
              (F₂ (η * t) ^ q.toReal * (ENNReal.ofReal t⁻¹) ^ (1 / a₂)) := by ring
    have hint_le :
        ∫⁻ t in Set.Ioi (0 : ℝ), F t ^ q.toReal * ENNReal.ofReal t⁻¹ ∂volume ≤
          C ^ q.toReal *
            ((∫⁻ u in Set.Ioi (0 : ℝ), F₁ u ^ q₁.toReal * ENNReal.ofReal u⁻¹ ∂volume) ^ (1 / a₁) *
             (∫⁻ u in Set.Ioi (0 : ℝ), F₂ u ^ q₂.toReal * ENNReal.ofReal u⁻¹ ∂volume) ^ (1 / a₂)) := by
      calc ∫⁻ t in Set.Ioi (0 : ℝ), F t ^ q.toReal * ENNReal.ofReal t⁻¹ ∂volume
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ), (C ^ q.toReal * (G₁ * G₂) t) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
            have h1 : F t ^ q.toReal ≤ C ^ q.toReal * F₁ (θ * t) ^ q.toReal * F₂ (η * t) ^ q.toReal := by
              calc F t ^ q.toReal
                  ≤ (C * F₁ (θ * t) * F₂ (η * t)) ^ q.toReal :=
                    ENNReal.rpow_le_rpow (hpt t ht) hr_pos.le
                _ = C ^ q.toReal * F₁ (θ * t) ^ q.toReal * F₂ (η * t) ^ q.toReal := by
                    rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
                      ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le]
            rw [← hG_mul t]
            calc F t ^ q.toReal * ENNReal.ofReal t⁻¹
                ≤ (C ^ q.toReal * F₁ (θ * t) ^ q.toReal * F₂ (η * t) ^ q.toReal) *
                    ENNReal.ofReal t⁻¹ := mul_le_mul' h1 le_rfl
              _ = C ^ q.toReal * ((F₁ (θ * t) ^ q.toReal * F₂ (η * t) ^ q.toReal) *
                    ENNReal.ofReal t⁻¹) := by ring
        _ = C ^ q.toReal * ∫⁻ t in Set.Ioi (0 : ℝ), (G₁ * G₂) t ∂volume :=
            lintegral_const_mul _ (hG₁_meas.mul hG₂_meas)
        _ ≤ C ^ q.toReal *
              ((∫⁻ t in Set.Ioi (0 : ℝ), G₁ t ^ a₁ ∂volume) ^ (1 / a₁) *
               (∫⁻ t in Set.Ioi (0 : ℝ), G₂ t ^ a₂ ∂volume) ^ (1 / a₂)) := by
            refine mul_le_mul' le_rfl ?_
            exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Ioi (0 : ℝ))) ha₁₂
              hG₁_meas.aemeasurable hG₂_meas.aemeasurable
        _ = C ^ q.toReal *
              ((∫⁻ u in Set.Ioi (0 : ℝ), F₁ u ^ q₁.toReal * ENNReal.ofReal u⁻¹ ∂volume) ^ (1 / a₁) *
               (∫⁻ u in Set.Ioi (0 : ℝ), F₂ u ^ q₂.toReal * ENNReal.ofReal u⁻¹ ∂volume) ^ (1 / a₂)) := by
            have heq1 : ∫⁻ t in Set.Ioi (0 : ℝ), G₁ t ^ a₁ ∂volume =
                ∫⁻ u in Set.Ioi (0 : ℝ), F₁ u ^ q₁.toReal * ENNReal.ofReal u⁻¹ ∂volume := by
              have hfun : (fun t : ℝ => G₁ t ^ a₁) =
                  (fun t : ℝ => F₁ (θ * t) ^ q₁.toReal * ENNReal.ofReal t⁻¹) := by
                ext t
                dsimp only [G₁]
                rw [ENNReal.mul_rpow_of_nonneg _ _ ha₁_pos.le,
                  ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div,
                  inv_mul_cancel₀ ha₁_pos.ne', ENNReal.rpow_one]
                dsimp only [a₁]
                rw [mul_div_cancel₀ _ hr_pos.ne']
              rw [hfun]
              exact lintegral_Ioi_scale_inv hθ (hF₁_meas.pow_const _)
            have heq2 : ∫⁻ t in Set.Ioi (0 : ℝ), G₂ t ^ a₂ ∂volume =
                ∫⁻ u in Set.Ioi (0 : ℝ), F₂ u ^ q₂.toReal * ENNReal.ofReal u⁻¹ ∂volume := by
              have hfun : (fun t : ℝ => G₂ t ^ a₂) =
                  (fun t : ℝ => F₂ (η * t) ^ q₂.toReal * ENNReal.ofReal t⁻¹) := by
                ext t
                dsimp only [G₂]
                rw [ENNReal.mul_rpow_of_nonneg _ _ ha₂_pos.le,
                  ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div,
                  inv_mul_cancel₀ ha₂_pos.ne', ENNReal.rpow_one]
                dsimp only [a₂]
                rw [mul_div_cancel₀ _ hr_pos.ne']
              rw [hfun]
              exact lintegral_Ioi_scale_inv hη (hF₂_meas.pow_const _)
            rw [heq1, heq2]
    have hmain := ENNReal.rpow_le_rpow hint_le (inv_nonneg.mpr hr_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr_pos.le),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr_pos.le),
      ← ENNReal.rpow_mul, mul_inv_cancel₀ hr_pos.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hmain
    have hexp1 : 1 / a₁ * q.toReal⁻¹ = q₁.toReal⁻¹ := by
      dsimp only [a₁]
      field_simp [hr_pos.ne', hr1_pos.ne']
    have hexp2 : 1 / a₂ * q.toReal⁻¹ = q₂.toReal⁻¹ := by
      dsimp only [a₂]
      field_simp [hr_pos.ne', hr2_pos.ne']
    rw [hexp1, hexp2, ← mul_assoc] at hmain
    simpa only [lorentzNorm, hqT, hq1T, hq2T, ↓reduceIte, F, F₁, F₂, C] using hmain

private lemma lorentzNorm_power_Ioo_eq_one {p : ℝ} (hp : 0 < p) :
    lorentzNorm volume p ⊤ (fun x : ℝ => if x ∈ Set.Ioo (0 : ℝ) 1 then x ^ (-p⁻¹) else 0) = 1 := by
  let f : ℝ → ℝ := fun x => if x ∈ Set.Ioo (0 : ℝ) 1 then x ^ (-p⁻¹) else 0
  have hle : lorentzNorm volume p ⊤ f ≤ 1 := by
    simp only [lorentzNorm, ↓reduceIte]
    refine iSup_le fun t => ?_
    have ht : 0 < t.1 := t.2
    have hrearr : decreasingRearrangement volume f (ENNReal.ofReal t.1) ≤
        ENNReal.ofReal (t.1 ^ (-p⁻¹)) := by
      refine sInf_le ?_
      have hsub : {x : ℝ | ENNReal.ofReal (t.1 ^ (-p⁻¹)) < ENNReal.ofReal |f x|} ⊆
          Set.Ioo (0 : ℝ) t.1 := by
        intro x hx
        have hpos : 0 < |f x| := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hx)
        have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := by
          by_contra hnot
          have hfx0 : f x = 0 := if_neg hnot
          rw [hfx0, abs_zero] at hpos
          exact lt_irrefl 0 hpos
        have hlt : t.1 ^ (-p⁻¹) < |f x| := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hx
        have hfx : |f x| = x ^ (-p⁻¹) := by
          simp only [f, if_pos hx_mem, abs_of_pos (Real.rpow_pos_of_pos hx_mem.1 _)]
        rw [hfx] at hlt
        refine ⟨hx_mem.1, ?_⟩
        by_contra hge
        push Not at hge
        have hle' : x ^ (-p⁻¹) ≤ t.1 ^ (-p⁻¹) :=
          Real.rpow_le_rpow_of_nonpos ht hge (neg_nonpos.mpr (inv_nonneg.mpr hp.le))
        linarith
      calc volume {x : ℝ | ENNReal.ofReal (t.1 ^ (-p⁻¹)) < ENNReal.ofReal |f x|}
          ≤ volume (Set.Ioo (0 : ℝ) t.1) := measure_mono hsub
        _ = ENNReal.ofReal (t.1 - 0) := Real.volume_Ioo
        _ = ENNReal.ofReal t.1 := by rw [sub_zero]
    calc ENNReal.ofReal (t.1 ^ p⁻¹) * decreasingRearrangement volume f (ENNReal.ofReal t.1)
        ≤ ENNReal.ofReal (t.1 ^ p⁻¹) * ENNReal.ofReal (t.1 ^ (-p⁻¹)) :=
          mul_le_mul' le_rfl hrearr
      _ = ENNReal.ofReal (t.1 ^ p⁻¹ * t.1 ^ (-p⁻¹)) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)).symm
      _ = 1 := by
          rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hge : 1 ≤ lorentzNorm volume p ⊤ f := by
    simp only [lorentzNorm, ↓reduceIte]
    have ht : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    refine le_trans ?_ (le_iSup (fun t : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (t.1 ^ p⁻¹) * decreasingRearrangement volume f (ENNReal.ofReal t.1)) ⟨1 / 2, ht⟩)
    have hrearr : ENNReal.ofReal ((1 / 2 : ℝ) ^ (-p⁻¹)) ≤
        decreasingRearrangement volume f (ENNReal.ofReal (1 / 2 : ℝ)) := by
      refine le_sInf fun s hs => ?_
      by_contra hlt
      push Not at hlt
      have hs_neT : s ≠ ⊤ := ne_top_of_lt hlt
      have hr_lt : s.toReal < (1 / 2 : ℝ) ^ (-p⁻¹) := by
        rw [← ENNReal.ofReal_toReal hs_neT] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by norm_num) _)).mp hlt
      have hexists : ∃ t' : ℝ, (1 / 2 : ℝ) < t' ∧ t' < 1 ∧ s.toReal < t' ^ (-p⁻¹) := by
        by_cases hr0 : s.toReal ≤ 0
        · refine ⟨3 / 4, by norm_num, by norm_num, ?_⟩
          exact lt_of_le_of_lt hr0 (Real.rpow_pos_of_pos (by norm_num) _)
        · push Not at hr0
          have hhalf_lt : (1 / 2 : ℝ) < s.toReal ^ (-p) := by
            have h1 := Real.rpow_lt_rpow_of_neg hr0 hr_lt (neg_lt_zero.mpr hp)
            have h2 : ((1 / 2 : ℝ) ^ (-p⁻¹)) ^ (-p) = 1 / 2 := by
              rw [← Real.rpow_mul (by norm_num), neg_mul_neg, inv_mul_cancel₀ hp.ne', Real.rpow_one]
            rwa [h2] at h1
          let t' : ℝ := (1 / 2 + min 1 (s.toReal ^ (-p))) / 2
          have hmin_gt : (1 / 2 : ℝ) < min 1 (s.toReal ^ (-p)) :=
            lt_min (by norm_num) hhalf_lt
          have ht'_gt : (1 / 2 : ℝ) < t' := by dsimp only [t']; linarith
          have ht'_lt1 : t' < 1 := by
            dsimp only [t']
            linarith [min_le_left (1 : ℝ) (s.toReal ^ (-p))]
          have ht'_lt_sr : t' < s.toReal ^ (-p) := by
            dsimp only [t']
            linarith [min_le_right (1 : ℝ) (s.toReal ^ (-p))]
          have ht'_pos : 0 < t' := by linarith
          have hpow_gt : s.toReal < t' ^ (-p⁻¹) := by
            have h1 := Real.rpow_lt_rpow_of_neg ht'_pos ht'_lt_sr (neg_lt_zero.mpr (inv_pos.mpr hp))
            have h2 : (s.toReal ^ (-p)) ^ (-p⁻¹) = s.toReal := by
              rw [← Real.rpow_mul hr0.le, neg_mul_neg, mul_inv_cancel₀ hp.ne', Real.rpow_one]
            rwa [h2] at h1
          exact ⟨t', ht'_gt, ht'_lt1, hpow_gt⟩
      rcases hexists with ⟨t', ht'_gt, ht'_lt1, hr_lt'⟩
      have hsub : Set.Ioo (0 : ℝ) t' ⊆ {x : ℝ | s < ENNReal.ofReal |f x|} := by
        intro x hx
        change s < ENNReal.ofReal |f x|
        have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 ht'_lt1⟩
        have hfx : |f x| = x ^ (-p⁻¹) := by
          simp only [f, if_pos hx_mem, abs_of_pos (Real.rpow_pos_of_pos hx_mem.1 _)]
        have hle' : t' ^ (-p⁻¹) ≤ x ^ (-p⁻¹) :=
          Real.rpow_le_rpow_of_nonpos hx.1 hx.2.le (neg_nonpos.mpr (inv_nonneg.mpr hp.le))
        rw [← ENNReal.ofReal_toReal hs_neT, hfx]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hx.1 _)).mpr
          (lt_of_lt_of_le hr_lt' hle')
      have hvol_lt : ENNReal.ofReal (1 / 2 : ℝ) < volume {x : ℝ | s < ENNReal.ofReal |f x|} := by
        calc ENNReal.ofReal (1 / 2 : ℝ)
            < ENNReal.ofReal t' := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ht'_gt
          _ = volume (Set.Ioo (0 : ℝ) t') := by rw [Real.volume_Ioo, sub_zero]
          _ ≤ volume {x : ℝ | s < ENNReal.ofReal |f x|} := measure_mono hsub
      exact not_lt_of_ge hs hvol_lt
    calc (1 : ℝ≥0∞)
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ p⁻¹ * (1 / 2 : ℝ) ^ (-p⁻¹)) := by
          rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ p⁻¹) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-p⁻¹)) :=
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ p⁻¹) *
            decreasingRearrangement volume f (ENNReal.ofReal (1 / 2 : ℝ)) :=
          mul_le_mul' le_rfl hrearr
  exact le_antisymm hle hge

private lemma lorentzNorm_power_sub_Ioo_eq_one {p : ℝ} (hp : 0 < p) :
    lorentzNorm volume p ⊤
      (fun x : ℝ => if x ∈ Set.Ioo (0 : ℝ) 1 then (1 - x) ^ (-p⁻¹) else 0) = 1 := by
  let g : ℝ → ℝ := fun x => if x ∈ Set.Ioo (0 : ℝ) 1 then (1 - x) ^ (-p⁻¹) else 0
  let f : ℝ → ℝ := fun y => if y ∈ Set.Ioo (0 : ℝ) 1 then y ^ (-p⁻¹) else 0
  have hrearr_eq : decreasingRearrangement volume g = decreasingRearrangement volume f := by
    ext t
    unfold decreasingRearrangement
    congr 1
    ext s
    change volume {x : ℝ | s < ENNReal.ofReal |g x|} ≤ t ↔
      volume {y : ℝ | s < ENNReal.ofReal |f y|} ≤ t
    have hset : {x : ℝ | s < ENNReal.ofReal |g x|} =
        (fun x : ℝ => 1 - x) ⁻¹' {y : ℝ | s < ENNReal.ofReal |f y|} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, g, f]
      have hiff : x ∈ Set.Ioo (0 : ℝ) 1 ↔ 1 - x ∈ Set.Ioo (0 : ℝ) 1 := by
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · rw [if_pos hx, if_pos (hiff.mp hx)]
      · rw [if_neg hx, if_neg (fun h => hx (hiff.mpr h))]
    rw [hset]
    have hmap_eq : Measure.map (fun x : ℝ => 1 - x) volume = volume := by
      have hcomp : (fun x : ℝ => 1 - x) = (fun y : ℝ => 1 + y) ∘ (fun x : ℝ => (-1 : ℝ) * x) := by
        ext x; dsimp only [Function.comp_def]; ring
      rw [hcomp, ← Measure.map_map (g := fun y : ℝ => 1 + y) (f := fun x : ℝ => (-1 : ℝ) * x)
        (measurable_const.add measurable_id) (measurable_const.mul measurable_id),
        Real.map_volume_mul_left (by norm_num)]
      simp [map_add_left_eq_self]
    have heq : Measure.map (fun x : ℝ => 1 - x) volume {y : ℝ | s < ENNReal.ofReal |f y|} =
        volume ((fun x : ℝ => 1 - x) ⁻¹' {y : ℝ | s < ENNReal.ofReal |f y|}) :=
      (Homeomorph.subLeft (1 : ℝ)).toMeasurableEquiv.map_apply _
    rw [← heq, hmap_eq]
  have hg_eq : lorentzNorm volume p ⊤ g = lorentzNorm volume p ⊤ f := by
    simp only [lorentzNorm, ↓reduceIte, hrearr_eq]
  rw [hg_eq]
  exact lorentzNorm_power_Ioo_eq_one hp

private lemma lorentz_holder_sharp (p p₁ p₂ : ℝ) (hp : 0 < p) (hp1 : 0 < p₁) (hp2 : 0 < p₂)
    (hpeq : p⁻¹ = p₁⁻¹ + p₂⁻¹) :
    ∃ f g : ℝ → ℝ,
      lorentzNorm volume p₁ ⊤ f = 1 ∧
      lorentzNorm volume p₂ ⊤ g = 1 ∧
      lorentzNorm volume p ⊤ (fun x => f x * g x) =
        ENNReal.ofReal (lorentzHolderConst p₁ p₂) := by
  let f : ℝ → ℝ := fun x => if x ∈ Set.Ioo (0 : ℝ) 1 then x ^ (-p₁⁻¹) else 0
  let g : ℝ → ℝ := fun x => if x ∈ Set.Ioo (0 : ℝ) 1 then (1 - x) ^ (-p₂⁻¹) else 0
  have hf1 : lorentzNorm volume p₁ ⊤ f = 1 := lorentzNorm_power_Ioo_eq_one hp1
  have hg1 : lorentzNorm volume p₂ ⊤ g = 1 := lorentzNorm_power_sub_Ioo_eq_one hp2
  refine ⟨f, g, hf1, hg1, ?_⟩
  have hle : lorentzNorm volume p ⊤ (fun x => f x * g x) ≤
      ENNReal.ofReal (lorentzHolderConst p₁ p₂) := by
    have h := lorentz_holder volume p p₁ p₂ hp hp1 hp2 hpeq ⊤ ⊤ ⊤
      ENNReal.zero_lt_top ENNReal.zero_lt_top ENNReal.zero_lt_top (by simp) f g
    rw [hf1, hg1, mul_one, mul_one] at h
    exact h
  have hpt_ge : ∀ x ∈ Set.Ioo (0 : ℝ) 1, lorentzHolderConst p₁ p₂ ≤ f x * g x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    let α : ℝ := p / p₁
    let β : ℝ := p / p₂
    have hα : 0 < α := div_pos hp hp1
    have hβ : 0 < β := div_pos hp hp2
    have hαβ : α + β = 1 := by
      dsimp only [α, β]
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, ← hpeq, mul_inv_cancel₀ hp.ne']
    have hamgm : (x / α) ^ α * ((1 - x) / β) ^ β ≤ α * (x / α) + β * ((1 - x) / β) :=
      Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le (by positivity) (by positivity) hαβ
    rw [mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hβ.ne', add_sub_cancel] at hamgm
    have hrpow := Real.rpow_le_rpow (by positivity) hamgm (inv_nonneg.mpr hp.le)
    rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hrpow
    have hαp : α * p⁻¹ = p₁⁻¹ := by
      dsimp only [α]
      field_simp [hp.ne', hp1.ne']
    have hβp : β * p⁻¹ = p₂⁻¹ := by
      dsimp only [β]
      field_simp [hp.ne', hp2.ne']
    rw [hαp, hβp, Real.div_rpow hx0.le hα.le, Real.div_rpow hx1.le hβ.le] at hrpow
    have hprod_le : x ^ p₁⁻¹ * (1 - x) ^ p₂⁻¹ ≤ α ^ p₁⁻¹ * β ^ p₂⁻¹ := by
      have hpos : 0 < α ^ p₁⁻¹ * β ^ p₂⁻¹ :=
        mul_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hβ _)
      rw [div_mul_div_comm, div_le_one hpos] at hrpow
      exact hrpow
    have hinv : (α ^ p₁⁻¹ * β ^ p₂⁻¹)⁻¹ = lorentzHolderConst p₁ p₂ := by
      rw [mul_inv, ← Real.rpow_neg hα.le, ← Real.rpow_neg hβ.le]
      exact lorentzHolderConst_eq_rpow_theta hp hp1 hp2 hpeq
    have hfg : f x * g x = (x ^ p₁⁻¹ * (1 - x) ^ p₂⁻¹)⁻¹ := by
      simp only [f, g, if_pos hx]
      rw [mul_inv, Real.rpow_neg hx0.le, Real.rpow_neg hx1.le]
    rw [hfg, ← hinv]
    exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hx1 _)) hprod_le
  have hrearr_ge : ∀ t : ℝ, 0 < t → t < 1 →
      ENNReal.ofReal (lorentzHolderConst p₁ p₂) ≤
        decreasingRearrangement volume (fun x => f x * g x) (ENNReal.ofReal t) := by
    intro t ht0 ht1
    refine le_sInf fun s hs => ?_
    by_contra hlt
    push Not at hlt
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x : ℝ | s < ENNReal.ofReal |f x * g x|} := by
      intro x hx
      have hC_pos : 0 < lorentzHolderConst p₁ p₂ := lorentzHolderConst_pos hp1 hp2
      have hfg_pos : 0 < f x * g x := lt_of_lt_of_le hC_pos (hpt_ge x hx)
      exact lt_of_lt_of_le hlt
        (ENNReal.ofReal_le_ofReal (by rw [abs_of_pos hfg_pos]; exact hpt_ge x hx))
    have hvol : ENNReal.ofReal t < volume {x : ℝ | s < ENNReal.ofReal |f x * g x|} := by
      calc ENNReal.ofReal t
          < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ht1
        _ = volume (Set.Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ volume {x : ℝ | s < ENNReal.ofReal |f x * g x|} := measure_mono hsub
    exact not_lt_of_ge hs hvol
  have hge : ENNReal.ofReal (lorentzHolderConst p₁ p₂) ≤
      lorentzNorm volume p ⊤ (fun x => f x * g x) := by
    let u : ℕ → ℝ := fun n => (1 - ((n : ℝ) + 2)⁻¹) ^ p⁻¹ * lorentzHolderConst p₁ p₂
    have hu_tendsto : Filter.Tendsto (fun n => ENNReal.ofReal (u n)) Filter.atTop
        (nhds (ENNReal.ofReal (lorentzHolderConst p₁ p₂))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have hbase : Filter.Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hinv
      have hlog : Filter.Tendsto (fun n : ℕ => Real.log (1 - ((n : ℝ) + 2)⁻¹)) Filter.atTop
          (nhds (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hbase
      have hexp : Filter.Tendsto
          (fun n : ℕ => Real.exp (Real.log (1 - ((n : ℝ) + 2)⁻¹) * p⁻¹)) Filter.atTop
          (nhds 1) := by
        have hmul : Filter.Tendsto (fun n : ℕ => Real.log (1 - ((n : ℝ) + 2)⁻¹) * p⁻¹)
            Filter.atTop (nhds 0) := by
          simpa [Real.log_one] using hlog.mul_const p⁻¹
        have hc := (Real.continuous_exp.tendsto 0).comp hmul
        simpa [Function.comp_def, Real.exp_zero] using hc
      have hpow : Filter.Tendsto (fun n : ℕ => (1 - ((n : ℝ) + 2)⁻¹) ^ p⁻¹) Filter.atTop
          (nhds 1) := by
        refine hexp.congr fun n => ?_
        have ht0 : 0 < 1 - ((n : ℝ) + 2)⁻¹ := by
          have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [inv_lt_one_of_one_lt₀ h2]
        exact (Real.rpow_def_of_pos ht0 p⁻¹).symm
      simpa [u] using hpow.mul_const (lorentzHolderConst p₁ p₂)
    refine le_of_tendsto hu_tendsto (Filter.Eventually.of_forall fun n => ?_)
    have ht0 : 0 < 1 - ((n : ℝ) + 2)⁻¹ := by
      have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [inv_lt_one_of_one_lt₀ h2]
    have ht1 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
      have hinv : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    simp only [lorentzNorm, ↓reduceIte]
    refine le_trans ?_ (le_iSup (fun t : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (t.1 ^ p⁻¹) *
        decreasingRearrangement volume (fun x => f x * g x) (ENNReal.ofReal t.1))
      ⟨1 - ((n : ℝ) + 2)⁻¹, ht0⟩)
    dsimp only [u]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
    exact mul_le_mul' le_rfl (hrearr_ge _ ht0 ht1)
  exact le_antisymm hle hge

private lemma log_one_add_le_two_sqrt {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ 2 * Real.sqrt u := by
  have h1u : 0 < 1 + u := by linarith
  have hsq : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt h1u.le
  have hlog : Real.log (1 + u) = 2 * Real.log (Real.sqrt (1 + u)) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    ring
  have hle1 : Real.log (Real.sqrt (1 + u)) ≤ Real.sqrt (1 + u) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1u)
  have hle2 : Real.sqrt (1 + u) ≤ 1 + Real.sqrt u := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg u]
  linarith

private lemma lorentz_holder_tendsto_one (p₁ : ℝ) (hp1 : 0 < p₁) :
    Filter.Tendsto (fun p₂ : ℝ => lorentzHolderConst p₁ p₂) Filter.atTop (nhds 1) := by
  have hterm1 : Filter.Tendsto (fun p₂ : ℝ => p₁⁻¹ * Real.log (1 + p₁ / p₂)) Filter.atTop
      (nhds 0) := by
    have hdiv : Filter.Tendsto (fun p₂ : ℝ => p₁ / p₂) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hadd : Filter.Tendsto (fun p₂ : ℝ => 1 + p₁ / p₂) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hdiv
    have hlog : Filter.Tendsto (fun p₂ : ℝ => Real.log (1 + p₁ / p₂)) Filter.atTop
        (nhds (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
    simpa [Real.log_one] using hlog.const_mul p₁⁻¹
  have hterm2 : Filter.Tendsto (fun p₂ : ℝ => p₂⁻¹ * Real.log (1 + p₂ / p₁)) Filter.atTop
      (nhds 0) := by
    have hupper : Filter.Tendsto (fun p₂ : ℝ => (2 / Real.sqrt p₁) * (Real.sqrt p₂)⁻¹)
        Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop
      have hinv : Filter.Tendsto (fun p₂ : ℝ => (Real.sqrt p₂)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hsq
      simpa using hinv.const_mul (2 / Real.sqrt p₁)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p₂ hp2
      exact mul_nonneg (inv_nonneg.mpr hp2.le)
        (Real.log_nonneg (by linarith [div_pos hp2 hp1]))
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p₂ hp2
      have hlog : Real.log (1 + p₂ / p₁) ≤ 2 * Real.sqrt (p₂ / p₁) :=
        log_one_add_le_two_sqrt (div_nonneg hp2.le hp1.le)
      calc p₂⁻¹ * Real.log (1 + p₂ / p₁)
          ≤ p₂⁻¹ * (2 * Real.sqrt (p₂ / p₁)) :=
            mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hp2.le)
        _ = (2 / Real.sqrt p₁) * (Real.sqrt p₂)⁻¹ := by
            rw [Real.sqrt_div hp2.le]
            have hsq2 : Real.sqrt p₂ ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
            have hsq1 : Real.sqrt p₁ ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
            have hsq_mul : Real.sqrt p₂ * Real.sqrt p₂ = p₂ := Real.mul_self_sqrt hp2.le
            field_simp [hp2.ne', hsq2, hsq1]
            linarith
  have hsum : Filter.Tendsto
      (fun p₂ : ℝ => p₁⁻¹ * Real.log (1 + p₁ / p₂) + p₂⁻¹ * Real.log (1 + p₂ / p₁))
      Filter.atTop (nhds 0) := by
    simpa using hterm1.add hterm2
  have hexp : Filter.Tendsto
      (fun p₂ : ℝ => Real.exp (p₁⁻¹ * Real.log (1 + p₁ / p₂) + p₂⁻¹ * Real.log (1 + p₂ / p₁)))
      Filter.atTop (nhds 1) := by
    have hc := (Real.continuous_exp.tendsto 0).comp hsum
    simpa [Function.comp_def, Real.exp_zero] using hc
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p₂ hp2
  have h1 : 0 < 1 + p₁ / p₂ := by positivity
  have h2 : 0 < 1 + p₂ / p₁ := by positivity
  unfold lorentzHolderConst
  rw [Real.exp_add, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, mul_comm p₁⁻¹, mul_comm p₂⁻¹]

end OMA.P_mo_314443

theorem OMA.solution : type_of% @OMA.S_mo_314443.main :=
  ⟨fun μ p p₁ p₂ hp hp1 hp2 hpeq q q₁ q₂ hq hq1 hq2 hqeq f g =>
      OMA.P_mo_314443.lorentz_holder μ p p₁ p₂ hp hp1 hp2 hpeq q q₁ q₂ hq hq1 hq2 hqeq f g,
    OMA.P_mo_314443.lorentz_holder_sharp,
    OMA.P_mo_314443.lorentz_holder_tendsto_one⟩
