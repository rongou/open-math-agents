import OMAStatements.S_mo_432716
import Mathlib

open OMA.S_mo_432716
open Set MeasureTheory ProbabilityTheory

namespace OMA.P_mo_432716

lemma pl_meas (L : Fin 2 → ℝ) : MeasurableSet (placements L) := by
  have h1 : ∀ i, Measurable fun x : Starts 2 => x i := fun i => measurable_pi_apply i
  simp only [placements, Set.setOf_and, Set.setOf_forall, Set.setOf_or]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_)
  · exact (measurableSet_le measurable_const (h1 i)).inter
      (measurableSet_le ((h1 i).add_const _) measurable_const)
  · exact (measurableSet_lt ((h1 i).add_const _) (h1 j)).union
      (measurableSet_lt ((h1 j).add_const _) (h1 i))

lemma pl_fin (L : Fin 2 → ℝ) (hL : admissible L) : volume (placements L) ≠ ⊤ := by
  have hsub : placements L ⊆ Metric.closedBall (0 : Starts 2) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    intro i
    have := hx.1 i
    have := hL.1 i
    rw [Real.dist_eq, abs_le]
    simp only [Pi.zero_apply, sub_zero]
    constructor <;> linarith
  exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne

lemma pl_pos (L : Fin 2 → ℝ) (hL : admissible L) : volume (placements L) ≠ 0 := by
  obtain ⟨hp, hs⟩ := hL
  rw [Fin.sum_univ_two] at hs
  have hc : 0 < 1 - L 0 - L 1 := by linarith
  set c := 1 - L 0 - L 1 with hcdef
  have hr : 0 < c / 8 := by positivity
  have hsub : Metric.ball (![c / 4, L 0 + c / 2] : Starts 2) (c / 8) ⊆ placements L := by
    intro x hx
    rw [Metric.mem_ball] at hx
    have h0 := (dist_le_pi_dist x (![c / 4, L 0 + c / 2] : Starts 2) 0).trans_lt hx
    have h1 := (dist_le_pi_dist x (![c / 4, L 0 + c / 2] : Starts 2) 1).trans_lt hx
    rw [Real.dist_eq, abs_lt] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hp0 := hp 0
    have hp1 := hp 1
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> constructor <;> linarith
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first | (left; linarith) | (right; linarith)
  exact ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume _ hr) (measure_mono hsub))

lemma rl_prob (L : Fin 2 → ℝ) (hL : admissible L) : IsProbabilityMeasure (rodLaw L) :=
  cond_isProbabilityMeasure_of_finite (pl_pos L hL) (pl_fin L hL)

lemma rl_compl (L : Fin 2 → ℝ) : rodLaw L (placements L)ᶜ = 0 := by
  simp [rodLaw, cond_apply (pl_meas L)]

def S (L : Fin 2 → ℝ) (i : Fin 2) : Set (Starts 2 × ℝ) := {q | q.2 ∉ Icc (q.1 i) (q.1 i + L i)}

lemma S_meas (L : Fin 2 → ℝ) (i : Fin 2) : MeasurableSet (S L i) := by
  have : S L i = ({q : Starts 2 × ℝ | q.1 i ≤ q.2} ∩ {q | q.2 ≤ q.1 i + L i})ᶜ := by
    ext q; simp [S, Set.mem_Icc]
  rw [this]
  have hm : Measurable fun q : Starts 2 × ℝ => q.1 i := (measurable_pi_apply i).comp measurable_fst
  exact ((measurableSet_le hm measurable_snd).inter
    (measurableSet_le measurable_snd (hm.add_const _))).compl

lemma lower (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2) : t ≤ game 1 (fun _ : Fin 2 => t) := by
  have hL : admissible (fun _ : Fin 2 => t) := ⟨fun _ => ht0, by simp [Fin.sum_univ_two]; linarith⟩
  haveI := rl_prob _ hL
  refine le_csInf ⟨score (rodLaw (fun _ : Fin 2 => t)) (fun _ : Fin 2 => t) (fun _ : Fin 1 => (0 : ℝ)),
    ⟨fun _ : Fin 1 => (0 : ℝ), ⟨fun _ => by simp, Function.injective_of_subsingleton _⟩, rfl⟩⟩ ?_
  rintro v ⟨P, hP, rfl⟩
  unfold score
  rw [Fin.sum_univ_two]
  set μ := rodLaw (fun _ : Fin 2 => t)
  have hsub : univ ⊆ (miss (fun _ : Fin 2 => t) P 0 ∪ miss (fun _ : Fin 2 => t) P 1) ∪
      (placements (fun _ : Fin 2 => t))ᶜ := by
    intro x _
    by_contra h
    simp only [Set.mem_union, miss, Set.mem_setOf_eq, not_or, not_forall, not_not,
      Set.mem_Icc, Set.mem_compl_iff] at h
    obtain ⟨⟨⟨j, hj1, hj2⟩, ⟨j', hj1', hj2'⟩⟩, hx⟩ := h
    have : j = j' := Subsingleton.elim _ _
    subst this
    have h01 := hx.2 0 1 (by decide)
    rcases h01 with h | h <;> linarith
  have h1 : (1 : ENNReal) ≤ μ (miss (fun _ : Fin 2 => t) P 0) + μ (miss (fun _ : Fin 2 => t) P 1) := by
    calc (1 : ENNReal) = μ univ := measure_univ.symm
      _ ≤ μ ((miss (fun _ : Fin 2 => t) P 0 ∪ miss (fun _ : Fin 2 => t) P 1) ∪
          (placements (fun _ : Fin 2 => t))ᶜ) := measure_mono hsub
      _ ≤ μ (miss (fun _ : Fin 2 => t) P 0 ∪ miss (fun _ : Fin 2 => t) P 1) +
          μ (placements (fun _ : Fin 2 => t))ᶜ := measure_union_le _ _
      _ = μ (miss (fun _ : Fin 2 => t) P 0 ∪ miss (fun _ : Fin 2 => t) P 1) := by
          rw [rl_compl, add_zero]
      _ ≤ _ := measure_union_le _ _
  have h2 : 1 ≤ μ.real (miss (fun _ : Fin 2 => t) P 0) + μ.real (miss (fun _ : Fin 2 => t) P 1) := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    simpa using this
  show t ≤ t * _ + t * _
  nlinarith

lemma upper (L : Fin 2 → ℝ) (hL : admissible L) : game 1 L < 1 / 2 := by
  have hL' := hL
  obtain ⟨hp, hs⟩ := hL'
  rw [Fin.sum_univ_two] at hs
  haveI := rl_prob L hL
  set μ := rodLaw L with hμ
  have hbdd : BddBelow {v : ℝ | ∃ P : Fin 1 → ℝ, allowed P ∧ v = score μ L P} := by
    refine ⟨0, ?_⟩
    rintro v ⟨P, -, rfl⟩
    unfold score
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le measureReal_nonneg
  by_contra hge
  push_neg at hge
  have hmiss : ∀ (p : ℝ) (i : Fin 2), miss L (fun _ : Fin 1 => p) i = (fun x => (x, p)) ⁻¹' S L i := by
    intro p i; ext x; simp [miss, S]
  have key : ∀ p ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (1 / 2) ≤
      ENNReal.ofReal (L 0) * μ ((fun x => (x, p)) ⁻¹' S L 0) +
      ENNReal.ofReal (L 1) * μ ((fun x => (x, p)) ⁻¹' S L 1) := by
    intro p hp01
    have h1 : game 1 L ≤ score μ L (fun _ : Fin 1 => p) :=
      csInf_le hbdd ⟨fun _ => p, ⟨fun _ => hp01, Function.injective_of_subsingleton _⟩, rfl⟩
    unfold score at h1
    rw [Fin.sum_univ_two, hmiss, hmiss] at h1
    have h2 : (1 / 2 : ℝ) ≤ L 0 * μ.real ((fun x => (x, p)) ⁻¹' S L 0) +
        L 1 * μ.real ((fun x => (x, p)) ⁻¹' S L 1) := le_trans hge h1
    have h3 := ENNReal.ofReal_le_ofReal h2
    rw [ENNReal.ofReal_add (mul_nonneg (hp 0).le measureReal_nonneg)
      (mul_nonneg (hp 1).le measureReal_nonneg), ENNReal.ofReal_mul (hp 0).le,
      ENNReal.ofReal_mul (hp 1).le, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)] at h3
    exact h3
  set ν := volume.restrict (Icc (0 : ℝ) 1) with hν
  have hint : ∀ i, ∫⁻ p, μ ((fun x => (x, p)) ⁻¹' S L i) ∂ν = ENNReal.ofReal (1 - L i) := by
    intro i
    rw [← Measure.prod_apply_symm (S_meas L i), Measure.prod_apply (S_meas L i)]
    have hae : ∀ᵐ x ∂μ, ν (Prod.mk x ⁻¹' S L i) = ENNReal.ofReal (1 - L i) := by
      have hm : ∀ᵐ x ∂μ, x ∈ placements L := ae_cond_mem (pl_meas L)
      refine hm.mono fun x hx => ?_
      have hxi := hx.1 i
      rw [hν, Measure.restrict_apply' measurableSet_Icc]
      have he : Prod.mk x ⁻¹' S L i ∩ Icc (0 : ℝ) 1 = Icc 0 1 \ Icc (x i) (x i + L i) := by
        ext p; simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_diff]
        tauto
      rw [he, measure_diff (Icc_subset_Icc hxi.1 hxi.2) measurableSet_Icc.nullMeasurableSet
        measure_Icc_lt_top.ne, Real.volume_Icc, Real.volume_Icc, ENNReal.ofReal_sub _ (hp i).le]
      congr 1 <;> congr 1 <;> ring
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hmf : ∀ i, Measurable fun p => μ ((fun x => (x, p)) ⁻¹' S L i) :=
    fun i => measurable_measure_prodMk_right (S_meas L i)
  have hmono : ∫⁻ _, ENNReal.ofReal (1 / 2) ∂ν ≤ ∫⁻ p, (ENNReal.ofReal (L 0) *
      μ ((fun x => (x, p)) ⁻¹' S L 0) + ENNReal.ofReal (L 1) * μ ((fun x => (x, p)) ⁻¹' S L 1)) ∂ν :=
    lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono key)
  have h0n : 0 ≤ L 0 * (1 - L 0) := mul_nonneg (hp 0).le (by linarith [hp 1])
  have h1n : 0 ≤ L 1 * (1 - L 1) := mul_nonneg (hp 1).le (by linarith [hp 0])
  rw [lintegral_const, lintegral_add_left ((hmf 0).const_mul _), lintegral_const_mul _ (hmf 0),
    lintegral_const_mul _ (hmf 1), hint 0, hint 1, hν, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (hp 0).le,
    ← ENNReal.ofReal_mul (hp 1).le, ← ENNReal.ofReal_add h0n h1n,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg h0n h1n)] at hmono
  nlinarith [sq_nonneg (L 0 + L 1 - 1), sq_nonneg (L 0 - L 1)]

end OMA.P_mo_432716

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432716.main) := by
  intro h
  obtain ⟨v, hv1, hv2⟩ := h 2 1 (by norm_num) (by norm_num) 1 one_pos
  obtain ⟨w, ⟨L, hL, rfl⟩, rfl⟩ := hv1
  have hlt := OMA.P_mo_432716.upper L hL
  set t := (max (game 1 L) 0 + 1 / 2) / 2 with htdef
  have hm1 := le_max_left (game 1 L) 0
  have hm2 := le_max_right (game 1 L) 0
  have hm3 : max (game 1 L) 0 < 1 / 2 := max_lt hlt (by norm_num)
  have ht0 : 0 < t := by rw [htdef]; linarith
  have ht1 : t < 1 / 2 := by rw [htdef]; linarith
  have hgt : game 1 L < t := by rw [htdef]; linarith
  have hlow := OMA.P_mo_432716.lower t ht0 ht1
  have hadm : admissible (fun _ : Fin 2 => t) :=
    ⟨fun _ => ht0, by simp [Fin.sum_univ_two]; linarith⟩
  have := hv2 (Set.mem_image_of_mem (fun v : ℝ => 1 * v) ⟨fun _ => t, hadm, rfl⟩)
  simp only [one_mul] at this
  linarith
