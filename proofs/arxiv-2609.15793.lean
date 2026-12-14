/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 444d5cfbd0d82e779867970c9819e48e834dcbc2).
Proof from @marcusbuffett (PR #122411, commit 8af87eee30e4bf33496141431ba80655e86b08d5).
Source: https://github.com/lefttosolve2/open-math-agents/blob/8af87eee30e4bf33496141431ba80655e86b08d5/proofs/arxiv-2609.15793.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2609_15793

open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators NNReal Topology
open OMA.S_arxiv_2609_15793

noncomputable section

namespace OMA

private theorem label_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> decide

private def pi₂ (_ : Fin 2) : ℝ≥0 := 1 / 2

private def block : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  if i = 0 then (if j = 0 then 1 else 16) else (if j = 0 then 16 else 1025)

private theorem block_symm : block.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem block_pos (i j : Fin 2) : 0 < block i j := by
  fin_cases i <;> fin_cases j <;> norm_num [block]

private def unitWeights : Weights 2 := fun _ _ _ => 1

private theorem block_threshold : threshold pi₂ block < 1 := by
  let f := fun (b : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}) =>
    ⨆ t : Set.Icc (0 : ℝ) 1,
      (∑ a, (pi₂ a : ℝ) * hellinger (block a b.1.1) (block a b.1.2) t) -
        (t : ℝ) * poissonKL (blockVolume pi₂ block b.1.2) (blockVolume pi₂ block b.1.1)
  change (⨅ b, f b) < 1
  have h := ciInf_le (f := f) (Set.finite_range f).bddBelow ⟨(0, 1), by decide⟩
  refine h.trans_lt (lt_of_le_of_lt ?_ zero_lt_one)
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨t, rfl⟩
  have ht0 := t.2.1
  have hKL : (1025 + 16 : ℝ) / 2 - (16 + 1) / 2 ≤
      poissonKL (blockVolume pi₂ block 1) (blockVolume pi₂ block 0) := by
    have h0 : blockVolume pi₂ block 0 = 17 / 2 := by norm_num [blockVolume, pi₂, block, Fin.sum_univ_two]
    have h1 : blockVolume pi₂ block 1 = 1041 / 2 := by norm_num [blockVolume, pi₂, block, Fin.sum_univ_two]
    rw [h0, h1, poissonKL]
    have he : exp 2 ≤ (1041 / 2 : ℝ) / (17 / 2) := by
      have hh : exp 2 = (exp 1) ^ 2 := by
        simp [← Real.exp_nat_mul]
      rw [hh]
      nlinarith [exp_one_lt_three, exp_pos 1]
    have hlog := (le_log_iff_exp_le (by norm_num : 0 < (1041 / 2 : ℝ) / (17 / 2))).mpr he
    linarith
  have hpq (a : Fin 2) : block a 0 ≤ block a 1 := by
    fin_cases a <;> norm_num [block]
  have hterm (a : Fin 2) : hellinger (block a 0) (block a 1) t ≤
      (t : ℝ) * (block a 1 - block a 0) := by
    let p := block a 0
    let q := block a 1
    have hp := block_pos a 0
    have hq := block_pos a 1
    have hlog := Real.log_le_log hp (hpq a)
    have he : p ≤ p ^ (1 - (t : ℝ)) * q ^ (t : ℝ) := by
      rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add]
      calc
        p = exp (log p) := (Real.exp_log hp).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          change log (block a 0) ≤ _
          nlinarith [mul_nonneg (sub_nonneg.mpr hlog) ht0]
    unfold hellinger
    change (1 - (t : ℝ)) * p + (t : ℝ) * q - p ^ (1 - (t : ℝ)) * q ^ (t : ℝ) ≤ _
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 2))) fun a _ =>
    mul_le_mul_of_nonneg_left (hterm a) (show 0 ≤ (pi₂ a : ℝ) from NNReal.zero_le_coe)
  have hpen := mul_le_mul_of_nonneg_left hKL ht0
  change (∑ a, (pi₂ a : ℝ) * hellinger (block a 0) (block a 1) t) -
    (t : ℝ) * poissonKL (blockVolume pi₂ block 1) (blockVolume pi₂ block 0) ≤ 0
  norm_num [Fin.sum_univ_two, pi₂, block] at hsum ⊢
  linarith

private def mgfTerm (r : ℝ≥0) (t : ℝ) : ℝ := exp ((r : ℝ) * (exp t - 1))

private theorem poisson_exp_sum (r : ℝ≥0) (t : ℝ) :
    HasSum (fun a : ℕ => exp (-r) * (r : ℝ)^a / a.factorial * exp (t * (a : ℝ)))
      (mgfTerm r t) := by
  have H := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * exp t)).mul_left (exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at H
  have hf : (fun a : ℕ => exp (-r) * (r : ℝ)^a / a.factorial * exp (t * (a : ℝ))) =
      (fun a : ℕ => exp (-r) * (((r : ℝ) * exp t)^a / a.factorial)) := by
    funext a
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (t : ℝ)]
    ring
  rw [hf, mgfTerm]
  have harg : (r : ℝ) * (exp t - 1) = -(r : ℝ) + (r : ℝ) * exp t := by ring
  rwa [← harg] at H

private theorem poisson_exp_int (r : ℝ≥0) (t : ℝ) :
    Integrable (fun a : ℕ => exp (t * (a : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simp_rw [Real.norm_of_nonneg (exp_pos _).le]
  exact (poisson_exp_sum r t).summable

private theorem poisson_exp_integral (r : ℝ≥0) (t : ℝ) :
    (∫ a : ℕ, exp (t * (a : ℝ)) ∂(poissonMeasure r)) = mgfTerm r t := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul] using (poisson_exp_sum r t).tsum_eq

private def labelCount {n : ℕ} (z : Labels n 2) : ℕ :=
  (Finset.univ.filter (fun i => z i = 1)).card

private def goodLabels {n : ℕ} (z : Labels n 2) : Prop := n ≤ 4 * labelCount z

private instance {n : ℕ} (z : Labels n 2) : Decidable (goodLabels z) :=
  inferInstanceAs (Decidable (n ≤ 4 * labelCount z))

private theorem weights_total (n : ℕ) :
    (∑ z : Labels n 2, ∏ i, (pi₂ (z i) : ℝ)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Fin 2) => (pi₂ b : ℝ))]
  simp [pi₂]

private theorem bad_labels_bound (n : ℕ) :
    (∑ z : Labels n 2 with ¬ goodLabels z, ∏ i, (pi₂ (z i) : ℝ)) ≤ (9 / 10 : ℝ) ^ n := by
  let p := fun z : Labels n 2 => ∏ i, (pi₂ (z i) : ℝ)
  let g := fun (b : Fin 2) => if b = 1 then (1 / 2 : ℝ) else 1
  have hg (z : Labels n 2) : (∏ i, g (z i)) = (1 / 2 : ℝ) ^ labelCount z := by
    simp [g, labelCount, Finset.prod_ite, Finset.prod_const]
  have ht (z : Labels n 2) (hz : ¬ goodLabels z) :
      p z ≤ (6 / 5 : ℝ) ^ n * (∏ i, ((pi₂ (z i) : ℝ) * g (z i))) := by
    have hpow : (2 : ℝ) ^ labelCount z ≤ (6 / 5 : ℝ) ^ n := by
      calc
        _ ≤ ((6 / 5 : ℝ)^4) ^ labelCount z := by
          gcongr
          norm_num
        _ = (6 / 5 : ℝ) ^ (4 * labelCount z) := by rw [pow_mul]
        _ ≤ _ := by
          gcongr
          · norm_num
          · exact (not_le.mp hz).le
    calc
      p z = (2 : ℝ) ^ labelCount z * (p z * (1 / 2 : ℝ) ^ labelCount z) := by
        rw [mul_left_comm, ← mul_pow]
        norm_num
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib, hg]
        exact mul_le_mul_of_nonneg_right hpow (by unfold p; positivity)
  calc
    _ ≤ ∑ z : Labels n 2 with ¬ goodLabels z,
        (6 / 5 : ℝ) ^ n * (∏ i, ((pi₂ (z i) : ℝ) * g (z i))) :=
      Finset.sum_le_sum fun z hz => ht z (Finset.mem_filter.mp hz).2
    _ ≤ ∑ z : Labels n 2, (6 / 5 : ℝ) ^ n * (∏ i, ((pi₂ (z i) : ℝ) * g (z i))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
        intro z hz hzb
        unfold g
        positivity)
    _ = _ := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : Fin n) (b : Fin 2) => (pi₂ b : ℝ) * g b)]
      simp only [Fin.sum_univ_two, g, pi₂]
      norm_num
      rw [← div_pow, ← mul_pow]
      norm_num


private def law {n : ℕ} (z : Labels n 2) : Measure (Graph n) :=
  graphLaw block block_symm unitWeights z

private instance {n : ℕ} (z : Labels n 2) : IsProbabilityMeasure (law z) := by
  unfold law graphLaw
  infer_instance

private def counts {n : ℕ} (i j : Fin n) (g : Graph n) : ℝ := g s(i, j)

private def degree {n : ℕ} (i : Fin n) : Graph n → ℝ :=
  ∑ j ∈ Finset.univ.erase i, counts i j

private def estimate (n : ℕ) (g : Graph n) (i : Fin n) : Fin 2 :=
  if 40 * log n ≤ degree i g then 1 else 0

private def lambda {n : ℕ} (z : Labels n 2) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (rate block block_symm unitWeights z s(i, j) : ℝ)

private theorem offdiag_mgf {n : ℕ} (z : Labels n 2) (i : Fin n) (t : ℝ) :
    Integrable (fun g => exp (t * degree i g)) (law z) ∧
      mgf (degree i) (law z) t = exp (lambda z i * (exp t - 1)) := by
  let μ := law z
  let r := rate block block_symm unitWeights z
  have hm : ∀ j, Measurable (counts i j) := fun j => by
    unfold counts
    fun_prop
  have hpre : Function.Injective (fun j : Fin n => s(i, j)) := by
    intro x y h
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, h'⟩
    · exact h
    · exact h'.trans h
  have hi' : iIndepFun (fun (e : Sym2 (Fin n)) (g : Graph n) => (g e : ℝ)) μ := by
    unfold μ law graphLaw
    exact iIndepFun_pi (X := fun _ => (Nat.cast : ℕ → ℝ)) (fun _ => Measurable.of_discrete.aemeasurable)
  have hi : iIndepFun (counts i) μ := iIndepFun.precomp (g := fun j : Fin n => s(i, j)) hpre hi'
  have hmap (j : Fin n) :
      μ.map (Function.eval s(i, j)) = poissonMeasure (r s(i, j)) := by
    unfold μ law graphLaw
    rw [Measure.pi_map_eval]
    simp [r]
  have hev (j : Fin n) : Measurable ((fun g : Graph n => g s(i, j))) :=
    measurable_pi_apply _
  have hin (j : Fin n) : Integrable (fun g => exp (t * counts i j g)) μ := by
    have H := poisson_exp_int (r s(i, j)) t
    rw [← hmap] at H
    exact (integrable_map_measure (by fun_prop) (hev j).aemeasurable).mp H
  have hmgf (j : Fin n) : mgf (counts i j) μ t = mgfTerm (r s(i, j)) t := by
    unfold mgf
    rw [← poisson_exp_integral, ← hmap, integral_map (hev j).aemeasurable (by fun_prop)]
    rfl
  refine ⟨hi.integrable_exp_mul_sum hm (fun j _ => hin j), ?_⟩
  rw [degree, hi.mgf_sum hm, lambda, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_congr rfl (fun j _ => hmgf j)

private theorem rate_offdiag {n : ℕ} (z : Labels n 2) (i j : Fin n) (hij : j ≠ i) :
    (rate block block_symm unitWeights z s(i, j) : ℝ) =
      (log n / n) * block (z i) (z j) := by
  have hp : 0 ≤ log (n : ℝ) := Real.log_natCast_nonneg n
  have he : 0 ≤ (log n / n) * block (z i) (z j) :=
    mul_nonneg (div_nonneg hp (by positivity)) (block_pos _ _).le
  simp [rate, unitWeights, hij.symm, Real.coe_toNNReal _ he]

private theorem lambda_low {n : ℕ} (hn : 0 < n) (z : Labels n 2) (i : Fin n) (hz : z i = 0) :
    lambda z i ≤ 16 * log n := by
  have hlog := Real.log_natCast_nonneg n
  have hscale : 0 ≤ log (n : ℝ) / n := div_nonneg hlog (by positivity)
  calc
    lambda z i ≤ ∑ j ∈ Finset.univ.erase i, (log (n : ℝ) / n) * 16 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [rate_offdiag z i j (Finset.ne_of_mem_erase hj), hz]
      apply mul_le_mul_of_nonneg_left _ hscale
      rcases label_cases (z j) with h | h <;> norm_num [block, h]
    _ ≤ ∑ j : Fin n, (log (n : ℝ) / n) * 16 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => mul_nonneg hscale (by norm_num))
    _ = _ := by
      simp [Finset.sum_const, nsmul_eq_mul]
      field_simp

private theorem lambda_high {n : ℕ} (hn : 8 ≤ n) (z : Labels n 2) (i : Fin n)
    (hg : goodLabels z) (hz : z i = 1) : 100 * log n ≤ lambda z i := by
  let T := Finset.univ.filter (fun j => z j = 1)
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  have hT : labelCount z = T.card := rfl
  have hcard : (n : ℝ) / 8 ≤ ((T.erase i).card : ℝ) := by
    rw [Finset.card_erase_of_mem hiT]
    unfold goodLabels at hg
    rw [hT] at hg
    have hv : (n : ℝ) ≤ 4 * (T.card : ℝ) := by exact_mod_cast hg
    have hh : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hiT⟩
    rw [Nat.cast_sub hpos]
    linarith
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hscale : 0 ≤ log (n : ℝ) / n := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  calc
    100 * log n ≤ ((T.erase i).card : ℝ) * ((log (n : ℝ) / n) * 1025) := by
      have he := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (log (n : ℝ) / n) * 1025 by positivity)
      have hcalc : (n : ℝ) / 8 * (log (n : ℝ) / n * 1025) = (1025 / 8) * log (n : ℝ) := by
        field_simp
      rw [hcalc] at he
      linarith [Real.log_natCast_nonneg n]
    _ = ∑ j ∈ T.erase i, (rate block block_symm unitWeights z s(i, j) : ℝ) := by
      have H : ∀ j ∈ T.erase i, (rate block block_symm unitWeights z s(i, j) : ℝ) =
          (log (n : ℝ) / n) * 1025 := by
        intro j hj
        have hzj := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        rw [rate_offdiag z i j (Finset.ne_of_mem_erase hj), hz, hzj]
        norm_num [block]
      rw [Finset.sum_congr rfl H]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro j hj; exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ _⟩)
      (fun _ _ _ => NNReal.zero_le_coe)


private theorem error_at {n : ℕ} (hn : 8 ≤ n) (z : Labels n 2) (hg : goodLabels z)
    (i : Fin n) : (law z).real {g | estimate n g i ≠ z i} ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 ≤ log (n : ℝ) := Real.log_natCast_nonneg _
  have heq : exp (-2 * log (n : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, ← show ((2 : ℕ) : ℝ) = 2 from rfl,
      Real.exp_nat_mul, Real.exp_log hnR]
  have hRate : 0 ≤ lambda z i := by unfold lambda; positivity
  rcases label_cases (z i) with hzi | hzi
  · have hi := offdiag_mgf z i 1
    have hD := measure_ge_le_exp_mul_mgf (μ := law z) (X := degree i)
      (40 * log (n : ℝ)) (t := 1) (by norm_num) hi.1
    rw [hi.2, ← Real.exp_add] at hD
    refine (measureReal_mono (s₂ := {g | 40 * log (n : ℝ) ≤ degree i g}) ?_).trans
      (hD.trans ?_)
    · intro g hg'
      simp only [Set.mem_ofPred_eq] at hg' ⊢
      by_contra h
      exact hg' (by simp [estimate, if_neg h, hzi])
    rw [← heq]
    apply Real.exp_le_exp.mpr
    have hk := lambda_low (show 0 < n by omega) z i hzi
    have ht := mul_le_mul_of_nonneg_left
      (show exp 1 - 1 ≤ 2 by linarith [Real.exp_one_lt_three]) hRate
    linarith
  · have hi := offdiag_mgf z i (-1)
    have hD := measure_le_le_exp_mul_mgf (μ := law z) (X := degree i)
      (40 * log (n : ℝ)) (t := -1) (by norm_num) hi.1
    rw [hi.2, ← Real.exp_add] at hD
    refine (measureReal_mono (s₂ := {g | degree i g ≤ 40 * log (n : ℝ)}) ?_).trans
      (hD.trans ?_)
    · intro g hg'
      simp only [Set.mem_ofPred_eq] at hg' ⊢
      by_contra! h
      exact hg' (by simp [estimate, if_pos h.le, hzi])
    rw [← heq]
    apply Real.exp_le_exp.mpr
    have hk := lambda_high hn z i hg hzi
    have he : exp (-1) ≤ (1 / 2 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
    have ht := mul_le_mul_of_nonneg_left (show exp (-1) - 1 ≤ -(1 / 2 : ℝ) by linarith) hRate
    linarith

private def recovered {n : ℕ} (z : Labels n 2) : Set (Graph n) :=
  {g | ∃ σ : Equiv.Perm (Fin 2), ∀ i, estimate n g i = σ (z i)}

private theorem success_on_good {n : ℕ} (hn : 8 ≤ n) (z : Labels n 2) (hg : goodLabels z) :
    1 - (law z).real (recovered z) ≤ (n : ℝ)⁻¹ := by
  have hm : MeasurableSet (recovered z) := (recovered z).to_countable.measurableSet
  rw [← show (law z).real Set.univ = 1 by simp, ← measureReal_compl hm]
  have hs : (recovered z)ᶜ ⊆ ⋃ i : Fin n, {g | estimate n g i ≠ z i} := by
    intro g hg'
    apply Set.mem_iUnion.mpr
    by_contra! h
    exact hg' ⟨Equiv.refl _, fun i => by simpa using h i⟩
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  calc
    _ ≤ ∑ _ : Fin n, ((n : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun i _ => error_at hn z hg i
    _ = (n : ℝ)⁻¹ := by
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      simp [Finset.sum_const, nsmul_eq_mul]
      field_simp

private theorem estimator_consistent :
    Tendsto (success pi₂ block block_symm unitWeights estimate) atTop (𝓝 1) := by
  let p := fun n (z : Labels n 2) => ∏ i, (pi₂ (z i) : ℝ)
  let f := fun n => success pi₂ block block_symm unitWeights estimate n
  have hp (n : ℕ) (z : Labels n 2) : 0 ≤ p n z := by unfold p; positivity
  have hsum (n : ℕ) : ∑ z, p n z = 1 := weights_total n
  have hfail (n : ℕ) : 1 - f n =
      ∑ z : Labels n 2, p n z * (1 - (law z).real (recovered z)) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [hsum]
    rfl
  have hpos (n : ℕ) : 0 ≤ 1 - f n := by
    rw [hfail]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hp n z) (sub_nonneg.mpr measureReal_le_one)
  have hbound (n : ℕ) (hn : 8 ≤ n) : 1 - f n ≤ (9 / 10 : ℝ)^n + (n : ℝ)⁻¹ := by
    let B := Finset.univ.filter (fun z : Labels n 2 => ¬goodLabels z)
    let a := fun z : Labels n 2 => p n z * (1 - (law z).real (recovered z))
    have hB : B ⊆ Finset.univ := Finset.filter_subset _ _
    rw [hfail, ← Finset.sum_sdiff hB]
    change (∑ z ∈ Finset.univ \ B, a z) + (∑ z ∈ B, a z) ≤ _
    have hb : (∑ z ∈ B, a z) ≤ (9 / 10 : ℝ)^n := by
      refine (Finset.sum_le_sum (g := p n) fun z _ => ?_).trans (bad_labels_bound n)
      exact mul_le_of_le_one_right (hp n z) (by linarith [measureReal_nonneg (μ := law z) (s := recovered z)])
    have hg : (∑ z ∈ Finset.univ \ B, a z) ≤ (n : ℝ)⁻¹ := by
      calc
        _ ≤ ∑ z ∈ Finset.univ \ B, p n z * (n : ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro z hz
          have he : goodLabels z := by
            simpa [B] using (Finset.mem_sdiff.mp hz).2
          exact mul_le_mul_of_nonneg_left (success_on_good hn z he) (hp n z)
        _ ≤ ∑ z : Labels n 2, p n z * (n : ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun z _ _ => mul_nonneg (hp n z) (by positivity))
        _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
    linarith
  have hg : Tendsto (fun n : ℕ => (9 / 10 : ℝ)^n + (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by norm_num)).add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := squeeze_zero' (Eventually.of_forall hpos)
    (eventually_atTop.mpr ⟨8, fun n hn => hbound n hn⟩) hg
  have ht := tendsto_const_nhds.sub h (f := fun _ : ℕ => (1 : ℝ))
  simpa [f] using ht

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_15793.main) := by
  intro h
  have hp : (∑ b : Fin 2, pi₂ b) = 1 := by norm_num [Fin.sum_univ_two, pi₂]
  have hdet : block.det ≠ 0 := by norm_num [Matrix.det_fin_two, block]
  have hθ (n : ℕ) (z : Labels n 2) (b : Fin 2) :
      (∑ i with z i = b, unitWeights n z i) =
        ((Finset.univ.filter (fun i => z i = b)).card : ℝ≥0) := by simp [unitWeights]
  exact h 2 (by decide) pi₂ (by intro b; norm_num [pi₂]) hp block block_symm
    hdet block_pos unitWeights (by intros; simp [unitWeights]) hθ block_threshold
    estimate estimator_consistent

end
