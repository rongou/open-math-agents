import OMAStatements.S_arxiv_2506_20239

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_arxiv_2506_20239

variable {α : Type*} [MeasurableSpace α]
variable {μ : Measure α} {tests : Set (Set α)} {m : Set (ModelFunction μ)}

lemma bandwidth_score_lower {a b c n : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 ≤ c) (hn : 0 ≤ n) :
    a / b * (n / (c + a)) ≤ n / (c + b) := by
  have hb := ha.trans_le hab
  have hdenom : a / b * (c + b) ≤ c + a := by
    rw [mul_add, div_mul_cancel₀ _ hb.ne']
    exact add_le_add_left (mul_le_of_le_one_left hc ((div_le_one hb).2 hab)) a
  rw [← mul_div_assoc, div_le_div_iff₀ (add_pos_of_nonneg_of_pos hc ha)
    (add_pos_of_nonneg_of_pos hc hb)]
  calc
    (a / b * n) * (c + b) = n * (a / b * (c + b)) := by ring
    _ ≤ n * (c + a) := mul_le_mul_of_nonneg_left hdenom hn

lemma scores_zero_mem (f : α → ℝ) (h : ℝ) : 0 ∈ scores μ tests f h :=
  mem_insert _ _

lemma scores_bddAbove {f : α → ℝ} (hf : MemLp f ∞ μ) {h : ℝ} (hh : 0 < h) :
    BddAbove (scores μ tests f h) := by
  refine ⟨lpNorm f ∞ μ, ?_⟩
  intro r hr
  simp only [scores, mem_insert_iff, mem_ofPred_eq] at hr
  rcases hr with rfl | ⟨C, _, hC, rfl⟩
  · exact lpNorm_nonneg
  · apply (div_le_iff₀ (add_pos_of_nonneg_of_pos measureReal_nonneg hh)).2
    calc
      ‖∫ x in C, f x ∂μ‖ ≤ lpNorm f ∞ μ * μ.real C :=
        norm_setIntegral_le_of_norm_le_const_ae hC (ae_restrict_of_ae (ae_le_lpNorm_exponent_top hf))
      _ ≤ lpNorm f ∞ μ * (μ.real C + h) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh.le) lpNorm_nonneg

lemma scores_bandwidth_compare {f : α → ℝ} (hf : MemLp f ∞ μ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a / b * sSup (scores μ tests f a) ≤ sSup (scores μ tests f b) ∧
    sSup (scores μ tests f b) ≤ sSup (scores μ tests f a) := by
  have hb := ha.trans_le hab
  have boundA := scores_bddAbove (tests := tests) hf ha
  have boundB := scores_bddAbove (tests := tests) hf hb
  constructor
  · rw [mul_comm (a / b), ← le_div_iff₀ (div_pos ha hb)]
    apply csSup_le ⟨0, scores_zero_mem f a⟩
    intro r hr
    apply (le_div_iff₀ (div_pos ha hb)).2
    simp only [scores, mem_insert_iff, mem_ofPred_eq] at hr
    rcases hr with rfl | ⟨C, htest, hC, rfl⟩
    · rw [zero_mul]
      exact le_csSup boundB (scores_zero_mem f b)
    · rw [mul_comm _ (a / b)]
      apply (bandwidth_score_lower ha hab measureReal_nonneg (norm_nonneg _)).trans
      exact le_csSup boundB (Or.inr ⟨C, htest, hC, rfl⟩)
  · apply csSup_le ⟨0, scores_zero_mem f b⟩
    intro r hr
    simp only [scores, mem_insert_iff, mem_ofPred_eq] at hr
    rcases hr with rfl | ⟨C, htest, hC, rfl⟩
    · exact le_csSup boundA (scores_zero_mem f a)
    · apply (div_le_div_of_nonneg_left (norm_nonneg _)
        (add_pos_of_nonneg_of_pos measureReal_nonneg ha) (add_le_add_right hab _)).trans
      exact le_csSup boundA (Or.inr ⟨C, htest, hC, rfl⟩)

lemma ratios_one_mem (h : ℝ) : 1 ∈ ratios μ tests m h :=
  mem_insert _ _

lemma ratios_bddBelow {h : ℝ} (hh : 0 < h) : BddBelow (ratios μ tests m h) := by
  refine ⟨0, ?_⟩
  intro r hr
  simp only [ratios, mem_insert_iff, mem_ofPred_eq] at hr
  rcases hr with rfl | ⟨p, _, q, _, hpq, rfl⟩
  · exact zero_le_one
  · exact div_nonneg
      (le_csSup (scores_bddAbove (p.property.2.sub q.property.2) hh) (scores_zero_mem _ h))
      hpq.le

lemma kappa_le_one {h : ℝ} (hh : 0 < h) : kappa μ tests m h ≤ 1 :=
  csInf_le (ratios_bddBelow hh) (ratios_one_mem h)

lemma kappa_le_pair_ratio {h : ℝ} (hh : 0 < h)
    {p q : ModelFunction μ} (hp : p ∈ m) (hq : q ∈ m)
    (hpq : 0 < lpNorm (p.val - q.val) ∞ μ) :
    kappa μ tests m h ≤
      sSup (scores μ tests (p.val - q.val) h) / lpNorm (p.val - q.val) ∞ μ :=
  csInf_le (ratios_bddBelow hh) (Or.inr ⟨p, hp, q, hq, hpq, rfl⟩)

lemma kappa_bandwidth_compare {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a / b * kappa μ tests m a ≤ kappa μ tests m b ∧
    kappa μ tests m b ≤ kappa μ tests m a := by
  have hb := ha.trans_le hab
  constructor
  · apply le_csInf ⟨1, ratios_one_mem b⟩
    intro r hr
    simp only [ratios, mem_insert_iff, mem_ofPred_eq] at hr
    rcases hr with rfl | ⟨p, hp, q, hq, hpq, rfl⟩
    · calc
        _ ≤ a / b * 1 := mul_le_mul_of_nonneg_left (kappa_le_one ha) (div_nonneg ha.le hb.le)
        _ ≤ 1 := by simpa only [mul_one] using (div_le_one hb).2 hab
    · refine (mul_le_mul_of_nonneg_left (kappa_le_pair_ratio ha hp hq hpq)
        (div_nonneg ha.le hb.le)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (scores_bandwidth_compare (p.property.2.sub q.property.2) ha hab).1 hpq.le
  · apply le_csInf ⟨1, ratios_one_mem a⟩
    intro r hr
    simp only [ratios, mem_insert_iff, mem_ofPred_eq] at hr
    rcases hr with rfl | ⟨p, hp, q, hq, hpq, rfl⟩
    · exact kappa_le_one hb
    · exact (kappa_le_pair_ratio hb hp hq hpq).trans (div_le_div_of_nonneg_right
        (scores_bandwidth_compare (p.property.2.sub q.property.2) ha hab).2 hpq.le)

lemma kappa_bandwidth_abs_sub_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |kappa μ tests m a - kappa μ tests m b| ≤ (1 - a / b) * kappa μ tests m a := by
  have hcmp := kappa_bandwidth_compare (μ := μ) (tests := tests) (m := m) ha hab
  rw [abs_of_nonneg (sub_nonneg.mpr hcmp.2), sub_mul, one_mul]
  linarith only [hcmp.1]

lemma kappa_bandwidth_abs_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |kappa μ tests m a - kappa μ tests m b| ≤
      |1 - min a b / max a b| * kappa μ tests m (min a b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab, abs_of_nonneg
      (sub_nonneg.mpr ((div_le_one hb).2 hab))]
    exact kappa_bandwidth_abs_sub_of_le ha hab
  · rw [min_eq_right hba, max_eq_left hba, abs_of_nonneg
      (sub_nonneg.mpr ((div_le_one ha).2 hba)), abs_sub_comm]
    exact kappa_bandwidth_abs_sub_of_le hb hba

lemma kappa_bandwidth_continuousOn : ContinuousOn (kappa μ tests m) (Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hx' : 0 < x := hx
  refine ⟨ε * x, mul_pos hε hx', ?_⟩
  intro y hy hdist
  have hy' : 0 < y := hy
  have hmax : 0 < max y x := hx'.trans_le (le_max_right y x)
  have hquot : 0 ≤ |y - x| / max y x := div_nonneg (abs_nonneg _) hmax.le
  rw [Real.dist_eq] at hdist ⊢
  refine (kappa_bandwidth_abs_sub hy' hx').trans_lt ?_
  rw [one_sub_div hmax.ne', max_sub_min_eq_abs, abs_sub_comm x y, abs_of_nonneg hquot]
  calc
    _ ≤ |y - x| / max y x :=
      mul_le_of_le_one_right hquot (kappa_le_one (lt_min hy' hx'))
    _ ≤ |y - x| / x := div_le_div_of_nonneg_left (abs_nonneg _) hx' (le_max_right y x)
    _ < ε := (div_lt_iff₀ hx').2 hdist

end OMA.S_arxiv_2506_20239

open OMA.S_arxiv_2506_20239

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _
  dsimp only
  refine ⟨?_, ?_, kappa_bandwidth_continuousOn, ?_⟩
  · intro a ha b _ hab
    exact (kappa_bandwidth_compare ha hab).2
  · intro h₀ hh₀ hκ₀ h hh
    rcases le_total h h₀ with hle | hle
    · exact hκ₀.trans_le (kappa_bandwidth_compare hh hle).2
    · exact (mul_pos (div_pos hh₀ hh) hκ₀).trans_le (kappa_bandwidth_compare hh₀ hle).1
  · intro h₁ hh₁ h₂ hh₂
    exact kappa_bandwidth_abs_sub hh₁ hh₂
