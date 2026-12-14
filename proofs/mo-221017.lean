import OMAStatements.S_mo_221017
import Mathlib

open MeasureTheory

namespace OMA221017

abbrev E (k : ℕ) := Fin (k+1) → ℝ

lemma sum_pad {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M] (e : ι ↪ κ) (F : κ → M)
    (hF : ∀ j, (∀ i, e i ≠ j) → F j = 0) : ∑ j, F j = ∑ i, F (e i) := by
  classical
  rw [← Finset.sum_map Finset.univ e F]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply hF
  intro i hi
  exact hj (hi ▸ Finset.mem_map_of_mem e (Finset.mem_univ i))

lemma pad {X ι V : Type*} [Nonempty X] [Fintype ι] [AddCommMonoid V] [Module ℝ V] (Φ : X → V)
    (z : ι → V) (w : ι → ℝ)
    (hz : Set.range z ⊆ Set.range Φ) (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1) (n : ℕ)
    (hc : Fintype.card ι ≤ n) :
    ∃ (x : Fin n → X) (v : Fin n → ℝ), (∀ j, 0 ≤ v j) ∧ ∑ j, v j = 1 ∧
      ∑ j, v j • Φ (x j) = ∑ i, w i • z i := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hc : Fintype.card ι ≤ Fintype.card (Fin n))
  have hx : ∀ i, ∃ x, Φ x = z i := fun i => hz ⟨i, rfl⟩
  choose xi hxi using hx
  refine ⟨Function.extend e xi (fun _ => Classical.arbitrary X), Function.extend e w 0, ?_, ?_, ?_⟩
  · intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      rw [e.injective.extend_apply]; exact (hw i).le
    · rw [Function.extend_apply' _ _ _ h]; simp
  · rw [sum_pad e]
    · simp only [e.injective.extend_apply]; exact h1
    · intro j hj
      rw [Function.extend_apply' _ _ _ (by push Not; exact hj)]; simp
  · rw [sum_pad e]
    · simp only [e.injective.extend_apply, hxi]
    · intro j hj
      rw [Function.extend_apply' _ (0 : Fin n → ℝ) _ (by push Not; exact hj)]
      simp

lemma card_le {k : ℕ} {ι : Type} [Fintype ι] {z : ι → E k} (hai : AffineIndependent ℝ z) :
    Fintype.card ι ≤ k + 2 := by
  have h1 := hai.card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
  simp only [Module.finrank_fin_fun] at h2
  omega

lemma hull_eq {X : Type} [Nonempty X] {k : ℕ} (Φ : X → E k) :
    convexHull ℝ (Set.range Φ) =
      (fun p : (Fin (k+2) → ℝ) × (Fin (k+2) → X) => ∑ j, p.1 j • Φ (p.2 j)) ''
        (stdSimplex ℝ (Fin (k+2)) ×ˢ Set.univ) := by
  ext y
  constructor
  · intro hy
    obtain ⟨ι, _, z, w, hz, hai, hw, h1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hy
    obtain ⟨x, v, hv0, hv1, hvs⟩ := pad Φ z w hz hw h1 (k+2) (card_le hai)
    exact ⟨(v, x), ⟨⟨hv0, hv1⟩, Set.mem_univ _⟩, by simp only [hvs, hsum]⟩
  · rintro ⟨⟨v, x⟩, ⟨⟨hv0, hv1⟩, -⟩, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => hv0 j) hv1
      (fun j _ => subset_convexHull ℝ _ ⟨x j, rfl⟩)

lemma hull_compact {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X] {k : ℕ}
    (Φ : X → E k) (hΦ : Continuous Φ) : IsCompact (convexHull ℝ (Set.range Φ)) := by
  rw [hull_eq Φ]
  apply ((isCompact_stdSimplex ℝ (Fin (k+2))).prod isCompact_univ).image
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_fst).smul (hΦ.comp ((continuous_apply j).comp continuous_snd))

lemma no_full {k : ℕ} (S : Set (E k)) (hS : Convex ℝ S) {ι : Type} [Fintype ι] (z : ι → E k)
    (w : ι → ℝ) (hz : Set.range z ⊆ S) (hai : AffineIndependent ℝ z) (hw : ∀ i, 0 < w i)
    (h1 : ∑ i, w i = 1) (hcard : Fintype.card ι = k + 2) :
    ∃ t : ℝ, 0 < t ∧ (∑ i, w i • z i) - t • Pi.single (Fin.last k) (1:ℝ) ∈ S := by
  have htop : affineSpan ℝ (Set.range z) = ⊤ := by
    rw [hai.affineSpan_eq_top_iff_card_eq_finrank_add_one, Module.finrank_fin_fun, hcard]
  set y := ∑ i, w i • z i with hy
  have hd : y - Pi.single (Fin.last k) (1:ℝ) ∈ affineSpan ℝ (Set.range z) := by
    rw [htop]; trivial
  obtain ⟨v, hv1, hvd⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hd
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hv1] at hvd
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  set m := w i0
  set M := ∑ i, |v i|
  have hm : 0 < m := hw i0
  have hM : 0 ≤ M := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hpos : 0 < m + M := by linarith
  refine ⟨m / (m + M), by positivity, ?_⟩
  have hP : Pi.single (Fin.last k) (1:ℝ) = y - ∑ i, v i • z i := by rw [← hvd]; abel
  have key : y - (m/(m+M)) • Pi.single (Fin.last k) (1:ℝ) =
      ∑ i, ((M/(m+M)) * w i + m/(m+M) * v i) • z i := by
    rw [hP]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [← hy]
    have : M/(m+M) = 1 - m/(m+M) := by field_simp; ring
    rw [this, sub_smul, one_smul, smul_sub]
    abel
  rw [key]
  apply hS.sum_mem
  · intro i _
    have hvi : -M ≤ v i := by
      have := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
      linarith [neg_abs_le (v i)]
    have hwi : m ≤ w i := hi0 i (Finset.mem_univ _)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply div_nonneg _ hpos.le
    nlinarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, hv1]
    field_simp
    ring
  · intro i _; exact hz ⟨i, rfl⟩

end OMA221017

open OMA221017 in
theorem OMA.solution : type_of% @OMA.S_mo_221017.main := by
  intro X _ _ _ _ k f g hf hg hex
  classical
  obtain ⟨μ0, hμ0⟩ := hex
  haveI : Nonempty X := by
    obtain ⟨hp, -⟩ := hμ0
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.measure_univ
    simp [Set.univ_eq_empty_iff.mpr h] at this
  let Φ : X → E k := fun x => Fin.snoc (fun i => g i x) (f x)
  have hΦl : ∀ x, Φ x (Fin.last k) = f x := fun x => by simp [Φ]
  have hΦc : ∀ x (i : Fin k), Φ x i.castSucc = g i x := fun x i => by simp [Φ]
  have hΦ : Continuous Φ := by
    apply continuous_pi
    intro c
    induction c using Fin.lastCases with
    | last => simpa [hΦl] using hf
    | cast i => simpa [hΦc] using hg i
  have hint : ∀ μ : Measure X, IsProbabilityMeasure μ → Integrable Φ μ := fun μ _ =>
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Φ)
  have hcoordμ : ∀ μ : Measure X, IsProbabilityMeasure μ → ∀ c,
      (∫ x, Φ x ∂μ) c = ∫ x, Φ x c ∂μ := by
    intro μ hμ c
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+1) => ℝ) c).integral_comp_comm
      (hint μ hμ)
    simpa using this.symm
  set K := convexHull ℝ (Set.range Φ)
  have hKc : IsCompact K := hull_compact Φ hΦ
  have hmean : ∀ μ : Measure X, IsProbabilityMeasure μ → (∫ x, Φ x ∂μ) ∈ K := by
    intro μ hμ
    exact (convex_convexHull ℝ _).integral_mem hKc.isClosed
      (ae_of_all _ (fun x => subset_convexHull ℝ _ ⟨x, rfl⟩)) (hint μ hμ)
  set C := K ∩ {y : E k | ∀ i : Fin k, y i.castSucc ≤ 0}
  have hCc : IsCompact C := by
    apply hKc.inter_right
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply _) continuous_const
  have hmeanC : ∀ μ : Measure X, OMA.S_mo_221017.feasible X k g μ → (∫ x, Φ x ∂μ) ∈ C := by
    rintro μ ⟨hμ, hgμ⟩
    refine ⟨hmean μ hμ, fun i => ?_⟩
    rw [hcoordμ μ hμ]
    simpa [hΦc] using hgμ i
  obtain ⟨ys, hysC, hmin⟩ := hCc.exists_isMinOn ⟨_, hmeanC μ0 hμ0⟩
    (continuous_apply (Fin.last k)).continuousOn
  obtain ⟨ι, _, z, w, hz, hai, hw, h1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hysC.1
  by_cases hcard : Fintype.card ι = k + 2
  · exfalso
    obtain ⟨t, ht, hmem⟩ := no_full K (convex_convexHull ℝ _) z w (hz.trans (subset_convexHull ℝ _))
      hai hw h1 hcard
    rw [hsum] at hmem
    have hC' : ys - t • Pi.single (Fin.last k) (1:ℝ) ∈ C := by
      refine ⟨hmem, fun i => ?_⟩
      have := hysC.2 i
      simpa [Pi.single_apply, Fin.castSucc_ne_last] using this
    have := isMinOn_iff.mp hmin _ hC'
    simp at this
    linarith
  · have hc : Fintype.card ι ≤ k + 1 := by have := card_le hai; omega
    obtain ⟨x, v, hv0, hv1, hvs⟩ := pad Φ z w hz hw h1 (k+1) hc
    rw [hsum] at hvs
    have hco : ∀ c, ∑ j, v j * Φ (x j) c = ys c := by
      intro c; rw [← hvs]; simp [Finset.sum_apply]
    refine ⟨x, v, hv0, hv1, fun i => ?_, fun μ hμ => ?_⟩
    · have := hco i.castSucc
      simp only [hΦc] at this
      rw [this]; exact hysC.2 i
    · have := hco (Fin.last k)
      simp only [hΦl] at this
      rw [this]
      have h2 := isMinOn_iff.mp hmin _ (hmeanC μ hμ)
      rw [hcoordμ μ hμ.1] at h2
      simpa [hΦl] using h2
