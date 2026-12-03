import OMAStatements.S_mo_263389

open OMA.S_mo_263389

namespace LotSizingProof

private theorem product_le_wolsey (d Y : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hY : Monotone Y)
    (i j : ℕ) (hij : i ≤ j) :
    productRhs d Y i j ≤ wolseyRhs d Y i j := by
  unfold productRhs demandPrefix wolseyRhs
  rw [← Finset.sum_Ico_eq_sub d hij, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  have h := hY (show t + 1 ≤ j by have := (Finset.mem_Ico.mp ht).2; omega)
  apply mul_le_mul_of_nonneg_left _ (hd t)
  linarith

private theorem anti_monge (d Y : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hY : Monotone Y)
    (i k j l : ℕ) (hik : i ≤ k) (hjl : j ≤ l) :
    productRhs d Y i l + productRhs d Y k j ≤
      productRhs d Y i j + productRhs d Y k l := by
  have hD : Monotone (demandPrefix d) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun t _ _ => hd t)
  have hcross :
      productRhs d Y i j + productRhs d Y k l -
        (productRhs d Y i l + productRhs d Y k j) =
          (demandPrefix d l - demandPrefix d j) * (Y k - Y i) +
            (demandPrefix d k - demandPrefix d i) * (Y l - Y j) := by
    unfold productRhs
    ring
  have h₁ := mul_nonneg (sub_nonneg.mpr (hD hjl)) (sub_nonneg.mpr (hY hik))
  have h₂ := mul_nonneg (sub_nonneg.mpr (hD hik)) (sub_nonneg.mpr (hY hjl))
  linarith only [hcross, h₁, h₂]

private theorem exists_rightmost (R : ℕ → ℕ → ℝ) (N i : ℕ) (hi : i < N) :
    ∃ j, Rightmost R N i j := by
  classical
  let ends := Finset.Icc (i + 1) N
  have hs : ends.Nonempty := ⟨i+1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let vals := ends.image (R i)
  have hv : vals.Nonempty := hs.image _
  let greatest := vals.max' hv
  obtain ⟨candidate, hc, hcval⟩ := Finset.mem_image.mp (Finset.max'_mem vals hv)
  let tied := ends.filter (fun j => R i j = greatest)
  have ht : tied.Nonempty := ⟨candidate, Finset.mem_filter.mpr ⟨hc, hcval⟩⟩
  let last := tied.max' ht
  have hl := Finset.mem_filter.mp (Finset.max'_mem tied ht)
  have hinside := Finset.mem_Icc.mp hl.1
  refine ⟨last, ⟨by omega, hinside.2, ?_⟩, ?_⟩
  · intro j hj hjN
    have hm : R i j ∈ vals :=
      Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, hjN⟩)
    calc
      R i j ≤ greatest := Finset.le_max' vals _ hm
      _ = R i last := hl.2.symm
  · intro j hj hjN hjval
    apply Finset.le_max' tied
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjN⟩, hjval.trans hl.2⟩

private theorem rightmost_mono (d Y : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hY : Monotone Y)
    (N i k j l : ℕ) (hik : i ≤ k)
    (hj : Rightmost (productRhs d Y) N i j)
    (hl : Rightmost (productRhs d Y) N k l) : j ≤ l := by
  by_contra! hbad
  have hrowi := hj.1.2.2 l (hik.trans_lt hl.1.1) hl.1.2.1
  have hkj : k < j := hl.1.1.trans hbad
  have hrowk := hl.1.2.2 j hkj hj.1.2.1
  have hM := anti_monge d Y hd hY i k l j hik hbad.le
  have he : productRhs d Y k j = productRhs d Y k l := by linarith only [hrowi, hrowk, hM]
  exact (not_le_of_gt hbad) (hl.2 j hkj hj.1.2.1 he)

private theorem exists_threshold (Y : ℕ → ℝ) (hjump : ∀ i, Y (i + 1) ≤ Y i + 1)
    (N i : ℕ) (hi : i < N) : ∃ j, ThresholdEnd Y N i j := by
  classical
  let eligible := (Finset.Icc (i + 1) N).filter fun j => Y j ≤ Y i + 1
  have hs : eligible.Nonempty :=
    ⟨i+1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hjump i⟩⟩
  let j := eligible.max' hs
  have hj := Finset.mem_filter.mp (Finset.max'_mem eligible hs)
  have hinside := Finset.mem_Icc.mp hj.1
  refine ⟨j, by omega, hinside.2, hj.2, ?_⟩
  intro l hl hN hYl
  exact Finset.le_max' eligible _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hN⟩, hYl⟩)

private theorem threshold_max (d Y : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hY : Monotone Y)
    (N i j : ℕ) (hj : ThresholdEnd Y N i j) :
    RowMax (wolseyRhs d Y) N i j := by
  refine ⟨hj.1, hj.2.1, ?_⟩
  intro l hil hlN
  let f (t : ℕ) := d t * (1 - (Y (t + 1) - Y i))
  have hsplit (a b : ℕ) (hia : i ≤ a) (hab : a ≤ b) :
      wolseyRhs d Y i b = wolseyRhs d Y i a + ∑ t ∈ Finset.Ico a b, f t :=
    (Finset.sum_Ico_consecutive f hia hab).symm
  obtain h | h := le_or_gt l j
  · rw [hsplit l j hil.le h]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro t ht
    have hb : t + 1 ≤ j := by have := (Finset.mem_Ico.mp ht).2; omega
    have hbound := (hY hb).trans hj.2.2.1
    exact mul_nonneg (hd t) (by linarith)
  · rw [hsplit j l hj.1.le h.le]
    apply add_le_of_nonpos_right
    apply Finset.sum_nonpos
    intro t ht
    have ht' := Finset.mem_Ico.mp ht
    have hit : i < t + 1 := by have := hj.1; omega
    have htN : t + 1 ≤ N := by omega
    have htj : j < t + 1 := by omega
    have hneg : ¬ Y (t + 1) ≤ Y i + 1 := fun h =>
      (not_le_of_gt htj) (hj.2.2.2 _ hit htN h)
    exact mul_nonpos_of_nonneg_of_nonpos (hd t) (by linarith [lt_of_not_ge hneg])

private theorem threshold_mono (Y : ℕ → ℝ) (hY : Monotone Y) (N i k j l : ℕ)
    (hik : i ≤ k) (hj : ThresholdEnd Y N i j) (hl : ThresholdEnd Y N k l) : j ≤ l := by
  by_contra! hbad
  have hkj : k < j := hl.1.trans hbad
  have hbound : Y j ≤ Y k + 1 := hj.2.2.1.trans (by linarith [hY hik])
  exact (not_le_of_gt hbad) (hl.2.2.2 _ hkj hj.2.1 hbound)

private theorem check_selected (R : ℕ → ℕ → ℝ) (stock : ℕ → ℝ) (N : ℕ) (e : ℕ → ℕ)
    (he : ∀ i, i < N → RowMax R N i (e i)) :
    AllCuts R stock N ↔ ∀ i, i < N → R i (e i) ≤ stock i := by
  constructor
  · intro h i hi
    exact h i (e i) (he i hi).1 (he i hi).2.1
  · intro h i j hij hjN
    have hi := hij.trans_le hjN
    exact ((he i hi).2.2 j hij hjN).trans (h i hi)

theorem solution : type_of% @OMA.S_mo_263389.main := by
  intro d Y N hd hY hjump
  refine ⟨product_le_wolsey d Y hd hY, anti_monge d Y hd hY, ?_⟩
  have hpExists (i : ℕ) : ∃ j, i < N → Rightmost (productRhs d Y) N i j := by
    by_cases hi : i < N
    · obtain ⟨j, hj⟩ := exists_rightmost (productRhs d Y) N i hi
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  have htExists (i : ℕ) : ∃ j, i < N → ThresholdEnd Y N i j := by
    by_cases hi : i < N
    · obtain ⟨j, hj⟩ := exists_threshold Y hjump N i hi
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose e₁ he₁ using hpExists
  choose e₂ he₂ using htExists
  have he₂max (i : ℕ) (hi : i < N) : RowMax (wolseyRhs d Y) N i (e₂ i) :=
    threshold_max d Y hd hY N i (e₂ i) (he₂ i hi)
  refine ⟨e₁, e₂, he₁, fun i hi => ⟨he₂ i hi, he₂max i hi⟩, ?_, ?_⟩
  · intro i k hik hk
    have hi := hik.trans_lt hk
    exact ⟨rightmost_mono d Y hd hY N i k (e₁ i) (e₁ k) hik (he₁ i hi) (he₁ k hk),
      threshold_mono Y hY N i k (e₂ i) (e₂ k) hik (he₂ i hi) (he₂ k hk)⟩
  · intro stock
    exact ⟨check_selected (productRhs d Y) stock N e₁ (fun i hi => (he₁ i hi).1),
      check_selected (wolseyRhs d Y) stock N e₂ he₂max⟩

end LotSizingProof

theorem OMA.solution : type_of% @OMA.S_mo_263389.main := LotSizingProof.solution

