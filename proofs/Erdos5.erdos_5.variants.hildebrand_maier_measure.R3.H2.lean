import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3

open MeasureTheory Set Erdos5

namespace E5

lemma chain (L : Set ℝ) (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)
    (hm : volume (L ∩ Icc 0 T) ≤ ENNReal.ofReal (T / 8 - ε)) (h8 : 0 ≤ T / 8 - ε) :
    ∀ k : ℕ, k ≤ 8 → ∃ β : Fin (k + 1) → ℝ, (∀ i, β i ∈ Icc (0 : ℝ) T) ∧ StrictMono β ∧
      (∀ i j, i < j → β j - β i ∉ L) ∧
      ∃ E : Set ℝ, volume E ≤ ENNReal.ofReal (k * ε) ∧
        Icc 0 (β (Fin.last k)) ⊆ E ∪ ⋃ i, (fun z => -β i + z) ⁻¹' (L ∩ Icc 0 T) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, hT.le⟩, ?_, ?_, {0}, by simp, ?_⟩
    · intro i j h
      exact absurd (Subsingleton.elim (α := Fin 1) i j) (ne_of_lt h)
    · intro i j h
      exact absurd (Subsingleton.elim (α := Fin 1) i j) (ne_of_lt h)
    · intro z hz
      exact Or.inl (le_antisymm hz.2 hz.1)
  | succ k ih =>
    intro hk
    obtain ⟨β, hmem, hmono, havoid, E, hE, hcov⟩ := ih (by omega)
    set U := ⋃ i, (fun z => -β i + z) ⁻¹' (L ∩ Icc 0 T) with hU
    set b := β (Fin.last k) with hb
    set A := {z : ℝ | z ∈ Ioc b T ∧ ∀ i, z - β i ∉ L} with hA
    have hcovU : ∀ z, b < z → z ≤ T → z ∉ A → z ∈ U := by
      intro z h1 h2 h3
      have : ∃ i, z - β i ∈ L := by
        by_contra hc
        exact h3 ⟨⟨h1, h2⟩, fun i hi => hc ⟨i, hi⟩⟩
      obtain ⟨i, hi⟩ := this
      refine mem_iUnion.mpr ⟨i, ?_⟩
      show -β i + z ∈ L ∩ Icc 0 T
      rw [neg_add_eq_sub]
      have h4 : β i ≤ b := hmono.monotone (Fin.le_last i)
      have h5 := (hmem i).1
      exact ⟨hi, by linarith, by linarith⟩
    have hUvol : volume U ≤ ENNReal.ofReal ((k + 1) * (T / 8 - ε)) := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      simp only [measure_preimage_add]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity)]
      have : ENNReal.ofReal ((k : ℝ) + 1) = ((k + 1 : ℕ) : ENNReal) := by
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
      rw [this]
      gcongr
    have hAne : A.Nonempty := by
      by_contra hc
      have hsub : Icc 0 T ⊆ (E ∪ {b}) ∪ U := by
        intro z hz
        rcases le_or_gt z b with h | h
        · rcases hcov ⟨hz.1, h⟩ with h' | h'
          · exact Or.inl (Or.inl h')
          · exact Or.inr h'
        · exact Or.inr (hcovU z h hz.2 (fun h' => hc ⟨z, h'⟩))
      have h1 := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
      have h2 : volume (E ∪ {b}) ≤ ENNReal.ofReal (k * ε) := by
        refine (measure_union_le _ _).trans ?_
        rw [Real.volume_singleton, add_zero]
        exact hE
      have h3 := h1.trans (add_le_add h2 hUvol)
      rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) h8), ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (by positivity) (mul_nonneg (by positivity) h8))] at h3
      have hk' : (k : ℝ) + 1 ≤ 8 := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_right hk' hT.le]
    have hbdd : BddBelow A := ⟨b, fun z hz => hz.1.1.le⟩
    obtain ⟨z, hzA, hz⟩ := exists_lt_of_csInf_lt hAne (show sInf A < sInf A + ε by linarith)
    have hsz : sInf A ≤ z := csInf_le hbdd hzA
    have hbs : b ≤ sInf A := le_csInf hAne (fun w hw => hw.1.1.le)
    set β' : Fin (k + 2) → ℝ := Fin.snoc β z with hβ'
    have hc : ∀ i : Fin (k + 1), β' i.castSucc = β i := fun i => by simp [hβ']
    have hl : β' (Fin.last (k + 1)) = z := by simp [hβ']
    have hlt : ∀ i, β i < z := fun i => lt_of_le_of_lt (hmono.monotone (Fin.le_last i)) hzA.1.1
    have hpair : ∀ i j : Fin (k + 2), i < j → β' i < β' j ∧ β' j - β' i ∉ L := by
      intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i =>
          rw [hc, hl]
          exact ⟨hlt i, hzA.2 i⟩
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
        | cast i =>
          rw [hc, hc]
          have h : i < j := Fin.castSucc_lt_castSucc_iff.mp hij
          exact ⟨hmono h, havoid i j h⟩
    refine ⟨β', ?_, fun i j h => (hpair i j h).1, fun i j h => (hpair i j h).2,
      E ∪ {b} ∪ Icc (sInf A) z, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [hl]
        exact ⟨(hmem (Fin.last k)).1.trans hzA.1.1.le, hzA.1.2⟩
      | cast i =>
        rw [hc]
        exact hmem i
    · have h2 : volume (E ∪ {b}) ≤ ENNReal.ofReal (k * ε) := by
        refine (measure_union_le _ _).trans ?_
        rw [Real.volume_singleton, add_zero]
        exact hE
      have h4 : volume (Icc (sInf A) z) ≤ ENNReal.ofReal ε := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      refine ((measure_union_le _ _).trans (add_le_add h2 h4)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) hε.le]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast
      ring
    · rw [hl]
      have hUU : U ⊆ ⋃ i, (fun z => -β' i + z) ⁻¹' (L ∩ Icc 0 T) := by
        intro w hw
        obtain ⟨i, hi⟩ := mem_iUnion.mp hw
        refine mem_iUnion.mpr ⟨i.castSucc, ?_⟩
        rw [hc]
        exact hi
      intro w hw
      rcases le_or_gt w b with h | h
      · rcases hcov ⟨hw.1, h⟩ with h' | h'
        · exact Or.inl (Or.inl (Or.inl h'))
        · exact Or.inr (hUU h')
      · rcases lt_or_ge w (sInf A) with h' | h'
        · refine Or.inr (hUU (hcovU w h (hw.2.trans hzA.1.2) (fun hh => ?_)))
          exact absurd (csInf_le hbdd hh) (not_le.mpr h')
        · exact Or.inl (Or.inr ⟨h', hw.2⟩)

end E5

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R3.H2 := by
  intro T hT ε hε h
  have h0 : 0 ≤ volume.real (limitPointSet ∩ Icc 0 T) := measureReal_nonneg
  have hfin : volume (limitPointSet ∩ Icc 0 T) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hm : volume (limitPointSet ∩ Icc 0 T) ≤ ENNReal.ofReal (T / 8 - ε) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal h.le
  obtain ⟨β, h1, h2, h3, _⟩ := E5.chain limitPointSet T ε hT hε hm (by linarith) 8 le_rfl
  exact ⟨β, h1, h2, h3⟩
