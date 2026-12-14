import OMAStatements.S_mo_212730

namespace OMA_mo_212730_Proof

lemma orthGroup_compact (m : ℕ) : CompactSpace (Matrix.orthogonalGroup (Fin m) ℝ) := by
  have hsub : IsCompact (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    have hbox : IsCompact (Set.univ.pi fun (_ : Fin m) => Set.univ.pi fun (_ : Fin m) =>
        Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · have heq : (Matrix.orthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) =
          {A : Matrix (Fin m) (Fin m) ℝ | A * A.transpose = 1} := by
        ext A
        exact SetLike.mem_coe.trans (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ)
      rw [heq]
      exact isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const
    · intro (A : Matrix (Fin m) (Fin m) ℝ) hA i _ j _
      have hA' : A * A.transpose = 1 := by
        have hA2 : A ∈ Matrix.orthogonalGroup (Fin m) ℝ := hA
        rwa [Matrix.mem_orthogonalGroup_iff] at hA2
      have hrow : (A * A.transpose) i i = 1 := by
        rw [hA', Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at hrow
      simp only [Matrix.transpose_apply] at hrow
      have hsq : A i j ^ 2 ≤ 1 := by
        have hle : A i j * A i j ≤ ∑ k : Fin m, A i k * A i k :=
          Finset.single_le_sum (f := fun k => A i k * A i k)
            (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
        rw [hrow] at hle
        simpa [sq] using hle
      exact ⟨by nlinarith, by nlinarith⟩
  exact isCompact_iff_compactSpace.mp hsub

lemma orthEntry_continuous (m : ℕ) (i j : Fin m) :
    Continuous (fun A : Matrix.orthogonalGroup (Fin m) ℝ => A.1 i j) := by
  have h1 : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact h1.comp continuous_subtype_val

lemma blockSubgroup_isClosed (n : ℕ) :
    IsClosed (OMA.S_mo_212730.blockSubgroup n : Set (Matrix.orthogonalGroup (Fin (n + 3)) ℝ)) := by
  have heq : (OMA.S_mo_212730.blockSubgroup n : Set (Matrix.orthogonalGroup (Fin (n + 3)) ℝ)) =
      ⋂ (i : Fin (n + 3)) (j : Fin (n + 3)) (_ : i.1 < 3 ↔ ¬ j.1 < 3),
        {A : Matrix.orthogonalGroup (Fin (n + 3)) ℝ | A.1 i j = 0} := by
    ext A
    simp [OMA.S_mo_212730.blockSubgroup]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  exact isClosed_eq (orthEntry_continuous (n + 3) i j) continuous_const

lemma quotient_t2_of_isClosed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hH : IsClosed (H : Set G)) : T2Space (G ⧸ H) := by
  rw [t2_iff_isClosed_diagonal]
  have hq : Topology.IsQuotientMap
      (Prod.map (QuotientGroup.mk : G → G ⧸ H) (QuotientGroup.mk : G → G ⧸ H)) :=
    (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  rw [← hq.isClosed_preimage]
  have hpre : Prod.map (QuotientGroup.mk : G → G ⧸ H) (QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      Set.diagonal (G ⧸ H) = {p : G × G | p.1⁻¹ * p.2 ∈ H} := by
    ext ⟨a, b⟩
    simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]
  exact hH.preimage (continuous_fst.inv.mul continuous_snd)

lemma orthEmbed_mul (n : ℕ) (A B : Matrix.orthogonalGroup (Fin (n + 3)) ℝ) :
    OMA.S_mo_212730.orthEmbed n (A * B) =
      OMA.S_mo_212730.orthEmbed n A * OMA.S_mo_212730.orthEmbed n B := by
  ext i j
  change (OMA.S_mo_212730.orthEmbed n (A * B)).1 i j =
    ((OMA.S_mo_212730.orthEmbed n A).1 * (OMA.S_mo_212730.orthEmbed n B).1) i j
  rw [Matrix.mul_apply]
  simp only [OMA.S_mo_212730.orthEmbed, Matrix.of_apply]
  by_cases hi : i.1 < n + 3 <;> by_cases hj : j.1 < n + 3
  · simp only [hi, hj, dite_true]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
      dite_false, zero_mul, add_zero]
    change (A.1 * B.1) ⟨i.1, hi⟩ ⟨j.1, hj⟩ = _
    rw [Matrix.mul_apply]
  · simp only [hi, hj, dite_true, dite_false]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < n + 3 <;> simp [hk]
  · simp only [hi, hj, dite_true, dite_false]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < n + 3 <;> simp [hk]
  · simp only [hi, hj, dite_false]
    rw [Fin.sum_univ_castSucc]
    simp

lemma orthEmbed_continuous (n : ℕ) : Continuous (OMA.S_mo_212730.orthEmbed n) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hi : i.1 < n + 3 <;> by_cases hj : j.1 < n + 3
  · simp only [Matrix.of_apply, hi, hj, dite_true]
    exact orthEntry_continuous (n + 3) ⟨i.1, hi⟩ ⟨j.1, hj⟩
  · simp only [Matrix.of_apply, hi, hj, dite_true, dite_false]
    exact continuous_const
  · simp only [Matrix.of_apply, hi, hj, dite_true, dite_false]
    exact continuous_const
  · simp only [Matrix.of_apply, hi, hj, dite_false]
    exact continuous_const

lemma orthEmbed_mem_block_iff (n : ℕ) (A : Matrix.orthogonalGroup (Fin (n + 3)) ℝ) :
    OMA.S_mo_212730.orthEmbed n A ∈ OMA.S_mo_212730.blockSubgroup (n + 1) ↔
      A ∈ OMA.S_mo_212730.blockSubgroup n := by
  constructor
  · intro h i j hij
    have h' := h i.castSucc j.castSucc (by simpa using hij)
    simpa [OMA.S_mo_212730.orthEmbed, Fin.is_lt] using h'
  · intro h i j hij
    simp only [OMA.S_mo_212730.orthEmbed, Matrix.of_apply]
    by_cases hi : i.1 < n + 3 <;> by_cases hj : j.1 < n + 3
    · simp only [hi, hj, dite_true]
      exact h ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    · simp [hi, hj]
    · simp [hi, hj]
    · exfalso
      have : i.1 < 3 ↔ j.1 < 3 := by omega
      tauto

end OMA_mo_212730_Proof

open OMA_mo_212730_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_212730.main := by
  intro n
  have : CompactSpace (Matrix.orthogonalGroup (Fin (n + 3)) ℝ) := orthGroup_compact (n + 3)
  have : CompactSpace (Matrix.orthogonalGroup (Fin (n + 4)) ℝ) := orthGroup_compact (n + 4)
  have hcomp : CompactSpace (OMA.S_mo_212730.Grassmann3 n) := Quotient.compactSpace
  have hcomp' : CompactSpace (OMA.S_mo_212730.Grassmann3 (n + 1)) := Quotient.compactSpace
  have ht2 : T2Space (OMA.S_mo_212730.Grassmann3 n) :=
    quotient_t2_of_isClosed (OMA.S_mo_212730.blockSubgroup n) (blockSubgroup_isClosed n)
  have ht2' : T2Space (OMA.S_mo_212730.Grassmann3 (n + 1)) :=
    quotient_t2_of_isClosed (OMA.S_mo_212730.blockSubgroup (n + 1)) (blockSubgroup_isClosed (n + 1))
  refine ⟨hcomp, ht2, ?_⟩
  let φ : Matrix.orthogonalGroup (Fin (n + 3)) ℝ →* Matrix.orthogonalGroup (Fin (n + 4)) ℝ :=
    { toFun := OMA.S_mo_212730.orthEmbed n
      map_one' := by
        ext i j
        simp only [OMA.S_mo_212730.orthEmbed, Matrix.of_apply]
        by_cases hi : i.1 < n + 3 <;> by_cases hj : j.1 < n + 3
        · simp only [hi, hj, dite_true]
          change (1 : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ =
            (1 : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ) i j
          by_cases hij : i = j
          · subst hij; simp
          · have hij' : (⟨i.1, hi⟩ : Fin (n + 3)) ≠ ⟨j.1, hj⟩ := by
              intro h; exact hij (Fin.ext (congr_arg (Fin.val : Fin (n + 3) → ℕ) h))
            simp [hij, hij']
        · simp only [hi, hj, dite_true, dite_false]
          have hne : i ≠ j := by intro h; subst h; exact hj hi
          change 0 = (1 : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ) i j
          simp [hne]
        · simp only [hi, hj, dite_true, dite_false]
          have hne : i ≠ j := by intro h; subst h; exact hi hj
          change 0 = (1 : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ) i j
          simp [hne]
        · simp only [hi, hj, dite_false]
          have heq : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
          subst heq
          change 1 = (1 : Matrix (Fin (n + 4)) (Fin (n + 4)) ℝ) i i
          simp
      map_mul' := orthEmbed_mul n }
  let f : OMA.S_mo_212730.Grassmann3 n → OMA.S_mo_212730.Grassmann3 (n + 1) :=
    Quotient.lift (fun A => QuotientGroup.mk (φ A)) (by
      intro A B hAB
      rw [QuotientGroup.eq]
      rw [← map_inv, ← map_mul]
      exact (orthEmbed_mem_block_iff n (A⁻¹ * B)).mpr (QuotientGroup.leftRel_apply.mp hAB))
  have hf_cont : Continuous f :=
    continuous_quot_lift _ (continuous_quot_mk.comp (orthEmbed_continuous n))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    refine Quotient.inductionOn₂' x y (fun A B h => ?_) hxy
    change QuotientGroup.mk (φ A) = QuotientGroup.mk (φ B) at h
    change QuotientGroup.mk A = QuotientGroup.mk B
    rw [QuotientGroup.eq] at h ⊢
    rw [← map_inv, ← map_mul] at h
    exact (orthEmbed_mem_block_iff n (A⁻¹ * B)).mp h
  exact ⟨f, hf_cont.isClosedEmbedding hf_inj, fun A => rfl⟩
