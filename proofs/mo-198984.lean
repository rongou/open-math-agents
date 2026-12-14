import OMAStatements.S_mo_198984

/-!
The bounded tableau count is a Vandermonde product in the shifted row lengths.
Its normalized logarithm, up to a shape-independent constant, converges to a
logarithmic integral along convergent row profiles. At fixed area, strict
concavity of the logarithm makes the maximizing profile unique almost everywhere.
-/

namespace OMA.S_mo_198984

open Filter Set MeasureTheory
open scoped Topology BigOperators

private abbrev BoundedTableau (p : ℕ) (μ : YoungDiagram) :=
  {T : SemistandardYoungTableau μ // ∀ c : ℕ × ℕ, c ∈ μ → T c.1 c.2 < p}

private theorem rowLen_le_of_fits {p : ℕ} {μ : YoungDiagram}
    (hμ : fitsSquare p μ) (i : ℕ) : μ.rowLen i ≤ p := by
  by_contra! h
  exact (Nat.lt_irrefl p) (hμ (i, p) (YoungDiagram.mem_iff_lt_rowLen.mpr h)).2

private theorem rowLen_eq_zero_of_fits {p : ℕ} {μ : YoungDiagram}
    (hμ : fitsSquare p μ) {i : ℕ} (hi : p ≤ i) : μ.rowLen i = 0 := by
  by_contra h
  exact (not_lt_of_ge hi)
    (hμ (i, 0) (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))).1

private theorem profile_antitone (p : ℕ) (μ : YoungDiagram) :
    Antitone (rowProfile p μ) := by
  intro x y hxy
  unfold rowProfile
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  exact_mod_cast μ.rowLen_anti _ _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg p)))

private theorem profile_range {p : ℕ} {μ : YoungDiagram}
    (hμ : fitsSquare p μ) (x : ℝ) : rowProfile p μ x ∈ Icc 0 1 := by
  by_cases hp : p = 0
  · simp [hp, rowProfile]
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))).mpr
      (by exact_mod_cast rowLen_le_of_fits hμ _)⟩

private theorem row_le_entry {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    {i j : ℕ} (h : (i, j) ∈ μ) : i ≤ T i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h₁ : (i, j) ∈ μ := μ.up_left_mem (Nat.le_succ i) le_rfl h
    exact Nat.succ_le_of_lt ((ih h₁).trans_lt (T.col_strict (Nat.lt_succ_self i) h))

private def lowerDiagram {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (p : ℕ) :
    YoungDiagram where
  cells := μ.cells.filter fun c => T c.1 c.2 < p
  isLowerSet := by
    intro b a hab hb
    rcases a with ⟨i, j⟩
    rcases b with ⟨k, l⟩
    have hik : i ≤ k := hab.1
    have hjl : j ≤ l := hab.2
    change (k, l) ∈ μ.cells.filter _ at hb
    obtain ⟨hkl, hTp⟩ := Finset.mem_filter.mp hb
    have hkl' := (YoungDiagram.mem_cells _).mp hkl
    have hil := μ.up_left_mem hik le_rfl hkl'
    change (i, j) ∈ μ.cells.filter _
    exact Finset.mem_filter.mpr
      ⟨(YoungDiagram.mem_cells _).mpr (μ.up_left_mem hik hjl hkl'),
       ((T.row_weak_of_le hjl hil).trans (T.col_weak hik hkl')).trans_lt hTp⟩

@[local simp] private theorem mem_lowerDiagram {μ : YoungDiagram}
    (T : SemistandardYoungTableau μ) (p i j : ℕ) :
    (i, j) ∈ lowerDiagram T p ↔ (i, j) ∈ μ ∧ T i j < p := by
  change (i, j) ∈ μ.cells.filter _ ↔ _
  rw [Finset.mem_filter, YoungDiagram.mem_cells]

private def HorizontalStrip (ν μ : YoungDiagram) : Prop :=
  ν ≤ μ ∧ ∀ i j : ℕ, (i + 1, j) ∈ μ → (i, j) ∈ ν

private theorem lowerDiagram_strip {μ : YoungDiagram} {p : ℕ}
    (T : BoundedTableau (p + 1) μ) : HorizontalStrip (lowerDiagram T.1 p) μ := by
  refine ⟨YoungDiagram.cells_subset_iff.mp (Finset.filter_subset _ _), ?_⟩
  intro i j h
  exact (mem_lowerDiagram _ _ _ _).mpr
    ⟨μ.up_left_mem (Nat.le_succ i) le_rfl h,
      (T.1.col_strict (Nat.lt_succ_self i) h).trans_le (Nat.le_of_lt_succ (T.2 _ h))⟩

private def restrictTableau {p : ℕ} {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    BoundedTableau p (lowerDiagram T p) where
  val :=
    { entry := fun i j => if (i, j) ∈ lowerDiagram T p then T i j else 0
      row_weak' := by
        intro i j₁ j₂ h h₂
        have h₁ := (lowerDiagram T p).up_left_mem le_rfl h.le h₂
        rw [if_pos h₁, if_pos h₂]
        exact T.row_weak h ((mem_lowerDiagram _ _ _ _).mp h₂).1
      col_strict' := by
        intro i₁ i₂ j h h₂
        have h₁ := (lowerDiagram T p).up_left_mem h.le le_rfl h₂
        rw [if_pos h₁, if_pos h₂]
        exact T.col_strict h ((mem_lowerDiagram _ _ _ _).mp h₂).1
      zeros' := by
        intro i j h
        exact if_neg h }
  property := by
    rintro ⟨i, j⟩ h
    change (if (i, j) ∈ lowerDiagram T p then T i j else 0) < p
    rw [if_pos h]
    exact ((mem_lowerDiagram _ _ _ _).mp h).2

private def extendTableau {p : ℕ} {μ ν : YoungDiagram}
    (hν : HorizontalStrip ν μ) (T : BoundedTableau p ν) :
    BoundedTableau (p + 1) μ where
  val :=
    { entry := fun i j => if (i, j) ∈ ν then T.1 i j else if (i, j) ∈ μ then p else 0
      row_weak' := by
        intro i j₁ j₂ h h₂
        by_cases hν₂ : (i, j₂) ∈ ν
        · rw [if_pos (ν.up_left_mem le_rfl h.le hν₂), if_pos hν₂]
          exact T.1.row_weak h hν₂
        · rw [if_neg hν₂, if_pos h₂]
          split_ifs with hν₁ hμ₁
          · exact (T.2 _ hν₁).le
          · exact le_rfl
          · exact Nat.zero_le _
      col_strict' := by
        intro i₁ i₂ j h h₂
        have hs : (i₁ + 1, j) ∈ μ := μ.up_left_mem (by omega) le_rfl h₂
        have hν₁ := hν.2 i₁ j hs
        rw [if_pos hν₁]
        by_cases hν₂ : (i₂, j) ∈ ν
        · rw [if_pos hν₂]
          exact T.1.col_strict h hν₂
        · rw [if_neg hν₂, if_pos h₂]
          exact T.2 _ hν₁
      zeros' := by
        intro i j h
        have h' : (i, j) ∉ ν := fun hm =>
          h ((YoungDiagram.mem_cells _).mp
            (YoungDiagram.cells_subset_iff.mpr hν.1 ((YoungDiagram.mem_cells _).mpr hm)))
        rw [if_neg h', if_neg h] }
  property := by
    rintro ⟨i, j⟩ h
    change (if (i, j) ∈ ν then T.1 i j else if (i, j) ∈ μ then p else 0) < p + 1
    split_ifs with hν'
    · exact (T.2 _ hν').trans (Nat.lt_succ_self p)
    · exact Nat.lt_succ_self p


@[local simp] private theorem extendTableau_apply {p : ℕ} {μ ν : YoungDiagram}
    (hν : HorizontalStrip ν μ) (T : BoundedTableau p ν) (i j : ℕ) :
    (extendTableau hν T).1 i j =
      if (i, j) ∈ ν then T.1 i j else if (i, j) ∈ μ then p else 0 := rfl

private theorem lowerDiagram_extend {p : ℕ} {μ ν : YoungDiagram}
    (hν : HorizontalStrip ν μ) (T : BoundedTableau p ν) :
    lowerDiagram (extendTableau hν T).1 p = ν := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  rw [mem_lowerDiagram, extendTableau_apply]
  by_cases h : (i, j) ∈ ν
  · have hm : (i, j) ∈ μ := hν.1 h
    simp [h, hm, T.2 (i, j) h]
  · by_cases hm : (i, j) ∈ μ <;> simp [h, hm]

private theorem extend_restrict {p : ℕ} {μ : YoungDiagram}
    (T : BoundedTableau (p + 1) μ) :
    extendTableau (lowerDiagram_strip T) (restrictTableau (p := p) T.1) = T := by
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  rw [extendTableau_apply]
  by_cases h : (i, j) ∈ lowerDiagram T.1 p
  · rw [if_pos h]
    change (if (i, j) ∈ lowerDiagram T.1 p then T.1 i j else 0) = T.1 i j
    rw [if_pos h]
  · rw [if_neg h]
    by_cases hm : (i, j) ∈ μ
    · rw [if_pos hm]
      have hlt : T.val i j < p + 1 := T.2 _ hm
      have hnot : ¬ T.val i j < p := fun hp => h ((mem_lowerDiagram _ _ _ _).mpr ⟨hm, hp⟩)
      omega
    · rw [if_neg hm, T.1.zeros hm]

private noncomputable def branchingEquiv {p : ℕ} {μ : YoungDiagram} :
    (Σ ν : {ν : YoungDiagram // HorizontalStrip ν μ}, BoundedTableau p ν.1) ≃
      BoundedTableau (p + 1) μ := by
  let extend : (Σ ν : {ν : YoungDiagram // HorizontalStrip ν μ}, BoundedTableau p ν.1) →
      BoundedTableau (p + 1) μ := fun ⟨ν, T⟩ => extendTableau ν.2 T
  refine Equiv.ofBijective extend ⟨?_, ?_⟩
  · rintro ⟨⟨ν, hν⟩, T⟩ ⟨⟨ν', hν'⟩, T'⟩ h
    change extendTableau hν T = extendTableau hν' T' at h
    have hh := congrArg (fun U : BoundedTableau (p + 1) μ => lowerDiagram U.1 p) h
    simp only [lowerDiagram_extend] at hh
    subst ν'
    have hT : T = T' := by
      apply Subtype.ext
      apply SemistandardYoungTableau.ext
      intro i j
      by_cases hc : (i, j) ∈ ν
      · simpa only [extendTableau_apply, if_pos hc] using
          congrArg (fun U : BoundedTableau (p + 1) μ => U.1 i j) h
      · rw [T.1.zeros hc, T'.1.zeros hc]
    subst T'
    rfl
  · intro T
    exact ⟨⟨⟨lowerDiagram T.1 p, lowerDiagram_strip T⟩, restrictTableau T.1⟩,
      extend_restrict T⟩

private theorem boundedTableau_finite (p : ℕ) (μ : YoungDiagram) :
    Finite (BoundedTableau p μ) := by
  let entries (T : BoundedTableau p μ) (c : μ.cells) : Fin p :=
    ⟨T.1 c.1.1 c.1.2, T.2 c.1 ((YoungDiagram.mem_cells _).mp c.2)⟩
  apply Finite.of_injective entries
  intro T U h
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i, j) ∈ μ
  · exact congrArg Fin.val (congrFun h ⟨(i, j), (YoungDiagram.mem_cells _).mpr hc⟩)
  · rw [T.1.zeros hc, U.1.zeros hc]

private def chooseMatrix {n : ℕ} (a : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((a i).choose j : ℝ)

private theorem chooseMatrix_det {n : ℕ} (a : Fin n → ℕ) :
    (chooseMatrix a).det * (∏ i : Fin n, ((i : ℕ).factorial : ℝ)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((a j : ℝ) - a i) := by
  rw [← Matrix.det_vandermonde]
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _
    (fun i => descPochhammer ℝ (i : ℕ))
    (fun i => descPochhammer_natDegree ℝ i)
    (fun i => monic_descPochhammer ℝ i)]
  rw [mul_comm, ← Matrix.det_mul_row]
  congr 1
  ext i j
  change ((j : ℕ).factorial : ℝ) * ((a i).choose j : ℝ) =
    (descPochhammer ℝ (j : ℕ)).eval (a i : ℝ)
  rw [descPochhammer_eval_eq_descFactorial, ← Nat.cast_mul,
    Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

private theorem sum_Ico_choose_real (a b k : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Finset.Ico a b, (j.choose k : ℝ)) =
      (b.choose (k + 1) : ℝ) - (a.choose (k + 1) : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, Nat.choose_succ_succ, Nat.cast_add]
    ring

private def differenceOperator (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of <| Fin.cons (fun j => if j = 0 then 1 else 0)
    (fun i j => (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0))

private theorem differenceOperator_det {n : ℕ} : (differenceOperator n).det = 1 := by
  have hl : (differenceOperator n).IsLowerTriangular := by
    intro i j h
    change i < j at h
    refine Fin.cases ?_ (fun k => ?_) i h
    · intro hj
      have hne : j ≠ 0 := ne_of_gt hj
      simp [differenceOperator, hne]
    · intro hj
      have hne₁ : j ≠ k.succ := ne_of_gt hj
      have hne₂ : j ≠ k.castSucc := by
        intro he
        subst j
        have hv : (k : ℕ) + 1 < (k : ℕ) := hj
        omega
      simp [differenceOperator, hne₁, hne₂]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  apply Finset.prod_eq_one
  intro i _
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [differenceOperator]
  · have hne : k.succ ≠ k.castSucc := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
    simp [differenceOperator, hne]

private theorem difference_mul_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) : (differenceOperator n * M) 0 j = M 0 j := by
  simp [Matrix.mul_apply, differenceOperator, ite_mul]

private theorem difference_mul_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin n) (j : Fin (n + 1)) :
    (differenceOperator n * M) i.succ j = M i.succ j - M i.castSucc j := by
  simp [Matrix.mul_apply, differenceOperator, sub_mul, ite_mul, Finset.sum_sub_distrib]

private abbrev Interlacing {n : ℕ} (a : Fin (n + 1) → ℕ) :=
  ∀ i : Fin n, ↑(Finset.Ico (a i.castSucc) (a i.succ))

private theorem chooseMatrix_branching {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : Monotone a) :
    (chooseMatrix a).det = ∑ b : Interlacing a, (chooseMatrix fun i => (b i).val).det := by
  classical
  let M := chooseMatrix a
  let D := differenceOperator n * M
  have hD : D.det = M.det := by simp [D, Matrix.det_mul, differenceOperator_det]
  change M.det = _
  rw [← hD, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hzero : ∀ i : Fin n, D i.succ 0 = 0 := by
    intro i
    simp [D, M, difference_mul_succ, chooseMatrix]
  have hone : D 0 0 = 1 := by
    simp [D, M, difference_mul_zero, chooseMatrix]
  simp only [hzero, hone, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  let rows : (i : Fin n) → ↑(Finset.Ico (a i.castSucc) (a i.succ)) → Fin n → ℝ :=
    fun _ b j => (b.val.choose j : ℝ)
  let A := (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^(Fin n)]→ₗ[ℝ] ℝ).toMultilinearMap
  change A (D.submatrix Fin.succ Fin.succ) =
    ∑ b : Interlacing a, A fun i => rows i (b i)
  rw [← A.map_sum rows]
  congr 1
  funext i j
  simp only [Finset.sum_apply]
  change D i.succ j.succ = ∑ b : ↑(Finset.Ico (a i.castSucc) (a i.succ)), (b.val.choose j : ℝ)
  have hi : i.castSucc ≤ i.succ := Nat.le_succ _
  calc
    _ = (a i.succ).choose (j + 1 : ℕ) - ((a i.castSucc).choose (j + 1 : ℕ) : ℝ) := by
      simp [D, M, difference_mul_succ, chooseMatrix]
    _ = ∑ b ∈ Finset.Ico (a i.castSucc) (a i.succ), (b.choose j : ℝ) :=
      (sum_Ico_choose_real _ _ _ (ha hi)).symm
    _ = _ := (Finset.sum_coe_sort _ (fun b : ℕ => (b.choose j : ℝ))).symm

private def HeightLE (n : ℕ) (μ : YoungDiagram) : Prop :=
  ∀ i j : ℕ, (i, j) ∈ μ → i < n

private theorem height_of_bounded {n : ℕ} {ν : YoungDiagram}
    (T : BoundedTableau n ν) : HeightLE n ν :=
  fun _ _ h => (row_le_entry T.1 h).trans_lt (T.2 _ h)

private def shiftedRows (n : ℕ) (μ : YoungDiagram) (i : Fin n) : ℕ :=
  μ.rowLen (i.rev : ℕ) + i

private theorem shiftedRows_strictMono (n : ℕ) (μ : YoungDiagram) :
    StrictMono (shiftedRows n μ) := by
  intro i j h
  have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr h.le
  have hlen := μ.rowLen_anti _ _ (show (j.rev : ℕ) ≤ (i.rev : ℕ) from hrev)
  exact Nat.add_lt_add_of_le_of_lt hlen (show (i : ℕ) < (j : ℕ) from h)

private def diagramOfRows {n : ℕ} (a : Fin n → ℕ) (ha : Antitone a) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn a) ha.sortedGE_ofFn

private theorem mem_diagramOfRows {n : ℕ} {a : Fin n → ℕ} {ha : Antitone a} {i j : ℕ} :
    (i, j) ∈ diagramOfRows a ha ↔ ∃ h : i < n, j < a ⟨i, h⟩ := by
  unfold diagramOfRows
  rw [YoungDiagram.mem_ofRowLens]
  simp

private theorem rowLen_diagramOfRows {n : ℕ} {a : Fin n → ℕ} {ha : Antitone a} (i : Fin n) :
    (diagramOfRows a ha).rowLen i = a i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_diagramOfRows]
  simp [i.isLt]

private def interlaceOfStrip {n : ℕ} {μ ν : YoungDiagram}
    (hν : HorizontalStrip ν μ) : Interlacing (shiftedRows (n + 1) μ) :=
  fun i => ⟨shiftedRows n ν i, by
    rw [Finset.mem_Ico]
    simp only [shiftedRows, Fin.rev_castSucc, Fin.rev_succ, Fin.val_castSucc, Fin.val_succ]
    have hl : μ.rowLen ((i.rev : ℕ) + 1) ≤ ν.rowLen (i.rev : ℕ) := by
      by_contra! h
      exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp (hν.2 _ _
        (YoungDiagram.mem_iff_lt_rowLen.mpr h)))
    have hu : ν.rowLen (i.rev : ℕ) ≤ μ.rowLen (i.rev : ℕ) := by
      by_contra! h
      exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp (hν.1
        (YoungDiagram.mem_iff_lt_rowLen.mpr h)))
    omega⟩

private def unshift {n : ℕ} {μ : YoungDiagram}
    (b : Interlacing (shiftedRows (n + 1) μ)) (i : Fin n) : ℕ :=
  (b i.rev).val - (i.rev : ℕ)

private theorem unshift_bounds {n : ℕ} {μ : YoungDiagram}
    (b : Interlacing (shiftedRows (n + 1) μ)) (i : Fin n) :
    μ.rowLen ((i : ℕ) + 1) ≤ unshift b i ∧ unshift b i ≤ μ.rowLen (i : ℕ) := by
  have h := Finset.mem_Ico.mp (b i.rev).property
  simp only [shiftedRows, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev,
    Fin.val_castSucc, Fin.val_succ] at h
  unfold unshift
  omega

private theorem unshift_antitone {n : ℕ} {μ : YoungDiagram}
    (b : Interlacing (shiftedRows (n + 1) μ)) : Antitone (unshift b) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (unshift_bounds b j).2.trans
      ((μ.rowLen_anti _ _ (show (i : ℕ) + 1 ≤ (j : ℕ) from h)).trans
        (unshift_bounds b i).1)

private def diagramOfInterlace {n : ℕ} {μ : YoungDiagram} (hμ : HeightLE (n + 1) μ)
    (b : Interlacing (shiftedRows (n + 1) μ)) :
    {ν : YoungDiagram // HorizontalStrip ν μ ∧ HeightLE n ν} := by
  refine ⟨diagramOfRows (unshift b) (unshift_antitone b), ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨i, j⟩ := c
    obtain ⟨hi, hj⟩ := mem_diagramOfRows.mp hc
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (hj.trans_le (unshift_bounds b ⟨i, hi⟩).2)
  · intro i j h
    have hi : i < n := by have := hμ (i + 1) j h; omega
    exact mem_diagramOfRows.mpr
      ⟨hi, (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le (unshift_bounds b ⟨i, hi⟩).1⟩
  · intro i j h
    exact (mem_diagramOfRows.mp h).choose

private def stripEquiv {n : ℕ} {μ : YoungDiagram} (hμ : HeightLE (n + 1) μ) :
    {ν : YoungDiagram // HorizontalStrip ν μ ∧ HeightLE n ν} ≃
      Interlacing (shiftedRows (n + 1) μ) where
  toFun ν := interlaceOfStrip ν.2.1
  invFun := diagramOfInterlace hμ
  left_inv := by
    intro ν
    apply Subtype.ext
    apply SetLike.ext
    rintro ⟨i, j⟩
    change (i, j) ∈ diagramOfRows (unshift (interlaceOfStrip ν.2.1))
      (unshift_antitone _) ↔ (i, j) ∈ ν.1
    rw [mem_diagramOfRows]
    constructor
    · rintro ⟨hi, hj⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr
        (by simpa [unshift, interlaceOfStrip, shiftedRows] using hj)
    · intro h
      refine ⟨ν.2.2 i j h, ?_⟩
      simpa [unshift, interlaceOfStrip, shiftedRows] using YoungDiagram.mem_iff_lt_rowLen.mp h
  right_inv := by
    intro b
    funext i
    apply Subtype.ext
    change shiftedRows n (diagramOfRows (unshift b) (unshift_antitone b)) i = (b i).val
    rw [shiftedRows, rowLen_diagramOfRows]
    have h := (Finset.mem_Ico.mp (b i).property).1
    simp only [shiftedRows, Fin.val_castSucc] at h
    unfold unshift
    rw [Fin.rev_rev]
    omega

private noncomputable def interlacingTableauEquiv {n : ℕ} {μ : YoungDiagram}
    (hμ : HeightLE (n + 1) μ) :
    (Σ b : Interlacing (shiftedRows (n + 1) μ),
      BoundedTableau n ((stripEquiv hμ).symm b).1) ≃ BoundedTableau (n + 1) μ := by
  let embed :
      (Σ ν : {ν : YoungDiagram // HorizontalStrip ν μ ∧ HeightLE n ν},
        BoundedTableau n ν.1) →
      (Σ ν : {ν : YoungDiagram // HorizontalStrip ν μ}, BoundedTableau n ν.1) :=
    fun ⟨ν, T⟩ => ⟨⟨ν.1, ν.2.1⟩, T⟩
  let e := Equiv.ofBijective ((branchingEquiv (p := n) (μ := μ)) ∘ embed) ?_
  · exact (Equiv.sigmaCongrLeft (stripEquiv hμ).symm).trans e
  constructor
  · intro ⟨⟨ν, hν⟩, T⟩ ⟨⟨ν', hν'⟩, T'⟩ h
    have hh := (branchingEquiv (p := n) (μ := μ)).injective h
    have hd := congrArg (fun x : Σ ν : {ν : YoungDiagram // HorizontalStrip ν μ},
        BoundedTableau n ν.1 => x.1.1) hh
    change ν = ν' at hd
    subst ν'
    have hT : T = T' := eq_of_heq (Sigma.mk.inj hh).2
    subst T'
    rfl
  · intro T
    let V := restrictTableau (p := n) T.1
    exact ⟨⟨⟨lowerDiagram T.1 n, lowerDiagram_strip T, height_of_bounded V⟩, V⟩,
      extend_restrict T⟩

private theorem tableauCount_eq_det (n : ℕ) (μ : YoungDiagram) (hμ : HeightLE n μ) :
    (tableauCount n μ : ℝ) = (chooseMatrix (shiftedRows n μ)).det := by
  induction n generalizing μ with
  | zero =>
    have hnone : ∀ i j, (i, j) ∉ μ := fun i j h => Nat.not_lt_zero _ (hμ i j h)
    have hcount : tableauCount 0 μ = 1 := by
      apply Nat.card_eq_one_iff_unique.mpr
      refine ⟨⟨?_⟩, ⟨⟨SemistandardYoungTableau.highestWeight μ, ?_⟩⟩⟩
      · intro T U
        apply Subtype.ext
        apply SemistandardYoungTableau.ext
        intro i j
        rw [T.1.zeros (hnone _ _), U.1.zeros (hnone _ _)]
      · rintro ⟨i, j⟩ h
        exact (hnone _ _ h).elim
    rw [hcount, Nat.cast_one, Matrix.det_isEmpty]
  | succ n ih =>
    classical
    let e := stripEquiv hμ
    let (b : Interlacing (shiftedRows (n + 1) μ)) :=
      boundedTableau_finite n (e.symm b).1
    change (Nat.card (BoundedTableau (n + 1) μ) : ℝ) = _
    rw [← Nat.card_congr (interlacingTableauEquiv hμ), Nat.card_sigma, Nat.cast_sum,
      chooseMatrix_branching _ (shiftedRows_strictMono _ _).monotone]
    apply Finset.sum_congr rfl
    intro b _
    change (tableauCount n (e.symm b).1 : ℝ) = _
    rw [ih _ (e.symm b).2.2]
    congr 2
    funext i
    exact congrArg (fun c : Interlacing (shiftedRows (n + 1) μ) => (c i).val)
      (e.apply_symm_apply b)

private theorem helly_ae (F : ℕ → ℝ → ℝ) (hF : ∀ n, Antitone (F n))
    (hB : ∀ n x, F n x ∈ Icc 0 1) :
    ∃ (f : ℝ → ℝ) (φ : ℕ → ℕ), Antitone f ∧ (∀ x, f x ∈ Icc 0 1) ∧ StrictMono φ ∧
      ∀ᵐ x ∂(volume : Measure ℝ), Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let values (n : ℕ) (q : ℚ) : Icc (0 : ℝ) 1 := ⟨F n q, hB n q⟩
  obtain ⟨v, φ, hφ, hrat⟩ := CompactSpace.tendsto_subseq values
  let U (x : ℝ) (n : ℕ) := F (φ n) x
  let f (x : ℝ) := limsup (U x) atTop
  let g (x : ℝ) := liminf (U x) atTop
  have hUpper (x : ℝ) : IsBoundedUnder (· ≤ ·) atTop (U x) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n => (hB (φ n) x).2)⟩
  have hLower (x : ℝ) : IsBoundedUnder (· ≥ ·) atTop (U x) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n => (hB (φ n) x).1)⟩
  have hf : Antitone f := fun x y h =>
    limsup_le_limsup (Eventually.of_forall fun n => hF (φ n) h)
      (hLower y).isCoboundedUnder_flip (hUpper x)
  have hg : Antitone g := fun x y h =>
    liminf_le_liminf (Eventually.of_forall fun n => hF (φ n) h)
      (hLower y) (hUpper x).isCoboundedUnder_flip
  have hf0 (x : ℝ) : 0 ≤ f x := by
    refine le_limsup_of_le (hUpper x) fun _ h => ?_
    obtain ⟨n, hn⟩ := h.exists
    exact (hB (φ n) x).1.trans hn
  have hf1 (x : ℝ) : f x ≤ 1 :=
    limsup_le_of_le (hLower x).isCoboundedUnder_flip
      (Eventually.of_forall fun n => (hB (φ n) x).2)
  have hq (q : ℚ) : f q = g q := by
    have H : Tendsto (U q) atTop (𝓝 ((v q).val)) :=
      (continuous_subtype_val.continuousAt).tendsto.comp (tendsto_pi_nhds.mp hrat q)
    exact H.limsup_eq.trans H.liminf_eq.symm
  have hcf : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt f x :=
    by simpa only [Set.mem_ofPred_eq, not_not] using hf.countable_not_continuousAt.ae_notMem volume
  have hcg : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt g x :=
    by simpa only [Set.mem_ofPred_eq, not_not] using hg.countable_not_continuousAt.ae_notMem volume
  refine ⟨f, φ, hf, fun x => ⟨hf0 x, hf1 x⟩, hφ, ?_⟩
  filter_upwards [hcf, hcg] with x hfx hgx
  let s := Set.range (fun q : ℚ => (q : ℝ))
  have : NeBot (𝓝[s] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp (Rat.denseRange_cast x)
  have heq : f x = g x :=
    tendsto_nhds_unique_of_eventuallyEq hfx.continuousWithinAt hgx.continuousWithinAt
      (eventually_nhdsWithin_of_forall (s := s) (p := fun y => f y = g y) (by
        rintro _ ⟨q, rfl⟩
        exact hq q))
  exact tendsto_of_liminf_eq_limsup heq.symm rfl (hUpper x) (hLower x)

private theorem profile_ae_to_L1 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hF : ∀ n, Antitone (F n)) (hf : Antitone f)
    (hB : ∀ n x, F n x ∈ Icc 0 1) (hb : ∀ x, f x ∈ Icc 0 1)
    (hlim : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x in (0 : ℝ)..1, |F n x - f x|) atTop (𝓝 0) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrable_const _
  have H := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (F := fun n x => |F n x - f x|) (f := fun _ => 0)
    (fun n => ((hF n).measurable.sub hf.measurable).abs.aestronglyMeasurable) hi
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      have h := hB n x
      have hh := hb x
      exact ⟨by linarith [h.1, hh.2], by linarith [h.2, hh.1]⟩)
    (hlim.mono fun x hx => by simpa using (hx.sub (tendsto_const_nhds (x := f x))).abs)
  simpa using H

private theorem tableauCount_pos {p : ℕ} {μ : YoungDiagram} (hμ : HeightLE p μ) :
    0 < tableauCount p μ := by
  let : Finite (BoundedTableau p μ) := boundedTableau_finite p μ
  let : Nonempty (BoundedTableau p μ) :=
    ⟨⟨SemistandardYoungTableau.highestWeight μ, by
      rintro ⟨i, j⟩ h
      simpa [h] using hμ i j h⟩⟩
  exact Nat.card_pos

private noncomputable def pairLog (p : ℕ) (μ : YoungDiagram) : ℝ :=
  ∑ i : Fin p, ∑ j ∈ Finset.Ioi i,
    Real.log (((shiftedRows p μ j : ℝ) - shiftedRows p μ i) / p)

private theorem pairLog_eq {p : ℕ} {μ : YoungDiagram} (hp : 0 < p) (hμ : HeightLE p μ) :
    pairLog p μ = Real.log (tableauCount p μ) +
      Real.log (∏ i : Fin p, ((i : ℕ).factorial : ℝ)) -
      ∑ i : Fin p, ∑ _j ∈ Finset.Ioi i, Real.log p := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hcount : (0 : ℝ) < tableauCount p μ := Nat.cast_pos.mpr (tableauCount_pos hμ)
  have hfac : (0 : ℝ) < ∏ i : Fin p, ((i : ℕ).factorial : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos i)
  have hdiff (i j : Fin p) (h : i < j) : (0 : ℝ) < (shiftedRows p μ j : ℝ) - shiftedRows p μ i :=
    sub_pos.mpr (by exact_mod_cast shiftedRows_strictMono p μ h)
  have hprod (i : Fin p) :
      0 < ∏ j ∈ Finset.Ioi i, ((shiftedRows p μ j : ℝ) - shiftedRows p μ i) :=
    Finset.prod_pos fun j hj => hdiff i j (Finset.mem_Ioi.mp hj)
  have heq : (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, ((shiftedRows p μ j : ℝ) - shiftedRows p μ i)) =
      (tableauCount p μ : ℝ) * (∏ i : Fin p, ((i : ℕ).factorial : ℝ)) := by
    rw [tableauCount_eq_det _ _ hμ, chooseMatrix_det]
  have hsum : (∑ i : Fin p, ∑ j ∈ Finset.Ioi i,
      Real.log ((shiftedRows p μ j : ℝ) - shiftedRows p μ i)) =
      Real.log (∏ i : Fin p, ∏ j ∈ Finset.Ioi i,
        ((shiftedRows p μ j : ℝ) - shiftedRows p μ i)) := by
    rw [Real.log_prod (fun i _ => (hprod i).ne')]
    exact Finset.sum_congr rfl fun i _ =>
      (Real.log_prod (fun j hj => (hdiff i j (Finset.mem_Ioi.mp hj)).ne')).symm
  have hre : pairLog p μ = (∑ i : Fin p, ∑ j ∈ Finset.Ioi i,
      (Real.log ((shiftedRows p μ j : ℝ) - shiftedRows p μ i) - Real.log p)) := by
    unfold pairLog
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      Real.log_div (hdiff i j (Finset.mem_Ioi.mp hj)).ne' hp'.ne'
  simp only [hre, Finset.sum_sub_distrib, hsum, heq, Real.log_mul hcount.ne' hfac.ne']

private noncomputable def unitMeasure : Measure ℝ := volume.restrict (Ico 0 1)

private theorem interval_to_unit (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x, f x ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold unitMeasure
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]

private noncomputable def grid (p : ℕ) (i : Fin p) : Set ℝ :=
  Ico ((i.val : ℝ) / p) (((i.val : ℝ) + 1) / p)

private theorem mem_grid_iff {p : ℕ} (hp : 0 < p) (i : Fin p) (x : ℝ) :
    x ∈ grid p i ↔ x ∈ Ico (0 : ℝ) 1 ∧ ⌊(p : ℝ) * x⌋₊ = i.val := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hi : (i.val : ℝ) + 1 ≤ p := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  constructor
  · intro hx
    have hl := (div_le_iff₀ hp').mp hx.1
    have hu := (lt_div_iff₀ hp').mp hx.2
    have hx0 : 0 ≤ x := by linarith [div_nonneg hi0 hp'.le, hx.1]
    have hx1 : x < 1 := by
      apply lt_of_lt_of_le hx.2
      exact (div_le_one hp').mpr hi
    refine ⟨⟨hx0, hx1⟩, ?_⟩
    rw [Nat.floor_eq_iff (mul_nonneg hp'.le hx0)]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx, hfloor⟩
    have h := (Nat.floor_eq_iff (mul_nonneg hp'.le hx.1)).mp hfloor
    exact ⟨(div_le_iff₀ hp').mpr (by linarith [h.1]),
      (lt_div_iff₀ hp').mpr (by linarith [h.2])⟩

private theorem grid_cover {p : ℕ} (hp : 0 < p) : (⋃ i : Fin p, grid p i) = Ico 0 1 := by
  ext x
  simp only [Set.mem_iUnion, mem_grid_iff hp]
  constructor
  · rintro ⟨i, hx, _⟩
    exact hx
  · intro hx
    have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have ht : ⌊(p : ℝ) * x⌋₊ < p :=
      (Nat.floor_lt (mul_nonneg hp'.le hx.1)).mpr (by nlinarith [hx.2])
    exact ⟨⟨_, ht⟩, hx, rfl⟩

private theorem grid_disjoint {p : ℕ} (hp : 0 < p) :
    Pairwise (fun i j : Fin p => Disjoint (grid p i) (grid p j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hi hj
  exact hij (Fin.ext (((mem_grid_iff hp i x).mp hi).2.symm.trans ((mem_grid_iff hp j x).mp hj).2))

private theorem grid_volume {p : ℕ} (i : Fin p) : volume.real (grid p i) = 1 / p := by
  unfold grid
  rw [Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))]
  ring

private theorem card_sum_rows {p : ℕ} {μ : YoungDiagram} (hμ : HeightLE p μ) :
    μ.cells.card = ∑ i : Fin p, μ.rowLen i := by
  have h : Set.MapsTo Prod.fst (μ.cells : Set (ℕ × ℕ)) (Finset.range p : Set ℕ) := by
    rintro ⟨i, j⟩ hc
    exact Finset.mem_range.mpr (hμ i j ((YoungDiagram.mem_cells _).mp hc))
  rw [Finset.card_eq_sum_card_fiberwise h, Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => (YoungDiagram.rowLen_eq_card μ).symm

private theorem profile_integral {p : ℕ} {μ : YoungDiagram} (hp : 0 < p)
    (hμ : HeightLE p μ) :
    (∫ x, rowProfile p μ x ∂unitMeasure) = (μ.cells.card : ℝ) / (p : ℝ)^2 := by
  have hconst (i : Fin p) : Set.EqOn (rowProfile p μ)
      (fun _ => (μ.rowLen i : ℝ) / p) (grid p i) := by
    intro x hx
    unfold rowProfile
    rw [((mem_grid_iff hp i x).mp hx).2]
  unfold unitMeasure
  rw [← grid_cover hp]
  rw [integral_iUnion_fintype (s := grid p) (fun _ => measurableSet_Ico) (grid_disjoint hp)]
  · rw [card_sum_rows hμ, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_congr_fun (s := grid p i) measurableSet_Ico (hconst i),
      setIntegral_const, grid_volume, smul_eq_mul]
    ring
  · intro i
    exact (integrableOn_const (by simp [grid, Real.volume_Ico])).congr_fun
      (hconst i).symm measurableSet_Ico


private noncomputable def squareMeasure : Measure (ℝ × ℝ) :=
  unitMeasure.prod unitMeasure

private theorem unit_ae : ∀ᵐ x ∂unitMeasure, x ∈ Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

private theorem square_ae : ∀ᵐ z ∂squareMeasure, z.1 ∈ Ico (0 : ℝ) 1 ∧ z.2 ∈ Ico (0 : ℝ) 1 := by
  unfold squareMeasure unitMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)

private theorem unit_probability : IsProbabilityMeasure unitMeasure := by
  constructor
  simp [unitMeasure, Real.volume_Ico]

private theorem square_finite : IsFiniteMeasure squareMeasure := by
  unfold squareMeasure unitMeasure
  infer_instance

private noncomputable def gap (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  f z.2 - f z.1 + (z.1 - z.2)

private noncomputable def logGap (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.2 < z.1 then Real.log (gap f z) else 0

private noncomputable def energy (f : ℝ → ℝ) : ℝ :=
  ∫ z, logGap f z ∂squareMeasure

private noncomputable def bin (p : ℕ) (x : ℝ) : ℕ := ⌊(p : ℝ) * x⌋₊

private noncomputable def binPoint (p : ℕ) (x : ℝ) : ℝ := (bin p x : ℝ) / p

private noncomputable def gridLog (p : ℕ) (μ : YoungDiagram) (z : ℝ × ℝ) : ℝ :=
  if bin p z.2 < bin p z.1 then Real.log
    (rowProfile p μ z.2 - rowProfile p μ z.1 + (binPoint p z.1 - binPoint p z.2))
  else 0

private theorem binPoint_bounds {p : ℕ} (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    binPoint p x ≤ x ∧ x < binPoint p x + 1 / p := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  refine ⟨(div_le_iff₀ hp').mpr ?_, ?_⟩
  · simpa [bin, mul_comm] using Nat.floor_le (mul_nonneg hp'.le hx)
  · rw [binPoint, ← add_div, lt_div_iff₀ hp']
    simpa [bin, mul_comm] using Nat.lt_floor_add_one ((p : ℝ) * x)

private theorem abs_log_bound {d a : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ha : d / 2 ≤ a)
    (ha2 : a ≤ 2) : |Real.log a| ≤ |Real.log d| + Real.log 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hl := Real.log_le_log (by positivity : 0 < d / 2) ha
  have hu := Real.log_le_log ha0 ha2
  rw [Real.log_div hd.ne' (by norm_num)] at hl
  have hdlog := Real.log_nonpos hd.le hd1
  rw [abs_of_nonpos hdlog, abs_le]
  exact ⟨by linarith, by linarith⟩

private noncomputable def logMajorant (z : ℝ × ℝ) : ℝ :=
  |Real.log (z.1 - z.2)| + Real.log 2

private theorem logMajorant_integrable : Integrable logMajorant squareMeasure := by
  let : IsFiniteMeasure squareMeasure := square_finite
  unfold logMajorant
  apply Integrable.add _ (integrable_const _)
  let A : Set ℝ := Ico 0 1
  let B : Set ℝ := Ioc (-2) 2
  have hA : Integrable (A.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (by simp [Real.volume_Ico]))
  have hB : Integrable (B.indicator (fun t => |Real.log t|)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-2 : ℝ) ≤ 2)).mp
        intervalIntegral.intervalIntegrable_log').abs
  have hs := MeasurePreserving.integrable_comp_of_integrable
    (measurePreserving_prod_neg_add (volume : Measure ℝ) (volume : Measure ℝ)) (hA.mul_prod hB)
  have hs' := hs.mono_measure
    (show squareMeasure ≤ (volume : Measure ℝ).prod volume from
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  refine hs'.congr ?_
  filter_upwards [square_ae] with z hz
  have hBz : -z.1 + z.2 ∈ B := ⟨by linarith [hz.1.2, hz.2.1], by linarith [hz.1.1, hz.2.2]⟩
  have he : -z.1 + z.2 = -(z.1 - z.2) := by ring
  change A.indicator (fun _ => (1 : ℝ)) z.1 * B.indicator (fun t => |Real.log t|) (-z.1 + z.2) =
    |Real.log (z.1 - z.2)|
  rw [Set.indicator_of_mem hz.1, Set.indicator_of_mem hBz, one_mul, he, Real.log_neg_eq_log]

private theorem logGap_measurable {f : ℝ → ℝ} (hf : Measurable f) : Measurable (logGap f) := by
  unfold logGap gap
  exact (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).add
    (measurable_fst.sub measurable_snd)).log.piecewise (measurableSet_lt measurable_snd measurable_fst)
      measurable_const

private theorem logGap_bound {f : ℝ → ℝ} (hf : Antitone f) (hB : ∀ x, f x ∈ Icc 0 1)
    {z : ℝ × ℝ} (hz : z.1 ∈ Ico (0 : ℝ) 1 ∧ z.2 ∈ Ico (0 : ℝ) 1) :
    ‖logGap f z‖ ≤ logMajorant z := by
  unfold logGap logMajorant
  rw [Real.norm_eq_abs]
  by_cases h : z.2 < z.1
  · rw [if_pos h]
    apply abs_log_bound (sub_pos.mpr h) (by linarith [hz.1.2, hz.2.1])
    · unfold gap
      linarith [hf h.le]
    · unfold gap
      linarith [(hB z.2).2, (hB z.1).1, hz.1.2, hz.2.1]
  · rw [if_neg h, abs_zero]
    exact add_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))

private theorem logGap_integrable {f : ℝ → ℝ} (hf : Antitone f) (hB : ∀ x, f x ∈ Icc 0 1) :
    Integrable (logGap f) squareMeasure :=
  logMajorant_integrable.mono' (logGap_measurable hf.measurable).aestronglyMeasurable
    (square_ae.mono fun _ hz => logGap_bound hf hB hz)

private theorem gridLog_measurable (p : ℕ) (μ : YoungDiagram) : Measurable (gridLog p μ) := by
  have hbin : Measurable (bin p) := Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  have hbp : Measurable (binPoint p) := ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hbin).div_const _
  have hr := (profile_antitone p μ).measurable
  unfold gridLog
  exact (((hr.comp measurable_snd).sub (hr.comp measurable_fst)).add
    ((hbp.comp measurable_fst).sub (hbp.comp measurable_snd))).log.piecewise
      (measurableSet_lt (hbin.comp measurable_snd) (hbin.comp measurable_fst)) measurable_const

private theorem gridLog_bound {p : ℕ} {μ : YoungDiagram} (hp : 0 < p) (hμ : fitsSquare p μ)
    {z : ℝ × ℝ} (hz : z.1 ∈ Ico (0 : ℝ) 1 ∧ z.2 ∈ Ico (0 : ℝ) 1) :
    ‖gridLog p μ z‖ ≤ logMajorant z := by
  unfold gridLog logMajorant
  rw [Real.norm_eq_abs]
  by_cases h : bin p z.2 < bin p z.1
  · rw [if_pos h]
    have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hm : Monotone (bin p) := fun _ _ hxy => Nat.floor_mono
      (mul_le_mul_of_nonneg_left hxy hp'.le)
    have hxy : z.2 < z.1 := lt_of_not_ge (fun hh => (not_lt_of_ge (hm hh)) h)
    have hstep : 1 / (p : ℝ) ≤ binPoint p z.1 - binPoint p z.2 := by
      unfold binPoint
      rw [← sub_div, div_le_div_iff_of_pos_right hp']
      have h' : (bin p z.2 : ℝ) + 1 ≤ bin p z.1 := by exact_mod_cast h
      linarith
    have hx := binPoint_bounds hp hz.1.1
    have hy := binPoint_bounds hp hz.2.1
    apply abs_log_bound (sub_pos.mpr hxy) (by linarith [hz.1.2, hz.2.1])
    · linarith [profile_antitone p μ hxy.le, hx.2, hy.1]
    · have hpos : 0 ≤ binPoint p z.2 := by unfold binPoint; positivity
      linarith [(profile_range hμ z.2).2, (profile_range hμ z.1).1, hx.1, hz.1.2]
  · rw [if_neg h, abs_zero]
    exact add_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))

private theorem gridLog_integrable {p : ℕ} {μ : YoungDiagram} (hp : 0 < p) (hμ : fitsSquare p μ) :
    Integrable (gridLog p μ) squareMeasure :=
  logMajorant_integrable.mono' (gridLog_measurable p μ).aestronglyMeasurable
    (square_ae.mono fun _ hz => gridLog_bound hp hμ hz)

private theorem binPoint_tendsto {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {x : ℝ} (hx : 0 ≤ x) : Tendsto (fun n => binPoint (p n) x) atTop (𝓝 x) := by
  have hp0 : ∀ᶠ n in atTop, 0 < p n := hp.eventually (eventually_gt_atTop 0)
  have ht : Tendsto (fun n => (1 : ℝ) / p n) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using ((tendsto_inv_atTop_zero :
      Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0)).comp (tendsto_natCast_atTop_atTop.comp hp))
  have hl : Tendsto (fun n => x - (1 : ℝ) / p n) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hp0.mono fun n hn => by linarith [(binPoint_bounds hn hx).2])
    (hp0.mono fun _ hn => (binPoint_bounds hn hx).1)

private theorem gridLog_tendsto_energy {p : ℕ → ℕ} {μ : ℕ → YoungDiagram} {f : ℝ → ℝ}
    (hp : Tendsto p atTop atTop) (hμ : ∀ n, fitsSquare (p n) (μ n)) (hf : Antitone f)
    (hlim : ∀ᵐ x ∂unitMeasure, Tendsto (fun n => rowProfile (p n) (μ n) x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ z, gridLog (p n) (μ n) z ∂squareMeasure) atTop (𝓝 (energy f)) := by
  let : IsProbabilityMeasure unitMeasure := unit_probability
  have hp0 : ∀ᶠ n in atTop, 0 < p n := hp.eventually (eventually_gt_atTop 0)
  apply tendsto_integral_filter_of_dominated_convergence logMajorant
    (Eventually.of_forall fun n => (gridLog_measurable (p n) (μ n)).aestronglyMeasurable)
    (hp0.mono fun n hn => square_ae.mono fun z hz => gridLog_bound hn (hμ n) hz)
    logMajorant_integrable
  have h₁ := (measurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).quasiMeasurePreserving.ae hlim
  have h₂ := (measurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).quasiMeasurePreserving.ae hlim
  filter_upwards [square_ae, h₁, h₂] with z hz hx hy
  by_cases h : z.2 < z.1
  · have hd : 0 < gap f z := by unfold gap; linarith [hf h.le]
    have H := ((hy.sub hx).add ((binPoint_tendsto hp hz.1.1).sub
      (binPoint_tendsto hp hz.2.1))).log hd.ne'
    unfold logGap
    rw [if_pos h]
    apply H.congr'
    filter_upwards [hp0, (binPoint_tendsto hp hz.2.1).eventually_lt (binPoint_tendsto hp hz.1.1) h] with n hn hlt
    unfold binPoint at hlt
    have hlt' := (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn : (0 : ℝ) < p n)).mp hlt
    exact (if_pos (by exact_mod_cast hlt')).symm
  · unfold logGap
    rw [if_neg h]
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    have hb : bin (p n) z.1 ≤ bin (p n) z.2 :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (le_of_not_gt h) (Nat.cast_nonneg _))
    exact (if_neg (not_lt_of_ge hb)).symm

private noncomputable def gridRectangle (p : ℕ) (ij : Fin p × Fin p) : Set (ℝ × ℝ) :=
  grid p ij.1.rev ×ˢ grid p ij.2.rev

private theorem gridLog_integral {p : ℕ} {μ : YoungDiagram} (hp : 0 < p)
    (hμ : fitsSquare p μ) :
    (∫ z, gridLog p μ z ∂squareMeasure) = pairLog p μ / (p : ℝ)^2 := by
  classical
  have hm (ij : Fin p × Fin p) : MeasurableSet (gridRectangle p ij) :=
    measurableSet_Ico.prod measurableSet_Ico
  have hc : (⋃ ij, gridRectangle p ij) = Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨ij, h⟩ := Set.mem_iUnion.mp hz
      exact ⟨((mem_grid_iff hp _ _).mp h.1).1, ((mem_grid_iff hp _ _).mp h.2).1⟩
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show z.1 ∈ ⋃ i, grid p i by rw [grid_cover hp]; exact hz.1)
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (show z.2 ∈ ⋃ i, grid p i by rw [grid_cover hp]; exact hz.2)
      exact Set.mem_iUnion.mpr ⟨(i.rev, j.rev), by simpa [gridRectangle] using And.intro hi hj⟩
  have hd : Pairwise (fun i j => Disjoint (gridRectangle p i) (gridRectangle p j)) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    rw [Set.disjoint_left]
    intro z hz hz'
    have h₁ : i.rev = i'.rev := Fin.ext
      (((mem_grid_iff hp _ _).mp hz.1).2.symm.trans ((mem_grid_iff hp _ _).mp hz'.1).2)
    have h₂ : j.rev = j'.rev := Fin.ext
      (((mem_grid_iff hp _ _).mp hz.2).2.symm.trans ((mem_grid_iff hp _ _).mp hz'.2).2)
    exact h (Prod.ext (by simpa using congrArg Fin.rev h₁) (by simpa using congrArg Fin.rev h₂))
  let C (i j : Fin p) : ℝ := if i < j then
    Real.log (((shiftedRows p μ j : ℝ) - shiftedRows p μ i) / p) else 0
  have hC (ij : Fin p × Fin p) :
      EqOn (gridLog p μ) (fun _ => C ij.1 ij.2) (gridRectangle p ij) := by
    rcases ij with ⟨i, j⟩
    intro z hz
    have hi := ((mem_grid_iff hp i.rev z.1).mp hz.1).2
    have hj := ((mem_grid_iff hp j.rev z.2).mp hz.2).2
    have he : (j.rev : ℕ) < (i.rev : ℕ) ↔ i < j := Fin.rev_lt_rev
    simp only [gridLog, binPoint, rowProfile, bin, hi, hj, he, C]
    split_ifs with h
    · congr 1
      simp only [shiftedRows, Nat.cast_add]
      have hrev : (i.rev.val : ℝ) - (j.rev.val : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
        have hI : i.rev.val + i.val = p - 1 := by simp only [Fin.val_rev]; omega
        have hJ : j.rev.val + j.val = p - 1 := by simp only [Fin.val_rev]; omega
        have ht : i.rev.val + i.val = j.rev.val + j.val := hI.trans hJ.symm
        exact_mod_cast (show (i.rev.val : ℤ) - j.rev.val = (j.val : ℤ) - i.val by omega)
      rw [← sub_div, ← sub_div, ← add_div, hrev]
      congr 1
      ring
    · rfl
  unfold squareMeasure unitMeasure
  rw [Measure.prod_restrict, ← hc]
  rw [integral_iUnion_fintype hm hd]
  · rw [Fintype.sum_prod_type, pairLog, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div, ← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rw [setIntegral_congr_fun (hm (i,j)) (hC (i,j)), setIntegral_const]
    change ((volume : Measure ℝ).prod volume).real (grid p i.rev ×ˢ grid p j.rev) * C i j = _
    rw [measureReal_prod_prod, grid_volume, grid_volume]
    by_cases h : i < j <;> simp [C, h]
    all_goals ring
  · intro ij
    have hmle := Measure.restrict_mono (show gridRectangle p ij ⊆ Ico 0 1 ×ˢ Ico 0 1 from
      hc ▸ Set.subset_iUnion (gridRectangle p) ij) (le_refl ((volume : Measure ℝ).prod volume))
    apply (gridLog_integrable hp hμ).mono_measure
    rwa [squareMeasure, unitMeasure, Measure.prod_restrict]


private theorem cardinal_interpolation {μ ν : YoungDiagram} (h : μ ≤ ν) {n : ℕ}
    (hlo : μ.cells.card ≤ n) (hhi : n ≤ ν.cells.card) :
    ∃ ξ : YoungDiagram, μ ≤ ξ ∧ ξ ≤ ν ∧ ξ.cells.card = n := by
  induction n with
  | zero => exact ⟨μ, le_rfl, h, Nat.eq_zero_of_le_zero hlo⟩
  | succ n ih =>
    by_cases hn : μ.cells.card ≤ n
    · obtain ⟨ξ, hμξ, hξν, hc⟩ := ih hn (Nat.le_of_succ_le hhi)
      have hd : (ν.cells \ ξ.cells).Nonempty := by
        apply Finset.nonempty_of_ne_empty
        intro he
        have hνξ := Finset.sdiff_eq_empty_iff_subset.mp he
        have hh := Finset.card_le_card hνξ
        omega
      obtain ⟨a, ha, hamin⟩ := (ν.cells \ ξ.cells).exists_minimal hd
      have ha' := Finset.mem_sdiff.mp ha
      let ρ : YoungDiagram := {
        cells := insert a ξ.cells
        isLowerSet := by
          intro b c hcb hb
          change b ∈ insert a ξ.cells at hb
          change c ∈ insert a ξ.cells
          rcases Finset.mem_insert.mp hb with rfl | hb
          · by_cases hc : c ∈ ξ.cells
            · exact Finset.mem_insert_of_mem hc
            · have hcn : c ∈ ν.cells := ν.isLowerSet hcb ha'.1
              exact Finset.mem_insert.mpr (Or.inl (le_antisymm hcb
                (hamin (Finset.mem_sdiff.mpr ⟨hcn, hc⟩) hcb)))
          · exact Finset.mem_insert_of_mem (ξ.isLowerSet hcb hb) }
      refine ⟨ρ, hμξ.trans ?_, ?_, ?_⟩
      · exact YoungDiagram.cells_subset_iff.mp (Finset.subset_insert _ _)
      · apply YoungDiagram.cells_subset_iff.mp
        exact Finset.insert_subset_iff.mpr ⟨ha'.1, YoungDiagram.cells_subset_iff.mpr hξν⟩
      · change (insert a ξ.cells).card = n + 1
        rw [Finset.card_insert_of_notMem ha'.2, hc]
    · exact ⟨μ, le_rfl, h, by omega⟩

private theorem match_cardinality {p : ℕ} {μ ν : YoungDiagram}
    (hμ : fitsSquare p μ) (hν : fitsSquare p ν) :
    ∃ ξ : YoungDiagram, fitsSquare p ξ ∧ ξ.cells.card = ν.cells.card ∧ (ξ ≤ μ ∨ μ ≤ ξ) := by
  by_cases h : ν.cells.card ≤ μ.cells.card
  · obtain ⟨ξ, _, hξ, hc⟩ := cardinal_interpolation (bot_le : ⊥ ≤ μ)
      (by simp) h
    exact ⟨ξ, fun _ hx => hμ _ (hξ hx), hc, Or.inl hξ⟩
  · obtain ⟨ξ, h₁, h₂, hc⟩ := cardinal_interpolation (le_sup_left : μ ≤ μ ⊔ ν)
      (by omega) (Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr le_sup_right))
    exact ⟨ξ, fun c hx => (YoungDiagram.mem_sup.mp (h₂ hx)).elim (hμ c) (hν c), hc, Or.inr h₁⟩

private theorem fits_height {p : ℕ} {μ : YoungDiagram} (h : fitsSquare p μ) : HeightLE p μ :=
  fun _ _ hc => (h _ hc).1

private theorem profile_integrable {p : ℕ} {μ : YoungDiagram} (hμ : fitsSquare p μ) :
    Integrable (rowProfile p μ) unitMeasure := by
  let : IsProbabilityMeasure unitMeasure := unit_probability
  exact (integrable_const (1 : ℝ)).mono'
    (profile_antitone p μ).measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (profile_range hμ x).1]
      exact (profile_range hμ x).2)

private theorem profile_order {p : ℕ} {μ ν : YoungDiagram} (h : μ ≤ ν) (x : ℝ) :
    rowProfile p μ x ≤ rowProfile p ν x := by
  unfold rowProfile
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (show μ.rowLen _ ≤ ν.rowLen _ from by
    by_contra! hh
    exact Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (h
      (YoungDiagram.mem_iff_lt_rowLen.mpr hh))))

private theorem profile_comparable_dist {p : ℕ} {μ ν : YoungDiagram} (hp : 0 < p)
    (hμ : fitsSquare p μ) (hν : fitsSquare p ν) (ho : μ ≤ ν ∨ ν ≤ μ) :
    (∫ x, |rowProfile p μ x - rowProfile p ν x| ∂unitMeasure) =
      |(μ.cells.card : ℝ) / (p : ℝ)^2 - (ν.cells.card : ℝ) / (p : ℝ)^2| := by
  have h₁ := profile_integrable hμ
  have h₂ := profile_integrable hν
  rw [← profile_integral hp (fits_height hμ), ← profile_integral hp (fits_height hν),
    ← integral_sub h₁ h₂]
  rcases ho with h | h
  · have hs : ∀ x, rowProfile p μ x - rowProfile p ν x ≤ 0 :=
      fun x => sub_nonpos.mpr (profile_order h x)
    simp_rw [abs_of_nonpos (hs _)]
    rw [integral_neg, abs_of_nonpos (integral_nonpos hs)]
  · have hs : ∀ x, 0 ≤ rowProfile p μ x - rowProfile p ν x :=
      fun x => sub_nonneg.mpr (profile_order h x)
    simp_rw [abs_of_nonneg (hs _)]
    rw [abs_of_nonneg (integral_nonneg hs)]



private noncomputable def area (f : ℝ → ℝ) : ℝ := ∫ x, f x ∂unitMeasure

private noncomputable def dist₁ (f g : ℝ → ℝ) : ℝ :=
  ∫ x, |f x - g x| ∂unitMeasure

private def GoodProfile (f : ℝ → ℝ) : Prop :=
  Antitone f ∧ ∀ x, f x ∈ Icc 0 1

private theorem good_row {p : ℕ} {μ : YoungDiagram} (h : fitsSquare p μ) :
    GoodProfile (rowProfile p μ) := ⟨profile_antitone p μ, profile_range h⟩

private theorem good_integrable {f : ℝ → ℝ} (hf : GoodProfile f) :
    Integrable f unitMeasure := by
  let : IsProbabilityMeasure unitMeasure := unit_probability
  exact (integrable_const (1 : ℝ)).mono' hf.1.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]
      exact (hf.2 x).2)

private theorem dist₁_nonneg (f g : ℝ → ℝ) : 0 ≤ dist₁ f g :=
  integral_nonneg fun _ => abs_nonneg _

private theorem dist₁_symm (f g : ℝ → ℝ) : dist₁ f g = dist₁ g f := by
  unfold dist₁
  exact integral_congr_ae (Eventually.of_forall fun _ => abs_sub_comm _ _)

private theorem dist₁_triangle {f g h : ℝ → ℝ} (hf : GoodProfile f)
    (hg : GoodProfile g) (hh : GoodProfile h) : dist₁ f h ≤ dist₁ f g + dist₁ g h := by
  unfold dist₁
  have hfg := ((good_integrable hf).sub (good_integrable hg)).abs
  have hgh := ((good_integrable hg).sub (good_integrable hh)).abs
  change (∫ x, |(f - h) x| ∂unitMeasure) ≤
    (∫ x, |(f - g) x| ∂unitMeasure) + (∫ x, |(g - h) x| ∂unitMeasure)
  rw [← integral_add hfg hgh]
  exact integral_mono ((good_integrable hf).sub (good_integrable hh)).abs (hfg.add hgh)
    fun x => abs_sub_le (f x) (g x) (h x)

private theorem dist₁_eq_zero {f g : ℝ → ℝ} (hf : GoodProfile f) (hg : GoodProfile g)
    (h : dist₁ f g = 0) : f =ᵐ[unitMeasure] g := by
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => abs_nonneg (f x - g x))
    ((good_integrable hf).sub (good_integrable hg)).abs).mp h
  exact hz.mono fun _ hx => sub_eq_zero.mp (abs_eq_zero.mp hx)

private theorem ae_to_dist₁ {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, GoodProfile (F n)) (hf : GoodProfile f)
    (h : ∀ᵐ x ∂unitMeasure, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => dist₁ (F n) f) atTop (𝓝 0) := by
  have hu : unitMeasure = volume.restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [hu] at h
  simpa only [dist₁, ← interval_to_unit] using
    profile_ae_to_L1 F f (fun n => (hF n).1) hf.1 (fun n => (hF n).2) hf.2 h

private theorem ae_to_area {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, GoodProfile (F n))
    (h : ∀ᵐ x ∂unitMeasure, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => area (F n)) atTop (𝓝 (area f)) := by
  let : IsProbabilityMeasure unitMeasure := unit_probability
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hF n).1.measurable.aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hF n).2 x).1]
      exact ((hF n).2 x).2) h

private noncomputable def roundedRows (p : ℕ) (f : ℝ → ℝ) (i : Fin p) : ℕ :=
  bin p (f ((i.val : ℝ) / p))

private theorem roundedRows_anti (p : ℕ) {f : ℝ → ℝ} (hf : GoodProfile f) :
    Antitone (roundedRows p f) := by
  intro i j h
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact hf.1 (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))

private noncomputable def rounded (p : ℕ) {f : ℝ → ℝ} (hf : GoodProfile f) : YoungDiagram :=
  diagramOfRows (roundedRows p f) (roundedRows_anti p hf)

private theorem rounded_fits (p : ℕ) {f : ℝ → ℝ} (hf : GoodProfile f) :
    fitsSquare p (rounded p hf) := by
  rintro ⟨i, j⟩ h
  obtain ⟨hi, hj⟩ := mem_diagramOfRows.mp h
  refine ⟨hi, hj.trans_le ?_⟩
  have hh : (p : ℝ) * f ((i : ℝ) / p) ≤ (p : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (hf.2 ((i : ℝ) / p)).2 (Nat.cast_nonneg p)
  exact Nat.floor_le_of_le (by simpa only [mul_one] using hh)

private theorem rounded_tendsto {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {f : ℝ → ℝ} (hf : GoodProfile f) :
    ∀ᵐ x ∂unitMeasure, Tendsto (fun n => rowProfile (p n) (rounded (p n) hf) x) atTop (𝓝 (f x)) := by
  have hC : ∀ᵐ x ∂unitMeasure, ContinuousAt f x := by
    have hc : ∀ᵐ x ∂(volume : Measure ℝ), ContinuousAt f x := by
      simpa only [Set.mem_ofPred_eq, not_not] using hf.1.countable_not_continuousAt.ae_notMem volume
    exact ae_restrict_of_ae hc
  have hp0 : ∀ᶠ n in atTop, 0 < p n := hp.eventually (eventually_gt_atTop 0)
  have heps : Tendsto (fun n => (1 : ℝ) / p n) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using ((tendsto_inv_atTop_zero :
      Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0)).comp (tendsto_natCast_atTop_atTop.comp hp))
  filter_upwards [unit_ae, hC] with x hx hcx
  have hu : Tendsto (fun n => f (binPoint (p n) x)) atTop (𝓝 (f x)) :=
    hcx.tendsto.comp (binPoint_tendsto hp hx.1)
  have hlow : Tendsto (fun n => f (binPoint (p n) x) - 1 / (p n : ℝ)) atTop (𝓝 (f x)) := by
    simpa using hu.sub heps
  have hrow : ∀ᶠ n in atTop, rowProfile (p n) (rounded (p n) hf) x =
      binPoint (p n) (f (binPoint (p n) x)) := by
    filter_upwards [hp0] with n hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, grid (p n) i by rw [grid_cover hn]; exact hx)
    have hi' := ((mem_grid_iff hn i x).mp hi).2
    unfold rowProfile rounded
    rw [hi', show (diagramOfRows (roundedRows (p n) f) (roundedRows_anti (p n) hf)).rowLen i.val =
      roundedRows (p n) f i from rowLen_diagramOfRows i]
    unfold roundedRows binPoint
    rw [show bin (p n) x = i.val from hi']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hu
  · filter_upwards [hp0, hrow] with n hn he
    rw [he]
    linarith [(binPoint_bounds hn (hf.2 (binPoint (p n) x)).1).2]
  · filter_upwards [hp0, hrow] with n hn he
    rw [he]
    exact (binPoint_bounds hn (hf.2 (binPoint (p n) x)).1).1

private theorem match_profiles {p : ℕ → ℕ} {μ : ℕ → YoungDiagram} {f : ℝ → ℝ}
    (hp : Tendsto p atTop atTop) (hp0 : ∀ n, 0 < p n) (hμ : ∀ n, fitsSquare (p n) (μ n))
    (hf : GoodProfile f)
    (ha : Tendsto (fun n => ((μ n).cells.card : ℝ) / (p n : ℝ)^2) atTop (𝓝 (area f))) :
    ∃ ν : ℕ → YoungDiagram, (∀ n, fitsSquare (p n) (ν n)) ∧
      (∀ n, (ν n).cells.card = (μ n).cells.card) ∧
      Tendsto (fun n => dist₁ (rowProfile (p n) (ν n)) f) atTop (𝓝 0) := by
  classical
  let R (n : ℕ) := rounded (p n) hf
  have hR : ∀ n, fitsSquare (p n) (R n) := fun n => rounded_fits (p n) hf
  choose ν hν hc ho using fun n => match_cardinality (hR n) (hμ n)
  refine ⟨ν, hν, hc, ?_⟩
  let P (n : ℕ) := rowProfile (p n) (R n)
  have hPlim := rounded_tendsto hp hf
  have hPA := ae_to_area (fun n => good_row (hR n)) hPlim
  have hPD := ae_to_dist₁ (fun n => good_row (hR n)) hf hPlim
  have hPN : Tendsto (fun n => dist₁ (rowProfile (p n) (ν n)) (P n)) atTop (𝓝 0) := by
    have hh := (ha.sub hPA).abs
    simp only [sub_self, abs_zero] at hh
    apply hh.congr'
    filter_upwards with n
    change |((μ n).cells.card : ℝ) / (p n : ℝ)^2 - area (P n)| =
      dist₁ (rowProfile (p n) (ν n)) (P n)
    unfold area P
    rw [profile_integral (hp0 n) (fits_height (hR n)), ← hc n]
    exact (profile_comparable_dist (hp0 n) (hν n) (hR n) (ho n)).symm
  have hsum : Tendsto (fun n => dist₁ (rowProfile (p n) (ν n)) (P n) + dist₁ (P n) f)
      atTop (𝓝 0) := by simpa using hPN.add hPD
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => dist₁_nonneg _ _) (fun n => dist₁_triangle (good_row (hν n)) (good_row (hR n)) hf)

private theorem energy_unique {f g : ℝ → ℝ} (hf : GoodProfile f) (hg : GoodProfile g)
    (ha : area f = area g) (hE : energy f = energy g)
    (hM : ∀ h : ℝ → ℝ, GoodProfile h → area h = area f → energy h ≤ energy f) :
    f =ᵐ[unitMeasure] g := by
  let : IsProbabilityMeasure unitMeasure := unit_probability
  let m (x : ℝ) := (f x + g x) / 2
  have hm : GoodProfile m := ⟨fun x y h => by dsimp [m]; linarith [hf.1 h, hg.1 h],
    fun x => ⟨by dsimp [m]; linarith [(hf.2 x).1, (hg.2 x).1],
      by dsimp [m]; linarith [(hf.2 x).2, (hg.2 x).2]⟩⟩
  have hma : area m = area f := by
    unfold area m
    simp only [div_eq_mul_inv]
    rw [integral_mul_const, integral_add (good_integrable hf) (good_integrable hg)]
    change (area f + area g) * (2 : ℝ)⁻¹ = area f
    rw [← ha]
    ring
  let D (z : ℝ × ℝ) := logGap m z - (logGap f z + logGap g z) / 2
  have hi := (logGap_integrable hm.1 hm.2).sub
    (((logGap_integrable hf.1 hf.2).add (logGap_integrable hg.1 hg.2)).div_const 2)
  have hconc (z : ℝ × ℝ) (h : z.2 < z.1) :
      0 ≤ D z ∧ (gap f z ≠ gap g z → 0 < D z) := by
    have hfp : gap f z ∈ Ioi 0 := by rw [Set.mem_Ioi]; unfold gap; linarith [hf.1 h.le]
    have hgp : gap g z ∈ Ioi 0 := by rw [Set.mem_Ioi]; unfold gap; linarith [hg.1 h.le]
    have hmid : gap m z = (1/2 : ℝ) • gap f z + (1/2 : ℝ) • gap g z := by
      unfold gap m
      simp only [smul_eq_mul]
      ring
    have hle := strictConcaveOn_log_Ioi.concaveOn.2 hfp hgp
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) + 1/2 = 1)
    refine ⟨?_, fun hne => ?_⟩
    · simp [D, logGap, h, hmid]
      simp only [smul_eq_mul] at hle ⊢
      linarith
    · have hlt := strictConcaveOn_log_Ioi.2 hfp hgp hne
        (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/2)
        (by norm_num : (1/2 : ℝ) + 1/2 = 1)
      simp [D, logGap, h, hmid]
      simp only [smul_eq_mul] at hlt ⊢
      linarith
  have hn (z : ℝ × ℝ) : 0 ≤ D z := by
    by_cases h : z.2 < z.1
    · exact (hconc z h).1
    · simp [D, logGap, h]
  have hD : (∫ z, D z ∂squareMeasure) = 0 := by
    apply le_antisymm _ (integral_nonneg hn)
    have hInt := integral_sub (logGap_integrable hm.1 hm.2)
      (((logGap_integrable hf.1 hf.2).add (logGap_integrable hg.1 hg.2)).div_const 2)
    change (∫ z, D z ∂squareMeasure) = _ at hInt
    rw [hInt, integral_div]
    have hAdd := integral_add (logGap_integrable hf.1 hf.2) (logGap_integrable hg.1 hg.2)
    change (∫ z, (logGap f + logGap g) z ∂squareMeasure) = _ at hAdd
    rw [hAdd]
    change energy m - (energy f + energy g) / 2 ≤ 0
    linarith [hM m hm hma]
  have hZ : D =ᵐ[squareMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn) hi).mp hD
  have hswap := (Measure.measurePreserving_swap (μ := unitMeasure) (ν := unitMeasure)).quasiMeasurePreserving.ae
    (p := fun z => D z = 0) hZ
  have hpairs : ∀ᵐ z ∂squareMeasure, f z.1 - g z.1 = f z.2 - g z.2 := by
    filter_upwards [hZ, hswap] with z h₁ h₂
    rcases lt_trichotomy z.2 z.1 with h | h | h
    · have he : gap f z = gap g z := by
        by_contra hn
        exact (ne_of_gt ((hconc z h).2 hn)) h₁
      unfold gap at he
      linarith
    · simp [h]
    · have he : gap f z.swap = gap g z.swap := by
        by_contra hn
        exact (ne_of_gt ((hconc z.swap h).2 hn)) h₂
      unfold gap at he
      simp only [Prod.fst_swap, Prod.snd_swap] at he
      linarith
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod hpairs).exists
  have hconst : (fun y => f y - g y) =ᵐ[unitMeasure] fun _ => f x - g x :=
    hx.mono fun _ hy => hy.symm
  have hz := integral_congr_ae hconst
  rw [integral_sub (good_integrable hf) (good_integrable hg), integral_const, probReal_univ, one_smul] at hz
  have hh : f x - g x = 0 := by exact hz.symm.trans (sub_eq_zero.mpr ha)
  exact hconst.mono fun _ hy => sub_eq_zero.mp (hy.trans hh)

private theorem energy_congr {f g : ℝ → ℝ} (h : f =ᵐ[unitMeasure] g) : energy f = energy g := by
  let : IsProbabilityMeasure unitMeasure := unit_probability
  have h₁ := (measurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).quasiMeasurePreserving.ae_eq h
  have h₂ := (measurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).quasiMeasurePreserving.ae_eq h
  apply integral_congr_ae
  filter_upwards [h₁, h₂] with z h₁z h₂z
  change f z.1 = g z.1 at h₁z
  change f z.2 = g z.2 at h₂z
  simp [logGap, gap, h₁z, h₂z]

private theorem subseq_profiles (F : ℕ → ℝ → ℝ) (hF : ∀ n, GoodProfile (F n)) :
    ∃ (f : ℝ → ℝ) (φ : ℕ → ℕ), GoodProfile f ∧ StrictMono φ ∧
      ∀ᵐ x ∂unitMeasure, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  obtain ⟨f, φ, hf, hb, hφ, h⟩ := helly_ae F (fun n => (hF n).1) (fun n => (hF n).2)
  exact ⟨f, φ, ⟨hf, hb⟩, hφ, ae_restrict_of_ae h⟩

private theorem cluster_optimal {p : ℕ → ℕ} {μ : ℕ → YoungDiagram} {f : ℝ → ℝ}
    (hp : Tendsto p atTop atTop) (hp0 : ∀ n, 0 < p n)
    (hμ : ∀ n, maximizes (p n) (μ n)) (hf : GoodProfile f)
    (hlim : ∀ᵐ x ∂unitMeasure, Tendsto (fun n => rowProfile (p n) (μ n) x) atTop (𝓝 (f x)))
    (g : ℝ → ℝ) (hg : GoodProfile g) (ha : area g = area f) :
    energy g ≤ energy f := by
  have harea := ae_to_area (fun n => good_row (hμ n).1) hlim
  have hA : Tendsto (fun n => ((μ n).cells.card : ℝ) / (p n : ℝ)^2)
      atTop (𝓝 (area g)) := by
    rw [ha]
    exact harea.congr' (Eventually.of_forall fun n => profile_integral (hp0 n) (fits_height (hμ n).1))
  obtain ⟨ν, hν, hc, hdist⟩ := match_profiles hp hp0 (fun n => (hμ n).1) hg hA
  obtain ⟨g', ψ, hg', hψ, hG⟩ := subseq_profiles (fun n => rowProfile (p n) (ν n))
    (fun n => good_row (hν n))
  have hg'lim := ae_to_dist₁ (fun n => good_row (hν (ψ n))) hg' hG
  have hgg : dist₁ g' g = 0 := by
    have H := hg'lim.add (hdist.comp hψ.tendsto_atTop)
    have H' : Tendsto (fun n => dist₁ (rowProfile (p (ψ n)) (ν (ψ n))) g' +
        dist₁ (rowProfile (p (ψ n)) (ν (ψ n))) g) atTop (𝓝 0) := by
      simpa only [add_zero, Function.comp_def] using H
    apply le_antisymm _ (dist₁_nonneg _ _)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds H'
    intro n
    rw [dist₁_symm (rowProfile (p (ψ n)) (ν (ψ n))) g']
    exact dist₁_triangle hg' (good_row (hν (ψ n))) hg
  rw [← energy_congr (dist₁_eq_zero hg' hg hgg)]
  have hνE := gridLog_tendsto_energy (p := p ∘ ψ) (μ := ν ∘ ψ)
    (hp.comp hψ.tendsto_atTop) (fun n => hν (ψ n)) hg'.1 hG
  have hμE := (gridLog_tendsto_energy hp (fun n => (hμ n).1) hf.1 hlim).comp hψ.tendsto_atTop
  apply le_of_tendsto_of_tendsto' hνE hμE
  intro n
  let k := ψ n
  change (∫ z, gridLog (p k) (ν k) z ∂squareMeasure) ≤
    ∫ z, gridLog (p k) (μ k) z ∂squareMeasure
  rw [gridLog_integral (hp0 k) (hν k), gridLog_integral (hp0 k) (hμ k).1]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [pairLog_eq (hp0 k) (fits_height (hν k)), pairLog_eq (hp0 k) (fits_height (hμ k).1)]
  have hle := (hμ k).2 (ν k) (hν k) (hc k)
  have hc' : (0 : ℝ) < tableauCount (p k) (ν k) :=
    Nat.cast_pos.mpr (tableauCount_pos (fits_height (hν k)))
  have hle' : (tableauCount (p k) (ν k) : ℝ) ≤ tableauCount (p k) (μ k) := by
    exact_mod_cast hle
  linarith [Real.log_le_log hc' hle']

private theorem cluster_area {p : ℕ → ℕ} {μ : ℕ → YoungDiagram} {f : ℝ → ℝ} {α : ℝ}
    (hp0 : ∀ n, 0 < p n) (hμ : ∀ n, fitsSquare (p n) (μ n))
    (hα : Tendsto (fun n => ((μ n).cells.card : ℝ) / (p n : ℝ)^2) atTop (𝓝 α))
    (hlim : ∀ᵐ x ∂unitMeasure, Tendsto (fun n => rowProfile (p n) (μ n) x) atTop (𝓝 (f x))) :
    area f = α :=
  tendsto_nhds_unique
    ((ae_to_area (fun n => good_row (hμ n)) hlim).congr'
      (Eventually.of_forall fun n => profile_integral (hp0 n) (fits_height (hμ n)))) hα

private def GoodSequence (α : ℝ) (μ : ℕ → YoungDiagram) : Prop :=
  (∀ p : ℕ, 0 < p → maximizes p (μ p)) ∧
    Tendsto (fun p : ℕ => ((μ p).cells.card : ℝ) / (p : ℝ)^2) atTop (𝓝 α)

private theorem limiting_profile (α : ℝ) :
    ∃ f : ℝ → ℝ, GoodProfile f ∧
      ∀ μ, GoodSequence α μ → Tendsto (fun p => dist₁ (rowProfile p (μ p)) f) atTop (𝓝 0) := by
  classical
  by_cases h : ∃ μ, GoodSequence α μ
  · obtain ⟨ν, hν⟩ := h
    let P (n : ℕ) := n + 1
    have hP0 (n : ℕ) : 0 < P n := Nat.succ_pos _
    have hP : Tendsto P atTop atTop := tendsto_add_atTop_nat 1
    obtain ⟨f, φ, hf, hφ, hfl⟩ := subseq_profiles (fun n => rowProfile (P n) (ν (P n)))
      (fun n => good_row (hν.1 _ (hP0 n)).1)
    let r := P ∘ φ
    have hr := hP.comp hφ.tendsto_atTop
    have hr0 (n : ℕ) : 0 < r n := hP0 (φ n)
    have hfn : area f = α := cluster_area (p := r) (μ := ν ∘ r) hr0
      (fun n => (hν.1 _ (hr0 n)).1) (hν.2.comp hr) hfl
    have hfopt := cluster_optimal (p := r) (μ := ν ∘ r) hr hr0
      (fun n => hν.1 _ (hr0 n)) hf hfl
    refine ⟨f, hf, ?_⟩
    intro μ hμ
    by_contra ht
    obtain ⟨s, hs, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp ht
    obtain ⟨q, hq, hqbad⟩ := exists_seq_forall_of_frequently
      (hbad.and_eventually (eventually_gt_atTop (0 : ℕ)))
    obtain ⟨g, ψ, hg, hψ, hgl⟩ := subseq_profiles (fun n => rowProfile (q n) (μ (q n)))
      (fun n => good_row (hμ.1 _ (hqbad n).2).1)
    let t := q ∘ ψ
    have htend := hq.comp hψ.tendsto_atTop
    have ht0 (n : ℕ) : 0 < t n := (hqbad (ψ n)).2
    have hgn : area g = α := cluster_area (p := t) (μ := μ ∘ t) ht0
      (fun n => (hμ.1 _ (ht0 n)).1) (hμ.2.comp htend) hgl
    have hgopt := cluster_optimal (p := t) (μ := μ ∘ t) htend ht0
      (fun n => hμ.1 _ (ht0 n)) hg hgl
    have ha := hfn.trans hgn.symm
    have he := le_antisymm (hgopt f hf ha) (hfopt g hg ha.symm)
    have hfg := energy_unique hf hg ha he hfopt
    have hgf : ∀ᵐ x ∂unitMeasure, Tendsto (fun n => rowProfile (t n) (μ (t n)) x) atTop (𝓝 (f x)) := by
      filter_upwards [hgl, hfg] with x hx hxe
      exact hxe.symm ▸ hx
    have hd := ae_to_dist₁ (fun n => good_row (hμ.1 _ (ht0 n)).1) hf hgf
    obtain ⟨n, hn⟩ := (hd.eventually_mem hs).exists
    exact (hqbad (ψ n)).1 hn
  · refine ⟨fun _ => 0, ⟨antitone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    exact fun μ hμ => (h ⟨μ, hμ⟩).elim

end OMA.S_mo_198984

open OMA.S_mo_198984 in
theorem OMA.solution : type_of% @OMA.S_mo_198984.main := by
  intro α _ _
  obtain ⟨f, hf, h⟩ := limiting_profile α
  refine ⟨f, hf.1.antitoneOn _, fun x _ => hf.2 x, ?_⟩
  intro μ hμ hα
  simpa only [interval_to_unit, dist₁] using h μ ⟨hμ, hα⟩
