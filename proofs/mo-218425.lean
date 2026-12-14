import OMAStatements.S_mo_218425

theorem OMA.solution : type_of% @OMA.S_mo_218425.main := by
  intro m
  dsimp only
  let T : Matrix (Fin m) (Fin m) ℝ := fun i j => if i ≤ j then (1 : ℝ) else 0
  let inv : (Fin m → ℝ) → (Fin m → ℝ) :=
    fun σ i => if h : (i : ℕ) + 1 < m then σ i - σ ⟨(i : ℕ) + 1, h⟩ else σ i
  have hmulVec : ∀ (x : Fin m → ℝ) (i : Fin m),
      T.mulVec x i = ∑ j ∈ Finset.Ici i, x j := by
    intro x i
    rw [Matrix.mulVec, dotProduct]
    simp only [T, ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp [Finset.mem_Ici]
  have hIci_step : ∀ (i : Fin m) (h : (i : ℕ) + 1 < m),
      Finset.Ici i = insert i (Finset.Ici (⟨(i : ℕ) + 1, h⟩ : Fin m)) := by
    intro i h
    ext j
    simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  have hnot_mem : ∀ (i : Fin m) (h : (i : ℕ) + 1 < m),
      i ∉ Finset.Ici (⟨(i : ℕ) + 1, h⟩ : Fin m) := by
    intro i h
    simp only [Finset.mem_Ici, Fin.le_def]
    omega
  have hIci_last : ∀ (i : Fin m), ¬ ((i : ℕ) + 1 < m) → Finset.Ici i = {i} := by
    intro i h
    ext j
    simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hdet : T.det = 1 := by
    have hupper : T.IsUpperTriangular := by
      intro i j hij
      dsimp [T] at hij ⊢
      rw [if_neg (not_le_of_gt hij)]
    rw [Matrix.det_of_isUpperTriangular hupper]
    simp [T]
  have hleft : ∀ x : Fin m → ℝ, inv (T.mulVec x) = x := by
    intro x
    funext i
    dsimp only [inv]
    split_ifs with h
    · rw [hmulVec x i, hmulVec x ⟨(i : ℕ) + 1, h⟩, hIci_step i h,
        Finset.sum_insert (hnot_mem i h)]
      ring
    · rw [hmulVec x i, hIci_last i h, Finset.sum_singleton]
  have hright : ∀ σ : Fin m → ℝ, T.mulVec (inv σ) = σ := by
    intro σ
    have haux : ∀ k : ℕ, ∀ i : Fin m, m - 1 - (i : ℕ) = k → T.mulVec (inv σ) i = σ i := by
      intro k
      induction k with
      | zero =>
        intro i hk
        have hnot : ¬ ((i : ℕ) + 1 < m) := by
          have hi := i.isLt
          omega
        rw [hmulVec (inv σ) i, hIci_last i hnot, Finset.sum_singleton]
        dsimp only [inv]
        rw [dif_neg hnot]
      | succ k ih =>
        intro i hk
        have hlt : (i : ℕ) + 1 < m := by
          have hi := i.isLt
          omega
        let i' : Fin m := ⟨(i : ℕ) + 1, hlt⟩
        have hk' : m - 1 - (i' : ℕ) = k := by
          dsimp only [i']
          omega
        rw [hmulVec (inv σ) i, hIci_step i hlt, Finset.sum_insert (hnot_mem i hlt)]
        have hrec : ∑ j ∈ Finset.Ici i', inv σ j = σ i' := by
          rw [← hmulVec (inv σ) i']
          exact ih i' hk'
        rw [hrec]
        dsimp only [inv]
        rw [dif_pos hlt]
        ring
    funext i
    exact haux (m - 1 - (i : ℕ)) i rfl
  have hbij : ∀ x : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ x i) ↔
        ((∀ i : Fin m, 0 ≤ T.mulVec x i) ∧ Antitone (T.mulVec x)) := by
    intro x
    constructor
    · intro hx
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · rw [hmulVec x i]
        exact Finset.sum_nonneg fun k _ => hx k
      · rw [hmulVec x i, hmulVec x j]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hx k)
        intro k hk
        simp only [Finset.mem_Ici] at hk ⊢
        exact le_trans hij hk
    · rintro ⟨hnonneg, hanti⟩ i
      have hx : x i = inv (T.mulVec x) i := (congrFun (hleft x) i).symm
      rw [hx]
      dsimp only [inv]
      split_ifs with h
      · have hle : i ≤ (⟨(i : ℕ) + 1, h⟩ : Fin m) := by
          simp [Fin.le_def]
        exact sub_nonneg.mpr (hanti hle)
      · exact hnonneg i
  have hdiff : ∀ (x : Fin m → ℝ) (i j : Fin m), i ≤ j →
      T.mulVec x i - T.mulVec x j = ∑ k ∈ Finset.Ico i j, x k := by
    intro x i j hij
    rw [hmulVec x i, hmulVec x j]
    have hunion : Finset.Ici i = Finset.Ico i j ∪ Finset.Ici j := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_union, Finset.mem_Ico]
      constructor
      · intro hik
        by_cases hkj : k < j
        · exact Or.inl ⟨hik, hkj⟩
        · exact Or.inr (le_of_not_gt hkj)
      · rintro (⟨hik, _⟩ | hjk)
        · exact hik
        · exact le_trans hij hjk
    have hdisj : Disjoint (Finset.Ico i j) (Finset.Ici j) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Ico, Finset.mem_Ici] at hk1 hk2
      exact not_lt_of_ge hk2 hk1.2
    rw [hunion, Finset.sum_union hdisj]
    ring
  exact ⟨hdet, hleft, hright, hbij, hdiff⟩
