import OMAReductions.R_arxiv_2503_01665_R1

-- Credit: @longvvy

open scoped BigOperators

private lemma edgeDet {V : Type*} [LinearOrder V] (D : V → V → ℝ)
    (hdiag : ∀ u, D u u = 0) (hsym : ∀ u v, D v u = D u v)
    (edge : Finset V) (he : edge.card = 2) :
    Matrix.det (fun
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some u, some v => D u.val v.val : Matrix (Option ↥edge) (Option ↥edge) ℝ) =
      2 * ∑ u ∈ edge, ∑ v ∈ edge, if u < v then D u v else 0 := by
  obtain ⟨a, b, hab, hs⟩ : ∃ a b : V, a < b ∧ edge = {a, b} := by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, rfl⟩
    · exact ⟨v, u, h, Finset.pair_comm u v⟩
  subst edge
  let ai : ↥({a, b} : Finset V) := ⟨a, by simp⟩
  let bi : ↥({a, b} : Finset V) := ⟨b, by simp⟩
  let idx : Fin 3 → Option ↥({a, b} : Finset V) := ![none, some ai, some bi]
  have hidx : Function.Bijective idx := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [idx, ai, bi, hab.ne, hab.ne'] at hij ⊢
    · intro x
      rcases x with _ | ⟨x, hx⟩
      · exact ⟨0, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
  let e := Equiv.ofBijective idx hidx
  let M : Matrix (Option ↥({a, b} : Finset V)) (Option ↥({a, b} : Finset V)) ℝ :=
    fun i j => match i, j with
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some x, some y => D x.val y.val
  have hr : M.submatrix e e = !![0, 1, 1; 1, 0, D a b; 1, D a b, 0] := by
    ext i j
    change M (idx i) (idx j) = _
    fin_cases i <;> fin_cases j <;> simp [idx, M, ai, bi, hdiag, hsym a b]
  calc
    _ = M.det := by
      congr 1
      ext i j
      cases i <;> cases j <;> rfl
    _ = _ := by
      rw [← Matrix.det_submatrix_equiv_self e M, hr, Matrix.det_fin_three]
      simp [Finset.sum_insert, hab.ne, hab, not_lt_of_ge hab.le]
      ring

theorem OMA.solution : OMA.R_arxiv_2503_01665_R1.H2 := by
  intro d n _ _ X _ _ _ _
  let D (p : Fin n → Fin d → ℝ) (u v : Fin n) : ℝ :=
    ∑ j : Fin d, (p u j - p v j) ^ 2
  let E (p : Fin n → Fin d → ℝ) (edge : Finset (Fin n)) : ℝ :=
    ∑ u ∈ edge, ∑ v ∈ edge, if u < v then D p u v else 0
  let C (p : Fin n → Fin d → ℝ) (edge : Finset (Fin n)) : ℝ :=
    Matrix.det (fun
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some u, some v => D p u.val v.val : Matrix (Option ↥edge) (Option ↥edge) ℝ)
  let J (A : Finset (Finset (Fin n))) (F : (Fin n → Fin d → ℝ) → Finset (Fin n) → ℝ)
      (p : Fin n → Fin d → ℝ) : Matrix ↥A (Fin n × Fin d) ℝ :=
    fun row col => fderiv ℝ (fun q => F q row.val) p (Pi.single col.1 (Pi.single col.2 1))
  let R (A : Finset (Finset (Fin n))) (F : (Fin n → Fin d → ℝ) → Finset (Fin n) → ℝ) :=
    sSup (Set.range fun p => (J A F p).rank)
  let edges := X.filter fun e => e.card = 2
  let sizes := {m | ∃ A : Finset (Finset (Fin n)), A ⊆ edges ∧ A.card = m ∧ R A E = m ∧
    ∃ assign : ↥A → ↥edges, Function.Injective assign ∧ ∀ e : ↥A, e.val ⊆ (assign e).val}
  change sSup sizes ≤ R edges C
  have hC (row : ↥edges) : (fun p => C p row.val) = fun p => 2 * E p row.val := by
    funext p
    unfold C E
    convert edgeDet (D p) (by intro u; simp [D])
      (by intro u v; simp only [D]; congr 1; ext j; ring)
      row.val (Finset.mem_filter.mp row.property).2 using 2
    congr 1
    ext i j
    cases i <;> cases j <;> rfl
  have hJ (p : Fin n → Fin d → ℝ) : J edges C p = (2 : ℝ) • J edges E p := by
    ext row col
    change fderiv ℝ (fun q => C q row.val) p _ = _
    rw [hC]
    have hdiff : DifferentiableAt ℝ (fun q => E q row.val) p := by
      have heq : (fun q => E q row.val) = (fun q =>
          ∑ u ∈ row.val, ∑ v ∈ row.val, (if u < v then (1 : ℝ) else 0) * D q u v) := by
        funext q
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        by_cases huv : u < v <;> simp [huv]
      rw [heq]
      dsimp only [D]
      fun_prop
    rw [fderiv_const_mul hdiff]
    rfl
  rcases Set.eq_empty_or_nonempty sizes with he | hne
  · simp [he]
  refine csSup_le hne ?_
  rintro m ⟨chosen, hsub, -, hrank, -⟩
  rw [← hrank]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨p, rfl⟩
  let incl : ↥chosen → ↥edges := fun e => ⟨e.val, hsub e.property⟩
  have hsubrank : (J chosen E p).rank ≤ (J edges E p).rank :=
    Matrix.rank_submatrix_le (J edges E p) incl id
  have hsame : (J edges C p).rank = (J edges E p).rank := by
    rw [hJ, Matrix.rank_smul_of_mem_nonZeroDivisors _ (by simp)]
  refine hsubrank.trans (hsame.symm.le.trans ?_)
  have hbdd : BddAbove (Set.range fun q => (J edges C q).rank) := by
    refine ⟨Fintype.card ↥edges, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact Matrix.rank_le_card_height _
  exact le_csSup hbdd (Set.mem_range_self p)
