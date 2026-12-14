import OMAReductions.R_arxiv_2503_01665_R1

/-!
Proof of H1 for arXiv:2503.01665 (R1): Universal Rado-Hall upper bound for generic k-volume rigidity.
Credit: @bigdegenenergy
-/

open scoped BigOperators

namespace OMA.R_arxiv_2503_01665_R1_H1

private lemma exists_invertible_submatrix_of_rank_eq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {r : ℕ} (hr : A.rank = r) :
    ∃ (rowMap : Fin r → m) (colMap : Fin r → n),
      Function.Injective rowMap ∧ Function.Injective colMap ∧
      (A.submatrix rowMap colMap).det ≠ 0 := by
  have hrow_rk : Module.finrank ℝ (Submodule.span ℝ (Set.range A.row)) = r := by
    rw [← Matrix.rank_eq_finrank_span_row A, hr]
  obtain ⟨f, hf_mem, _, hf_li⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq (K := ℝ) (s := Set.range A.row)
  have hf_mem' : ∀ i : Fin r, ∃ a : m, A.row a = f (Fin.cast hrow_rk.symm i) := by
    intro i
    simpa [Set.mem_range] using hf_mem (Fin.cast hrow_rk.symm i)
  choose rowMap hrowMap using hf_mem'
  have hrow_li : LinearIndependent ℝ (A.row ∘ rowMap) := by
    have hcomp : A.row ∘ rowMap = f ∘ Fin.cast hrow_rk.symm := by
      ext i j
      exact congrFun (hrowMap i) j
    rw [hcomp]
    exact hf_li.comp (Fin.cast hrow_rk.symm) (Fin.cast_injective _)
  have hrow_inj : Function.Injective rowMap := by
    intro i j hij
    apply hrow_li.injective
    simp [Function.comp, hij]
  let A₁ : Matrix (Fin r) n ℝ := A.submatrix rowMap id
  have hA₁_row : A₁.row = A.row ∘ rowMap := by
    ext i j
    rfl
  have hA₁_li : LinearIndependent ℝ A₁.row := by
    rw [hA₁_row]
    exact hrow_li
  have hA₁_rk : A₁.rank = r := by
    rw [hA₁_li.rank_matrix, Fintype.card_fin]
  have hcol_rk : Module.finrank ℝ (Submodule.span ℝ (Set.range A₁.col)) = r := by
    rw [← Matrix.rank_eq_finrank_span_cols A₁, hA₁_rk]
  obtain ⟨g, hg_mem, _, hg_li⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq (K := ℝ) (s := Set.range A₁.col)
  have hg_mem' : ∀ j : Fin r, ∃ b : n, A₁.col b = g (Fin.cast hcol_rk.symm j) := by
    intro j
    simpa [Set.mem_range] using hg_mem (Fin.cast hcol_rk.symm j)
  choose colMap hcolMap using hg_mem'
  have hcol_li : LinearIndependent ℝ (A₁.col ∘ colMap) := by
    have hcomp : A₁.col ∘ colMap = g ∘ Fin.cast hcol_rk.symm := by
      ext j i
      exact congrFun (hcolMap j) i
    rw [hcomp]
    exact hg_li.comp (Fin.cast hcol_rk.symm) (Fin.cast_injective _)
  have hcol_inj : Function.Injective colMap := by
    intro i j hij
    apply hcol_li.injective
    simp [Function.comp, hij]
  let B : Matrix (Fin r) (Fin r) ℝ := A.submatrix rowMap colMap
  have hB_col : B.col = A₁.col ∘ colMap := by
    ext j i
    rfl
  have hB_li : LinearIndependent ℝ B.col := by
    rw [hB_col]
    exact hcol_li
  have hB_det : B.det ≠ 0 := by
    rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
    exact hB_li
  exact ⟨rowMap, colMap, hrow_inj, hcol_inj, hB_det⟩

private lemma exists_inj_edge_of_det_mul_ne_zero
    {r : ℕ} {e : Type*} [Fintype e] [DecidableEq e]
    (A₁ : Matrix (Fin r) e ℝ) (B₁ : Matrix e (Fin r) ℝ)
    (hdet : (A₁ * B₁).det ≠ 0) :
    ∃ f : Fin r → e,
      Function.Injective f ∧
      (∀ i : Fin r, A₁ i (f i) ≠ 0) ∧
      (B₁.submatrix f id).det ≠ 0 := by
  have hexp : (A₁ * B₁).det =
      ∑ f : Fin r → e, (∏ i : Fin r, A₁ i (f i)) * (B₁.submatrix f id).det := by
    rw [← Matrix.det_transpose (A₁ * B₁), Matrix.det_apply']
    have h1 : ∀ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin r, (A₁ * B₁).transpose (σ i) i =
        ∑ f : Fin r → e, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∏ i : Fin r, A₁ i (f i)) * (∏ i : Fin r, B₁ (f i) (σ i)) := by
      intro σ
      have hmul : ∏ i : Fin r, (A₁ * B₁).transpose (σ i) i =
          ∑ f : Fin r → e, (∏ i : Fin r, A₁ i (f i)) * (∏ i : Fin r, B₁ (f i) (σ i)) := by
        calc
          ∏ i : Fin r, (A₁ * B₁).transpose (σ i) i
              = ∏ i : Fin r, ∑ x : e, A₁ i x * B₁ x (σ i) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                simp [Matrix.transpose_apply, Matrix.mul_apply]
          _ = ∑ f : Fin r → e, ∏ i : Fin r, (A₁ i (f i) * B₁ (f i) (σ i)) := by
                rw [Fintype.prod_sum]
          _ = ∑ f : Fin r → e, (∏ i : Fin r, A₁ i (f i)) * (∏ i : Fin r, B₁ (f i) (σ i)) := by
                refine Finset.sum_congr rfl fun f _ => ?_
                rw [Finset.prod_mul_distrib]
      rw [hmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hdetf : (B₁.submatrix f id).det =
        ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin r, B₁ (f i) (σ i) := by
      rw [← Matrix.det_transpose (B₁.submatrix f id), Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Matrix.transpose_apply, Matrix.submatrix_apply]
    rw [hdetf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [hexp] at hdet
  obtain ⟨f, -, hf_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hf_prod : (∏ i : Fin r, A₁ i (f i)) ≠ 0 := left_ne_zero_of_mul hf_ne
  have hf_det : (B₁.submatrix f id).det ≠ 0 := right_ne_zero_of_mul hf_ne
  have hf_entries : ∀ i : Fin r, A₁ i (f i) ≠ 0 := by
    intro i hi
    apply hf_prod
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    apply hf_det
    apply Matrix.det_zero_of_row_eq hne
    ext k
    simp [Matrix.submatrix_apply, hij]
  exact ⟨f, hf_inj, hf_entries, hf_det⟩

private lemma squaredDistance_symm {n d : ℕ} (p : Fin n → Fin d → ℝ) (u v : Fin n) :
    (∑ j : Fin d, (p v j - p u j) ^ 2) = (∑ j : Fin d, (p u j - p v j) ^ 2) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma squaredDistance_self {n d : ℕ} (p : Fin n → Fin d → ℝ) (u : Fin n) :
    (∑ j : Fin d, (p u j - p u j) ^ 2) = 0 := by
  simp

private lemma squaredEdgeLength_pair {n d : ℕ} (p : Fin n → Fin d → ℝ) {u v : Fin n}
    (huv : u ≠ v) :
    (∑ a ∈ ({u, v} : Finset (Fin n)), ∑ b ∈ ({u, v} : Finset (Fin n)),
      if a < b then ∑ j : Fin d, (p a j - p b j) ^ 2 else 0) =
      ∑ j : Fin d, (p u j - p v j) ^ 2 := by
  rw [Finset.sum_pair huv]
  simp_rw [Finset.sum_pair huv]
  rcases lt_trichotomy u v with hlt | heq | hgt
  · have hnot : ¬ (v < u) := not_lt_of_gt hlt
    simp [hlt, hnot]
  · exact False.elim (huv heq)
  · have hnot : ¬ (u < v) := not_lt_of_gt hgt
    simp [hgt, hnot, squaredDistance_symm]

private lemma differentiable_squaredDistance {n d : ℕ} (u v : Fin n) :
    Differentiable ℝ (fun q : Fin n → Fin d → ℝ => ∑ j : Fin d, (q u j - q v j) ^ 2) := by
  refine Differentiable.fun_sum fun j _ => ?_
  have h1 : Differentiable ℝ (fun q : Fin n → Fin d → ℝ => q u j) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin d → ℝ) u)).differentiable
  have h2 : Differentiable ℝ (fun q : Fin n → Fin d → ℝ => q v j) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin d → ℝ) v)).differentiable
  exact (h1.sub h2).pow 2

private lemma differentiable_squaredEdgeLength {n d : ℕ} (edge : Finset (Fin n)) :
    Differentiable ℝ (fun q : Fin n → Fin d → ℝ =>
      ∑ u ∈ edge, ∑ v ∈ edge, if u < v then ∑ j : Fin d, (q u j - q v j) ^ 2 else 0) := by
  refine Differentiable.fun_sum fun u _ => Differentiable.fun_sum fun v _ => ?_
  by_cases h : u < v
  · simp [h, differentiable_squaredDistance]
  · simp [h, differentiable_const]

private lemma differentiable_det_entries {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup α] [NormedSpace ℝ α]
    (M : α → Matrix ι ι ℝ) (hM : ∀ i j, Differentiable ℝ (fun x => M x i j)) :
    Differentiable ℝ (fun x => (M x).det) := by
  simp_rw [Matrix.det_apply']
  refine Differentiable.fun_sum fun σ _ => ?_
  refine Differentiable.const_mul ?_ _
  have hprod : ∀ s : Finset ι, Differentiable ℝ (fun x => ∏ k ∈ s, M x (σ k) k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [differentiable_const]
    | insert i s hi ih =>
      have hmul : (fun x => ∏ k ∈ insert i s, M x (σ k) k) =
          fun x => M x (σ i) i * ∏ k ∈ s, M x (σ k) k := by
        ext x
        rw [Finset.prod_insert hi]
      rw [hmul]
      exact (hM _ _).mul ih
  exact hprod Finset.univ

private lemma fderiv_eq_zero_of_add_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (hg : Differentiable ℝ g) (x v : E)
    (hconst : ∀ t : ℝ, g (x + t • v) = g x) :
    fderiv ℝ g x v = 0 := by
  let φ : ℝ → ℝ := fun t => g (x + t • v)
  have hφ_const : φ = fun _ => g x := funext hconst
  have h1 : fderiv ℝ φ 0 1 = 0 := by
    rw [hφ_const]
    simp
  let ψ : ℝ → E := fun t => x + t • v
  have hψ_has : HasFDerivAt ψ ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 := by
    change HasFDerivAt (fun t : ℝ => x + t • v) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt.const_add x
  have hψ_diff : DifferentiableAt ℝ ψ 0 := hψ_has.differentiableAt
  have hψ_val : fderiv ℝ ψ 0 1 = v := by
    rw [hψ_has.fderiv]
    simp
  have hψ0 : ψ 0 = x := by simp [ψ]
  have hcomp : fderiv ℝ φ 0 = (fderiv ℝ g (ψ 0)).comp (fderiv ℝ ψ 0) :=
    fderiv_comp 0 (hg (ψ 0)) hψ_diff
  have h2 : fderiv ℝ φ 0 1 = fderiv ℝ g x v := by
    rw [hcomp, ContinuousLinearMap.comp_apply, hψ_val, hψ0]
  linarith

end OMA.R_arxiv_2503_01665_R1_H1

open OMA.R_arxiv_2503_01665_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2503_01665_R1.H1 := by
  intro d k n _hd _hk _hkd _hn X _hv hdown _hle _hex
    squaredDistance squaredEdgeLength cayleyMenger genericRank edges faces independentMatchingRank
  have hbdd_imr : BddAbove {m | ∃ chosen : Finset (Finset (Fin n)),
      chosen ⊆ edges ∧ chosen.card = m ∧
      genericRank chosen squaredEdgeLength = m ∧
      ∃ assign : ↥chosen → ↥faces,
        Function.Injective assign ∧ ∀ e : ↥chosen, e.val ⊆ (assign e).val} := by
    refine ⟨edges.card, ?_⟩
    rintro m ⟨chosen, hsub, hcard, -, -⟩
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hrank_le_imr : ∀ p : Fin n → Fin d → ℝ,
      Matrix.rank (fun (row : ↥faces) (col : Fin n × Fin d) =>
        fderiv ℝ (fun q : Fin n → Fin d → ℝ => cayleyMenger q row.val) p
          (Pi.single col.1 (Pi.single col.2 1))) ≤ independentMatchingRank := by
    intro p
    let edgeOfPair : ∀ (f : ↥faces) (u v : ↥f.val), u.val ≠ v.val → ↥edges := fun f u v huv =>
      ⟨{u.val, v.val}, by
        rw [Finset.mem_filter]
        refine ⟨?_, Finset.card_pair huv⟩
        have hfX : f.val ∈ X := (Finset.mem_filter.mp f.property).1
        apply hdown f.val hfX
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact u.property
        · exact v.property⟩
    let Fcm : ↥faces → (↥edges → ℝ) → ℝ := fun f x =>
      Matrix.det (fun
        | none, none => 0
        | none, some _ => 1
        | some _, none => 1
        | some u, some v =>
            if h : u.val = v.val then 0 else x (edgeOfPair f u v h) :
        Matrix (Option ↥f.val) (Option ↥f.val) ℝ)
    have hFcm_eq : ∀ (f : ↥faces) (q : Fin n → Fin d → ℝ),
        cayleyMenger q f.val = Fcm f (fun e : ↥edges => squaredEdgeLength q e.val) := by
      intro f q
      dsimp only [cayleyMenger, Fcm]
      congr 1
      ext a b
      rcases a with _ | u <;> rcases b with _ | v
      · rfl
      · rfl
      · rfl
      · by_cases h : u.val = v.val
        · simp [h, squaredDistance]
        · simp only [h, ↓reduceDIte]
          exact (squaredEdgeLength_pair q h).symm
    have hFcm_diff : ∀ f : ↥faces, Differentiable ℝ (Fcm f) := by
      intro f
      apply differentiable_det_entries
      intro a b
      rcases a with _ | u <;> rcases b with _ | v
      · exact differentiable_const 0
      · exact differentiable_const 1
      · exact differentiable_const 1
      · by_cases h : u.val = v.val
        · simp [h, differentiable_const]
        · simp only [h, ↓reduceDIte]
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥edges => ℝ)
            (edgeOfPair f u v h)).differentiable
    have hEdge_diff : Differentiable ℝ (fun q : Fin n → Fin d → ℝ =>
        fun e : ↥edges => squaredEdgeLength q e.val) := by
      rw [differentiable_pi]
      intro e
      exact differentiable_squaredEdgeLength e.val
    let Jvol : Matrix ↥faces (Fin n × Fin d) ℝ := fun row col =>
      fderiv ℝ (fun q : Fin n → Fin d → ℝ => cayleyMenger q row.val) p
        (Pi.single col.1 (Pi.single col.2 1))
    let Jedge : Matrix ↥edges (Fin n × Fin d) ℝ := fun row col =>
      fderiv ℝ (fun q : Fin n → Fin d → ℝ => squaredEdgeLength q row.val) p
        (Pi.single col.1 (Pi.single col.2 1))
    let M : Matrix ↥faces ↥edges ℝ := fun row e =>
      fderiv ℝ (Fcm row) (fun e' : ↥edges => squaredEdgeLength p e'.val) (Pi.single e 1)
    have hJ_mul : Jvol = M * Jedge := by
      ext row col
      simp only [Jvol, M, Jedge]
      have hfn : (fun q : Fin n → Fin d → ℝ => cayleyMenger q row.val) =
          (Fcm row) ∘ (fun q : Fin n → Fin d → ℝ => fun e : ↥edges => squaredEdgeLength q e.val) := by
        ext q
        exact hFcm_eq row q
      rw [hfn, fderiv_comp p (hFcm_diff row _) (hEdge_diff p), ContinuousLinearMap.comp_apply]
      have hpi : fderiv ℝ (fun q (e : ↥edges) => squaredEdgeLength q e.val) p =
          ContinuousLinearMap.pi (fun e : ↥edges =>
            fderiv ℝ (fun q => squaredEdgeLength q e.val) p) := by
        exact fderiv_pi fun e => differentiable_squaredEdgeLength e.val p
      let w : ↥edges → ℝ := fun e =>
        fderiv ℝ (fun q => squaredEdgeLength q e.val) p (Pi.single col.1 (Pi.single col.2 1))
      have hw : fderiv ℝ (fun q (e : ↥edges) => squaredEdgeLength q e.val) p
          (Pi.single col.1 (Pi.single col.2 1)) = ∑ e : ↥edges, w e • Pi.single e 1 := by
        have h1 : fderiv ℝ (fun q (e : ↥edges) => squaredEdgeLength q e.val) p
            (Pi.single col.1 (Pi.single col.2 1)) = w := by
          rw [hpi]
          ext e
          rfl
        rw [h1]
        conv_lhs => rw [← Finset.univ_sum_single w]
        refine Finset.sum_congr rfl fun e _ => ?_
        ext e'
        by_cases he : e' = e
        · subst he; simp
        · simp [Pi.single_eq_of_ne he]
      rw [hw, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hM_supp : ∀ (row : ↥faces) (e : ↥edges), ¬ (e.val ⊆ row.val) → M row e = 0 := by
      intro row e hnsub
      apply fderiv_eq_zero_of_add_smul_eq (Fcm row) (hFcm_diff row)
      intro t
      dsimp only [Fcm]
      congr 1
      ext a b
      rcases a with _ | u <;> rcases b with _ | v
      · rfl
      · rfl
      · rfl
      · by_cases h : u.val = v.val
        · simp [h]
        · simp only [h, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hne : edgeOfPair row u v h ≠ e := by
            intro heq
            apply hnsub
            have hval : ({u.val, v.val} : Finset (Fin n)) = e.val := congrArg Subtype.val heq
            rw [← hval]
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact u.property
            · exact v.property
          simp [Pi.single_eq_of_ne hne]
    set r := Jvol.rank
    obtain ⟨rowMap, colMap, hrow_inj, hcol_inj, hB_det⟩ :=
      exists_invertible_submatrix_of_rank_eq Jvol rfl
    have hsub_mul : Jvol.submatrix rowMap colMap =
        (M.submatrix rowMap id) * (Jedge.submatrix id colMap) := by
      ext i j
      simp [hJ_mul, Matrix.submatrix_apply, Matrix.mul_apply]
    rw [hsub_mul] at hB_det
    obtain ⟨f, hf_inj, hf_M, hf_det⟩ :=
      exists_inj_edge_of_det_mul_ne_zero (M.submatrix rowMap id) (Jedge.submatrix id colMap) hB_det
    let chosen : Finset (Finset (Fin n)) := Finset.univ.image (fun i : Fin r => (f i).val)
    have hchosen_sub : chosen ⊆ edges := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
      exact (f i).property
    have hval_inj : Function.Injective (fun i : Fin r => (f i).val) :=
      Subtype.val_injective.comp hf_inj
    have hchosen_card : chosen.card = r := by
      rw [Finset.card_image_of_injective _ hval_inj, Finset.card_fin]
    have hchosen_rk : genericRank chosen squaredEdgeLength = r := by
      apply le_antisymm
      · refine csSup_le ?_ ?_
        · exact ⟨_, ⟨p, rfl⟩⟩
        · rintro _ ⟨q, rfl⟩
          calc
            Matrix.rank (fun (row : ↥chosen) (col : Fin n × Fin d) =>
                fderiv ℝ (fun q' : Fin n → Fin d → ℝ => squaredEdgeLength q' row.val) q
                  (Pi.single col.1 (Pi.single col.2 1)))
                ≤ Fintype.card ↥chosen := Matrix.rank_le_card_height _
            _ = chosen.card := Fintype.card_coe chosen
            _ = r := hchosen_card
      · have hne : (Set.range fun q : Fin n → Fin d → ℝ =>
            Matrix.rank (fun (row : ↥chosen) (col : Fin n × Fin d) =>
              fderiv ℝ (fun q' : Fin n → Fin d → ℝ => squaredEdgeLength q' row.val) q
                (Pi.single col.1 (Pi.single col.2 1)))).Nonempty := ⟨_, ⟨p, rfl⟩⟩
        have hbdd : BddAbove (Set.range fun q : Fin n → Fin d → ℝ =>
            Matrix.rank (fun (row : ↥chosen) (col : Fin n × Fin d) =>
              fderiv ℝ (fun q' : Fin n → Fin d → ℝ => squaredEdgeLength q' row.val) q
                (Pi.single col.1 (Pi.single col.2 1)))) := by
          refine ⟨Fintype.card ↥chosen, ?_⟩
          rintro _ ⟨q, rfl⟩
          exact Matrix.rank_le_card_height _
        refine le_trans ?_ (le_csSup hbdd ⟨p, rfl⟩)
        let fChosen : Fin r → ↥chosen := fun i =>
          ⟨(f i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        let Jchosen : Matrix ↥chosen (Fin n × Fin d) ℝ := fun row col =>
          fderiv ℝ (fun q : Fin n → Fin d → ℝ => squaredEdgeLength q row.val) p
            (Pi.single col.1 (Pi.single col.2 1))
        have hsub_eq : Jchosen.submatrix fChosen colMap =
            (Jedge.submatrix id colMap).submatrix f id := by
          ext i j
          rfl
        have hsub_det : (Jchosen.submatrix fChosen colMap).det ≠ 0 := by
          rw [hsub_eq]
          exact hf_det
        have hsub_rk : (Jchosen.submatrix fChosen colMap).rank = r := by
          rw [Matrix.rank_of_det_ne_zero hsub_det, Fintype.card_fin]
        rw [← hsub_rk]
        exact Matrix.rank_submatrix_le Jchosen fChosen colMap
    let eChosen : Fin r ≃ ↥chosen :=
      Equiv.ofBijective (fun i => ⟨(f i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun i j hij => hval_inj (congrArg (fun x : ↥chosen => x.val) hij),
         fun ⟨e, he⟩ => by
           rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
           exact ⟨i, rfl⟩⟩
    let assign : ↥chosen → ↥faces := fun e => rowMap (eChosen.symm e)
    have hassign_inj : Function.Injective assign :=
      hrow_inj.comp eChosen.symm.injective
    have hassign_sub : ∀ e : ↥chosen, e.val ⊆ (assign e).val := by
      intro e
      set i := eChosen.symm e
      have he_eq : e.val = (f i).val := by
        have h1 : eChosen i = e := eChosen.apply_symm_apply e
        exact (congrArg Subtype.val h1).symm
      rw [he_eq]
      by_contra hnsub
      apply hf_M i
      simpa [Matrix.submatrix_apply] using hM_supp (rowMap i) (f i) hnsub
    have hr_mem : r ∈ {m | ∃ chosen : Finset (Finset (Fin n)),
        chosen ⊆ edges ∧ chosen.card = m ∧
        genericRank chosen squaredEdgeLength = m ∧
        ∃ assign : ↥chosen → ↥faces,
          Function.Injective assign ∧ ∀ e : ↥chosen, e.val ⊆ (assign e).val} :=
      ⟨chosen, hchosen_sub, hchosen_card, hchosen_rk, assign, hassign_inj, hassign_sub⟩
    exact le_csSup hbdd_imr hr_mem
  refine csSup_le ?_ ?_
  · exact ⟨_, ⟨0, rfl⟩⟩
  · rintro _ ⟨p, rfl⟩
    exact hrank_le_imr p
