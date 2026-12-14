import OMAStatements.S_arxiv_2303_02037

private def IsAff {k : Type} [CommRing k] {n : ℕ} (p : MvPolynomial (Fin n) k) : Prop :=
  ∃ (a : k) (b : Fin n → k), p = MvPolynomial.C a + ∑ l, MvPolynomial.C (b l) * MvPolynomial.X l

private lemma isAff_C {k : Type} [CommRing k] {n : ℕ} (a : k) :
    IsAff (MvPolynomial.C a : MvPolynomial (Fin n) k) :=
  ⟨a, 0, by simp⟩

private lemma isAff_zero {k : Type} [CommRing k] {n : ℕ} :
    IsAff (0 : MvPolynomial (Fin n) k) :=
  ⟨0, 0, by simp⟩

private lemma isAff_one {k : Type} [CommRing k] {n : ℕ} :
    IsAff (1 : MvPolynomial (Fin n) k) :=
  ⟨1, 0, by simp⟩

private lemma isAff_neg_X {k : Type} [CommRing k] {n : ℕ} (l : Fin n) :
    IsAff (-MvPolynomial.X l : MvPolynomial (Fin n) k) := by
  refine ⟨0, fun j => if j = l then -1 else 0, ?_⟩
  simp [apply_ite MvPolynomial.C, ite_mul]

private lemma isAff_add {k : Type} [CommRing k] {n : ℕ} {p q : MvPolynomial (Fin n) k}
    (hp : IsAff p) (hq : IsAff q) : IsAff (p + q) := by
  rcases hp with ⟨a₁, b₁, rfl⟩
  rcases hq with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ + a₂, fun l => b₁ l + b₂ l, ?_⟩
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  ring

private def mat1 {R : Type*} (x : R) : Matrix Unit Unit R :=
  Matrix.of (fun _ _ => x)

private lemma det_mat1 {R : Type*} [CommRing R] (x : R) : (mat1 x).det = x := by
  rw [Matrix.det_unique]
  rfl

private def HasRep {k : Type} [CommRing k] {n : ℕ} (P : MvPolynomial (Fin n) k) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
    (a : MvPolynomial (Fin n) k)
    (r : Matrix Unit α (MvPolynomial (Fin n) k))
    (c : Matrix α Unit (MvPolynomial (Fin n) k))
    (U : Matrix α α (MvPolynomial (Fin n) k)),
    IsAff a ∧ (∀ u j, IsAff (r u j)) ∧ (∀ i u, IsAff (c i u)) ∧ (∀ i j, IsAff (U i j)) ∧
    (Matrix.fromBlocks (mat1 a) r c U).det = P ∧ U.det = 1

private lemma hasRep_C {k : Type} [CommRing k] {n : ℕ} (x : k) :
    HasRep (MvPolynomial.C x : MvPolynomial (Fin n) k) := by
  let a : MvPolynomial (Fin n) k := MvPolynomial.C x
  let r : Matrix Unit PEmpty (MvPolynomial (Fin n) k) := Matrix.of (fun _ j => j.elim)
  let c : Matrix PEmpty Unit (MvPolynomial (Fin n) k) := Matrix.of (fun i _ => i.elim)
  let U : Matrix PEmpty PEmpty (MvPolynomial (Fin n) k) := Matrix.of (fun i _ => i.elim)
  refine ⟨PEmpty, inferInstance, inferInstance, a, r, c, U, isAff_C x,
    fun _ j => j.elim, fun i _ => i.elim, fun i _ => i.elim, ?_, Matrix.det_isEmpty⟩
  have hc0 : c = 0 := by ext i; exact i.elim
  rw [hc0, Matrix.det_fromBlocks_zero₂₁, det_mat1, Matrix.det_isEmpty, mul_one]

private lemma hasRep_add {k : Type} [CommRing k] {n : ℕ} {P Q : MvPolynomial (Fin n) k}
    (hP : HasRep P) (hQ : HasRep Q) : HasRep (P + Q) := by
  rcases hP with ⟨α₁, hF₁, hD₁, a₁, r₁, c₁, U₁, ha₁, hr₁, hc₁, hU₁_aff, hdet₁, hU₁⟩
  rcases hQ with ⟨α₂, hF₂, hD₂, a₂, r₂, c₂, U₂, ha₂, hr₂, hc₂, hU₂_aff, hdet₂, hU₂⟩
  let a' : MvPolynomial (Fin n) k := a₁ + a₂
  let r' : Matrix Unit (α₁ ⊕ α₂) (MvPolynomial (Fin n) k) :=
    Matrix.of (fun u j => Sum.elim (r₁ u) (r₂ u) j)
  let c' : Matrix (α₁ ⊕ α₂) Unit (MvPolynomial (Fin n) k) :=
    Matrix.of (fun i u => Sum.elim (fun i₁ => c₁ i₁ u) (fun i₂ => c₂ i₂ u) i)
  let U' : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) (MvPolynomial (Fin n) k) :=
    Matrix.fromBlocks U₁ 0 0 U₂
  refine ⟨α₁ ⊕ α₂, inferInstance, inferInstance, a', r', c', U',
    isAff_add ha₁ ha₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro u j
    cases j with
    | inl j₁ => exact hr₁ u j₁
    | inr j₂ => exact hr₂ u j₂
  · intro i u
    cases i with
    | inl i₁ => exact hc₁ i₁ u
    | inr i₂ => exact hc₂ i₂ u
  · intro i j
    cases i <;> cases j
    · exact hU₁_aff _ _
    · exact isAff_zero
    · exact isAff_zero
    · exact hU₂_aff _ _
  · let M : Matrix (Unit ⊕ (α₁ ⊕ α₂)) (Unit ⊕ (α₁ ⊕ α₂)) (MvPolynomial (Fin n) k) :=
      Matrix.fromBlocks (mat1 a') r' c' U'
    let row₁ : Unit ⊕ (α₁ ⊕ α₂) → MvPolynomial (Fin n) k :=
      Sum.elim (fun _ => a₁) (Sum.elim (r₁ ()) (fun _ => 0))
    let row₂ : Unit ⊕ (α₁ ⊕ α₂) → MvPolynomial (Fin n) k :=
      Sum.elim (fun _ => a₂) (Sum.elim (fun _ => 0) (r₂ ()))
    have hM_eq : M.updateRow (Sum.inl ()) (row₁ + row₂) = M := by
      refine Matrix.ext (fun i j => ?_)
      cases i with
      | inl u =>
        cases u
        cases j with
        | inl v => cases v; simp [M, mat1, row₁, row₂, a']
        | inr j => cases j <;> simp [M, row₁, row₂, r']
      | inr i => simp [Matrix.updateRow_ne]
    have hsplit : M.det =
        (M.updateRow (Sum.inl ()) row₁).det + (M.updateRow (Sum.inl ()) row₂).det := by
      calc
        M.det = (M.updateRow (Sum.inl ()) (row₁ + row₂)).det := congrArg Matrix.det hM_eq.symm
        _ = (M.updateRow (Sum.inl ()) row₁).det + (M.updateRow (Sum.inl ()) row₂).det :=
          Matrix.det_updateRow_add M (Sum.inl ()) row₁ row₂
    have hterm1 : (M.updateRow (Sum.inl ()) row₁).det = P := by
      let e₁ : (Unit ⊕ α₁) ⊕ α₂ ≃ Unit ⊕ (α₁ ⊕ α₂) := Equiv.sumAssoc Unit α₁ α₂
      rw [← Matrix.det_reindex_self e₁.symm]
      let B₁ : Matrix α₂ (Unit ⊕ α₁) (MvPolynomial (Fin n) k) :=
        Matrix.of (fun i₂ j => Sum.elim (fun u => c₂ i₂ u) (fun _ => 0) j)
      have hblk :
          Matrix.reindex e₁.symm e₁.symm (M.updateRow (Sum.inl ()) row₁) =
            Matrix.fromBlocks (Matrix.fromBlocks (mat1 a₁) r₁ c₁ U₁) 0 B₁ U₂ := by
        refine Matrix.ext (fun i j => ?_)
        rcases i with (u | i₁) | i₂ <;> rcases j with (v | j₁) | j₂
        · cases u; cases v; simp [e₁, M, mat1, row₁]
        · cases u; simp [e₁, M, row₁]
        · cases u; simp [e₁, M, row₁]
        · cases v; simp [e₁, M, c']
        · simp [e₁, M, U']
        · simp [e₁, M, U']
        · cases v; simp [e₁, M, c', B₁]
        · simp [e₁, M, U', B₁]
        · simp [e₁, M, U']
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, hdet₁, hU₂, mul_one]
    have hterm2 : (M.updateRow (Sum.inl ()) row₂).det = Q := by
      let e₂ : (Unit ⊕ α₂) ⊕ α₁ ≃ Unit ⊕ (α₁ ⊕ α₂) :=
        (Equiv.sumAssoc Unit α₂ α₁).trans
          (Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm α₂ α₁))
      rw [← Matrix.det_reindex_self e₂.symm]
      let B₂ : Matrix α₁ (Unit ⊕ α₂) (MvPolynomial (Fin n) k) :=
        Matrix.of (fun i₁ j => Sum.elim (fun u => c₁ i₁ u) (fun _ => 0) j)
      have hblk :
          Matrix.reindex e₂.symm e₂.symm (M.updateRow (Sum.inl ()) row₂) =
            Matrix.fromBlocks (Matrix.fromBlocks (mat1 a₂) r₂ c₂ U₂) 0 B₂ U₁ := by
        refine Matrix.ext (fun i j => ?_)
        rcases i with (u | i₂) | i₁ <;> rcases j with (v | j₂) | j₁
        · cases u; cases v; simp [e₂, M, mat1, row₂]
        · cases u; simp [e₂, M, row₂]
        · cases u; simp [e₂, M, row₂]
        · cases v; simp [e₂, M, c']
        · simp [e₂, M, U']
        · simp [e₂, M, U']
        · cases v; simp [e₂, M, c', B₂]
        · simp [e₂, M, U', B₂]
        · simp [e₂, M, U']
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, hdet₂, hU₁, mul_one]
    change M.det = P + Q
    rw [hsplit, hterm1, hterm2]
  · dsimp only [U']
    rw [Matrix.det_fromBlocks_zero₁₂, hU₁, hU₂, mul_one]

private lemma hasRep_mul_X {k : Type} [CommRing k] {n : ℕ} {P : MvPolynomial (Fin n) k}
    (hP : HasRep P) (l : Fin n) : HasRep (P * MvPolynomial.X l) := by
  rcases hP with ⟨α, hF, hD, a, r, c, U, ha, hr, hc, hU_aff, hdet, hU⟩
  let a' : MvPolynomial (Fin n) k := 0
  let r' : Matrix Unit (Unit ⊕ α) (MvPolynomial (Fin n) k) :=
    Matrix.of (fun _ j => Sum.elim (fun _ => -MvPolynomial.X l) (fun _ => 0) j)
  let c' : Matrix (Unit ⊕ α) Unit (MvPolynomial (Fin n) k) :=
    Matrix.of (fun i _ => Sum.elim (fun _ => a) (fun i₁ => c i₁ ()) i)
  let U' : Matrix (Unit ⊕ α) (Unit ⊕ α) (MvPolynomial (Fin n) k) :=
    Matrix.fromBlocks (mat1 1) r 0 U
  refine ⟨Unit ⊕ α, inferInstance, inferInstance, a', r', c', U',
    isAff_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ j
    cases j with
    | inl _ => exact isAff_neg_X l
    | inr _ => exact isAff_zero
  · intro i _
    cases i with
    | inl _ => exact ha
    | inr i₁ => exact hc i₁ ()
  · intro i j
    cases i <;> cases j
    · exact isAff_one
    · exact hr _ _
    · exact isAff_zero
    · exact hU_aff _ _
  · let M : Matrix (Unit ⊕ (Unit ⊕ α)) (Unit ⊕ (Unit ⊕ α)) (MvPolynomial (Fin n) k) :=
      Matrix.fromBlocks (mat1 a') r' c' U'
    let σ : Equiv.Perm (Unit ⊕ (Unit ⊕ α)) := Equiv.swap (Sum.inl ()) (Sum.inr (Sum.inl ()))
    have hne : (Sum.inl () : Unit ⊕ (Unit ⊕ α)) ≠ Sum.inr (Sum.inl ()) := by simp
    have hsign : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap hne
    let B : Matrix (Unit ⊕ α) Unit (MvPolynomial (Fin n) k) :=
      Matrix.of (fun i _ => Sum.elim (fun _ => 1) (fun _ => 0) i)
    have hσ_fix : ∀ j₁ : α, σ (Sum.inr (Sum.inr j₁)) = Sum.inr (Sum.inr j₁) :=
      fun j₁ => Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    have hM' : M.submatrix id σ =
        Matrix.fromBlocks (mat1 (-MvPolynomial.X l)) 0 B
          (Matrix.fromBlocks (mat1 a) r c U) := by
      refine Matrix.ext (fun i j => ?_)
      rcases i with u | (u | i₁) <;> rcases j with v | (v | j₁)
      · cases u; cases v; simp [M, mat1, σ, r']
      · cases u; cases v; simp [M, mat1, σ, a']
      · cases u; simp [M, hσ_fix, r']
      · cases u; cases v; simp [M, mat1, σ, U', B]
      · cases u; cases v; simp [M, mat1, σ, c']
      · cases u; simp [M, hσ_fix, U']
      · cases v; simp [M, σ, U', B]
      · cases v; simp [M, σ, c']
      · simp [M, hσ_fix, U']
    have hdet_sub : (M.submatrix id σ).det = -M.det := by
      have htr : M.submatrix id σ = (M.transpose.submatrix σ id).transpose := by
        ext i j; rfl
      rw [htr, Matrix.det_transpose, Matrix.det_permute, hsign, Matrix.det_transpose]
      simp
    have hdet_rhs : (M.submatrix id σ).det = -MvPolynomial.X l * P := by
      rw [hM', Matrix.det_fromBlocks_zero₁₂, det_mat1, hdet]
    have heq : -M.det = -(P * MvPolynomial.X l) := by
      rw [← hdet_sub, hdet_rhs]
      ring
    exact neg_inj.mp heq
  · dsimp only [U']
    rw [Matrix.det_fromBlocks_zero₂₁, det_mat1, hU, mul_one]

private lemma hasRep_all {k : Type} [CommRing k] {n : ℕ} (P : MvPolynomial (Fin n) k) :
    HasRep P := by
  induction P using MvPolynomial.induction_on with
  | C x => exact hasRep_C x
  | add P Q hP hQ => exact hasRep_add hP hQ
  | mul_X P l hP => exact hasRep_mul_X hP l

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02037.main := by
  intro k _ n P
  rcases hasRep_all P with ⟨α, hF, hD, a, r, c, U, ha, hr, hc, hU_aff, hdet, _⟩
  let M : Matrix (Unit ⊕ α) (Unit ⊕ α) (MvPolynomial (Fin n) k) :=
    Matrix.fromBlocks (mat1 a) r c U
  let m : ℕ := Fintype.card (Unit ⊕ α)
  let e : Unit ⊕ α ≃ Fin m := Fintype.equivFin (Unit ⊕ α)
  refine ⟨m, Matrix.reindex e e M, ?_, ?_⟩
  · intro i j
    change IsAff (M (e.symm i) (e.symm j))
    cases e.symm i <;> cases e.symm j
    · exact ha
    · exact hr _ _
    · exact hc _ _
    · exact hU_aff _ _
  · rw [Matrix.det_reindex_self, hdet]
