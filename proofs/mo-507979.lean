import OMAStatements.S_mo_507979

/-!
The first projection's kernel is the copy of SL over F₂ with identity first
coordinate. Over F₂, transvections generate SL, and permutation matrices
conjugate any transvection with coefficient 1 to any other.
-/

section

open Matrix Matrix.SpecialLinearGroup

private theorem two_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

private def secondMatrix {ι R : Type} [DecidableEq ι] [CommRing R]
    (B : Matrix ι ι (ZMod 2)) : Matrix ι ι (R × ZMod 2) :=
  Matrix.of fun i j => ((1 : Matrix ι ι R) i j, B i j)

private theorem secondMatrix_fst {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (B : Matrix ι ι (ZMod 2)) :
    (RingHom.fst R (ZMod 2)).mapMatrix (secondMatrix B) = 1 := rfl

private theorem secondMatrix_snd {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (B : Matrix ι ι (ZMod 2)) :
    (RingHom.snd R (ZMod 2)).mapMatrix (secondMatrix B) = B := rfl

private def liftSecond {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] :
    SpecialLinearGroup ι (ZMod 2) →* SpecialLinearGroup ι (R × ZMod 2) where
  toFun A := ⟨secondMatrix (R := R) A.1, by
    apply Prod.ext
    · change RingHom.fst R (ZMod 2) (det _) = _
      rw [(RingHom.fst R (ZMod 2)).map_det, secondMatrix_fst]
      exact det_one
    · change RingHom.snd R (ZMod 2) (det _) = _
      rw [(RingHom.snd R (ZMod 2)).map_det, secondMatrix_snd]
      exact A.2⟩
  map_one' := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change ((1 : Matrix ι ι R) i j, (1 : Matrix ι ι (ZMod 2)) i j) =
      (1 : Matrix ι ι (R × ZMod 2)) i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' A B := by
    apply Subtype.ext
    let A' : Matrix ι ι (R × ZMod 2) := secondMatrix A.1
    let B' : Matrix ι ι (R × ZMod 2) := secondMatrix B.1
    change secondMatrix (A.1 * B.1) = A' * B'
    apply Matrix.ext
    intro i j
    apply Prod.ext
    · change (1 : Matrix ι ι R) i j =
        RingHom.fst R (ZMod 2) ((A' * B') i j)
      rw [RingHom.map_matrix_mul]
      change (1 : Matrix ι ι R) i j = ((1 : Matrix ι ι R) * (1 : Matrix ι ι R)) i j
      rw [Matrix.mul_one]
    · change (A.1 * B.1) i j =
        RingHom.snd R (ZMod 2) ((A' * B') i j)
      rw [RingHom.map_matrix_mul]
      rfl

private theorem liftSecond_transvection {ι R : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] {a b : ι} (hab : a ≠ b) :
    (liftSecond (R := R)) (transvection hab 1) = transvection hab (0, 1) := by
  apply Subtype.ext
  change secondMatrix (transvection hab (1 : ZMod 2)).1 = (transvection hab (0, 1)).1
  rw [transvection_coe, transvection_coe]
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    have h' : ¬ (a = i ∧ b = i) := fun h' => hab (h'.1.trans h'.2.symm)
    simp [secondMatrix, Matrix.one_apply, Matrix.single_apply, h']
  · by_cases h' : a = i ∧ b = j <;>
      simp [secondMatrix, Matrix.one_apply, Matrix.single_apply, h, h']

private theorem permute_transvection {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j a b : ι} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ P : SpecialLinearGroup ι (ZMod 2),
      P * transvection hij 1 * P⁻¹ = transvection hab 1 := by
  let σ₀ := Equiv.swap i a
  have h₀ : σ₀ i = a := Equiv.swap_apply_left i a
  have h₁ : a ≠ σ₀ j := by rw [← h₀]; exact σ₀.injective.ne hij
  let σ : Equiv.Perm ι := σ₀.trans (Equiv.swap (σ₀ j) b)
  have ha : σ i = a := by
    change Equiv.swap (σ₀ j) b (σ₀ i) = a
    rw [h₀, Equiv.swap_apply_of_ne_of_ne h₁ hab]
  have hb : σ j = b := Equiv.swap_apply_left (σ₀ j) b
  let A : Matrix ι ι (ZMod 2) := (1 : Matrix ι ι (ZMod 2)).submatrix σ.symm id
  have hA : A.det = 1 := by
    have hs := (Equiv.Perm.sign σ.symm).isUnit.map (Int.castRingHom (ZMod 2))
    have hne : A.det ≠ 0 := by
      rw [show A = (1 : Matrix ι ι (ZMod 2)).submatrix (σ⁻¹ : Equiv.Perm ι) id from rfl,
        Matrix.det_permute, det_one, mul_one]
      exact hs.ne_zero
    exact (two_cases A.det).resolve_left hne
  let P : SpecialLinearGroup ι (ZMod 2) := ⟨A, hA⟩
  refine ⟨P, ?_⟩
  have hmul : P * transvection hij 1 = transvection hab 1 * P := by
    apply Subtype.ext
    rw [coe_mul, coe_mul]
    change A * _ = _ * A
    change ((1 : Matrix ι ι (ZMod 2)).submatrix σ.symm (Equiv.refl ι)) * _ =
      _ * ((1 : Matrix ι ι (ZMod 2)).submatrix σ.symm id)
    rw [Matrix.one_submatrix_mul σ.symm (Equiv.refl ι), Matrix.mul_submatrix_one σ.symm]
    have hsub : ((transvection hij (1 : ZMod 2)).1).submatrix σ.symm σ.symm =
        (transvection hab 1).1 := by
      simp only [transvection_coe]
      change (1 : Matrix ι ι (ZMod 2)).submatrix σ.symm σ.symm +
        (single i j 1 : Matrix ι ι (ZMod 2)).submatrix σ.symm σ.symm = _
      rw [submatrix_one_equiv, submatrix_single_equiv]
      simp [ha, hb]
    rw [← hsub]
    ext k l
    simp [Matrix.submatrix_apply]
  rw [hmul, mul_assoc, mul_inv_cancel, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_507979.main := by
  intro R _ n hn
  dsimp only
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [i, j] at this
  let t : SpecialLinearGroup (Fin n) (R × ZMod 2) := transvection hij (0, 1)
  let K := Subgroup.normalClosure ({t} : Set (SpecialLinearGroup (Fin n) (R × ZMod 2)))
  change (SpecialLinearGroup.map (RingHom.fst R (ZMod 2))).ker = K
  have ht : t ∈ K := Subgroup.subset_normalClosure (Set.mem_singleton t)
  have ht' : liftSecond (R := R) (transvection hij 1) = t := liftSecond_transvection hij
  have lift_mem (B : SpecialLinearGroup (Fin n) (ZMod 2)) : liftSecond (R := R) B ∈ K := by
    have : Nontrivial (Fin n) := ⟨i, j, hij⟩
    refine diagonal_transvection_induction' (ι := Fin n) (F := ZMod 2)
      (fun C : SpecialLinearGroup (Fin n) (ZMod 2) => liftSecond (R := R) C ∈ K) B ?_ ?_ ?_
    · intro a b hab c hc
      obtain rfl := (two_cases c).resolve_left hc
      have hd : diag2n hab 1 one_ne_zero = (1 : SpecialLinearGroup (Fin n) (ZMod 2)) := by
        apply Subtype.ext
        rw [diag2n_coe, coe_one]
        simp
      rw [hd, map_one]
      exact K.one_mem
    · intro a b hab c
      rcases two_cases c with rfl | rfl
      · rw [transvection_coeff_zero, map_one]
        exact K.one_mem
      · obtain ⟨P, hP⟩ := permute_transvection hij hab
        have hh := (show K.Normal from inferInstance).conj_mem t ht (liftSecond (R := R) P)
        rwa [← ht', ← map_inv, ← map_mul, ← map_mul, hP] at hh
    · intro A B hA hB
      rw [map_mul]
      exact K.mul_mem hA hB
  apply le_antisymm
  · intro B hB
    have hfst := MonoidHom.mem_ker.mp hB
    have hrepr : liftSecond (R := R) (SpecialLinearGroup.map (RingHom.snd R (ZMod 2)) B) = B := by
      apply Subtype.ext
      apply Matrix.ext
      intro a b
      apply Prod.ext
      · exact (congrArg (fun M : SpecialLinearGroup (Fin n) R => M.1 a b) hfst).symm
      · rfl
    rw [← hrepr]
    exact lift_mem _
  · apply Subgroup.normalClosure_le_normal
    intro B hB
    rw [Set.mem_singleton_iff] at hB
    subst B
    rw [← ht']
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    rfl

end
