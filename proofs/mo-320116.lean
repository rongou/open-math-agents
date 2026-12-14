import OMAStatements.S_mo_320116

/-
Crux. For every R : Type u with [NonUnitalRing R], every k : ℕ, and every
g : CongruenceGL R k, mapEntries (0 : R →ₙ+* R) (matrixOf g) = 1.
This forces every swap in a natural family to be the identity.
-/

open OMA.S_mo_320116

universe u

private theorem zero_map_matrixOf (R : Type u) [NonUnitalRing R] (k : ℕ)
    (g : CongruenceGL R k) :
    mapEntries (0 : R →ₙ+* R) (matrixOf g) = 1 := by
  have hg : Units.map (augmentation R k).toMonoidHom g.val = 1 := g.property
  have haug : augmentation R k (matrixOf g) = 1 :=
    congrArg (fun a : (SquareMatrix ℤ k)ˣ => (a : SquareMatrix ℤ k)) hg
  apply Matrix.ext
  intro i j
  have hij : (matrixOf g i j).fst = (1 : SquareMatrix ℤ k) i j :=
    congr_fun (congr_fun haug i) j
  change (⟨(matrixOf g i j).fst, 0⟩ : Unitization ℤ R) = (1 : SquareMatrix _ k) i j
  rw [hij]
  simp only [Matrix.one_apply]
  by_cases h : i = j
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h]
    rfl

private theorem torLiftInt : TorOneVanishes (ULift.{u} ℤ) := by
  apply top_unique
  intro r _
  exact AddSubgroup.subset_closure ⟨(1, r), one_mul r⟩

private theorem identity_swap_impossible (s : BlockSumSymmetry (ULift.{u} ℤ)) :
    matrixOf (s.swap 1 1) ≠ 1 := by
  intro hswap
  let R := ULift.{u} ℤ
  let x : Unitization ℤ R := ⟨1, ULift.up (-2)⟩
  have hx : x * x = 1 := by
    apply Unitization.ext
    · rfl
    · apply ULift.ext
      change (-2 : ℤ) + (-2) + (-2) * (-2) = 0
      norm_num
  have hx_ne_one : x ≠ 1 := by
    intro h
    have h' : (-2 : ℤ) = 0 :=
      congrArg (fun y : Unitization ℤ R => y.snd.down) h
    norm_num at h'
  let A : SquareMatrix (Unitization ℤ R) 1 := Matrix.diagonal (fun _ => x)
  have hAA : A * A = 1 := by
    change Matrix.diagonal (fun _ : Fin 1 => x) * Matrix.diagonal (fun _ => x) = 1
    rw [Matrix.diagonal_mul_diagonal]
    simp [hx]
  let a : CongruenceGL R 1 := ⟨⟨A, A, hAA, hAA⟩, by
    apply Units.ext
    apply Matrix.ext
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    change (A i i).fst = (1 : SquareMatrix ℤ 1) i i
    rw [show A i i = x from Matrix.diagonal_apply_eq _ _]
    exact (Matrix.one_apply_eq i).symm⟩
  have h := s.naturality 1 1 a 1
  rw [hswap, one_mul, mul_one] at h
  change blockSum A (1 : SquareMatrix (Unitization ℤ R) 1) = blockSum 1 A at h
  let i : Fin (1 + 1) := finSumFinEquiv (Sum.inl (0 : Fin 1))
  have hi := congrArg (fun M : SquareMatrix (Unitization ℤ R) (1 + 1) => M i i) h
  apply hx_ne_one
  simp only [i, blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁] at hi
  simpa only [A, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using hi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320116.main) := by
  rintro ⟨symmetry, natural⟩
  have h := natural (ULift ℤ) (ULift ℤ) torLiftInt torLiftInt 0 1 1
  rw [zero_map_matrixOf] at h
  exact identity_swap_impossible _ h.symm
