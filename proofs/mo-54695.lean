import OMAStatements.S_mo_54695

open Matrix OMA.S_mo_54695

theorem OMA.solution : type_of% @OMA.S_mo_54695.main := by
  intro n p d _ _ _ X
  let A := centered X
  let C := A.transpose * A
  have a : C.PosSemidef := by
    have b : A.conjTranspose = A.transpose := by ext; simp
    simpa only [C, b] using Matrix.posSemidef_conjTranspose_mul_self A
  let h := a.isHermitian
  let e : Fin (Fintype.card (Fin p)) ≃ Fin p := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f := Fin.castOrderIso (Fintype.card_fin p).symm
  let b := h.eigenvectorBasis.reindex (f.toEquiv.trans e).symm
  let v := fun j => h.eigenvalues₀ (f j)
  have c (j) : h.eigenvalues (e (f j)) = v j := by
    change h.eigenvalues₀ (e.symm (e (f j))) = _
    simp [v]
  have d (j) : b j = h.eigenvectorBasis (e (f j)) := by
    simp [b]
  have q (j) : C *ᵥ ⇑(b j) = v j • ⇑(b j) := by
    rw [d, ← c]
    exact h.mulVec_eigenvectorBasis _
  refine ⟨b, v, h.eigenvalues₀_antitone.comp_monotone f.monotone, fun j => ?_, q, ?_⟩
  · rw [← c]
    exact a.eigenvalues_nonneg _
  · intro i j
    have g := b.inner_eq_ite i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at g
    simp only [star_trivial] at g
    have k : (A *ᵥ ⇑(b i)) ⬝ᵥ (A *ᵥ ⇑(b j)) = ⇑(b i) ⬝ᵥ (C *ᵥ ⇑(b j)) := by
      dsimp only [C]
      conv_rhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [k, q, dotProduct_smul]
    by_cases l : i = j <;> simp [l] at g ⊢ <;> simp_all [dotProduct_comm]
