import OMAStatements.S_mo_418953

open OMA.S_mo_418953

private def f : Fin 125 → Fin 125 := fun i =>
  ([30, 5, 6, 7, 28, 11, 2, 33, 14, 29, 40, 17, 42, 9, 34,
    35, 12, 37, 44, 13, 16, 41, 46, 19, 18, 1, 32, 3, 4, 53,
    0, 61, 62, 27, 38, 15, 60, 67, 8, 59, 10, 45, 22, 63, 74,
    71, 20, 21, 24, 23, 26, 31, 82, 83, 78, 25, 86, 51, 64, 89,
    56, 65, 58, 57, 84, 91, 36, 43, 48, 39, 66, 47, 68, 49, 94,
    55, 50, 107, 52, 109, 100, 77, 88, 87, 54, 111, 112, 113, 114, 69,
    120, 115, 116, 123, 124, 121, 70, 117, 72, 73, 80, 81, 76, 79, 108,
    75, 102, 101, 104, 103, 90, 105, 106, 93, 118, 85, 110, 97, 122, 99,
    96, 95, 92, 119, 98] : List (Fin 125)).getD i.val 0

private def g : Fin 125 → Fin 125 := fun i =>
  ([30, 25, 6, 27, 28, 1, 2, 3, 38, 13, 40, 5, 16, 19, 8,
    35, 20, 11, 24, 23, 46, 47, 42, 49, 48, 55, 50, 33, 4, 9,
    0, 51, 26, 7, 14, 15, 66, 17, 34, 69, 10, 21, 12, 67, 18,
    41, 22, 71, 68, 73, 76, 57, 78, 29, 84, 75, 60, 63, 62, 39,
    36, 31, 32, 43, 58, 61, 70, 37, 72, 89, 96, 45, 98, 99, 44,
    105, 102, 81, 54, 103, 100, 101, 52, 53, 64, 115, 56, 83, 82, 59,
    110, 65, 122, 113, 74, 121, 120, 117, 124, 119, 80, 107, 106, 109, 108,
    111, 112, 77, 104, 79, 116, 85, 86, 87, 88, 91, 92, 97, 114, 123,
    90, 95, 118, 93, 94] : List (Fin 125)).getD i.val 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def p : Equiv.Perm (Fin 125) where
  toFun := f
  invFun := g
  left_inv := by
    have h : ∀ i : Fin 125, g (f i) = i := by decide
    exact h
  right_inv := by
    have h : ∀ i : Fin 125, f (g i) = i := by decide
    exact h

private def e : Cube 2 ≃ Fin 125 :=
  (Equiv.prodCongr (Equiv.refl (Fin 5)) finProdFinEquiv).trans finProdFinEquiv

private def σ : Equiv.Perm (Cube 2) := e.trans (p.trans e.symm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dist : ∀ i : Cube 2, squaredDistance i (σ i) = 2 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_418953.main := by
  refine ⟨2, 2, by decide, by decide, σ.permMatrix ℂ, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one]
  · intro i j h
    have hne : j ≠ σ i := by
      intro hj
      subst j
      exact h (dist i)
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hne]
