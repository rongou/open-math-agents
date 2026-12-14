import OMAStatements.S_mo_327503

open OMA.S_mo_327503 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_327503.main := by
  intro n m sizes lengths ev A V W hVW hWV hA
  have pmul {a b c : Type} [Fintype b] (X : Matrix a b ℂ) (Y : Matrix b c ℂ) :
      paired X * paired Y = paired (X * Y) := by
    simp [paired, fromBlocks_multiply, Matrix.map_mul]
  have pone {a : Type} [DecidableEq a] : paired (1 : Matrix a a ℂ) = 1 := by
    simp [paired, fromBlocks_one]
  have jconj : (jordan lengths ev).map (starRingEnd ℂ) =
      jordan lengths (fun i => star (ev i)) := by
    ext p q
    simp only [map_apply, jordan]
    split_ifs <;> simp
  let J := jordan lengths ev
  have hj : fromBlocks J 0 0 (jordan lengths (fun i => star (ev i))) =
      (paired J).submatrix (Equiv.refl _) (Equiv.refl _) := by
    change fromBlocks J 0 0 _ = paired J
    rw [paired, ← jconj]
  dsimp only
  rw [hj]
  constructor
  · rw [submatrix_mul_equiv, pmul, hVW, pone, submatrix_one_equiv]
  constructor
  · rw [submatrix_mul_equiv, pmul, hWV, pone, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, pmul, pmul, hA]

