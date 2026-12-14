import OMAStatements.S_oeis_a284845

namespace OMA.S_oeis_a284845

private def rotate (n : ℕ) (a : Fin (n + 4)) (p : Equiv.Perm (Fin (n + 4))) :
    Equiv.Perm (Fin (n + 4)) := (Equiv.addRight a).trans p

private theorem rotate_allowed (n : ℕ) (a : Fin (n + 4)) (p : Equiv.Perm (Fin (n + 4)))
    (h : avoids n p = true) : avoids n (rotate n a p) = true := by
  simp [avoids] at h ⊢
  exact fun i => by simpa [rotate, add_right_comm] using h (i + a)

private def unroot (n : ℕ) : Allowed n ≃ Fin (n + 4) × Cycle n where
  toFun p :=
    let a := p.val.symm 0
    (a, ⟨rotate n a p.val, rotate_allowed n a p.val p.property, by
      simp [rotate, a]⟩)
  invFun x := ⟨rotate n (-x.1) x.2.val, rotate_allowed n (-x.1) x.2.val x.2.property.1⟩
  left_inv p := by
    ext i
    simp [rotate, add_assoc]
  right_inv x := by
    obtain ⟨a, q⟩ := x
    have ha : (rotate n (-a) q.val).symm 0 = a := by
      apply (rotate n (-a) q.val).injective
      simp [rotate, q.property.2]
    refine Prod.ext ha ?_
    ext i
    simp [rotate, add_assoc, (Equiv.symm_apply_eq _).2 q.property.2.symm]

end OMA.S_oeis_a284845

open OMA.S_oeis_a284845 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284845.main := by
  intro n _
  rw [Fintype.card_congr (unroot n), Fintype.card_prod, Fintype.card_fin]

