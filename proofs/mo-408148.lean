import OMAStatements.S_mo_408148

theorem OMA.solution : type_of% @OMA.S_mo_408148.main := by
  intro R _ _
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    let A : OMA.S_mo_408148.Mat R := ⟨1, 1, fun _ _ => a⟩
    let B : OMA.S_mo_408148.Mat R := ⟨1, 1, fun _ _ => b⟩
    let first (M : OMA.S_mo_408148.Mat R) : R :=
      if hr : 0 < M.rows then
        if hc : 0 < M.cols then M.entries ⟨0, hr⟩ ⟨0, hc⟩ else 0
      else 0
    have he := congrArg first (h A B)
    change a = b at he
    exact he
  · intro h A B
    letI := h
    have eqMat (m n p q : ℕ) (X : Matrix (Fin m) (Fin n) R) (Y : Matrix (Fin p) (Fin q) R)
        (hr : m = p) (hc : n = q) :
        OMA.S_mo_408148.Mat.mk m n X = OMA.S_mo_408148.Mat.mk p q Y := by
      subst p
      subst q
      rw [Subsingleton.elim X Y]
    unfold OMA.S_mo_408148.dsum
    apply eqMat
    · exact Nat.add_comm _ _
    · exact Nat.add_comm _ _
