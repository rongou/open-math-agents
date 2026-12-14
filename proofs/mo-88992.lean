import OMAStatements.S_mo_88992

namespace OMA.S_mo_88992

section GroupHelpers

private theorem dec_em (P : Prop) [Decidable P] : P ∨ ¬ P :=
  if h : P then Or.inl h else Or.inr h


private theorem kv_add_right_neg {k : KField} (V : KVec k) (a : V.Carrier) :
    V.add a (V.neg a) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private theorem kv_add_neg_cancel_right {k : KField} (V : KVec k) (a b : V.Carrier) :
    V.add (V.add a b) (V.neg b) = a := by
  rw [V.add_assoc, kv_add_right_neg, V.add_zero]

private theorem kv_neg_add_cancel_right {k : KField} (V : KVec k) (a b : V.Carrier) :
    V.add (V.add a (V.neg b)) b = a := by
  rw [V.add_assoc, V.add_left_neg, V.add_zero]

private theorem kv_add_left_cancel {k : KField} (V : KVec k) {a b c : V.Carrier}
    (h : V.add a b = V.add a c) : b = c := by
  have h1 := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private theorem kv_neg_unique {k : KField} (V : KVec k) {a b : V.Carrier}
    (h : V.add a b = V.zero) : b = V.neg a := by
  apply kv_add_left_cancel V (a := a)
  rw [h, kv_add_right_neg]

private theorem gAdd_zero_right {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (v : GradedVec G) : gAdd v gZero = v := by
  funext i
  exact (G i).add_zero (v i)

private theorem gAdd_assoc {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (a b c : GradedVec G) : gAdd (gAdd a b) c = gAdd a (gAdd b c) := by
  funext i
  exact (G i).add_assoc (a i) (b i) (c i)

private theorem gAdd_comm {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (a b : GradedVec G) : gAdd a b = gAdd b a := by
  funext i
  exact (G i).add_comm (a i) (b i)

private theorem gAdd_left_neg {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (a : GradedVec G) : gAdd (gNeg a) a = gZero := by
  funext i
  exact (G i).add_left_neg (a i)

private theorem gAdd_right_neg {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (a : GradedVec G) : gAdd a (gNeg a) = gZero := by
  funext i
  exact kv_add_right_neg (G i) (a i)

private theorem gAdd_neg_cancel_right {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (a b : GradedVec G) : gAdd (gAdd a b) (gNeg b) = a := by
  funext i
  exact kv_add_neg_cancel_right (G i) (a i) (b i)

private theorem gNeg_unique {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    {a b : GradedVec G} (h : gAdd a b = gZero) : b = gNeg a := by
  funext i
  exact kv_neg_unique (G i) (congrFun h i)

private theorem wNeg_unique {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    {a b : WVec G} (h : wAdd a b = wZero) : b = wNeg a := by
  funext j
  exact kv_neg_unique (G j.succ) (congrFun h j)

private def mZero {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k} : MVec G :=
  fun j => (G j.castSucc).zero

private def mAdd {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (u v : MVec G) : MVec G :=
  fun j => (G j.castSucc).add (u j) (v j)

private theorem inclM_zero {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k} :
    inclM (mZero (G := G)) = gZero := by
  funext i
  dsimp only [inclM, mZero, gZero]
  split
  · rfl
  · rfl

private theorem inclM_add {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (u v : MVec G) : inclM (mAdd u v) = gAdd (inclM u) (inclM v) := by
  funext i
  dsimp only [inclM, mAdd, gAdd]
  split
  · rfl
  · exact ((G i).add_zero (G i).zero).symm

private theorem shift_apply_zero {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) : z.apply gZero = gZero := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    exact (z.shift j).toLin.map_zero

private theorem shift_apply_add {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (u v : GradedVec G) :
    z.apply (gAdd u v) = gAdd (z.apply u) (z.apply v) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · exact ((G 0).add_zero (G 0).zero).symm
  · intro j
    exact (z.shift j).toLin.map_add (u j.castSucc) (v j.castSucc)

private theorem sliceOp_zero {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) :
    sliceOp z y gZero = gZero := by
  dsimp only [sliceOp]
  rw [shift_apply_zero, y.map_zero, gAdd_zero_right]

private theorem sliceOp_add {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (u v : GradedVec G) :
    sliceOp z y (gAdd u v) = gAdd (sliceOp z y u) (sliceOp z y v) := by
  dsimp only [sliceOp]
  rw [shift_apply_add, y.map_add]
  funext i
  dsimp only [gAdd]
  rw [(G i).add_assoc, (G i).add_assoc]
  apply congrArg ((G i).add _)
  rw [← (G i).add_assoc, (G i).add_comm ((z.apply v) i), (G i).add_assoc]

private theorem sliceOp_neg {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (v : GradedVec G) :
    sliceOp z y (gNeg v) = gNeg (sliceOp z y v) := by
  apply gNeg_unique
  rw [← sliceOp_add, gAdd_right_neg, sliceOp_zero]

private theorem projW_zero {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k} :
    projW (gZero (G := G)) = wZero :=
  rfl

private theorem projW_add {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (u v : GradedVec G) : projW (gAdd u v) = wAdd (projW u) (projW v) :=
  rfl

private theorem projW_neg {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (v : GradedVec G) : projW (gNeg v) = wNeg (projW v) :=
  rfl

end GroupHelpers

section Part1_TriangularInverse

/-- Update coordinate `j` of an `MVec G` to `val`. -/
private def mUpdate {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (u : MVec G) (j : Fin (m + 1)) (val : (G j.castSucc).Carrier) : MVec G :=
  fun i => if h : i = j then h ▸ val else u i

private theorem mUpdate_same {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (u : MVec G) (j : Fin (m + 1)) (val : (G j.castSucc).Carrier) :
    mUpdate u j val j = val := by
  dsimp only [mUpdate]
  rw [dif_pos rfl]

private theorem mUpdate_ne {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (u : MVec G) (j i : Fin (m + 1)) (val : (G j.castSucc).Carrier) (h : i ≠ j) :
    mUpdate u j val i = u i := by
  dsimp only [mUpdate]
  rw [dif_neg h]

/-- Top-down triangular back-substitution solving `projW (sliceOp z y (inclM u)) = w`
    on the top `s` coordinates `m + 1 - s ≤ j.val`. -/
private def solveStep {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (w : WVec G) :
    (s : Nat) → s ≤ m + 1 → MVec G
  | 0, _ => mZero
  | s + 1, hs =>
    let uPrev := solveStep z y w s (Nat.le_of_succ_le hs)
    let j : Fin (m + 1) := ⟨m - s, by omega⟩
    let rhs := (G j.succ).add (w j) ((G j.succ).neg (y.toFun (inclM uPrev) j.succ))
    mUpdate uPrev j ((z.shift j).invFun rhs)

private theorem solveStep_agree_above {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (w : WVec G)
    (s : Nat) (hs : s + 1 ≤ m + 1) (i : Fin (m + 1)) (hi : m - s < i.val) :
    solveStep z y w (s + 1) hs i = solveStep z y w s (Nat.le_of_succ_le hs) i := by
  dsimp only [solveStep]
  apply mUpdate_ne
  intro hEq
  have : i.val = m - s := congrArg Fin.val hEq
  omega

private theorem inclM_solveStep_agree_above {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (w : WVec G)
    (s : Nat) (hs : s + 1 ≤ m + 1) (i : Fin (m + 2)) (hi : m - s + 1 ≤ i.val) :
    inclM (solveStep z y w (s + 1) hs) i =
      inclM (solveStep z y w s (Nat.le_of_succ_le hs)) i := by
  dsimp only [inclM]
  split
  · rename_i hlt
    exact solveStep_agree_above z y w s hs ⟨i.val, hlt⟩ (by show m - s < i.val; omega)
  · rfl

private theorem projW_sliceOp_inclM_at {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (u : MVec G) (j : Fin (m + 1)) :
    projW (sliceOp z y (inclM u)) j =
      (G j.succ).add ((z.shift j).toLin.toFun (u j)) (y.toFun (inclM u) j.succ) := by
  dsimp only [projW, sliceOp, gAdd, ShiftNilpotent.apply, inclM]
  simp only [Fin.cases_succ]
  have hlt : j.castSucc.val < m + 1 := j.isLt
  rw [dif_pos hlt]
  rfl

private theorem solveStep_right_inv {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (w : WVec G) :
    ∀ (s : Nat) (hs : s ≤ m + 1) (j : Fin (m + 1)),
      m + 1 - s ≤ j.val →
      projW (sliceOp z y (inclM (solveStep z y w s hs))) j = w j
  | 0, _, j, hj => by
      have := j.isLt
      omega
  | s + 1, hs, j, hj => by
      have hPrev := solveStep_right_inv z y w s (Nat.le_of_succ_le hs)
      rcases dec_em (j.val = m - s) with hEq | hEq
      · have hjEq : j = ⟨m - s, by omega⟩ := Fin.ext hEq
        rw [hjEq]
        let j0 : Fin (m + 1) := ⟨m - s, by omega⟩
        change projW (sliceOp z y (inclM (solveStep z y w (s + 1) hs))) j0 = w j0
        rw [projW_sliceOp_inclM_at]
        have hDep : y.toFun (inclM (solveStep z y w (s + 1) hs)) j0.succ =
            y.toFun (inclM (solveStep z y w s (Nat.le_of_succ_le hs))) j0.succ := by
          apply y.filtration_dep
          intro i hi
          exact inclM_solveStep_agree_above z y w s hs i (by
            have : j0.succ.val = m - s + 1 := rfl
            omega)
        rw [hDep]
        dsimp only [solveStep]
        rw [mUpdate_same, (z.shift j0).right_inv, kv_neg_add_cancel_right]
      · have hGt : m - s < j.val := by omega
        have hGe : m + 1 - s ≤ j.val := by omega
        rw [projW_sliceOp_inclM_at]
        have hCoord : solveStep z y w (s + 1) hs j =
            solveStep z y w s (Nat.le_of_succ_le hs) j :=
          solveStep_agree_above z y w s hs j hGt
        have hDep : y.toFun (inclM (solveStep z y w (s + 1) hs)) j.succ =
            y.toFun (inclM (solveStep z y w s (Nat.le_of_succ_le hs))) j.succ := by
          apply y.filtration_dep
          intro i hi
          exact inclM_solveStep_agree_above z y w s hs i (by
            have : j.succ.val = j.val + 1 := rfl
            omega)
        rw [hCoord, hDep, ← projW_sliceOp_inclM_at]
        exact hPrev j hGe

private theorem solveStep_left_inv {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (u : MVec G) :
    ∀ (s : Nat) (hs : s ≤ m + 1) (j : Fin (m + 1)),
      m + 1 - s ≤ j.val →
      solveStep z y (projW (sliceOp z y (inclM u))) s hs j = u j
  | 0, _, j, hj => by
      have := j.isLt
      omega
  | s + 1, hs, j, hj => by
      have hPrev := solveStep_left_inv z y u s (Nat.le_of_succ_le hs)
      rcases dec_em (j.val = m - s) with hEq | hEq
      · have hjEq : j = ⟨m - s, by omega⟩ := Fin.ext hEq
        rw [hjEq]
        let j0 : Fin (m + 1) := ⟨m - s, by omega⟩
        change solveStep z y (projW (sliceOp z y (inclM u))) (s + 1) hs j0 = u j0
        dsimp only [solveStep]
        rw [mUpdate_same]
        have hDep :
            y.toFun (inclM (solveStep z y (projW (sliceOp z y (inclM u))) s
              (Nat.le_of_succ_le hs))) j0.succ =
            y.toFun (inclM u) j0.succ := by
          apply y.filtration_dep
          intro i hi
          dsimp only [inclM]
          split
          · rename_i hlt
            exact hPrev ⟨i.val, hlt⟩ (by
              show m + 1 - s ≤ i.val
              have : j0.succ.val = m - s + 1 := rfl
              omega)
          · rfl
        rw [hDep, projW_sliceOp_inclM_at, kv_add_neg_cancel_right, (z.shift j0).left_inv]
      · have hGt : m - s < j.val := by omega
        have hGe : m + 1 - s ≤ j.val := by omega
        rw [solveStep_agree_above z y _ s hs j hGt]
        exact hPrev j hGe

/-- Explicit constructive inverse of $p_W \circ (z_n + y)|_M : M \to W$. -/
private def invProjX {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (w : WVec G) : MVec G :=
  solveStep z y w (m + 1) (Nat.le_refl _)

private theorem invProjX_left_inv {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (u : MVec G) :
    invProjX z y (projW (sliceOp z y (inclM u))) = u := by
  funext j
  exact solveStep_left_inv z y u (m + 1) (Nat.le_refl _) j (by omega)

private theorem invProjX_right_inv {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (w : WVec G) :
    projW (sliceOp z y (inclM (invProjX z y w))) = w := by
  funext j
  exact solveStep_right_inv z y w (m + 1) (Nat.le_refl _) j (by omega)

private theorem invProjX_zero {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) :
    invProjX z y wZero = mZero := by
  have h : projW (sliceOp z y (inclM (mZero (G := G)))) = wZero := by
    rw [inclM_zero, sliceOp_zero, projW_zero]
  rw [← h, invProjX_left_inv]

private theorem invProjX_add {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (w1 w2 : WVec G) :
    invProjX z y (wAdd w1 w2) = mAdd (invProjX z y w1) (invProjX z y w2) := by
  have h : projW (sliceOp z y (inclM (mAdd (invProjX z y w1) (invProjX z y w2)))) =
      wAdd w1 w2 := by
    rw [inclM_add, sliceOp_add, projW_add, invProjX_right_inv, invProjX_right_inv]
  rw [← h, invProjX_left_inv]

end Part1_TriangularInverse

section Part2_CanonicalProjection

/-- Canonical inverse $\psi_x : W \xrightarrow{\sim} x(V)$ of $p_W|_{x(V)}$. -/
private def psiX {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) (w : WVec G) : GradedVec G :=
  sliceOp z x.pert (inclM (invProjX z x.pert w))

/-- Canonical induced endomorphism $\Phi(x) = p_W \circ x \circ \psi_x : W \to W$. -/
private def phiX {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) (w : WVec G) : WVec G :=
  projW (sliceOp z x.pert (psiX z x w))

private theorem psiX_mem_image {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) (w : WVec G) :
    ∃ v, sliceOp z x.pert v = psiX z x w :=
  ⟨inclM (invProjX z x.pert w), rfl⟩

private theorem projW_psiX {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) (w : WVec G) :
    projW (psiX z x w) = w :=
  invProjX_right_inv z x.pert w

private theorem psiX_projW_sliceOp {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) (v : GradedVec G) :
    psiX z x (projW (sliceOp z x.pert v)) = sliceOp z x.pert v := by
  rcases x.image_from_M v with ⟨u, hu⟩
  rw [hu]
  dsimp only [psiX]
  rw [invProjX_left_inv]

private theorem sliceOp_psiX {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) (w : WVec G) :
    sliceOp z x.pert (psiX z x w) = psiX z x (phiX z x w) :=
  (psiX_projW_sliceOp z x (psiX z x w)).symm

private theorem projW_sliceOp_sq {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) (v : GradedVec G) :
    projW (sliceOp z x.pert (sliceOp z x.pert v)) =
      phiX z x (projW (sliceOp z x.pert v)) := by
  dsimp only [phiX]
  rw [psiX_projW_sliceOp]

private theorem psiX_zero {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) :
    psiX z x wZero = gZero := by
  dsimp only [psiX]
  rw [invProjX_zero, inclM_zero, sliceOp_zero]

private theorem psiX_add {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) (w1 w2 : WVec G) :
    psiX z x (wAdd w1 w2) = gAdd (psiX z x w1) (psiX z x w2) := by
  dsimp only [psiX]
  rw [invProjX_add, inclM_add, sliceOp_add]

private theorem psiX_neg {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z) (w : WVec G) :
    psiX z x (wNeg w) = gNeg (psiX z x w) := by
  apply gNeg_unique
  rw [← psiX_add]
  have hw : wAdd w (wNeg w) = wZero := by
    funext j
    exact kv_add_right_neg (G j.succ) (w j)
  rw [hw, psiX_zero]

private theorem psiX_at_zero_pert {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z)
    (hy : ∀ v, x.pert.toFun v = gZero) (w : WVec G) :
    psiX z x w = inclW w := by
  funext i
  refine Fin.cases ?_ ?_ i
  · dsimp only [psiX, sliceOp, gAdd, inclW]
    rw [hy]
    exact (G 0).add_zero (G 0).zero
  · intro j
    exact congrFun (projW_psiX z x w) j

private theorem phiX_at_zero_pert {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z)
    (hy : ∀ v, x.pert.toFun v = gZero) (w : WVec G) :
    phiX z x w = z.applyW w := by
  dsimp only [phiX, ShiftNilpotent.applyW, sliceOp]
  rw [psiX_at_zero_pert z x hy w, hy, gAdd_zero_right]

end Part2_CanonicalProjection

section Part3_FlagFiberEquiv

private def fwdFlag {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z)
    {n kk : Nat} {hk1 : 1 ≤ kk} {hk2 : kk ≤ 2 * n - 1}
    (F : PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2) :
    FullFlagFiber wZero wAdd wNeg (phiX z x) n where
  sub j hj w :=
    if h : j ≤ kk - 1 then
      F.sub j (by omega) (by omega) (psiX z x w)
    else
      ∃ v, F.sub (j + 2) (by omega) (by omega) v ∧ sliceOp z x.pert v = psiX z x w
  sub_zero j hj := by
    rcases dec_em (j ≤ kk - 1) with h | h
    · rw [dif_pos h, psiX_zero]
      exact F.sub_zero j (by omega) (by omega)
    · rw [dif_neg h]
      exact ⟨gZero, F.sub_zero (j + 2) (by omega) (by omega),
        by rw [sliceOp_zero, psiX_zero]⟩
  sub_add j hj w1 w2 h1 h2 := by
    rcases dec_em (j ≤ kk - 1) with h | h
    · rw [dif_pos h] at h1 h2 ⊢
      rw [psiX_add]
      exact F.sub_add j (by omega) (by omega) _ _ h1 h2
    · rw [dif_neg h] at h1 h2 ⊢
      rcases h1 with ⟨v1, hv1, hx1⟩
      rcases h2 with ⟨v2, hv2, hx2⟩
      refine ⟨gAdd v1 v2, F.sub_add (j + 2) (by omega) (by omega) v1 v2 hv1 hv2, ?_⟩
      rw [sliceOp_add, hx1, hx2, psiX_add]
  sub_neg j hj w hw := by
    rcases dec_em (j ≤ kk - 1) with h | h
    · rw [dif_pos h] at hw ⊢
      rw [psiX_neg]
      exact F.sub_neg j (by omega) (by omega) _ hw
    · rw [dif_neg h] at hw ⊢
      rcases hw with ⟨v, hv, hx⟩
      refine ⟨gNeg v, F.sub_neg (j + 2) (by omega) (by omega) v hv, ?_⟩
      rw [sliceOp_neg, hx, psiX_neg]
  bot_eq w := by
    have h0 : 0 ≤ kk - 1 := Nat.zero_le _
    rw [dif_pos h0]
    constructor
    · intro hw
      have hpsi : psiX z x w = gZero := (F.bot_eq (psiX z x w)).mp hw
      have := congrArg projW hpsi
      rw [projW_psiX, projW_zero] at this
      exact this
    · intro hw
      rw [hw, psiX_zero]
      exact F.sub_zero 0 (Nat.zero_le _) (Nat.ne_of_lt hk1)
  top_eq w := by
    rcases dec_em (2 * n - 2 ≤ kk - 1) with h | h
    · rw [dif_pos h]
      have hEq : 2 * n - 2 = kk - 1 := by omega
      have hEq2 : kk + 1 = 2 * n := by omega
      rcases psiX_mem_image z x w with ⟨v, hv⟩
      have hkm1 : F.sub (kk - 1) (by omega) (by omega) (psiX z x w) := by
        rw [F.x_kp1_eq_km1]
        refine ⟨v, ?_, hv⟩
        have htop := F.top_eq v
        exact F.mono (2 * n) (kk + 1) (Nat.le_refl _) (by omega) (by omega) (by omega)
          (by omega) v htop
      exact F.mono (kk - 1) (2 * n - 2) (by omega) (by omega) (by omega) (by omega)
        (by omega) (psiX z x w) hkm1
    · rw [dif_neg h]
      rcases psiX_mem_image z x w with ⟨v, hv⟩
      refine ⟨v, ?_, hv⟩
      exact F.mono (2 * n) (2 * n - 2 + 2) (Nat.le_refl _) (by omega) (by omega) (by omega)
        (by omega) v (F.top_eq v)
  mono i j hi hj hij w hw := by
    rcases dec_em (i ≤ kk - 1) with hi1 | hi1
    · rw [dif_pos hi1] at hw
      rcases dec_em (j ≤ kk - 1) with hj1 | hj1
      · rw [dif_pos hj1]
        exact F.mono i j (by omega) (by omega) (by omega) (by omega) hij _ hw
      · rw [dif_neg hj1]
        have hkm1 : F.sub (kk - 1) (by omega) (by omega) (psiX z x w) :=
          F.mono i (kk - 1) (by omega) (by omega) (by omega) (by omega) hi1 _ hw
        rcases (F.x_kp1_eq_km1 (psiX z x w)).mp hkm1 with ⟨v, hv, hxv⟩
        exact ⟨v, F.mono (kk + 1) (j + 2) (by omega) (by omega) (by omega) (by omega)
          (by omega) v hv, hxv⟩
    · rw [dif_neg hi1] at hw
      have hj1 : ¬ j ≤ kk - 1 := by omega
      rw [dif_neg hj1]
      rcases hw with ⟨v, hv, hxv⟩
      exact ⟨v, F.mono (i + 2) (j + 2) (by omega) (by omega) (by omega) (by omega)
        (by omega) v hv, hxv⟩
  x_step j hj hj0 w hw := by
    rcases dec_em (j ≤ kk - 1) with hj1 | hj1
    · rw [dif_pos hj1] at hw
      have hjm : j - 1 ≤ kk - 1 := by omega
      rw [dif_pos hjm, ← sliceOp_psiX]
      exact F.x_step j (by omega) (by omega) (by omega) hj0 _ hw
    · rw [dif_neg hj1] at hw
      rcases hw with ⟨v, hv, hxv⟩
      rcases dec_em (j = kk) with hjk | hjk
      · have hjm : j - 1 ≤ kk - 1 := by omega
        rw [dif_pos hjm, ← sliceOp_psiX]
        have hstep := F.x_step (j + 2) (by omega) (by omega) (by omega) (by omega) v hv
        have hkp1 : F.sub (kk + 1) (by omega) (by omega) (psiX z x w) := by
          rw [← hxv]
          exact F.mono (j + 2 - 1) (kk + 1) (by omega) (by omega) (by omega) (by omega)
            (by omega) _ hstep
        have hkm1 : F.sub (kk - 1) (by omega) (by omega) (sliceOp z x.pert (psiX z x w)) :=
          (F.x_kp1_eq_km1 _).mpr ⟨psiX z x w, hkp1, rfl⟩
        exact F.mono (kk - 1) (j - 1) (by omega) (by omega) (by omega) (by omega)
          (by omega) _ hkm1
      · have hjm : ¬ j - 1 ≤ kk - 1 := by omega
        rw [dif_neg hjm]
        refine ⟨sliceOp z x.pert v, ?_, ?_⟩
        · have hstep := F.x_step (j + 2) (by omega) (by omega) (by omega) (by omega) v hv
          exact F.mono (j + 2 - 1) (j - 1 + 2) (by omega) (by omega) (by omega) (by omega)
            (by omega) _ hstep
        · rw [hxv, sliceOp_psiX]

private def bwdFlag {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z)
    {n kk : Nat} {hk1 : 1 ≤ kk} {hk2 : kk ≤ 2 * n - 1}
    (E : FullFlagFiber wZero wAdd wNeg (phiX z x) n) :
    PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2 where
  sub i hi hne v :=
    if h : i < kk then
      E.sub i (by omega) (projW v) ∧ psiX z x (projW v) = v
    else
      E.sub (i - 2) (by omega) (projW (sliceOp z x.pert v))
  sub_zero i hi hne := by
    rcases dec_em (i < kk) with h | h
    · rw [dif_pos h]
      exact ⟨E.sub_zero i (by omega), by rw [projW_zero, psiX_zero]⟩
    · rw [dif_neg h, sliceOp_zero, projW_zero]
      exact E.sub_zero (i - 2) (by omega)
  sub_add i hi hne u v hu hv := by
    rcases dec_em (i < kk) with h | h
    · rw [dif_pos h] at hu hv ⊢
      refine ⟨E.sub_add i (by omega) _ _ hu.1 hv.1, ?_⟩
      rw [projW_add, psiX_add, hu.2, hv.2]
    · rw [dif_neg h] at hu hv ⊢
      rw [sliceOp_add, projW_add]
      exact E.sub_add (i - 2) (by omega) _ _ hu hv
  sub_neg i hi hne v hv := by
    rcases dec_em (i < kk) with h | h
    · rw [dif_pos h] at hv ⊢
      refine ⟨E.sub_neg i (by omega) _ hv.1, ?_⟩
      rw [projW_neg, psiX_neg, hv.2]
    · rw [dif_neg h] at hv ⊢
      rw [sliceOp_neg, projW_neg]
      exact E.sub_neg (i - 2) (by omega) _ hv
  bot_eq v := by
    have h0 : 0 < kk := by omega
    rw [dif_pos h0]
    constructor
    · rintro ⟨hsub, hpsi⟩
      have hw : projW v = wZero := (E.bot_eq (projW v)).mp hsub
      rw [← hpsi, hw, psiX_zero]
    · intro hv
      rw [hv, projW_zero, psiX_zero]
      exact ⟨E.sub_zero 0 (Nat.zero_le _), rfl⟩
  top_eq v := by
    have htop : ¬ 2 * n < kk := by omega
    rw [dif_neg htop]
    exact E.top_eq (projW (sliceOp z x.pert v))
  mono i j hi hj hni hnj hij v hv := by
    rcases dec_em (i < kk) with hi1 | hi1
    · rw [dif_pos hi1] at hv
      rcases dec_em (j < kk) with hj1 | hj1
      · rw [dif_pos hj1]
        exact ⟨E.mono i j (by omega) (by omega) hij _ hv.1, hv.2⟩
      · rw [dif_neg hj1]
        have hstep : E.sub (i - 1) (by omega) (phiX z x (projW v)) ∨ i = 0 := by
          rcases dec_em (i = 0) with hi0 | hi0
          · exact Or.inr hi0
          · exact Or.inl (E.x_step i (by omega) (by omega) _ hv.1)
        have hxv : projW (sliceOp z x.pert v) = phiX z x (projW v) :=
          congrArg (fun u => projW (sliceOp z x.pert u)) hv.2.symm
        rw [hxv]
        cases hstep with
        | inl h1 =>
          exact E.mono (i - 1) (j - 2) (by omega) (by omega) (by omega) _ h1
        | inr hi0 =>
          subst hi0
          have hw0 : projW v = wZero := (E.bot_eq _).mp hv.1
          rw [hw0]
          have hphi0 : phiX z x wZero = wZero := by
            dsimp only [phiX]
            rw [psiX_zero, sliceOp_zero, projW_zero]
          rw [hphi0]
          exact E.sub_zero (j - 2) (by omega)
    · rw [dif_neg hi1] at hv
      have hj1 : ¬ j < kk := by omega
      rw [dif_neg hj1]
      exact E.mono (i - 2) (j - 2) (by omega) (by omega) (by omega) _ hv
  ker_in_kp1 v hv := by
    have hgt : ¬ kk + 1 < kk := by omega
    rw [dif_neg hgt, hv, projW_zero]
    exact E.sub_zero (kk + 1 - 2) (by omega)
  x_kp1_eq_km1 w := by
    have hlt : kk - 1 < kk := by omega
    have hgt : ¬ kk + 1 < kk := by omega
    rw [dif_pos hlt]
    constructor
    · rintro ⟨hw, hpsi⟩
      rcases psiX_mem_image z x (projW w) with ⟨v, hv⟩
      refine ⟨v, ?_, by rw [hv, hpsi]⟩
      rw [dif_neg hgt, hv, projW_psiX]
      exact E.mono (kk - 1) (kk + 1 - 2) (by omega) (by omega) (by omega) _ hw
    · rintro ⟨v, hv, hxv⟩
      rw [dif_neg hgt] at hv
      subst hxv
      refine ⟨E.mono (kk + 1 - 2) (kk - 1) (by omega) (by omega) (by omega) _ hv,
        psiX_projW_sliceOp z x v⟩
  x_step i hi hni hni1 hi0 v hv := by
    rcases dec_em (i < kk) with hi1 | hi1
    · rw [dif_pos hi1] at hv
      have him : i - 1 < kk := by omega
      rw [dif_pos him]
      have hxv : projW (sliceOp z x.pert v) = phiX z x (projW v) :=
        congrArg (fun u => projW (sliceOp z x.pert u)) hv.2.symm
      refine ⟨?_, psiX_projW_sliceOp z x v⟩
      rw [hxv]
      exact E.x_step i (by omega) hi0 _ hv.1
    · rw [dif_neg hi1] at hv
      have him : ¬ i - 1 < kk := by omega
      rw [dif_neg him, projW_sliceOp_sq]
      have hstep := E.x_step (i - 2) (by omega) (by omega) _ hv
      exact E.mono (i - 2 - 1) (i - 1 - 2) (by omega) (by omega) (by omega) _ hstep

private theorem fwd_bwd_flag {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z)
    {n kk : Nat} {hk1 : 1 ≤ kk} {hk2 : kk ≤ 2 * n - 1}
    (E : FullFlagFiber wZero wAdd wNeg (phiX z x) n) :
    fwdFlag z x (bwdFlag z x (hk1 := hk1) (hk2 := hk2) E) = E := by
  cases E with
  | mk subE sz sa sn sb st sm sx =>
    dsimp only [fwdFlag, bwdFlag]
    congr 1
    funext j hj w
    apply propext
    rcases dec_em (j ≤ kk - 1) with h | h
    · rw [dif_pos h, dif_pos (by omega : j < kk), projW_psiX]
      exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, rfl⟩⟩
    · rw [dif_neg h]
      have hgt : ¬ j + 2 < kk := by omega
      constructor
      · rintro ⟨v, hv, hxv⟩
        rw [dif_neg hgt, hxv, projW_psiX] at hv
        exact sm (j + 2 - 2) j (by omega) hj (by omega) w hv
      · intro hw
        rcases psiX_mem_image z x w with ⟨v, hv⟩
        refine ⟨v, ?_, hv⟩
        rw [dif_neg hgt, hv, projW_psiX]
        exact sm j (j + 2 - 2) hj (by omega) (by omega) w hw

private theorem bwd_fwd_flag {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (x : TransverseSliceElem z)
    {n kk : Nat} {hk1 : 1 ≤ kk} {hk2 : kk ≤ 2 * n - 1}
    (F : PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2) :
    bwdFlag z x (fwdFlag z x F) = F := by
  cases F with
  | mk subF sz sa sn sb st sm sker sxk sx =>
    dsimp only [bwdFlag, fwdFlag]
    congr 1
    funext i hi hne v
    apply propext
    rcases dec_em (i < kk) with h | h
    · rw [dif_pos h, dif_pos (by omega : i ≤ kk - 1)]
      constructor
      · rintro ⟨hsub, hpsi⟩
        rw [hpsi] at hsub
        exact hsub
      · intro hv
        have hkm1 : subF (kk - 1) (by omega) (by omega) v :=
          sm i (kk - 1) hi (by omega) hne (by omega) (by omega) v hv
        rcases (sxk v).mp hkm1 with ⟨u, _, hxu⟩
        have hpsi : psiX z x (projW v) = v := by
          rw [← hxu, psiX_projW_sliceOp]
        exact ⟨by rw [hpsi]; exact hv, hpsi⟩
    · rw [dif_neg h]
      rcases dec_em (i - 2 ≤ kk - 1) with hi1 | hi1
      · rw [dif_pos hi1, psiX_projW_sliceOp]
        have hiEq : i = kk + 1 := by omega
        constructor
        · intro hxv
          have hkm1 : subF (kk - 1) (by omega) (by omega) (sliceOp z x.pert v) :=
            sm (i - 2) (kk - 1) (by omega) (by omega) (by omega) (by omega) (by omega) _ hxv
          rcases (sxk (sliceOp z x.pert v)).mp hkm1 with ⟨u, hu, hxu⟩
          have hdiff0 : sliceOp z x.pert (gAdd v (gNeg u)) = gZero := by
            rw [sliceOp_add, sliceOp_neg, hxu, gAdd_right_neg]
          have hdiff : subF (kk + 1) (by omega) (by omega) (gAdd v (gNeg u)) :=
            sker _ hdiff0
          have hvkp1 : subF (kk + 1) (by omega) (by omega) v := by
            have hsum := sa (kk + 1) (by omega) (by omega) _ _ hdiff hu
            have hEq : gAdd (gAdd v (gNeg u)) u = v := by
              funext idx
              exact kv_neg_add_cancel_right (G idx) (v idx) (u idx)
            rw [hEq] at hsum
            exact hsum
          exact sm (kk + 1) i (by omega) hi (by omega) hne (by omega) v hvkp1
        · intro hv
          have hvkp1 : subF (kk + 1) (by omega) (by omega) v :=
            sm i (kk + 1) hi (by omega) hne (by omega) (by omega) v hv
          have hkm1 : subF (kk - 1) (by omega) (by omega) (sliceOp z x.pert v) :=
            (sxk _).mpr ⟨v, hvkp1, rfl⟩
          exact sm (kk - 1) (i - 2) (by omega) (by omega) (by omega) (by omega) (by omega) _ hkm1
      · rw [dif_neg hi1]
        constructor
        · rintro ⟨u, hu, hxu⟩
          rw [psiX_projW_sliceOp] at hxu
          have hdiff0 : sliceOp z x.pert (gAdd v (gNeg u)) = gZero := by
            rw [sliceOp_add, sliceOp_neg, hxu, gAdd_right_neg]
          have hdiff : subF i hi hne (gAdd v (gNeg u)) :=
            sm (kk + 1) i (by omega) hi (by omega) hne (by omega) _ (sker _ hdiff0)
          have hui : subF i hi hne u :=
            sm (i - 2 + 2) i (by omega) hi (by omega) hne (by omega) u hu
          have hsum := sa i hi hne _ _ hdiff hui
          have hEq : gAdd (gAdd v (gNeg u)) u = v := by
            funext idx
            exact kv_neg_add_cancel_right (G idx) (v idx) (u idx)
          rw [hEq] at hsum
          exact hsum
        · intro hv
          refine ⟨v, sm i (i - 2 + 2) hi (by omega) hne (by omega) (by omega) v hv, ?_⟩
          exact (psiX_projW_sliceOp z x v).symm

/-- Global patched equivalence $\Sigma x, \pi_k^{-1}(x) \simeq \Sigma x, \pi^{-1}(\Phi(x))$. -/
private def globalFlagEquiv {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (n kk : Nat) (hk1 : 1 ≤ kk) (hk2 : kk ≤ 2 * n - 1) :
    (Σ x : TransverseSliceElem z,
        PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2) ≃
    (Σ x : TransverseSliceElem z,
        FullFlagFiber wZero wAdd wNeg (phiX z x) n) where
  toFun p := ⟨p.1, fwdFlag z p.1 p.2⟩
  invFun q := ⟨q.1, bwdFlag z q.1 q.2⟩
  left_inv p := by
    cases p with
    | mk x F =>
      dsimp only
      rw [bwd_fwd_flag z x F]
  right_inv q := by
    cases q with
    | mk x E =>
      dsimp only
      rw [fwd_bwd_flag z x E]

end Part3_FlagFiberEquiv

section Part4_Gl4F5Witness

private def z2F5 (v : F5Vec4) : F5Vec4 :=
  ((0, 0), (v.1.1, v.1.2))

private def f2F5 (v : F5Vec4) : F5Vec4 :=
  ((v.2.1, v.2.2), (0, 0))

private def h2F5 (v : F5Vec4) : F5Vec4 :=
  ((-v.1.1, -v.1.2), (v.2.1, v.2.2))

private def yPosF5 (v : F5Vec4) : F5Vec4 :=
  ((v.1.2, 0), (v.2.2, 0))

private def xPosF5 (v : F5Vec4) : F5Vec4 :=
  ((v.1.2, 0), (v.1.1 + v.2.2, v.1.2))

private def phiPosF5 (w : F5Vec2) : F5Vec2 :=
  (2 * w.2, 0)

private def yBadF5 (v : F5Vec4) : F5Vec4 :=
  ((v.2.1, v.2.2), (0, 0))

private def xBadF5 (v : F5Vec4) : F5Vec4 :=
  ((v.2.1, v.2.2), (v.1.1, v.1.2))

private theorem f5_comm_hz (a b c d : Fin 5) :
    f5Comm h2F5 z2F5 ((a, b), (c, d)) =
      let r := z2F5 ((a, b), (c, d))
      ((2 * r.1.1, 2 * r.1.2), (2 * r.2.1, 2 * r.2.2)) := by
  revert a b c d; decide

private theorem f5_comm_hf (a b c d : Fin 5) :
    f5Comm h2F5 f2F5 ((a, b), (c, d)) =
      let r := f2F5 ((a, b), (c, d))
      ((-2 * r.1.1, -2 * r.1.2), (-2 * r.2.1, -2 * r.2.2)) := by
  revert a b c d; decide

private theorem f5_comm_zf (a b c d : Fin 5) :
    f5Comm z2F5 f2F5 ((a, b), (c, d)) = h2F5 ((a, b), (c, d)) := by
  revert a b c d; decide

private theorem f5_comm_fyPos (a b c d : Fin 5) :
    f5Comm f2F5 yPosF5 ((a, b), (c, d)) = ((0, 0), (0, 0)) := by
  revert a b c d; decide

private theorem f5_xPos_eq (a b c d : Fin 5) :
    xPosF5 ((a, b), (c, d)) =
      let u := z2F5 ((a, b), (c, d))
      let w := yPosF5 ((a, b), (c, d))
      ((u.1.1 + w.1.1, u.1.2 + w.1.2), (u.2.1 + w.2.1, u.2.2 + w.2.2)) := by
  revert a b c d; decide

private theorem f5_xPos_transverse (a b c d : Fin 5)
    (h : (xPosF5 ((a, b), (c, d))).2 = (0, 0)) :
    xPosF5 ((a, b), (c, d)) = ((0, 0), (0, 0)) := by
  revert a b c d h; decide

private theorem f5_xPos_intertwine (a b c d : Fin 5) :
    (xPosF5 (xPosF5 ((a, b), (c, d)))).2 = phiPosF5 (xPosF5 ((a, b), (c, d))).2 := by
  revert a b c d; decide

private theorem f5_phiPos_sq (w1 w2 : Fin 5) :
    phiPosF5 (phiPosF5 (w1, w2)) = (0, 0) := by
  revert w1 w2; decide

private theorem f5_comm_fyBad (a b c d : Fin 5) :
    f5Comm f2F5 yBadF5 ((a, b), (c, d)) = ((0, 0), (0, 0)) := by
  revert a b c d; decide

private theorem f5_xBad_eq (a b c d : Fin 5) :
    xBadF5 ((a, b), (c, d)) =
      let u := z2F5 ((a, b), (c, d))
      let w := yBadF5 ((a, b), (c, d))
      ((u.1.1 + w.1.1, u.1.2 + w.1.2), (u.2.1 + w.2.1, u.2.2 + w.2.2)) := by
  revert a b c d; decide

private theorem f5_xBad_inj (a b c d : Fin 5)
    (h : xBadF5 ((a, b), (c, d)) = ((0, 0), (0, 0))) :
    ((a, b), (c, d)) = ((0, 0), (0, 0)) := by
  revert a b c d h; decide

private theorem gl4_f5_witness_part4 :
    ∃ (z2 h2 f2 yPos xPos yBad xBad : F5Vec4 → F5Vec4)
      (phiPos : F5Vec2 → F5Vec2) (vBad : F5Vec4),
      (∀ v, f5Comm h2 z2 v = let r := z2 v; ((2 * r.1.1, 2 * r.1.2), (2 * r.2.1, 2 * r.2.2))) ∧
      (∀ v, f5Comm h2 f2 v = let r := f2 v; ((-2 * r.1.1, -2 * r.1.2), (-2 * r.2.1, -2 * r.2.2))) ∧
      (∀ v, f5Comm z2 f2 v = h2 v) ∧
      (∀ v, f5Comm f2 yPos v = ((0, 0), (0, 0))) ∧
      (∃ v, yPos v ≠ ((0, 0), (0, 0))) ∧
      (∀ v, xPos v = let a := z2 v; let b := yPos v;
        ((a.1.1 + b.1.1, a.1.2 + b.1.2), (a.2.1 + b.2.1, a.2.2 + b.2.2))) ∧
      (∀ v, (xPos v).2 = (0, 0) → xPos v = ((0, 0), (0, 0))) ∧
      (∀ v, (xPos (xPos v)).2 = phiPos (xPos v).2) ∧
      (∃ w, phiPos w ≠ (0, 0)) ∧
      (∀ w, phiPos (phiPos w) = (0, 0)) ∧
      (∀ v, f5Comm f2 yBad v = ((0, 0), (0, 0))) ∧
      (∀ v, xBad v = let a := z2 v; let b := yBad v;
        ((a.1.1 + b.1.1, a.1.2 + b.1.2), (a.2.1 + b.2.1, a.2.2 + b.2.2))) ∧
      xBad vBad ≠ ((0, 0), (0, 0)) ∧
      (xBad vBad).2 = (0, 0) ∧
      (∀ v, xBad v = ((0, 0), (0, 0)) → v = ((0, 0), (0, 0))) := by
  refine ⟨z2F5, h2F5, f2F5, yPosF5, xPosF5, yBadF5, xBadF5, phiPosF5,
    ((0, 0), (1, 0)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact f5_comm_hz a b c d
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact f5_comm_hf a b c d
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact f5_comm_zf a b c d
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact f5_comm_fyPos a b c d
  · exact ⟨((0, 1), (0, 0)), by decide⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact f5_xPos_eq a b c d
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h; exact f5_xPos_transverse a b c d h
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact f5_xPos_intertwine a b c d
  · exact ⟨(0, 1), by decide⟩
  · rintro ⟨w1, w2⟩; exact f5_phiPos_sq w1 w2
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact f5_comm_fyBad a b c d
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; exact f5_xBad_eq a b c d
  · decide
  · decide
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h; exact f5_xBad_inj a b c d h

end Part4_Gl4F5Witness

end OMA.S_mo_88992

open OMA.S_mo_88992 in
theorem OMA.solution : type_of% @OMA.S_mo_88992.main :=
  ⟨fun _ _ _ z y =>
      ⟨invProjX z y, invProjX_left_inv z y, invProjX_right_inv z y⟩,
   fun _ _ _ z x =>
      ⟨psiX z x, phiX z x,
       psiX_mem_image z x, projW_psiX z x, psiX_projW_sliceOp z x,
       sliceOp_psiX z x, projW_sliceOp_sq z x,
       fun hy => ⟨psiX_at_zero_pert z x hy, phiX_at_zero_pert z x hy⟩⟩,
   fun _ _ _ z n kk hk1 hk2 =>
      ⟨phiX z, fun x hy => phiX_at_zero_pert z x hy,
       ⟨globalFlagEquiv z n kk hk1 hk2⟩⟩,
   gl4_f5_witness_part4⟩
