import OMAStatements.S_mo_81983

namespace OMA.S_mo_81983

-- ============================================================================
-- 1. Picard Groupoid Cancellation & Rearrangement Helpers
-- ============================================================================

-- (X ⊗ A*) ⊗ ((A ⊗ Y) ⊗ Z)  ~>  (X ⊗ Y) ⊗ Z
private def cancelLeftDual (P : PicGroupoid) (X A Y Z : P.Obj) :
    P.Iso (P.tensor (P.tensor X (P.dual A)) (P.tensor (P.tensor A Y) Z))
          (P.tensor (P.tensor X Y) Z) :=
  let s1 := P.inv (P.assoc (P.tensor X (P.dual A)) (P.tensor A Y) Z)
  let s2 := P.tensorIso (P.assoc X (P.dual A) (P.tensor A Y)) (P.id Z)
  let s3 := P.tensorIso (P.tensorIso (P.id X) (P.inv (P.assoc (P.dual A) A Y))) (P.id Z)
  let s4 := P.tensorIso (P.tensorIso (P.id X) (P.tensorIso (P.evalL A) (P.id Y))) (P.id Z)
  let s5 := P.tensorIso (P.tensorIso (P.id X) (P.unitL Y)) (P.id Z)
  P.comp s1 (P.comp s2 (P.comp s3 (P.comp s4 s5)))

-- (X ⊗ A) ⊗ ((A* ⊗ Y) ⊗ Z)  ~>  (X ⊗ Y) ⊗ Z
private def cancelRightDual (P : PicGroupoid) (X A Y Z : P.Obj) :
    P.Iso (P.tensor (P.tensor X A) (P.tensor (P.tensor (P.dual A) Y) Z))
          (P.tensor (P.tensor X Y) Z) :=
  let s1 := P.inv (P.assoc (P.tensor X A) (P.tensor (P.dual A) Y) Z)
  let s2 := P.tensorIso (P.assoc X A (P.tensor (P.dual A) Y)) (P.id Z)
  let s3 := P.tensorIso (P.tensorIso (P.id X) (P.inv (P.assoc A (P.dual A) Y))) (P.id Z)
  let s4 := P.tensorIso (P.tensorIso (P.id X) (P.tensorIso (P.evalR A) (P.id Y))) (P.id Z)
  let s5 := P.tensorIso (P.tensorIso (P.id X) (P.unitL Y)) (P.id Z)
  P.comp s1 (P.comp s2 (P.comp s3 (P.comp s4 s5)))

-- ============================================================================
-- 2. Part 1: Knudsen-Mumford Stupid-Filtration Theorem
-- ============================================================================

private def filtration_iso_iterTensor (D : DetSystem) :
    ∀ (n : Nat) (K : D.Obj) (gr : Fin n → D.Obj),
      FinFiltration D K n gr →
      D.P.Iso (D.det K) (iterTensor D.P n (fun i => D.det (gr i)))
  | 0, K, _, fil => by
    have hK : K = D.zero := fil.F_zero.symm.trans fil.F_top
    rw [hK]
    exact D.det_zero
  | n + 1, K, gr, fil => by
    let F1 := fil.F ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
    let filTail : FinFiltration D F1 n (fun i => gr i.succ) :=
      { F := fun i => fil.F i.succ
        F_zero := rfl
        F_top := fil.F_top
        tri_step := fun i => fil.tri_step i.succ }
    have hstep0 : D.Triangle F1 K (gr ⟨0, Nat.zero_lt_succ n⟩) := by
      have h := fil.tri_step ⟨0, Nat.zero_lt_succ n⟩
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := rfl
      have h1 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).succ = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ := rfl
      rw [h0, h1, fil.F_zero] at h
      exact h
    exact D.P.comp (D.det_tri hstep0)
      (D.P.tensorIso (filtration_iso_iterTensor D n F1 (fun i => gr i.succ) filTail) (D.P.id _))

private def det_iterOplus_iso (D : DetSystem) :
    ∀ (n : Nat) (gr : Fin n → D.Obj),
      D.P.Iso (D.det (iterOplus D n gr)) (iterTensor D.P n (fun i => D.det (gr i)))
  | 0, _ => D.det_zero
  | n + 1, gr =>
    D.P.comp (D.det_tri (D.tri_oplus _ _))
      (D.P.tensorIso (det_iterOplus_iso D n (fun i => gr i.succ)) (D.P.id _))

private lemma part1_stupid_filtration :
    ∀ (D : DetSystem) (K : D.Obj) (n : Nat) (gr : Fin n → D.Obj),
      FinFiltration D K n gr →
      Nonempty (D.P.Iso (D.det K) (iterTensor D.P n (fun i => D.det (gr i)))) ∧
      Nonempty (D.P.Iso (D.det K) (D.det (iterOplus D n gr))) := by
  intro D K n gr fil
  have h1 := filtration_iso_iterTensor D n K gr fil
  have h2 := det_iterOplus_iso D n gr
  exact ⟨⟨h1⟩, ⟨D.P.comp h1 (D.P.inv h2)⟩⟩

-- ============================================================================
-- 3. Part 2: Cohomological Telescoping Theorem
-- ============================================================================

private def sgnPrev (P : PicGroupoid) (k : Nat) (A : P.Obj) : P.Obj :=
  if k % 2 = 1 then A else P.dual A

private def sgnPrev_zero_iso (D : DetSystem) (k : Nat) :
    D.P.Iso (sgnPrev D.P k (D.det D.zero)) D.P.unit := by
  unfold sgnPrev
  split
  · exact D.det_zero
  · exact D.P.comp (D.P.dualIso D.det_zero) D.P.dualUnit

private def telescopeStep (D : DetSystem) (n : Nat) (cd : BoundedCohomologyData D n) :
    ∀ (k : Nat) (hk : k ≤ n),
      D.P.Iso
        (D.P.tensor
          (altTensor D.P k (fun i => D.det (cd.H ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)))
          (sgnPrev D.P k (D.det (cd.B ⟨k, Nat.lt_succ_of_le hk⟩))))
        (altTensor D.P k (fun i => D.det (cd.C ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)))
  | 0, _ => by
    change D.P.Iso (D.P.tensor D.P.unit (sgnPrev D.P 0 (D.det (cd.B ⟨0, Nat.zero_lt_succ n⟩)))) D.P.unit
    rw [cd.B_zero]
    exact D.P.comp (D.P.unitL _) (sgnPrev_zero_iso D 0)
  | k + 1, hk => by
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    have hlt : k < n := hk
    let i : Fin n := ⟨k, hlt⟩
    let ih := telescopeStep D n cd k hk'
    have hCZB : D.P.Iso (D.det (cd.C i)) (D.P.tensor (D.det (cd.Z i)) (D.det (cd.B i.succ))) :=
      D.det_tri (cd.tri_CZB i)
    have hBZH : D.P.Iso (D.det (cd.Z i)) (D.P.tensor (D.det (cd.B i.castSucc)) (D.det (cd.H i))) :=
      D.det_tri (cd.tri_BZH i)
    have hCdecomp :
        D.P.Iso (D.det (cd.C i))
          (D.P.tensor (D.P.tensor (D.det (cd.B ⟨k, Nat.lt_succ_of_le hk'⟩)) (D.det (cd.H i)))
            (D.det (cd.B ⟨k + 1, Nat.lt_succ_of_le hk⟩))) :=
      D.P.comp hCZB (D.P.tensorIso hBZH (D.P.id _))
    let altH := altTensor D.P k (fun j => D.det (cd.H ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk'⟩))
    let altC := altTensor D.P k (fun j => D.det (cd.C ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk'⟩))
    exact if hpar : k % 2 = 0 then by
      have hpar1 : (k + 1) % 2 = 1 := by omega
      change D.P.Iso
        (D.P.tensor (D.P.tensor altH (if k % 2 = 0 then D.det (cd.H i) else D.P.dual (D.det (cd.H i))))
          (sgnPrev D.P (k + 1) (D.det (cd.B ⟨k + 1, Nat.lt_succ_of_le hk⟩))))
        (D.P.tensor altC (if k % 2 = 0 then D.det (cd.C i) else D.P.dual (D.det (cd.C i))))
      simp only [hpar, ↓reduceIte, sgnPrev, hpar1]
      have hpar0 : ¬ (k % 2 = 1) := by omega
      have ih' : D.P.Iso (D.P.tensor altH (D.P.dual (D.det (cd.B ⟨k, Nat.lt_succ_of_le hk'⟩)))) altC := by
        simpa only [sgnPrev, hpar0, ↓reduceIte] using ih
      let hCanc := cancelLeftDual D.P altH (D.det (cd.B ⟨k, Nat.lt_succ_of_le hk'⟩))
        (D.det (cd.H i)) (D.det (cd.B ⟨k + 1, Nat.lt_succ_of_le hk⟩))
      exact D.P.comp (D.P.inv hCanc) (D.P.tensorIso ih' (D.P.inv hCdecomp))
    else by
      have hpar1 : k % 2 = 1 := by omega
      have hpar2 : ¬ ((k + 1) % 2 = 1) := by omega
      change D.P.Iso
        (D.P.tensor (D.P.tensor altH (if k % 2 = 0 then D.det (cd.H i) else D.P.dual (D.det (cd.H i))))
          (sgnPrev D.P (k + 1) (D.det (cd.B ⟨k + 1, Nat.lt_succ_of_le hk⟩))))
        (D.P.tensor altC (if k % 2 = 0 then D.det (cd.C i) else D.P.dual (D.det (cd.C i))))
      simp only [hpar, ↓reduceIte, sgnPrev, hpar2]
      have ih' : D.P.Iso (D.P.tensor altH (D.det (cd.B ⟨k, Nat.lt_succ_of_le hk'⟩))) altC := by
        simpa only [sgnPrev, hpar1, ↓reduceIte] using ih
      have hCdual :
          D.P.Iso (D.P.dual (D.det (cd.C i)))
            (D.P.tensor
              (D.P.tensor (D.P.dual (D.det (cd.B ⟨k, Nat.lt_succ_of_le hk'⟩))) (D.P.dual (D.det (cd.H i))))
              (D.P.dual (D.det (cd.B ⟨k + 1, Nat.lt_succ_of_le hk⟩)))) :=
        D.P.comp (D.P.dualIso hCdecomp)
          (D.P.comp (D.P.dualTensor _ _)
            (D.P.tensorIso (D.P.dualTensor _ _) (D.P.id _)))
      let hCanc := cancelRightDual D.P altH (D.det (cd.B ⟨k, Nat.lt_succ_of_le hk'⟩))
        (D.P.dual (D.det (cd.H i))) (D.P.dual (D.det (cd.B ⟨k + 1, Nat.lt_succ_of_le hk⟩)))
      exact D.P.comp (D.P.inv hCanc) (D.P.tensorIso ih' (D.P.inv hCdual))

private lemma part2_cohomology_telescoping :
    ∀ (D : DetSystem) (n : Nat) (cd : BoundedCohomologyData D n),
      Nonempty (D.P.Iso (altTensor D.P n (fun i => D.det (cd.H i)))
                        (altTensor D.P n (fun i => D.det (cd.C i)))) := by
  intro D n cd
  let hStep := telescopeStep D n cd n (Nat.le_refl n)
  rw [cd.B_top] at hStep
  have hDrop : D.P.Iso
      (altTensor D.P n (fun i => D.det (cd.H i)))
      (D.P.tensor (altTensor D.P n (fun i => D.det (cd.H i))) (sgnPrev D.P n (D.det D.zero))) :=
    D.P.comp (D.P.inv (D.P.unitR _)) (D.P.tensorIso (D.P.id _) (D.P.inv (sgnPrev_zero_iso D n)))
  exact ⟨D.P.comp hDrop hStep⟩

-- ============================================================================
-- 4. Part 3 & Part 4: Concrete Non-Degeneracy & Scaling Witnesses Over F_5
-- ============================================================================

private lemma part3_rank1_witness :
    rank1ComplexData.H (0 : Fin 2) ≠ rank1ComplexData.C (0 : Fin 2) ∧
    rank1ComplexData.H (1 : Fin 2) ≠ rank1ComplexData.C (1 : Fin 2) ∧
    Nonempty (f5PicGroupoid.Iso
      (altTensor f5PicGroupoid 2 (fun i => f5DetSystem.det (rank1ComplexData.H i)))
      (altTensor f5PicGroupoid 2 (fun i => f5DetSystem.det (rank1ComplexData.C i)))) :=
  ⟨(by intro h; change (1 : Nat) = 2 at h; cases h),
   (by intro h; change (1 : Nat) = 2 at h; cases h),
   part2_cohomology_telescoping f5DetSystem 2 rank1ComplexData⟩

private lemma f5_mul_comm (x y : Fin 5) : x * y = y * x :=
  (by decide : ∀ a b : Fin 5, a * b = b * a) x y

private lemma f5_mul_assoc (x y z : Fin 5) : (x * y) * z = x * (y * z) :=
  (by decide : ∀ a b c : Fin 5, (a * b) * c = a * (b * c)) x y z

private lemma f5_mul_add (x y z : Fin 5) : x * (y + z) = x * y + x * z :=
  (by decide : ∀ a b c : Fin 5, a * (b + c) = a * b + a * c) x y z

private lemma f5_add_mul (x y z : Fin 5) : (x + y) * z = x * z + y * z :=
  (by decide : ∀ a b c : Fin 5, (a + b) * c = a * c + b * c) x y z

private lemma f5_mul_sub (x y z : Fin 5) : x * (y - z) = x * y - x * z :=
  (by decide : ∀ a b c : Fin 5, a * (b - c) = a * b - a * c) x y z

private lemma f5_sub_mul (x y z : Fin 5) : (x - y) * z = x * z - y * z :=
  (by decide : ∀ a b c : Fin 5, (a - b) * c = a * c - b * c) x y z

private lemma det2F5_mul (A B : Mat2F5) : det2F5 (mul2F5 A B) = det2F5 A * det2F5 B := by
  let a := A (0 : Fin 2) (0 : Fin 2)
  let b := A (0 : Fin 2) (1 : Fin 2)
  let c := A (1 : Fin 2) (0 : Fin 2)
  let d := A (1 : Fin 2) (1 : Fin 2)
  let e := B (0 : Fin 2) (0 : Fin 2)
  let f := B (0 : Fin 2) (1 : Fin 2)
  let g := B (1 : Fin 2) (0 : Fin 2)
  let h := B (1 : Fin 2) (1 : Fin 2)
  change (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) =
         (a * d - b * c) * (e * h - f * g)
  rw [f5_add_mul, f5_mul_add, f5_mul_add, f5_add_mul, f5_mul_add, f5_mul_add]
  have h1 : a * e * (c * f) = a * f * (c * e) := by
    rw [f5_mul_assoc, ← f5_mul_assoc e c f, f5_mul_comm e c, f5_mul_assoc c e f,
        f5_mul_comm e f, ← f5_mul_assoc c f e, f5_mul_comm c f, f5_mul_assoc f c e, ← f5_mul_assoc]
  have h2 : b * g * (d * h) = b * h * (d * g) := by
    rw [f5_mul_assoc, ← f5_mul_assoc g d h, f5_mul_comm g d, f5_mul_assoc d g h,
        f5_mul_comm g h, ← f5_mul_assoc d h g, f5_mul_comm d h, f5_mul_assoc h d g, ← f5_mul_assoc]
  have h3 : a * e * (d * h) = a * d * (e * h) := by
    rw [f5_mul_assoc, ← f5_mul_assoc e d h, f5_mul_comm e d, f5_mul_assoc d e h, ← f5_mul_assoc]
  have h4 : b * g * (c * f) = b * c * (f * g) := by
    rw [f5_mul_assoc, ← f5_mul_assoc g c f, f5_mul_comm g c, f5_mul_assoc c g f,
        f5_mul_comm g f, ← f5_mul_assoc]
  have h5 : a * f * (d * g) = a * d * (f * g) := by
    rw [f5_mul_assoc, ← f5_mul_assoc f d g, f5_mul_comm f d, f5_mul_assoc d f g, ← f5_mul_assoc]
  have h6 : b * h * (c * e) = b * c * (e * h) := by
    rw [f5_mul_assoc, ← f5_mul_assoc h c e, f5_mul_comm h c, f5_mul_assoc c h e,
        f5_mul_comm h e, ← f5_mul_assoc]
  rw [h1, h2, h3, h4, h5, h6]
  rw [f5_sub_mul, f5_mul_sub, f5_mul_sub]
  have hCancel1 : ∀ u w r v s t : Fin 5,
      ((u + w) + (r + v)) - ((u + s) + (t + v)) = (w - s) - (t - r) := by
    intro u w r v s t
    have hAddComm : ∀ x y : Fin 5, x + y = y + x := by decide
    have hAddAssoc : ∀ x y z : Fin 5, (x + y) + z = x + (y + z) := by decide
    have hSubCancel : ∀ x y z : Fin 5, (x + y) - (x + z) = y - z := by decide
    have hSubAdd : ∀ x y z : Fin 5, (x + y) - z = x - (z - y) := by decide
    have hAddSub : ∀ x y z : Fin 5, (x + y) - z = x + (y - z) := by decide
    have hSubSub : ∀ x y z : Fin 5, (x - y) - z = x - (y + z) := by decide
    have hRearr : ∀ a0 b0 c0 d0 : Fin 5, (a0 + b0) + (c0 + d0) = (a0 + d0) + (b0 + c0) := by
      intro a0 b0 c0 d0
      rw [hAddAssoc, ← hAddAssoc b0 c0 d0, hAddComm (b0 + c0) d0, ← hAddAssoc]
    rw [hRearr u w r v, hRearr u s t v, hSubCancel (u + v)]
    rw [hSubAdd w r (s + t), hAddSub s t r, ← hSubSub]
  exact hCancel1 (a * f * (c * e)) (a * d * (e * h)) (b * c * (f * g)) (b * h * (d * g))
    (a * d * (f * g)) (b * c * (e * h))

private lemma part4_scaling_witness :
    (∀ A B : Mat2F5, det2F5 (mul2F5 A B) = det2F5 A * det2F5 B) ∧
    ∃ (h1 : det2F5 matI2 ≠ (0 : Fin 5)) (h2 : det2F5 mat2I2 ≠ (0 : Fin 5)),
      acyclicDetIso matI2 h1 ≠ acyclicDetIso mat2I2 h2 := by
  refine ⟨det2F5_mul, by decide, by decide, ?_⟩
  intro heq
  have hv : det2F5 matI2 = det2F5 mat2I2 := congrArg Subtype.val heq
  exact (by decide : det2F5 matI2 ≠ det2F5 mat2I2) hv

theorem main_proof :
    (∀ (D : DetSystem) (K : D.Obj) (n : Nat) (gr : Fin n → D.Obj),
      FinFiltration D K n gr →
      Nonempty (D.P.Iso (D.det K) (iterTensor D.P n (fun i => D.det (gr i)))) ∧
      Nonempty (D.P.Iso (D.det K) (D.det (iterOplus D n gr)))) ∧
    (∀ (D : DetSystem) (n : Nat) (cd : BoundedCohomologyData D n),
      Nonempty (D.P.Iso (altTensor D.P n (fun i => D.det (cd.H i)))
                        (altTensor D.P n (fun i => D.det (cd.C i))))) ∧
    (rank1ComplexData.H (0 : Fin 2) ≠ rank1ComplexData.C (0 : Fin 2) ∧
     rank1ComplexData.H (1 : Fin 2) ≠ rank1ComplexData.C (1 : Fin 2) ∧
     Nonempty (f5PicGroupoid.Iso
       (altTensor f5PicGroupoid 2 (fun i => f5DetSystem.det (rank1ComplexData.H i)))
       (altTensor f5PicGroupoid 2 (fun i => f5DetSystem.det (rank1ComplexData.C i))))) ∧
    ((∀ A B : Mat2F5, det2F5 (mul2F5 A B) = det2F5 A * det2F5 B) ∧
     ∃ (h1 : det2F5 matI2 ≠ (0 : Fin 5)) (h2 : det2F5 mat2I2 ≠ (0 : Fin 5)),
       acyclicDetIso matI2 h1 ≠ acyclicDetIso mat2I2 h2) :=
  ⟨part1_stupid_filtration, part2_cohomology_telescoping, part3_rank1_witness, part4_scaling_witness⟩

end OMA.S_mo_81983

theorem OMA.solution : type_of% @OMA.S_mo_81983.main :=
  OMA.S_mo_81983.main_proof
