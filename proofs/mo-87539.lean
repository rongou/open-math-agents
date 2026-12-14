import OMAStatements.S_mo_87539
import Mathlib

open OMA.S_mo_87539
open scoped Fin.CommRing

namespace OMA.P_mo_87539

variable {n : Nat} [NeZero n] {hn : 2 ≤ n}

@[simp] theorem za (a b : Fin n) : zAdd a b = a + b := rfl
@[simp] theorem zm (a b : Fin n) : zMul a b = a * b := rfl
@[simp] theorem zn (a : Fin n) : zNeg a = -a := rfl
@[simp] theorem zz : zZero n hn = 0 := by apply Fin.ext; simp [zZero]
@[simp] theorem zo : zOne n hn = 1 := by
  apply Fin.ext
  simp [zOne, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]

theorem lin (f : Vec2 n → Vec2 n) (hz : f 0 = 0)
    (ha : ∀ u v, f (u + v) = f u + f v) (v : Vec2 n) :
    f v = matApply ⟨(f (1,0)).1, (f (0,1)).1, (f (1,0)).2, (f (0,1)).2⟩ v := by
  let F : Vec2 n →+ Vec2 n := { toFun := f, map_zero' := hz, map_add' := ha }
  have h : v = v.1.val • (1,0) + v.2.val • (0,1) := by
    apply Prod.ext <;> simp [Prod.smul_fst, Prod.smul_snd]
  have H := congrArg F h
  rw [map_add, map_nsmul, map_nsmul] at H
  change f v = v.1.val • f (1,0) + v.2.val • f (0,1) at H
  conv_lhs => rw [H]
  apply Prod.ext <;> simp [matApply, Prod.smul_fst, Prod.smul_snd, mul_comm]

theorem col1 (M : Mat2 n) : matApply M (e1 n hn) = (M.a,M.c) := by simp [matApply,e1]
theorem col2 (M : Mat2 n) : matApply M (e2 n hn) = (M.b,M.d) := by simp [matApply,e2]
theorem meq (hn : 2 ≤ n) (M N : Mat2 n) (h : ∀ v, matApply M v = matApply N v) : M = N := by
  have h1 := h (e1 n hn)
  have h2 := h (e2 n hn)
  rw [col1, col1] at h1
  rw [col2, col2] at h2
  cases M; cases N
  simp_all
theorem mid (v : Vec2 n) : matApply (matId n hn) v = v := by simp [matApply,matId]
theorem mm (M N : Mat2 n) (v : Vec2 n) :
    matApply (matMul M N) v = matApply M (matApply N v) := by
  apply Prod.ext <;> simp [matApply,matMul] <;> ring
theorem mn (v : Vec2 n) : matApply (matNegId n hn) v = vNeg v := by
  simp [matApply,matNegId,vNeg]

variable {E : TorsionGroup n}

theorem ratio (α β : LevelStruct n hn E) (v : Vec2 n) :
    α.toEquiv (matApply (levelRatio α β) v) = β.toEquiv v := by
  let f := fun v => α.toEquiv.symm (β.toEquiv v)
  have hz : f 0 = 0 := by
    apply α.toEquiv.injective
    change α.toEquiv (α.toEquiv.symm (β.toEquiv (vZero n hn))) = α.toEquiv (vZero n hn)
    rw [Equiv.apply_symm_apply, β.map_zero, α.map_zero]
  have ha : ∀ u v, f (u + v) = f u + f v := by
    intro u v
    apply α.toEquiv.injective
    change α.toEquiv (α.toEquiv.symm (β.toEquiv (vAdd u v))) = α.toEquiv (vAdd (f u) (f v))
    rw [Equiv.apply_symm_apply, β.map_add, α.map_add]
    simp [f]
  have L := lin f hz ha v
  have H : matApply (levelRatio α β) v = f v := by
    simpa [levelRatio, e1, e2, f] using L.symm
  rw [H]
  exact α.toEquiv.apply_symm_apply _

theorem rep (α : LevelStruct n hn E) (g : AutGroup E) (v : Vec2 n) :
    α.toEquiv (matApply (modNRep α g) v) = g.toEquiv (α.toEquiv v) :=
  ratio α (postComp g α) v

theorem rid (α : LevelStruct n hn E) : levelRatio α α = matId n hn := by
  apply meq hn
  intro v
  apply α.toEquiv.injective
  rw [ratio, mid]

theorem rcomp (α β γ : LevelStruct n hn E) :
    matMul (levelRatio α β) (levelRatio β γ) = levelRatio α γ := by
  apply meq hn
  intro v
  apply α.toEquiv.injective
  rw [mm,ratio,ratio,ratio]

theorem powrep (α : LevelStruct n hn E) (g : AutGroup E) (k : Nat) :
    modNRep α (autPow g k) = matPow n hn (modNRep α g) k := by
  induction k with
  | zero => exact rid α
  | succ k ih =>
    rw [autPow, matPow, ← ih]
    apply meq hn
    intro v
    apply α.toEquiv.injective
    rw [mm,rep,rep,rep]
    rfl

theorem j4eq : modNRep (stdLevel n hn) (autJ4 n hn) = matJ4 n hn := by
  change Mat2.mk (zNeg (zZero n hn)) (zNeg (zOne n hn)) (zOne n hn) (zZero n hn) = _
  simp [matJ4]
theorem j6eq : modNRep (stdLevel n hn) (autJ6 n hn) = matJ6 n hn := by
  change Mat2.mk (zZero n hn) (zOne n hn)
    (zAdd (zNeg (zOne n hn)) (zZero n hn)) (zAdd (zNeg (zZero n hn)) (zOne n hn)) = _
  simp [matJ6]

theorem rpneg (α : LevelStruct n hn E) (v : Vec2 n) :
    α.toEquiv (vNeg v) = E.neg (α.toEquiv v) := by
  have h : E.add (α.toEquiv (vNeg v)) (α.toEquiv v) = E.zero := by
    rw [← α.map_add]
    simpa [vAdd,vNeg,vZero] using α.map_zero
  have h' := congrArg (fun z => E.add z (E.neg (α.toEquiv v))) h
  rw [E.add_assoc, E.add_comm (α.toEquiv v), E.add_left_neg, E.add_comm _ E.zero,
    E.zero_add, E.zero_add] at h'
  exact h'

theorem h01 (hn : 2 ≤ n) : (0 : Fin n) ≠ 1 := by
  intro h
  have H := congrArg Fin.val h
  simp [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)] at H

theorem h11 (hn : 2 ≤ n) (h3 : 3 ≤ n) : -(1 : Fin n) ≠ 1 := by
  intro h
  have H := congrArg Fin.val h
  simp only [Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn),
    Nat.mod_eq_of_lt (show n - 1 < n by omega)] at H
  omega

instance : Fintype Q8 := Fintype.ofList [.p1,.m1,.pi,.mi,.pj,.mj,.pk,.mk] (by intro x; cases x <;> simp)
instance {k : Nat} : Fintype (Mat2 k) := Fintype.ofEquiv (Fin k × Fin k × Fin k × Fin k)
  ⟨fun (a,b,c,d) => ⟨a,b,c,d⟩, fun M => (M.a,M.b,M.c,M.d), by intro x; cases x; rfl,
    by intro x; cases x; rfl⟩
instance {k : Nat} {h : 2 ≤ k} (M : Mat2 k) : Decidable (IsSL2 h M) :=
  inferInstanceAs (Decidable (matDet M = zOne k h))

end OMA.P_mo_87539

open OMA.P_mo_87539

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_87539.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn E α β
    letI : NeZero n := ⟨by omega⟩
    refine ⟨fun v => (ratio α β v).symm, (rcomp α β α).trans (rid α),
      (rcomp β α β).trans (rid β), ?_, ?_, ?_⟩
    · intro M γ h
      apply meq hn
      intro v
      exact α.toEquiv.injective ((ratio α γ v).trans (h v))
    · intro g h
      refine ⟨rid α, ?_⟩
      apply meq hn
      intro v
      apply α.toEquiv.injective
      rw [mm,rep,rep,rep]
      rfl
    · intro M γ g h
      refine ⟨fun v => congrArg g.toEquiv (h v), ?_⟩
      apply meq hn
      intro v
      apply γ.toEquiv.injective
      calc
        γ.toEquiv (matApply (modNRep γ g) v) = g.toEquiv (α.toEquiv (matApply M.mat v)) := by rw [rep,h]
        _ = α.toEquiv (matApply (modNRep α g) (matApply M.mat v)) := (rep α g _).symm
        _ = γ.toEquiv (matApply (matMul M.inv (matMul (modNRep α g) M.mat)) v) := by
          rw [mm, h]
          have hi : ∀ w, matApply M.mat (matApply M.inv w) = w := fun w => by
            rw [← mm, M.mul_inv, mid]
          rw [hi,mm]
  · intro n hn E α
    letI : NeZero n := ⟨by omega⟩
    have H : modNRep α (autNeg E) = matNegId n hn := by
      apply meq hn
      intro v
      apply α.toEquiv.injective
      rw [rep,mn,rpneg]
      rfl
    refine ⟨H, ?_, ?_, ?_⟩
    · rw [H]; simp [IsSL2,matDet,matNegId,zSub]
    · simp [matMul,matNegId,matId]
    · rw [H]
      constructor
      · intro h
        by_contra! hh
        have : n = 2 := by omega
        subst n
        exact h rfl
      · intro h heq
        exact h11 (hn := hn) h (by simpa [matNegId,matId] using congrArg Mat2.a heq)
  · intro n hn
    letI : NeZero n := ⟨by omega⟩
    have h0 := h01 (hn := hn)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact j4eq
    · simp [IsSL2,matDet,zSub,matJ4]
    · simp [matTr,matJ4]
    · simp [matPow,matMul,matId,matNegId,matJ4]
    · simp [matPow,matMul,matId,matJ4]
    · constructor
      · intro h
        by_contra! hh
        have : n = 2 := by omega
        subst n
        have he : modNRep (stdLevel 2 (by decide)) (autPow (autJ4 2 (by decide)) 0) =
            modNRep (stdLevel 2 (by decide)) (autPow (autJ4 2 (by decide)) 2) := by decide
        exact (by decide : (0 : Fin 4) ≠ 2) (h 0 2 he)
      · intro h a b hab
        have hn1 := h11 hn h
        rw [powrep,powrep,j4eq] at hab
        apply Fin.ext
        have ha0 := a.isLt
        have hb0 := b.isLt
        interval_cases ha : a.val <;> interval_cases hb : b.val
        all_goals try rfl
        all_goals
          try rw [ha,hb] at hab
          simp [matPow,matMul,matId,matJ4] at hab
          have h0n : (0 : Fin n) ≠ -1 := by simpa using h0
          have hn0 := Ne.symm h0n
          have h10 := Ne.symm h0
          have h1n := Ne.symm hn1
          grind
    · exact j6eq
    · simp [IsSL2,matDet,zSub,matJ6]
    · simp [matTr,matJ6]
    · simp [matPow,matMul,matId,matNegId,matJ6]
    · simp [matPow,matMul,matId,matJ6]
    · constructor
      · intro h
        by_contra! hh
        have : n = 2 := by omega
        subst n
        have he : modNRep (stdLevel 2 (by decide)) (autPow (autJ6 2 (by decide)) 0) =
            modNRep (stdLevel 2 (by decide)) (autPow (autJ6 2 (by decide)) 3) := by decide
        exact (by decide : (0 : Fin 6) ≠ 3) (h 0 3 he)
      · intro h a b hab
        have hn1 := h11 hn h
        rw [powrep,powrep,j6eq] at hab
        apply Fin.ext
        have ha0 := a.isLt
        have hb0 := b.isLt
        interval_cases ha : a.val <;> interval_cases hb : b.val
        all_goals try rfl
        all_goals
          try rw [ha,hb] at hab
          simp [matPow,matMul,matId,matJ6] at hab
          have h0n : (0 : Fin n) ≠ -1 := by simpa using h0
          have hn0 := Ne.symm h0n
          have h10 := Ne.symm h0
          have h1n := Ne.symm hn1
          grind
  · refine ⟨by decide +kernel, ?_, by decide +kernel⟩
    intro M
    have h : ∀ A B : Mat2 2, matMul A B = matId 2 (by decide) →
        ∃ g : Dic3, modNRep (stdLevel 2 (by decide)) (dicAut g) = A := by decide +kernel
    exact h M.mat M.inv M.mul_inv
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    let M : Mat2 3 := ⟨2,0,0,1⟩
    exact ⟨⟨M,M,by decide,by decide⟩,by decide +kernel⟩
