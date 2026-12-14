-- Upstream: statements/mo-216382.lean (declaration OMA.S_mo_216382.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_216382
import Mathlib

open OMA.S_mo_216382

namespace SB216382

def ag (G : AbGrp) : AddCommGroup G.Carrier :=
  letI : Zero G.Carrier := ⟨G.zero⟩
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  { add := G.add
    zero := G.zero
    neg := G.neg
    add_assoc := G.add_assoc
    zero_add := G.zero_add
    add_zero := fun a => by
      show G.add a G.zero = a
      rw [G.add_comm]; exact G.zero_add a
    neg_add_cancel := fun a => by
      show G.add (G.neg a) a = G.zero
      rw [G.add_comm]; exact G.add_neg a
    add_comm := G.add_comm
    nsmul := nsmulRec
    zsmul := zsmulRec }

lemma key (G : AbGrp) (a b : G.Carrier) : G.neg a = G.add (G.neg (G.add a b)) b := by
  letI := ag G
  show -a = -(a + b) + b
  abel

lemma e2 (B : Blowup3FoldData) : B.E2 = B.A1Xtilde.add (B.A1Xtilde.neg B.sigmaStarC)
    (B.A1Xtilde.smul B.degN (B.jPush B.fE)) := by
  rw [B.E2_eq, B.sigmaStarC_eq, B.c1Q_eq, B.jPush_neg, B.jPush_add, B.jPush_smul]
  exact key _ _ _

end SB216382

open SB216382 in
theorem OMA.solution : type_of% @OMA.S_mo_216382.main := by
  refine ⟨fun B => ⟨e2 B, ?_, ?_, fun dC => ⟨?_, ?_, ?_⟩⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [B.sigmaStarC_eq, B.c1Q_eq, B.jPush_add, B.intE_add, B.jPush_smul, B.intE_smul,
      B.intE_jPush_xi, B.intE_jPush_fE]; ring
  · rw [B.E2_eq, B.jPush_neg, B.intE_neg, B.intE_jPush_xi]
  · rw [e2 B, B.intPullDiv_add, B.intPullDiv_neg, B.intPullDiv_sigmaStarC, B.intPullDiv_smul,
      B.intPullDiv_f]; ring
  · rw [B.intE_smul, B.intE_jPush_fE]; ring
  · rw [B.intPullDiv_smul, B.intPullDiv_f]; ring
  · intro a b c; cases a; cases b; cases c
    simp only [blAdd, ChowBlLineP3.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro a b; cases a; cases b
    simp only [blAdd, ChowBlLineP3.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro a; cases a
    simp only [blAdd, blZero, ChowBlLineP3.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro a; cases a
    simp only [blAdd, blNeg, blZero, ChowBlLineP3.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro a b c; cases a; cases b; cases c
    simp only [blMul, ChowBlLineP3.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro a b; cases a; cases b
    simp only [blMul, ChowBlLineP3.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro a; cases a
    simp only [blMul, blOne, ChowBlLineP3.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro a b c; cases a; cases b; cases c
    simp only [blMul, blAdd, ChowBlLineP3.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro h
    have := congrArg ChowBlLineP3.cf h
    simp [blMul, blE, blH, blZero] at this
