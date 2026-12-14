import OMAStatements.S_mo_251909
import Mathlib

-- Problem: mo-251909
-- Upstream: https://mathoverflow.net/questions/251909
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_251909

open OMA.S_mo_251909

local instance asCommRing (R : CRing) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

theorem radd (R : CRing) (a b : R.Carrier) : R.add a b = a + b := rfl
theorem rmul (R : CRing) (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem rneg (R : CRing) (a : R.Carrier) : R.neg a = -a := rfl
theorem rzero (R : CRing) : R.zero = (0 : R.Carrier) := rfl

theorem cext {R : CRing} {a b : Chern4 R}
    (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) :
    a = b := by
  cases a
  cases b
  simp_all

theorem one_left {R : CRing} (a : Chern4 R) : chernMul (chernOne R) a = a := by
  apply cext <;> simp only [chernMul, chernOne, radd, rmul, rzero] <;> ring

theorem mul_swap {R : CRing} (a b : Chern4 R) : chernMul a b = chernMul b a := by
  apply cext <;> simp only [chernMul, radd, rmul] <;> ring

theorem mul_assoc_c {R : CRing} (a b c : Chern4 R) :
    chernMul (chernMul a b) c = chernMul a (chernMul b c) := by
  apply cext <;> simp only [chernMul, radd, rmul] <;> ring

theorem mul_inverse {R : CRing} (a : Chern4 R) : chernMul a (chernInv a) = chernOne R := by
  apply cext <;> simp only [chernMul, chernInv, chernOne, radd, rmul, rneg, rzero] <;> ring

theorem dual_dual {R : CRing} (a : Chern4 R) : chernDual (chernDual a) = a := by
  apply cext <;> simp [chernDual, rneg]

theorem dual_mul {R : CRing} (a b : Chern4 R) :
    chernDual (chernMul a b) = chernMul (chernDual a) (chernDual b) := by
  apply cext <;> simp only [chernMul, chernDual, radd, rmul, rneg] <;> ring

theorem one_right {R : CRing} (a : Chern4 R) : chernMul a (chernOne R) = a := by
  rw [mul_swap, one_left]

theorem inverse_unique {R : CRing} {a b : Chern4 R} (h : chernMul a b = chernOne R) :
    b = chernInv a := by
  calc
    b = chernMul (chernOne R) b := (one_left b).symm
    _ = chernMul (chernMul (chernInv a) a) b := by rw [mul_swap (chernInv a), mul_inverse]
    _ = chernMul (chernInv a) (chernMul a b) := mul_assoc_c _ _ _
    _ = chernInv a := by rw [h, one_right]

theorem inv_one (R : CRing) : chernInv (chernOne R) = chernOne R :=
  (inverse_unique (one_left (chernOne R))).symm

theorem inv_inv {R : CRing} (a : Chern4 R) : chernInv (chernInv a) = a := by
  symm
  apply inverse_unique
  rw [mul_swap, mul_inverse]

theorem dual_one (R : CRing) : chernDual (chernOne R) = chernOne R := by
  apply cext <;> simp [chernDual, chernOne, rneg, rzero]

theorem dual_inv {R : CRing} (a : Chern4 R) :
    chernDual (chernInv a) = chernInv (chernDual a) := by
  apply inverse_unique
  rw [← dual_mul, mul_inverse, dual_one]

theorem dual_alt {R : CRing} (res : List (Chern4 R)) :
    chernAltProd (res.map chernDual) = chernDual (chernAltProd res) := by
  induction res with
  | nil => exact (dual_one R).symm
  | cons a res ih =>
    simp only [List.map_cons, chernAltProd, ih, dual_mul, dual_inv]

theorem derived_relation {R : CRing} (res exts : List (Chern4 R)) (cFdual : Chern4 R)
    (h : chernMul cFdual (chernInv (chernAltProd exts)) = chernAltProd (res.map chernDual)) :
    cFdual = chernMul (chernDual (chernAltProd res)) (chernAltProd exts) := by
  rw [← dual_alt, ← h, mul_assoc_c, mul_swap (chernInv (chernAltProd exts)), mul_inverse, one_right]

def chowRing : CRing where
  Carrier := ChowP2P2
  zero := chowZero
  one := chowOne
  add := chowAdd
  neg := chowNeg
  mul := chowMul
  add_assoc := by
    intro a b c
    unfold chowAdd
    congr 1 <;> ring
  add_comm := by
    intro a b
    unfold chowAdd
    congr 1 <;> ring
  zero_add := by
    intro a
    cases a
    simp [chowAdd, chowZero]
  add_neg := by
    intro a
    simp [chowAdd, chowNeg, chowZero]
  mul_assoc := by
    intro a b c
    unfold chowMul
    congr 1 <;> ring
  mul_comm := by
    intro a b
    unfold chowMul
    congr 1 <;> ring
  one_mul := by
    intro a
    cases a
    simp [chowMul, chowOne]
  left_distrib := by
    intro a b c
    unfold chowMul chowAdd
    congr 1 <;> ring

end OMA.Aux_mo_251909

open OMA.S_mo_251909 OMA.Aux_mo_251909 in
theorem OMA.solution : type_of% @OMA.S_mo_251909.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    refine ⟨one_left, mul_swap, mul_assoc_c, mul_inverse, dual_dual, dual_mul,
      dual_alt, derived_relation, ?_⟩
    intro res cFdual h
    simpa only [chernAltProd, one_right] using derived_relation res [] cFdual h
  · intro E hA hD
    constructor
    · intro b₁ b₂ heq
      obtain ⟨a, ha⟩ := E.exact_B _ (E.g_sub_zero b₁ b₂ heq)
      rw [hA a, E.f_zero] at ha
      exact E.subB_eq_zero b₁ b₂ ha.symm
    · intro c
      exact E.exact_C c (hD (E.h c))
  · intro R cIZ cExt1 h
    rw [one_left] at h
    rw [← h, inv_inv]
  · refine ⟨chowRing, id, id, fun _ => rfl, fun _ => rfl, rfl, rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
    dsimp only
    refine ⟨rfl, rfl, ?_⟩
    intro h
    have hh := congrArg (fun x : Chern4 chowRing => x.c2.a20) h
    change (0 : Int) = 1 at hh
    omega
