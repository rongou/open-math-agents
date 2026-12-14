import OMAStatements.S_mo_426934
import Mathlib

open OMA.S_mo_426934

namespace OMA.P_mo_426934

theorem countRange (N h D acc : Nat) :
    (List.range N).foldl (fun a t => a + if t < h ∧ h - (t+1) < D then 1 else 0) acc =
      acc + (min N h - min N (h-D)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    split <;> omega

theorem countOdd (N acc : Nat) :
    (List.range N).foldl (fun a (_t : Nat) => a + 0) acc = acc := by
  induction N with
  | zero => rfl
  | succ N ih => simp [List.range_succ, List.foldl_append, ih]

theorem betti (n d k : Nat) (hn : 3 ≤ n) (hd : d ≤ n-2) :
    blowupSeqBetti n [d] k = blowupSeqBetti n [n-2-d] k := by
  simp only [blowupSeqBetti, List.foldl_cons, List.foldl_nil, blowupBettiStep]
  by_cases hk : k % 2 = 0
  · have step (e t : Nat) :
        (if 2*(t+1) ≤ k then projBetti e (k-2*(t+1)) else 0) =
        (if t < k/2 ∧ k/2-(t+1) < e+1 then 1 else 0) := by
      unfold projBetti
      split <;> split <;> (try split) <;> omega
    simp only [step, countRange, Nat.zero_add]
    omega
  · have step (e t : Nat) :
        (if 2*(t+1) ≤ k then projBetti e (k-2*(t+1)) else 0) = 0 := by
      unfold projBetti
      split <;> (try split) <;> omega
    simp only [step, countOdd]

instance instRing (R : IntDomainS) : CommRing R.R := by
  letI : Add R.R := ⟨R.add⟩
  letI : Mul R.R := ⟨R.mul⟩
  letI : Neg R.R := ⟨R.neg⟩
  letI : Zero R.R := ⟨R.zero⟩
  letI : One R.R := ⟨R.one⟩
  exact CommRing.ofMinimalAxioms R.add_assoc
    (fun a => (R.add_comm R.zero a).trans (R.add_zero a))
    (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
    R.mul_assoc R.mul_comm
    (fun a => (R.mul_comm R.one a).trans (R.mul_one a))
    R.left_distrib

theorem radd (R : IntDomainS) (a b : R.R) : R.add a b = a + b := rfl
theorem rmul (R : IntDomainS) (a b : R.R) : R.mul a b = a * b := rfl
theorem rneg (R : IntDomainS) (a : R.R) : R.neg a = -a := rfl
theorem rzero (R : IntDomainS) : R.zero = (0 : R.R) := rfl
theorem rone (R : IntDomainS) : R.one = (1 : R.R) := rfl

theorem dual (R : IntDomainS) (x : Graded6 R.R) (hx : IsDeg2 R x)
    (h : ∀ y, IsDeg4 R y → (mulBlPt R x y).c6 = R.zero) : x = zero6 R := by
  rcases x with ⟨a,b,c,d,e,f⟩
  rcases hx with ⟨rfl,rfl,rfl,rfl⟩
  have hb := h ⟨R.zero,R.zero,R.zero,R.one,R.zero,R.zero⟩ (by simp [IsDeg4])
  have hc := h ⟨R.zero,R.zero,R.zero,R.zero,R.one,R.zero⟩ (by simp [IsDeg4])
  simp [mulBlPt, radd, rmul, rzero, rone] at hb hc
  simp [zero6, rzero, hb, hc]

theorem dualLine (R : IntDomainS) (x : Graded6 R.R) (hx : IsDeg2 R x)
    (h : ∀ y, IsDeg4 R y → (mulBlLine R x y).c6 = R.zero) : x = zero6 R := by
  rcases x with ⟨a,b,c,d,e,f⟩
  rcases hx with ⟨rfl,rfl,rfl,rfl⟩
  have hb := h ⟨R.zero,R.zero,R.zero,R.one,R.zero,R.zero⟩ (by simp [IsDeg4])
  have hc := h ⟨R.zero,R.zero,R.zero,R.zero,R.one,R.zero⟩ (by simp [IsDeg4])
  simp [mulBlLine, radd, rmul, rneg, rzero, rone] at hb hc
  simp [zero6, rzero, hb, hc]

theorem lineWitness (R : IntDomainS) :
    ∃ u, IsDeg2 R u ∧ u ≠ zero6 R ∧ mulBlLine R u u = zero6 R := by
  refine ⟨deg2 R R.one (R.neg R.one), by simp [deg2, IsDeg2], ?_, ?_⟩
  · intro h
    exact R.one_ne_zero (congrArg Graded6.c2a h)
  · simp [deg2, mulBlLine, zero6, radd, rmul, rneg, rzero, rone]

theorem ptSquare (R : IntDomainS) (u : Graded6 R.R)
    (hu : IsDeg2 R u) (hs : mulBlPt R u u = zero6 R) : u = zero6 R := by
  rcases u with ⟨a,b,c,d,e,f⟩
  rcases hu with ⟨rfl,rfl,rfl,rfl⟩
  have hb := congrArg Graded6.c4a hs
  have hc := congrArg Graded6.c4b hs
  simp [mulBlPt, zero6, radd, rmul, rzero] at hb hc
  have hz (v : R.R) (hv : v*v = 0) : v = 0 := by
    have h := R.eq_zero_or_eq_zero v v hv
    exact h.elim id id
  simp [zero6, rzero, hz b hb, hz c hc]

theorem noIso (R : IntDomainS) : IsEmpty (GradedCohomIso R) := by
  constructor
  intro i
  obtain ⟨u, hu, hn, hs⟩ := lineWitness R
  have h : mulBlPt R (i.invFun u) (i.invFun u) = zero6 R := by
    apply (Function.LeftInverse.injective i.left_inv)
    rw [i.map_mul, i.right_inv, hs, i.map_zero]
  have e := ptSquare R _ (i.inv_deg2 u hu) h
  apply hn
  rw [← i.right_inv u, e, i.map_zero]

end OMA.P_mo_426934

open OMA.P_mo_426934

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_426934.main := by
  refine ⟨betti, ⟨rfl,rfl,rfl,rfl,fun k => betti 3 0 k (by decide) (by decide)⟩, ?_, ?_, ?_, ?_⟩
  · intro R
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,dual R,dualLine R⟩
    all_goals
      first
      | intro x y z; cases x; cases y; cases z
      | intro x y; cases x; cases y
      | intro x; cases x
      simp only [mulBlPt, mulBlLine, add6, one6, radd, rmul, rneg, rzero, rone, Graded6.mk.injEq]
      (repeat' apply And.intro) <;> ring
  · intro R a b
    constructor <;> simp only [mulBlPt, mulBlLine, deg2, cube, radd, rmul, rneg, rzero] <;> ring
  · intro R
    exact ⟨lineWitness R, ptSquare R, noIso R⟩
  · exact ⟨{ R := Int, zero := 0, one := 1, add := (·+·), neg := Neg.neg,
             mul := (·*·), add_assoc := add_assoc, add_comm := add_comm,
             add_zero := add_zero, add_neg := add_neg_cancel, mul_assoc := mul_assoc,
             mul_comm := mul_comm, mul_one := mul_one, left_distrib := mul_add,
             one_ne_zero := one_ne_zero, eq_zero_or_eq_zero := fun _ _ => mul_eq_zero.mp }, noIso _⟩
