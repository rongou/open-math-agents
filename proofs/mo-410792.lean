import OMAStatements.S_mo_410792
import Mathlib

open OMA.S_mo_410792

namespace OMA.P_mo_410792

abbrev hr (A : HopfAlg) : Ring A.H :=
  letI : Add A.H := ⟨A.add⟩
  letI : Neg A.H := ⟨A.neg⟩
  letI : Zero A.H := ⟨A.zero⟩
  letI : One A.H := ⟨A.one⟩
  letI : Mul A.H := ⟨A.mul⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add
    (fun x => (A.add_comm _ _).trans (A.add_neg x)) A.mul_assoc
    A.one_mul A.mul_one A.left_distrib A.right_distrib

abbrev tg (A : HopfAlg) : AddCommGroup A.T :=
  letI : Add A.T := ⟨A.tAdd⟩
  letI : Neg A.T := ⟨A.tNeg⟩
  letI : Zero A.T := ⟨A.tZero⟩
  letI : AddGroup A.T := AddGroup.ofLeftAxioms A.tAdd_assoc A.tZero_add
    (fun x => (A.tAdd_comm _ _).trans (A.tAdd_neg x))
  { add_comm := A.tAdd_comm }

lemma pzero (A : HopfAlg) : IsPrimitive A A.zero := by
  simp [IsPrimitive, A.coprod_zero, A.pure_zero_left, A.pure_zero_right, A.tZero_add, A.counit_zero]

lemma padd (A : HopfAlg) (x y : A.H) (hx : IsPrimitive A x) (hy : IsPrimitive A y) :
    IsPrimitive A (A.add x y) := by
  letI := tg A
  constructor
  · rw [A.coprod_add, hx.1, hy.1, A.pure_add_left, A.pure_add_right]
    change (A.pure x A.one + A.pure A.one x) + (A.pure y A.one + A.pure A.one y) =
      (A.pure x A.one + A.pure y A.one) + (A.pure A.one x + A.pure A.one y)
    abel
  · rw [A.counit_add, hx.2, hy.2]; rfl

lemma pneg (A : HopfAlg) (x : A.H) (hx : IsPrimitive A x) :
    IsPrimitive A (A.neg x) := by
  letI := tg A
  constructor
  · rw [A.coprod_neg, hx.1, A.pure_neg_left, A.pure_neg_right]
    change -(A.pure x A.one + A.pure A.one x) = -A.pure x A.one + -A.pure A.one x
    abel
  · rw [A.counit_neg,hx.2]; rfl

lemma pbr (A : HopfAlg) (x y : A.H) (hx : IsPrimitive A x) (hy : IsPrimitive A y) :
    IsPrimitive A (A.bracket x y) := by
  letI := tg A
  constructor
  · simp only [HopfAlg.bracket, A.coprod_add, A.coprod_neg, A.coprod_mul, hx.1, hy.1,
      A.tLeft_distrib, A.tRight_distrib, A.pure_mul, A.one_mul, A.mul_one,
      A.pure_add_left, A.pure_add_right, A.pure_neg_left, A.pure_neg_right]
    change (A.pure (A.mul x y) A.one + A.pure y x +
      (A.pure x y + A.pure A.one (A.mul x y))) +
      -(A.pure (A.mul y x) A.one + A.pure x y +
      (A.pure y x + A.pure A.one (A.mul y x))) =
      (A.pure (A.mul x y) A.one + -A.pure (A.mul y x) A.one) +
      (A.pure A.one (A.mul x y) + -A.pure A.one (A.mul y x))
    abel
  · simp [HopfAlg.bracket, A.counit_add, A.counit_neg, A.counit_mul, hx.2, hy.2]

lemma jac (A : HopfAlg) (x y z : A.H) :
    A.add (A.add (A.bracket x (A.bracket y z)) (A.bracket y (A.bracket z x)))
      (A.bracket z (A.bracket x y)) = A.zero := by
  letI := hr A
  change (x * (y*z + -(z*y)) + -((y*z + -(z*y))*x)) +
    (y * (z*x + -(x*z)) + -((z*x + -(x*z))*y)) +
    (z * (x*y + -(y*x)) + -((x*y + -(y*x))*z)) = 0
  noncomm_ring

lemma chooseEq (n k : Nat) : natChoose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [natChoose]
  | succ n ih => cases k <;> simp [natChoose, Nat.choose_succ_succ, ih]

lemma sumEq (f : Nat → Int) (n : Nat) : sumTo f n = ∑ k ∈ Finset.range (n+1), f k := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, Finset.sum_range_succ, ih]

lemma primYes (c : Int) : IsPrimDP (primDP c) := by
  constructor
  · intro i j
    cases i with
    | zero =>
      change primDP c (0+j) = 0 * oneDP j + 1 * primDP c j
      simp
    | succ i =>
      cases j with
      | zero =>
        change primDP c (i+1) = primDP c (i+1) * 1 + 0 * 0
        simp
      | succ j =>
        change primDP c (i+1+(j+1)) = primDP c (i+1)*0 + 0*primDP c (j+1)
        rw [show i+1+(j+1) = i+j+2 by omega]
        change (0 : Int) = _
        simp
  · rfl

lemma groupYes (c : Int) : IsGroupDP (expDP c) := by
  exact ⟨fun i j => pow_add c i j, pow_zero c⟩

lemma primClass (p : DPSeries) (h : IsPrimDP p) : p = primDP (p 1) := by
  funext n
  rcases n with _ | _ | n
  · exact h.2
  · rfl
  · have he := h.1 (n+1) 1
    simpa [coprodDP, oneDP, primDP] using he

lemma groupClass (g : DPSeries) (h : IsGroupDP g) : g = expDP (g 1) := by
  funext n
  induction n with
  | zero => simpa [expDP, counitDP] using h.2
  | succ n ih =>
    rw [show g (n+1) = g n * g 1 from h.1 n 1, ih]
    change g 1 ^ n * g 1 = g 1 ^ (n+1)
    rw [pow_succ]

lemma mulExp (c d : Int) : mulDP (expDP c) (expDP d) = expDP (c+d) := by
  funext n
  simp only [mulDP, sumEq, chooseEq, expDP, add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma antExp (c : Int) : antipodeDP (expDP c) = expDP (-c) := by
  funext n
  change (-1 : Int)^n * c^n = (-c)^n
  rw [← mul_pow, neg_one_mul]

def concrete : HopfAlg where
  H := Bool → Int
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  T := Bool → Bool → Int
  tZero := 0
  tAdd := (· + ·)
  tNeg := Neg.neg
  tMul := (· * ·)
  pure f g i j := f i * g j
  tAdd_assoc := add_assoc
  tAdd_comm := add_comm
  tZero_add := zero_add
  tAdd_neg := add_neg_cancel
  tLeft_distrib := mul_add
  tRight_distrib := add_mul
  pure_mul := by intros; funext i j; simp; ring
  pure_add_left := by intros; funext i j; simp [add_mul]
  pure_add_right := by intros; funext i j; simp [mul_add]
  pure_neg_left := by intros; funext i j; simp
  pure_neg_right := by intros; funext i j; simp
  pure_zero_left := by intros; funext i j; simp
  pure_zero_right := by intros; funext i j; simp
  coprod f i j := f (xor i j)
  counit f := f false
  antipode := id
  coprod_add := by intros; rfl
  coprod_neg := by intros; rfl
  coprod_zero := rfl
  coprod_one := by funext i j; simp
  coprod_mul := by intros; rfl
  counit_add := by intros; rfl
  counit_neg := by intros; rfl
  counit_zero := rfl
  counit_one := rfl
  counit_mul := by intros; rfl
  antipode_one := rfl
  antipode_prim_law := by
    intro x h hc
    funext i
    have he := congrFun (congrFun h i) i
    cases i <;> simp at he ⊢ <;> omega
  antipode_group_law := by
    intro g h hc
    constructor <;> funext i <;>
      have he := congrFun (congrFun h i) i
      <;> cases i <;> simpa [hc] using he.symm

lemma witness : ∃ (A : HopfAlg) (g₁ g₂ x : A.H), IsGrouplike A g₁ ∧ IsGrouplike A g₂ ∧
    g₁ ≠ g₂ ∧ A.counit x = 0 ∧ ¬ IsPrimitive A x := by
  refine ⟨concrete, fun _ => 1, fun i => if i then -1 else 1,
    fun i => if i then 1 else 0, ?_, ?_, ?_, rfl, ?_⟩
  · constructor
    · funext i j; cases i <;> cases j <;> rfl
    · rfl
  · constructor
    · funext i j; cases i <;> cases j <;> rfl
    · rfl
  · intro h
    have he := congrFun h true
    norm_num at he
  · intro h
    have he := congrFun (congrFun h.1 true) true
    change (0 : Int) = 1*1+1*1 at he
    norm_num at he

end OMA.P_mo_410792

open OMA.P_mo_410792

theorem OMA.solution : type_of% @OMA.S_mo_410792.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, mulExp, antExp, ?_, ?_⟩, witness, ?_⟩
  · intro A
    refine ⟨pzero A, padd A, pneg A, pbr A, ?_, jac A⟩
    intro x hx
    letI := hr A
    have h := A.antipode_prim_law x hx.1 hx.2
    rw [A.antipode_one, A.mul_one, A.one_mul] at h
    exact eq_neg_of_add_eq_zero_left (show A.antipode x + x = 0 from h)
  · intro A
    refine ⟨⟨A.coprod_one,A.counit_one⟩, ?_, fun g h => A.antipode_group_law g h.1 h.2⟩
    intro g h hg hh
    simp [IsGrouplike, A.coprod_mul, hg.1, hh.1, A.pure_mul, A.counit_mul, hg.2, hh.2]
  · intro A B f
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp [IsPrimitive, f.map_coprod, hx.1, f.map_tAdd, f.map_pure, f.map_one, f.map_counit, hx.2]
    · intro x y
      simp [HopfAlg.bracket, f.map_add, f.map_neg, f.map_mul]
    · intro g hg
      simp [IsGrouplike, f.map_coprod, hg.1, f.map_pure, f.map_counit, hg.2]
  · intro p
    exact ⟨primClass p, fun h => h.symm ▸ primYes (p 1)⟩
  · intro g
    exact ⟨groupClass g, fun h => h.symm ▸ groupYes (g 1)⟩
  · exact fun c => ⟨primYes c, groupYes c⟩
  · intro c
    rw [antExp, mulExp, add_neg_cancel]
    funext n
    cases n <;> simp [expDP, oneDP]
  · intro c
    simp [logDP, expDP]
  · refine ⟨primYes 1, rfl, fun h => ?_, groupYes 2, rfl, fun h => ?_, ?_⟩
    · have he := h.2
      change (0 : Int) = 1 at he
      omega
    · have he := h.2
      change (1 : Int) = 0 at he
      omega
    · exact mulExp 2 3
