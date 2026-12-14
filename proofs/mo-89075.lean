import OMAStatements.S_mo_89075
import Mathlib
-- Credit: @pankajarm

namespace X191w6B
open OMA.S_mo_89075

variable {R S : Type}

lemma add_zero' (r : CommRingData R) (a : R) : r.add a r.zero = a := by
  rw [r.add_comm, r.zero_add]

lemma mul_one' (r : CommRingData R) (a : R) : r.mul a r.one = a := by
  rw [r.mul_comm, r.one_mul]

lemma right_distrib' (r : CommRingData R) (a b c : R) :
    r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c) := by
  rw [r.mul_comm, r.left_distrib, r.mul_comm c, r.mul_comm c]

lemma add_right_neg' (r : CommRingData R) (a : R) : r.add a (r.neg a) = r.zero := by
  rw [r.add_comm, r.add_left_neg]

lemma add_left_cancel' (r : CommRingData R) (a b c : R) (h : r.add a b = r.add a c) : b = c := by
  have := congrArg (r.add (r.neg a)) h
  rwa [← r.add_assoc, ← r.add_assoc, r.add_left_neg, r.zero_add, r.zero_add] at this

lemma mul_zero' (r : CommRingData R) (a : R) : r.mul a r.zero = r.zero := by
  apply add_left_cancel' r (r.mul a r.zero)
  rw [← r.left_distrib, r.zero_add, add_zero']

lemma zero_mul' (r : CommRingData R) (a : R) : r.mul r.zero a = r.zero := by
  rw [r.mul_comm, mul_zero']

abbrev toCR (r : CommRingData R) : CommRing R where
  zero := r.zero
  one := r.one
  add := r.add
  neg := r.neg
  mul := r.mul
  sub := fun a b => r.add a (r.neg b)
  add_assoc := r.add_assoc
  zero_add := r.zero_add
  add_zero := add_zero' r
  add_comm := r.add_comm
  neg_add_cancel := r.add_left_neg
  mul_assoc := r.mul_assoc
  one_mul := r.one_mul
  mul_one := mul_one' r
  left_distrib := r.left_distrib
  right_distrib := right_distrib' r
  zero_mul := zero_mul' r
  mul_zero := mul_zero' r
  mul_comm := r.mul_comm
  nsmul := @nsmulRec R ⟨r.zero⟩ ⟨r.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec R ⟨r.zero⟩ ⟨r.add⟩ ⟨r.neg⟩ (@nsmulRec R ⟨r.zero⟩ ⟨r.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

lemma sp4_in (r : CommRingData R) (c : Fin 10 → R) : InSp4 r (sp4OfCoords r c) := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  unfold InSp4
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords] <;> ring

lemma sp4_eqs (r : CommRingData R) (X : Mat4 R) (h : InSp4 r X) :
    letI := toCR r
    X 3 1 = X 2 0 ∧ X 3 2 = -X 1 0 ∧ X 3 3 = -X 0 0 ∧ X 2 2 = -X 1 1 ∧
      X 2 3 = -X 0 1 ∧ X 1 3 = X 0 2 := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have e := fun i j => congrFun (congrFun h i) j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := e 0 1; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  · have := e 0 2; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  · have := e 0 3; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  · have := e 1 2; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  · have := e 1 3; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  · have := e 2 3; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this

def sp4c (X : Mat4 R) : Fin 10 → R :=
  ![X 0 0, X 1 1, X 0 1, X 0 2, X 0 3, X 1 0, X 1 2, X 2 0, X 2 1, X 3 0]

lemma sp4_coords (r : CommRingData R) (X : Mat4 R) (h : InSp4 r X) :
    sp4OfCoords r (sp4c X) = X := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := sp4_eqs r X h
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  funext i j
  fin_cases i <;> fin_cases j <;> simp [sp4OfCoords, sp4c, hn, hz] <;>
    first | rfl | (simp only [e1, e2, e3, e4, e5, e6]) | skip

lemma sp4_inj (r : CommRingData R) (c1 c2 : Fin 10 → R)
    (h : sp4OfCoords r c1 = sp4OfCoords r c2) : c1 = c2 := by
  have e := fun i j => congrFun (congrFun h i) j
  funext k
  fin_cases k
  · exact e 0 0
  · exact e 1 1
  · exact e 0 1
  · exact e 0 2
  · exact e 0 3
  · exact e 1 0
  · exact e 1 2
  · exact e 2 0
  · exact e 2 1
  · exact e 3 0

lemma sp4_sl4 (r : CommRingData R) (X : Mat4 R) (h : InSp4 r X) : InSl4 r X := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := sp4_eqs r X h
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  unfold InSl4
  simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo]
  linear_combination e3 + e4

lemma m5_in (r : CommRingData R) (c : Fin 5 → R) : InM5 r (m5OfCoords r c) := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  refine ⟨?_, ?_⟩
  · unfold InSl4; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, m5OfCoords] <;> ring
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, m5OfCoords] <;> ring

lemma m5_eqs (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (X : Mat4 R) (h : InM5 r X) :
    letI := toCR r
    X 3 0 = 0 ∧ X 2 1 = 0 ∧ X 1 2 = 0 ∧ X 0 3 = 0 ∧ X 3 1 = -X 2 0 ∧ X 3 2 = X 1 0 ∧
      X 3 3 = X 0 0 ∧ X 2 2 = -X 0 0 ∧ X 1 1 = -X 0 0 ∧ X 2 3 = X 0 1 ∧ X 1 3 = -X 0 2 := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have h2' : 2 * inv2 = 1 := by rw [← htwo]; exact h2
  obtain ⟨ht, hM⟩ := h
  have e := fun i j => congrFun (congrFun hM i) j
  have f00 : X 3 0 + X 3 0 = 0 := by
    have := e 0 0; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have f11 : X 2 1 + X 2 1 = 0 := by
    have := e 1 1; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have f22 : X 1 2 + X 1 2 = 0 := by
    have := e 2 2; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have f33 : X 0 3 + X 0 3 = 0 := by
    have := e 3 3; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have f01 : X 3 1 + X 2 0 = 0 := by
    have := e 0 1; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have f02 : X 3 2 - X 1 0 = 0 := by
    have := e 0 2; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have f03 : X 3 3 - X 0 0 = 0 := by
    have := e 0 3; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have f12 : X 2 2 - X 1 1 = 0 := by
    have := e 1 2; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have f13 : X 2 3 - X 0 1 = 0 := by
    have := e 1 3; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have f23 : X 1 3 + X 0 2 = 0 := by
    have := e 2 3; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at this; first | linear_combination this | linear_combination -this
  have ftr : X 0 0 + X 1 1 + X 2 2 + X 3 3 = 0 := by
    unfold InSl4 at ht; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at ht; linear_combination ht
  have g11 : X 1 1 = -X 0 0 := by
    linear_combination (-(X 0 0 + X 1 1)) * h2' + inv2 * ftr - inv2 * f03 - inv2 * f12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g11, ?_, ?_⟩
  · linear_combination (-(X 3 0)) * h2' + inv2 * f00
  · linear_combination (-(X 2 1)) * h2' + inv2 * f11
  · linear_combination (-(X 1 2)) * h2' + inv2 * f22
  · linear_combination (-(X 0 3)) * h2' + inv2 * f33
  · linear_combination f01
  · linear_combination f02
  · linear_combination f03
  · linear_combination f12 + g11
  · linear_combination f13
  · linear_combination f23

def m5c (X : Mat4 R) : Fin 5 → R := ![X 0 0, X 0 1, X 0 2, X 1 0, X 2 0]

lemma m5_coords (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (X : Mat4 R) (h : InM5 r X) : m5OfCoords r (m5c X) = X := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := m5_eqs r inv2 h2 X h
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  funext i j
  fin_cases i <;> fin_cases j <;> simp [m5OfCoords, m5c, hn, hz] <;>
    first | rfl | (simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]) | skip

lemma m5_inj (r : CommRingData R) (c1 c2 : Fin 5 → R)
    (h : m5OfCoords r c1 = m5OfCoords r c2) : c1 = c2 := by
  have e := fun i j => congrFun (congrFun h i) j
  funext k
  fin_cases k
  · exact e 0 0
  · exact e 0 1
  · exact e 0 2
  · exact e 1 0
  · exact e 2 0

set_option maxHeartbeats 2000000 in
lemma brk0 (r : CommRingData R) (a : Fin 10 → R) (b : Fin 5 → R) :
    InM5 r (mat4Bracket r (sp4OfCoords r a) (m5OfCoords r b)) := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  refine ⟨?_, ?_⟩
  · unfold InSl4; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, m5OfCoords, sp4OfCoords] <;> ring
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, m5OfCoords, sp4OfCoords] <;> ring

lemma brk (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (A B : Mat4 R) (hA : InSp4 r A) (hB : InM5 r B) : InM5 r (mat4Bracket r A B) := by
  rw [← sp4_coords r A hA, ← m5_coords r inv2 h2 B hB]
  exact brk0 r _ _

set_option maxHeartbeats 1000000 in
lemma sq_sym0 (r : CommRingData R) (a : Fin 10 → R) :
    mat4Mul r (mat4Trans (mat4Mul r (sp4OfCoords r a) (sp4OfCoords r a))) (J4 r) =
      mat4Mul r (J4 r) (mat4Mul r (sp4OfCoords r a) (sp4OfCoords r a)) := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords] <;> ring

lemma sq_sym (r : CommRingData R) (A : Mat4 R) (hA : InSp4 r A) :
    mat4Mul r (mat4Trans (mat4Mul r A A)) (J4 r) = mat4Mul r (J4 r) (mat4Mul r A A) := by
  rw [← sp4_coords r A hA]
  exact sq_sym0 r _

def cA (inv2 : R) [Add R] [Mul R] [Sub R] (X : Mat4 R) : Fin 10 → R :=
  ![inv2 * (X 0 0 - X 3 3), inv2 * (X 1 1 - X 2 2), inv2 * (X 0 1 - X 2 3), inv2 * (X 0 2 + X 1 3),
    X 0 3, inv2 * (X 1 0 - X 3 2), X 1 2, inv2 * (X 2 0 + X 3 1), X 2 1, X 3 0]

def cB (inv2 : R) [Add R] [Mul R] [Sub R] (X : Mat4 R) : Fin 5 → R :=
  ![inv2 * (X 0 0 + X 3 3), inv2 * (X 0 1 + X 2 3), inv2 * (X 0 2 - X 1 3), inv2 * (X 1 0 + X 3 2),
    inv2 * (X 2 0 - X 3 1)]

set_option maxHeartbeats 1000000 in
lemma decomp (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (X : Mat4 R) (hX : InSl4 r X) :
    letI := toCR r
    mat4Add r (sp4OfCoords r (cA inv2 X)) (m5OfCoords r (cB inv2 X)) = X := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have h2' : 2 * inv2 = 1 := by rw [← htwo]; exact h2
  have htr : X 0 0 + X 1 1 + X 2 2 + X 3 3 = 0 := by
    unfold InSl4 at hX; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at hX; linear_combination hX
  funext i j
  fin_cases i <;> fin_cases j
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 0 0) * h2' | linear_combination (-(X 0 0)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 0 1) * h2' | linear_combination (-(X 0 1)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 0 2) * h2' | linear_combination (-(X 0 2)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 0 3) * h2' | linear_combination (-(X 0 3)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 1 0) * h2' | linear_combination (-(X 1 0)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 1 1) * h2' - inv2 * htr | linear_combination (-(X 1 1)) * h2' + inv2 * htr | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 1 2) * h2' | linear_combination (-(X 1 2)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 1 3) * h2' | linear_combination (-(X 1 3)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 2 0) * h2' | linear_combination (-(X 2 0)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 2 1) * h2' | linear_combination (-(X 2 1)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 2 2) * h2' - inv2 * htr | linear_combination (-(X 2 2)) * h2' + inv2 * htr | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 2 3) * h2' | linear_combination (-(X 2 3)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 3 0) * h2' | linear_combination (-(X 3 0)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 3 1) * h2' | linear_combination (-(X 3 1)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 3 2) * h2' | linear_combination (-(X 3 2)) * h2' | ring
  · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA, cB] <;>
    first | linear_combination (X 3 3) * h2' | linear_combination (-(X 3 3)) * h2' | ring

set_option maxHeartbeats 1000000 in
lemma uniq0 (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (a : Fin 10 → R) (b : Fin 5 → R) :
    letI := toCR r
    a = cA inv2 (mat4Add r (sp4OfCoords r a) (m5OfCoords r b)) ∧
    b = cB inv2 (mat4Add r (sp4OfCoords r a) (m5OfCoords r b)) := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have h2' : 2 * inv2 = 1 := by rw [← htwo]; exact h2
  refine ⟨?_, ?_⟩
  · funext k
    fin_cases k
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 0)) * h2' | linear_combination (a 0) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 1)) * h2' | linear_combination (a 1) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 2)) * h2' | linear_combination (a 2) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 3)) * h2' | linear_combination (a 3) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 4)) * h2' | linear_combination (a 4) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 5)) * h2' | linear_combination (a 5) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 6)) * h2' | linear_combination (a 6) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 7)) * h2' | linear_combination (a 7) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 8)) * h2' | linear_combination (a 8) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cA] <;>
      first | linear_combination (-(a 9)) * h2' | linear_combination (a 9) * h2' | ring
  · funext k
    fin_cases k
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cB] <;>
      first | linear_combination (-(b 0)) * h2' | linear_combination (b 0) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cB] <;>
      first | linear_combination (-(b 1)) * h2' | linear_combination (b 1) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cB] <;>
      first | linear_combination (-(b 2)) * h2' | linear_combination (b 2) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cB] <;>
      first | linear_combination (-(b 3)) * h2' | linear_combination (b 3) * h2' | ring
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, cB] <;>
      first | linear_combination (-(b 4)) * h2' | linear_combination (b 4) * h2' | ring

lemma decomp_full (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (X : Mat4 R) (hX : InSl4 r X) :
    ∃ (A B : Mat4 R), InSp4 r A ∧ InM5 r B ∧ X = mat4Add r A B ∧
      ∀ (A' B' : Mat4 R), InSp4 r A' → InM5 r B' → X = mat4Add r A' B' →
        A' = A ∧ B' = B := by
  letI := toCR r
  refine ⟨sp4OfCoords r (cA inv2 X), m5OfCoords r (cB inv2 X), sp4_in r _, m5_in r _,
    (decomp r inv2 h2 X hX).symm, ?_⟩
  intro A' B' hA' hB' hX'
  have e1 : A' = sp4OfCoords r (sp4c A') := (sp4_coords r A' hA').symm
  have e2 : B' = m5OfCoords r (m5c B') := (m5_coords r inv2 h2 B' hB').symm
  generalize sp4c A' = a at e1
  generalize m5c B' = b at e2
  subst e1 e2 hX'
  obtain ⟨u1, u2⟩ := uniq0 r inv2 h2 a b
  exact ⟨congrArg _ u1, congrArg _ u2⟩

lemma levP_alpha (r : CommRingData R) : InLeviPrime r (alphaPrime r) ∧ InLevi r (alphaLevi r) := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, alphaPrime]
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, alphaLevi]

set_option maxHeartbeats 1000000 in
lemma levP0 (r : CommRingData R) (a : Fin 10 → R) (c : R)
    (h2 : a 2 = r.zero) (h3 : a 3 = r.zero) (h4 : a 4 = r.zero) (h5 : a 5 = r.zero)
    (h7 : a 7 = r.zero) (h9 : a 9 = r.zero) :
    mat4Bracket r (sp4OfCoords r a) (m5OfCoords r (fun i => if i.val = 0 then c else r.zero)) =
      mat4Zero r := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  rw [hz] at h2 h3 h4 h5 h7 h9
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, sp4OfCoords, m5OfCoords, h2, h3, h4, h5, h7, h9] <;> ring

set_option maxHeartbeats 1000000 in
lemma levP_br (r : CommRingData R) (b : Fin 5 → R)
    (h : mat4Bracket r (alphaPrime r) (m5OfCoords r b) = mat4Zero r) :
    m5OfCoords r b = m5OfCoords r (fun i => if i.val = 0 then b 0 else r.zero) := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have e := fun i j => congrFun (congrFun h i) j
  have b1 : b 1 = 0 := by
    have := e 0 1; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, alphaPrime, m5OfCoords] at this; first | linear_combination this | linear_combination -this | linear_combination 2 * this | linear_combination -2 * this
  have b2 : b 2 = 0 := by
    have := e 0 2; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, alphaPrime, m5OfCoords] at this; first | linear_combination this | linear_combination -this | linear_combination 2 * this | linear_combination -2 * this
  have b3 : b 3 = 0 := by
    have := e 1 0; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, alphaPrime, m5OfCoords] at this; first | linear_combination this | linear_combination -this | linear_combination 2 * this | linear_combination -2 * this
  have b4 : b 4 = 0 := by
    have := e 2 0; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, alphaPrime, m5OfCoords] at this; first | linear_combination this | linear_combination -this | linear_combination 2 * this | linear_combination -2 * this
  congr 1
  funext k
  fin_cases k <;> simp [b1, b2, b3, b4, hz]

lemma levP_iff (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (B : Mat4 R) (hB : InM5 r B) :
    ((∀ X : Mat4 R, InLeviPrime r X → mat4Bracket r X B = mat4Zero r) ↔
      ∃ c : R, B = m5OfCoords r (fun i => if i.val = 0 then c else r.zero)) := by
  have eB : B = m5OfCoords r (m5c B) := (m5_coords r inv2 h2 B hB).symm
  generalize m5c B = b at eB
  subst eB
  constructor
  · intro h
    exact ⟨b 0, levP_br r b (h _ (levP_alpha r).1)⟩
  · rintro ⟨c, hc⟩ X ⟨hs, z1, z2, z3, z4, z5, z6⟩
    rw [hc, ← sp4_coords r X hs]
    exact levP0 r _ c z1 z2 z3 z4 z5 z6

def eX1 (r : CommRingData R) : Mat4 R := sp4OfCoords r (fun i => if i.val = 2 then r.one else r.zero)
def eX2 (r : CommRingData R) : Mat4 R := sp4OfCoords r (fun i => if i.val = 5 then r.one else r.zero)

set_option maxHeartbeats 1000000 in
lemma lev_zero (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (B : Mat4 R) (hB : InM5 r B)
    (h : ∀ X : Mat4 R, InLevi r X → mat4Bracket r X B = mat4Zero r) : B = mat4Zero r := by
  have eB : B = m5OfCoords r (m5c B) := (m5_coords r inv2 h2 B hB).symm
  generalize m5c B = b at eB
  subst eB
  have l1 : InLevi r (eX1 r) := ⟨sp4_in r _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have l2 : InLevi r (eX2 r) := ⟨sp4_in r _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k0 := h _ (levP_alpha r).2
  have k1 := h _ l1
  have k2 := h _ l2
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have h2' : 2 * inv2 = 1 := by rw [← htwo]; exact h2
  have e0 := fun i j => congrFun (congrFun k0 i) j
  have e1 := fun i j => congrFun (congrFun k1 i) j
  have e2 := fun i j => congrFun (congrFun k2 i) j
  have q2 : 2 * b 2 = 0 := by
    have := e0 0 2; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, alphaLevi, m5OfCoords] at this; first | linear_combination this | linear_combination -this | linear_combination 2 * this | linear_combination -2 * this
  have q4 : 2 * b 4 = 0 := by
    have := e0 2 0; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, alphaLevi, m5OfCoords] at this; first | linear_combination this | linear_combination -this | linear_combination 2 * this | linear_combination -2 * this
  have q3 : b 3 = 0 := by
    have := e1 0 0; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, eX1, sp4OfCoords, m5OfCoords] at this; first | linear_combination this | linear_combination -this | linear_combination 2 * this | linear_combination -2 * this
  have q0 : 2 * b 0 = 0 := by
    have := e1 0 1; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, eX1, sp4OfCoords, m5OfCoords] at this; first | linear_combination this | linear_combination -this | linear_combination 2 * this | linear_combination -2 * this
  have q1 : b 1 = 0 := by
    have := e2 0 0; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, eX2, sp4OfCoords, m5OfCoords] at this; first | linear_combination this | linear_combination -this | linear_combination 2 * this | linear_combination -2 * this
  have z0 : b 0 = 0 := by linear_combination (-(b 0)) * h2' + inv2 * q0
  have z2 : b 2 = 0 := by linear_combination (-(b 2)) * h2' + inv2 * q2
  have z4 : b 4 = 0 := by linear_combination (-(b 4)) * h2' + inv2 * q4
  funext i j
  fin_cases i <;> fin_cases j <;> simp [m5OfCoords, mat4Zero, z0, z2, z4, q1, q3, hz, hn]

set_option maxHeartbeats 2000000 in
lemma cover (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (v w : Fin 4 → R) (hω : sympPair r v w = r.zero) :
        InSl4 r (rankOneMat r v w) ∧
        mat4Mul r (rankOneMat r v w) (rankOneMat r v w) = mat4Zero r ∧
        InSp4 r (coverProjSp4 r inv2 v w) ∧
        InM5 r (coverProjM5 r inv2 v w) ∧
        rankOneMat r v w = mat4Add r (coverProjSp4 r inv2 v w) (coverProjM5 r inv2 v w) ∧
        mat4Mul r (coverProjSp4 r inv2 v w) (coverProjSp4 r inv2 v w) = mat4Zero r ∧
        coverProjSp4 r inv2 w v = coverProjSp4 r inv2 v w ∧
        coverProjM5 r inv2 w v = mat4Neg r (coverProjM5 r inv2 v w) := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have h2' : 2 * inv2 = 1 := by rw [← htwo]; exact h2
  have hw : v 0 * w 3 + v 1 * w 2 - v 2 * w 1 - v 3 * w 0 = 0 := by
    unfold sympPair at hω; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo] at hω; linear_combination hω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold InSl4; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination hw
  · funext i j
    fin_cases i <;> fin_cases j
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 0 * (w 3)) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 0 * (w 2)) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 0 * (-(w 1))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 0 * (-(w 0))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 1 * (w 3)) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 1 * (w 2)) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 1 * (-(w 1))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 1 * (-(w 0))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 2 * (w 3)) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 2 * (w 2)) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 2 * (-(w 1))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 2 * (-(w 0))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 3 * (w 3)) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 3 * (w 2)) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 3 * (-(w 1))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat]; linear_combination (v 3 * (-(w 0))) * hw
  · unfold InSp4
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat] <;> ring
  · refine ⟨?_, ?_⟩
    · unfold InSl4; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, rankOneMat]; linear_combination 2 * inv2 * hw
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, rankOneMat] <;> ring
  · funext i j
    fin_cases i <;> fin_cases j
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 0 * (w 3))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 0 * (w 2))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 0 * (-(w 1)))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 0 * (-(w 0)))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 1 * (w 3))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 1 * (w 2))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 1 * (-(w 1)))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 1 * (-(w 0)))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 2 * (w 3))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 2 * (w 2))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 2 * (-(w 1)))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 2 * (-(w 0)))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 3 * (w 3))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 3 * (w 2))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 3 * (-(w 1)))) * h2'
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, coverProjSp4, rankOneMat]
      linear_combination (-(v 3 * (-(w 0)))) * h2'
  · funext i j
    fin_cases i <;> fin_cases j
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 0 * (w 3) - w 0 * (v 3))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 0 * (w 2) - w 0 * (v 2))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 0 * (-(w 1)) - w 0 * (-(v 1)))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 0 * (-(w 0)) - w 0 * (-(v 0)))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 1 * (w 3) - w 1 * (v 3))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 1 * (w 2) - w 1 * (v 2))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 1 * (-(w 1)) - w 1 * (-(v 1)))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 1 * (-(w 0)) - w 1 * (-(v 0)))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 2 * (w 3) - w 2 * (v 3))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 2 * (w 2) - w 2 * (v 2))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 2 * (-(w 1)) - w 2 * (-(v 1)))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 2 * (-(w 0)) - w 2 * (-(v 0)))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 3 * (w 3) - w 3 * (v 3))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 3 * (w 2) - w 3 * (v 2))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 3 * (-(w 1)) - w 3 * (-(v 1)))) * hw
    · simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat]
      linear_combination (inv2 * inv2 * (v 3 * (-(w 0)) - w 3 * (-(v 0)))) * hw
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat] <;> ring
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, rankOneMat] <;> ring

lemma witness (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (h10 : r.one ≠ r.zero) :
        ∃ v0 w0 : Fin 4 → R,
          sympPair r v0 w0 = r.zero ∧
          coverProjSp4 r inv2 v0 w0 ≠ mat4Zero r ∧
          coverProjM5 r inv2 v0 w0 ≠ mat4Zero r ∧
          rankOneMat r v0 w0 ≠ rankOneMat r w0 v0 ∧
          coverProjSp4 r inv2 w0 v0 = coverProjSp4 r inv2 v0 w0 := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have h2' : 2 * inv2 = 1 := by rw [← htwo]; exact h2
  rw [ho, hz] at h10
  have hi : inv2 ≠ 0 := by
    intro h; rw [h, mul_zero] at h2'; exact h10 h2'.symm
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => if i.val = 1 then 1 else 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold sympPair; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo]
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat] at this
    exact hi this
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjM5, rankOneMat] at this
    exact hi this
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, rankOneMat] at this
    exact h10 this
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, coverProjSp4, rankOneMat] <;> ring

open Matrix in
lemma conj_abs [CommRing R] (g gi J a : Matrix (Fin 4) (Fin 4) R) (t : R)
    (h1 : g * gi = 1) (h2 : gi * g = 1) (h3 : gᵀ * J * g = J) (haT : aᵀ = a)
    (haJ : a * J = -(J * a)) (ha3 : a * a * a = a) (htr : Matrix.trace (a * a) = 2) :
    (g * (t • a) * gi)ᵀ * J = -(J * (g * (t • a) * gi)) ∧
    g * (t • a) * gi * (g * (t • a) * gi) * (g * (t • a) * gi) = (t * t) • (g * (t • a) * gi) ∧
    Matrix.trace (g * (t • a) * gi * (g * (t • a) * gi)) = 2 * (t * t) := by
  have k1 : gᵀ * J = J * gi := by
    calc gᵀ * J = gᵀ * J * (g * gi) := by rw [h1, Matrix.mul_one]
      _ = (gᵀ * J * g) * gi := by rw [Matrix.mul_assoc (gᵀ * J)]
      _ = J * gi := by rw [h3]
  have k2 : J * g = giᵀ * J := by
    have hh : giᵀ * gᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc J * g = (giᵀ * gᵀ) * (J * g) := by rw [hh, Matrix.one_mul]
      _ = giᵀ * (gᵀ * J * g) := by simp only [Matrix.mul_assoc]
      _ = giᵀ * J := by rw [h3]
  have e : ∀ Y : Matrix (Fin 4) (Fin 4) R, gi * (g * Y) = Y := by
    intro Y; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · calc (g * (t • a) * gi)ᵀ * J = giᵀ * ((t • a)ᵀ * (gᵀ * J)) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = t • (giᵀ * ((a * J) * gi)) := by
          rw [k1, Matrix.transpose_smul, haT]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = -(t • ((giᵀ * J) * (a * gi))) := by
          rw [haJ]; simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, Matrix.mul_assoc]
      _ = -(J * (g * (t • a) * gi)) := by
          rw [← k2]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Matrix.mul_assoc a a, ← Matrix.mul_assoc (a * a) a, ha3]
    congr 1; ring
  · have hXX : g * (t • a) * gi * (g * (t • a) * gi) = g * ((t * t) • (a * a)) * gi := by
      simp only [Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hXX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.trace_smul,
      htr, smul_eq_mul]
    ring

open Matrix in
set_option maxHeartbeats 1000000 in
lemma conj (r : CommRingData R) (t : R) (g gInv : Mat4 R) (hg : IsSp4Group r g gInv) :
    InSp4 r (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv) ∧
    mat4Mul r (mat4Mul r (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv)
        (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv))
        (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv) =
      mat4Smul r (r.mul t t) (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv) ∧
    mat4Trace r (mat4Mul r (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv)
        (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv)) =
      r.mul r.two (r.mul t t) := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have bM : ∀ A B : Mat4 R, Matrix.of (mat4Mul r A B) = Matrix.of A * Matrix.of B := by
    intro A B; ext i j
    simp [mat4Mul, sum4, Matrix.mul_apply, Fin.sum_univ_four, ha, hm]; ring
  have bT : ∀ A : Mat4 R, Matrix.of (mat4Trans A) = (Matrix.of A)ᵀ := by
    intro A; ext i j; rfl
  have bN : ∀ A : Mat4 R, Matrix.of (mat4Neg r A) = -Matrix.of A := by
    intro A; ext i j; simp [mat4Neg, hn]
  have bS : ∀ (c : R) (A : Mat4 R), Matrix.of (mat4Smul r c A) = c • Matrix.of A := by
    intro c A; ext i j; simp [mat4Smul, hm]
  have bI : Matrix.of (mat4Id r) = 1 := by
    ext i j; simp [mat4Id, Matrix.one_apply, ho, hz]
  have bTr : ∀ A : Mat4 R, mat4Trace r A = Matrix.trace (Matrix.of A) := by
    intro A; simp [mat4Trace, sum4, Matrix.trace, Fin.sum_univ_four, ha]; ring
  obtain ⟨g1, g2, g3⟩ := hg
  have g1' := congrArg Matrix.of g1
  have g2' := congrArg Matrix.of g2
  have g3' := congrArg Matrix.of g3
  rw [bM, bI] at g1' g2'
  rw [bM, bM, bT] at g3'
  have aT : (Matrix.of (alphaPrime r))ᵀ = Matrix.of (alphaPrime r) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [alphaPrime]
  have aJ : Matrix.of (alphaPrime r) * Matrix.of (J4 r) =
      -(Matrix.of (J4 r) * Matrix.of (alphaPrime r)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [alphaPrime, J4, Matrix.mul_apply, Fin.sum_univ_four, ho, hz, hn]
  have a3 : Matrix.of (alphaPrime r) * Matrix.of (alphaPrime r) * Matrix.of (alphaPrime r) =
      Matrix.of (alphaPrime r) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [alphaPrime, Matrix.mul_apply, Fin.sum_univ_four, ho, hz, hn]
  have atr : Matrix.trace (Matrix.of (alphaPrime r) * Matrix.of (alphaPrime r)) = 2 := by
    simp [alphaPrime, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, ho, hz, hn]; norm_num
  obtain ⟨c1, c2, c3⟩ := conj_abs (Matrix.of g) (Matrix.of gInv) (Matrix.of (J4 r))
    (Matrix.of (alphaPrime r)) t g1' g2' g3' aT aJ a3 atr
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.of.injective
    simp only [InSp4, bM, bT, bN, bS]
    exact c1
  · apply Matrix.of.injective
    simp only [bM, bS, hm]
    exact c2
  · rw [bTr]
    simp only [bM, bS, hm, htwo]
    exact c3

lemma tsq (r : CommRingData R) (inv2 : R) (h2 : r.mul r.two inv2 = r.one) (t : R)
    (ht : r.mul t t ≠ r.zero) :
    mat4Sub r (mat4Smul r (r.mul r.two r.two)
        (mat4Mul r (mat4Smul r t (alphaPrime r)) (mat4Smul r t (alphaPrime r))))
      (mat4Smul r (mat4Trace r (mat4Mul r (mat4Smul r t (alphaPrime r))
        (mat4Smul r t (alphaPrime r)))) (mat4Id r)) ≠ mat4Zero r := by
  letI := toCR r
  have ha : ∀ a b : R, r.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : R, r.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : R, r.neg a = -a := fun _ => rfl
  have hz : r.zero = 0 := rfl
  have ho : r.one = 1 := rfl
  have hsub : ∀ a b : R, r.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : r.two = 2 := by show (1 : R) + 1 = 2; norm_num
  have h2' : 2 * inv2 = 1 := by rw [← htwo]; exact h2
  intro h
  have := congrFun (congrFun h 0) 0
  simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, alphaPrime] at this
  apply ht
  rw [hm, hz]
  first | linear_combination inv2 * this - (t * t) * h2' | linear_combination -inv2 * this - (t * t) * h2' | linear_combination inv2 * this + (t * t) * h2' | linear_combination -inv2 * this + (t * t) * h2'

lemma dn_ext {x y : DualNum R} (h1 : x.re = y.re) (h2 : x.du = y.du) : x = y := by
  cases x; cases y; simp_all

def dualCRD (r : CommRingData R) : CommRingData (DualNum R) where
  zero := ⟨r.zero, r.zero⟩
  one := ⟨r.one, r.zero⟩
  add := fun x y => ⟨r.add x.re y.re, r.add x.du y.du⟩
  neg := fun x => ⟨r.neg x.re, r.neg x.du⟩
  mul := fun x y => ⟨r.mul x.re y.re, r.add (r.mul x.re y.du) (r.mul x.du y.re)⟩
  add_assoc := by
    intro a b c; letI := toCR r
    exact dn_ext (r.add_assoc _ _ _) (r.add_assoc _ _ _)
  add_comm := by
    intro a b; exact dn_ext (r.add_comm _ _) (r.add_comm _ _)
  zero_add := by
    intro a; exact dn_ext (r.zero_add _) (r.zero_add _)
  add_left_neg := by
    intro a; exact dn_ext (r.add_left_neg _) (r.add_left_neg _)
  mul_assoc := by
    intro a b c
    letI := toCR r
    exact dn_ext (show a.re * b.re * c.re = a.re * (b.re * c.re) by ring)
      (show a.re * b.re * c.du + (a.re * b.du + a.du * b.re) * c.re =
        a.re * (b.re * c.du + b.du * c.re) + a.du * (b.re * c.re) by ring)
  mul_comm := by
    intro a b
    letI := toCR r
    exact dn_ext (show a.re * b.re = b.re * a.re by ring)
      (show a.re * b.du + a.du * b.re = b.re * a.du + b.du * a.re by ring)
  one_mul := by
    intro a
    letI := toCR r
    exact dn_ext (show 1 * a.re = a.re by ring) (show 1 * a.du + 0 * a.re = a.du by ring)
  left_distrib := by
    intro a b c
    letI := toCR r
    exact dn_ext (show a.re * (b.re + c.re) = a.re * b.re + a.re * c.re by ring)
      (show a.re * (b.du + c.du) + a.du * (b.re + c.re) =
        (a.re * b.du + a.du * b.re) + (a.re * c.du + a.du * c.re) by ring)

lemma dual_exists (r : CommRingData R) : ∃ dr : CommRingData (DualNum R), IsDualRing r dr :=
  ⟨dualCRD r, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

set_option maxHeartbeats 2000000 in
lemma dual_gen (s : CommRingData S) (e : S) (he : s.mul e e = s.zero) :
    let X := sp4OfCoords s (fun i => if i.val = 4 then s.one else if i.val = 7 then e else s.zero)
    InSp4 s X ∧
    mat4Mul s (mat4Mul s X X) X = mat4Zero s ∧
    mat4Trace s (mat4Mul s X X) = s.zero ∧
    InM5 s (mat4Mul s X X) ∧
    mat4Mul s X X = m5OfCoords s (fun i => if i.val = 1 then e else s.zero) ∧
    mat4Mul s (mat4Mul s X X) (mat4Mul s X X) = mat4Zero s := by
  intro X
  letI := toCR s
  have ha : ∀ a b : S, s.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : S, s.mul a b = a * b := fun _ _ => rfl
  have hn : ∀ a : S, s.neg a = -a := fun _ => rfl
  have hz : s.zero = 0 := rfl
  have ho : s.one = 1 := rfl
  have hsub : ∀ a b : S, s.sub a b = a - b := fun a b => (sub_eq_add_neg a b).symm
  have htwo : s.two = 2 := by show (1 : S) + 1 = 2; norm_num
  have hee : e * e = 0 := he
  have hsq : mat4Mul s X X = m5OfCoords s (fun i => if i.val = 1 then e else s.zero) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, X, sp4OfCoords, m5OfCoords]
  refine ⟨sp4_in s _, ?_, ?_, ?_, hsq, ?_⟩
  · rw [hsq]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, X, sp4OfCoords, m5OfCoords, hee]
  · rw [hsq]; simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, m5OfCoords]
  · rw [hsq]; exact m5_in s _
  · rw [hsq]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mat4Mul, sum4, mat4Trans, J4, mat4Neg, mat4Add, mat4Sub, mat4Smul, mat4Zero, mat4Id, mat4Trace, mat4Bracket, ha, hm, hn, hz, ho, hsub, htwo, m5OfCoords, hee]

lemma dual_final (r : CommRingData R) (dr : CommRingData (DualNum R)) (hd : IsDualRing r dr)
    (h10 : r.one ≠ r.zero) :
    ∃ X : Mat4 (DualNum R),
      InSp4 dr X ∧
      mat4Mul dr (mat4Mul dr X X) X = mat4Zero dr ∧
      mat4Trace dr (mat4Mul dr X X) = dr.zero ∧
      InM5 dr (mat4Mul dr X X) ∧
      mat4Mul dr X X ≠ mat4Zero dr ∧
      mat4Mul dr (mat4Mul dr X X) (mat4Mul dr X X) = mat4Zero dr := by
  obtain ⟨hz, ho, hadd, hneg, hmul⟩ := hd
  have he : dr.mul ⟨r.zero, r.one⟩ ⟨r.zero, r.one⟩ = dr.zero := by
    rw [hmul, hz]
    apply dn_ext
    · exact zero_mul' r _
    · show r.add (r.mul r.zero r.one) (r.mul r.one r.zero) = r.zero
      rw [zero_mul' r, mul_zero' r, r.zero_add]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := dual_gen dr ⟨r.zero, r.one⟩ he
  refine ⟨_, c1, c2, c3, c4, ?_, c6⟩
  rw [c5]
  intro h
  have := congrFun (congrFun h 0) 1
  simp only [m5OfCoords, mat4Zero] at this
  rw [hz] at this
  exact h10 (congrArg DualNum.du this)

theorem solution_aux : type_of% @OMA.S_mo_89075.main := by
  intro R r inv2 h2
  refine ⟨fun X hX => sp4_sl4 r X hX, fun c => sp4_in r c,
    fun X hX => ⟨_, sp4_coords r X hX⟩, fun c1 c2 h => sp4_inj r c1 c2 h,
    fun c => m5_in r c, fun X hX => ⟨_, m5_coords r inv2 h2 X hX⟩,
    fun c1 c2 h => m5_inj r c1 c2 h, fun A B hA hB => brk r inv2 h2 A B hA hB,
    fun A hA => sq_sym r A hA, fun X hX => decomp_full r inv2 h2 X hX,
    levP_alpha r, fun B hB => levP_iff r inv2 h2 B hB, fun B hB h => lev_zero r inv2 h2 B hB h,
    fun v w hω => cover r inv2 h2 v w hω, fun h10 => witness r inv2 h2 h10,
    fun t g gInv hg => conj r t g gInv hg, fun t ht => tsq r inv2 h2 t ht,
    ⟨dual_exists r, fun dr hd h10 => dual_final r dr hd h10⟩⟩

end X191w6B

theorem OMA.solution : type_of% @OMA.S_mo_89075.main := X191w6B.solution_aux
