import OMAStatements.S_mo_275100
import Mathlib

namespace OMAH
open OMA.S_mo_275100

theorem zmul (R : RingWithHalf) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  have h : R.mul x R.zero = R.add (R.mul x R.zero) (R.mul x R.zero) := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul x R.zero = R.add R.zero (R.mul x R.zero) := (R.zero_add _).symm
    _ = R.add (R.add (R.neg (R.mul x R.zero)) (R.mul x R.zero)) (R.mul x R.zero) := by rw [R.add_left_neg]
    _ = R.add (R.neg (R.mul x R.zero)) (R.mul x R.zero) := by rw [R.add_assoc, ← h]
    _ = R.zero := R.add_left_neg _

local instance i0 (R : RingWithHalf) : Zero R.Carrier := ⟨R.zero⟩
local instance i1 (R : RingWithHalf) : One R.Carrier := ⟨R.one⟩
local instance iA (R : RingWithHalf) : Add R.Carrier := ⟨R.add⟩
local instance iM (R : RingWithHalf) : Mul R.Carrier := ⟨R.mul⟩
local instance iN (R : RingWithHalf) : Neg R.Carrier := ⟨R.neg⟩

local instance inst (R : RingWithHalf) : CommRing R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := fun x => by
    show R.add x R.zero = x
    rw [R.add_comm]; exact R.zero_add x
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := R.add_left_neg
  add_comm := R.add_comm
  left_distrib := R.left_distrib
  right_distrib := fun a b c => by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
  zero_mul := fun a => by
    show R.mul R.zero a = R.zero
    rw [R.mul_comm]; exact zmul R a
  mul_zero := zmul R
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := fun a => by
    show R.mul a R.one = a
    rw [R.mul_comm]; exact R.one_mul a
  mul_comm := R.mul_comm

theorem hadd (R : RingWithHalf) (x y : R.Carrier) : R.add x y = x + y := rfl
theorem hmul (R : RingWithHalf) (x y : R.Carrier) : R.mul x y = x * y := rfl
theorem hneg (R : RingWithHalf) (x : R.Carrier) : R.neg x = -x := rfl
theorem hzero (R : RingWithHalf) : R.zero = 0 := rfl
theorem hone (R : RingWithHalf) : R.one = 1 := rfl
theorem hh (R : RingWithHalf) : (1 + 1) * R.half = 1 := R.two_mul_half

theorem key (R : RingWithHalf) (F : R.Carrier → R.Carrier)
    (hF : ∀ t, F t = F 0 * (1 - (t + t))) : ∀ t, R.half = t → F t = 0 := by
  rintro t rfl
  rw [hF]
  linear_combination (-F 0) * hh R

theorem part1 (R : RingWithHalf) :
    ((∀ ω : Form2 R, hodgeStar (hodgeStar ω) = ω) ∧
     (∀ α β : Form2 R, inner2 (hodgeStar α) β = inner2 α (hodgeStar β)) ∧
     (∀ ω : Form2 R, ∃ ωp ωm : Form2 R,
       ω = addForm2 ωp ωm ∧
       hodgeStar ωp = ωp ∧
       hodgeStar ωm = negForm2 ωm ∧
       inner2 ωp ωm = R.zero ∧
       ∀ ωp' ωm' : Form2 R,
         ω = addForm2 ωp' ωm' → hodgeStar ωp' = ωp' → hodgeStar ωm' = negForm2 ωm' →
         ωp' = ωp ∧ ωm' = ωm)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟩
    simp only [hodgeStar, hneg, neg_neg]
  · rintro ⟨⟩ ⟨⟩
    simp only [inner2, hodgeStar, hadd, hmul, hneg]; ring1
  · rintro ⟨c12, c13, c14, c23, c24, c34⟩
    refine ⟨⟨R.half * (c12 + c34), R.half * (c13 - c24), R.half * (c14 + c23),
             R.half * (c23 + c14), R.half * (c24 - c13), R.half * (c34 + c12)⟩,
            ⟨R.half * (c12 - c34), R.half * (c13 + c24), R.half * (c14 - c23),
             R.half * (c23 - c14), R.half * (c24 + c13), R.half * (c34 - c12)⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [addForm2, Form2.mk.injEq, hadd]
      and_intros <;> (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
    · simp only [hodgeStar, Form2.mk.injEq, hneg]
      and_intros <;> ring1
    · simp only [hodgeStar, negForm2, Form2.mk.injEq, hneg]
      and_intros <;> ring1
    · simp only [inner2, hadd, hmul, hzero]; ring1
    · rintro ⟨p12, p13, p14, p23, p24, p34⟩ ⟨m12, m13, m14, m23, m24, m34⟩ he hp hm
      simp only [addForm2, hodgeStar, negForm2, Form2.mk.injEq, hadd, hneg] at he hp hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      obtain ⟨e1, e2, e3, -, -, -⟩ := hp
      obtain ⟨f1, f2, f3, -, -, -⟩ := hm
      rw [neg_inj] at f2
      subst p34 p13 p14 m34 m13 m23
      simp only [Form2.mk.injEq]
      and_intros <;> (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)

theorem part2 (R : RingWithHalf) :
    ((∀ u : Vec4 R, acsI (acsI u) = neg4 u) ∧
     (∀ u v : Vec4 R, inner4 (acsI u) (acsI v) = inner4 u v) ∧
     (∀ u v : Vec4 R, inner4 (acsI u) v = evalForm2 (omegaPrime R) u v) ∧
     IsType20 (gen20 R) ∧
     IsType02 (gen02 R) ∧
     IsType11 (ofReal2 (omegaPrime R)) ∧
     (∀ α : Form2C R, hodgeStarC α = α ↔
       ∃ z20 z02 z11 : ComplexR R,
         α = addForm2C (addForm2C (smulForm2C z20 (gen20 R)) (smulForm2C z02 (gen02 R)))
                       (smulForm2C z11 (ofReal2 (omegaPrime R)))) ∧
     (∀ α : Form2C R, hodgeStarC α = negForm2C α ↔
       IsType11 α ∧ inner2C α (ofReal2 (omegaPrime R)) = cOfReal R.zero)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩; rfl
  · rintro ⟨⟩ ⟨⟩; simp only [inner4, acsI, hadd, hmul, hneg]; ring1
  · rintro ⟨⟩ ⟨⟩; simp only [inner4, acsI, evalForm2, omegaPrime, hadd, hmul, hneg, hzero, hone]; ring1
  · unfold IsType20; rintro ⟨⟩ ⟨⟩
    simp only [evalForm2C, gen20, addForm2C, smulForm2C, ofReal2, sdW2, sdW3, acsI, cAdd, cMul, cI, cOfReal, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
    and_intros <;> ring1
  · unfold IsType02; rintro ⟨⟩ ⟨⟩
    simp only [evalForm2C, gen02, addForm2C, smulForm2C, ofReal2, sdW2, sdW3, acsI, cAdd, cNeg, cMul, cI, cOfReal, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
    and_intros <;> ring1
  · unfold IsType11; rintro ⟨⟩ ⟨⟩
    simp only [evalForm2C, ofReal2, omegaPrime, acsI, cAdd, cMul, cOfReal, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
    and_intros <;> ring1
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩⟩
    constructor
    · intro hα
      simp only [hodgeStarC, cNeg, Form2C.mk.injEq, ComplexR.mk.injEq, hneg] at hα
      obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, -, -, -⟩ := hα
      subst a6 b6 a2 b2 a4 b4
      refine ⟨⟨R.half * (-a5 + b3), R.half * (-b5 - a3)⟩, ⟨R.half * (-a5 - b3), R.half * (-b5 + a3)⟩, ⟨a1, b1⟩, ?_⟩
      simp only [gen20, gen02, addForm2C, smulForm2C, ofReal2, sdW2, sdW3, omegaPrime, cAdd, cNeg, cMul, cI, cOfReal, Form2C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros
      all_goals first | ring1 | (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
    · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, he⟩
      simp only [gen20, gen02, addForm2C, smulForm2C, ofReal2, sdW2, sdW3, omegaPrime, cAdd, cNeg, cMul, cI, cOfReal, Form2C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone] at he
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := he
      simp only [hodgeStarC, cNeg, Form2C.mk.injEq, ComplexR.mk.injEq, hneg]
      and_intros <;> first | trivial | ring1
  · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩⟩
    constructor
    · intro hα
      simp only [hodgeStarC, negForm2C, cNeg, Form2C.mk.injEq, ComplexR.mk.injEq, hneg, neg_inj] at hα
      obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, -, -, -⟩ := hα
      subst a6 b6 a5 b5 a4 b4
      constructor
      · unfold IsType11; rintro ⟨⟩ ⟨⟩
        simp only [evalForm2C, acsI, cAdd, cMul, cOfReal, ComplexR.mk.injEq, hadd, hmul, hneg, hzero]
        and_intros <;> ring1
      · simp only [inner2C, ofReal2, omegaPrime, cAdd, cMul, cOfReal, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
        and_intros <;> ring1
    · rintro ⟨h11, hin⟩
      have e1 := h11 ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩
      have e2 := h11 ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩
      simp only [evalForm2C, inner2C, ofReal2, omegaPrime, acsI, cAdd, cMul, cOfReal, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, neg_zero] at e1 e2 hin
      simp only [hodgeStarC, negForm2C, cNeg, Form2C.mk.injEq, ComplexR.mk.injEq, hneg]
      and_intros
      all_goals grind

theorem part3 (R : RingWithHalf) :
    ((∀ η : Form3 R, ∃ η21 η12 : Form3C R,
       ofReal3 η = addForm3C η21 η12 ∧
       IsType21 η21 ∧
       IsType12 η12 ∧
       η12 = conjForm3C η21 ∧
       ∀ η21' η12' : Form3C R,
         ofReal3 η = addForm3C η21' η12' → IsType21 η21' → IsType12 η12' →
         η21' = η21 ∧ η12' = η12) ∧
     (∀ η : Form3 R, IsType21 (ofReal3 η) ↔ η = zeroForm3 R) ∧
     (∃ invL : Form3 R → Vec4 R,
       (∀ α : Vec4 R, invL (wedge12 α (omegaPrime R)) = α) ∧
       (∀ η : Form3 R, wedge12 (invL η) (omegaPrime R) = η)) ∧
     (∀ α : Vec4 R,
       let w21 := wedge12C (form1Part10 α) (ofReal2 (omegaPrime R))
       let w12 := wedge12C (form1Part01 α) (ofReal2 (omegaPrime R))
       ofReal3 (wedge12 α (omegaPrime R)) = addForm3C w21 w12 ∧
       IsType21 w21 ∧
       IsType12 w12 ∧
       w12 = conjForm3C w21)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨⟨R.half * a, R.half * (-b)⟩, ⟨R.half * b, R.half * a⟩,
             ⟨R.half * c, R.half * (-d)⟩, ⟨R.half * d, R.half * c⟩⟩,
            ⟨⟨R.half * a, R.half * b⟩, ⟨R.half * b, R.half * (-a)⟩,
             ⟨R.half * c, R.half * d⟩, ⟨R.half * d, R.half * (-c)⟩⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [ofReal3, addForm3C, cAdd, cOfReal, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hzero]
      and_intros <;> first | ring1 | (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
    · simp only [IsType21, opJ3, smulForm3C, cNeg, cMul, cI, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> ring1
    · simp only [IsType12, opJ3, smulForm3C, cNeg, cMul, cI, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> ring1
    · simp only [conjForm3C, cConj, Form3C.mk.injEq, ComplexR.mk.injEq, hneg]
      and_intros <;> first | trivial | ring1
    · rintro ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩ ⟨⟨c1, d1⟩, ⟨c2, d2⟩, ⟨c3, d3⟩, ⟨c4, d4⟩⟩ he h21 h12
      simp only [ofReal3, addForm3C, cAdd, cOfReal, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hzero] at he
      simp only [IsType21, IsType12, opJ3, smulForm3C, cNeg, cMul, cI, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone, zero_mul, neg_zero, zero_add, one_mul, neg_mul, neg_neg] at h21 h12
      obtain ⟨⟨rfl, e1⟩, ⟨rfl, e2⟩, ⟨rfl, e3⟩, ⟨rfl, e4⟩⟩ := he
      obtain ⟨⟨p1, p2⟩, -, ⟨p3, p4⟩, -⟩ := h21
      obtain ⟨⟨q1, q2⟩, -, ⟨q3, q4⟩, -⟩ := h12
      subst a2 b2 a4 b4 c2 d2 c4 d4
      have hc1 : c1 = a1 := by linear_combination e2
      have hd1 : d1 = -b1 := by linear_combination -e1
      have hc3 : c3 = a3 := by linear_combination e4
      have hd3 : d3 = -b3 := by linear_combination -e3
      subst hc1 hd1 hc3 hd3
      simp only [Form3C.mk.injEq, ComplexR.mk.injEq]
      and_intros <;> first | trivial | ring1 | (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
  · rintro ⟨a, b, c, d⟩
    constructor
    · intro h
      simp only [IsType21, opJ3, ofReal3, smulForm3C, cNeg, cMul, cI, cOfReal, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone] at h
      obtain ⟨⟨h1, h2⟩, -, ⟨h3, h4⟩, -⟩ := h
      simp only [zeroForm3, Form3.mk.injEq, hzero]
      grind
    · intro h
      rw [h]
      simp only [IsType21, opJ3, zeroForm3, ofReal3, smulForm3C, cNeg, cMul, cI, cOfReal, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> ring1
  · refine ⟨fun η => ⟨η.c134, η.c234, η.c123, η.c124⟩, ?_, ?_⟩
    · rintro ⟨⟩; simp only [wedge12, omegaPrime, Vec4.mk.injEq, hadd, hmul, hneg, hzero, hone]; and_intros <;> ring1
    · rintro ⟨⟩; simp only [wedge12, omegaPrime, Form3.mk.injEq, hadd, hmul, hneg, hzero, hone]; and_intros <;> ring1
  · rintro ⟨a1, a2, a3, a4⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [ofReal3, addForm3C, wedge12, wedge12C, form1Part10, form1Part01, ofReal2, omegaPrime, cAdd, cNeg, cMul, cOfReal, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> first | ring1 | (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
    · simp only [IsType21, opJ3, smulForm3C, wedge12C, form1Part10, ofReal2, omegaPrime, cAdd, cNeg, cMul, cI, cOfReal, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> ring1
    · simp only [IsType12, opJ3, smulForm3C, wedge12C, form1Part01, ofReal2, omegaPrime, cAdd, cNeg, cMul, cI, cOfReal, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> ring1
    · simp only [conjForm3C, cConj, wedge12C, form1Part10, form1Part01, ofReal2, omegaPrime, cAdd, cNeg, cMul, cOfReal, Form3C.mk.injEq, ComplexR.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> ring1

theorem part4 (R : RingWithHalf) :
    ((∀ p q : Vec4 R, ∃ pN pE : Vec4 R,
       p = add4 pN pE ∧
       q = add4 (neg4 (acsI pN)) (acsI pE) ∧
       R.add (inner4 pN pE) (inner4 (neg4 (acsI pN)) (acsI pE)) = R.zero ∧
       altTangential pN (neg4 (acsI pN)) = zeroForm3 R ∧
       altTangential p q = altTangential pE (acsI pE) ∧
       ∀ r : Vec4 R,
         altSelfDual r p q = addForm3 (wedge12 r (omegaPrime R)) (altTangential pE (acsI pE))) ∧
     (∃ invExt : Form3 R → Vec4 R,
       (∀ p : Vec4 R, invExt (altTangential p (acsI p)) = p) ∧
       (∀ η : Form3 R, altTangential (invExt η) (acsI (invExt η)) = η))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p1, p2, p3, p4⟩ ⟨q1, q2, q3, q4⟩
    refine ⟨⟨R.half * (p1 - q2), R.half * (p2 + q1), R.half * (p3 - q4), R.half * (p4 + q3)⟩,
            ⟨R.half * (p1 + q2), R.half * (p2 - q1), R.half * (p3 + q4), R.half * (p4 - q3)⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [add4, Vec4.mk.injEq, hadd]
      and_intros <;> (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
    · simp only [add4, neg4, acsI, Vec4.mk.injEq, hadd, hneg]
      and_intros <;> (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
    · simp only [inner4, neg4, acsI, hadd, hmul, hneg, hzero]; ring1
    · simp only [altTangential, addForm3, wedge12, sdW2, sdW3, neg4, acsI, zeroForm3, Form3.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> ring1
    · simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, Form3.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
    · rintro ⟨r1, r2, r3, r4⟩
      simp only [altSelfDual, altTangential, addForm3, wedge12, omegaPrime, sdW2, sdW3, acsI, Form3.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
  · refine ⟨fun η => ⟨-R.half * η.c124, -R.half * η.c123, R.half * η.c234, R.half * η.c134⟩, ?_, ?_⟩
    · rintro ⟨⟩
      simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, Vec4.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)
    · rintro ⟨⟩
      simp only [altTangential, addForm3, wedge12, sdW2, sdW3, acsI, Form3.mk.injEq, hadd, hmul, hneg, hzero, hone]
      and_intros <;> (rw [← sub_eq_zero]; generalize hT : R.half = t; revert t hT; refine key R _ ?_; intro t; ring1)

end OMAH

theorem OMA.solution : type_of% @OMA.S_mo_275100.main := fun R =>
  ⟨OMAH.part1 R, OMAH.part2 R, OMAH.part3 R, OMAH.part4 R⟩
