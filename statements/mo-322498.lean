import Mathlib.Logic.Basic

/-!
# Moving curves in very ample linear systems on the Hirzebruch surface F_2 (MO 322498)

Formalization of both questions on the second Hirzebruch surface `F_2`
(`Pic(F_2) = Z C + Z F`, `C^2 = -2`, `C . F = 1`, `F^2 = 0`, `K = -2C - 4F`)
over any field `K` of characteristic not 2, 3, or 5 (in particular `C` and `Q`):

1. **Intersection theory & very-ampleness on `F_2`**:
   Exact intersection pairing `(aC + bF) . (a'C + b'F) = -2 a a' + a b' + a' b`,
   adjunction genus `2 p_a(D) - 2 = D^2 + D . K`, and Hartshorne V.2.18
   very-ampleness (`a > 0 /\ b > 2a`):
   - `2C + 5F` is very ample with `(2C + 5F)^2 = 12` and `p_a = 2`;
   - `C + 2F` is not very ample with `(C + 2F)^2 = 2` and `p_a = 0`;
   - `(2C + 5F) . (C + 2F) = 5`, `(2C + 5F) . C = 1`, `(2C + 5F) . F = 2`.
2. **Question 1 (affirmative via explicit globally smooth curve in `|2C + 5F|`)**:
   The curve `D_1 = { x_0^5 y_0^2 + x_1^3 y_0 y_1 + x_0 y_1^2 = 0 }` in `|2C + 5F|`
   is globally smooth on all four standard affine charts `U_10, U_00, U_11, U_01`
   of `F_2`, and meets the smooth curve `D_2 = { y_1 = 0 } in |C + 2F|` at a
   single point (`x = 0` in `U_10`, disjoint on `U_00`) with exact multiplicity 5
   (`p_10(x, 0) = x^5`).
3. **Question 2 (affirmative via explicit globally smooth curve in `|2C + 5F|`)**:
   The curve `D'_1 = { (x_1^5 + x_0^5) y_0^2 + x_0 y_1^2 = 0 }` in `|2C + 5F|`
   is globally smooth on all four affine charts `U_11, U_10, U_01, U_00` of `F_2`,
   passes through `p = C cap F` (`(0, 0)` in `U_11`), meets `C = { y_0 = 0 }`
   only at `p` with multiplicity 1 (`q_11(x, 0) = x`, `q_01(u, 0) = 1`), and
   meets `F = { x_0 = 0 }` only at `p` with multiplicity 2 (`q_11(0, w) = w^2`,
   `q_10(0, y) = 1`).
-/

namespace OMA.S_mo_322498

/-! ### Part 1: Picard Group and Intersection Form of `F_2` -/

/-- Divisor class `a C + b F` in `Pic(F_2) = Z C + Z F`. -/
structure DivF2 where
  a : Int
  b : Int

/-- Intersection pairing on `F_2`: `C^2 = -2`, `C . F = 1`, `F^2 = 0`. -/
def interF2 (D₁ D₂ : DivF2) : Int :=
  -2 * D₁.a * D₂.a + D₁.a * D₂.b + D₂.a * D₁.b

/-- Canonical divisor `K_{F_2} = -2 C - 4 F`. -/
def K_F2 : DivF2 := ⟨-2, -4⟩

/-- Adjunction value `2 p_a(D) - 2 = D^2 + D . K_{F_2}`. -/
def adjValF2 (D : DivF2) : Int :=
  interF2 D D + interF2 D K_F2

/-- Hartshorne V.2.18 very-ampleness criterion on `F_2`: `a > 0` and `b > 2 a`. -/
def IsVeryAmpleF2 (D : DivF2) : Prop :=
  0 < D.a ∧ 2 * D.a < D.b

/-- The `-2`-section `C`. -/
def divC : DivF2 := ⟨1, 0⟩

/-- The fiber class `F`. -/
def divF : DivF2 := ⟨0, 1⟩

/-- The very ample class `2 C + 5 F`. -/
def div2C5F : DivF2 := ⟨2, 5⟩

/-- The class `C + 2 F`. -/
def divC2F : DivF2 := ⟨1, 2⟩

/-! ### Part 2: Concrete Field and Polynomial Charts on `F_2` -/

/-- Concrete field structure on a type `K`. -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Natural-number scalar embedding into a field `K`. -/
def ofNatF {K : Type} (F : FieldData K) : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNatF F n) F.one

/-- Natural-number power `x^n` in a field `K`. -/
def powF {K : Type} (F : FieldData K) (x : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul (powF F x n) x

/-- Smoothness of a plane affine curve `f(x, y) = 0` with partial derivatives `fx, fy`:
    no point `(x, y)` satisfies `f = fx = fy = 0` simultaneously. -/
def IsSmoothChart {K : Type} (F : FieldData K) (f fx fy : K → K → K) : Prop :=
  ∀ x y, f x y = F.zero → fx x y = F.zero → fy x y = F.zero → False

/-! #### Question 1 Witness: `P_1(x_0, x_1, y_0, y_1) = x_0^5 y_0^2 + x_1^3 y_0 y_1 + x_0 y_1^2` -/

/-- Chart `U_10` (`x_1 = 1, y_0 = 1`) of `P_1`: `x^5 + y + x y^2`. -/
def p1_U10 {K : Type} (F : FieldData K) (x y : K) : K :=
  F.add (F.add (powF F x 5) y) (F.mul x (powF F y 2))

/-- `d/dx` of `p1_U10`: `5 x^4 + y^2`. -/
def p1_U10_dx {K : Type} (F : FieldData K) (x y : K) : K :=
  F.add (F.mul (ofNatF F 5) (powF F x 4)) (powF F y 2)

/-- `d/dy` of `p1_U10`: `1 + 2 x y`. -/
def p1_U10_dy {K : Type} (F : FieldData K) (x y : K) : K :=
  F.add F.one (F.mul (ofNatF F 2) (F.mul x y))

/-- Chart `U_00` (`x_0 = 1, y_0 = 1`) of `P_1`: `1 + u^3 v + v^2`. -/
def p1_U00 {K : Type} (F : FieldData K) (u v : K) : K :=
  F.add (F.add F.one (F.mul (powF F u 3) v)) (powF F v 2)

/-- `d/du` of `p1_U00`: `3 u^2 v`. -/
def p1_U00_du {K : Type} (F : FieldData K) (u v : K) : K :=
  F.mul (ofNatF F 3) (F.mul (powF F u 2) v)

/-- `d/dv` of `p1_U00`: `u^3 + 2 v`. -/
def p1_U00_dv {K : Type} (F : FieldData K) (u v : K) : K :=
  F.add (powF F u 3) (F.mul (ofNatF F 2) v)

/-- Chart `U_11` (`x_1 = 1, y_1 = 1`) of `P_1`: `x^5 w^2 + w + x`. -/
def p1_U11 {K : Type} (F : FieldData K) (x w : K) : K :=
  F.add (F.add (F.mul (powF F x 5) (powF F w 2)) w) x

/-- `d/dx` of `p1_U11`: `5 x^4 w^2 + 1`. -/
def p1_U11_dx {K : Type} (F : FieldData K) (x w : K) : K :=
  F.add (F.mul (ofNatF F 5) (F.mul (powF F x 4) (powF F w 2))) F.one

/-- `d/dw` of `p1_U11`: `2 x^5 w + 1`. -/
def p1_U11_dw {K : Type} (F : FieldData K) (x w : K) : K :=
  F.add (F.mul (ofNatF F 2) (F.mul (powF F x 5) w)) F.one

/-- Chart `U_01` (`x_0 = 1, y_1 = 1`) of `P_1`: `w^2 + u^3 w + 1`. -/
def p1_U01 {K : Type} (F : FieldData K) (u w : K) : K :=
  F.add (F.add (powF F w 2) (F.mul (powF F u 3) w)) F.one

/-- `d/du` of `p1_U01`: `3 u^2 w`. -/
def p1_U01_du {K : Type} (F : FieldData K) (u w : K) : K :=
  F.mul (ofNatF F 3) (F.mul (powF F u 2) w)

/-- `d/dw` of `p1_U01`: `2 w + u^3`. -/
def p1_U01_dw {K : Type} (F : FieldData K) (u w : K) : K :=
  F.add (F.mul (ofNatF F 2) w) (powF F u 3)

/-! #### Question 2 Witness: `P_2(x_0, x_1, y_0, y_1) = (x_1^5 + x_0^5) y_0^2 + x_0 y_1^2` -/

/-- Chart `U_11` (`x_1 = 1, y_1 = 1`) of `P_2`: `(1 + x^5) w^2 + x`. -/
def p2_U11 {K : Type} (F : FieldData K) (x w : K) : K :=
  F.add (F.mul (F.add F.one (powF F x 5)) (powF F w 2)) x

/-- `d/dx` of `p2_U11`: `5 x^4 w^2 + 1`. -/
def p2_U11_dx {K : Type} (F : FieldData K) (x w : K) : K :=
  F.add (F.mul (ofNatF F 5) (F.mul (powF F x 4) (powF F w 2))) F.one

/-- `d/dw` of `p2_U11`: `2 (1 + x^5) w`. -/
def p2_U11_dw {K : Type} (F : FieldData K) (x w : K) : K :=
  F.mul (ofNatF F 2) (F.mul (F.add F.one (powF F x 5)) w)

/-- Chart `U_10` (`x_1 = 1, y_0 = 1`) of `P_2`: `1 + x^5 + x y^2`. -/
def p2_U10 {K : Type} (F : FieldData K) (x y : K) : K :=
  F.add (F.add F.one (powF F x 5)) (F.mul x (powF F y 2))

/-- `d/dx` of `p2_U10`: `5 x^4 + y^2`. -/
def p2_U10_dx {K : Type} (F : FieldData K) (x y : K) : K :=
  F.add (F.mul (ofNatF F 5) (powF F x 4)) (powF F y 2)

/-- `d/dy` of `p2_U10`: `2 x y`. -/
def p2_U10_dy {K : Type} (F : FieldData K) (x y : K) : K :=
  F.mul (ofNatF F 2) (F.mul x y)

/-- Chart `U_01` (`x_0 = 1, y_1 = 1`) of `P_2`: `(u^5 + 1) w^2 + 1`. -/
def p2_U01 {K : Type} (F : FieldData K) (u w : K) : K :=
  F.add (F.mul (F.add (powF F u 5) F.one) (powF F w 2)) F.one

/-- `d/du` of `p2_U01`: `5 u^4 w^2`. -/
def p2_U01_du {K : Type} (F : FieldData K) (u w : K) : K :=
  F.mul (ofNatF F 5) (F.mul (powF F u 4) (powF F w 2))

/-- `d/dw` of `p2_U01`: `2 (u^5 + 1) w`. -/
def p2_U01_dw {K : Type} (F : FieldData K) (u w : K) : K :=
  F.mul (ofNatF F 2) (F.mul (F.add (powF F u 5) F.one) w)

/-- Chart `U_00` (`x_0 = 1, y_0 = 1`) of `P_2`: `u^5 + 1 + v^2`. -/
def p2_U00 {K : Type} (F : FieldData K) (u v : K) : K :=
  F.add (F.add (powF F u 5) F.one) (powF F v 2)

/-- `d/du` of `p2_U00`: `5 u^4`. -/
def p2_U00_du {K : Type} (F : FieldData K) (u _v : K) : K :=
  F.mul (ofNatF F 5) (powF F u 4)

/-- `d/dv` of `p2_U00`: `2 v`. -/
def p2_U00_dv {K : Type} (F : FieldData K) (_u v : K) : K :=
  F.mul (ofNatF F 2) v

/-- Main theorem for MO 322498 (*Can we move curves which are members of very ample systems?*):
    1. Exact intersection numbers, genera, and very-ampleness of `2C + 5F` vs `C + 2F` on `F_2`;
    2. Question 1 (affirmative): Over any field `K` with `char(K) notin {2, 3, 5}`,
       `P_1 = x_0^5 y_0^2 + x_1^3 y_0 y_1 + x_0 y_1^2 in |2C + 5F|` is globally smooth
       on all 4 charts of `F_2` and restricts on `D_2 = {y_1 = 0} in |C + 2F|` to `x^5`
       on `U_10` and `1` on `U_00` (unique intersection point of multiplicity 5);
    3. Question 2 (affirmative): Over any field `K` with `char(K) notin {2, 3, 5}`,
       `P_2 = (x_1^5 + x_0^5) y_0^2 + x_0 y_1^2 in |2C + 5F|` is globally smooth on all
       4 charts of `F_2`, restricts on `C = {y_0 = 0}` to `x` on `U_11` and `1` on `U_01`
       (unique intersection at `p = C cap F` of multiplicity 1), and restricts on `F = {x_0 = 0}`
       to `w^2` on `U_11` and `1` on `U_10` (unique intersection at `p` of multiplicity 2). -/
theorem main :
    -- Part 1: Intersection theory & very-ampleness on F_2
    (IsVeryAmpleF2 div2C5F ∧ ¬ IsVeryAmpleF2 divC2F ∧
      interF2 div2C5F div2C5F = 12 ∧ adjValF2 div2C5F = 2 ∧
      interF2 divC2F divC2F = 2 ∧ adjValF2 divC2F = -2 ∧
      interF2 div2C5F divC2F = 5 ∧ interF2 div2C5F divC = 1 ∧
      interF2 div2C5F divF = 2 ∧ interF2 divC divF = 1) ∧
    -- Part 2: Question 1 witness (globally smooth in |2C + 5F|, 5-fold contact with |C + 2F|)
    (∀ {K : Type} (F : FieldData K),
      ofNatF F 2 ≠ F.zero → ofNatF F 3 ≠ F.zero → ofNatF F 5 ≠ F.zero →
      IsSmoothChart F (p1_U10 F) (p1_U10_dx F) (p1_U10_dy F) ∧
      IsSmoothChart F (p1_U00 F) (p1_U00_du F) (p1_U00_dv F) ∧
      IsSmoothChart F (p1_U11 F) (p1_U11_dx F) (p1_U11_dw F) ∧
      IsSmoothChart F (p1_U01 F) (p1_U01_du F) (p1_U01_dw F) ∧
      (∀ x, p1_U10 F x F.zero = powF F x 5) ∧
      (∀ u, p1_U00 F u F.zero = F.one)) ∧
    -- Part 3: Question 2 witness (globally smooth in |2C + 5F|, mult 1 with C and mult 2 with F at p)
    (∀ {K : Type} (F : FieldData K),
      ofNatF F 2 ≠ F.zero → ofNatF F 3 ≠ F.zero → ofNatF F 5 ≠ F.zero →
      IsSmoothChart F (p2_U11 F) (p2_U11_dx F) (p2_U11_dw F) ∧
      IsSmoothChart F (p2_U10 F) (p2_U10_dx F) (p2_U10_dy F) ∧
      IsSmoothChart F (p2_U01 F) (p2_U01_du F) (p2_U01_dw F) ∧
      IsSmoothChart F (p2_U00 F) (p2_U00_du F) (p2_U00_dv F) ∧
      (∀ x, p2_U11 F x F.zero = x) ∧
      (∀ u, p2_U01 F u F.zero = F.one) ∧
      (∀ w, p2_U11 F F.zero w = powF F w 2) ∧
      (∀ y, p2_U10 F F.zero y = F.one)) := by
  sorry

end OMA.S_mo_322498
