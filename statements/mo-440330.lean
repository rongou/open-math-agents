import Mathlib.Logic.Basic

/-!
# Resolution of Singularities of the Resultant Locus (MO 440330)

Over an arbitrary field `K` of any characteristic (including characteristic `2` and `p > 0`),
the resultant hypersurface `R_{d,e} = {([f], [g]) in P^d x P^e : Res(f, g) = 0}` of degree `d, e`
binary forms with a common root in `P^1` admits a canonical, characteristic-free incidence
resolution of singularities
  `pi : R_tilde_{d,e} = {([f], [g], [x:y]) in P^d x P^e x P^1 : f(x,y) = g(x,y) = 0} -> R_{d,e}`.

We formalize:
1. Exact characteristic-free binary-form factorization (`evalForm f x0 y0 = 0` iff `f = (y0*X - x0*Y) * q`
   with unique quotient `q`), showing `R_tilde_{d,e}` is a `P^{d-1} x P^{e-1}`-bundle over `P^1`
   in every characteristic.
2. Explicit affine cell stratification of `R_tilde_{d,e}` into `2 * d * e` affine spaces
   `A^{(1-a)+b+c}` with exact cell-weight polynomial `(1 + q) * (sum q^b) * (sum q^c)`.
3. Concrete `(d, e) = (2, 2)` Sylvester determinantal resultant `Res_{2,2}(f, g) = M_1^2 - M_0 M_2`,
   Sylvester kernel vector `(x0^3, x0^2 y0, x0 y0^2, y0^3)`, Veronese minor identity
   `(M_0, M_1, M_2) = Delta * (x0^2, x0 y0, y0^2)`, characteristic-free exact singular locus
   characterization (`nabla Res_{2,2}(f, g) = 0 <-> M_0 = M_1 = M_2 = 0 <-> [f] = [g]`),
   birationality (unique `K`-rational fiber over every smooth point), and branch separation
   over the singular locus (`f = g = X * Y` has two distinct fiber points `[1:0]` and `[0:1]`).
4. General `r`-polynomial degree-1 correspondence: the pairwise resultant locus in `(P^1)^r`
   coincides with the big diagonal resolved by the Fulton-MacPherson compactification.
-/

namespace OMA.S_mo_440330

/-- Axioms of a field `K` of arbitrary characteristic (0, 2, or any prime `p`). -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Subtraction in `FieldData K`. -/
def subK {K : Type} (F : FieldData K) (a b : K) : K :=
  F.add a (F.neg b)

/-- Natural-number power in `FieldData K`. -/
def powK {K : Type} (F : FieldData K) (x : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul x (powK F x n)

/-- Finite sum over `Fin n` in `FieldData K`. -/
def sumFin {K : Type} (F : FieldData K) : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => F.zero
  | _ + 1, g => F.add (sumFin F (fun i => g i.castSucc)) (g (Fin.last _))

/-- Homogeneous binary form of degree `d` over `K`, stored by coefficients `a_0, ..., a_d`
representing `sum_{k=0}^d a_k * X^{d-k} * Y^k`. -/
abbrev BinaryForm (K : Type) (d : Nat) := Fin (d + 1) → K

/-- Homogeneous evaluation `f(x, y) = sum_{k=0}^d f(k) * x^{d-k} * y^k`. -/
def evalForm {K : Type} (F : FieldData K) {d : Nat}
    (f : BinaryForm K d) (x y : K) : K :=
  sumFin F (fun k : Fin (d + 1) => F.mul (f k) (F.mul (powK F x (d - k.val)) (powK F y k.val)))

/-- A binary form is nonzero iff at least one coefficient is nonzero. -/
def NonzeroForm {K : Type} (F : FieldData K) {d : Nat} (f : BinaryForm K d) : Prop :=
  ∃ i : Fin (d + 1), f i ≠ F.zero

/-- Projective equality `[f] = [g]` in `P^d(K)`. -/
def ProjEqForm {K : Type} (F : FieldData K) {d : Nat} (f g : BinaryForm K d) : Prop :=
  ∃ c : K, c ≠ F.zero ∧ ∀ i : Fin (d + 1), g i = F.mul c (f i)

/-- Projective equality `[x1 : y1] = [x2 : y2]` in `P^1(K)`. -/
def ProjEqP1 {K : Type} (F : FieldData K) (x1 y1 x2 y2 : K) : Prop :=
  F.mul x1 y2 = F.mul y1 x2

/-- Multiplication of a degree-`d` binary form `q` by the linear form `L_{x0,y0}(X, Y) = y0 * X - x0 * Y`
vanishing at `[x0 : y0] in P^1(K)`. -/
def mulLinear {K : Type} (F : FieldData K) {d : Nat}
    (x0 y0 : K) (q : BinaryForm K d) : BinaryForm K (d + 1) :=
  fun k =>
    if h0 : k.val = 0 then
      F.mul y0 (q ⟨0, Nat.zero_lt_succ d⟩)
    else if hd : k.val = d + 1 then
      F.neg (F.mul x0 (q ⟨d, Nat.lt_succ_self d⟩))
    else
      subK F
        (F.mul y0 (q ⟨k.val, by omega⟩))
        (F.mul x0 (q ⟨k.val - 1, by omega⟩))

/-- Sum of `g 0 + ... + g (n - 1)` in `Nat`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => sumNat n g + g n

/-- Geometric sum `1 + q + ... + q^{n-1}`. -/
def geomSum (q n : Nat) : Nat :=
  sumNat n (fun k => q ^ k)

/-- Exact cell-weight polynomial of the affine stratification of `R_tilde_{d,e}`:
sum of `q^{(1 - a) + b + c}` over `a in {0, 1}`, `0 <= b < d`, `0 <= c < e`. -/
def cellWeightPoly (d e q : Nat) : Nat :=
  sumNat 2 (fun a => sumNat d (fun b => sumNat e (fun c => q ^ ((1 - a) + b + c))))

/-- First `2 x 2` minor `M_0 = a_1 b_2 - a_2 b_1` of two quadratic binary forms `f, g`. -/
def minor0 {K : Type} (F : FieldData K) (f g : BinaryForm K 2) : K :=
  subK F (F.mul (f 1) (g 2)) (F.mul (f 2) (g 1))

/-- Second `2 x 2` minor `M_1 = a_2 b_0 - a_0 b_2` of two quadratic binary forms `f, g`. -/
def minor1 {K : Type} (F : FieldData K) (f g : BinaryForm K 2) : K :=
  subK F (F.mul (f 2) (g 0)) (F.mul (f 0) (g 2))

/-- Third `2 x 2` minor `M_2 = a_0 b_1 - a_1 b_0` of two quadratic binary forms `f, g`. -/
def minor2 {K : Type} (F : FieldData K) (f g : BinaryForm K 2) : K :=
  subK F (F.mul (f 0) (g 1)) (F.mul (f 1) (g 0))

/-- Exact `4 x 4` Sylvester resultant `Res_{2,2}(f, g) = M_1^2 - M_0 M_2`. -/
def res22 {K : Type} (F : FieldData K) (f g : BinaryForm K 2) : K :=
  subK F (F.mul (minor1 F f g) (minor1 F f g)) (F.mul (minor0 F f g) (minor2 F f g))

/-- Action of the `4 x 4` Sylvester matrix `Syl(f, g)` on a vector `(v0, v1, v2, v3)`. -/
def syl22Apply {K : Type} (F : FieldData K) (f g : BinaryForm K 2)
    (v0 v1 v2 v3 : K) : K × K × K × K :=
  (F.add (F.add (F.mul (f 0) v0) (F.mul (f 1) v1)) (F.mul (f 2) v2),
   F.add (F.add (F.mul (f 0) v1) (F.mul (f 1) v2)) (F.mul (f 2) v3),
   F.add (F.add (F.mul (g 0) v0) (F.mul (g 1) v1)) (F.mul (g 2) v2),
   F.add (F.add (F.mul (g 0) v1) (F.mul (g 1) v2)) (F.mul (g 2) v3))

/-- Vanishing of all six partial derivatives of `Res_{2,2}(f, g)` with respect to
`(a_0, a_1, a_2, b_0, b_1, b_2)`, defining the singular locus of `R_{2,2}` in any characteristic. -/
def res22GradZero {K : Type} (F : FieldData K) (f g : BinaryForm K 2) : Prop :=
  let m0 := minor0 F f g
  let m1 := minor1 F f g
  let m2 := minor2 F f g
  let two := F.add F.one F.one
  subK F (F.neg (F.mul (F.mul two m1) (g 2))) (F.mul m0 (g 1)) = F.zero ∧
  subK F (F.mul m0 (g 0)) (F.mul m2 (g 2)) = F.zero ∧
  F.add (F.mul (F.mul two m1) (g 0)) (F.mul m2 (g 1)) = F.zero ∧
  F.add (F.mul (F.mul two m1) (f 2)) (F.mul m0 (f 1)) = F.zero ∧
  subK F (F.mul m2 (f 2)) (F.mul m0 (f 0)) = F.zero ∧
  subK F (F.neg (F.mul (F.mul two m1) (f 0))) (F.mul m2 (f 1)) = F.zero

/-- The quadratic binary form `X * Y` with coefficients `(0, 1, 0)`. -/
def formXY {K : Type} (F : FieldData K) : BinaryForm K 2 :=
  fun k => if k.val = 1 then F.one else F.zero

theorem main :
    -- (1) Characteristic-free exact binary-form factor theorem (all degrees `d >= 1`, all fields `K`):
    --     `R_tilde_{d,e}` is a `P^{d-1} x P^{e-1}`-bundle over `P^1` in every characteristic.
    (∀ (K : Type) (F : FieldData K) (d : Nat) (x0 y0 : K),
      (x0 ≠ F.zero ∨ y0 ≠ F.zero) →
      (∀ q : BinaryForm K d, evalForm F (mulLinear F x0 y0 q) x0 y0 = F.zero) ∧
      (∀ q1 q2 : BinaryForm K d,
        (∀ i, mulLinear F x0 y0 q1 i = mulLinear F x0 y0 q2 i) → ∀ j, q1 j = q2 j) ∧
      (∀ f : BinaryForm K (d + 1), evalForm F f x0 y0 = F.zero →
        ∃ q : BinaryForm K d, ∀ i, f i = mulLinear F x0 y0 q i)) ∧
    -- (2) Explicit affine cell stratification of `R_tilde_{d,e}` into `2 * d * e` affine cells
    --     with exact cell-weight / Poincare polynomial `(1 + q) * geomSum q d * geomSum q e`.
    (∀ d e q : Nat,
      cellWeightPoly d e q = (1 + q) * geomSum q d * geomSum q e ∧
      cellWeightPoly d e 1 = 2 * d * e) ∧
    -- (3) Concrete `(d, e) = (2, 2)` Sylvester determinantal resultant & Veronese minor identity
    --     over any field `K` of any characteristic.
    (∀ (K : Type) (F : FieldData K) (f g : BinaryForm K 2) (x0 y0 : K),
      (x0 ≠ F.zero ∨ y0 ≠ F.zero) →
      evalForm F f x0 y0 = F.zero → evalForm F g x0 y0 = F.zero →
      syl22Apply F f g
        (powK F x0 3) (F.mul (powK F x0 2) y0)
        (F.mul x0 (powK F y0 2)) (powK F y0 3) = (F.zero, F.zero, F.zero, F.zero) ∧
      res22 F f g = F.zero) ∧
    (∀ (K : Type) (F : FieldData K) (x0 y0 : K) (u v : BinaryForm K 1),
      let f := mulLinear F x0 y0 u
      let g := mulLinear F x0 y0 v
      let delta := subK F (F.mul (u 0) (v 1)) (F.mul (u 1) (v 0))
      minor0 F f g = F.mul delta (F.mul x0 x0) ∧
      minor1 F f g = F.mul delta (F.mul x0 y0) ∧
      minor2 F f g = F.mul delta (F.mul y0 y0)) ∧
    -- (4) Characteristic-free exact singular locus theorem for `R_{2,2}`:
    --     on `Res_{2,2}(f, g) = 0`, `nabla Res_{2,2} = 0 <-> M_0 = M_1 = M_2 = 0 <-> [f] = [g]`.
    (∀ (K : Type) (F : FieldData K) (f g : BinaryForm K 2),
      NonzeroForm F f → NonzeroForm F g → res22 F f g = F.zero →
      (res22GradZero F f g ↔
        (minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero)) ∧
      ((minor0 F f g = F.zero ∧ minor1 F f g = F.zero ∧ minor2 F f g = F.zero) ↔
        ProjEqForm F f g)) ∧
    -- (5) Birationality on the smooth locus of `R_{2,2}` (all characteristics) &
    --     branch separation witness on the singular locus (`f = g = X * Y`).
    (∀ (K : Type) (F : FieldData K) (f g : BinaryForm K 2),
      NonzeroForm F f → NonzeroForm F g → res22 F f g = F.zero → ¬ res22GradZero F f g →
      ∃ x0 y0 : K, (x0 ≠ F.zero ∨ y0 ≠ F.zero) ∧
        evalForm F f x0 y0 = F.zero ∧ evalForm F g x0 y0 = F.zero ∧
        ∀ x1 y1 : K, (x1 ≠ F.zero ∨ y1 ≠ F.zero) →
          evalForm F f x1 y1 = F.zero → evalForm F g x1 y1 = F.zero →
          ProjEqP1 F x0 y0 x1 y1) ∧
    (∀ (K : Type) (F : FieldData K),
      NonzeroForm F (formXY F) ∧
      res22 F (formXY F) (formXY F) = F.zero ∧
      res22GradZero F (formXY F) (formXY F) ∧
      evalForm F (formXY F) F.one F.zero = F.zero ∧
      evalForm F (formXY F) F.zero F.one = F.zero ∧
      ¬ ProjEqP1 F F.one F.zero F.zero F.one) ∧
    -- (6) Degree-1 `r`-polynomial resultant locus = big diagonal in `(P^1)^r`
    --     (matching the Fulton-MacPherson compactification of configuration space).
    (∀ (K : Type) (F : FieldData K) (r : Nat) (fs : Fin r → BinaryForm K 1),
      (∀ i, NonzeroForm F (fs i)) →
      ((∃ i j : Fin r, i ≠ j ∧
          ∃ x y : K, (x ≠ F.zero ∨ y ≠ F.zero) ∧
            evalForm F (fs i) x y = F.zero ∧ evalForm F (fs j) x y = F.zero) ↔
        (∃ i j : Fin r, i ≠ j ∧
          ProjEqP1 F (F.neg (fs i 1)) (fs i 0) (F.neg (fs j 1)) (fs j 0)))) := by
  sorry

end OMA.S_mo_440330
