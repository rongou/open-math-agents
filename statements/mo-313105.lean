import Mathlib.Algebra.Ring.Int.Defs

namespace OMA.S_mo_313105

/-- Finite sum `∑_{k=0}^{n-1} f k` in a commutative ring. -/
def finSumLt {R : Type*} [CommRing R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSumLt n f + f n

/-- Finite sum `∑_{j=0}^{n-1} f j hj` with an explicit bound `j < n` for well-founded recursion. -/
def finSumBelow {R : Type*} [CommRing R] : (n : Nat) → ((j : Nat) → j < n → R) → R
  | 0, _ => 0
  | n + 1, f =>
    finSumBelow n (fun j hj => f j (Nat.lt_succ_of_lt hj)) + f n (Nat.lt_succ_self n)

/-- Formal power series in 1, 2, 3, and 4 variables over `R`. -/
abbrev FPS1 (R : Type*) := Nat → R
abbrev FPS2 (R : Type*) := Nat → Nat → R
abbrev FPS3 (R : Type*) := Nat → Nat → Nat → R
abbrev FPS4 (R : Type*) := Nat → Nat → Nat → Nat → R

/-- Cauchy product of 2-variable formal power series. -/
def fps2Mul {R : Type*} [CommRing R] (f g : FPS2 R) : FPS2 R :=
  fun a b =>
    finSumLt (a + 1) fun i =>
      finSumLt (b + 1) fun j =>
        f i j * g (a - i) (b - j)

/-- Multiplicative unit in `FPS3 R`. -/
def fps3One {R : Type*} [CommRing R] : FPS3 R :=
  fun a b c => if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0

/-- Cauchy product in `FPS3 R`. -/
def fps3Mul {R : Type*} [CommRing R] (f g : FPS3 R) : FPS3 R :=
  fun a b c =>
    finSumLt (a + 1) fun i =>
      finSumLt (b + 1) fun j =>
        finSumLt (c + 1) fun k =>
          f i j k * g (a - i) (b - j) (c - k)

/-- Natural-number powers in `FPS3 R`. -/
def fps3Pow {R : Type*} [CommRing R] (f : FPS3 R) : Nat → FPS3 R
  | 0 => fps3One
  | n + 1 => fps3Mul (fps3Pow f n) f

/-- Coordinate series `x` and `z` in `FPS3 R`. -/
def fps3X {R : Type*} [CommRing R] : FPS3 R :=
  fun a b c => if a = 1 ∧ b = 0 ∧ c = 0 then 1 else 0

def fps3Z {R : Type*} [CommRing R] : FPS3 R :=
  fun a b c => if a = 0 ∧ b = 0 ∧ c = 1 then 1 else 0

/-- Embedding `F(x, y)` and `F(y, z)` into `FPS3 R`. -/
def fps3OfXY {R : Type*} [CommRing R] (F : FPS2 R) : FPS3 R :=
  fun a b c => if c = 0 then F a b else 0

def fps3OfYZ {R : Type*} [CommRing R] (F : FPS2 R) : FPS3 R :=
  fun a b c => if a = 0 then F b c else 0

/-- Composition `F(G(x, y, z), H(x, y, z))` for series `G, H` with zero constant term. -/
def fps3Comp {R : Type*} [CommRing R] (F : FPS2 R) (G H : FPS3 R) : FPS3 R :=
  fun a b c =>
    finSumLt (a + b + c + 1) fun m =>
      finSumLt (a + b + c + 1 - m) fun n =>
        F m n * fps3Mul (fps3Pow G m) (fps3Pow H n) a b c

/-- A 1-dimensional commutative formal group law over `R`. -/
structure IsFormalGroupLaw {R : Type*} [CommRing R] (F : FPS2 R) : Prop where
  unit_left : ∀ a, F a 0 = if a = 1 then 1 else 0
  unit_right : ∀ b, F 0 b = if b = 1 then 1 else 0
  comm : ∀ a b, F a b = F b a
  assoc : fps3Comp F (fps3OfXY F) fps3Z = fps3Comp F fps3X (fps3OfYZ F)

/-- Oddness condition `F(x, -x) = 0` (vanishing on `CP^1`-bundles). -/
def IsOddFGL {R : Type*} [CommRing R] (F : FPS2 R) : Prop :=
  ∀ n, finSumLt (n + 1) (fun i => (-1 : R) ^ (n - i) * F i (n - i)) = 0

/-- Addition, subtraction, and Cauchy product in `FPS4 R`. -/
def fps4Add {R : Type*} [CommRing R] (f g : FPS4 R) : FPS4 R :=
  fun a b c d => f a b c d + g a b c d

def fps4Sub {R : Type*} [CommRing R] (f g : FPS4 R) : FPS4 R :=
  fun a b c d => f a b c d - g a b c d

def fps4Mul {R : Type*} [CommRing R] (f g : FPS4 R) : FPS4 R :=
  fun a b c d =>
    finSumLt (a + 1) fun i =>
      finSumLt (b + 1) fun j =>
        finSumLt (c + 1) fun k =>
          finSumLt (d + 1) fun l =>
            f i j k l * g (a - i) (b - j) (c - k) (d - l)

/-- Formal difference series `d_{ij} = F(t_j, -t_i)` in `FPS4 R`. -/
def fps4Diff12 {R : Type*} [CommRing R] (F : FPS2 R) : FPS4 R :=
  fun a b c d => if c = 0 ∧ d = 0 then (-1 : R) ^ a * F b a else 0

def fps4Diff13 {R : Type*} [CommRing R] (F : FPS2 R) : FPS4 R :=
  fun a b c d => if b = 0 ∧ d = 0 then (-1 : R) ^ a * F c a else 0

def fps4Diff14 {R : Type*} [CommRing R] (F : FPS2 R) : FPS4 R :=
  fun a b c d => if b = 0 ∧ c = 0 then (-1 : R) ^ a * F d a else 0

def fps4Diff23 {R : Type*} [CommRing R] (F : FPS2 R) : FPS4 R :=
  fun a b c d => if a = 0 ∧ d = 0 then (-1 : R) ^ b * F c b else 0

def fps4Diff24 {R : Type*} [CommRing R] (F : FPS2 R) : FPS4 R :=
  fun a b c d => if a = 0 ∧ c = 0 then (-1 : R) ^ b * F d b else 0

def fps4Diff34 {R : Type*} [CommRing R] (F : FPS2 R) : FPS4 R :=
  fun a b c d => if a = 0 ∧ b = 0 then (-1 : R) ^ c * F d c else 0

/-- Ochanine's 4-term functional equation expressing vanishing of the associated genus on
`CP^3`-bundles:
`d_{23} d_{24} d_{34} - d_{13} d_{14} d_{34} + d_{12} d_{14} d_{24} - d_{12} d_{13} d_{23} = 0`
in `R[[t_1, t_2, t_3, t_4]]`, where `d_{ij} = F(t_j, -t_i)`. -/
def VanishesOnCP3Bundles {R : Type*} [CommRing R] (F : FPS2 R) : Prop :=
  let d12 := fps4Diff12 F
  let d13 := fps4Diff13 F
  let d14 := fps4Diff14 F
  let d23 := fps4Diff23 F
  let d24 := fps4Diff24 F
  let d34 := fps4Diff34 F
  fps4Sub
    (fps4Add
      (fps4Sub (fps4Mul (fps4Mul d23 d24) d34) (fps4Mul (fps4Mul d13 d14) d34))
      (fps4Mul (fps4Mul d12 d14) d24))
    (fps4Mul (fps4Mul d12 d13) d23) =
  fun _ _ _ _ => 0

/-- Even coefficients of the quartic radicand `1 - 2 δ t^2 + ε t^4`. -/
def eulerRadCoeff {R : Type*} [CommRing R] (δ ε : R) : Nat → R
  | 0 => 1
  | 1 => -(2 * δ)
  | 2 => ε
  | _ + 3 => 0

/-- Even coefficients `s_m` of `s(t) = sqrt(1 - 2 δ t^2 + ε t^4) = ∑ s_m t^{2m}` over any
commutative ring with `2 * u = 1`. -/
def eulerSqrtEven {R : Type*} [CommRing R] (u δ ε : R) : Nat → R
  | 0 => 1
  | m + 1 =>
    u * (eulerRadCoeff δ ε (m + 1) -
      finSumBelow m fun j _ =>
        eulerSqrtEven u δ ε (j + 1) * eulerSqrtEven u δ ε (m - j))

/-- The square-root power series `s(t) = sqrt(1 - 2 δ t^2 + ε t^4)` in `FPS1 R`. -/
def eulerSqrt {R : Type*} [CommRing R] (u δ ε : R) : FPS1 R :=
  fun k => if k % 2 = 0 then eulerSqrtEven u δ ε (k / 2) else 0

/-- Euler's formal group law `F_{δ, ε}(x, y) = (x s(y) + y s(x)) / (1 - ε x^2 y^2)` in `FPS2 R`. -/
def eulerFGL {R : Type*} [CommRing R] (u δ ε : R) : FPS2 R :=
  fps2Mul
    (fun a b =>
      (if a = 1 then eulerSqrt u δ ε b else 0) +
      (if b = 1 then eulerSqrt u δ ε a else 0))
    (fun a b => if a = b ∧ a % 2 = 0 then ε ^ (a / 2) else 0)

/-- Integral Ochanine theorem (mo-313105):
1. Over any commutative ring `R` in which `2` is invertible (`2 * u = 1`), Euler's formal group
   law `eulerFGL u δ ε` is an odd commutative formal group law satisfying `VanishesOnCP3Bundles`,
   with coefficients `c_{1,2} = -δ`, `c_{2,3} = ε`, and `2 * c_{1,4} = ε - δ^2`.
2. Conversely, over any commutative ring `R` with `2 * u = 1` (in particular, every
   `Z[1/2]`-algebra and hence every `Z[1/6]`-algebra), every formal group law `F` satisfying
   `VanishesOnCP3Bundles` is uniquely a specialization `eulerFGL u δ ε`.
3. Sharpness of the inverted prime set `{2}`: over `Int`, there is no formal group law
   satisfying `VanishesOnCP3Bundles` with `F 1 2 = 0` and `F 2 3 = 1` (so inverting `2` is
   necessary), whereas there exists a nontrivial commutative ring of characteristic `3`
   (`3 = 0`) in which `2` is invertible (so inverting `3` is not necessary). -/
theorem main :
    (∀ (R : Type) [CommRing R] (u δ ε : R), 2 * u = 1 →
      IsFormalGroupLaw (eulerFGL u δ ε) ∧
      IsOddFGL (eulerFGL u δ ε) ∧
      VanishesOnCP3Bundles (eulerFGL u δ ε) ∧
      eulerFGL u δ ε 1 2 = -δ ∧
      eulerFGL u δ ε 2 3 = ε ∧
      2 * eulerFGL u δ ε 1 4 = ε - δ ^ 2) ∧
    (∀ (R : Type) [CommRing R] (u : R), 2 * u = 1 →
      ∀ (F : FPS2 R), IsFormalGroupLaw F → VanishesOnCP3Bundles F →
        ∃ δ ε : R, F = eulerFGL u δ ε ∧
          ∀ δ' ε' : R, F = eulerFGL u δ' ε' → δ' = δ ∧ ε' = ε) ∧
    (¬ ∃ F : FPS2 Int, IsFormalGroupLaw F ∧ VanishesOnCP3Bundles F ∧
        F 1 2 = 0 ∧ F 2 3 = 1) ∧
    (∃ (R : Type) (_ : CommRing R) (u : R),
      (2 : R) * u = 1 ∧ (3 : R) = 0 ∧ (1 : R) ≠ 0) := by
  sorry

end OMA.S_mo_313105
