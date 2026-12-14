import Mathlib.Logic.Basic

/-!
# MathOverflow 264451: About Riemann curvature tensor of local reflection

Let `(M, g)` be a Riemannian manifold, `X` a unit vector field, and `f` the local geodesic
reflection with respect to the integral curve of `X` through `p ∈ M`. Its differential
`F = f_{*p} : T_p M → T_p M` is the orthogonal reflection across `ℝ X_p`:
`F(X_p) = X_p` and `F(Y) = -Y` for all `Y ∈ X_p^⊥`.

When `f` is a local isometry, we formalize the exact answers to both questions:
1. **Orthogonal Reflection Algebra**: `F(v) = 2 g(v, X) X - v` is a linear orthogonal involution
   with `(+1)`-eigenspace `ℝ X` and `(-1)`-eigenspace `X^⊥`.
2. **Q1 — Curvature, Ricci, and `∇R` Vanishing Laws**: Because `F` preserves `R_p` and `(∇R)_p`,
   every component of `R_p` or `(∇R)_p` with an odd number of arguments in `X_p^⊥` vanishes
   (in particular `R(Y₁, Y₂, Y₃, X) = 0`, `(∇_{Y₀} R)(Y₁, Y₂, Y₃, Y₄) = 0`, and
   `Ric(X, Y) = 0` for all `Y ∈ X_p^⊥`, so `X_p` is a Ricci eigenvector).
3. **Q2 — Geodesic Vector Field**: Since `F(∇_X X) = ∇_{F X}(F X) = ∇_X X` while constant unit
   length forces `g(∇_X X, X) = 0` (`∇_X X ∈ X^⊥`), we obtain `∇_X X = 0`: every integral curve
   of `X` is a geodesic.
4. **Q1 — Non-Uniqueness of Curvature**: Explicit `F`-invariant algebraic curvature tensors on
   `F³` (the constant sectional curvature family `R_c` and the Riemannian product curvature
   `R_prod(c_⊥)` of `ℝ × S²(c_⊥)`) all satisfy every Riemann symmetry (including the first
   Bianchi identity) and `F`-invariance while taking pairwise distinct sectional curvatures
   `K(e₀, e₁)` and `K(e₁, e₂)`, proving that `R_p` is not uniquely determined.
-/

namespace OMA.S_mo_264451

/-- Commutative ring with an explicit inverse `half` of `2 = 1 + 1` (characteristic `≠ 2`). -/
structure CommRingHalf (K : Type) where
  zero : K
  one : K
  half : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  two_mul_half : mul (add one one) half = one

/-- Inner-product vector space `(V, g)` over a commutative ring `K` with `1/2`. -/
structure InnerProdSpace {K : Type} (R : CommRingHalf K) (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : K → V → V
  g : V → V → K
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  zero_add : ∀ v, add zero v = v
  add_comm : ∀ u v, add u v = add v u
  add_neg : ∀ v, add v (neg v) = zero
  smul_one : ∀ v, smul R.one v = v
  smul_mul : ∀ a b v, smul (R.mul a b) v = smul a (smul b v)
  smul_add : ∀ a u v, smul a (add u v) = add (smul a u) (smul a v)
  add_smul : ∀ a b v, smul (R.add a b) v = add (smul a v) (smul b v)
  g_symm : ∀ u v, g u v = g v u
  g_add_left : ∀ u v w, g (add u v) w = R.add (g u w) (g v w)
  g_smul_left : ∀ a u v, g (smul a u) v = R.mul a (g u v)

/-- Vector subtraction `u - v` in `V`. -/
def vsub {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (u v : V) : V :=
  E.add u (E.neg v)

/-- Orthogonal reflection across the line `K · X`: `F(v) = (2 g(v, X)) · X - v`. -/
def reflect {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X : V) (v : V) : V :=
  vsub E (E.smul (R.mul (R.add R.one R.one) (E.g v X)) X) v

/-- Orthogonal complement predicate `Y ∈ X^⊥`. -/
def IsPerp {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) (X Y : V) : Prop :=
  E.g Y X = R.zero

/-- Algebraic `(0, 4)` Riemann curvature tensor on `(V, g)` satisfying multilinearity,
skew-symmetry in `(1,2)` and `(3,4)`, pair symmetry, and the first Bianchi identity. -/
structure AlgCurvature {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) where
  eval : V → V → V → V → K
  neg_1 : ∀ u v w z, eval (E.neg u) v w z = R.neg (eval u v w z)
  neg_2 : ∀ u v w z, eval u (E.neg v) w z = R.neg (eval u v w z)
  neg_3 : ∀ u v w z, eval u v (E.neg w) z = R.neg (eval u v w z)
  neg_4 : ∀ u v w z, eval u v w (E.neg z) = R.neg (eval u v w z)
  skew_12 : ∀ u v w z, eval u v w z = R.neg (eval v u w z)
  skew_34 : ∀ u v w z, eval u v w z = R.neg (eval u v z w)
  pair_symm : ∀ u v w z, eval u v w z = eval w z u v
  bianchi : ∀ u v w z,
    R.add (R.add (eval u v w z) (eval v w u z)) (eval w u v z) = R.zero

/-- `F`-invariance of an algebraic curvature tensor: `R(F u, F v, F w, F z) = R(u, v, w, z)`. -/
def CurvInv {K V : Type} {R : CommRingHalf K} {E : InnerProdSpace R V}
    (F : V → V) (Rm : AlgCurvature E) : Prop :=
  ∀ u v w z, Rm.eval (F u) (F v) (F w) (F z) = Rm.eval u v w z

/-- Finite sum in `K` over `Fin n`. -/
def ksum {K : Type} (R : CommRingHalf K) : {n : Nat} → (Fin n → K) → K
  | 0, _ => R.zero
  | _ + 1, f => R.add (ksum R (fun i => f i.castSucc)) (f (Fin.last _))

/-- Ricci tensor `Ric(u, v) = ∑_{i : Fin n} R(e_i, u, v, e_i)` with respect to an orthonormal frame. -/
def ricci {K V : Type} {R : CommRingHalf K} {E : InnerProdSpace R V}
    {n : Nat} (e : Fin n → V) (Rm : AlgCurvature E) (u v : V) : K :=
  ksum R (fun i => Rm.eval (e i) u v (e i))

/-- Algebraic `(0, 5)` tensor representing the covariant derivative `∇R`, odd-linear in each slot. -/
structure CovCurvDeriv {K V : Type} {R : CommRingHalf K} (E : InnerProdSpace R V) where
  eval : V → V → V → V → V → K
  neg_1 : ∀ a u v w z, eval (E.neg a) u v w z = R.neg (eval a u v w z)
  neg_2 : ∀ a u v w z, eval a (E.neg u) v w z = R.neg (eval a u v w z)
  neg_3 : ∀ a u v w z, eval a u (E.neg v) w z = R.neg (eval a u v w z)
  neg_4 : ∀ a u v w z, eval a u v (E.neg w) z = R.neg (eval a u v w z)
  neg_5 : ∀ a u v w z, eval a u v w (E.neg z) = R.neg (eval a u v w z)

/-- `F`-invariance of `∇R`. -/
def DerivInv {K V : Type} {R : CommRingHalf K} {E : InnerProdSpace R V}
    (F : V → V) (DR : CovCurvDeriv E) : Prop :=
  ∀ a u v w z, DR.eval (F a) (F u) (F v) (F w) (F z) = DR.eval a u v w z

/-- Standard 3-dimensional vector space `K³`. -/
structure Vec3 (K : Type) where
  x : K
  y : K
  z : K

/-- Standard Euclidean inner-product space on `Vec3 K`. -/
def vec3Space {K : Type} (R : CommRingHalf K) : InnerProdSpace R (Vec3 K) where
  zero := ⟨R.zero, R.zero, R.zero⟩
  add := fun u v => ⟨R.add u.x v.x, R.add u.y v.y, R.add u.z v.z⟩
  neg := fun u => ⟨R.neg u.x, R.neg u.y, R.neg u.z⟩
  smul := fun a u => ⟨R.mul a u.x, R.mul a u.y, R.mul a u.z⟩
  g := fun u v => R.add (R.add (R.mul u.x v.x) (R.mul u.y v.y)) (R.mul u.z v.z)
  add_assoc := fun u v w => by
    cases u; cases v; cases w; dsimp; rw [R.add_assoc, R.add_assoc, R.add_assoc]
  zero_add := fun v => by
    cases v; dsimp; rw [R.zero_add, R.zero_add, R.zero_add]
  add_comm := fun u v => by
    cases u with | mk ux uy uz =>
    cases v with | mk vx vy vz =>
    dsimp; rw [R.add_comm ux vx, R.add_comm uy vy, R.add_comm uz vz]
  add_neg := fun v => by
    cases v; dsimp; rw [R.add_neg, R.add_neg, R.add_neg]
  smul_one := fun v => by
    cases v; dsimp; rw [R.one_mul, R.one_mul, R.one_mul]
  smul_mul := fun a b v => by
    cases v; dsimp; rw [R.mul_assoc, R.mul_assoc, R.mul_assoc]
  smul_add := fun a u v => by
    cases u; cases v; dsimp; rw [R.left_distrib, R.left_distrib, R.left_distrib]
  add_smul := fun a b v => by
    cases v; dsimp
    rw [R.mul_comm (R.add a b), R.left_distrib, R.mul_comm _ a, R.mul_comm _ b,
        R.mul_comm (R.add a b), R.left_distrib, R.mul_comm _ a, R.mul_comm _ b,
        R.mul_comm (R.add a b), R.left_distrib, R.mul_comm _ a, R.mul_comm _ b]
  g_symm := fun u v => by
    cases u with | mk ux uy uz =>
    cases v with | mk vx vy vz =>
    dsimp; rw [R.mul_comm ux vx, R.mul_comm uy vy, R.mul_comm uz vz]
  g_add_left := fun u v w => by
    cases u with | mk ux uy uz =>
    cases v with | mk vx vy vz =>
    cases w with | mk wx wy wz =>
    dsimp
    have rd : ∀ a b c, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := fun a b c => by
      rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
    have swap : ∀ a b c d, R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) :=
      fun a b c d => by
        rw [R.add_assoc a b, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]
    rw [rd, rd, rd, swap (R.mul ux wx) (R.mul vx wx) (R.mul uy wy) (R.mul vy wy), swap]
  g_smul_left := fun a u v => by
    cases u; cases v; dsimp
    rw [R.left_distrib, R.left_distrib, R.mul_assoc, R.mul_assoc, R.mul_assoc]

/-- Standard basis vectors `e₀ = (1,0,0)`, `e₁ = (0,1,0)`, `e₂ = (0,0,1)` of `Vec3 K`. -/
def vec3E0 {K : Type} (R : CommRingHalf K) : Vec3 K := ⟨R.one, R.zero, R.zero⟩
def vec3E1 {K : Type} (R : CommRingHalf K) : Vec3 K := ⟨R.zero, R.one, R.zero⟩
def vec3E2 {K : Type} (R : CommRingHalf K) : Vec3 K := ⟨R.zero, R.zero, R.one⟩

/-- Main theorem resolving MathOverflow 264451. -/
theorem main :
    -- Part 1: Orthogonal reflection F(v) = 2 g(v, X) X - v across ℝ X
    (∀ (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V) (X : V),
      E.g X X = R.one →
      reflect E X X = X ∧
      (∀ Y, IsPerp E X Y → reflect E X Y = E.neg Y) ∧
      (∀ u v, reflect E X (E.add u v) = E.add (reflect E X u) (reflect E X v)) ∧
      (∀ a v, reflect E X (E.smul a v) = E.smul a (reflect E X v)) ∧
      (∀ v, reflect E X (reflect E X v) = v) ∧
      (∀ u v, E.g (reflect E X u) (reflect E X v) = E.g u v) ∧
      (∀ v, reflect E X v = v ↔ v = E.smul (E.g v X) X) ∧
      (∀ v, reflect E X v = E.neg v ↔ IsPerp E X v)) ∧
    -- Part 2: Q1 — Curvature, Ricci eigenvector, and ∇R parity vanishing laws
    (∀ (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V) (X : V),
      E.g X X = R.one →
      (∀ (Rm : AlgCurvature E), CurvInv (reflect E X) Rm →
        -- (2a) All odd-X^⊥ curvature components vanish
        (∀ Y₁ Y₂ Y₃, IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ →
          Rm.eval Y₁ Y₂ Y₃ X = R.zero ∧
          Rm.eval Y₁ Y₂ X Y₃ = R.zero ∧
          Rm.eval Y₁ X Y₂ Y₃ = R.zero ∧
          Rm.eval X Y₁ Y₂ Y₃ = R.zero) ∧
        -- (2b) X is a Ricci eigenvector: Ric(X, Y) = 0 for all Y ∈ X^⊥
        (∀ (n : Nat) (e : Fin (n + 1) → V),
          e ⟨0, by omega⟩ = X →
          (∀ i : Fin n, IsPerp E X (e i.succ)) →
          ∀ Y, IsPerp E X Y → ricci e Rm X Y = R.zero)) ∧
      -- (2c) All odd-X^⊥ components of ∇R vanish
      (∀ (DR : CovCurvDeriv E), DerivInv (reflect E X) DR →
        ∀ Y₀ Y₁ Y₂ Y₃ Y₄,
          IsPerp E X Y₀ → IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ → IsPerp E X Y₄ →
          DR.eval Y₀ Y₁ Y₂ Y₃ Y₄ = R.zero ∧
          DR.eval X Y₁ Y₂ Y₃ X = R.zero ∧
          DR.eval Y₀ Y₁ X X Y₂ = R.zero)) ∧
    -- Part 3: Q2 — Geodesic vector field theorem (∇_X X = 0)
    (∀ (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V) (X nablaXX : V),
      E.g X X = R.one →
      reflect E X nablaXX = nablaXX →
      IsPerp E X nablaXX →
      nablaXX = E.zero) ∧
    -- Part 4: Q1 Non-uniqueness — F-invariant constant-curvature and product curvature families on K³
    (∀ (K : Type) (R : CommRingHalf K),
      R.one ≠ R.zero →
      ∃ (Rm0 Rm1 RmProd : AlgCurvature (vec3Space R)),
        CurvInv (reflect (vec3Space R) (vec3E0 R)) Rm0 ∧
        CurvInv (reflect (vec3Space R) (vec3E0 R)) Rm1 ∧
        CurvInv (reflect (vec3Space R) (vec3E0 R)) RmProd ∧
        Rm0.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero ∧
        Rm0.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.zero ∧
        Rm1.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.one ∧
        Rm1.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one ∧
        RmProd.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero ∧
        RmProd.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one ∧
        Rm0 ≠ Rm1 ∧ Rm0 ≠ RmProd ∧ Rm1 ≠ RmProd) := by
  sorry

end OMA.S_mo_264451
