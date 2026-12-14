import Mathlib.Tactic.Ring

/-!
# Rewriting a Quaternary Cubic as a Sum of Five Cubes (MO-499101)

We formalize the explicit algebraic backbone of Sylvester's pentahedral
algorithm for rewriting a quaternary cubic form
`F(x_0, x_1, x_2, x_3) = ∑_{k=0}^4 λ_k L_k(x)^3` as a sum of five cubes of
linear forms using only the Hessian quartic surface `H = det(Hess F)` and a
quintic resolvent:

1. **Sylvester Hessian formula & adjugate/trace identity**: For the canonical
   pentahedral cubic `F(x) = ∑_{k=0}^4 λ_k L_k(x)^3` with `∑ L_k = 0`, its
   Hessian determinant equals `1296 ∑_{k=0}^4 ∏_{j ≠ k} (λ_j L_j(x))`, and
   the adjugate `B = adj(A)` satisfies `A B = H I_4` and
   `T = ∑_{i,j} A_{ij} B_{ij} = 4 H`.
2. **Ten edges and ten nodes of the Hessian quartic**: `H` vanishes on all ten
   edges `{L_p = L_q = 0}` and has singular points (`H = 0` and `∇H = 0`) at
   all ten vertices `{L_p = L_q = L_r = 0}` of the Sylvester pentahedron,
   determining the five linear forms from the Hessian surface.
3. **General linear equivariance**: Under any coordinate change `x = P y`, the
   transformed cubic is a sum of five cubes of linear forms summing to zero,
   and its Hessian determinant transforms covariantly by `(det P)^2`.
4. **Explicit rational recovery & uniqueness of weights**: Once the five
   pentahedral planes are found, all five weights `λ_0, ..., λ_4` are uniquely
   and explicitly recovered by linear rational formulas requiring no equations
   beyond degree five.
5. **Symmetric quintic resolvent**: The five cube terms `u_k = λ_k L_k(x)^3`
   are the roots of a monic quintic whose leading trace coefficient is `F(x)`
   and whose coefficients are invariant under transpositions of the five forms.
-/

namespace OMA.S_mo_499101

/-- Explicit `3 × 3` determinant over a commutative ring. -/
def det3 {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

/-- The `3` indices of `Fin 4` other than `i`, in increasing order. -/
def minorIdx (i : Fin 4) (k : Fin 3) : Fin 4 :=
  if k.val < i.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

/-- The `(i, j)` cofactor `(-1)^(i+j) det(M_{ij})` of a `4 × 4` matrix. -/
def cofactor4 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) (i j : Fin 4) : R :=
  let r := minorIdx i
  let c := minorIdx j
  let d := det3
    (M (r 0) (c 0)) (M (r 0) (c 1)) (M (r 0) (c 2))
    (M (r 1) (c 0)) (M (r 1) (c 1)) (M (r 1) (c 2))
    (M (r 2) (c 0)) (M (r 2) (c 1)) (M (r 2) (c 2))
  if (i.val + j.val) % 2 = 0 then d else -d

/-- Explicit `4 × 4` determinant via Laplace expansion along row `0`. -/
def det4 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) : R :=
  M 0 0 * cofactor4 M 0 0 + M 0 1 * cofactor4 M 0 1 +
  M 0 2 * cofactor4 M 0 2 + M 0 3 * cofactor4 M 0 3

/-- Classical adjugate `adj(M)_{ij} = cofactor4 M j i`. -/
def adj4 {R : Type*} [CommRing R] (M : Fin 4 → Fin 4 → R) : Fin 4 → Fin 4 → R :=
  fun i j => cofactor4 M j i

/-- Explicit `4 × 4` matrix multiplication. -/
def mul4 {R : Type*} [CommRing R] (A B : Fin 4 → Fin 4 → R) : Fin 4 → Fin 4 → R :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

/-- Transpose of a `4 × 4` matrix. -/
def transpose4 {R : Type*} [CommRing R] (A : Fin 4 → Fin 4 → R) : Fin 4 → Fin 4 → R :=
  fun i j => A j i

/-- Frobenius inner product `T = ∑_{i, j} A_{ij} B_{ij}` from the problem statement. -/
def entrywiseSum4 {R : Type*} [CommRing R] (A B : Fin 4 → Fin 4 → R) : R :=
  (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 0 2 * B 0 2 + A 0 3 * B 0 3) +
  (A 1 0 * B 1 0 + A 1 1 * B 1 1 + A 1 2 * B 1 2 + A 1 3 * B 1 3) +
  (A 2 0 * B 2 0 + A 2 1 * B 2 1 + A 2 2 * B 2 2 + A 2 3 * B 2 3) +
  (A 3 0 * B 3 0 + A 3 1 * B 3 1 + A 3 2 * B 3 2 + A 3 3 * B 3 3)

/-- Matrix-vector action `y ↦ P y` on `Fin 4 → R`. -/
def applyMat4 {R : Type*} [CommRing R] (P : Fin 4 → Fin 4 → R) (y : Fin 4 → R) : Fin 4 → R :=
  fun i => P i 0 * y 0 + P i 1 * y 1 + P i 2 * y 2 + P i 3 * y 3

/-- The five canonical pentahedral linear forms `L_0, ..., L_4` summing to zero. -/
def pentaForm {R : Type*} [CommRing R] (x : Fin 4 → R) (k : Fin 5) : R :=
  match k with
  | ⟨0, _⟩ => x 0
  | ⟨1, _⟩ => x 1
  | ⟨2, _⟩ => x 2
  | ⟨3, _⟩ => x 3
  | ⟨4, _⟩ => -(x 0 + x 1 + x 2 + x 3)

/-- Canonical Sylvester quaternary cubic `F(x) = ∑_{k=0}^4 λ_k L_k(x)^3`. -/
def sylvesterCubic {R : Type*} [CommRing R] (lam : Fin 5 → R) (x : Fin 4 → R) : R :=
  lam 0 * (pentaForm x 0) ^ 3 + lam 1 * (pentaForm x 1) ^ 3 +
  lam 2 * (pentaForm x 2) ^ 3 + lam 3 * (pentaForm x 3) ^ 3 +
  lam 4 * (pentaForm x 4) ^ 3

/-- Exact Hessian matrix `(∂²F / ∂x_i ∂x_j)` of `sylvesterCubic lam`. -/
def sylvesterHessian {R : Type*} [CommRing R] (lam : Fin 5 → R) (x : Fin 4 → R) :
    Fin 4 → Fin 4 → R :=
  fun i j =>
    if i = j then 6 * (lam i.castSucc * x i + lam 4 * pentaForm x 4)
    else 6 * (lam 4 * pentaForm x 4)

/-- Closed-form Sylvester Hessian quartic `1296 ∑_{k=0}^4 ∏_{j ≠ k} (λ_j L_j(x))`. -/
def sylvesterHessianPoly {R : Type*} [CommRing R] (lam : Fin 5 → R) (x : Fin 4 → R) : R :=
  let w0 := lam 0 * pentaForm x 0
  let w1 := lam 1 * pentaForm x 1
  let w2 := lam 2 * pentaForm x 2
  let w3 := lam 3 * pentaForm x 3
  let w4 := lam 4 * pentaForm x 4
  1296 * (w1 * w2 * w3 * w4 + w0 * w2 * w3 * w4 + w0 * w1 * w3 * w4 +
    w0 * w1 * w2 * w4 + w0 * w1 * w2 * w3)

/-- Exact partial derivative `∂H / ∂x_i` of `sylvesterHessianPoly lam`. -/
def hessianGrad {R : Type*} [CommRing R] (lam : Fin 5 → R) (x : Fin 4 → R) (i : Fin 4) : R :=
  let w0 := lam 0 * pentaForm x 0
  let w1 := lam 1 * pentaForm x 1
  let w2 := lam 2 * pentaForm x 2
  let w3 := lam 3 * pentaForm x 3
  let w4 := lam 4 * pentaForm x 4
  match i with
  | ⟨0, _⟩ =>
    1296 * (lam 0 * (w2 * w3 * w4 + w1 * w3 * w4 + w1 * w2 * w4 + w1 * w2 * w3) -
      lam 4 * (w1 * w2 * w3 + w0 * w2 * w3 + w0 * w1 * w3 + w0 * w1 * w2))
  | ⟨1, _⟩ =>
    1296 * (lam 1 * (w2 * w3 * w4 + w0 * w3 * w4 + w0 * w2 * w4 + w0 * w2 * w3) -
      lam 4 * (w1 * w2 * w3 + w0 * w2 * w3 + w0 * w1 * w3 + w0 * w1 * w2))
  | ⟨2, _⟩ =>
    1296 * (lam 2 * (w1 * w3 * w4 + w0 * w3 * w4 + w0 * w1 * w4 + w0 * w1 * w3) -
      lam 4 * (w1 * w2 * w3 + w0 * w2 * w3 + w0 * w1 * w3 + w0 * w1 * w2))
  | ⟨3, _⟩ =>
    1296 * (lam 3 * (w1 * w2 * w4 + w0 * w2 * w4 + w0 * w1 * w4 + w0 * w1 * w2) -
      lam 4 * (w1 * w2 * w3 + w0 * w2 * w3 + w0 * w1 * w3 + w0 * w1 * w2))

/-- Standard basis vector `e_i` in `Fin 4 → K`. -/
def stdBasis {K : Type*} [CommRing K] (i : Fin 4) : Fin 4 → K :=
  fun j => if j = i then 1 else 0

/-- Explicit linear rational recovery of the five Sylvester weights from `F`. -/
def recoverLam {K : Type*} [Field K] (F : (Fin 4 → K) → K) (k : Fin 5) : K :=
  let e01 : Fin 4 → K := fun j => if j = 0 ∨ j = 1 then 1 else 0
  let l4 : K := (F (stdBasis 0) + F (stdBasis 1) - F e01) / 6
  match k with
  | ⟨0, _⟩ => F (stdBasis 0) + l4
  | ⟨1, _⟩ => F (stdBasis 1) + l4
  | ⟨2, _⟩ => F (stdBasis 2) + l4
  | ⟨3, _⟩ => F (stdBasis 3) + l4
  | ⟨4, _⟩ => l4

/-- The monic quintic resolvent `t^5 - e_1 t^4 + e_2 t^3 - e_3 t^2 + e_4 t - e_5`
whose roots are the five cube summands `u_0, ..., u_4`. -/
def quinticResolvent {R : Type*} [CommRing R] (u : Fin 5 → R) (t : R) : R :=
  let e1 := u 0 + u 1 + u 2 + u 3 + u 4
  let e2 :=
    u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 0 * u 4 +
    u 1 * u 2 + u 1 * u 3 + u 1 * u 4 +
    u 2 * u 3 + u 2 * u 4 + u 3 * u 4
  let e3 :=
    u 0 * u 1 * u 2 + u 0 * u 1 * u 3 + u 0 * u 1 * u 4 +
    u 0 * u 2 * u 3 + u 0 * u 2 * u 4 + u 0 * u 3 * u 4 +
    u 1 * u 2 * u 3 + u 1 * u 2 * u 4 + u 1 * u 3 * u 4 +
    u 2 * u 3 * u 4
  let e4 :=
    u 0 * u 1 * u 2 * u 3 + u 0 * u 1 * u 2 * u 4 +
    u 0 * u 1 * u 3 * u 4 + u 0 * u 2 * u 3 * u 4 +
    u 1 * u 2 * u 3 * u 4
  let e5 := u 0 * u 1 * u 2 * u 3 * u 4
  t ^ 5 - e1 * t ^ 4 + e2 * t ^ 3 - e3 * t ^ 2 + e4 * t - e5

theorem main :
    (∀ {R : Type*} [CommRing R] (lam : Fin 5 → R) (x : Fin 4 → R),
      let A := sylvesterHessian lam x
      let B := adj4 A
      det4 A = sylvesterHessianPoly lam x ∧
      (∀ i j : Fin 4, mul4 A B i j = if i = j then det4 A else 0) ∧
      entrywiseSum4 A B = 4 * det4 A) ∧
    (∀ {R : Type*} [CommRing R] (lam : Fin 5 → R) (x : Fin 4 → R),
      (∀ p q : Fin 5, p < q → pentaForm x p = 0 → pentaForm x q = 0 →
        det4 (sylvesterHessian lam x) = 0) ∧
      (∀ p q r : Fin 5, p < q → q < r →
        pentaForm x p = 0 → pentaForm x q = 0 → pentaForm x r = 0 →
        det4 (sylvesterHessian lam x) = 0 ∧ ∀ i : Fin 4, hessianGrad lam x i = 0)) ∧
    (∀ {R : Type*} [CommRing R] (P : Fin 4 → Fin 4 → R) (lam : Fin 5 → R) (y : Fin 4 → R),
      pentaForm (applyMat4 P y) 0 + pentaForm (applyMat4 P y) 1 +
        pentaForm (applyMat4 P y) 2 + pentaForm (applyMat4 P y) 3 +
        pentaForm (applyMat4 P y) 4 = 0 ∧
      det4 (mul4 (transpose4 P) (mul4 (sylvesterHessian lam (applyMat4 P y)) P)) =
        (det4 P) ^ 2 * det4 (sylvesterHessian lam (applyMat4 P y))) ∧
    (∀ {K : Type*} [Field K] (_h6 : (6 : K) ≠ 0) (lam mu : Fin 5 → K),
      (∀ k : Fin 5, recoverLam (sylvesterCubic lam) k = lam k) ∧
      ((∀ x : Fin 4 → K, sylvesterCubic lam x = sylvesterCubic mu x) →
        ∀ k : Fin 5, lam k = mu k)) ∧
    (∀ {R : Type*} [CommRing R] (lam : Fin 5 → R) (x : Fin 4 → R) (t : R),
      let u : Fin 5 → R := fun k => lam k * (pentaForm x k) ^ 3
      quinticResolvent u t =
        (t - u 0) * (t - u 1) * (t - u 2) * (t - u 3) * (t - u 4) ∧
      (∀ k : Fin 5, quinticResolvent u (u k) = 0) ∧
      u 0 + u 1 + u 2 + u 3 + u 4 = sylvesterCubic lam x ∧
      (∀ a b : Fin 5,
        quinticResolvent (fun k => if k = a then u b else if k = b then u a else u k) t =
          quinticResolvent u t)) := by
  sorry

end OMA.S_mo_499101
