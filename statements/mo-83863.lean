import Mathlib.Algebra.Ring.Defs

/-!
# Explicit Quaternion Orders, Ramification Discriminants, and Artin Invariant Subrings (MO 83863)

We formalize explicit presentations of rank-4 orders over a commutative ring `R`
(modeling `k[[u, v]]`) ramified along plane curves such as `E_8 : v^3 - u^5 = 0` and
`u^4 - v^4 = 0`, together with their splitting homomorphisms into `Mat_2(R)` and Artin's
invariant subring construction `Mat_2(R)^G` under twisted conjugation.
-/

namespace OMA.S_mo_83863

/-- Multiplication in the explicit quaternion order `Λ(f, g)` over `R` with basis `1, i, j, k`
and relations `i^2 = f`, `j^2 = g`, `i * j = k = -j * i`. -/
def quatMul {R : Type*} [CommRing R] (f g : R) (x y : R × R × R × R) : R × R × R × R :=
  let (a0, a1, a2, a3) := x
  let (b0, b1, b2, b3) := y
  (a0 * b0 + f * a1 * b1 + g * a2 * b2 - f * g * a3 * b3,
   a0 * b1 + a1 * b0 - g * a2 * b3 + g * a3 * b2,
   a0 * b2 + f * a1 * b3 + a2 * b0 - f * a3 * b1,
   a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)

/-- Quaternion conjugation `(a0, a1, a2, a3) ↦ (a0, -a1, -a2, -a3)`. -/
def quatConj {R : Type*} [CommRing R] (x : R × R × R × R) : R × R × R × R :=
  let (a0, a1, a2, a3) := x
  (a0, -a1, -a2, -a3)

/-- Reduced trace `Trd(x) = 2 * a0` on `Λ(f, g)`. -/
def quatTrace {R : Type*} [CommRing R] (x : R × R × R × R) : R :=
  2 * x.1

/-- Reduced norm `Nrd(x) = a0^2 - f * a1^2 - g * a2^2 + f * g * a3^2` on `Λ(f, g)`. -/
def quatNorm {R : Type*} [CommRing R] (f g : R) (x : R × R × R × R) : R :=
  let (a0, a1, a2, a3) := x
  a0 ^ 2 - f * a1 ^ 2 - g * a2 ^ 2 + f * g * a3 ^ 2

/-- Multiplication of `2 × 2` matrices represented as quadruples `(a, b, c, d)`. -/
def mat2Mul {R : Type*} [CommRing R] (M N : R × R × R × R) : R × R × R × R :=
  let (a, b, c, d) := M
  let (a', b', c', d') := N
  (a * a' + b * c', a * b' + b * d', c * a' + d * c', c * b' + d * d')

/-- Determinant `a * d - b * c` of a `2 × 2` matrix `(a, b, c, d)`. -/
def mat2Det {R : Type*} [CommRing R] (M : R × R × R × R) : R :=
  M.1 * M.2.2.2 - M.2.1 * M.2.2.1

/-- Trace `a + d` of a `2 × 2` matrix `(a, b, c, d)`. -/
def mat2Trace {R : Type*} [CommRing R] (M : R × R × R × R) : R :=
  M.1 + M.2.2.2

/-- Explicit splitting homomorphism `Φ_{f, s} : Λ(f, s^2) → Mat_2(R)`. -/
def splitHom {R : Type*} [CommRing R] (f s : R) (x : R × R × R × R) : R × R × R × R :=
  let (a0, a1, a2, a3) := x
  (a0 + s * a2, a1 - s * a3, f * (a1 + s * a3), a0 - s * a2)

/-- Twisted conjugation action `M ↦ P * φ(M) * P_inv` on `Mat_2(R)` used in Artin's
invariant subring construction `Mat_2(R)^G`. -/
def twistedConj {R : Type*} [CommRing R] (P P_inv : R × R × R × R) (φ : R → R)
    (M : R × R × R × R) : R × R × R × R :=
  mat2Mul (mat2Mul P (φ M.1, φ M.2.1, φ M.2.2.1, φ M.2.2.2)) P_inv

/-- Multiplication in the ramified hereditary order `O_f` over `R` with discriminant `-f^2`. -/
def ramOrderMul {R : Type*} [CommRing R] (f : R) (x y : R × R × R × R) : R × R × R × R :=
  let (a, b, c, d) := x
  let (a', b', c', d') := y
  (a * a' + f * b * c', a * b' + b * d', c * a' + d * c', f * c * b' + d * d')

/-- Main theorem for MO 83863:
1. The explicit quaternion order `Λ(f, g)` over any commutative ring `R` is associative,
   satisfies the generator relations `i^2 = f`, `j^2 = g`, `i*j = k = -j*i`, `k^2 = -f*g`,
   has anti-involutive conjugation, satisfies the Cayley-Hamilton equation
   `x^2 - Trd(x)*x + Nrd(x)*1 = 0`, has multiplicative reduced norm, and has reduced trace
   Gram determinant `-16 * f^2 * g^2` (specializing to the `E_8` curve `v^3 - u^5` and the
   four-lines curve `u^4 - v^4 = (u - v)(u + v)(u^2 + v^2)`).
2. When `g = s^2`, `splitHom f s` is a unital multiplicative homomorphism `Λ(f, s^2) → Mat_2(R)`
   preserving reduced trace and mapping reduced norm to determinant.
3. For any twisted conjugation symmetry `(P, P_inv, φ)` on `Mat_2(R)`, the invariant matrices
   form a unital subring whose traces and determinants are `φ`-invariant.
4. For the `Z/2` twisted conjugation by `diag(1, -1)` and a ring involution `σ`, a matrix is
   invariant iff its diagonal entries are `σ`-invariant and off-diagonal entries are
   `σ`-anti-invariant; moreover, any `σ`-anti-invariant `y` with `y^2 = f` embeds the
   associative ramified order `O_f` into the invariant subring with `det = a*d - f*b*c`. -/
theorem main :
    (∀ {R : Type*} [CommRing R] (f g : R),
      let e1 : R × R × R × R := (1, 0, 0, 0)
      let ei : R × R × R × R := (0, 1, 0, 0)
      let ej : R × R × R × R := (0, 0, 1, 0)
      let ek : R × R × R × R := (0, 0, 0, 1)
      (∀ x y z, quatMul f g (quatMul f g x y) z = quatMul f g x (quatMul f g y z)) ∧
      (quatMul f g ei ei = (f, 0, 0, 0) ∧
       quatMul f g ej ej = (g, 0, 0, 0) ∧
       quatMul f g ei ej = ek ∧
       quatMul f g ej ei = (0, 0, 0, -1) ∧
       quatMul f g ek ek = (-(f * g), 0, 0, 0)) ∧
      (∀ x y, quatConj (quatMul f g x y) = quatMul f g (quatConj y) (quatConj x)) ∧
      (∀ x,
        let x2 := quatMul f g x x
        let tr := quatTrace x
        let nr := quatNorm f g x
        (x2.1 - tr * x.1 + nr, x2.2.1 - tr * x.2.1,
         x2.2.2.1 - tr * x.2.2.1, x2.2.2.2 - tr * x.2.2.2) = (0, 0, 0, 0)) ∧
      (∀ x y, quatNorm f g (quatMul f g x y) = quatNorm f g x * quatNorm f g y) ∧
      (quatTrace (quatMul f g e1 e1) * quatTrace (quatMul f g ei ei) *
       quatTrace (quatMul f g ej ej) * quatTrace (quatMul f g ek ek) = -16 * f ^ 2 * g ^ 2)) ∧
    (∀ {R : Type*} [CommRing R] (u v g : R),
      (-16 * (v ^ 3 - u ^ 5) ^ 2 * g ^ 2 =
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (1, 0, 0, 0) (1, 0, 0, 0)) *
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (0, 1, 0, 0) (0, 1, 0, 0)) *
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (0, 0, 1, 0) (0, 0, 1, 0)) *
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (0, 0, 0, 1) (0, 0, 0, 1))) ∧
      (-16 * (u - v) ^ 2 * (u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 * g ^ 2 =
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (1, 0, 0, 0) (1, 0, 0, 0)) *
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (0, 1, 0, 0) (0, 1, 0, 0)) *
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (0, 0, 1, 0) (0, 0, 1, 0)) *
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (0, 0, 0, 1) (0, 0, 0, 1)))) ∧
    (∀ {R : Type*} [CommRing R] (f s : R),
      splitHom f s (1, 0, 0, 0) = (1, 0, 0, 1) ∧
      (∀ x y, splitHom f s (quatMul f (s ^ 2) x y) =
        mat2Mul (splitHom f s x) (splitHom f s y)) ∧
      (∀ x, mat2Trace (splitHom f s x) = quatTrace x) ∧
      (∀ x, mat2Det (splitHom f s x) = quatNorm f (s ^ 2) x)) ∧
    (∀ {R : Type*} [CommRing R] (P P_inv : R × R × R × R) (φ : R → R),
      mat2Mul P P_inv = (1, 0, 0, 1) →
      mat2Mul P_inv P = (1, 0, 0, 1) →
      φ 1 = 1 →
      (∀ a b, φ (a + b) = φ a + φ b) →
      (∀ a b, φ (a * b) = φ a * φ b) →
      twistedConj P P_inv φ (1, 0, 0, 1) = (1, 0, 0, 1) ∧
      (∀ M N, twistedConj P P_inv φ M = M → twistedConj P P_inv φ N = N →
        twistedConj P P_inv φ (mat2Mul M N) = mat2Mul M N ∧
        twistedConj P P_inv φ (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2) =
          (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2)) ∧
      (∀ M, twistedConj P P_inv φ M = M →
        φ (mat2Trace M) = mat2Trace M ∧ φ (mat2Det M) = mat2Det M)) ∧
    (∀ {R : Type*} [CommRing R] (σ : R → R),
      σ 1 = 1 →
      (∀ a b, σ (a + b) = σ a + σ b) →
      (∀ a b, σ (a * b) = σ a * σ b) →
      (∀ M : R × R × R × R,
        twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ M = M ↔
          σ M.1 = M.1 ∧ σ M.2.1 = -M.2.1 ∧ σ M.2.2.1 = -M.2.2.1 ∧ σ M.2.2.2 = M.2.2.2) ∧
      (∀ (y f : R), σ y = -y → y ^ 2 = f →
        (∀ x w z, ramOrderMul f (ramOrderMul f x w) z = ramOrderMul f x (ramOrderMul f w z)) ∧
        (∀ x w : R × R × R × R,
          let emb (t : R × R × R × R) : R × R × R × R := (t.1, y * t.2.1, y * t.2.2.1, t.2.2.2)
          mat2Mul (emb x) (emb w) = emb (ramOrderMul f x w) ∧
          mat2Det (emb x) = x.1 * x.2.2.2 - f * x.2.1 * x.2.2.1 ∧
          (σ x.1 = x.1 → σ x.2.1 = x.2.1 → σ x.2.2.1 = x.2.2.1 → σ x.2.2.2 = x.2.2.2 →
            twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ (emb x) = emb x)))) := by
  sorry

end OMA.S_mo_83863
