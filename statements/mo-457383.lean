import Mathlib.Algebra.Ring.Int.Defs

namespace OMA.S_mo_457383

/-!
# Explicit description of the Drinfeld gauge transformation for `sl_2`

We formalize the explicit algebraic theory of Drinfeld gauge transformations
`F` intertwining `(U(sl_2)[[h]], Phi_KZ, R_KZ)` and `U_h(sl_2)` (Kassel,
*Quantum Groups*, Theorem XIX.4.3):

1. General quasi-triangular quasi-bialgebra gauge transformations `(Delta_F, R_F, Phi_F)`,
   their composition law `(A_F)_G = A_{GF}`, and symmetric-centralizer gauge non-uniqueness.
2. Universal first-order (`mod h^2`) explicit formula `f_1 = (1/4)(F tensor E - E tensor F)`
   for `sl_2`, proving invariance of the canonical 2-tensor `t`, exact `R_KZ -> R_h` and
   `Delta_0 -> Delta_h` intertwining, and complete classification up to symmetric 2-tensors.
3. Universal second-order (`mod h^3`) exact associator trivialization equation linking `f_2`
   to the Drinfeld associator term `phi_2` via the Hochschild differential `d_Hoch`.
4. All-orders exact 1-parameter matrix gauge transformation `G(s, lambda)` on the fundamental
   tensor square `V_1 tensor V_1` of `sl_2` (where `s = q^{1/2}`), proving all-orders `R`-matrix
   and coproduct intertwining with the Casimir-rescaled algebra isomorphism `phi`, explicit
   invertibility, complete classification up to the singlet scalar `lambda`, and impossibility
   without the algebra isomorphism `phi` whenever `s != s^{-1}`.
-/

/-- An invertible element of a ring `A`, carrying its explicit two-sided inverse. -/
structure GaugeElem (A : Type*) [Ring A] where
  val : A
  inv : A
  mul_inv : val * inv = 1
  inv_mul : inv * val = 1

/-- The identity gauge element. -/
def GaugeElem.one {A : Type*} [Ring A] : GaugeElem A where
  val := 1
  inv := 1
  mul_inv := one_mul 1
  inv_mul := one_mul 1

/-- Composition (product) of two gauge elements. -/
def GaugeElem.mul {A : Type*} [Ring A] (G F : GaugeElem A) : GaugeElem A where
  val := G.val * F.val
  inv := F.inv * G.inv
  mul_inv := by
    calc (G.val * F.val) * (F.inv * G.inv)
        = G.val * ((F.val * F.inv) * G.inv) := by rw [mul_assoc, ← mul_assoc F.val]
      _ = G.val * G.inv := by rw [F.mul_inv, one_mul]
      _ = 1 := G.mul_inv
  inv_mul := by
    calc (F.inv * G.inv) * (G.val * F.val)
        = F.inv * ((G.inv * G.val) * F.val) := by rw [mul_assoc, ← mul_assoc G.inv]
      _ = F.inv * F.val := by rw [G.inv_mul, one_mul]
      _ = 1 := F.inv_mul

/-- Data of a quasi-triangular quasi-bialgebra `(A1, A2, A3)` with coproduct `Delta`,
    tensor flip `tau`, embeddings `iota_12, iota_23`, iterated coproducts `Delta_L, Delta_R`,
    universal `R`-matrix `R`, and associator `Phi`. -/
structure QuasiBialgData (A1 A2 A3 : Type*) [Ring A1] [Ring A2] [Ring A3] where
  Delta : A1 → A2
  tau : A2 → A2
  tau_mul : ∀ x y, tau (x * y) = tau x * tau y
  tau_one : tau 1 = 1
  iota12 : A2 → A3
  iota12_add : ∀ x y, iota12 (x + y) = iota12 x + iota12 y
  iota12_mul : ∀ x y, iota12 (x * y) = iota12 x * iota12 y
  iota12_one : iota12 1 = 1
  iota23 : A2 → A3
  iota23_add : ∀ x y, iota23 (x + y) = iota23 x + iota23 y
  iota23_mul : ∀ x y, iota23 (x * y) = iota23 x * iota23 y
  iota23_one : iota23 1 = 1
  DeltaL : A2 → A3
  DeltaL_add : ∀ x y, DeltaL (x + y) = DeltaL x + DeltaL y
  DeltaL_mul : ∀ x y, DeltaL (x * y) = DeltaL x * DeltaL y
  DeltaL_one : DeltaL 1 = 1
  DeltaR : A2 → A3
  DeltaR_add : ∀ x y, DeltaR (x + y) = DeltaR x + DeltaR y
  DeltaR_mul : ∀ x y, DeltaR (x * y) = DeltaR x * DeltaR y
  DeltaR_one : DeltaR 1 = 1
  R : A2
  Phi : A3

/-- Twisted coproduct `Delta_F(x) = F * Delta(x) * F^{-1}`. -/
def twistCoprod {A1 A2 A3 : Type*} [Ring A1] [Ring A2] [Ring A3]
    (Q : QuasiBialgData A1 A2 A3) (F : GaugeElem A2) (x : A1) : A2 :=
  F.val * Q.Delta x * F.inv

/-- Twisted `R`-matrix `R_F = F_21 * R * F^{-1}`. -/
def twistR {A1 A2 A3 : Type*} [Ring A1] [Ring A2] [Ring A3]
    (Q : QuasiBialgData A1 A2 A3) (F : GaugeElem A2) : A2 :=
  Q.tau F.val * Q.R * F.inv

/-- Twisted associator `Phi_F = F_23 * (id tensor Delta)(F) * Phi * (Delta tensor id)(F)^{-1} * F_12^{-1}`. -/
def twistPhi {A1 A2 A3 : Type*} [Ring A1] [Ring A2] [Ring A3]
    (Q : QuasiBialgData A1 A2 A3) (F : GaugeElem A2) : A3 :=
  Q.iota23 F.val * Q.DeltaR F.val * Q.Phi * Q.DeltaL F.inv * Q.iota12 F.inv

/-- Hochschild 2-coboundary `d_Hoch(x) = x_23 + (id tensor Delta)(x) - (Delta tensor id)(x) - x_12`. -/
def dHoch {A1 A2 A3 : Type*} [Ring A1] [Ring A2] [Ring A3]
    (Q : QuasiBialgData A1 A2 A3) (x : A2) : A3 :=
  Q.iota23 x + Q.DeltaR x - Q.DeltaL x - Q.iota12 x

/-- Multiplication in the dual-number ring `A[h]/(h^2)` represented as `A × A`. -/
def dualMul {A : Type*} [Ring A] (a b : A × A) : A × A :=
  (a.1 * b.1, a.1 * b.2 + a.2 * b.1)

/-- Multiplication in the truncated power series ring `A[h]/(h^3)` represented as `A × A × A`. -/
def trunc3Mul {A : Type*} [Ring A] (a b : A × A × A) : A × A × A :=
  (a.1 * b.1, a.1 * b.2.1 + a.2.1 * b.1, a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

/-- Map a triple `(a0, a1, a2)` componentwise along a function `f`. -/
def mapTrunc3 {A B : Type*} (f : A → B) (x : A × A × A) : B × B × B :=
  (f x.1, f x.2.1, f x.2.2)

/-- Abstract tensor square of `U(sl_2)` over a commutative ring `k` with `2` invertible. -/
structure Sl2Square (k A2 : Type*) [CommRing k] [Ring A2] where
  half : k
  two_half : (2 : k) * half = 1
  sc : k → A2
  sc_add : ∀ a b, sc (a + b) = sc a + sc b
  sc_mul : ∀ a b, sc (a * b) = sc a * sc b
  sc_one : sc 1 = 1
  sc_comm : ∀ a x, sc a * x = x * sc a
  e1 : A2
  f1 : A2
  h1 : A2
  e2 : A2
  f2 : A2
  h2 : A2
  he1 : h1 * e1 - e1 * h1 = sc 2 * e1
  hf1 : h1 * f1 - f1 * h1 = -(sc 2 * f1)
  ef1 : e1 * f1 - f1 * e1 = h1
  he2 : h2 * e2 - e2 * h2 = sc 2 * e2
  hf2 : h2 * f2 - f2 * h2 = -(sc 2 * f2)
  ef2 : e2 * f2 - f2 * e2 = h2
  comm12 : ∀ a b, (a = e1 ∨ a = f1 ∨ a = h1) → (b = e2 ∨ b = f2 ∨ b = h2) → a * b = b * a
  tau : A2 → A2
  tau_add : ∀ x y, tau (x + y) = tau x + tau y
  tau_mul : ∀ x y, tau (x * y) = tau x * tau y
  tau_sc : ∀ c, tau (sc c) = sc c
  tau_e1 : tau e1 = e2
  tau_f1 : tau f1 = f2
  tau_h1 : tau h1 = h2
  tau_invol : ∀ x, tau (tau x) = x

/-- Canonical `sl_2`-invariant symmetric 2-tensor `t = (1/2) H tensor H + E tensor F + F tensor E`. -/
def sl2CasimirT {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) : A2 :=
  S.sc S.half * (S.h1 * S.h2) + S.e1 * S.f2 + S.f1 * S.e2

/-- Standard Drinfeld-Jimbo classical `r`-matrix `r = (1/4) H tensor H + E tensor F`. -/
def sl2ClassicalR {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) : A2 :=
  S.sc (S.half * S.half) * (S.h1 * S.h2) + S.e1 * S.f2

/-- Canonical first-order Drinfeld gauge element `f_1 = (1/4)(F tensor E - E tensor F)`. -/
def sl2CanF1 {k A2 : Type*} [CommRing k] [Ring A2] (S : Sl2Square k A2) : A2 :=
  S.sc (S.half * S.half) * (S.f1 * S.e2 - S.e1 * S.f2)

/-- Concrete `4 × 4` matrices over a ring `R` representing endomorphisms of `V_1 tensor V_1`. -/
abbrev Mat4 (R : Type*) := Fin 4 → Fin 4 → R

/-- Matrix multiplication on `Mat4 R`. -/
def mat4Mul {R : Type*} [Ring R] (A B : Mat4 R) : Mat4 R :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

/-- Identity matrix on `Mat4 R`. -/
def mat4Id {R : Type*} [Ring R] : Mat4 R :=
  fun i j => if i = j then 1 else 0

/-- Scalar multiplication on `Mat4 R`. -/
def mat4Scale {R : Type*} [Ring R] (c : R) (A : Mat4 R) : Mat4 R :=
  fun i j => c * A i j

/-- Tensor flip operator `P` on `V_1 tensor V_1` in basis `(++, +-, -+, --)`. -/
def flip4 {R : Type*} [Ring R] : Mat4 R
  | 0, 0 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | 3, 3 => 1
  | _, _ => 0

/-- Classical coproduct `Delta_0(H)` on `V_1 tensor V_1`. -/
def d0H {R : Type*} [Ring R] : Mat4 R
  | 0, 0 => 2
  | 3, 3 => -2
  | _, _ => 0

/-- Classical coproduct `Delta_0(E)` on `V_1 tensor V_1`. -/
def d0E {R : Type*} [Ring R] : Mat4 R
  | 0, 1 => 1
  | 0, 2 => 1
  | 1, 3 => 1
  | 2, 3 => 1
  | _, _ => 0

/-- Classical coproduct `Delta_0(F)` on `V_1 tensor V_1`. -/
def d0F {R : Type*} [Ring R] : Mat4 R
  | 1, 0 => 1
  | 2, 0 => 1
  | 3, 1 => 1
  | 3, 2 => 1
  | _, _ => 0

/-- Quantum coproduct `Delta_q(E) = E tensor s^H + s^{-H} tensor E` on `V_1 tensor V_1`. -/
def dqE {R : Type*} [Ring R] (s si : R) : Mat4 R
  | 0, 1 => si
  | 0, 2 => s
  | 1, 3 => si
  | 2, 3 => s
  | _, _ => 0

/-- Quantum coproduct `Delta_q(F) = F tensor s^H + s^{-H} tensor F` on `V_1 tensor V_1`. -/
def dqF {R : Type*} [Ring R] (s si : R) : Mat4 R
  | 1, 0 => si
  | 2, 0 => s
  | 3, 1 => si
  | 3, 2 => s
  | _, _ => 0

/-- KZ `R`-matrix `R_KZ = exp(h t / 2)` on `V_1 tensor V_1` with `s = exp(h / 4)`. -/
def rKZ4 {R : Type*} [Ring R] (half s si : R) : Mat4 R
  | 0, 0 => s
  | 1, 1 => half * (s + si * si * si)
  | 1, 2 => half * (s - si * si * si)
  | 2, 1 => half * (s - si * si * si)
  | 2, 2 => half * (s + si * si * si)
  | 3, 3 => s
  | _, _ => 0

/-- Drinfeld-Jimbo `R`-matrix `R_q = s^{H tensor H}(1 + (s^2 - s^{-2}) E tensor F)` on `V_1 tensor V_1`. -/
def rQ4 {R : Type*} [Ring R] (s si : R) : Mat4 R
  | 0, 0 => s
  | 1, 1 => si
  | 1, 2 => s - si * si * si
  | 2, 2 => si
  | 3, 3 => s
  | _, _ => 0

/-- Rescaling factor `gamma = (s^2 + s^{-2}) / 2 = [2]_q / 2` on the spin-1 summand `V_2`. -/
def gamma4 {R : Type*} [Ring R] (half s si : R) : R :=
  half * (s * s + si * si)

/-- Explicit 1-parameter family of all-orders gauge transformations `G(s, lambda)` on `V_1 tensor V_1`. -/
def gauge4 {R : Type*} [Ring R] (half s si lam : R) : Mat4 R
  | 0, 0 => 1
  | 1, 1 => half * (si + lam * s)
  | 1, 2 => half * (si - lam * s)
  | 2, 1 => half * (s - lam * si)
  | 2, 2 => half * (s + lam * si)
  | 3, 3 => gamma4 half s si
  | _, _ => 0

/-- Explicit matrix inverse `G(s, lambda)^{-1}` on `V_1 tensor V_1` when `lambda` and `gamma` are units. -/
def gauge4Inv {R : Type*} [Ring R] (half s si lam li gi : R) : Mat4 R
  | 0, 0 => 1
  | 1, 1 => li * gi * (half * (s + lam * si))
  | 1, 2 => li * gi * (half * (lam * s - si))
  | 2, 1 => li * gi * (half * (lam * si - s))
  | 2, 2 => li * gi * (half * (si + lam * s))
  | 3, 3 => gi
  | _, _ => 0

/-- Main theorem: explicit Drinfeld gauge transformation laws for `sl_2` (Kassel Theorem XIX.4.3). -/
theorem main :
    (∀ (A1 A2 A3 : Type*) [Ring A1] [Ring A2] [Ring A3]
        (Q : QuasiBialgData A1 A2 A3) (F G : GaugeElem A2) (x : A1),
      twistCoprod Q GaugeElem.one x = Q.Delta x ∧
      twistR Q GaugeElem.one = Q.R ∧
      twistPhi Q GaugeElem.one = Q.Phi ∧
      twistCoprod Q (G.mul F) x = G.val * twistCoprod Q F x * G.inv ∧
      twistR Q (G.mul F) = Q.tau G.val * twistR Q F * G.inv ∧
      twistPhi Q (G.mul F) =
        Q.iota23 G.val * (Q.iota23 F.val * Q.DeltaR G.val * Q.iota23 F.inv) *
          twistPhi Q F * (Q.iota12 F.val * Q.DeltaL G.inv * Q.iota12 F.inv) * Q.iota12 G.inv ∧
      (∀ (S : GaugeElem A2), Q.tau S.val = S.val → S.val * Q.R = Q.R * S.val →
        twistR Q (F.mul S) = twistR Q F)) ∧
    (∀ (k A2 : Type*) [CommRing k] [Ring A2] (S : Sl2Square k A2),
      S.tau (sl2CasimirT S) = sl2CasimirT S ∧
      sl2ClassicalR S + S.tau (sl2ClassicalR S) = sl2CasimirT S ∧
      (S.h1 + S.h2) * sl2CasimirT S = sl2CasimirT S * (S.h1 + S.h2) ∧
      (S.e1 + S.e2) * sl2CasimirT S = sl2CasimirT S * (S.e1 + S.e2) ∧
      (S.f1 + S.f2) * sl2CasimirT S = sl2CasimirT S * (S.f1 + S.f2) ∧
      dualMul (1, sl2CanF1 S) (1, -sl2CanF1 S) = (1, 0) ∧
      dualMul (1, -sl2CanF1 S) (1, sl2CanF1 S) = (1, 0) ∧
      dualMul (1, S.tau (sl2CanF1 S))
        (dualMul (1, S.sc S.half * sl2CasimirT S) (1, -sl2CanF1 S)) =
        (1, sl2ClassicalR S) ∧
      dualMul (1, sl2CanF1 S) (dualMul (S.h1 + S.h2, 0) (1, -sl2CanF1 S)) =
        (S.h1 + S.h2, 0) ∧
      dualMul (1, sl2CanF1 S) (dualMul (S.e1 + S.e2, 0) (1, -sl2CanF1 S)) =
        (S.e1 + S.e2, S.sc (S.half * S.half) * (S.e1 * S.h2 - S.h1 * S.e2)) ∧
      dualMul (1, sl2CanF1 S) (dualMul (S.f1 + S.f2, 0) (1, -sl2CanF1 S)) =
        (S.f1 + S.f2, S.sc (S.half * S.half) * (S.f1 * S.h2 - S.h1 * S.f2)) ∧
      (∀ (f1 : A2),
        dualMul (1, S.tau f1) (dualMul (1, S.sc S.half * sl2CasimirT S) (1, -f1)) =
          (1, sl2ClassicalR S) ↔
        S.tau (f1 - sl2CanF1 S) = f1 - sl2CanF1 S)) ∧
    (∀ (A1 A2 A3 : Type*) [Ring A1] [Ring A2] [Ring A3]
        (Q : QuasiBialgData A1 A2 A3) (f1 f2 : A2) (phi2 : A3),
      dHoch Q f1 = 0 →
      let F3 : A2 × A2 × A2 := (1, f1, f2)
      let F3inv : A2 × A2 × A2 := (1, -f1, f1 * f1 - f2)
      let PhiF : A3 × A3 × A3 :=
        trunc3Mul (mapTrunc3 Q.iota23 F3)
          (trunc3Mul (mapTrunc3 Q.DeltaR F3)
            (trunc3Mul (1, 0, phi2)
              (trunc3Mul (mapTrunc3 Q.DeltaL F3inv) (mapTrunc3 Q.iota12 F3inv))))
      PhiF = (1, 0, dHoch Q f2 + phi2 + Q.iota23 f1 * Q.DeltaR f1 - Q.iota12 f1 * Q.DeltaL f1) ∧
      (PhiF = (1, 0, 0) ↔
        dHoch Q f2 = -(phi2 + Q.iota23 f1 * Q.DeltaR f1 - Q.iota12 f1 * Q.DeltaL f1))) ∧
    (∀ (R : Type*) [CommRing R] (half s si : R),
      (2 : R) * half = 1 → s * si = 1 →
      (∀ (lam : R),
        let G := gauge4 half s si lam
        mat4Mul (mat4Mul flip4 (mat4Mul G flip4)) (rKZ4 half s si) =
          mat4Mul (rQ4 s si) G ∧
        mat4Mul G d0H = mat4Mul d0H G ∧
        mat4Mul G (mat4Scale (gamma4 half s si) d0E) = mat4Mul (dqE s si) G ∧
        mat4Mul G d0F = mat4Mul (dqF s si) G ∧
        (∀ (li gi : R), lam * li = 1 → gamma4 half s si * gi = 1 →
          mat4Mul G (gauge4Inv half s si lam li gi) = mat4Id ∧
          mat4Mul (gauge4Inv half s si lam li gi) G = mat4Id)) ∧
      (∀ (M : Mat4 R),
        M 0 0 = 1 →
        mat4Mul M d0H = mat4Mul d0H M →
        mat4Mul M (mat4Scale (gamma4 half s si) d0E) = mat4Mul (dqE s si) M →
        mat4Mul M d0F = mat4Mul (dqF s si) M →
        M = gauge4 half s si ((M 1 1 - M 1 2) * si)) ∧
      (∀ (M : Mat4 R),
        mat4Mul M d0E = mat4Mul (dqE s si) M →
        mat4Mul M d0F = mat4Mul (dqF s si) M →
        (s - si) * (s - si) * M 0 0 = 0)) := by
  sorry

end OMA.S_mo_457383
