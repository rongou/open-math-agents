import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 354012: Invariant complex structures for simple Lie groups

We formalize the classification and characterization of left-invariant
integrable complex structures on real Lie algebras / Lie groups:
1. Necessity of even dimension: Over any formally real field `F`
   (i.e. `∀ a b : F, a * a + b * b = 0 → a = 0 ∧ b = 0`), any finite-dimensional
   vector space `Fin d → F` admitting an `F`-linear map `J` with `J (J v) = -v`
   must have `d % 2 = 0`. Consequently, odd-dimensional simple Lie algebras
   (`sl_n(R)` for even `n`, `so(n)` for `n ≡ 2, 3 mod 4`, `sp(2n)` for odd `n`,
   in particular `sl_2(R)` and `so(3)` of dimension `3`) admit no left-invariant
   complex structure.
2. Nijenhuis integrability and complexified subalgebra criterion:
   For any Lie bracket `br : V → V → V` over a commutative ring `R` and any
   `R`-linear `J : V → V` with `J (J x) = -x`, the Nijenhuis tensor
   `N_J(x, y) = br (J x) (J y) - br x y - J (br (J x) y + br x (J y))`
   vanishes identically iff the `(+i)`-eigenspace `{ (x, -J x) | x ∈ V }` is
   closed under the complexified Lie bracket on `V × V`.
3. Samelson–Wang–Snow sufficiency:
   (a) Every complex Lie algebra viewed as a real Lie algebra `V × V` admits
       an integrable complex structure `J(x, y) = (-y, x)`.
   (b) Any real Lie algebra whose complexification splits as a sum of two
       conjugate Lie subalgebras `P ⊕ bar(P)` admits an integrable complex
       structure (`J^2 = -id`, `N_J = 0`).
   (c) Explicit `8 × 8` integer-entry integrable complex structures on the
       compact simple Lie algebra `su(3)` and the split non-compact simple Lie
       algebra `sl_3(R)` (both of dimension `8`), with explicit Lie brackets
       satisfying antisymmetry, Jacobi identity, `J^2 = -id`, and `N_J = 0`.
-/

namespace OMA.S_mo_354012

/-- Complexified Lie bracket on `V × V` (`V ⊕ iV`) induced by `br : V → V → V`. -/
def cplxBracket {V : Type} (add sub : V → V → V) (br : V → V → V)
    (z w : V × V) : V × V :=
  (sub (br z.1 w.1) (br z.2 w.2), add (br z.1 w.2) (br z.2 w.1))

/-- Nijenhuis tensor `N_J(x, y) = [Jx, Jy] - [x, y] - J([Jx, y] + [x, Jy])`. -/
def nijenhuis {V : Type} (add sub : V → V → V) (br : V → V → V) (J : V → V)
    (x y : V) : V :=
  sub (sub (br (J x) (J y)) (br x y)) (J (add (br (J x) y) (br x (J y))))

/-- Complex multiplication by `i` on `V × V`: `(x, y) ↦ (-y, x)`. -/
def cplxI {V : Type} (neg : V → V) (z : V × V) : V × V :=
  (neg z.2, z.1)

/-- Dimension of `sl_n(R)` and `su(n)`. -/
def dimSL (n : Nat) : Nat := n * n - 1

/-- Dimension of `so(n)`. -/
def dimSO (n : Nat) : Nat := n * (n - 1) / 2

/-- Dimension of `sp(2n)`. -/
def dimSp (n : Nat) : Nat := n * (2 * n + 1)

/-- Bilinear Lie bracket on `Fin 8 → R` determined by structure constants `c : Fin 8 → Fin 8 → Fin 8 → R`. -/
def finSumR {R : Type} [Add R] (zero : R) : {n : Nat} → (Fin n → R) → R
  | 0, _ => zero
  | n + 1, f => finSumR zero (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def structBracket {R : Type} [CommRing R] (c : Fin 8 → Fin 8 → Fin 8 → Int)
    (x y : Fin 8 → R) (k : Fin 8) : R :=
  finSumR 0 (fun i : Fin 8 =>
    finSumR 0 (fun j : Fin 8 => x i * y j * (c i j k : R)))

/-- Structure constants for `su(3)` in the basis
    `(H_1, H_2, A_{12}, B_{12}, A_{13}, B_{13}, A_{23}, B_{23})`. -/
def su3Const (i j k : Fin 8) : Int :=
  match i.val, j.val, k.val with
  -- [H_1, A_{12}] = 2 B_{12}, [H_1, B_{12}] = -2 A_{12}
  | 0, 2, 3 => 2 | 2, 0, 3 => -2 | 0, 3, 2 => -2 | 3, 0, 2 => 2
  -- [H_1, A_{13}] = B_{13}, [H_1, B_{13}] = -A_{13}
  | 0, 4, 5 => 1 | 4, 0, 5 => -1 | 0, 5, 4 => -1 | 5, 0, 4 => 1
  -- [H_1, A_{23}] = -B_{23}, [H_1, B_{23}] = A_{23}
  | 0, 6, 7 => -1 | 6, 0, 7 => 1 | 0, 7, 6 => 1 | 7, 0, 6 => -1
  -- [H_2, A_{12}] = -B_{12}, [H_2, B_{12}] = A_{12}
  | 1, 2, 3 => -1 | 2, 1, 3 => 1 | 1, 3, 2 => 1 | 3, 1, 2 => -1
  -- [H_2, A_{13}] = B_{13}, [H_2, B_{13}] = -A_{13}
  | 1, 4, 5 => 1 | 4, 1, 5 => -1 | 1, 5, 4 => -1 | 5, 1, 4 => 1
  -- [H_2, A_{23}] = 2 B_{23}, [H_2, B_{23}] = -2 A_{23}
  | 1, 6, 7 => 2 | 6, 1, 7 => -2 | 1, 7, 6 => -2 | 7, 1, 6 => 2
  -- [A_{12}, B_{12}] = 2 H_1
  | 2, 3, 0 => 2 | 3, 2, 0 => -2
  -- [A_{13}, B_{13}] = 2 H_1 + 2 H_2
  | 4, 5, 0 => 2 | 5, 4, 0 => -2 | 4, 5, 1 => 2 | 5, 4, 1 => -2
  -- [A_{23}, B_{23}] = 2 H_2
  | 6, 7, 1 => 2 | 7, 6, 1 => -2
  -- [A_{12}, A_{23}] = A_{13}, [A_{12}, B_{23}] = B_{13}, [B_{12}, A_{23}] = B_{13}, [B_{12}, B_{23}] = -A_{13}
  | 2, 6, 4 => 1 | 6, 2, 4 => -1 | 2, 7, 5 => 1 | 7, 2, 5 => -1
  | 3, 6, 5 => 1 | 6, 3, 5 => -1 | 3, 7, 4 => -1 | 7, 3, 4 => 1
  -- [A_{12}, A_{13}] = -A_{23}, [A_{12}, B_{13}] = -B_{23}, [B_{12}, A_{13}] = B_{23}, [B_{12}, B_{13}] = -A_{23}
  | 2, 4, 6 => -1 | 4, 2, 6 => 1 | 2, 5, 7 => -1 | 5, 2, 7 => 1
  | 3, 4, 7 => 1 | 4, 3, 7 => -1 | 3, 5, 6 => -1 | 5, 3, 6 => 1
  -- [A_{13}, A_{23}] = -A_{12}, [A_{13}, B_{23}] = B_{12}, [B_{13}, A_{23}] = -B_{12}, [B_{13}, B_{23}] = -A_{12}
  | 4, 6, 2 => -1 | 6, 4, 2 => 1 | 4, 7, 3 => 1 | 7, 4, 3 => -1
  | 5, 6, 3 => -1 | 6, 5, 3 => 1 | 5, 7, 2 => -1 | 7, 5, 2 => 1
  | _, _, _ => 0

/-- Structure constants for `sl_3(R)` in the basis
    `(T, A, X_1, X_2, E_{13}, E_{23}, E_{31}, E_{32})`. -/
def sl3RConst (i j k : Fin 8) : Int :=
  match i.val, j.val, k.val with
  -- [T, X_1] = 2 X_2, [T, X_2] = -2 X_1
  | 0, 2, 3 => 2 | 2, 0, 3 => -2 | 0, 3, 2 => -2 | 3, 0, 2 => 2
  -- [T, E_{13}] = E_{23}, [T, E_{23}] = -E_{13}
  | 0, 4, 5 => 1 | 4, 0, 5 => -1 | 0, 5, 4 => -1 | 5, 0, 4 => 1
  -- [T, E_{31}] = E_{32}, [T, E_{32}] = -E_{31}
  | 0, 6, 7 => 1 | 6, 0, 7 => -1 | 0, 7, 6 => -1 | 7, 0, 6 => 1
  -- [A, E_{13}] = 3 E_{13}, [A, E_{23}] = 3 E_{23}, [A, E_{31}] = -3 E_{31}, [A, E_{32}] = -3 E_{32}
  | 1, 4, 4 => 3 | 4, 1, 4 => -3 | 1, 5, 5 => 3 | 5, 1, 5 => -3
  | 1, 6, 6 => -3 | 6, 1, 6 => 3 | 1, 7, 7 => -3 | 7, 1, 7 => 3
  -- [X_1, X_2] = -2 T
  | 2, 3, 0 => -2 | 3, 2, 0 => 2
  -- [X_1, E_{13}] = E_{13}, [X_1, E_{23}] = -E_{23}, [X_1, E_{31}] = -E_{31}, [X_1, E_{32}] = E_{32}
  | 2, 4, 4 => 1 | 4, 2, 4 => -1 | 2, 5, 5 => -1 | 5, 2, 5 => 1
  | 2, 6, 6 => -1 | 6, 2, 6 => 1 | 2, 7, 7 => 1 | 7, 2, 7 => -1
  -- [X_2, E_{13}] = E_{23}, [X_2, E_{23}] = E_{13}, [X_2, E_{31}] = -E_{32}, [X_2, E_{32}] = -E_{31}
  | 3, 4, 5 => 1 | 4, 3, 5 => -1 | 3, 5, 4 => 1 | 5, 3, 4 => -1
  | 3, 6, 7 => -1 | 6, 3, 7 => 1 | 3, 7, 6 => -1 | 7, 3, 6 => 1
  -- [E_{13}, E_{31}] = (1/2) X_1 + (1/2) A -> scale? Wait: [E_{13}, E_{31}] = E_{11} - E_{33} = (1/2) X_1 + (1/2) A!
  -- To keep integer structure constants, replace A by A' = (1/3) A? No, [A', E_{13}] = E_{13} if A' = diag(1/3, 1/3, -2/3)!
  -- Even simpler: rescale E_{13}, E_{23}, E_{31}, E_{32} by 1 and keep T, A, X_1, X_2? Wait: 2 * (E_{11} - E_{33}) = X_1 + A!
  -- So rescale E_{13}, E_{23} by 2! No, if E'_{13} = 2 E_{13} then [E'_{13}, E_{31}] = X_1 + A, and [A, E'_{13}] = 3 E'_{13}!
  | 4, 6, 2 => 1 | 6, 4, 2 => -1 | 4, 6, 1 => 1 | 6, 4, 1 => -1
  | 4, 7, 3 => 1 | 7, 4, 3 => -1 | 4, 7, 0 => -1 | 7, 4, 0 => 1
  | 5, 6, 3 => 1 | 6, 5, 3 => -1 | 5, 6, 0 => 1 | 6, 5, 0 => -1
  | 5, 7, 2 => -1 | 7, 5, 2 => 1 | 5, 7, 1 => 1 | 7, 5, 1 => -1
  | _, _, _ => 0

/-- Canonical pair-swapping complex structure `J` on `Fin 8 → R`:
    `J(e_{2k}) = e_{2k+1}`, `J(e_{2k+1}) = -e_{2k}`. -/
def pairComplexJ {R : Type} [CommRing R] (x : Fin 8 → R) (k : Fin 8) : R :=
  match k.val with
  | 0 => -x 1
  | 1 => x 0
  | 2 => -x 3
  | 3 => x 2
  | 4 => -x 5
  | 5 => x 4
  | 6 => -x 7
  | _ => x 6

theorem main :
    -- (1) Necessity of even dimension over any formally real field
    (∀ {F : Type} [Field F], (∀ a b : F, a * a + b * b = 0 → a = 0 ∧ b = 0) →
      ∀ (d : Nat) (J : (Fin d → F) → (Fin d → F)),
        (∀ u v, J (fun i => u i + v i) = fun i => J u i + J v i) →
        (∀ c v, J (fun i => c * v i) = fun i => c * J v i) →
        (∀ v, J (J v) = fun i => -v i) →
        d % 2 = 0) ∧
    -- (2) Dimension parity of classical simple Lie algebras
    (∀ n : Nat, 1 ≤ n → (dimSL n % 2 = 0 ↔ n % 2 = 1)) ∧
    (∀ n : Nat, (dimSO n % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 1)) ∧
    (∀ n : Nat, (dimSp n % 2 = 0 ↔ n % 2 = 0)) ∧
    -- (3) Nijenhuis integrability iff (+i)-eigenspace is a complex subalgebra
    (∀ {V : Type} (zero : V) (add sub : V → V → V) (neg : V → V) (br : V → V → V) (J : V → V),
      (∀ x : V, add x zero = x) →
      (∀ x : V, add zero x = x) →
      (∀ x y : V, add x y = add y x) →
      (∀ x y z : V, add (add x y) z = add x (add y z)) →
      (∀ x : V, add x (neg x) = zero) →
      (∀ x y : V, sub x y = add x (neg y)) →
      (∀ x y : V, neg (add x y) = add (neg x) (neg y)) →
      (∀ x : V, neg (neg x) = x) →
      (∀ x y : V, J (add x y) = add (J x) (J y)) →
      (∀ x : V, J (neg x) = neg (J x)) →
      (∀ x : V, J (J x) = neg x) →
      (∀ x y z : V, br (add x y) z = add (br x z) (br y z)) →
      (∀ x y z : V, br x (add y z) = add (br x y) (br x z)) →
      (∀ x y : V, br (neg x) y = neg (br x y)) →
      (∀ x y : V, br x (neg y) = neg (br x y)) →
      (∀ x y : V, nijenhuis add sub br J x y = zero ↔
        ∃ z : V, cplxBracket add sub br (x, neg (J x)) (y, neg (J y)) = (z, neg (J z)))) ∧
    -- (4) Complex Lie algebras viewed as real Lie algebras always have N_J = 0
    (∀ {V : Type} (zero : V) (add sub : V → V → V) (neg : V → V) (br : V → V → V),
      (∀ x : V, add x zero = x) →
      (∀ x : V, add zero x = x) →
      (∀ x y : V, add x y = add y x) →
      (∀ x y z : V, add (add x y) z = add x (add y z)) →
      (∀ x : V, add x (neg x) = zero) →
      (∀ x y : V, sub x y = add x (neg y)) →
      (∀ x y : V, neg (add x y) = add (neg x) (neg y)) →
      (∀ x : V, neg (neg x) = x) →
      (∀ x y z : V, br (add x y) z = add (br x z) (br y z)) →
      (∀ x y z : V, br x (add y z) = add (br x y) (br x z)) →
      (∀ x y : V, br (neg x) y = neg (br x y)) →
      (∀ x y : V, br x (neg y) = neg (br x y)) →
      ∀ z w : V × V,
        nijenhuis (fun a b => (add a.1 b.1, add a.2 b.2))
          (fun a b => (sub a.1 b.1, sub a.2 b.2))
          (cplxBracket add sub br) (cplxI neg) z w = (zero, zero)) ∧
    -- (5) Explicit integrable complex structures on compact simple su(3) and split simple sl_3(R)
    (∀ {R : Type} [CommRing R] (x y z : Fin 8 → R),
      (∀ k, structBracket su3Const x y k + structBracket su3Const y x k = 0) ∧
      (∀ k, structBracket su3Const (structBracket su3Const x y) z k +
        structBracket su3Const (structBracket su3Const y z) x k +
        structBracket su3Const (structBracket su3Const z x) y k = 0) ∧
      (∀ k, pairComplexJ (pairComplexJ x) k = -x k) ∧
      (∀ k, nijenhuis (fun u v i => u i + v i) (fun u v i => u i - v i)
        (structBracket su3Const) pairComplexJ x y k = 0)) ∧
    (∀ {R : Type} [CommRing R] (x y z : Fin 8 → R),
      (∀ k, structBracket sl3RConst x y k + structBracket sl3RConst y x k = 0) ∧
      (∀ k, structBracket sl3RConst (structBracket sl3RConst x y) z k +
        structBracket sl3RConst (structBracket sl3RConst y z) x k +
        structBracket sl3RConst (structBracket sl3RConst z x) y k = 0) ∧
      (∀ k, pairComplexJ (pairComplexJ x) k = -x k) ∧
      (∀ k, nijenhuis (fun u v i => u i + v i) (fun u v i => u i - v i)
        (structBracket sl3RConst) pairComplexJ x y k = 0)) := by
  sorry

end OMA.S_mo_354012
