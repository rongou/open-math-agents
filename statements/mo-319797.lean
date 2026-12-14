import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Bernstein–Sato Operators for Quasi-Homogeneous Polynomials (`mo-319797`)

Given a polynomial $f \in K[x_1, \dots, x_n]$ over a field $K$ of characteristic $0$, the
Bernstein–Sato functional equation asks for a nonzero polynomial $b(s) \in K[s]$ and a
differential operator $P(s) \in A_n(K)[s]$ in the polynomial Weyl algebra such that
$$P(s) \cdot f^{s+1} = b(s) \cdot f^s.$$

We formalize:
1. The polynomial Weyl algebra `DiffOp K n` and its exact twisted action `evalShift` on
   $K[s][x_1, \dots, x_n, f^{-1}] \cdot f^s$, together with power-shift invariance and the
   canonical Weyl commutation relation $[\partial_i, x_j] = \delta_{ij}$.
2. The Yano–Malgrange–Briançon–Maisonobe constructive algorithm for any quasi-homogeneous
   polynomial $f$ of positive weights $w$ and weighted degree $d$ whose Milnor algebra
   $K[x]/(\partial_1 f, \dots, \partial_n f)$ is supported in a finite set of weights $W$,
   producing an explicit differential operator $P(s)$ with Bernstein–Sato polynomial
   $b(s) = (s + 1) \prod_{\ell \in W} \bigl(s + \frac{|w| + \ell}{d}\bigr)$.
3. The unconditional instantiation to Brieskorn–Pham diagonal quasi-homogeneous polynomials
   $f(x_1, \dots, x_n) = \sum_{i=1}^n c_i x_i^{a_i}$ ($c_i \ne 0$, $a_i \ge 2$).
4. The order-$1$ Bernstein–Sato operator for smooth hypersurfaces ($1 \in (\partial_1 f, \dots, \partial_n f)$).
-/

namespace OMA.S_mo_319797

/-- Lift a polynomial $f \in K[x_1, \dots, x_n]$ into $K[s][x_1, \dots, x_n]$ by applying
`Polynomial.C` to each coefficient. -/
noncomputable def liftPoly {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) (Polynomial K) :=
  MvPolynomial.map Polynomial.C f

/-- Syntax tree for differential operators $P(s) \in A_n(K)[s]$ in the $n$-variable
polynomial Weyl algebra with polynomial dependence on the parameter $s$. -/
inductive DiffOp (K : Type*) [CommRing K] (n : ℕ) where
  | mul (a : MvPolynomial (Fin n) (Polynomial K)) : DiffOp K n
  | deriv (i : Fin n) : DiffOp K n
  | add (P Q : DiffOp K n) : DiffOp K n
  | comp (P Q : DiffOp K n) : DiffOp K n

/-- Formal differential order of a Weyl algebra operator `P : DiffOp K n`. -/
def DiffOp.order {K : Type*} [CommRing K] {n : ℕ} : DiffOp K n → ℕ
  | .mul _ => 0
  | .deriv _ => 1
  | .add P Q => max P.order Q.order
  | .comp P Q => P.order + Q.order

/-- Exact twisted action of `P : DiffOp K n` on $g \cdot f^{s + c}$, cleared of the denominator
$f^{P.\text{order}}$: mathematically,
$P(g \cdot f^{s + c}) = (\text{evalShift}\ f\ P\ c\ g) \cdot f^{s + c - P.\text{order}}$. -/
noncomputable def DiffOp.evalShift {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) :
    DiffOp K n → Polynomial K → MvPolynomial (Fin n) (Polynomial K) →
      MvPolynomial (Fin n) (Polynomial K)
  | .mul a, _, g => a * g
  | .deriv i, c, g =>
      MvPolynomial.pderiv i g * liftPoly f +
      MvPolynomial.C (Polynomial.X + c) * g * liftPoly (MvPolynomial.pderiv i f)
  | .add P Q, c, g =>
      P.evalShift f c g * liftPoly f ^ (max P.order Q.order - P.order) +
      Q.evalShift f c g * liftPoly f ^ (max P.order Q.order - Q.order)
  | .comp P Q, c, g =>
      P.evalShift f (c - (Q.order : Polynomial K)) (Q.evalShift f c g)

/-- The Bernstein–Sato functional equation $P(s) \cdot f^{s+1} = b(s) \cdot f^s$,
expressed after clearing denominators by $f^{P.\text{order} - s}$ as an exact identity in
$K[s][x_1, \dots, x_n]$. -/
def SatisfiesBS {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (P : DiffOp K n) (b : Polynomial K) : Prop :=
  P.evalShift f 1 1 * liftPoly f = MvPolynomial.C b * liftPoly f ^ P.order

/-- A polynomial $f \in K[x_1, \dots, x_n]$ is quasi-homogeneous (weighted homogeneous) of
weighted degree $d$ with respect to weights $w : \mathrm{Fin}\ n \to \mathbb{N}$ if every
monomial in its support has weighted degree $d$. -/
def IsWeightedHomog {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) (d : ℕ) (f : MvPolynomial (Fin n) K) : Prop :=
  ∀ m ∈ f.support, (∑ i : Fin n, w i * m i) = d

/-- Membership in the Jacobian ideal $J_f = (\partial_1 f, \dots, \partial_n f)$ of $f$. -/
def InJacobianIdeal {K : Type*} [CommRing K] {n : ℕ}
    (f h : MvPolynomial (Fin n) K) : Prop :=
  ∃ g : Fin n → MvPolynomial (Fin n) K, h = ∑ i : Fin n, g i * MvPolynomial.pderiv i f

/-- The monic Yano–Malgrange Bernstein–Sato polynomial associated to weights $w$, weighted
degree $d$, and finite Milnor weight set $W$:
$$b(s) = (s + 1) \prod_{\ell \in W} \left(s + \frac{\sum_i w_i + \ell}{d}\right).$$ -/
noncomputable def bsPolyOfWeights {K : Type*} [Field K] {n : ℕ}
    (w : Fin n → ℕ) (d : ℕ) (W : Finset ℕ) : Polynomial K :=
  (Polynomial.X + 1) *
    ∏ ℓ ∈ W, (Polynomial.X + Polynomial.C ((((∑ i : Fin n, w i) + ℓ : ℕ) : K) / (d : K)))

/-- Diagonal Brieskorn–Pham quasi-homogeneous polynomial
$f(x_1, \dots, x_n) = \sum_{i=1}^n c_i x_i^{a_i}$. -/
noncomputable def brieskornPham {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (a : Fin n → ℕ) : MvPolynomial (Fin n) K :=
  ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i ^ a i

/-- Explicit finite set of Milnor algebra weights for a Brieskorn–Pham polynomial with
weights $w_i$ and exponents $a_i \ge 2$:
$W = \left\{\sum_{i=1}^n w_i \alpha_i : 0 \le \alpha_i \le a_i - 2\right\}$. -/
def brieskornWeights {n : ℕ} (w a : Fin n → ℕ) : Finset ℕ :=
  (Fintype.piFinset fun i => Finset.range (a i - 1)).image (fun α => ∑ i : Fin n, w i * α i)

/-- Main theorem for `mo-319797`:
1. Soundness of the Weyl algebra action `evalShift`: power-shift invariance and the canonical
   commutation relation $[\partial_i, x_j] = \delta_{ij}$.
2. General quasi-homogeneous Bernstein–Sato operator construction: for any quasi-homogeneous
   polynomial $f$ of positive weights $w$ and weighted degree $d > 0$ whose Milnor algebra is
   supported in a finite weight set $W$, there exists a differential operator $P \in A_n(K)[s]$
   satisfying $P(s) \cdot f^{s+1} = b(s) \cdot f^s$ with $b(s) = \mathrm{bsPolyOfWeights}\ w\ d\ W$.
3. Unconditional explicit Brieskorn–Pham theorem: for $f = \sum_{i=1}^n c_i x_i^{a_i}$ with
   $n \ge 1$, $c_i \ne 0$, and $a_i \ge 2$, there exists $P \in A_n(K)[s]$ realizing the
   exact Brieskorn–Pham Bernstein–Sato polynomial.
4. Smooth hypersurface criterion: if $1 \in (\partial_1 f, \dots, \partial_n f)$, then there
   exists an order-$\le 1$ operator $P$ satisfying $P \cdot f^{s+1} = (s + 1) f^s$. -/
theorem main :
    (∀ {K : Type*} [Field K] [CharZero K] {n : ℕ} (f : MvPolynomial (Fin n) K),
      (∀ (P : DiffOp K n) (c : Polynomial K) (g : MvPolynomial (Fin n) (Polynomial K)) (r : ℕ),
        P.evalShift f c (g * liftPoly f ^ r) =
          P.evalShift f (c + (r : Polynomial K)) g * liftPoly f ^ r) ∧
      (∀ (i j : Fin n) (c : Polynomial K) (g : MvPolynomial (Fin n) (Polynomial K)),
        (DiffOp.comp (DiffOp.deriv i) (DiffOp.mul (MvPolynomial.X j))).evalShift f c g -
          (DiffOp.comp (DiffOp.mul (MvPolynomial.X j)) (DiffOp.deriv i)).evalShift f c g =
          if i = j then g * liftPoly f else 0)) ∧
    (∀ {K : Type*} [Field K] [CharZero K] {n : ℕ} (_hn : 0 < n)
      (w : Fin n → ℕ) (_hw : ∀ i, 0 < w i) (d : ℕ) (_hd : 0 < d)
      (f : MvPolynomial (Fin n) K) (_hf : IsWeightedHomog w d f)
      (W : Finset ℕ)
      (_hW : ∀ ℓ h, ℓ ∉ W → IsWeightedHomog w ℓ h → InJacobianIdeal f h),
      ∃ P : DiffOp K n, SatisfiesBS f P (bsPolyOfWeights w d W)) ∧
    (∀ {K : Type*} [Field K] [CharZero K] {n : ℕ} (_hn : 0 < n)
      (c : Fin n → K) (_hc : ∀ i, c i ≠ 0)
      (a : Fin n → ℕ) (_ha : ∀ i, 2 ≤ a i),
      let d := ∏ i : Fin n, a i
      let w : Fin n → ℕ := fun i => d / a i
      ∃ P : DiffOp K n,
        SatisfiesBS (brieskornPham c a) P (bsPolyOfWeights w d (brieskornWeights w a))) ∧
    (∀ {K : Type*} [Field K] [CharZero K] {n : ℕ} (f : MvPolynomial (Fin n) K),
      InJacobianIdeal f 1 →
      ∃ P : DiffOp K n, P.order ≤ 1 ∧ SatisfiesBS f P (Polynomial.X + 1)) := by
  sorry

end OMA.S_mo_319797
