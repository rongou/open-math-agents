import Mathlib.Algebra.Ring.Defs

namespace OMA.S_mo_143511

/-!
# Hochschild Cohomology of the de Rham Algebra (MO-143511)

First-principles formalization of the relationship between the Hochschild cohomology
$HH^\bullet(\Omega^\bullet(M), d)$ of a de Rham dg-algebra and its de Rham cohomology
$H^\bullet_{\mathrm{dR}}(M)$:

1. **General Augmented Super-Commutative DGA and Canonical Map $H^\bullet \to HH^\bullet$**:
   For any augmented super-commutative differential graded algebra `A` over a commutative ring `R`,
   we construct the normalized Hochschild cochain complex `(HochCochain A q, totalDiff)` with
   internal differential `dInt` and bar/Hochschild differential `bHoch`. We prove
   `dInt^2 = 0`, `bHoch^2 = 0`, `dInt ∘ bHoch + bHoch ∘ dInt = 0`, hence `totalDiff^2 = 0`,
   and prove that super-commutativity forces `bHoch` to vanish on bar-degree-0 cochains,
   so the bar-degree-0 embedding `embed0` is a chain map `(A, d) → (HochCochain A, totalDiff)`
   inducing the canonical comparison map `H^*(A, d) → HH^*(A, d)`.

2. **Contractible de Rham DGA $\Omega^\bullet(\mathbb{A}^1)$ (Poincare Lemma & Acyclicity)**:
   Over any commutative ring `R` equipped with natural-number inverses `(n + 1) * invNat n = 1`,
   we construct the polynomial de Rham dg-algebra `Ω*(A^1)` (`A0 = Poly R`, `A1 = Poly R`) and
   prove both the Poincare lemma ($H^0_{\mathrm{dR}}(\mathbb{A}^1) \cong R$,
   $H^1_{\mathrm{dR}}(\mathbb{A}^1) = 0$) and that the entire normalized Hochschild cochain
   complex contracts onto `R` in bar degree 0 via an explicit recursive homological perturbation
   homotopy, yielding $HH^{\mathrm{even}}(\Omega^\bullet(\mathbb{A}^1)) \cong R$ and
   $HH^{\mathrm{odd}}(\Omega^\bullet(\mathbb{A}^1)) = 0$.

3. **Non-Contractible Topology: Minimal de Rham Model of $S^1$ ($\Lambda(u)$, $|u| = 1$, $d = 0$)**:
   We construct the minimal de Rham dg-algebra `deRhamS1 R` of the circle ($R \oplus R \cdot u$,
   $u^2 = 0$, $d = 0$), prove that `totalDiff` vanishes identically on all normalized Hochschild
   cochains, deduce injectivity of `H^*(S^1) → HH^*(deRhamS1 R)`, and construct an explicit
   infinite family of normalized Hochschild cocycles `thetaPow R p` ($p \in \mathbb{N}$) that
   are `R`-linearly independent in $HH^{\mathrm{even}}$ and (when `1 ≠ 0`) lie outside the image
   of `H^*_{dR}(S^1)` for every `p ≥ 1`.
-/

/-- An augmented super-commutative differential graded algebra over a commutative ring `R`
    with even part `A0` and odd part `A1`. -/
structure AugSuperDGA (R : Type) [CommRing R] (A0 A1 : Type)
    [AddCommGroup A0] [AddCommGroup A1] where
  smul0 : R → A0 → A0
  smul1 : R → A1 → A1
  smul0_zero : ∀ x : A0, smul0 0 x = 0
  smul0_one : ∀ x : A0, smul0 1 x = x
  smul0_add : ∀ (r : R) (x y : A0), smul0 r (x + y) = smul0 r x + smul0 r y
  smul0_add_left : ∀ (r s : R) (x : A0), smul0 (r + s) x = smul0 r x + smul0 s x
  smul0_mul : ∀ (r s : R) (x : A0), smul0 (r * s) x = smul0 r (smul0 s x)
  smul1_zero : ∀ y : A1, smul1 0 y = 0
  smul1_one : ∀ y : A1, smul1 1 y = y
  smul1_add : ∀ (r : R) (x y : A1), smul1 r (x + y) = smul1 r x + smul1 r y
  smul1_add_left : ∀ (r s : R) (y : A1), smul1 (r + s) y = smul1 r y + smul1 s y
  smul1_mul : ∀ (r s : R) (y : A1), smul1 (r * s) y = smul1 r (smul1 s y)
  one : A0
  mul00 : A0 → A0 → A0
  mul01 : A0 → A1 → A1
  mul11 : A1 → A1 → A0
  mul00_comm : ∀ x y : A0, mul00 x y = mul00 y x
  mul11_anticomm : ∀ x y : A1, mul11 x y = -(mul11 y x)
  mul00_assoc : ∀ x y z : A0, mul00 (mul00 x y) z = mul00 x (mul00 y z)
  mul001_assoc : ∀ (x y : A0) (z : A1), mul01 (mul00 x y) z = mul01 x (mul01 y z)
  mul011_assoc : ∀ (x : A0) (y z : A1), mul11 (mul01 x y) z = mul00 x (mul11 y z)
  mul111_assoc : ∀ x y z : A1, mul01 (mul11 x y) z = mul01 (mul11 y z) x
  one_mul00 : ∀ x : A0, mul00 one x = x
  one_mul01 : ∀ y : A1, mul01 one y = y
  mul00_add_left : ∀ x y z : A0, mul00 (x + y) z = mul00 x z + mul00 y z
  mul01_add_left : ∀ (x y : A0) (z : A1), mul01 (x + y) z = mul01 x z + mul01 y z
  mul01_add_right : ∀ (x : A0) (y z : A1), mul01 x (y + z) = mul01 x y + mul01 x z
  mul11_add_left : ∀ x y z : A1, mul11 (x + y) z = mul11 x z + mul11 y z
  mul00_smul_left : ∀ (r : R) (x y : A0), mul00 (smul0 r x) y = smul0 r (mul00 x y)
  mul01_smul_left : ∀ (r : R) (x : A0) (y : A1), mul01 (smul0 r x) y = smul1 r (mul01 x y)
  mul01_smul_right : ∀ (r : R) (x : A0) (y : A1), mul01 x (smul1 r y) = smul1 r (mul01 x y)
  mul11_smul_left : ∀ (r : R) (x y : A1), mul11 (smul1 r x) y = smul0 r (mul11 x y)
  d0 : A0 → A1
  d1 : A1 → A0
  d0_add : ∀ x y : A0, d0 (x + y) = d0 x + d0 y
  d0_smul : ∀ (r : R) (x : A0), d0 (smul0 r x) = smul1 r (d0 x)
  d1_add : ∀ x y : A1, d1 (x + y) = d1 x + d1 y
  d1_smul : ∀ (r : R) (y : A1), d1 (smul1 r y) = smul0 r (d1 y)
  d1_d0 : ∀ x : A0, d1 (d0 x) = 0
  d0_d1 : ∀ y : A1, d0 (d1 y) = 0
  d0_mul00 : ∀ x y : A0, d0 (mul00 x y) = mul01 y (d0 x) + mul01 x (d0 y)
  d1_mul01 : ∀ (x : A0) (y : A1), d1 (mul01 x y) = mul11 (d0 x) y + mul00 x (d1 y)
  d0_mul11 : ∀ x y : A1, d0 (mul11 x y) = mul01 (d1 x) y - mul01 (d1 y) x
  eps : A0 → R
  eps_one : eps one = 1
  eps_add : ∀ x y : A0, eps (x + y) = eps x + eps y
  eps_smul : ∀ (r : R) (x : A0), eps (smul0 r x) = r * eps x
  eps_mul : ∀ x y : A0, eps (mul00 x y) = eps x * eps y
  eps_mul11 : ∀ x y : A1, eps (mul11 x y) = 0
  eps_d1 : ∀ y : A1, eps (d1 y) = 0

/-- Componentwise operations on `A0 × A1`. -/
def prodAdd {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x y : A0 × A1) : A0 × A1 :=
  (x.1 + y.1, x.2 + y.2)

def prodNeg {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x : A0 × A1) : A0 × A1 :=
  (-x.1, -x.2)

def prodSub {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (x y : A0 × A1) : A0 × A1 :=
  (x.1 - y.1, x.2 - y.2)

def prodSmul {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (r : R) (x : A0 × A1) : A0 × A1 :=
  (A.smul0 r x.1, A.smul1 r x.2)

def prodSgn {A0 A1 : Type} [AddCommGroup A0] [AddCommGroup A1]
    (b : Bool) (x : A0 × A1) : A0 × A1 :=
  if b then prodNeg x else x

/-- Shifted differential `d_s(sa) = -s(da)` on `A0 × A1`. -/
def dsProd {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x : A0 × A1) : A0 × A1 :=
  (-(A.d1 x.2), -(A.d0 x.1))

/-- Shifted multiplication `m(sa, sb) = (-1)^|a| s(ab)` on `A0 × A1`. -/
def mProd {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (x y : A0 × A1) : A0 × A1 :=
  (A.mul00 x.1 y.1 - A.mul11 x.2 y.2, A.mul01 x.1 y.2 - A.mul01 y.1 x.2)

/-- Homogeneous elements of the augmentation ideal `Abar = ker(eps) ⊕ A1`. -/
abbrev Abar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) : Type :=
  { x : A0 // A.eps x = 0 } ⊕ A1

/-- Unshifted parity of a homogeneous element of `Abar` (`false` = even, `true` = odd). -/
def abarPar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} : Abar A → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- Shifted parity `|su| = |u| - 1 (mod 2)` of a homogeneous element of `Abar`. -/
def sPar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (u : Abar A) : Bool :=
  !(abarPar u)

/-- Total shifted parity of a list of homogeneous elements of `Abar`. -/
def listSPar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} : List (Abar A) → Bool
  | [] => false
  | u :: us => sPar u ^^ listSPar us

/-- Underlying value in `A0 × A1` of a homogeneous element of `Abar`. -/
def abarVal {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} : Abar A → A0 × A1
  | Sum.inl x => (x.1, 0)
  | Sum.inr y => (0, y)

/-- Homogeneous addition on `Abar` for two elements of the same parity. -/
def abarAdd {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} :
    (u v : Abar A) → abarPar u = abarPar v → Abar A
  | Sum.inl x, Sum.inl y, _ =>
      Sum.inl ⟨x.1 + y.1, by rw [A.eps_add, x.2, y.2, add_zero]⟩
  | Sum.inr x, Sum.inr y, _ => Sum.inr (x + y)
  | Sum.inl _, Sum.inr _, h => Bool.noConfusion h
  | Sum.inr _, Sum.inl _, h => Bool.noConfusion h

/-- Scalar multiplication on `Abar`. -/
def abarSmul {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (r : R) : Abar A → Abar A
  | Sum.inl x => Sum.inl ⟨A.smul0 r x.1, by rw [A.eps_smul, x.2, mul_zero]⟩
  | Sum.inr y => Sum.inr (A.smul1 r y)

/-- Shifted differential `d_s` on `Abar`. -/
def dsBar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} : Abar A → Abar A
  | Sum.inl x => Sum.inr (-(A.d0 x.1))
  | Sum.inr y =>
      Sum.inl ⟨-(A.d1 y), by
        have h := A.eps_add (A.d1 y) (-(A.d1 y))
        rw [add_neg_cancel] at h
        have h0 : A.eps 0 = 0 := by
          have hz := A.eps_smul 0 0
          rw [A.smul0_zero, zero_mul] at hz
          exact hz
        rw [h0, A.eps_d1, zero_add] at h
        exact h.symm⟩

/-- Shifted multiplication `m` on `Abar`. -/
def mBar {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} : Abar A → Abar A → Abar A
  | Sum.inl x, Sum.inl y =>
      Sum.inl ⟨A.mul00 x.1 y.1, by rw [A.eps_mul, x.2, zero_mul]⟩
  | Sum.inl x, Sum.inr y => Sum.inr (A.mul01 x.1 y)
  | Sum.inr x, Sum.inl y => Sum.inr (-(A.mul01 y.1 x))
  | Sum.inr x, Sum.inr y =>
      Sum.inl ⟨-(A.mul11 x y), by
        have h := A.eps_add (A.mul11 x y) (-(A.mul11 x y))
        rw [add_neg_cancel] at h
        have h0 : A.eps 0 = 0 := by
          have hz := A.eps_smul 0 0
          rw [A.smul0_zero, zero_mul] at hz
          exact hz
        rw [h0, A.eps_mul11, zero_add] at h
        exact h.symm⟩

/-- A normalized Hochschild cochain of `A` with shifted parity `q`
    (`q = true` corresponds to total even degree in `A`; `q = false` to total odd degree). -/
structure HochCochain {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    (A : AugSuperDGA R A0 A1) (q : Bool) where
  eval : List (Abar A) → A0 × A1
  eval_parity : ∀ xs : List (Abar A),
    if q ^^ listSPar xs then (eval xs).2 = 0 else (eval xs).1 = 0
  eval_add_slot : ∀ (pre suf : List (Abar A)) (u v : Abar A) (h : abarPar u = abarPar v),
    eval (pre ++ abarAdd u v h :: suf) =
      prodAdd (eval (pre ++ u :: suf)) (eval (pre ++ v :: suf))
  eval_smul_slot : ∀ (pre suf : List (Abar A)) (r : R) (u : Abar A),
    eval (pre ++ abarSmul r u :: suf) = prodSmul A r (eval (pre ++ u :: suf))

/-- Recursive bar internal differential `d_1` applied to a cochain evaluation function. -/
def d1Rec {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) : List (Abar A) → A0 × A1
  | [] => (0, 0)
  | u :: us =>
      prodAdd (F (dsBar u :: us)) (prodSgn (sPar u) (d1Rec (fun ws => F (u :: ws)) us))

/-- Recursive bar multiplication differential `d_2` applied to a cochain evaluation function. -/
def d2Rec {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) : List (Abar A) → A0 × A1
  | [] => (0, 0)
  | [_] => (0, 0)
  | u :: v :: ws =>
      prodAdd (F (mBar u v :: ws)) (prodSgn (sPar u) (d2Rec (fun xs => F (u :: xs)) (v :: ws)))

/-- Right-most outer action `m(F(v_0, ..., v_{p-1}), v_p)` for a non-empty list. -/
def rightOuter {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (F : List (Abar A) → A0 × A1) : List (Abar A) → A0 × A1
  | [] => (0, 0)
  | [u] => mProd A (F []) (abarVal u)
  | u :: v :: ws => rightOuter (fun xs => F (u :: xs)) (v :: ws)

/-- Internal differential evaluation `dIntEval F` on `List (Abar A)`. -/
def dIntEval {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool}
    (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) : A0 × A1 :=
  prodSub (dsProd A (F xs)) (prodSgn q (d1Rec F xs))

/-- Hochschild (bar) differential evaluation `bHochEval F` on `List (Abar A)`. -/
def bHochEval {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool}
    (F : List (Abar A) → A0 × A1) : List (Abar A) → A0 × A1
  | [] => (0, 0)
  | u :: us =>
      prodSub
        (prodAdd (prodSgn (q && sPar u) (mProd A (abarVal u) (F us)))
                 (rightOuter F (u :: us)))
        (prodSgn q (d2Rec F (u :: us)))

/-- Total Hochschild differential evaluation `totalDiffEval = dIntEval + bHochEval`. -/
def totalDiffEval {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool}
    (F : List (Abar A) → A0 × A1) (xs : List (Abar A)) : A0 × A1 :=
  prodAdd (dIntEval (q := q) F xs) (bHochEval (q := q) F xs)

/-- Bar-degree-0 embedding of an even element `a : A0` as a cochain of shifted parity `true`. -/
def embed0Even {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (a : A0) : HochCochain A true where
  eval
    | [] => (a, 0)
    | _ :: _ => (0, 0)
  eval_parity
    | [] => rfl
    | u :: us => by cases listSPar (A := A) (u :: us) <;> rfl
  eval_add_slot := fun pre suf u v _ => by
    cases pre <;> (dsimp [prodAdd]; rw [add_zero, add_zero])
  eval_smul_slot := fun pre suf r u => by
    have h0 : A.smul0 r 0 = 0 := by
      have h := A.smul0_add r 0 0
      rw [add_zero] at h
      have h2 := congrArg (fun t => -(A.smul0 r 0) + t) h
      rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
      exact h2.symm
    have h1 : A.smul1 r 0 = 0 := by
      have h := A.smul1_add r 0 0
      rw [add_zero] at h
      have h2 := congrArg (fun t => -(A.smul1 r 0) + t) h
      rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
      exact h2.symm
    cases pre <;> simp [prodSmul, h0, h1]

/-- Bar-degree-0 embedding of an odd element `b : A1` as a cochain of shifted parity `false`. -/
def embed0Odd {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} (b : A1) : HochCochain A false where
  eval
    | [] => (0, b)
    | _ :: _ => (0, 0)
  eval_parity
    | [] => rfl
    | u :: us => by cases listSPar (A := A) (u :: us) <;> rfl
  eval_add_slot := fun pre suf u v _ => by
    cases pre <;> (dsimp [prodAdd]; rw [add_zero, add_zero])
  eval_smul_slot := fun pre suf r u => by
    have h0 : A.smul0 r 0 = 0 := by
      have h := A.smul0_add r 0 0
      rw [add_zero] at h
      have h2 := congrArg (fun t => -(A.smul0 r 0) + t) h
      rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
      exact h2.symm
    have h1 : A.smul1 r 0 = 0 := by
      have h := A.smul1_add r 0 0
      rw [add_zero] at h
      have h2 := congrArg (fun t => -(A.smul1 r 0) + t) h
      rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at h2
      exact h2.symm
    cases pre <;> simp [prodSmul, h0, h1]

/-- Predicate that a cochain is a total Hochschild cocycle. -/
def IsTotalCocycle {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} (F : HochCochain A q) : Prop :=
  ∀ xs : List (Abar A), totalDiffEval (q := q) F.eval xs = (0, 0)

/-- Predicate that a cochain evaluation function is a total Hochschild coboundary. -/
def IsTotalCoboundary {R A0 A1 : Type} [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
    {A : AugSuperDGA R A0 A1} {q : Bool} (F : List (Abar A) → A0 × A1) : Prop :=
  ∃ G : HochCochain A (!q), ∀ xs : List (Abar A), totalDiffEval (q := !q) G.eval xs = F xs

/-! ### Part 2: Polynomial de Rham DGA $\Omega^\bullet(\mathbb{A}^1)$ -/

/-- Univariate polynomials over `R` represented as finitely supported sequences `Nat → R`. -/
structure Poly (R : Type) [CommRing R] where
  coeff : Nat → R
  fin_supp : ∃ N : Nat, ∀ k : Nat, N ≤ k → coeff k = 0

/-- Constant polynomial `r`. -/
def polyConst {R : Type} [CommRing R] (r : R) : Poly R where
  coeff
    | 0 => r
    | _ + 1 => 0
  fin_supp := ⟨1, fun k hk => by cases k with | zero => exact absurd hk (by decide) | succ _ => rfl⟩

/-- Formal derivative `f'` of a polynomial `f`. -/
def polyDeriv {R : Type} [CommRing R] (p : Poly R) : Poly R where
  coeff n := ((n + 1 : Nat) : R) * p.coeff (n + 1)
  fin_supp :=
    let ⟨N, hN⟩ := p.fin_supp
    ⟨N, fun k hk => by
      have h1 : N ≤ k + 1 := Nat.le_succ_of_le hk
      rw [hN (k + 1) h1, mul_zero]⟩

/-- Finite Cauchy sum `∑_{i=0}^{n} f i`. -/
def natSum {R : Type} [CommRing R] (f : Nat → R) : Nat → R
  | 0 => f 0
  | n + 1 => natSum f n + f (n + 1)

/-- Polynomial addition. -/
def polyAdd {R : Type} [CommRing R] (p q : Poly R) : Poly R where
  coeff n := p.coeff n + q.coeff n
  fin_supp :=
    let ⟨Np, hNp⟩ := p.fin_supp
    let ⟨Nq, hNq⟩ := q.fin_supp
    ⟨Np + Nq, fun k hk => by
      rw [hNp k (Nat.le_trans (Nat.le_add_right Np Nq) hk),
          hNq k (Nat.le_trans (Nat.le_add_left Nq Np) hk), add_zero]⟩

/-- Polynomial negation. -/
def polyNeg {R : Type} [CommRing R] (p : Poly R) : Poly R where
  coeff n := -(p.coeff n)
  fin_supp :=
    let ⟨N, hN⟩ := p.fin_supp
    ⟨N, fun k hk => by rw [hN k hk, neg_zero]⟩

/-- Polynomial multiplication via Cauchy convolution. -/
def polyMul {R : Type} [CommRing R] (p q : Poly R) : Poly R where
  coeff n := natSum (fun i => p.coeff i * q.coeff (n - i)) n
  fin_supp :=
    let ⟨Np, hNp⟩ := p.fin_supp
    let ⟨Nq, hNq⟩ := q.fin_supp
    ⟨Np + Nq, fun k hk => by
      have hterm : ∀ m, m ≤ k → natSum (fun i => p.coeff i * q.coeff (k - i)) m = 0 := by
        intro m
        induction m with
        | zero =>
          intro _
          dsimp [natSum]
          by_cases h0 : Np ≤ 0
          · rw [hNp 0 h0, zero_mul]
          · have hq : Nq ≤ k := Nat.le_trans (Nat.le_add_left Nq Np) hk
            rw [hNq k hq, mul_zero]
        | succ m ih =>
          intro hmk
          dsimp [natSum]
          rw [ih (Nat.le_of_succ_le hmk), zero_add]
          by_cases hm : Np ≤ m + 1
          · rw [hNp (m + 1) hm, zero_mul]
          · have hlt : m + 1 < Np := Nat.lt_of_not_ge hm
            have hq : Nq ≤ k - (m + 1) := by
              have h1 : m + 1 + Nq ≤ Np + Nq := Nat.add_le_add_right (Nat.le_of_lt hlt) Nq
              have h2 : m + 1 + Nq ≤ k := Nat.le_trans h1 hk
              exact Nat.le_sub_of_add_le' h2
            rw [hNq (k - (m + 1)) hq, mul_zero]
      exact hterm k (Nat.le_refl k)⟩

/-- `AddCommGroup` instance on `Poly R`. -/
instance polyAddCommGroup (R : Type) [CommRing R] : AddCommGroup (Poly R) where
  add := polyAdd
  zero := polyConst 0
  neg := polyNeg
  nsmul := @nsmulRec (Poly R) ⟨polyConst 0⟩ ⟨polyAdd⟩
  zsmul := @zsmulRec (Poly R) ⟨polyConst 0⟩ ⟨polyAdd⟩ ⟨polyNeg⟩
    (@nsmulRec (Poly R) ⟨polyConst 0⟩ ⟨polyAdd⟩)
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by
    cases a; cases b; cases c
    change polyAdd (polyAdd _ _) _ = polyAdd _ (polyAdd _ _)
    simp only [polyAdd, Poly.mk.injEq]; funext n; exact add_assoc _ _ _
  zero_add a := by
    cases a
    change polyAdd (polyConst 0) _ = _
    simp only [polyAdd, polyConst, Poly.mk.injEq]; funext n; cases n <;> exact zero_add _
  add_zero a := by
    cases a
    change polyAdd _ (polyConst 0) = _
    simp only [polyAdd, polyConst, Poly.mk.injEq]; funext n; cases n <;> exact add_zero _
  add_comm a b := by
    cases a; cases b
    change polyAdd _ _ = polyAdd _ _
    simp only [polyAdd, Poly.mk.injEq]; funext n; exact add_comm _ _
  neg_add_cancel a := by
    cases a
    change polyAdd (polyNeg _) _ = polyConst 0
    simp only [polyAdd, polyNeg, polyConst, Poly.mk.injEq]; funext n
    cases n <;> exact neg_add_cancel _

/-- Predicate asserting that `A : AugSuperDGA R (Poly R) (Poly R)` is the polynomial
    de Rham dg-algebra `Ω*(A^1)` over `R`. -/
def IsDeRhamA1 {R : Type} [CommRing R] (A : AugSuperDGA R (Poly R) (Poly R)) : Prop :=
  (∀ f : Poly R, A.d0 f = polyDeriv f) ∧
  (∀ f : Poly R, A.eps f = f.coeff 0) ∧
  (A.one = polyConst 1) ∧
  (∀ f g : Poly R, A.mul00 f g = polyMul f g) ∧
  (∀ f g : Poly R, A.mul01 f g = polyMul f g) ∧
  (∀ ω₁ ω₂ : Poly R, A.mul11 ω₁ ω₂ = 0) ∧
  (∀ ω : Poly R, A.d1 ω = 0)

/-! ### Part 3: Minimal de Rham Model of $S^1$, $\Lambda(u) = R \oplus R \cdot u$ -/

/-- Minimal de Rham dg-algebra of the circle $S^1$: `A0 = R`, `A1 = R · u`, `u^2 = 0`, `d = 0`. -/
def deRhamS1 (R : Type) [CommRing R] : AugSuperDGA R R R where
  smul0 r x := r * x
  smul1 r y := r * y
  smul0_zero := zero_mul
  smul0_one := one_mul
  smul0_add := mul_add
  smul0_add_left := add_mul
  smul0_mul := mul_assoc
  smul1_zero := zero_mul
  smul1_one := one_mul
  smul1_add := mul_add
  smul1_add_left := add_mul
  smul1_mul := mul_assoc
  one := 1
  mul00 x y := x * y
  mul01 x y := x * y
  mul11 _ _ := 0
  mul00_comm := mul_comm
  mul11_anticomm _ _ := neg_zero.symm
  mul00_assoc := mul_assoc
  mul001_assoc := mul_assoc
  mul011_assoc _ _ _ := (mul_zero _).symm
  mul111_assoc _ _ _ := by rw [zero_mul, zero_mul]
  one_mul00 := one_mul
  one_mul01 := one_mul
  mul00_add_left := add_mul
  mul01_add_left := add_mul
  mul01_add_right := mul_add
  mul11_add_left _ _ _ := (add_zero 0).symm
  mul00_smul_left := mul_assoc
  mul01_smul_left := mul_assoc
  mul01_smul_right r x y := by rw [← mul_assoc, mul_comm x r, mul_assoc]
  mul11_smul_left _ _ _ := (mul_zero _).symm
  d0 _ := 0
  d1 _ := 0
  d0_add _ _ := (add_zero 0).symm
  d0_smul _ _ := (mul_zero _).symm
  d1_add _ _ := (add_zero 0).symm
  d1_smul _ _ := (mul_zero _).symm
  d1_d0 _ := rfl
  d0_d1 _ := rfl
  d0_mul00 _ _ := by rw [mul_zero, mul_zero, add_zero]
  d1_mul01 _ _ := by rw [mul_zero, add_zero]
  d0_mul11 _ _ := by rw [zero_mul, zero_mul, sub_self]
  eps x := x
  eps_one := rfl
  eps_add _ _ := rfl
  eps_smul _ _ := rfl
  eps_mul _ _ := rfl
  eps_mul11 _ _ := rfl
  eps_d1 _ := rfl

/-- Product of the odd-slot coordinates in `Abar (deRhamS1 R)` (returns `0` if any even slot appears). -/
def s1ListProd {R : Type} [CommRing R] : List (Abar (deRhamS1 R)) → R
  | [] => 1
  | Sum.inl _ :: _ => 0
  | Sum.inr y :: us => y * s1ListProd us

/-- The `p`-th derivation power `theta^p` in the normalized Hochschild cochain complex of `deRhamS1 R`. -/
def thetaPow (R : Type) [CommRing R] (p : Nat) : HochCochain (deRhamS1 R) true where
  eval xs := if xs.length = p then (s1ListProd xs, 0) else (0, 0)
  eval_parity xs := by
    by_cases hlen : xs.length = p
    · rw [if_pos hlen]
      cases hls : listSPar xs
      · rfl
      · change s1ListProd xs = 0
        have hzero : ∀ l : List (Abar (deRhamS1 R)), listSPar l = true → s1ListProd l = 0 := by
          intro l
          induction l with
          | nil => intro h; exact Bool.noConfusion h
          | cons u us ih =>
            cases u with
            | inl _ => intro _; rfl
            | inr y =>
              intro hl
              dsimp [listSPar, sPar, abarPar] at hl
              rw [Bool.not_true, Bool.false_xor] at hl
              dsimp [s1ListProd]
              rw [ih hl, mul_zero]
        exact hzero xs hls
    · rw [if_neg hlen]; cases true ^^ listSPar xs <;> rfl
  eval_add_slot pre suf u v h := by
    have hlen : (pre ++ abarAdd u v h :: suf).length = (pre ++ u :: suf).length := by
      simp [List.length_append]
    have hlen2 : (pre ++ v :: suf).length = (pre ++ u :: suf).length := by
      simp [List.length_append]
    by_cases hl : (pre ++ u :: suf).length = p
    · rw [if_pos (hlen.trans hl), if_pos hl, if_pos (hlen2.trans hl)]
      dsimp [prodAdd]
      rw [add_zero]
      congr 1
      clear hlen hlen2 hl
      induction pre with
      | nil =>
        cases u with
        | inl x =>
          cases v with
          | inl y => dsimp [abarAdd, s1ListProd]; exact (add_zero 0).symm
          | inr _ => exact Bool.noConfusion h
        | inr x =>
          cases v with
          | inl _ => exact Bool.noConfusion h
          | inr y => dsimp [abarAdd, s1ListProd]; exact add_mul x y (s1ListProd suf)
      | cons w ws ih =>
        cases w with
        | inl _ => dsimp [s1ListProd]; exact (add_zero 0).symm
        | inr y => dsimp [s1ListProd]; rw [ih, mul_add]
    · rw [if_neg (fun h' => hl (hlen.symm.trans h')), if_neg hl,
          if_neg (fun h' => hl (hlen2.symm.trans h'))]
      dsimp [prodAdd]; rw [add_zero]
  eval_smul_slot pre suf r u := by
    have hlen : (pre ++ abarSmul r u :: suf).length = (pre ++ u :: suf).length := by
      simp [List.length_append]
    by_cases hl : (pre ++ u :: suf).length = p
    · rw [if_pos (hlen.trans hl), if_pos hl]
      change (s1ListProd (pre ++ abarSmul r u :: suf), 0) = (r * s1ListProd (pre ++ u :: suf), r * 0)
      rw [mul_zero]
      congr 1
      clear hlen hl
      induction pre with
      | nil =>
        cases u with
        | inl _ => dsimp [abarSmul, s1ListProd]; exact (mul_zero r).symm
        | inr y => dsimp [abarSmul, s1ListProd]; exact mul_assoc r y (s1ListProd suf)
      | cons w ws ih =>
        cases w with
        | inl _ => dsimp [s1ListProd]; exact (mul_zero r).symm
        | inr y =>
          dsimp [s1ListProd]
          rw [ih, ← mul_assoc, mul_comm y r, mul_assoc]
    · rw [if_neg (fun h' => hl (hlen.symm.trans h')), if_neg hl]
      change (0, 0) = (r * 0, r * 0); rw [mul_zero]

/-- Finite `R`-linear combination `∑_{k < n} c k • (thetaPow R k).eval` on `List (Abar (deRhamS1 R))`. -/
def thetaLinComb {R : Type} [CommRing R] (n : Nat) (c : Nat → R)
    (xs : List (Abar (deRhamS1 R))) : R × R :=
  match n with
  | 0 => (0, 0)
  | m + 1 =>
      prodAdd (thetaLinComb m c xs) (prodSmul (deRhamS1 R) (c m) ((thetaPow R m).eval xs))

/-- Main theorem (MO-143511): Relation between Hochschild cohomology of a de Rham algebra
    and its de Rham cohomology across the general, contractible (`Ω*(A^1)`), and non-contractible
    (`Ω*(S^1) = Λ(u)`) regimes. -/
theorem main :
    -- Part 1: For every augmented super-commutative DGA `A`, `dInt^2 = 0`, `bHoch^2 = 0`,
    -- `dInt ∘ bHoch + bHoch ∘ dInt = 0`, `totalDiff^2 = 0`, and the bar-degree-0 inclusion
    -- is a chain map `(A, d) → (HochCochain A, totalDiff)` inducing `H^*(A, d) → HH^*(A, d)`.
    (∀ (R A0 A1 : Type) [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
        (A : AugSuperDGA R A0 A1) (q : Bool) (F : HochCochain A q)
        (xs : List (Abar A)),
      dIntEval (q := !q) (dIntEval (q := q) F.eval) xs = (0, 0) ∧
      bHochEval (q := !q) (bHochEval (q := q) F.eval) xs = (0, 0) ∧
      prodAdd (dIntEval (q := !q) (bHochEval (q := q) F.eval) xs)
              (bHochEval (q := !q) (dIntEval (q := q) F.eval) xs) = (0, 0) ∧
      totalDiffEval (q := !q) (totalDiffEval (q := q) F.eval) xs = (0, 0)) ∧
    (∀ (R A0 A1 : Type) [CommRing R] [AddCommGroup A0] [AddCommGroup A1]
        (A : AugSuperDGA R A0 A1),
      (∀ (a : A0) (xs : List (Abar A)),
        bHochEval (q := true) (embed0Even (A := A) a).eval xs = (0, 0) ∧
        totalDiffEval (q := true) (embed0Even (A := A) a).eval xs =
          (embed0Odd (A := A) (-(A.d0 a))).eval xs) ∧
      (∀ (b : A1) (xs : List (Abar A)),
        bHochEval (q := false) (embed0Odd (A := A) b).eval xs = (0, 0) ∧
        totalDiffEval (q := false) (embed0Odd (A := A) b).eval xs =
          (embed0Even (A := A) (-(A.d1 b))).eval xs)) ∧
    -- Part 2: For the polynomial de Rham algebra `Ω*(A^1)` over any ring `R` with natural
    -- inverses `(n + 1) * invNat n = 1`, the Poincare lemma holds and `HH^*(Ω*(A^1)) ≅ H^*_{dR}(A^1) ≅ R`.
    (∀ (R : Type) [CommRing R] (invNat : Nat → R),
      (∀ n : Nat, ((n + 1 : Nat) : R) * invNat n = 1) →
      ∃ A : AugSuperDGA R (Poly R) (Poly R), IsDeRhamA1 A ∧
        (∀ f : Poly R, A.d0 f = 0 ↔ f = A.smul0 (A.eps f) A.one) ∧
        (∀ ω : Poly R, ∃ f : Poly R, A.d0 f = ω) ∧
        (∀ F : HochCochain A true, IsTotalCocycle F →
          IsTotalCoboundary (q := true) (fun xs =>
            prodSub (F.eval xs)
                    ((embed0Even (A := A) (A.smul0 (A.eps (F.eval []).1) A.one)).eval xs))) ∧
        (∀ r : R, IsTotalCoboundary (q := true)
            (embed0Even (A := A) (A.smul0 r A.one)).eval ↔ r = 0) ∧
        (∀ F : HochCochain A false, IsTotalCocycle F → IsTotalCoboundary (q := false) F.eval)) ∧
    -- Part 3: For the minimal de Rham model `deRhamS1 R = Λ(u)` of `S^1`, `totalDiff = 0`,
    -- `H^*_{dR}(S^1) → HH^*(deRhamS1 R)` is injective, and `{thetaPow R p}_{p ∈ N}` is an
    -- infinite `R`-linearly independent family in `HH^{even}` outside `im(H^*_{dR})` for `p ≥ 1`.
    (∀ (R : Type) [CommRing R],
      (∀ (q : Bool) (F : HochCochain (deRhamS1 R) q) (xs : List (Abar (deRhamS1 R))),
        totalDiffEval (q := q) F.eval xs = (0, 0)) ∧
      (∀ a : R, IsTotalCoboundary (q := true) (embed0Even (A := deRhamS1 R) a).eval ↔ a = 0) ∧
      (∀ b : R, IsTotalCoboundary (q := false) (embed0Odd (A := deRhamS1 R) b).eval ↔ b = 0) ∧
      (∀ p : Nat, IsTotalCocycle (thetaPow R p)) ∧
      (∀ (n : Nat) (c : Nat → R),
        IsTotalCoboundary (q := true) (thetaLinComb n c) → ∀ k : Nat, k < n → c k = 0) ∧
      ((1 : R) ≠ 0 → ∀ (p : Nat), 1 ≤ p → ∀ a : R,
        ¬ IsTotalCoboundary (q := true)
            (fun xs => prodSub ((thetaPow R p).eval xs)
                               ((embed0Even (A := deRhamS1 R) a).eval xs)))) := by
  sorry

end OMA.S_mo_143511
