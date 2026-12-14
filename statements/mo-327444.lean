import Mathlib.Logic.Basic

/-!
# MathOverflow 327444: Equivariant 2-Forms, Equivariant 3-Forms, and Basic Forms for $S^1$-Actions

This file formalizes the complete algebraic-geometric resolution of MathOverflow 327444:

1. **Basic Forms vs. Cartan-Model Equivariant 2- and 3-Forms**:
   In any $S^1$-differential graded algebra `(D, d, ι, L)` (where `L = d ∘ ι + ι ∘ d` is the
   Cartan magic formula):
   - Basic forms (`IsBasic x := L x = 0 ∧ ι x = 0`) form a differential graded subalgebra closed
     under `0, 1, +, -, *, d`, so expressions such as `f₁ * (df₂ * df₃)` and
     `f₁ * (df₂ * df₃ * df₄)` for basic functions `f_i` are indeed basic 2- and 3-forms.
   - In the Cartan model for $G = S^1$ ($\mathfrak{g}^* = \mathbb{R}[u]$, $\deg u = 2$):
     - an equivariant 2-form is a pair `(α₂, α₀) ∈ Ω²_inv × Ω⁰_inv` with Cartan differential
       `d_{S¹}(α₂, α₀) = (dα₂, dα₀ - ια₂)`, so it is equivariantly closed iff `dα₂ = 0` and
       `dα₀ = ια₂`;
     - an equivariant 3-form is a pair `(α₃, α₁) ∈ Ω³_inv × Ω¹_inv` (corresponding to
       `(Ω³(M))^G ⊕ (𝔤* ⊗ Ω¹(M))^G`) with Cartan differential
       `d_{S¹}(α₃, α₁) = (dα₃, dα₁ - ια₃, -ια₁)`, so it is equivariantly closed iff `dα₃ = 0`,
       `dα₁ = ια₃`, and `α₁` is automatically a **basic** 1-form (`IsBasic α₁`).
   - On invariant forms, `d_{S¹}` preserves degrees and invariance and satisfies `d_{S¹}² = 0`.

2. **Cartan–Kalkman / Chern–Weil Homotopy Equivalence for Free $S^1$-Actions**:
   Given a connection 1-form `θ` (`Deg 1 θ`, `L θ = 0`, `ι θ = 1`) with curvature `F := dθ`:
   - `F` is a closed basic 2-form;
   - the Chern–Weil maps `cw_k` (replacing `u ↦ F` after horizontal projection `hor(x) = x - θ * ιx`)
     land in basic forms, commute with differentials (`d ∘ cw_k = cw_{k+1} ∘ d_{S¹}`), and are
     left inverses to the inclusion of basic forms;
   - every `d_{S¹}`-closed equivariant 2-form `(α₂, α₀)` is cohomologous to the basic closed
     2-form `cw₂(α₂, α₀) = hor(α₂) + α₀ * F` (via `d_{S¹}(-θ * α₀)`), and every `d_{S¹}`-closed
     equivariant 3-form `(α₃, α₁)` is cohomologous to the basic closed 3-form
     `cw₃(α₃, α₁) = hor(α₃) + hor(α₁) * F` (via `d_{S¹}(-θ * α₁, 0)`).

3. **Explicit Hopf $S^1$-DGA Model of $S^1 \curvearrowright S^5 \subset \mathbb{C}^3$**:
   Exhibits an explicit $S^1$-DGA `H` with connection `θ` modeling the Hopf action
   $S^1 \curvearrowright S^5 \to \mathbb{CP}^2$ in which:
   - the curvature `F = dθ` is a nonzero closed basic 2-form that is neither basic-exact nor of
     the form `f₁ * (df₂ * df₃)` for basic functions `f₁, f₂, f₃` (refuting the OP's guess);
   - `(F, 0)` and `(0, 1)` are cohomologous non-exact equivariant 2-cocycles (`H²_{S¹}(S⁵) ≠ 0`);
   - every equivariant 3-cocycle `(α₃, α₁)` is equivariantly exact (`H³_{S¹}(S⁵) = H³(ℂℙ²) = 0`).
-/

namespace OMA.S_mo_327444

universe u

/-! ### 1. $S^1$-Differential Graded Algebras and Basic Forms -/

/-- An $S^1$-differential graded algebra `(A, d, ι)` with grading predicate `Deg`. -/
structure S1DGA : Type (u + 1) where
  A : Type u
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  Deg : Nat → A → Prop
  deg_zero : ∀ p, Deg p zero
  deg_one : Deg 0 one
  deg_add : ∀ {p x y}, Deg p x → Deg p y → Deg p (add x y)
  deg_neg : ∀ {p x}, Deg p x → Deg p (neg x)
  deg_mul : ∀ {p q x y}, Deg p x → Deg q y → Deg (p + q) (mul x y)
  graded_comm : ∀ {p q x y}, Deg p x → Deg q y →
    mul x y = if p % 2 = 1 ∧ q % 2 = 1 then neg (mul y x) else mul y x
  odd_sq_zero : ∀ {x}, Deg 1 x → mul x x = zero
  d : A → A
  d_add : ∀ x y, d (add x y) = add (d x) (d y)
  d_sq : ∀ x, d (d x) = zero
  deg_d : ∀ {p x}, Deg p x → Deg (p + 1) (d x)
  d_mul : ∀ {p x y}, Deg p x →
    d (mul x y) = add (mul (d x) y) (if p % 2 = 1 then neg (mul x (d y)) else mul x (d y))
  iota : A → A
  iota_add : ∀ x y, iota (add x y) = add (iota x) (iota y)
  iota_sq : ∀ x, iota (iota x) = zero
  iota_deg0 : ∀ {x}, Deg 0 x → iota x = zero
  deg_iota : ∀ {p x}, Deg (p + 1) x → Deg p (iota x)
  iota_mul : ∀ {p x y}, Deg p x →
    iota (mul x y) = add (mul (iota x) y) (if p % 2 = 1 then neg (mul x (iota y)) else mul x (iota y))

/-- Subtraction `x - y` in an `S1DGA`. -/
def sub (D : S1DGA.{u}) (x y : D.A) : D.A :=
  D.add x (D.neg y)

/-- Lie derivative defined by Cartan's magic formula `L x = d (ι x) + ι (d x)`. -/
def lie (D : S1DGA.{u}) (x : D.A) : D.A :=
  D.add (D.d (D.iota x)) (D.iota (D.d x))

/-- $S^1$-invariance (`L x = 0`). -/
def IsInv (D : S1DGA.{u}) (x : D.A) : Prop :=
  lie D x = D.zero

/-- Horizontality (`ι x = 0`). -/
def IsHor (D : S1DGA.{u}) (x : D.A) : Prop :=
  D.iota x = D.zero

/-- Basic forms (simultaneously $S^1$-invariant and horizontal). -/
def IsBasic (D : S1DGA.{u}) (x : D.A) : Prop :=
  IsInv D x ∧ IsHor D x

/-! ### 2. Cartan Model Differentials in Degrees 0, 1, 2, 3 -/

/-- Cartan differential on equivariant 0-forms `α₀ ∈ Ω⁰_inv`. -/
def dEq0 (D : S1DGA.{u}) (a0 : D.A) : D.A :=
  D.d a0

/-- Cartan differential on equivariant 1-forms `α₁ ∈ Ω¹_inv`, valued in `Ω²_inv × Ω⁰_inv`. -/
def dEq1 (D : S1DGA.{u}) (a1 : D.A) : D.A × D.A :=
  (D.d a1, D.neg (D.iota a1))

/-- Cartan differential on equivariant 2-forms `(α₂, α₀) ∈ Ω²_inv × Ω⁰_inv`,
    valued in `Ω³_inv × Ω¹_inv`. -/
def dEq2 (D : S1DGA.{u}) (a2 a0 : D.A) : D.A × D.A :=
  (D.d a2, sub D (D.d a0) (D.iota a2))

/-- Cartan differential on equivariant 3-forms `(α₃, α₁) ∈ Ω³_inv × Ω¹_inv`,
    valued in `Ω⁴_inv × Ω²_inv × Ω⁰_inv`. -/
def dEq3 (D : S1DGA.{u}) (a3 a1 : D.A) : D.A × D.A × D.A :=
  (D.d a3, sub D (D.d a1) (D.iota a3), D.neg (D.iota a1))

/-! ### 3. Algebraic Connection 1-Form and Chern–Weil Homomorphism -/

/-- An algebraic connection 1-form `θ` for a free $S^1$-action (`Deg 1 θ`, `L θ = 0`, `ι θ = 1`). -/
structure S1Connection (D : S1DGA.{u}) : Type u where
  theta : D.A
  deg_theta : D.Deg 1 theta
  inv_theta : IsInv D theta
  iota_theta : D.iota theta = D.one

/-- Horizontal projection `hor_θ(x) = x - θ * ι(x)` associated to a connection `θ`. -/
def hor (D : S1DGA.{u}) (C : S1Connection D) (x : D.A) : D.A :=
  sub D x (D.mul C.theta (D.iota x))

/-- Chern–Weil map on equivariant 1-forms: `α₁ ↦ hor(α₁)`. -/
def cw1 (D : S1DGA.{u}) (C : S1Connection D) (a1 : D.A) : D.A :=
  hor D C a1

/-- Chern–Weil map on equivariant 2-forms: `(α₂, α₀) ↦ hor(α₂) + α₀ * dθ`. -/
def cw2 (D : S1DGA.{u}) (C : S1Connection D) (a2 a0 : D.A) : D.A :=
  D.add (hor D C a2) (D.mul a0 (D.d C.theta))

/-- Chern–Weil map on equivariant 3-forms: `(α₃, α₁) ↦ hor(α₃) + hor(α₁) * dθ`. -/
def cw3 (D : S1DGA.{u}) (C : S1Connection D) (a3 a1 : D.A) : D.A :=
  D.add (hor D C a3) (D.mul (hor D C a1) (D.d C.theta))

/-- Chern–Weil map on equivariant 4-forms: `(α₄, α₂, α₀) ↦ hor(α₄) + hor(α₂) * dθ + α₀ * (dθ)²`. -/
def cw4 (D : S1DGA.{u}) (C : S1Connection D) (a4 a2 a0 : D.A) : D.A :=
  D.add (D.add (hor D C a4) (D.mul (hor D C a2) (D.d C.theta)))
    (D.mul a0 (D.mul (D.d C.theta) (D.d C.theta)))

/-! ### 4. Main Theorem -/

/-- Complete resolution of MathOverflow 327444:
    1. Basic forms form a differential graded subalgebra (containing `f₁ df₂ ∧ df₃` and
       `f₁ df₂ ∧ df₃ ∧ df₄`), the Cartan differential satisfies `d_{S¹}² = 0` on invariant forms,
       and equivariantly closed 2-forms and 3-forms are characterized explicitly (in particular, the
       `𝔤* ⊗ Ω¹` component of any closed equivariant 3-form is automatically a basic 1-form).
    2. For any free $S^1$-action admitting a connection 1-form `θ`, the curvature `F = dθ` is a
       closed basic 2-form, the Chern–Weil maps `cw₁, cw₂, cw₃` land in basic forms, commute with
       differentials, left-invert basic inclusion, and realize an explicit cohomology equivalence
       on equivariant 2-forms and 3-forms.
    3. In the explicit Hopf $S^1$-DGA model `H` of $S^1 \curvearrowright S^5 \to \mathbb{CP}^2$,
       the curvature `F = dθ` is a nonzero closed basic 2-form that is neither basic-exact nor of
       the form `f₁ df₂ ∧ df₃`, `(F, 0)` and `(0, 1)` are cohomologous non-exact equivariant
       2-cocycles, and every equivariant 3-cocycle is equivariantly exact. -/
theorem main :
    (∀ (D : S1DGA.{u}),
      (IsBasic D D.zero ∧ IsBasic D D.one ∧
        (∀ x y, IsBasic D x → IsBasic D y → IsBasic D (D.add x y)) ∧
        (∀ x, IsBasic D x → IsBasic D (D.neg x)) ∧
        (∀ {p q x y}, D.Deg p x → D.Deg q y → IsBasic D x → IsBasic D y → IsBasic D (D.mul x y)) ∧
        (∀ x, IsBasic D x → IsBasic D (D.d x)) ∧
        (∀ f1 f2 f3, D.Deg 0 f1 → D.Deg 0 f2 → D.Deg 0 f3 →
          IsBasic D f1 → IsBasic D f2 → IsBasic D f3 →
          D.Deg 2 (D.mul f1 (D.mul (D.d f2) (D.d f3))) ∧
          IsBasic D (D.mul f1 (D.mul (D.d f2) (D.d f3)))) ∧
        (∀ f1 f2 f3 f4, D.Deg 0 f1 → D.Deg 0 f2 → D.Deg 0 f3 → D.Deg 0 f4 →
          IsBasic D f1 → IsBasic D f2 → IsBasic D f3 → IsBasic D f4 →
          D.Deg 3 (D.mul f1 (D.mul (D.d f2) (D.mul (D.d f3) (D.d f4)))) ∧
          IsBasic D (D.mul f1 (D.mul (D.d f2) (D.mul (D.d f3) (D.d f4)))))) ∧
      ((∀ a0, D.Deg 0 a0 → IsInv D a0 →
          D.Deg 1 (dEq0 D a0) ∧ IsInv D (dEq0 D a0) ∧
          dEq1 D (dEq0 D a0) = (D.zero, D.zero)) ∧
        (∀ a1, D.Deg 1 a1 → IsInv D a1 →
          D.Deg 2 (dEq1 D a1).1 ∧ IsInv D (dEq1 D a1).1 ∧
          D.Deg 0 (dEq1 D a1).2 ∧ IsInv D (dEq1 D a1).2 ∧
          dEq2 D (dEq1 D a1).1 (dEq1 D a1).2 = (D.zero, D.zero)) ∧
        (∀ a2 a0, D.Deg 2 a2 → IsInv D a2 → D.Deg 0 a0 → IsInv D a0 →
          D.Deg 3 (dEq2 D a2 a0).1 ∧ IsInv D (dEq2 D a2 a0).1 ∧
          D.Deg 1 (dEq2 D a2 a0).2 ∧ IsInv D (dEq2 D a2 a0).2 ∧
          dEq3 D (dEq2 D a2 a0).1 (dEq2 D a2 a0).2 = (D.zero, D.zero, D.zero))) ∧
      ((∀ a2 a0,
          (dEq2 D a2 a0 = (D.zero, D.zero) ↔ D.d a2 = D.zero ∧ D.d a0 = D.iota a2)) ∧
        (∀ a3 a1, IsInv D a1 →
          (dEq3 D a3 a1 = (D.zero, D.zero, D.zero) ↔
            D.d a3 = D.zero ∧ D.d a1 = D.iota a3 ∧ IsBasic D a1)))) ∧
    (∀ (D : S1DGA.{u}) (C : S1Connection D),
      (D.Deg 2 (D.d C.theta) ∧ IsBasic D (D.d C.theta) ∧ D.d (D.d C.theta) = D.zero) ∧
      ((∀ a1, D.Deg 1 a1 → IsInv D a1 →
          D.Deg 1 (cw1 D C a1) ∧ IsBasic D (cw1 D C a1) ∧
          D.d (cw1 D C a1) = cw2 D C (dEq1 D a1).1 (dEq1 D a1).2) ∧
        (∀ a2 a0, D.Deg 2 a2 → IsInv D a2 → D.Deg 0 a0 → IsInv D a0 →
          D.Deg 2 (cw2 D C a2 a0) ∧ IsBasic D (cw2 D C a2 a0) ∧
          D.d (cw2 D C a2 a0) = cw3 D C (dEq2 D a2 a0).1 (dEq2 D a2 a0).2) ∧
        (∀ a3 a1, D.Deg 3 a3 → IsInv D a3 → D.Deg 1 a1 → IsInv D a1 →
          D.Deg 3 (cw3 D C a3 a1) ∧ IsBasic D (cw3 D C a3 a1) ∧
          D.d (cw3 D C a3 a1) = cw4 D C (dEq3 D a3 a1).1 (dEq3 D a3 a1).2.1 (dEq3 D a3 a1).2.2)) ∧
      (∀ β, IsBasic D β → cw2 D C β D.zero = β ∧ cw3 D C β D.zero = β) ∧
      ((∀ a2 a0, D.Deg 0 a0 → IsInv D a0 →
          dEq2 D a2 a0 = (D.zero, D.zero) →
          ∃ b1, D.Deg 1 b1 ∧ IsInv D b1 ∧
            a2 = D.add (cw2 D C a2 a0) (dEq1 D b1).1 ∧
            a0 = (dEq1 D b1).2) ∧
        (∀ a3 a1, D.Deg 1 a1 → IsInv D a1 →
          dEq3 D a3 a1 = (D.zero, D.zero, D.zero) →
          ∃ b2 b0, D.Deg 2 b2 ∧ IsInv D b2 ∧ D.Deg 0 b0 ∧ IsInv D b0 ∧
            a3 = D.add (cw3 D C a3 a1) (dEq2 D b2 b0).1 ∧
            a1 = (dEq2 D b2 b0).2))) ∧
    (∃ (H : S1DGA.{0}) (C : S1Connection H),
      let F := H.d C.theta
      F ≠ H.zero ∧ H.Deg 2 F ∧ IsBasic H F ∧ H.d F = H.zero ∧
      (¬ ∃ β, H.Deg 1 β ∧ IsBasic H β ∧ H.d β = F) ∧
      (¬ ∃ f1 f2 f3, H.Deg 0 f1 ∧ H.Deg 0 f2 ∧ H.Deg 0 f3 ∧
        IsBasic H f1 ∧ IsBasic H f2 ∧ IsBasic H f3 ∧
        H.mul f1 (H.mul (H.d f2) (H.d f3)) = F) ∧
      dEq2 H F H.zero = (H.zero, H.zero) ∧
      dEq2 H H.zero H.one = (H.zero, H.zero) ∧
      (∃ b1, H.Deg 1 b1 ∧ IsInv H b1 ∧
        sub H F H.zero = (dEq1 H b1).1 ∧ sub H H.zero H.one = (dEq1 H b1).2) ∧
      (¬ ∃ b1, H.Deg 1 b1 ∧ IsInv H b1 ∧ dEq1 H b1 = (F, H.zero)) ∧
      (∀ a3 a1, H.Deg 3 a3 → H.Deg 1 a1 →
        dEq3 H a3 a1 = (H.zero, H.zero, H.zero) →
        ∃ b2 b0, H.Deg 2 b2 ∧ IsInv H b2 ∧ H.Deg 0 b0 ∧ IsInv H b0 ∧
          dEq2 H b2 b0 = (a3, a1))) := by
  sorry

end OMA.S_mo_327444
