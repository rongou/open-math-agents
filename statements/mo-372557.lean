import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Classification of Color Involutions on Graded Matrix Algebras

Source: https://mathoverflow.net/questions/372557

Let $k$ be a field, $G$ an abelian group, and $\varepsilon : G \times G \to k^\times$ a bicharacter
of $G$. For an elementary $G$-grading on the matrix algebra $M_n(k)$ determined by a tuple
$\mathbf{g} : \operatorname{Fin} n \to G$, the homogeneous component of degree $h \in G$ consists of
all matrices $X \in M_n(k)$ supported on entries $(i, j)$ with $\mathbf{g}(i) - \mathbf{g}(j) = h$.

A $k$-linear map $\tau : M_n(k) \to M_n(k)$ is a **color involution** (with respect to $\varepsilon$)
if:
1. $\tau(\tau(X)) = X$ for all $X \in M_n(k)$;
2. $\tau$ preserves every homogeneous component;
3. $\tau(X Y) = \varepsilon(g, h) \cdot \tau(Y) \tau(X)$ for all homogeneous $X \in M_n(k)_g$ and
   $Y \in M_n(k)_h$.

We establish a complete classification of color involutions on elementary $G$-graded matrix algebras
$(M_n(k), \mathbf{g}, \varepsilon)$:
1. **Necessity of skew-symmetry**: Whenever a color involution exists on $(M_n(k), \mathbf{g})$, the
   bicharacter satisfies $\varepsilon(g, h)\varepsilon(h, g) = 1$ on all pairs of degrees realized by
   composable matrix units.
2. **Complete parameterization**: For any skew-symmetric bicharacter $\varepsilon$, define the
   grading-preserving twist $\Psi^{-1}(X)_{ij} = \sigma(i, j)^{-1} X_{ij}$ where
   $\sigma(i, j) = \varepsilon(\mathbf{g}(i), \mathbf{g}(j))\varepsilon(\mathbf{g}(j), \mathbf{g}(j))$.
   Then $\tau$ is a color involution on $(M_n(k), \mathbf{g}, \varepsilon)$ if and only if there
   exist an invertible matrix $B \in GL_n(k)$, a degree $d \in G$, and a sign $\lambda \in k$ with
   $\lambda^2 = 1$ such that:
   - $B$ is homogeneous of degree $d$ ($B_{ij} \neq 0 \implies \mathbf{g}(i) + \mathbf{g}(j) = d$),
   - $B$ is $\varepsilon$-(skew-)symmetric ($B_{ji} = \lambda \cdot \varepsilon(\mathbf{g}(j), d)\varepsilon(\mathbf{g}(j), \mathbf{g}(j)) B_{ij}$), and
   - $\tau(X) = B^{-1} (\Psi^{-1}(X))^\top B$ for all $X \in M_n(k)$.
3. **Exact uniqueness up to scalar**: Two invertible matrices $B_1, B_2 \in GL_n(k)$ define the same
   color involution if and only if $B_2 = c \cdot B_1$ for some $c \in k^\times$.
4. **Classification up to graded isomorphism**: Two color involutions $\tau_{B_1}$ and $\tau_{B_2}$
   are conjugate by a grading-preserving invertible matrix $P \in GL_n(k)$ if and only if
   $B_2 = c \cdot (P^{-1})^\top B_1 P^{-1}$ for some $c \in k^\times$ and grading-preserving
   $P \in GL_n(k)$.
-/

namespace OMA.S_mo_372557

open Matrix

/-- A bicharacter `ε : G × G → kˣ` on an additive abelian group `G`. -/
structure Bicharacter (G : Type*) [AddCommGroup G] (k : Type*) [Field k] where
  toFun : G → G → kˣ
  map_add_left : ∀ g₁ g₂ h : G, toFun (g₁ + g₂) h = toFun g₁ h * toFun g₂ h
  map_add_right : ∀ g h₁ h₂ : G, toFun g (h₁ + h₂) = toFun g h₁ * toFun g h₂

/-- A bicharacter is skew-symmetric if `ε(g, h) * ε(h, g) = 1` for all `g, h ∈ G`. -/
def Bicharacter.IsSkewSymmetric {G : Type*} [AddCommGroup G] {k : Type*} [Field k]
    (ε : Bicharacter G k) : Prop :=
  ∀ g h : G, ε.toFun g h * ε.toFun h g = 1

/-- The `h`-homogeneous component of `M_n(k)` under the elementary `G`-grading determined by
`gr : Fin n → G`: matrices supported on `(i, j)` with `gr i - gr j = h`. -/
def IsHomogeneous {G k : Type*} [AddCommGroup G] [Field k] {n : ℕ}
    (gr : Fin n → G) (h : G) (X : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j : Fin n, X i j ≠ 0 → gr i - gr j = h

/-- A `k`-linear map `τ : M_n(k) →ₗ[k] M_n(k)` is a color involution on `(M_n(k), gr, ε)` if it is
involutive, preserves every homogeneous component, and satisfies `(X * Y)* = ε(g, h) • (Y* * X*)`
for homogeneous `X` of degree `g` and `Y` of degree `h`. -/
def IsColorInvolution {G k : Type*} [AddCommGroup G] [Field k] {n : ℕ}
    (gr : Fin n → G) (ε : Bicharacter G k)
    (τ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ X, τ (τ X) = X) ∧
  (∀ h X, IsHomogeneous gr h X → IsHomogeneous gr h (τ X)) ∧
  (∀ g h X Y, IsHomogeneous gr g X → IsHomogeneous gr h Y →
    τ (X * Y) = (ε.toFun g h : k) • (τ Y * τ X))

/-- The cocycle scalar `σ(i, j) = ε(gr i, gr j) * ε(gr j, gr j) ∈ kˣ`. -/
def twistCoeff {G k : Type*} [AddCommGroup G] [Field k] {n : ℕ}
    (gr : Fin n → G) (ε : Bicharacter G k) (i j : Fin n) : kˣ :=
  ε.toFun (gr i) (gr j) * ε.toFun (gr j) (gr j)

/-- The inverse twist linear map `Ψ⁻¹(X)_{ij} = σ(i, j)⁻¹ * X_{ij}`. -/
def invTwist {G k : Type*} [AddCommGroup G] [Field k] {n : ℕ}
    (gr : Fin n → G) (ε : Bicharacter G k) :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun X i j := ((twistCoeff gr ε i j)⁻¹ : kˣ) * X i j
  map_add' X Y := by
    ext i j
    change ((twistCoeff gr ε i j)⁻¹ : kˣ) * (X i j + Y i j) =
      ((twistCoeff gr ε i j)⁻¹ : kˣ) * X i j + ((twistCoeff gr ε i j)⁻¹ : kˣ) * Y i j
    exact mul_add _ _ _
  map_smul' c X := by
    ext i j
    change ((twistCoeff gr ε i j)⁻¹ : kˣ) * (c * X i j) =
      c * (((twistCoeff gr ε i j)⁻¹ : kˣ) * X i j)
    exact mul_left_comm _ _ _

/-- The candidate color involution `τ_B(X) = B⁻¹ * (Ψ⁻¹(X))ᵀ * B` associated to an invertible
matrix `B ∈ GL_n(k)`. -/
def matrixColorMap {G k : Type*} [AddCommGroup G] [Field k] {n : ℕ}
    (gr : Fin n → G) (ε : Bicharacter G k)
    (B : (Matrix (Fin n) (Fin n) k)ˣ) :
    Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun X := (B⁻¹ : (Matrix (Fin n) (Fin n) k)ˣ).val * (invTwist gr ε X)ᵀ * B.val
  map_add' X Y := by
    simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- A matrix `B` is form-homogeneous of degree `d ∈ G` if `B_{ij} ≠ 0 → gr i + gr j = d`. -/
def IsFormHomogeneous {G k : Type*} [AddCommGroup G] [Field k] {n : ℕ}
    (gr : Fin n → G) (d : G) (B : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j : Fin n, B i j ≠ 0 → gr i + gr j = d

/-- A matrix `B` is `(ε, d, λ)`-symmetric if `B_{ji} = λ * ε(gr j, d) * ε(gr j, gr j) * B_{ij}`
for all `i, j`. -/
def IsColorSymmetric {G k : Type*} [AddCommGroup G] [Field k] {n : ℕ}
    (gr : Fin n → G) (ε : Bicharacter G k) (d : G) (lam : k)
    (B : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j : Fin n,
    B j i = lam * (ε.toFun (gr j) d : k) * (ε.toFun (gr j) (gr j) : k) * B i j

/-- An invertible matrix `P` preserves the elementary grading `gr` if `P_{ij} ≠ 0 → gr i = gr j`. -/
def IsGradingPreserving {G k : Type*} [AddCommGroup G] [Field k] {n : ℕ}
    (gr : Fin n → G) (P : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j : Fin n, P i j ≠ 0 → gr i = gr j

/-- Main classification theorem for color involutions on elementary `G`-graded matrix algebras
`(M_n(k), gr, ε)` (MathOverflow #372557):
1. Any color involution forces `ε(gr i - gr j, gr j - gr l) * ε(gr j - gr l, gr i - gr j) = 1`.
2. For any skew-symmetric bicharacter `ε`, `τ` is a color involution iff `τ = matrixColorMap gr ε B`
   for an invertible matrix `B` that is form-homogeneous of some degree `d ∈ G` and
   `(ε, d, λ)`-symmetric for some `λ ∈ k` with `λ^2 = 1`.
3. Two invertible matrices `B₁, B₂` yield the same `matrixColorMap` iff `B₂ = c • B₁` for `c ∈ kˣ`.
4. Two `matrixColorMap`s `τ_{B₁}, τ_{B₂}` are conjugate via a grading-preserving `P ∈ GL_n(k)` iff
   `B₂ = c • ((P⁻¹)ᵀ * B₁ * P⁻¹)` for some `c ∈ kˣ` and grading-preserving `P ∈ GL_n(k)`. -/
theorem main :
    (∀ (G k : Type) [AddCommGroup G] [Field k] (n : ℕ) [NeZero n]
      (gr : Fin n → G) (ε : Bicharacter G k)
      (τ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k),
      IsColorInvolution gr ε τ →
      ∀ i j l : Fin n,
        ε.toFun (gr i - gr j) (gr j - gr l) * ε.toFun (gr j - gr l) (gr i - gr j) = 1) ∧
    (∀ (G k : Type) [AddCommGroup G] [Field k] (n : ℕ) [NeZero n]
      (gr : Fin n → G) (ε : Bicharacter G k),
      ε.IsSkewSymmetric →
      ∀ (τ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k),
        IsColorInvolution gr ε τ ↔
          ∃ (B : (Matrix (Fin n) (Fin n) k)ˣ) (d : G) (lam : k),
            lam ^ 2 = 1 ∧
            IsFormHomogeneous gr d B.val ∧
            IsColorSymmetric gr ε d lam B.val ∧
            τ = matrixColorMap gr ε B) ∧
    (∀ (G k : Type) [AddCommGroup G] [Field k] (n : ℕ) [NeZero n]
      (gr : Fin n → G) (ε : Bicharacter G k)
      (B₁ B₂ : (Matrix (Fin n) (Fin n) k)ˣ),
      matrixColorMap gr ε B₁ = matrixColorMap gr ε B₂ ↔
        ∃ c : kˣ, B₂.val = (c : k) • B₁.val) ∧
    (∀ (G k : Type) [AddCommGroup G] [Field k] (n : ℕ) [NeZero n]
      (gr : Fin n → G) (ε : Bicharacter G k)
      (B₁ B₂ : (Matrix (Fin n) (Fin n) k)ˣ),
      (∃ P : (Matrix (Fin n) (Fin n) k)ˣ,
        IsGradingPreserving gr P.val ∧
        ∀ X, matrixColorMap gr ε B₂ (P.val * X * (P⁻¹).val) =
          P.val * matrixColorMap gr ε B₁ X * (P⁻¹).val) ↔
      (∃ (P : (Matrix (Fin n) (Fin n) k)ˣ) (c : kˣ),
        IsGradingPreserving gr P.val ∧
        B₂.val = (c : k) • ((P⁻¹).valᵀ * B₁.val * (P⁻¹).val))) := by
  sorry

end OMA.S_mo_372557
