import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orbit Closures in Smooth Irreducible Components (`mo-412180`)

We formalize Friedrich Knop's answer to MathOverflow 412180:
a smooth irreducible representation variety $\mathcal{Z} = V$ can have the property that
**every non-trivial orbit closure** $\overline{G \cdot v}$ ($v \neq 0$) is **singular** at $0$,
together with both of Knop's minimal examples and the smooth-summand converse criterion:

1. **General Singular-Orbit-Closure Theorem (Knop's Criterion)**:
   Let $H$ act linearly on $V = \mathbb{C}^n$ via $\rho : H \to \mathrm{GL}_n(\mathbb{C})$ and let
   $G = \mathbb{C}^\times \times H$ act by $(c, h) \cdot v = c \cdot \rho(h) v$.
   - Every polynomial $f \in I(G \cdot v)$ satisfies $f(0) = 0$, and the Zariski tangent space
     $T_0(\overline{G \cdot v}) = \{w \in \mathbb{C}^n \mid \forall f \in I(G \cdot v),\, df_0(w) = 0\}$
     contains $H \cdot v$.
   - If $V$ is $H$-irreducible, then either $v = 0$ (giving the trivial closed orbit with
     $T_0(\{0\}) = \{0\}$) or $v \neq 0$ (giving $T_0(\overline{G \cdot v}) = V$).
   - Consequently, if $v \neq 0$ and $I(G \cdot v) \neq \{0\}$ (so $\overline{G \cdot v} \subsetneq V$
     is a proper closed subvariety, e.g. when every $H$-orbit has codimension $\ge 2$), then
     every $f \in I(G \cdot v)$ has $df_0 = 0$ while $I(G \cdot v) \neq \{0\}$, so
     $\overline{G \cdot v}$ is singular at $0$ ($\dim T_0(\overline{G \cdot v}) = n > \dim \overline{G \cdot v}$).

2. **Minimal Example 1 (Quaternion group $Q_8$ on $\mathbb{C}^2$)**:
   With the standard faithful 2-dimensional representation of $Q_8 \subset \mathrm{SL}_2(\mathbb{C})$:
   - $\mathbb{C}^2$ is $Q_8$-irreducible.
   - For every $v \neq 0 \in \mathbb{C}^2$, there exists a non-zero homogeneous polynomial of degree $4$
     in $I(\mathbb{C}^\times \cdot Q_8 \cdot v)$, while $T_0(\overline{\mathbb{C}^\times \cdot Q_8 \cdot v}) = \mathbb{C}^2$.
     Thus every non-trivial orbit closure in the smooth space $\mathbb{C}^2$ is singular at $0$.

3. **Minimal Example 2 (Adjoint representation $\mathfrak{sl}_3(\mathbb{C})$ of $\mathrm{SL}_3(\mathbb{C})$)**:
   - $\mathfrak{sl}_3(\mathbb{C}) \cong \mathbb{C}^8$ is an irreducible $\mathrm{SL}_3(\mathbb{C})$-representation
     under conjugation.
   - Every $M \in \mathfrak{sl}_3(\mathbb{C})$ has centralizer of dimension $\ge 2$ in $\mathfrak{sl}_3(\mathbb{C})$
     (so every $\mathrm{SL}_3(\mathbb{C})$-orbit has codimension $\ge 2$).
   - For every $M \neq 0 \in \mathfrak{sl}_3(\mathbb{C})$, there exists a non-zero polynomial in
     $I(\mathbb{C}^\times \cdot \mathrm{SL}_3(\mathbb{C}) \cdot M)$ (built from $\mathrm{tr}(X^2)$ and $\det(X)$),
     while $T_0(\overline{\mathbb{C}^\times \cdot \mathrm{SL}_3(\mathbb{C}) \cdot M}) = \mathfrak{sl}_3(\mathbb{C})$.
     Thus every non-trivial orbit closure in $\mathfrak{sl}_3(\mathbb{C})$ is singular at $0$.

4. **Smooth Orbit Closure Criterion (Open-Orbit Summand)**:
   Conversely, if a linear subspace $W \subseteq \mathbb{C}^n$ contains $v$ whose $G$-orbit
   is contained in $W$ and Zariski-dense in $W$, then $I(G \cdot v) = I(W)$ and
   $T_0(\overline{G \cdot v}) = W$, so $\overline{G \cdot v} = W$ is smooth.
-/

namespace OMA.S_mo_412180

/-- The vanishing ideal of a subset $S \subseteq \mathbb{C}^n$ in $\mathbb{C}[X_0, \dots, X_{n-1}]$. -/
def vanishingIdeal {n : ℕ} (S : Set (Fin n → ℂ)) : Set (MvPolynomial (Fin n) ℂ) :=
  {f | ∀ x ∈ S, MvPolynomial.eval x f = 0}

/-- The differential $df_0(w) = \sum_{i} w_i \cdot (\partial_i f)(0)$ of a polynomial at the origin. -/
noncomputable def diffAtZero {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (w : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, w i * MvPolynomial.eval 0 (MvPolynomial.pderiv i f)

/-- The Zariski tangent space at $0$ of the Zariski closure of $S \subseteq \mathbb{C}^n$:
$T_0(\overline{S}) = \{w \in \mathbb{C}^n \mid \forall f \in I(S),\, df_0(w) = 0\}$. -/
def tangentSpaceAtZero {n : ℕ} (S : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  {w | ∀ f ∈ vanishingIdeal S, diffAtZero f w = 0}

/-- The scaled orbit $G \cdot v = \{c \cdot \rho(h) v \mid c \in \mathbb{C}^\times, h \in H\}$
for a linear action $\rho : H \to M_n(\mathbb{C})$ on $\mathbb{C}^n$. -/
def scaledOrbit {n : ℕ} {H : Type*} (ρ : H → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Set (Fin n → ℂ) :=
  {x | ∃ (c : ℂ) (h : H), c ≠ 0 ∧ x = c • (ρ h).mulVec v}

/-- A linear representation $\rho : H \to M_n(\mathbb{C})$ is irreducible if the only
$H$-invariant $\mathbb{C}$-subspaces of $\mathbb{C}^n$ are $\{0\}$ and $\mathbb{C}^n$. -/
def IsIrrep {n : ℕ} {H : Type*} (ρ : H → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ h : H, ∀ w ∈ W, (ρ h).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤

/-- The 8-element quaternion group $Q_8 \subset \mathrm{SL}_2(\mathbb{C})$ indexed by
`Fin 8`: $\pm I, \pm i\sigma_3, \pm i\sigma_2, \pm i\sigma_1$. -/
def q8Mat (k : Fin 8) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k.val with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![-1, 0; 0, -1]
  | 2 => !![Complex.I, 0; 0, -Complex.I]
  | 3 => !![-Complex.I, 0; 0, Complex.I]
  | 4 => !![0, 1; -1, 0]
  | 5 => !![0, -1; 1, 0]
  | 6 => !![0, Complex.I; Complex.I, 0]
  | _ => !![0, -Complex.I; -Complex.I, 0]

/-- Coordinate isomorphism $\mathbb{C}^8 \xrightarrow{\sim} \mathfrak{sl}_3(\mathbb{C})$ sending
$x = (x_0, \dots, x_7)$ to the traceless $3 \times 3$ matrix with diagonal $(x_0, x_1, -x_0-x_1)$. -/
def sl3Mat (x : Fin 8 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x 0, x 2, x 3;
     x 4, x 1, x 5;
     x 6, x 7, -(x 0 + x 1)]

/-- Inverse coordinate map $\mathfrak{sl}_3(\mathbb{C}) \to \mathbb{C}^8$. -/
def sl3Coords (M : Matrix (Fin 3) (Fin 3) ℂ) : Fin 8 → ℂ :=
  ![M 0 0, M 1 1, M 0 1, M 0 2, M 1 0, M 1 2, M 2 0, M 2 1]

/-- The group $\mathrm{SL}_3(\mathbb{C})$ represented by invertible $3 \times 3$ matrices
$(g, g^{-1})$ with $\det g = 1$. -/
def SL3 : Type :=
  {p : Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ //
    p.1.det = 1 ∧ p.1 * p.2 = 1 ∧ p.2 * p.1 = 1}

/-- The adjoint action of $g \in \mathrm{SL}_3(\mathbb{C})$ on $\mathfrak{sl}_3(\mathbb{C}) \cong \mathbb{C}^8$,
represented as an $8 \times 8$ matrix via conjugation $M \mapsto g M g^{-1}$. -/
def sl3AdMat (g : SL3) : Matrix (Fin 8) (Fin 8) ℂ :=
  fun i j => sl3Coords (g.1.1 * sl3Mat (Pi.single j 1) * g.1.2) i

/-- The Lie-algebraic centralizer of $M \in \mathfrak{sl}_3(\mathbb{C})$ inside $\mathfrak{sl}_3(\mathbb{C})$:
$Z_{\mathfrak{sl}_3}(M) = \{X \in \mathfrak{sl}_3(\mathbb{C}) \mid MX = XM\}$. -/
def sl3Centralizer (M : Matrix (Fin 3) (Fin 3) ℂ) : Submodule ℂ (Fin 8 → ℂ) where
  carrier := {x | M * sl3Mat x = sl3Mat x * M}
  add_mem' := by
    intro x y hx hy
    change M * sl3Mat (x + y) = sl3Mat (x + y) * M
    have hadd : sl3Mat (x + y) = sl3Mat x + sl3Mat y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat]; ring
    rw [hadd, Matrix.mul_add, Matrix.add_mul, hx, hy]
  zero_mem' := by
    change M * sl3Mat 0 = sl3Mat 0 * M
    have hzero : sl3Mat 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat]
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  smul_mem' := by
    intro c x hx
    change M * sl3Mat (c • x) = sl3Mat (c • x) * M
    have hsmul : sl3Mat (c • x) = c • sl3Mat x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Mat]; ring
    rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, hx]

/-- Main theorem for `mo-412180`:
1. **Knop's General Singular-Orbit-Closure Theorem**: For any irreducible representation
   $\rho : H \to \mathrm{GL}_n(\mathbb{C})$ (closed under identity, multiplication, and inverses)
   and $G = \mathbb{C}^\times \times H$:
   (a) Every $f \in I(G \cdot v)$ satisfies $f(0) = 0$;
   (b) $H \cdot v \subseteq T_0(\overline{G \cdot v})$;
   (c) If $v = 0$ then $T_0(\overline{G \cdot v}) = \{0\}$; if $v \neq 0$ then
       $T_0(\overline{G \cdot v}) = \mathbb{C}^n$, so whenever $I(G \cdot v)$ contains a non-zero
       polynomial, every $f \in I(G \cdot v)$ has $df_0 = 0$ (hence $\overline{G \cdot v}$ is
       singular at $0$).
2. **Minimal Example 1 ($Q_8$ on $\mathbb{C}^2$)**:
   $\mathbb{C}^2$ is $Q_8$-irreducible, and for every $v \neq 0 \in \mathbb{C}^2$,
   $T_0(\overline{\mathbb{C}^\times \cdot Q_8 \cdot v}) = \mathbb{C}^2$ while there exists
   $0 \neq f \in I(\mathbb{C}^\times \cdot Q_8 \cdot v)$.
3. **Minimal Example 2 ($\mathrm{SL}_3(\mathbb{C})$ on $\mathfrak{sl}_3(\mathbb{C})$)**:
   $\mathfrak{sl}_3(\mathbb{C})$ is $\mathrm{SL}_3(\mathbb{C})$-irreducible; every
   $M \in \mathfrak{sl}_3(\mathbb{C})$ has $\dim Z_{\mathfrak{sl}_3}(M) \ge 2$ (witnessed by two
   linearly independent commuting traceless matrices, i.e., codimension $\ge 2$); and for every
   $x \neq 0 \in \mathbb{C}^8$, $T_0(\overline{\mathbb{C}^\times \cdot \mathrm{SL}_3(\mathbb{C}) \cdot x}) = \mathbb{C}^8$
   while there exists $0 \neq f \in I(\mathbb{C}^\times \cdot \mathrm{SL}_3(\mathbb{C}) \cdot x)$.
4. **Smooth Orbit Closure Criterion**:
   If a linear subspace $W \subseteq \mathbb{C}^n$ contains $v$ whose scaled orbit $G \cdot v$ is
   contained in $W$ and Zariski-dense in $W$, then $I(G \cdot v) = I(W)$ and
   $T_0(\overline{G \cdot v}) = W$. -/
theorem main :
    -- Part 1: Knop's General Singular-Orbit-Closure Theorem
    (∀ (n : ℕ) (H : Type) (ρ : H → Matrix (Fin n) (Fin n) ℂ),
      (∃ e : H, ρ e = 1) →
      (∀ h₁ h₂ : H, ∃ h₃ : H, ρ h₁ * ρ h₂ = ρ h₃) →
      (∀ h : H, ∃ h' : H, ρ h * ρ h' = 1 ∧ ρ h' * ρ h = 1) →
      IsIrrep ρ →
      ∀ v : Fin n → ℂ,
        (∀ f ∈ vanishingIdeal (scaledOrbit ρ v), MvPolynomial.eval 0 f = 0) ∧
        (∀ h : H, (ρ h).mulVec v ∈ tangentSpaceAtZero (scaledOrbit ρ v)) ∧
        (v = 0 → tangentSpaceAtZero (scaledOrbit ρ v) = {0}) ∧
        (v ≠ 0 → tangentSpaceAtZero (scaledOrbit ρ v) = Set.univ ∧
          ∀ f ∈ vanishingIdeal (scaledOrbit ρ v), ∀ w : Fin n → ℂ, diffAtZero f w = 0)) ∧
    -- Part 2: Minimal Example 1 — Quaternion group Q_8 on ℂ²
    (IsIrrep q8Mat ∧
     ∀ v : Fin 2 → ℂ, v ≠ 0 →
       tangentSpaceAtZero (scaledOrbit q8Mat v) = Set.univ ∧
       ∃ f ∈ vanishingIdeal (scaledOrbit q8Mat v), f ≠ 0) ∧
    -- Part 3: Minimal Example 2 — Adjoint representation sl_3(ℂ) of SL_3(ℂ)
    (IsIrrep sl3AdMat ∧
     (∀ x : Fin 8 → ℂ,
       ∃ u₁ u₂ : Fin 8 → ℂ,
         u₁ ∈ sl3Centralizer (sl3Mat x) ∧
         u₂ ∈ sl3Centralizer (sl3Mat x) ∧
         ∀ a b : ℂ, a • u₁ + b • u₂ = 0 → a = 0 ∧ b = 0) ∧
     ∀ x : Fin 8 → ℂ, x ≠ 0 →
       tangentSpaceAtZero (scaledOrbit sl3AdMat x) = Set.univ ∧
       ∃ f ∈ vanishingIdeal (scaledOrbit sl3AdMat x), f ≠ 0) ∧
    -- Part 4: Smooth Orbit Closure Criterion (Open-Orbit Summand)
    (∀ (n : ℕ) (H : Type) (ρ : H → Matrix (Fin n) (Fin n) ℂ)
        (W : Submodule ℂ (Fin n → ℂ)) (v : Fin n → ℂ),
      scaledOrbit ρ v ⊆ (W : Set (Fin n → ℂ)) →
      (∀ f ∈ vanishingIdeal (scaledOrbit ρ v), ∀ w ∈ W, MvPolynomial.eval w f = 0) →
      vanishingIdeal (scaledOrbit ρ v) = vanishingIdeal (W : Set (Fin n → ℂ)) ∧
      tangentSpaceAtZero (scaledOrbit ρ v) = (W : Set (Fin n → ℂ))) := by
  sorry

end OMA.S_mo_412180
