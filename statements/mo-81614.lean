import Mathlib.Tactic.Ring

/-!
# Formalization of MathOverflow 81614: The Schrödinger Representation of $\mathscr{H}_3$ on $H^0(A, \mathscr{L})$

This statement formalizes the exact finite Heisenberg group $\mathscr{H}_3$, its canonical
Schrödinger representation on $V = \mathbb{Q}(\omega)(\mathbb{Z}/3) \cong \mathbb{Q}(\omega)^3$
(modeling $H^0(A, \mathscr{L})$ for a $(1, 3)$-polarized abelian surface), the distinguished
basis of sections $X, Y, Z$, irreducibility and Schur's lemma, and the exact $\mathscr{H}_3$-invariant
Hesse pencil of cubics on $|\mathscr{L}| \cong \mathbb{P}^2$:

1. **Exact Cyclotomic Field $\mathbb{Q}(\omega)$ and Heisenberg Group $\mathscr{H}_3$**:
   Over $\mathbb{Q}(\omega) = \mathbb{Q} \times \mathbb{Q}$ ($\omega^2 + \omega + 1 = 0$),
   the Heisenberg group law $(k, t, l) \cdot (k', t', l') = (k k' \chi_{l'}(t), t + t', l + l')$
   is associative with identity $(1, 0, 0)$ and explicit inverses; the generators
   $\sigma = (1, 1, 0)$ and $\tau = (1, 0, 1)$ satisfy $\sigma^3 = \tau^3 = 1$,
   $[\sigma, \tau] = (\omega, 0, 0) \neq 1$, and the center of $\mathscr{H}_3$ is precisely
   $\{(k, 0, 0) : k \neq 0\}$.
2. **Canonical Schrödinger Representation and Distinguished Sections $X, Y, Z$**:
   The action $((k, t, l) \cdot f)(x) = k \chi_l(x) f(t + x)$ is a $\mathbb{Q}(\omega)$-linear
   representation on $V = \mathbb{Q}(\omega)(\mathbb{Z}/3)$; $\sigma$ cyclically permutes
   $X \mapsto Z \mapsto Y \mapsto X$ (placing $X, Y, Z$ in a single $\mathscr{H}_3$-orbit),
   while $\tau$ diagonalizes them with distinct eigenvalues $1, \omega, \omega^2$.
3. **Irreducibility and Schur's Lemma**:
   Every nonzero $\mathscr{H}_3$-invariant subspace of $V$ equals $V$, and every
   $\mathbb{Q}(\omega)$-linear endomorphism of $V$ commuting with $\sigma$ and $\tau$ is a
   scalar multiple of the identity.
4. **Exact Classification of $\mathscr{H}_3$-Invariant Cubics (The Hesse Pencil)**:
   A homogeneous cubic $P(X, Y, Z)$ is invariant under $\sigma$ and $\tau$ if and only if
   it lies in the 2-dimensional Hesse pencil $a(X^3 + Y^3 + Z^3) + b X Y Z$.
5. **Exact Smoothness Criterion for the Hesse Pencil**:
   For $\lambda \in \mathbb{Q}(\omega)$, the Hesse cubic $X^3 + Y^3 + Z^3 - 3\lambda X Y Z = 0$
   admits a nonzero singular point $(X, Y, Z) \in \mathbb{Q}(\omega)^3 \setminus \{0\}$ if and
   only if $\lambda^3 = 1$.
-/

namespace OMA.S_mo_81614

/-- Additive zero in $\mathbb{Q}(\omega) = \mathbb{Q} \times \mathbb{Q}$. -/
def cZero : ℚ × ℚ := (0, 0)

/-- Multiplicative identity $1 \in \mathbb{Q}(\omega)$. -/
def cOne : ℚ × ℚ := (1, 0)

/-- Primitive cube root of unity $\omega \in \mathbb{Q}(\omega)$ satisfying $\omega^2 + \omega + 1 = 0$. -/
def cOmega : ℚ × ℚ := (0, 1)

/-- Addition in $\mathbb{Q}(\omega)$. -/
def cAdd (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 + y.1, x.2 + y.2)

/-- Subtraction in $\mathbb{Q}(\omega)$. -/
def cSub (x y : ℚ × ℚ) : ℚ × ℚ := (x.1 - y.1, x.2 - y.2)

/-- Multiplication in $\mathbb{Q}(\omega)$ using $\omega^2 = -1 - \omega$. -/
def cMul (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Norm $N(a + b\omega) = a^2 - ab + b^2$ in $\mathbb{Q}(\omega)$. -/
def cNorm (x : ℚ × ℚ) : ℚ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Multiplicative inverse in $\mathbb{Q}(\omega)$ for $x \neq 0$. -/
def cInv (x : ℚ × ℚ) : ℚ × ℚ :=
  ((x.1 - x.2) / cNorm x, -x.2 / cNorm x)

/-- Cube $x^3$ in $\mathbb{Q}(\omega)$. -/
def cCube (x : ℚ × ℚ) : ℚ × ℚ := cMul x (cMul x x)

/-- Character $\chi_l(x) = \omega^{l \cdot x \bmod 3}$ for $l, x \in \mathbb{Z}/3$. -/
def char3 (l x : Fin 3) : ℚ × ℚ :=
  match (l.val * x.val) % 3 with
  | 0 => cOne
  | 1 => cOmega
  | _ => (-1, -1)

/-- Group multiplication on the Heisenberg group $\mathscr{H}_3$:
$(k, t, l) \cdot (k', t', l') = (k k' \chi_{l'}(t), t + t', l + l')$. -/
def h3Mul (g₁ g₂ : (ℚ × ℚ) × Fin 3 × Fin 3) : (ℚ × ℚ) × Fin 3 × Fin 3 :=
  (cMul (cMul g₁.1 g₂.1) (char3 g₂.2.2 g₁.2.1), g₁.2.1 + g₂.2.1, g₁.2.2 + g₂.2.2)

/-- Identity element $(1, 0, 0)$ of $\mathscr{H}_3$. -/
def h3One : (ℚ × ℚ) × Fin 3 × Fin 3 := (cOne, 0, 0)

/-- Inverse element $(k^{-1} \chi_l(t), -t, -l)$ in $\mathscr{H}_3$. -/
def h3Inv (g : (ℚ × ℚ) × Fin 3 × Fin 3) : (ℚ × ℚ) × Fin 3 × Fin 3 :=
  (cMul (cInv g.1) (char3 g.2.2 g.2.1), -g.2.1, -g.2.2)

/-- Shift generator $\sigma = (1, 1, 0) \in \mathscr{H}_3$. -/
def h3Sigma : (ℚ × ℚ) × Fin 3 × Fin 3 := (cOne, 1, 0)

/-- Phase generator $\tau = (1, 0, 1) \in \mathscr{H}_3$. -/
def h3Tau : (ℚ × ℚ) × Fin 3 × Fin 3 := (cOne, 0, 1)

/-- Canonical Schrödinger representation of $\mathscr{H}_3$ on $V = \mathbb{Q}(\omega)(\mathbb{Z}/3)$:
$((k, t, l) \cdot f)(x) = k \chi_l(x) f(t + x)$. -/
def schrodAct (g : (ℚ × ℚ) × Fin 3 × Fin 3) (f : Fin 3 → ℚ × ℚ) : Fin 3 → ℚ × ℚ :=
  fun x => cMul (cMul g.1 (char3 g.2.2 x)) (f (g.2.1 + x))

/-- Characteristic basis sections $X = \delta_0, Y = \delta_1, Z = \delta_2 \in V$. -/
def delta3 (i : Fin 3) : Fin 3 → ℚ × ℚ :=
  fun x => if x = i then cOne else cZero

/-- Vector addition in $V = \mathbb{Q}(\omega)(\mathbb{Z}/3)$. -/
def vAdd (f₁ f₂ : Fin 3 → ℚ × ℚ) : Fin 3 → ℚ × ℚ :=
  fun x => cAdd (f₁ x) (f₂ x)

/-- Scalar multiplication in $V = \mathbb{Q}(\omega)(\mathbb{Z}/3)$. -/
def vSmul (c : ℚ × ℚ) (f : Fin 3 → ℚ × ℚ) : Fin 3 → ℚ × ℚ :=
  fun x => cMul c (f x)

/-- Evaluation of a general homogeneous cubic polynomial in $(X, Y, Z)$ with 10 coefficients
`(c300, c030, c003, c210, c120, c021, c012, c102, c201, c111)`. -/
def evalCubic (c : Fin 10 → ℚ × ℚ) (x y z : ℚ × ℚ) : ℚ × ℚ :=
  let t0 := cMul (c 0) (cCube x)
  let t1 := cMul (c 1) (cCube y)
  let t2 := cMul (c 2) (cCube z)
  let t3 := cMul (c 3) (cMul (cMul x x) y)
  let t4 := cMul (c 4) (cMul x (cMul y y))
  let t5 := cMul (c 5) (cMul (cMul y y) z)
  let t6 := cMul (c 6) (cMul y (cMul z z))
  let t7 := cMul (c 7) (cMul x (cMul z z))
  let t8 := cMul (c 8) (cMul (cMul x x) z)
  let t9 := cMul (c 9) (cMul x (cMul y z))
  cAdd (cAdd (cAdd (cAdd t0 t1) (cAdd t2 t3)) (cAdd (cAdd t4 t5) (cAdd t6 t7))) (cAdd t8 t9)

/-- Hesse pencil cubic $a(X^3 + Y^3 + Z^3) + b X Y Z$. -/
def hesseCubic (a b x y z : ℚ × ℚ) : ℚ × ℚ :=
  cAdd (cMul a (cAdd (cAdd (cCube x) (cCube y)) (cCube z))) (cMul b (cMul x (cMul y z)))

/-- Singularity condition for the Hesse cubic $X^3 + Y^3 + Z^3 - 3\lambda X Y Z = 0$:
all three partial derivatives $3(X^2 - \lambda YZ), 3(Y^2 - \lambda ZX), 3(Z^2 - \lambda XY)$ vanish. -/
def IsHesseSingular (lam x y z : ℚ × ℚ) : Prop :=
  cSub (cMul x x) (cMul lam (cMul y z)) = cZero ∧
  cSub (cMul y y) (cMul lam (cMul z x)) = cZero ∧
  cSub (cMul z z) (cMul lam (cMul x y)) = cZero

theorem main :
    -- (1) Exact Heisenberg group H_3 axioms, Weyl commutator, and center characterization
    ((∀ g₁ g₂ g₃, h3Mul (h3Mul g₁ g₂) g₃ = h3Mul g₁ (h3Mul g₂ g₃)) ∧
      (∀ g, h3Mul h3One g = g ∧ h3Mul g h3One = g) ∧
      (∀ g, g.1 ≠ cZero → h3Mul g (h3Inv g) = h3One ∧ h3Mul (h3Inv g) g = h3One) ∧
      (h3Mul h3Sigma (h3Mul h3Sigma h3Sigma) = h3One ∧
        h3Mul h3Tau (h3Mul h3Tau h3Tau) = h3One ∧
        h3Mul (h3Mul h3Sigma h3Tau) (h3Mul (h3Inv h3Sigma) (h3Inv h3Tau)) = (cOmega, 0, 0)) ∧
      (∀ g, g.1 ≠ cZero → ((∀ h, h.1 ≠ cZero → h3Mul g h = h3Mul h g) ↔ g.2.1 = 0 ∧ g.2.2 = 0))) ∧
    -- (2) Canonical Schrödinger representation and action on distinguished sections X, Y, Z
    ((∀ g₁ g₂ f, schrodAct (h3Mul g₁ g₂) f = schrodAct g₁ (schrodAct g₂ f)) ∧
      (∀ f, schrodAct h3One f = f) ∧
      (∀ g c f₁ f₂, schrodAct g (vAdd (vSmul c f₁) f₂) =
        vAdd (vSmul c (schrodAct g f₁)) (schrodAct g f₂)) ∧
      (schrodAct h3Sigma (delta3 0) = delta3 2 ∧
        schrodAct h3Sigma (delta3 1) = delta3 0 ∧
        schrodAct h3Sigma (delta3 2) = delta3 1) ∧
      (schrodAct h3Tau (delta3 0) = delta3 0 ∧
        schrodAct h3Tau (delta3 1) = vSmul cOmega (delta3 1) ∧
        schrodAct h3Tau (delta3 2) = vSmul (cMul cOmega cOmega) (delta3 2))) ∧
    -- (3) Irreducibility of the Schrödinger representation and Schur's lemma
    ((∀ W : (Fin 3 → ℚ × ℚ) → Prop,
        (∀ f₁ f₂, W f₁ → W f₂ → W (vAdd f₁ f₂)) →
        (∀ c f, W f → W (vSmul c f)) →
        (∀ g f, W f → W (schrodAct g f)) →
        (∃ f, W f ∧ ∃ x, f x ≠ cZero) →
        ∀ v, W v) ∧
      (∀ T : (Fin 3 → ℚ × ℚ) → (Fin 3 → ℚ × ℚ),
        (∀ f₁ f₂, T (vAdd f₁ f₂) = vAdd (T f₁) (T f₂)) →
        (∀ c f, T (vSmul c f) = vSmul c (T f)) →
        (∀ f, T (schrodAct h3Sigma f) = schrodAct h3Sigma (T f)) →
        (∀ f, T (schrodAct h3Tau f) = schrodAct h3Tau (T f)) →
        ∃ c : ℚ × ℚ, ∀ f, T f = vSmul c f)) ∧
    -- (4) Exact classification of H_3-invariant cubics on |L| ≅ P^2 as the Hesse pencil
    ((∀ a b x y z,
        hesseCubic a b z x y = hesseCubic a b x y z ∧
        hesseCubic a b x (cMul cOmega y) (cMul (cMul cOmega cOmega) z) = hesseCubic a b x y z) ∧
      (∀ c : Fin 10 → ℚ × ℚ,
        (∀ x y z, evalCubic c z x y = evalCubic c x y z) →
        (∀ x y z, evalCubic c x (cMul cOmega y) (cMul (cMul cOmega cOmega) z) = evalCubic c x y z) →
        ∃ a b : ℚ × ℚ, ∀ x y z, evalCubic c x y z = hesseCubic a b x y z)) ∧
    -- (5) Exact smoothness criterion for the Hesse pencil: singular iff λ^3 = 1
    (∀ lam : ℚ × ℚ,
      (∃ x y z : ℚ × ℚ, (x ≠ cZero ∨ y ≠ cZero ∨ z ≠ cZero) ∧ IsHesseSingular lam x y z) ↔
        cCube lam = cOne) := by
  sorry

end OMA.S_mo_81614
