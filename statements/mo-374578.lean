import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace OMA.S_mo_374578

/-- Lie bracket `[X, Y](p) = dY_p(X(p)) - dX_p(Y(p))` of vector fields on a normed space. -/
noncomputable def lieBracketVF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E → E) (p : E) : E :=
  fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p)

/-- Associative algebra commutator bracket `[X, Y] = X * Y - Y * X`. -/
def algBracket {A : Type*} [Ring A] (X Y : A) : A :=
  X * Y - Y * X

/-- Fundamental vector field `X^#(p) = d/dt|_{t=0} Φ(p, 1 + t X)` of a right action `Φ`. -/
noncomputable def fundRight {P A : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedRing A] [NormedAlgebra ℝ A] (Φ : P → A → P) (X : A) (p : P) : P :=
  fderiv ℝ (Φ p) 1 X

/-- Induced vector field `X^L(p) = d/dt|_{t=0} Ψ(1 + t X, p)` of a left action `Ψ`. -/
noncomputable def fundLeft {M A : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedRing A] [NormedAlgebra ℝ A] (Ψ : A → M → M) (X : A) (p : M) : M :=
  fderiv ℝ (fun g => Ψ g p) 1 X

/-- Sign-reversed induced vector field `-X^L` (using `-t` in the flow of a left action). -/
noncomputable def negFundLeft {M A : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedRing A] [NormedAlgebra ℝ A] (Ψ : A → M → M) (X : A) (p : M) : M :=
  -fundLeft Ψ X p

/-- Right principal action `(b, g) · h = (b, g * h)` on a trivialized principal bundle `B × Aˣ`. -/
def principalRightAction {B A : Type*} [Mul A] (u : B × A) (h : A) : B × A :=
  (u.1, u.2 * h)

/-- Vertical tangent subspace `V_u P = ker(dπ_u) = {0} × A` at any point `u ∈ B × A`. -/
def verticalSubspace {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup A] [NormedSpace ℝ A] : Submodule ℝ (B × A) :=
  LinearMap.ker (ContinuousLinearMap.fst ℝ B A).toLinearMap

/-- A vector field on `B × A` is vertical if every pointwise value lies in `V_u P = ker(dπ_u)`. -/
def IsVerticalVF {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup A] [NormedSpace ℝ A] (X : B × A → B × A) : Prop :=
  ∀ u : B × A, X u ∈ verticalSubspace

/-- A principal connection 1-form `ω` reproduces fundamental generators: `ω_u(X^#(u)) = X`. -/
def IsPrincipalConnection {B A : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedRing A] [NormedAlgebra ℝ A] (ω : B × A → (B × A →L[ℝ] A)) : Prop :=
  ∀ (b : B) (g : Aˣ) (X : A), ω (b, (g : A)) (fundRight principalRightAction X (b, (g : A))) = X

/-- Standard `2 × 2` real matrix multiplication on `Fin 2 → Fin 2 → ℝ`. -/
def matMul2 (M N : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => M i 0 * N 0 j + M i 1 * N 1 j

/-- The matrix `[[-1, 1], [0, -1]] ∈ SL(2, ℝ)` with determinant `1` and no real square root. -/
def jordanNegId : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then -1 else if i = 0 ∧ j = 1 then 1 else 0

/--
Complete resolution of MathOverflow 374578 (*Differences between induced vector fields on a
smooth manifold and on a principal bundle*):
1. **Left vs. right action sign of the Lie bracket homomorphism**:
   - Any `C²` right action `Φ : P × A → P` induces a Lie algebra **homomorphism**
     `[X^#, Y^#] = [X, Y]^#`.
   - Any `C²` left action `Ψ : A × M → M` induces a Lie algebra **anti-homomorphism**
     `[X^L, Y^L] = -[X, Y]^L`, and reversing the flow parameter (`-t`, giving `-X^L`)
     converts it into a Lie algebra **homomorphism** `[-X^L, -Y^L] = -[X, Y]^L`.
2. **Vertical fiber `V_u P` vs. vertical vector fields `𝔛_V(P)` vs. fundamental vector fields**:
   On a principal bundle `B × Aˣ ⊂ B × A`:
   - `X^#(b, g) = (0, g * X)` is vertical (`IsVerticalVF`).
   - At each fixed `u = (b, g)`, pointwise evaluation `X ↦ X^#(u)` is an `ℝ`-linear
     **bijection** `A ≃ₗ[ℝ] V_u P` (explaining the isomorphism `𝔤 ≅ V_u P` and the global
     trivialization `VP ≅ P × 𝔤`).
   - Vertical `C¹` vector fields form a Lie subalgebra closed under addition, `C¹(P)`-scaling,
     and the Lie bracket of vector fields.
   - `X ↦ X^#` is an injective Lie algebra homomorphism into vertical vector fields, but
     is **not surjective** onto smooth vertical vector fields whenever `A` is nontrivial:
     non-constant `C∞(P)`-multiples of `1^#` are vertical vector fields that are not
     fundamental vector fields.
3. **Connection splitting `T_u P = V_u P ⊕ H_u P` and decomposition `X = X^V + X^H`**:
   For any principal connection 1-form `ω`, setting `H_u P = ker(ω_u)` gives the pointwise
   direct sum `V_u P ⊓ H_u P = ⊥`, `V_u P ⊔ H_u P = ⊤`, and every vector field `X` splits
   uniquely as `X = X^V + X^H` with `X^V(u) = (ω_u(X(u)))^#(u) ∈ V_u P` (a section of `VP`,
   not a single constant fundamental vector field) and `X^H(u) ∈ H_u P`.
4. **Non-surjectivity of the Lie exponential map**:
   Addressing the premise that every element of a Lie group is `exp(tV)`: the matrix
   `[[-1, 1], [0, -1]] ∈ SL(2, ℝ)` has determinant `1`, yet admits no real square root
   `M² = g` and hence cannot be written as `exp(V) = exp(V/2)²`.
-/
theorem main :
    -- Part 1a: General C² right action induces a Lie algebra homomorphism
    (∀ (P A : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedRing A] [NormedAlgebra ℝ A]
      (Φ : P → A → P),
      ContDiff ℝ 2 (fun q : P × A => Φ q.1 q.2) →
      (∀ p : P, Φ p 1 = p) →
      (∀ (p : P) (g h : A), Φ (Φ p g) h = Φ p (g * h)) →
      ∀ (X Y : A) (p : P),
        lieBracketVF (fundRight Φ X) (fundRight Φ Y) p = fundRight Φ (algBracket X Y) p) ∧
    -- Part 1b: General C² left action induces an anti-homomorphism; -t gives a homomorphism
    (∀ (M A : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedRing A] [NormedAlgebra ℝ A]
      (Ψ : A → M → M),
      ContDiff ℝ 2 (fun q : A × M => Ψ q.1 q.2) →
      (∀ p : M, Ψ 1 p = p) →
      (∀ (g h : A) (p : M), Ψ g (Ψ h p) = Ψ (g * h) p) →
      ∀ (X Y : A) (p : M),
        lieBracketVF (fundLeft Ψ X) (fundLeft Ψ Y) p = -fundLeft Ψ (algBracket X Y) p ∧
        lieBracketVF (negFundLeft Ψ X) (negFundLeft Ψ Y) p = negFundLeft Ψ (algBracket X Y) p) ∧
    -- Part 2: Principal bundle vertical fiber isomorphism vs vertical vector fields
    (∀ (B A : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing A] [NormedAlgebra ℝ A]
      [Nontrivial A],
      (∀ (b : B) (g X : A),
        fundRight (principalRightAction (B := B) (A := A)) X (b, g) = (0, g * X)) ∧
      (∀ X : A, IsVerticalVF (fundRight (principalRightAction (B := B) (A := A)) X)) ∧
      (∀ (b : B) (g : Aˣ),
        Function.Injective (fun X : A =>
          fundRight (principalRightAction (B := B) (A := A)) X (b, (g : A))) ∧
        ∀ v ∈ verticalSubspace (B := B) (A := A),
          ∃! X : A, fundRight (principalRightAction (B := B) (A := A)) X (b, (g : A)) = v) ∧
      (∀ (V₁ V₂ : B × A → B × A) (f : B × A → ℝ),
        ContDiff ℝ 1 V₁ → ContDiff ℝ 1 V₂ →
        IsVerticalVF V₁ → IsVerticalVF V₂ →
        IsVerticalVF (V₁ + V₂) ∧
        IsVerticalVF (fun u => f u • V₁ u) ∧
        IsVerticalVF (lieBracketVF V₁ V₂)) ∧
      (Function.Injective (fun X : A =>
        fundRight (principalRightAction (B := B) (A := A)) X) ∧
       ∃ Y : B × A → B × A,
        ContDiff ℝ 2 Y ∧ IsVerticalVF Y ∧
        ∀ X : A, Y ≠ fundRight (principalRightAction (B := B) (A := A)) X)) ∧
    -- Part 3: Connection splitting T_u P = V_u P ⊕ H_u P and X = X^V + X^H
    (∀ (B A : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedRing A] [NormedAlgebra ℝ A]
      (ω : B × A → (B × A →L[ℝ] A)),
      IsPrincipalConnection ω →
      ∀ (b : B) (g : Aˣ),
        let u : B × A := (b, (g : A))
        let Hu : Submodule ℝ (B × A) := LinearMap.ker (ω u).toLinearMap
        verticalSubspace (B := B) (A := A) ⊓ Hu = ⊥ ∧
        verticalSubspace (B := B) (A := A) ⊔ Hu = ⊤ ∧
        ∀ X : B × A → B × A,
          let XV : B × A := fundRight principalRightAction (ω u (X u)) u
          let XH : B × A := X u - XV
          XV ∈ verticalSubspace (B := B) (A := A) ∧
          XH ∈ Hu ∧
          X u = XV + XH ∧
          ∀ (v h : B × A),
            v ∈ verticalSubspace (B := B) (A := A) → h ∈ Hu → X u = v + h →
            v = XV ∧ h = XH) ∧
    -- Part 4: Non-surjectivity of exp on SL(2, ℝ)
    (jordanNegId 0 0 * jordanNegId 1 1 - jordanNegId 0 1 * jordanNegId 1 0 = 1 ∧
      ∀ M : Fin 2 → Fin 2 → ℝ, matMul2 M M ≠ jordanNegId) := by
  sorry

end OMA.S_mo_374578
