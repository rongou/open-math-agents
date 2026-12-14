import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 338776: Automorphism Groups of Projective Bundles on Riemann Surfaces

By the Narasimhan-Seshadri theorem, a stable vector bundle `E -> X` of rank `n = r + 1` on a
compact Riemann surface corresponds to an irreducible projective unitary representation
`rho : pi_1(X) -> PSU(n)`, and the projective bundle `P = P(E)` carries a canonical flat
projective unitary structure.

Formalizes the complete resolution of both questions in MO 338776:
1. **Question 1 = YES (`Aut_X^h(P) = Aut_X^u(P)`)**: For any `n >= 1` and any irreducible unitary
   representation `rho` over a Hermitian field admitting eigenvalues, every projective centralizer
   element `A in GL_n(F)` (satisfying `A rho(gamma) = chi(gamma) rho(gamma) A`) has unit-modulus
   multipliers (`conj(chi) * chi = 1`) and satisfies `A^* A = lambda I` with `lambda != 0` real
   (so `[A] in PU(n) = PSU(n)` is unitary flat).
2. **Character Embedding and Abelianness**: The multiplier `chi(gamma)` is unique; two projective
   centralizer elements with identical multipliers are scalar multiples of each other (`ProjEq`);
   and any two projective centralizer elements commute up to a nonzero scalar (`Aut_X^u(P)` is abelian).
3. **Question 2 = NO (`Aut_X^u(P) != {e}` in general)**: There exist a Hermitian field (`Q(i)`) and
   an irreducible unitary representation of rank `2` (the quaternion group `Q_8 -> SU(2)`) whose
   projective centralizer contains `4` pairwise non-proportional unitary matrices (`V_4 <= Aut_X^u(P)`).
4. **Generic Contrast (`Aut_X^h(P) = {e}`)**: There exist a Hermitian field (`Q(i)`) and an
   irreducible unitary representation of rank `2` whose projective centralizer consists solely of
   nonzero scalar matrices.
-/

namespace OMA.S_mo_338776

/-- Finite sum `f 0 + f 1 + ... + f (m - 1)` in a field. -/
def finSum {F : Type*} [Field F] : Nat → (Nat → F) → F
  | 0, _ => 0
  | m + 1, f => finSum m f + f m

/-- A field equipped with a positive-definite involutive conjugation (modelling `C` or `Q(i)`). -/
structure HermitianField (F : Type*) [Field F] where
  conj : F → F
  conj_zero : conj 0 = 0
  conj_one : conj 1 = 1
  conj_add : ∀ a b : F, conj (a + b) = conj a + conj b
  conj_neg : ∀ a : F, conj (-a) = -conj a
  conj_mul : ∀ a b : F, conj (a * b) = conj a * conj b
  conj_conj : ∀ a : F, conj (conj a) = a
  sum_norm_sq_eq_zero : ∀ (m : Nat) (f : Nat → F),
    finSum m (fun i => conj (f i) * f i) = 0 → ∀ i, i < m → f i = 0

/-- `n x n` matrices over `F`. -/
abbrev Mat (F : Type*) (n : Nat) := Fin n → Fin n → F

/-- Length-`n` column vectors over `F`. -/
abbrev Vec (F : Type*) (n : Nat) := Fin n → F

/-- Sum over `Fin n`. -/
def finSumFin {F : Type*} [Field F] {n : Nat} (f : Fin n → F) : F :=
  finSum n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

/-- Identity `n x n` matrix. -/
def matId {F : Type*} [Field F] {n : Nat} : Mat F n :=
  fun i j => if i = j then 1 else 0

/-- Matrix multiplication. -/
def matMul {F : Type*} [Field F] {n : Nat} (A B : Mat F n) : Mat F n :=
  fun i j => finSumFin (fun k => A i k * B k j)

/-- Scalar multiplication on matrices. -/
def matSmul {F : Type*} [Field F] {n : Nat} (c : F) (A : Mat F n) : Mat F n :=
  fun i j => c * A i j

/-- Matrix-vector multiplication. -/
def matVecMul {F : Type*} [Field F] {n : Nat} (A : Mat F n) (v : Vec F n) : Vec F n :=
  fun i => finSumFin (fun j => A i j * v j)

/-- Conjugate transpose `A^*`. -/
def matConjTranspose {F : Type*} [Field F] (H : HermitianField F) {n : Nat} (A : Mat F n) :
    Mat F n :=
  fun i j => H.conj (A j i)

/-- Matrix invertibility (`A in GL_n(F)`). -/
def IsInvertible {F : Type*} [Field F] {n : Nat} (A : Mat F n) : Prop :=
  ∃ B : Mat F n, matMul A B = matId ∧ matMul B A = matId

/-- Unitary matrix (`U^* U = I` and `U U^* = I`). -/
def IsUnitary {F : Type*} [Field F] (H : HermitianField F) {n : Nat} (U : Mat F n) : Prop :=
  matMul (matConjTranspose H U) U = matId ∧ matMul U (matConjTranspose H U) = matId

/-- Every `n x n` matrix over `F` admits an eigenvalue and a nonzero eigenvector
    (holds over `C` for every `n >= 1`). -/
def HasEigenvalue (F : Type*) [Field F] (n : Nat) : Prop :=
  ∀ M : Mat F n, ∃ (lam : F) (v : Vec F n),
    (∃ i : Fin n, v i ≠ 0) ∧ matVecMul M v = fun i => lam * v i

/-- A family of unitary `n x n` matrices (modelling the image of `pi_1(X)` in `U(n)`). -/
structure UnitaryRep {F : Type*} [Field F] (H : HermitianField F) (I : Type*) (n : Nat) where
  rep : I → Mat F n
  unitary : ∀ γ : I, IsUnitary H (rep γ)

/-- A `rho`-invariant `F`-linear subspace of `F^n`. -/
def IsInvariantSubspace {F : Type*} [Field F] {H : HermitianField F} {I : Type*} {n : Nat}
    (ρ : UnitaryRep H I n) (W : Vec F n → Prop) : Prop :=
  W (fun _ => 0) ∧
  (∀ u v : Vec F n, W u → W v → W (fun i => u i + v i)) ∧
  (∀ (c : F) (v : Vec F n), W v → W (fun i => c * v i)) ∧
  (∀ (γ : I) (v : Vec F n), W v → W (matVecMul (ρ.rep γ) v))

/-- Irreducibility of a unitary representation `rho`. -/
def IsIrreducible {F : Type*} [Field F] {H : HermitianField F} {I : Type*} {n : Nat}
    (ρ : UnitaryRep H I n) : Prop :=
  ∀ W : Vec F n → Prop, IsInvariantSubspace ρ W →
    (∀ v : Vec F n, W v → ∀ i : Fin n, v i = 0) ∨ (∀ v : Vec F n, W v)

/-- Projective centralizer `A in GL_n(F)` of `rho` (modelling `Aut_X^h(P)`). -/
def IsProjCentralizer {F : Type*} [Field F] {H : HermitianField F} {I : Type*} {n : Nat}
    (ρ : UnitaryRep H I n) (A : Mat F n) : Prop :=
  IsInvertible A ∧ ∀ γ : I, ∃ χ : F, matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A)

/-- Projectively unitary matrix (`[A] in PU(n) = PSU(n)`): `A^* A = lambda I` with `lambda != 0` real. -/
def IsUnitaryProj {F : Type*} [Field F] (H : HermitianField F) {n : Nat} (A : Mat F n) : Prop :=
  ∃ lam : F, lam ≠ 0 ∧ H.conj lam = lam ∧ matMul (matConjTranspose H A) A = matSmul lam matId

/-- Projective equality `[A] = [B]` in `PGL_n(F)`. -/
def ProjEq {F : Type*} [Field F] {n : Nat} (A B : Mat F n) : Prop :=
  ∃ c : F, c ≠ 0 ∧ B = matSmul c A

/-- Scalar matrix (`[A] = [I]` in `PGL_n(F)`). -/
def IsScalarMat {F : Type*} [Field F] {n : Nat} (A : Mat F n) : Prop :=
  ProjEq matId A

/-- Main theorem for MO 338776:
    1. Every projective centralizer element of an irreducible unitary representation is
       projectively unitary (`Aut_X^h(P) = Aut_X^u(P)`), with unit-modulus multipliers.
    2. Multipliers are unique, the character map is injective on projective classes, and
       `Aut_X^u(P) = Aut_X^h(P)` is abelian.
    3. Counterexample to `Aut_X^u(P) = {e}`: irreducible rank-2 unitary representation with
       4 pairwise non-proportional unitary centralizer elements (`V_4 <= Aut_X^u(P)`).
    4. Generic contrast: irreducible rank-2 unitary representation whose projective centralizer
       consists solely of nonzero scalar matrices (`Aut_X^h(P) = {e}`). -/
theorem main :
    (∀ (F I : Type) [Field F] (H : HermitianField F) (n : Nat),
        1 ≤ n → HasEigenvalue F n →
        ∀ (ρ : UnitaryRep H I n), IsIrreducible ρ →
        ∀ (A : Mat F n), IsProjCentralizer ρ A →
        IsUnitaryProj H A ∧
        (∀ (γ : I) (χ : F), matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) →
          H.conj χ * χ = 1)) ∧
    (∀ (F I : Type) [Field F] (H : HermitianField F) (n : Nat),
        1 ≤ n → HasEigenvalue F n →
        ∀ (ρ : UnitaryRep H I n), IsIrreducible ρ →
        (∀ (A : Mat F n), IsInvertible A →
          ∀ (γ : I) (χ₁ χ₂ : F),
            matMul A (ρ.rep γ) = matSmul χ₁ (matMul (ρ.rep γ) A) →
            matMul A (ρ.rep γ) = matSmul χ₂ (matMul (ρ.rep γ) A) → χ₁ = χ₂) ∧
        (∀ (A B : Mat F n), IsProjCentralizer ρ A → IsProjCentralizer ρ B →
          (∀ (γ : I) (χ : F),
            matMul A (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) A) →
            matMul B (ρ.rep γ) = matSmul χ (matMul (ρ.rep γ) B)) →
          ProjEq A B) ∧
        (∀ (A B : Mat F n), IsProjCentralizer ρ A → IsProjCentralizer ρ B →
          ProjEq (matMul A B) (matMul B A))) ∧
    (∃ (F : Type) (_ : Field F) (H : HermitianField F) (ρ : UnitaryRep H (Fin 2) 2),
        IsIrreducible ρ ∧
        ∃ M : Fin 4 → Mat F 2,
          (∀ k : Fin 4, IsUnitary H (M k) ∧ IsProjCentralizer ρ (M k)) ∧
          (∀ j k : Fin 4, j ≠ k → ¬ ProjEq (M j) (M k))) ∧
    (∃ (F : Type) (_ : Field F) (H : HermitianField F) (ρ : UnitaryRep H (Fin 4) 2),
        IsIrreducible ρ ∧
        ∀ A : Mat F 2, IsProjCentralizer ρ A → IsScalarMat A) := by
  sorry

end OMA.S_mo_338776
