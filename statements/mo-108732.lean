import Mathlib.LinearAlgebra.Matrix.Trace

namespace OMA.S_mo_108732

/-!
# Multiplicities of the Adjoint Representation `𝔤` in `∧²V` and `S²V` (MO 108732)

Let `K` be a field of characteristic zero, and let `V` be an orthogonal irreducible representation
of a simple Lie algebra `𝔤`, so `V ⊗ V ≅ End_K(V) = 𝔰𝔬(V) ⊕ Sym(V) ≅ ∧²V ⊕ S²V`. By Kostant's
theorem, the total multiplicity of `𝔤` in `V ⊗ V` equals the number `|S|` of nonzero Dynkin labels
of the self-dual highest weight `λ = σ(λ)`, where `σ = -w₀` is the Dynkin diagram involution.
We formalize all three structural components of the exact splitting between `∧²V` and `S²V`:

1. **General orthogonal involution splitting (`End_K(V) = Sym(V) ⊕ 𝔰𝔬(V)`)**:
   For any `K`-algebra `A` (modelling `End_K(V)`) with a `K`-linear anti-involution `τ`
   (`τ(τ a) = a`, `τ(a b) = τ(b) τ(a)`) and any representation `ρ : L → A` into the skew-symmetric
   part (`τ(ρ x) = -ρ x`), `τ` commutes with the adjoint action `[ρ x, -]`, splitting `A` into
   `ker(τ - 1) ⊕ ker(τ + 1)` (`S²V` and `∧²V`) and splitting every `L`-equivariant map
   `φ : L →ₗ[K] A` uniquely into its symmetric (`S²V`) and skew-symmetric (`∧²V`) components.
2. **Exact Dynkin-involution multiplicity formulae (arbitrary finite label set `S`, involution `σ`)**:
   Under the signed diagram involution `M_σ = signedPermMat K σ` on `K^S`, the projections
   `P_alt = 2⁻¹ • (1 - M_σ)` (onto `∧²V`) and `P_sym = 2⁻¹ • (1 + M_σ)` (onto `S²V`) are
   orthogonal complementary idempotents whose dimensions (= traces) satisfy:
   - `|{i ∈ S | σ i ≠ i}|` is even;
   - `m_{S²} = |{i ∈ S | σ i ≠ i}| / 2` and `m_{∧²} = |{i ∈ S | σ i = i}| + m_{S²}`;
   - `m_{∧²} + m_{S²} = |S|` and `m_{∧²} - m_{S²} = |{i ∈ S | σ i = i}|`;
   - `P_sym = 0 ↔ m_{S²} = 0 ↔ ∀ i : S, σ i = i` (explaining why all copies of `𝔤` lie in `∧²V`
     whenever `-w₀ = id`, e.g. `𝔰𝔬(2r+1)` and `𝔰𝔬(4k)`, whereas nontrivial diagram involutions
     such as `𝔰𝔩(n)` for `n ≥ 3` contribute copies to `S²V`).
3. **Explicit adjoint realization for `𝔰𝔩_n(K)` (every `n ≥ 2`)**:
   On the traceless matrices `𝔰𝔩_n(K)` with invariant symmetric form `(X, Y) ↦ tr(X Y)`, both
   the Lie bracket `slBracket X Y = X Y - Y X` (skew-symmetric, `∧²`) and the traceless Jordan
   product `slJordan X Y = X Y + Y X - (2/n) tr(X Y) I_n` (symmetric, `S²`) are traceless,
   `𝔰𝔩_n`-equivariant, and satisfy exact trace-adjointness (`tr(β(X,Y) Z) = -tr(Y β(X,Z))`,
   `tr(γ(X,Y) Z) = tr(Y γ(X,Z))`), with `slBracket ≠ 0` for all `n ≥ 2`, `slJordan = 0`
   identically for `n = 2` (`𝔰𝔩₂ ≅ 𝔰𝔬₃`), and `slJordan ≠ 0` for every `n ≥ 3`.
-/

/-- The signed permutation matrix `(M_σ)_{i,j} = -1` if `j = σ i` and `0` otherwise, representing
the transpose involution on the `|S|`-dimensional space `Hom_𝔤(𝔤, End(V))`. -/
def signedPermMat (K : Type*) [Ring K] {S : Type*} [DecidableEq S] (σ : S → S) :
    Matrix S S K :=
  fun i j => if j = σ i then -1 else 0

/-- The Lie bracket `[X, Y] = X Y - Y X` on `n × n` matrices (`∧²`-component of `𝔰𝔩_n ⊗ 𝔰𝔩_n`). -/
def slBracket {K : Type*} [CommRing K] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  X * Y - Y * X

/-- The traceless Jordan anticommutator `X Y + Y X - (2/n) tr(X Y) I_n` (`S²`-component of
`𝔰𝔩_n ⊗ 𝔰𝔩_n`). -/
def slJordan {K : Type*} [Field K] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  X * Y + Y * X - (2 / (n : K)) • (X * Y).trace • (1 : Matrix (Fin n) (Fin n) K)

/-- Membership predicate `tr(X) = 0` for the special linear Lie algebra `𝔰𝔩_n(K)`. -/
def isTraceless {K : Type*} [CommRing K] {n : ℕ} (X : Matrix (Fin n) (Fin n) K) : Prop :=
  X.trace = 0

theorem main :
    (∀ {K A L : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
      [AddCommGroup L] [Module K L]
      (τ : A →ₗ[K] A) (ρ : L → A),
      (∀ a : A, τ (τ a) = a) →
      (∀ a b : A, τ (a * b) = τ b * τ a) →
      (∀ x : L, τ (ρ x) = -ρ x) →
      (∀ (x : L) (a : A), τ (ρ x * a - a * ρ x) = ρ x * τ a - τ a * ρ x) ∧
      IsCompl (LinearMap.ker (τ - 1)) (LinearMap.ker (τ + 1)) ∧
      (∀ φ : L →ₗ[K] A,
        ∃! p : (L →ₗ[K] A) × (L →ₗ[K] A),
          (∀ x, τ (p.1 x) = p.1 x) ∧
          (∀ x, τ (p.2 x) = -p.2 x) ∧
          ∀ x, φ x = p.1 x + p.2 x)) ∧
    (∀ {K S : Type*} [Field K] [CharZero K] [Fintype S] [DecidableEq S]
      (σ : S → S),
      (∀ i : S, σ (σ i) = i) →
      let M := signedPermMat K σ
      let Palt := (2 : K)⁻¹ • ((1 : Matrix S S K) - M)
      let Psym := (2 : K)⁻¹ • ((1 : Matrix S S K) + M)
      let nFix := (Finset.univ.filter fun i : S => σ i = i).card
      let nMov := (Finset.univ.filter fun i : S => σ i ≠ i).card
      M * M = 1 ∧
      Palt * Palt = Palt ∧ Psym * Psym = Psym ∧
      Palt * Psym = 0 ∧ Psym * Palt = 0 ∧ Palt + Psym = 1 ∧
      Even nMov ∧
      Palt.trace = ((nFix + nMov / 2 : ℕ) : K) ∧
      Psym.trace = ((nMov / 2 : ℕ) : K) ∧
      (nFix + nMov / 2) + nMov / 2 = Fintype.card S ∧
      ((Psym = 0 ↔ ∀ i : S, σ i = i) ∧ (nMov / 2 = 0 ↔ ∀ i : S, σ i = i))) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
      (∀ X Y Z : Matrix (Fin n) (Fin n) K,
        isTraceless (slBracket X Y) ∧
        isTraceless (slJordan X Y) ∧
        slBracket Y X = -slBracket X Y ∧
        slJordan Y X = slJordan X Y ∧
        slBracket Z (slBracket X Y) = slBracket (slBracket Z X) Y + slBracket X (slBracket Z Y) ∧
        slBracket Z (slJordan X Y) = slJordan (slBracket Z X) Y + slJordan X (slBracket Z Y) ∧
        (slBracket X Y * Z).trace = -(Y * slBracket X Z).trace ∧
        (isTraceless Y → isTraceless Z → (slJordan X Y * Z).trace = (Y * slJordan X Z).trace)) ∧
      (∃ X Y : Matrix (Fin n) (Fin n) K,
        isTraceless X ∧ isTraceless Y ∧ slBracket X Y ≠ 0) ∧
      (∀ X Y : Matrix (Fin 2) (Fin 2) K,
        isTraceless X → isTraceless Y → slJordan X Y = 0) ∧
      (3 ≤ n → ∃ X : Matrix (Fin n) (Fin n) K,
        isTraceless X ∧ slJordan X X ≠ 0)) := by
  sorry

end OMA.S_mo_108732
