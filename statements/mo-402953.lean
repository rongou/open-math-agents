import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Categorical Dimension and Formal Codegrees (`mo-402953`)

Let `𝒞` be a complex fusion category with Grothendieck ring `Gr(𝒞)` of basis `(bᵢ)_{i ∈ I}`.
Following Etingof–Gelaki–Nikshych–Ostrik (*Tensor Categories*, Prop. 4.7.12) and Ostrik
(*On formal codegrees of fusion categories*, Math. Res. Lett. 16 (2009), 895–901, §2 & Ex. 2.4):

1. **Based / Fusion Algebra & Casimir Centrality**:
   Given a finite based fusion datum `(I, unit, dual, coeff)` over a field `K`, the fusion algebra
   `I → K` with multiplication `(x * y)_k = ∑ i j, x i * y j * N_{ij}^k` and Frobenius trace
   `τ(x) = x unit` satisfies `τ(bᵢ * bⱼ) = δ_{i, j*}` and `τ(x * y) = τ(y * x)`.
   Consequently, the Casimir element `Ω = ∑ i : I, bᵢ * b_{i*}` lies in the center of the
   fusion algebra.

2. **1-Dimensional Formal Codegree & Pivotal Categorical Dimension**:
   For any 1-dimensional representation `χ : I → K` realized by a central idempotent summand
   `e_χ` (`x * e_χ = (∑ i, x i * χ i) • e_χ`, `∑ i, e_χ i * χ i = 1`, `τ(e_χ) ≠ 0`),
   its formal codegree `f_{E_χ} = τ(e_χ)⁻¹` equals `∑ i : I, χ i * χ (dual i)`.
   In the complex pivotal case (`K = ℂ`, `χ (dual i) = star (χ i)`), the categorical dimension
   `∑ i : I, Complex.normSq (χ i)` equals `f_{E_χ}` (and is strictly positive).

3. **Higher-Dimensional Simple Blocks**:
   For any `d`-dimensional matrix block `ρ : (I → K) → M_d(K)` (`d ≥ 1`) with section `σ` and
   central idempotent `e_E` satisfying `f_E * τ(x * e_E) = Matrix.trace (ρ x)`, the Casimir
   element acts on `E` as `(d : K) * f_E • (1 : Matrix (Fin d) (Fin d) K)`.

4. **Group Algebra Specialization**:
   For any finite group `G`, the group fusion datum `groupFusionDatum G` satisfies `FusionDatum G`,
   its Casimir element is `(|G| : K) • fBasis 1`, and for the trivial character `χ _ = 1`
   (when `(Fintype.card G : K) ≠ 0`), `formalCodegree₁` equals `(Fintype.card G : K)`.
-/

namespace OMA.S_mo_402953

/-- A finite based fusion ring datum on a finite index type `I`. -/
structure FusionDatum (I : Type*) [Fintype I] [DecidableEq I] where
  /-- Index of the unit object `b₀ = 1`. -/
  unit : I
  /-- Involution `i ↦ i*` corresponding to duals. -/
  dual : I → I
  /-- Nonnegative integer structure constants `N_{ij}^k`. -/
  coeff : I → I → I → ℕ
  /-- Double dual is the identity. -/
  dual_dual : ∀ i, dual (dual i) = i
  /-- Left unit axiom `b₀ * bᵢ = bᵢ`. -/
  unit_mul : ∀ i k, coeff unit i k = if i = k then 1 else 0
  /-- Right unit axiom `bᵢ * b₀ = bᵢ`. -/
  mul_unit : ∀ i k, coeff i unit k = if i = k then 1 else 0
  /-- Associativity `(bᵢ * bⱼ) * bₖ = bᵢ * (bⱼ * bₖ)`. -/
  assoc : ∀ i j k m,
    ∑ r : I, coeff i j r * coeff r k m = ∑ r : I, coeff j k r * coeff i r m
  /-- Frobenius / rigidity pairing at the unit: `N_{ij}^{0} = δ_{i, j*}`. -/
  frobenius_unit : ∀ i j, coeff i j unit = if i = dual j then 1 else 0

section Algebra

variable {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
variable {K : Type*} [Field K]

/-- Basis element `bᵢ` in the fusion algebra `I → K`. -/
def fBasis (i : I) : I → K := fun j => if j = i then 1 else 0

/-- Fusion multiplication `(x * y)_k = ∑ i j, x i * y j * N_{ij}^k`. -/
def fMul (x y : I → K) : I → K :=
  fun k => ∑ i : I, ∑ j : I, x i * y j * (F.coeff i j k : K)

/-- Frobenius trace `τ(x) = x unit`. -/
def fTrace (x : I → K) : K := x F.unit

/-- Scalar action on `I → K`. -/
def fSmul (c : K) (x : I → K) : I → K := fun k => c * x k

/-- Casimir element `Ω = ∑ i : I, bᵢ * b_{i*}`. -/
def fCasimir : I → K :=
  fun k => ∑ i : I, fMul F (fBasis i) (fBasis (F.dual i)) k

/-- A character `χ : I → K` of the fusion ring `F`. -/
structure FusionChar where
  /-- Value of the character on basis element `bᵢ`. -/
  val : I → K
  /-- `χ(b₀) = 1`. -/
  unit_eq : val F.unit = 1
  /-- Multiplicativity `χ(bᵢ) χ(bⱼ) = ∑ k, N_{ij}^k χ(bₖ)`. -/
  mul_eq : ∀ i j, val i * val j = ∑ k : I, (F.coeff i j k : K) * val k

/-- Linear evaluation of a character `χ` on `x : I → K`. -/
def charEval (χ : FusionChar F (K := K)) (x : I → K) : K :=
  ∑ i : I, x i * χ.val i

/-- A 1-dimensional central idempotent summand realizing `χ`. -/
structure Summand1D (χ : FusionChar F (K := K)) where
  /-- The central idempotent `e_χ`. -/
  idem : I → K
  /-- `x * e_χ = χ(x) • e_χ`. -/
  absorb_left : ∀ x, fMul F x idem = fSmul (charEval F χ x) idem
  /-- `χ(e_χ) = 1`. -/
  eval_eq_one : charEval F χ idem = 1
  /-- Nonvanishing Frobenius trace `τ(e_χ) ≠ 0`. -/
  trace_ne_zero : fTrace F idem ≠ 0

/-- Formal codegree `f_{E_χ} = τ(e_χ)⁻¹` of a 1-dimensional representation `E_χ`. -/
noncomputable def formalCodegree1 {χ : FusionChar F (K := K)} (E : Summand1D F χ) : K :=
  (fTrace F E.idem)⁻¹

/-- A `d`-dimensional matrix block realization of `F` with formal codegree `f_E`. -/
structure MatrixBlock (d : ℕ) where
  /-- Algebra homomorphism `ρ : (I → K) → M_d(K)`. -/
  rho : (I → K) → Matrix (Fin d) (Fin d) K
  /-- Linear section `σ : M_d(K) → (I → K)` into the block. -/
  sigma : Matrix (Fin d) (Fin d) K → (I → K)
  /-- Central idempotent `e_E` of the block. -/
  idem : I → K
  /-- Formal codegree scalar `f_E`. -/
  codegree : K
  /-- `f_E ≠ 0`. -/
  codegree_ne_zero : codegree ≠ 0
  /-- `ρ` is additive. -/
  rho_add : ∀ x y, rho (fun k => x k + y k) = rho x + rho y
  /-- `ρ` is homogeneous. -/
  rho_smul : ∀ c x, rho (fSmul c x) = c • rho x
  /-- `ρ` is multiplicative. -/
  rho_mul : ∀ x y, rho (fMul F x y) = rho x * rho y
  /-- `σ` is a right inverse to `ρ`. -/
  rho_sigma : ∀ M, rho (sigma M) = M
  /-- `σ(M) * e_E = σ(M)`. -/
  sigma_idem : ∀ M, fMul F (sigma M) idem = sigma M
  /-- Trace formula `f_E * τ(x * e_E) = tr(ρ(x))`. -/
  trace_formula : ∀ x, codegree * fTrace F (fMul F x idem) = Matrix.trace (rho x)

end Algebra

section GroupExample

/-- The fusion datum associated to the group algebra of a finite group `G`. -/
def groupFusionDatum (G : Type*) [Group G] [Fintype G] [DecidableEq G] : FusionDatum G where
  unit := 1
  dual g := g⁻¹
  coeff g h k := if g * h = k then 1 else 0
  dual_dual := inv_inv
  unit_mul g k := by simp
  mul_unit g k := by simp
  assoc g h k m := by
    simp only [mul_boole]
    rw [Finset.sum_eq_single (g * h), Finset.sum_eq_single (h * k)]
    · simp [mul_assoc]
    · intro r _ hr; simp [Ne.symm hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro r _ hr; simp [Ne.symm hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  frobenius_unit g h := by
    simp [eq_inv_iff_mul_eq_one]

/-- The trivial 1-dimensional character of `groupFusionDatum G`. -/
def trivialGroupChar (G : Type*) [Group G] [Fintype G] [DecidableEq G] (K : Type*) [Field K] :
    FusionChar (groupFusionDatum G) (K := K) where
  val _ := 1
  unit_eq := rfl
  mul_eq g h := by simp [groupFusionDatum]

/-- The central idempotent `(1 / |G|) ∑ g, b_g` for the trivial representation of `G`. -/
noncomputable def trivialGroupSummand (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (K : Type*) [Field K] [NeZero (Fintype.card G : K)] :
    Summand1D (groupFusionDatum G) (trivialGroupChar G K) where
  idem _ := (Fintype.card G : K)⁻¹
  absorb_left x := by
    ext k
    simp only [fMul, fSmul, charEval, trivialGroupChar, groupFusionDatum, mul_one]
    simp only [apply_ite (Nat.cast : ℕ → K), Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    have hsum : ∀ j : G, (∑ i : G, if i * j = k then x i * (Fintype.card G : K)⁻¹ else 0) =
        x (k * j⁻¹) * (Fintype.card G : K)⁻¹ := by
      intro j
      rw [Finset.sum_eq_single (k * j⁻¹)]
      · simp
      · intro i _ hi
        have hij : i * j ≠ k := fun h => hi (by rw [← h, mul_inv_cancel_right])
        simp [hij]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hsum]
    rw [← Finset.sum_mul]
    congr 1
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft k)) (fun g => x (k * g⁻¹)) x (fun _ => rfl)
  eval_eq_one := by
    simp only [charEval, trivialGroupChar, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (NeZero.ne (Fintype.card G : K))
  trace_ne_zero := by
    simp only [fTrace]
    exact inv_ne_zero (NeZero.ne (Fintype.card G : K))

end GroupExample

/--
**Main Theorem (`mo-402953`)**:
1. **Casimir Centrality**: For any fusion datum `F` over a field `K`, `fCasimir F` commutes with
   every element `x : I → K`.
2. **1D Formal Codegree**: For any 1-dimensional summand `E` realizing a character `χ : FusionChar F`,
   `formalCodegree1 F E = ∑ i : I, χ.val i * χ.val (F.dual i)`.
3. **Complex Pivotal Case**: When `K = ℂ` and `χ.val (F.dual i) = star (χ.val i)` (pivotal
   structure), the categorical dimension `∑ i : I, Complex.normSq (χ.val i)` is strictly positive
   and `(∑ i : I, Complex.normSq (χ.val i) : ℂ) = formalCodegree1 F E`.
4. **Higher-Dimensional Block Casimir Identity**: For any `d`-dimensional matrix block `B` of
   formal codegree `f_E`, `B.rho (fCasimir F) = ((d : K) * B.codegree) • (1 : Matrix (Fin d) (Fin d) K)`.
5. **Group Algebra Specialization**: For any finite group `G` and field `K` with `(|G| : K) ≠ 0`,
   `fCasimir (groupFusionDatum G) = fSmul (Fintype.card G : K) (fBasis (1 : G))` and
   `formalCodegree1 (groupFusionDatum G) (trivialGroupSummand G K) = (Fintype.card G : K)`.
-/
theorem main :
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
      {K : Type*} [Field K] (x : I → K),
      fMul F x (fCasimir F) = fMul F (fCasimir F) x) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
      {K : Type*} [Field K] (χ : FusionChar F (K := K)) (E : Summand1D F χ),
      formalCodegree1 F E = ∑ i : I, χ.val i * χ.val (F.dual i)) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
      (χ : FusionChar F (K := ℂ)) (E : Summand1D F χ),
      (∀ i, χ.val (F.dual i) = star (χ.val i)) →
      0 < (∑ i : I, Complex.normSq (χ.val i)) ∧
      ((∑ i : I, Complex.normSq (χ.val i) : ℝ) : ℂ) = formalCodegree1 F E) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)
      {K : Type*} [Field K] {d : ℕ} (B : MatrixBlock F d (K := K)),
      B.rho (fCasimir F) = ((d : K) * B.codegree) • (1 : Matrix (Fin d) (Fin d) K)) ∧
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G]
      (K : Type*) [Field K] [NeZero (Fintype.card G : K)],
      fCasimir (groupFusionDatum G) = fSmul (Fintype.card G : K) (fBasis (1 : G)) ∧
      formalCodegree1 (groupFusionDatum G) (trivialGroupSummand G K) = (Fintype.card G : K)) := by
  sorry

end OMA.S_mo_402953
