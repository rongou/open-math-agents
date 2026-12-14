import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Quotient.Basic

open scoped TensorProduct DirectSum

namespace OMA.S_mo_405149

/-!
# Deducing Classical Kunneth from Derived Relative Kunneth (mo-405149)

We formalize and resolve MathOverflow 405149 on deducing the classical Kunneth
formula `H^n(X ×_S Y, M ⊠ N) ≅ ⨁_{j + m = n} H^j(X, M) ⊗ H^m(Y, N)` from the derived
relative Kunneth isomorphism `f_!(M ⊠ N) ≃ p_! M ⊗^L q_! N` in `D(S)`:

1. **Tensor product of `ℤ`-graded cochain complexes:** Over any commutative ring `R`,
   the tensor product `A ⊗_R B` of `ℤ`-graded cochain complexes carries the Koszul
   differential `d_{A ⊗ B} = d_A ⊗ id + ε_A ⊗ d_B` of degree `+1` satisfying `d² = 0`,
   and pure tensors of cocycles `a ∈ Z^j(A)`, `b ∈ Z^{n - j}(B)` are cocycles in
   `Z^n(A ⊗_R B)`.
2. **Canonical Kunneth map:** For every `R`, `A`, `B`, and `n : ℤ`, there exists a
   unique `R`-linear map `Φ_n : (⨁ j, H^j(A) ⊗_R H^{n - j}(B)) →ₗ[R] H^n(A ⊗_R B)`
   sending `[a] ⊗ [b]` in summand `j` to `[a ⊗ b]`.
3. **Kunneth isomorphism over a field (`S = Spec k`):** When `R = k` is a field,
   for any `ℤ`-graded cochain complexes `A, B` of `k`-vector spaces and every `n : ℤ`,
   the canonical Kunneth map `Φ_n` is bijective.
4. **Deduction from derived relative Kunneth:** Consequently, for any `ℤ`-graded
   cochain complex `C` of `k`-vector spaces quasi-isomorphic to `A ⊗_k B` (modeling
   `f_!(M ⊠ N) ≃ p_! M ⊗_k^L q_! N`), composing the induced cohomology isomorphism
   `H^n(A ⊗_k B) ≃ H^n(C)` with `Φ_n` yields an explicit `k`-linear bijection
   `(⨁ j, H^j(A) ⊗_k H^{n - j}(B)) ≃ H^n(C)` for every `n : ℤ`.
5. **Failure over `ℤ` (`S = pt`, abelian sheaves):** Over `R = ℤ`, the naive Kunneth
   isomorphism fails even for free cochain complexes: there exist `ℤ`-graded cochain
   complexes `A, B` over `ℤ` for which `⨁ j, H^j(A) ⊗_ℤ H^{1 - j}(B)` is trivial
   while `H^1(A ⊗_ℤ B)` is nontrivial (obstructed by `Tor_1^ℤ`), so `Φ_1` is not
   surjective.
-/

universe u v

/-- A `ℤ`-graded cochain complex of `R`-modules represented via a `DirectSum.Decomposition`
of its total module `carrier` with a degree `+1` differential `d` satisfying `d ∘ d = 0`. -/
structure CochainComplex (R : Type u) [CommRing R] : Type (max u (v + 1)) where
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  deg : ℤ → Submodule R carrier
  [decomp : DirectSum.Decomposition deg]
  d : carrier →ₗ[R] carrier
  d_deg : ∀ (n : ℤ) (x : carrier), x ∈ deg n → d x ∈ deg (n + 1)
  d_comp_d : ∀ x : carrier, d (d x) = 0

instance {R : Type u} [CommRing R] (A : CochainComplex.{u, v} R) : AddCommGroup A.carrier :=
  A.addCommGroup

instance {R : Type u} [CommRing R] (A : CochainComplex.{u, v} R) : Module R A.carrier :=
  A.module

instance {R : Type u} [CommRing R] (A : CochainComplex.{u, v} R) : DirectSum.Decomposition A.deg :=
  A.decomp

/-- Cocycles of `A` in degree `n : ℤ`. -/
def cycles {R : Type u} [CommRing R] (A : CochainComplex.{u, v} R) (n : ℤ) :
    Submodule R A.carrier :=
  A.deg n ⊓ LinearMap.ker A.d

/-- Coboundaries of `A` in degree `n : ℤ`, viewed as a submodule of `cycles A n`. -/
def boundaries {R : Type u} [CommRing R] (A : CochainComplex.{u, v} R) (n : ℤ) :
    Submodule R (cycles A n) :=
  (A.deg n ⊓ LinearMap.range A.d).comap (cycles A n).subtype

/-- The `n`-th cohomology `R`-module `H^n(A) = Z^n(A) / B^n(A)`. -/
abbrev Cohomology {R : Type u} [CommRing R] (A : CochainComplex.{u, v} R) (n : ℤ) : Type v :=
  cycles A n ⧸ boundaries A n

/-- Canonical quotient map `Z^n(A) → H^n(A)`. -/
def cohomClass {R : Type u} [CommRing R] (A : CochainComplex.{u, v} R) (n : ℤ) :
    cycles A n →ₗ[R] Cohomology A n :=
  Submodule.mkQ (boundaries A n)

/-- The grading parity involution `ε_A : A →ₗ[R] A` acting as `(-1)^|n|` on `A.deg n`. -/
noncomputable def signMap {R : Type u} [CommRing R] (A : CochainComplex.{u, v} R) :
    A.carrier →ₗ[R] A.carrier :=
  (DirectSum.toModule R ℤ A.carrier fun n =>
    ((-1 : R) ^ n.natAbs) • (A.deg n).subtype).comp
    (DirectSum.decomposeLinearEquiv A.deg).toLinearMap

/-- Degree `n` component of `A ⊗_R B`. -/
def tensorDeg {R : Type u} [CommRing R] (A B : CochainComplex.{u, v} R) (n : ℤ) :
    Submodule R (A.carrier ⊗[R] B.carrier) :=
  ⨆ j : ℤ, LinearMap.range (TensorProduct.map (A.deg j).subtype (B.deg (n - j)).subtype)

/-- The Koszul differential `d_A ⊗ id + ε_A ⊗ d_B` on `A ⊗_R B`. -/
noncomputable def tensorDiff {R : Type u} [CommRing R] (A B : CochainComplex.{u, v} R) :
    (A.carrier ⊗[R] B.carrier) →ₗ[R] (A.carrier ⊗[R] B.carrier) :=
  TensorProduct.map A.d LinearMap.id + TensorProduct.map (signMap A) B.d

/-- Degree `n` cocycles of `A ⊗_R B`. -/
noncomputable def tensorCycles {R : Type u} [CommRing R] (A B : CochainComplex.{u, v} R) (n : ℤ) :
    Submodule R (A.carrier ⊗[R] B.carrier) :=
  tensorDeg A B n ⊓ LinearMap.ker (tensorDiff A B)

/-- Degree `n` coboundaries of `A ⊗_R B` inside `tensorCycles A B n`. -/
noncomputable def tensorBoundaries {R : Type u} [CommRing R] (A B : CochainComplex.{u, v} R)
    (n : ℤ) : Submodule R (tensorCycles A B n) :=
  (tensorDeg A B n ⊓ LinearMap.range (tensorDiff A B)).comap (tensorCycles A B n).subtype

/-- The `n`-th cohomology `H^n(A ⊗_R B)`. -/
abbrev TensorCohomology {R : Type u} [CommRing R] (A B : CochainComplex.{u, v} R) (n : ℤ) :
    Type v :=
  tensorCycles A B n ⧸ tensorBoundaries A B n

/-- Canonical quotient map `Z^n(A ⊗_R B) → H^n(A ⊗_R B)`. -/
noncomputable def tensorCohomClass {R : Type u} [CommRing R] (A B : CochainComplex.{u, v} R)
    (n : ℤ) : tensorCycles A B n →ₗ[R] TensorCohomology A B n :=
  Submodule.mkQ (tensorBoundaries A B n)

/-- Predicate stating that `Φ` is the canonical Kunneth map sending `[a] ⊗ [b]` in summand `j`
to `[a ⊗ b]`. -/
def IsKunnethMap {R : Type u} [CommRing R] (A B : CochainComplex.{u, v} R) (n : ℤ)
    (Φ : (⨁ j : ℤ, Cohomology A j ⊗[R] Cohomology B (n - j)) →ₗ[R] TensorCohomology A B n) :
    Prop :=
  ∀ (j : ℤ) (a : cycles A j) (b : cycles B (n - j))
    (hab : a.1 ⊗ₜ[R] b.1 ∈ tensorCycles A B n),
    Φ (DirectSum.of (fun i : ℤ => Cohomology A i ⊗[R] Cohomology B (n - i)) j
      (cohomClass A j a ⊗ₜ[R] cohomClass B (n - j) b)) =
      tensorCohomClass A B n ⟨a.1 ⊗ₜ[R] b.1, hab⟩

/-- A degree-0 chain map `u : A ⊗_R B → C` that is a quasi-isomorphism (induces a bijection
on cohomology in every degree `n : ℤ`). -/
def IsTensorQuasiIso {R : Type u} [CommRing R] (A B C : CochainComplex.{u, v} R)
    (u : (A.carrier ⊗[R] B.carrier) →ₗ[R] C.carrier) : Prop :=
  (∀ n x, x ∈ tensorDeg A B n → u x ∈ C.deg n) ∧
  (∀ x, C.d (u x) = u (tensorDiff A B x)) ∧
  (∀ n : ℤ, ∃ H_u : TensorCohomology A B n →ₗ[R] Cohomology C n,
    (∀ (z : tensorCycles A B n) (hz : u z.1 ∈ cycles C n),
      H_u (tensorCohomClass A B n z) = cohomClass C n ⟨u z.1, hz⟩) ∧
    Function.Bijective H_u)

theorem main :
    (∀ (R : Type u) [CommRing R] (A B : CochainComplex.{u, v} R),
      (∀ n x, x ∈ tensorDeg A B n → tensorDiff A B x ∈ tensorDeg A B (n + 1)) ∧
      (∀ x, tensorDiff A B (tensorDiff A B x) = 0) ∧
      (∀ (n j : ℤ) (a : cycles A j) (b : cycles B (n - j)),
        a.1 ⊗ₜ[R] b.1 ∈ tensorCycles A B n) ∧
      (∀ n : ℤ, ∃! Φ, IsKunnethMap A B n Φ)) ∧
    (∀ (k : Type u) [Field k] (A B : CochainComplex.{u, v} k) (n : ℤ),
      ∃! Φ, IsKunnethMap A B n Φ ∧ Function.Bijective Φ) ∧
    (∀ (k : Type u) [Field k] (A B C : CochainComplex.{u, v} k)
      (u : (A.carrier ⊗[k] B.carrier) →ₗ[k] C.carrier),
      IsTensorQuasiIso A B C u →
      ∀ n : ℤ, ∃ Ψ : (⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)) →ₗ[k] Cohomology C n,
        (∀ (j : ℤ) (a : cycles A j) (b : cycles B (n - j))
          (hab : u (a.1 ⊗ₜ[k] b.1) ∈ cycles C n),
          Ψ (DirectSum.of (fun i : ℤ => Cohomology A i ⊗[k] Cohomology B (n - i)) j
            (cohomClass A j a ⊗ₜ[k] cohomClass B (n - j) b)) =
            cohomClass C n ⟨u (a.1 ⊗ₜ[k] b.1), hab⟩) ∧
        Function.Bijective Ψ) ∧
    (∃ (A B : CochainComplex.{0, 0} ℤ),
      Subsingleton (⨁ j : ℤ, Cohomology A j ⊗[ℤ] Cohomology B (1 - j)) ∧
      Nontrivial (TensorCohomology A B 1) ∧
      ∀ Φ, IsKunnethMap A B 1 Φ → ¬ Function.Surjective Φ) := by
  sorry

end OMA.S_mo_405149
