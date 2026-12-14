import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Explicit Quotient-Stack Description of `Map([𝔸¹/μ₂], [Mat₂/GL₂])` (`mo-507761`)

Formalization of MathOverflow 507761 (*How to describe the mapping stack as quotient stack?*):

Let `k` be a field of characteristic `≠ 2` (in particular `k = ℂ`). Let `μ₂` act on
`𝔸¹ = Spec k[u]` by `u ↦ -u`, and let `GL₂` act on `Mat₂` by left multiplication.
A morphism `f : [𝔸¹/μ₂] → [Mat₂/GL₂]` corresponds to a `μ₂`-equivariant rank-2 bundle
(given over `k[u]` by a `μ₂`-cocycle `c(u) ∈ GL₂(k[u])` with `c(-u) c(u) = I₂`, classified
up to conjugation by constant involutions `J ∈ GL₂(k)` with `J² = I₂`) together with a
`μ₂`-equivariant polynomial matrix `M(u) ∈ Mat₂(k[u])` satisfying `M(-u) = c(u) M(u)`,
modulo left multiplication by `μ₂`-equivariant gauge transformations `g(u) ∈ GL₂(k[u])`.

This theorem establishes the complete explicit quotient-stack decomposition and the exact
characterization of the representable substack `Map^rep([𝔸¹/μ₂], [Mat₂/GL₂])`:

1. **Three-Component Classification of Involutions**: Every `2 × 2` involution `J² = I₂`
   over `k` is `GL₂(k)`-conjugate to exactly one of the three canonical representatives
   `I₂`, `-I₂`, or `diag(1, -1)`, which are pairwise non-conjugate.
2. **Quotient-Stack Group Action and Conjugation Equivalence**: For every involution `J`,
   the equivariant gauge group `𝒢_J = {g(u) : g(-u) = J g(u) J}` acts by left multiplication
   on `ℳ_J = {M(u) : M(-u) = J M(u)}`, and conjugation by `P ∈ GL₂(k)` induces an equivariant
   equivalence `(𝒢_J, ℳ_J) ≃ (𝒢_{P⁻¹ J P}, ℳ_{P⁻¹ J P})`.
3. **Explicit Polynomial Parameterization of All Three Components**:
   - `+I₂` component: `ℳ_{I₂} = Mat₂(k[u²])` acted on by `𝒢_{I₂} = GL₂(k[u²])`;
   - `-I₂` component: `ℳ_{-I₂} = u · Mat₂(k[u²])` acted on by `𝒢_{-I₂} = GL₂(k[u²])`;
   - `diag(1, -1)` component: `ℳ_mix` consists of matrices with even first row and odd second
     row, acted on by the parahoric gauge group `𝒢_mix` of matrices with even diagonal and
     odd off-diagonal entries.
4. **Representable Substack `Map^rep([𝔸¹/μ₂], [Mat₂/GL₂])`**: For any `μ₂`-cocycle `c(u)`
   and equivariant `M(u)`, evaluation at the stacky origin `u = 0` yields an involution
   `c(0) ∈ Stab_{GL₂}(M(0))`; the stabilizer homomorphism `μ₂ → Stab_{GL₂}(M(0))` is
   injective if and only if `c(0) ≠ I₂`, which is invariant under polynomial gauge
   transformations. Consequently, `Map^rep([𝔸¹/μ₂], [Mat₂/GL₂])` is precisely the disjoint
   union of the `diag(1, -1)` and `-I₂` quotient-stack components, excluding `+I₂`.
-/

namespace OMA.S_mo_507761

/-- Substitution `u ↦ -u` on `k[u]`. -/
noncomputable def negSubst {R : Type*} [CommRing R] (p : Polynomial R) : Polynomial R :=
  p.eval₂ Polynomial.C (-Polynomial.X)

/-- Substitution `t ↦ u²` sending `k[t]` onto the even subalgebra `k[u²] ⊆ k[u]`. -/
noncomputable def sqSubst {R : Type*} [CommRing R] (p : Polynomial R) : Polynomial R :=
  p.eval₂ Polynomial.C (Polynomial.X ^ 2)

/-- Entrywise `u ↦ -u` on `2 × 2` polynomial matrices. -/
noncomputable def invMatrix {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) (Polynomial R)) : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  M.map negSubst

/-- Entrywise evaluation at the stacky origin `u = 0`. -/
def evalZero {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) (Polynomial R)) : Matrix (Fin 2) (Fin 2) R :=
  M.map (Polynomial.eval 0)

/-- Constant `2 × 2` polynomial matrix associated to `A ∈ Mat₂(R)`. -/
noncomputable def constMat {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  A.map Polynomial.C

/-- Canonical reflection involution `diag(1, -1) ∈ GL₂(R)`. -/
def diagMix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![1, -1]

/-- `μ₂`-equivariance predicate `M(-u) = J M(u)` defining the space `ℳ_J`. -/
def IsEquivMap {R : Type*} [CommRing R]
    (J : Matrix (Fin 2) (Fin 2) R) (M : Matrix (Fin 2) (Fin 2) (Polynomial R)) : Prop :=
  invMatrix M = constMat J * M

/-- `μ₂`-equivariance predicate `g(-u) = J g(u) J` defining the gauge group `𝒢_J`. -/
def IsEquivGauge {R : Type*} [CommRing R]
    (J : Matrix (Fin 2) (Fin 2) R) (g : Matrix (Fin 2) (Fin 2) (Polynomial R)) : Prop :=
  invMatrix g = constMat J * g * constMat J

/-- Explicit quotient-stack decomposition of `Map([𝔸¹/μ₂], [Mat₂/GL₂])` and exact
characterization of the representable substack `Map^rep([𝔸¹/μ₂], [Mat₂/GL₂])`. -/
theorem main :
    (∀ {k : Type*} [Field k], (2 : k) ≠ 0 →
      (∀ J : Matrix (Fin 2) (Fin 2) k, J * J = 1 →
        ∃ P P' : Matrix (Fin 2) (Fin 2) k,
          P * P' = 1 ∧ P' * P = 1 ∧
          (P' * J * P = 1 ∨ P' * J * P = -1 ∨ P' * J * P = diagMix k)) ∧
      (∀ P P' : Matrix (Fin 2) (Fin 2) k, P * P' = 1 → P' * P = 1 →
        P' * (1 : Matrix (Fin 2) (Fin 2) k) * P ≠ -1 ∧
        P' * (1 : Matrix (Fin 2) (Fin 2) k) * P ≠ diagMix k ∧
        P' * (-1 : Matrix (Fin 2) (Fin 2) k) * P ≠ diagMix k)) ∧
    (∀ {R : Type*} [CommRing R] (J : Matrix (Fin 2) (Fin 2) R), J * J = 1 →
      IsEquivGauge J 1 ∧
      (∀ g1 g2, IsEquivGauge J g1 → IsEquivGauge J g2 → IsEquivGauge J (g1 * g2)) ∧
      (∀ g M, IsEquivGauge J g → IsEquivMap J M → IsEquivMap J (g * M)) ∧
      (∀ P P' : Matrix (Fin 2) (Fin 2) R, P * P' = 1 → P' * P = 1 →
        (∀ g, IsEquivGauge J g →
          IsEquivGauge (P' * J * P) (constMat P' * g * constMat P)) ∧
        (∀ M, IsEquivMap J M →
          IsEquivMap (P' * J * P) (constMat P' * M)))) ∧
    (∀ {k : Type*} [Field k], (2 : k) ≠ 0 →
      (∀ M : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivMap (1 : Matrix (Fin 2) (Fin 2) k) M ↔
          ∃ N : Matrix (Fin 2) (Fin 2) (Polynomial k), M = N.map sqSubst) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivGauge (1 : Matrix (Fin 2) (Fin 2) k) g ↔
          ∃ h : Matrix (Fin 2) (Fin 2) (Polynomial k), g = h.map sqSubst) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivMap (-1 : Matrix (Fin 2) (Fin 2) k) M ↔
          ∃ N : Matrix (Fin 2) (Fin 2) (Polynomial k),
            M = N.map (fun p => Polynomial.X * sqSubst p)) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivGauge (-1 : Matrix (Fin 2) (Fin 2) k) g ↔
          ∃ h : Matrix (Fin 2) (Fin 2) (Polynomial k), g = h.map sqSubst) ∧
      (∀ M : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivMap (diagMix k) M ↔
          ∃ N : Matrix (Fin 2) (Fin 2) (Polynomial k),
            (∀ j, M 0 j = sqSubst (N 0 j)) ∧
            (∀ j, M 1 j = Polynomial.X * sqSubst (N 1 j))) ∧
      (∀ g : Matrix (Fin 2) (Fin 2) (Polynomial k),
        IsEquivGauge (diagMix k) g ↔
          ∃ h : Matrix (Fin 2) (Fin 2) (Polynomial k),
            g 0 0 = sqSubst (h 0 0) ∧
            g 1 1 = sqSubst (h 1 1) ∧
            g 0 1 = Polynomial.X * sqSubst (h 0 1) ∧
            g 1 0 = Polynomial.X * sqSubst (h 1 0))) ∧
    (∀ {k : Type*} [Field k], (2 : k) ≠ 0 →
      (∀ c M : Matrix (Fin 2) (Fin 2) (Polynomial k),
        invMatrix c * c = 1 → invMatrix M = c * M →
        evalZero c * evalZero c = 1 ∧
        evalZero c * evalZero M = evalZero M ∧
        (Function.Injective (fun b : Bool => if b then evalZero c else 1) ↔
          evalZero c ≠ 1) ∧
        (∀ g g' : Matrix (Fin 2) (Fin 2) (Polynomial k),
          g * g' = 1 → g' * g = 1 →
          evalZero (invMatrix g * c * g') = evalZero g * evalZero c * evalZero g' ∧
          (evalZero (invMatrix g * c * g') ≠ 1 ↔ evalZero c ≠ 1))) ∧
      diagMix k ≠ (1 : Matrix (Fin 2) (Fin 2) k) ∧
      (-1 : Matrix (Fin 2) (Fin 2) k) ≠ (1 : Matrix (Fin 2) (Fin 2) k)) := by
  sorry

end OMA.S_mo_507761
