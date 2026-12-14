import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# ADHM Instanton Energy Density on S^4 (MO 486492)

Formalizes the algebraic computation of the pointwise Yang-Mills energy density
`|F_A|^2` for a general degree-`k` `SU(2)` ADHM instanton on `S^4` (in stereographic
quaternionic coordinates `q ∈ H ≅ R^4`).

In Atiyah's ADHM formulation, given a symmetric `k × k` quaternionic matrix `B` and
row vector `Λ` with `f = (Λ^* Λ + (B - q I_k)^* (B - q I_k))^{-1}` real symmetric,
`U = [Λ (B - q I_k)^{-1}]^*`, and `σ = (1 + U^* U)^{-1/2}`, the curvature 2-form is
`F_A = -2 σ^2 ∑_{a=1}^3 M_a η_a`, where
`M_a = ∑_{α, β} f_{αβ} \bar{u}_α e_a u_β ∈ Im(H) ≅ su(2)` for `e_a ∈ {i, j, k}`.

Using the universal quaternionic contraction identity `∑_{a=1}^3 e_a z e_a = z - 4 Re(z)`,
we eliminate quaternion non-commutativity completely and prove:
1. Each curvature component `M_a` is purely imaginary (`su(2)`-valued).
2. For every `k ≥ 1`, the core energy density satisfies
   `∑_{a=1}^3 |M_a|^2 = 4 tr((f G)^2) - (tr(f G))^2`,
   where `G_{αβ} = Re(\bar{u}_α u_β)` is the real symmetric `k × k` Gram matrix of `U`.
3. The energy density is invariant under the orthogonal gauge group `O(k)` acting by
   `(f, U) ↦ (O f O^T, O U)`.
4. For `k = 1`, the formula collapses to the BPST conformal density
   `3 λ^4 / (λ^2 + |q - b|^2)^4`, whose `S^4` rescaling is constant (`3`) at `b = 0, λ = 1`.
5. For `k = 2` with non-collinear `U = (1, i)` and `f = I_2`, the density is `4 ≠ 12 = 3 (tr(f G))^2`,
   showing explicitly why higher-charge densities depend genuinely on `tr((f G)^2)`.
-/

namespace OMA.S_mo_486492

open scoped BigOperators

/-- Quaternions over a commutative ring `R`, with coordinates `(re, imI, imJ, imK)`. -/
structure Quat (R : Type*) where
  re : R
  imI : R
  imJ : R
  imK : R

/-- Quaternion addition. -/
def qAdd {R : Type*} [Add R] (x y : Quat R) : Quat R :=
  ⟨x.re + y.re, x.imI + y.imI, x.imJ + y.imJ, x.imK + y.imK⟩

/-- Quaternion multiplication. -/
def qMul {R : Type*} [CommRing R] (x y : Quat R) : Quat R :=
  ⟨x.re * y.re - x.imI * y.imI - x.imJ * y.imJ - x.imK * y.imK,
   x.re * y.imI + x.imI * y.re + x.imJ * y.imK - x.imK * y.imJ,
   x.re * y.imJ - x.imI * y.imK + x.imJ * y.re + x.imK * y.imI,
   x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re⟩

/-- Quaternion conjugation. -/
def qConj {R : Type*} [Neg R] (x : Quat R) : Quat R :=
  ⟨x.re, -x.imI, -x.imJ, -x.imK⟩

/-- Scalar multiplication of a quaternion by an element of `R`. -/
def qScale {R : Type*} [Mul R] (s : R) (x : Quat R) : Quat R :=
  ⟨s * x.re, s * x.imI, s * x.imJ, s * x.imK⟩

/-- Squared Euclidean norm `re^2 + imI^2 + imJ^2 + imK^2` of a quaternion. -/
def qNormSq {R : Type*} [CommRing R] (x : Quat R) : R :=
  x.re * x.re + x.imI * x.imI + x.imJ * x.imJ + x.imK * x.imK

/-- Imaginary unit `i ∈ Im(H)`. -/
def qI {R : Type*} [Zero R] [One R] : Quat R := ⟨0, 1, 0, 0⟩

/-- Imaginary unit `j ∈ Im(H)`. -/
def qJ {R : Type*} [Zero R] [One R] : Quat R := ⟨0, 0, 1, 0⟩

/-- Imaginary unit `k ∈ Im(H)`. -/
def qK {R : Type*} [Zero R] [One R] : Quat R := ⟨0, 0, 0, 1⟩

/-- Sum of a finite family of quaternions indexed by `Fin k`. -/
def qSum {R : Type*} [AddCommMonoid R] {k : ℕ} (v : Fin k → Quat R) : Quat R :=
  ⟨∑ α : Fin k, (v α).re,
   ∑ α : Fin k, (v α).imI,
   ∑ α : Fin k, (v α).imJ,
   ∑ α : Fin k, (v α).imK⟩

/-- ADHM curvature component `M_e = ∑_{α, β} f_{αβ} \bar{u}_α e u_β` along a basis
imaginary quaternion `e ∈ Im(H)`. -/
def adhmCurvComp {R : Type*} [CommRing R] (k : ℕ)
    (f : Fin k → Fin k → R) (U : Fin k → Quat R) (e : Quat R) : Quat R :=
  qSum fun α : Fin k => qSum fun β : Fin k =>
    qScale (f α β) (qMul (qMul (qConj (U α)) e) (U β))

/-- Core pointwise Yang-Mills energy density `∑_{a=1}^3 |M_{e_a}|^2` of an ADHM instanton
(so `|F_A|^2 = C · σ^4 · adhmEnergyCore k f U`). -/
def adhmEnergyCore {R : Type*} [CommRing R] (k : ℕ)
    (f : Fin k → Fin k → R) (U : Fin k → Quat R) : R :=
  qNormSq (adhmCurvComp k f U qI) +
  qNormSq (adhmCurvComp k f U qJ) +
  qNormSq (adhmCurvComp k f U qK)

/-- Real symmetric `k × k` Gram matrix `G_{αβ} = Re(\bar{u}_α u_β)` of `U : Fin k → H_R`. -/
def gramMatrix {R : Type*} [CommRing R] (k : ℕ) (U : Fin k → Quat R) :
    Fin k → Fin k → R :=
  fun α β => (qMul (qConj (U α)) (U β)).re

/-- Matrix multiplication for `k × k` matrices over `R`. -/
def matMul {R : Type*} [CommRing R] (k : ℕ) (A B : Fin k → Fin k → R) :
    Fin k → Fin k → R :=
  fun α β => ∑ γ : Fin k, A α γ * B γ β

/-- Trace of a `k × k` matrix over `R`. -/
def matTrace {R : Type*} [CommRing R] (k : ℕ) (A : Fin k → Fin k → R) : R :=
  ∑ α : Fin k, A α α

/-- Transpose of a `k × k` matrix over `R`. -/
def matTransp {R : Type*} (k : ℕ) (A : Fin k → Fin k → R) : Fin k → Fin k → R :=
  fun α β => A β α

/-- Linear action of a real `k × k` matrix `O` on a quaternion vector `U : Fin k → H_R`. -/
def quatVecAct {R : Type*} [CommRing R] (k : ℕ)
    (O : Fin k → Fin k → R) (U : Fin k → Quat R) : Fin k → Quat R :=
  fun α => qSum fun β : Fin k => qScale (O α β) (U β)

/-- Main theorem answering MO 486492 on the energy density of a general degree-`k`
ADHM instanton on `S^4`. -/
theorem main :
    -- (1) Purely imaginary (su(2)-valued) curvature components for symmetric `f`
    (∀ (R : Type) [CommRing R] (k : ℕ) (f : Fin k → Fin k → R) (U : Fin k → Quat R)
      (e : Quat R), (∀ α β, f α β = f β α) → e.re = 0 →
      (adhmCurvComp k f U e).re = 0) ∧
    -- (2) Exact general-k ADHM energy density formula in terms of real matrix traces
    (∀ (R : Type) [CommRing R] (k : ℕ) (f : Fin k → Fin k → R) (U : Fin k → Quat R),
      (∀ α β, f α β = f β α) →
      adhmEnergyCore k f U =
        4 * matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) -
        (matTrace k (matMul k f (gramMatrix k U))) ^ 2) ∧
    -- (3) Orthogonal O(k) gauge invariance of the energy density
    (∀ (R : Type) [CommRing R] (k : ℕ) (f O : Fin k → Fin k → R) (U : Fin k → Quat R),
      (∀ α β, f α β = f β α) →
      (∀ α β, matMul k (matTransp k O) O α β = if α = β then 1 else 0) →
      adhmEnergyCore k (matMul k (matMul k O f) (matTransp k O)) (quatVecAct k O U) =
        adhmEnergyCore k f U) ∧
    -- (4) Exact k = 1 BPST conformal density formula and S^4 constancy at b = 0, λ = 1
    (∀ (K : Type) [Field K] (b q : Quat K) (lam : K),
      let rSq := qNormSq (qAdd q (qScale (-1) b))
      rSq ≠ 0 → lam * lam + rSq ≠ 0 →
      let u : Quat K := qScale (lam * rSq⁻¹) (qAdd b (qScale (-1) q))
      let U : Fin 1 → Quat K := fun _ => u
      let f : Fin 1 → Fin 1 → K := fun _ _ => (lam * lam + rSq)⁻¹
      let sigSq : K := (1 + qNormSq u)⁻¹
      sigSq * sigSq * adhmEnergyCore 1 f U =
        3 * lam ^ 4 / (lam * lam + rSq) ^ 4) ∧
    -- (5) Sharp k = 2 non-collinear obstruction: density is not a scalar function of tr(f G)
    (let U2 : Fin 2 → Quat ℤ := fun α => if α.1 = 0 then ⟨1, 0, 0, 0⟩ else qI
     let f2 : Fin 2 → Fin 2 → ℤ := fun α β => if α = β then 1 else 0
     adhmEnergyCore 2 f2 U2 = 4 ∧
     3 * (matTrace 2 (matMul 2 f2 (gramMatrix 2 U2))) ^ 2 = 12) := by
  sorry

end OMA.S_mo_486492
