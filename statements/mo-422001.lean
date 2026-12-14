import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp

/-!
# MathOverflow 422001: Fenchel–Nielsen Coordinates vs. Fock–Goncharov Coordinates

We formalize the explicit `SL(2, K)` matrix interpolation between Fock–Goncharov–Thurston
shear coordinates on ideal triangulations and Fenchel–Nielsen length–twist coordinates on
pants decompositions:
1. Fock–Goncharov–Thurston edge-crossing and triangle-turn matrices, together with exact
   `PSL(2, K)`-monodromy invariance under diagonal flips (cluster `X`-mutation).
2. Spiralling ideal triangulations around a closed geodesic cuff, giving an upper-triangular
   hyperbolic monodromy whose trace is `Λ + Λ⁻¹` for the product `Λ` of edge parameters.
3. Hybrid Fock–Goncharov / Fenchel–Nielsen gluing along a pinched cuff, including the exact
   classification of the hyperbolic centralizer as the 1-parameter Fenchel–Nielsen twist group.
4. The explicit `SL(2, K)` dictionary between Fock–Goncharov shear coordinates and
   Fenchel–Nielsen coordinates on the one-punctured torus `S_{1,1}`, together with the exact
   Fricke–Markov trace identity and boundary commutator trace.
-/

namespace OMA.S_mo_422001

/-- Concrete `2 × 2` matrix with entries `a, b` on the first row and `c, d` on the second. -/
def mat2 {K : Type*} (a b c d : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Determinant of a `2 × 2` matrix. -/
def det2 {K : Type*} [Ring K] (M : Matrix (Fin 2) (Fin 2) K) : K :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Trace of a `2 × 2` matrix. -/
def tr2 {K : Type*} [Add K] (M : Matrix (Fin 2) (Fin 2) K) : K :=
  M 0 0 + M 1 1

/-- Adjugate (and `SL₂`-inverse) of a `2 × 2` matrix. -/
def inv2 {K : Type*} [Ring K] (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  mat2 (M 1 1) (-M 0 1) (-M 1 0) (M 0 0)

/-- Fock–Goncharov–Thurston edge-crossing matrix `X(t)` for shear parameter `x = t²`. -/
def fgEdge {K : Type*} [Field K] (t : K) : Matrix (Fin 2) (Fin 2) K :=
  mat2 0 t (-t⁻¹) 0

/-- Right-turn triangle corner matrix `R ∈ SL(2, K)`. -/
def fgRight {K : Type*} [Ring K] : Matrix (Fin 2) (Fin 2) K :=
  mat2 1 1 (-1) 0

/-- Left-turn triangle corner matrix `L ∈ SL(2, K)`. -/
def fgLeft {K : Type*} [Ring K] : Matrix (Fin 2) (Fin 2) K :=
  mat2 0 (-1) 1 1

/-- Diagonal hyperbolic / twist matrix `D(z) = diag(z, z⁻¹) ∈ SL(2, K)`. -/
def fgDiag {K : Type*} [Field K] (z : K) : Matrix (Fin 2) (Fin 2) K :=
  mat2 z 0 0 z⁻¹

/-- Left-turn edge-crossing step `M_L(t) = X(t) L`. -/
def fgStepLeft {K : Type*} [Field K] (t : K) : Matrix (Fin 2) (Fin 2) K :=
  fgEdge t * fgLeft

/-- Right-turn edge-crossing step `M_R(t) = -X(t) R`. -/
def fgStepRight {K : Type*} [Field K] (t : K) : Matrix (Fin 2) (Fin 2) K :=
  -(fgEdge t * fgRight)

/-- Monodromy around a cuff traversed by a spiralling ideal triangulation with edge parameters `ts`. -/
def cuffMonodromy {K : Type*} [Field K] : List K → Matrix (Fin 2) (Fin 2) K
  | [] => 1
  | t :: ts => fgStepLeft t * cuffMonodromy ts

/-- Unipotent diagonalizer `U(Λ, u) ∈ SL(2, K)` conjugating `mat2 Λ u 0 Λ⁻¹` to `fgDiag Λ`. -/
def cuffDiag {K : Type*} [Field K] (Λ u : K) : Matrix (Fin 2) (Fin 2) K :=
  mat2 1 (-(u / (Λ - Λ⁻¹))) 0 1

/-- Hybrid Fock–Goncharov / Fenchel–Nielsen gluing matrix along a matched cuff with twist `s`. -/
def cuffGlue {K : Type*} [Field K] (Λ u₁ u₂ s : K) : Matrix (Fin 2) (Fin 2) K :=
  cuffDiag Λ u₁ * fgDiag s * inv2 (cuffDiag Λ u₂)

/-- First Fock–Goncharov holonomy generator `A_FG = -R X(a) L X(b)` on the one-punctured torus. -/
def fgTorusA {K : Type*} [Field K] (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  -(fgRight * fgEdge a * fgLeft * fgEdge b)

/-- Second Fock–Goncharov holonomy generator `B_FG = -L X(c) R X(b)` on the one-punctured torus. -/
def fgTorusB {K : Type*} [Field K] (b c : K) : Matrix (Fin 2) (Fin 2) K :=
  -(fgLeft * fgEdge c * fgRight * fgEdge b)

/-- Second Fenchel–Nielsen holonomy generator `B_FN` on the one-punctured torus with cuff length
parameter `Λ`, boundary parameter `Lb`, twist parameter `s`, and `κ² = (Λ - Λ⁻¹)² + (Lb + Lb⁻¹)²`. -/
def fnTorusB {K : Type*} [Field K] (Λ Lb κ s : K) : Matrix (Fin 2) (Fin 2) K :=
  mat2 (κ * s / (Λ - Λ⁻¹)) ((Lb + Lb⁻¹) / (Λ - Λ⁻¹))
    ((Lb + Lb⁻¹) / (Λ - Λ⁻¹)) (κ / (s * (Λ - Λ⁻¹)))

theorem main :
    (∀ {K : Type*} [Field K] (t u a z : K), t ≠ 0 → u ≠ 0 → a ≠ 0 → z ≠ 0 →
      u ^ 2 = 1 + t ^ 2 →
      det2 (fgEdge t) = 1 ∧
      fgEdge t * fgEdge t = -1 ∧
      det2 (fgRight : Matrix (Fin 2) (Fin 2) K) = 1 ∧
      det2 (fgLeft : Matrix (Fin 2) (Fin 2) K) = 1 ∧
      (fgLeft : Matrix (Fin 2) (Fin 2) K) * fgRight = 1 ∧
      (fgRight : Matrix (Fin 2) (Fin 2) K) * fgLeft = 1 ∧
      (fgRight : Matrix (Fin 2) (Fin 2) K) * fgRight * fgRight = -1 ∧
      (fgLeft : Matrix (Fin 2) (Fin 2) K) * fgLeft * fgLeft = -1 ∧
      fgStepLeft t = mat2 t t 0 t⁻¹ ∧
      fgStepRight t = mat2 t 0 t⁻¹ t⁻¹ ∧
      fgDiag u⁻¹ * fgRight * fgEdge t⁻¹ * fgRight * fgDiag (t / u) = -fgRight ∧
      fgDiag (u / t) * fgLeft * fgEdge t⁻¹ * fgLeft * fgDiag u = fgLeft ∧
      fgEdge (a * z) = fgDiag z * fgEdge a ∧
      fgEdge (a * z) = fgEdge a * fgDiag z⁻¹) ∧
    (∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ts : List K),
      ts ≠ [] → (∀ t ∈ ts, 0 < t) →
      let M := cuffMonodromy ts
      let Λ := ts.prod
      det2 M = 1 ∧
      M 0 0 = Λ ∧
      M 1 1 = Λ⁻¹ ∧
      M 1 0 = 0 ∧
      0 < M 0 1 ∧
      tr2 M = Λ + Λ⁻¹ ∧
      (Λ ≠ 1 → 2 < tr2 M)) ∧
    (∀ {K : Type*} [Field K] (Λ : K), Λ ≠ 0 → Λ ^ 2 ≠ 1 →
      (∀ C : Matrix (Fin 2) (Fin 2) K,
        (det2 C = 1 ∧ C * fgDiag Λ = fgDiag Λ * C) ↔
        ∃ s : K, s ≠ 0 ∧ C = fgDiag s) ∧
      (∀ u₁ u₂ s s₁ s₂ : K, s ≠ 0 → s₁ ≠ 0 → s₂ ≠ 0 →
        let M₁ := mat2 Λ u₁ 0 Λ⁻¹
        let M₂ := mat2 Λ u₂ 0 Λ⁻¹
        let U₁ := cuffDiag Λ u₁
        let G := cuffGlue Λ u₁ u₂ s
        det2 U₁ = 1 ∧
        inv2 U₁ * M₁ * U₁ = fgDiag Λ ∧
        det2 G = 1 ∧
        inv2 G * M₁ * G = M₂ ∧
        cuffGlue Λ u₁ u₂ (s₁ * s₂) =
          (U₁ * fgDiag s₁ * inv2 U₁) * cuffGlue Λ u₁ u₂ s₂)) ∧
    (∀ {K : Type*} [Field K] (a b c : K), a ≠ 0 → b ≠ 0 → c ≠ 0 →
      let A := fgTorusA a b
      let B := fgTorusB b c
      let C := A * inv2 B
      let Kcomm := A * B * inv2 A * inv2 B
      det2 A = 1 ∧
      det2 B = 1 ∧
      tr2 A = a * b + a * b⁻¹ + a⁻¹ * b⁻¹ ∧
      tr2 B = b * c + b * c⁻¹ + b⁻¹ * c⁻¹ ∧
      tr2 C = a * c + c * a⁻¹ + c⁻¹ * a⁻¹ ∧
      tr2 Kcomm = -((a * b * c) ^ 2 + ((a * b * c) ^ 2)⁻¹) ∧
      tr2 A ^ 2 + tr2 B ^ 2 + tr2 C ^ 2 - tr2 A * tr2 B * tr2 C = 2 + tr2 Kcomm ∧
      (∀ Λ Lb κ s : K, Λ ≠ 0 → Λ ^ 2 ≠ 1 → Lb ≠ 0 → s ≠ 0 →
        κ ^ 2 = (Λ - Λ⁻¹) ^ 2 + (Lb + Lb⁻¹) ^ 2 →
        let Afn := fgDiag Λ
        let Bfn := fnTorusB Λ Lb κ s
        let Kfn := Afn * Bfn * inv2 Afn * inv2 Bfn
        det2 Afn = 1 ∧
        det2 Bfn = 1 ∧
        tr2 Afn = Λ + Λ⁻¹ ∧
        tr2 Bfn = κ / (Λ - Λ⁻¹) * (s + s⁻¹) ∧
        tr2 Kfn = -(Lb ^ 2 + (Lb ^ 2)⁻¹) ∧
        (Lb = a * b * c →
          Λ + Λ⁻¹ = a * b + a * b⁻¹ + a⁻¹ * b⁻¹ →
          κ / (Λ - Λ⁻¹) * (s + s⁻¹) = b * c + b * c⁻¹ + b⁻¹ * c⁻¹ →
          tr2 Afn = tr2 A ∧ tr2 Bfn = tr2 B ∧ tr2 Kfn = tr2 Kcomm))) := by
  sorry

end OMA.S_mo_422001
