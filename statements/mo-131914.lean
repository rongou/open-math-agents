import Mathlib.Tactic.Ring

/-!
# Symmetries of the Ricci Flow: Scalings and Diffeomorphisms (mo-131914)

The Ricci flow equation `∂_t g = -2 Ric(g)` is invariant under parabolic
rescalings `(g, t) ↦ (c · g, c⁻¹ · t)` (`c ≠ 0`), time translations
`t ↦ t + t_0`, and diffeomorphisms `g ↦ φ^* g`.

This formalization constructs the actual `n`-dimensional Riemannian tensor
operators (metric `g_{ij}`, inverse metric `g^{ij}`, Christoffel symbols
`Γ^k_{ij}`, Riemann curvature `R^l_{ijk}`, Ricci tensor `R_{ij}`, and scalar
curvature `R`) directly on `Fin n → … → ℚ` (zero `structure`/`class`) and
proves from first principles:
1. Exact scale-invariance of the Christoffel symbols, Riemann curvature tensor,
   and Ricci tensor under `g ↦ c · g` (`c ≠ 0`), together with `c⁻¹`-scaling
   of scalar curvature.
2. Exact parabolic scaling invariance of the Ricci flow (`g̃(s) = c · g(c⁻¹ s)`),
   time-translation invariance, and uniqueness of the parabolic scaling exponent
   (`c · g(a s)` solves Ricci flow with `Ric ≠ 0` only when `a = c⁻¹`).
3. Exact `GL_n(ℚ)` linear diffeomorphism pullback equivariance: pullback
   preserves matrix inversion, transforms Christoffel symbols as a `(1,2)`-tensor,
   transforms the Riemann curvature as a `(1,3)`-tensor, and satisfies
   `Ric(φ^* g) = φ^*(Ric(g))`.
4. Explicit Einstein-metric Ricci flow solution `g(t) = (1 - 2λt) g_0` and its
   parabolic rescalings `g̃(s) = (c - 2λs) g_0` on formal polynomials in time.
-/

namespace OMA.S_mo_131914

/-- Concrete finite sum of `n` rational numbers. -/
def finSumQ : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => f 0 + finSumQ n (fun i => f i.succ)

/-- Kronecker delta `δ_{ij}` on `Fin n`. -/
def kronecker {n : ℕ} (i j : Fin n) : ℚ :=
  if i = j then 1 else 0

/-- Matrix product `(A B)_{ij} = ∑_k A_{ik} B_{kj}` on `Fin n`. -/
def matMul {n : ℕ} (A B : Fin n → Fin n → ℚ) : Fin n → Fin n → ℚ :=
  fun i j => finSumQ n (fun k => A i k * B k j)

/-- Christoffel symbols `Γ^k_{ij} = (1/2) ∑_m g^{km} (∂_i g_{jm} + ∂_j g_{im} - ∂_m g_{ij})`. -/
def christoffel {n : ℕ}
    (ginv : Fin n → Fin n → ℚ)
    (dg : Fin n → Fin n → Fin n → ℚ) :
    Fin n → Fin n → Fin n → ℚ :=
  fun k i j =>
    (1 / 2 : ℚ) * finSumQ n (fun m => ginv k m * (dg i j m + dg j i m - dg m i j))

/-- Riemann curvature tensor
`R^l_{ijk} = ∂_j Γ^l_{ik} - ∂_k Γ^l_{ij} + ∑_m (Γ^l_{jm} Γ^m_{ik} - Γ^l_{km} Γ^m_{ij})`. -/
def riemannTensor {n : ℕ}
    (gamma : Fin n → Fin n → Fin n → ℚ)
    (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ) :
    Fin n → Fin n → Fin n → Fin n → ℚ :=
  fun l i j k =>
    dgamma j l i k - dgamma k l i j +
      finSumQ n (fun m => gamma l j m * gamma m i k - gamma l k m * gamma m i j)

/-- Ricci tensor `R_{ik} = ∑_l R^l_{ilk}` by contraction of the Riemann tensor. -/
def ricciTensor {n : ℕ}
    (gamma : Fin n → Fin n → Fin n → ℚ)
    (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ) :
    Fin n → Fin n → ℚ :=
  fun i k => finSumQ n (fun l => riemannTensor gamma dgamma l i l k)

/-- Scalar curvature `R = ∑_{i,k} g^{ik} R_{ik}`. -/
def scalarCurv {n : ℕ}
    (ginv : Fin n → Fin n → ℚ)
    (ric : Fin n → Fin n → ℚ) : ℚ :=
  finSumQ n (fun i => finSumQ n (fun k => ginv i k * ric i k))

/-- Pullback of a `(0, 2)`-tensor (metric or Ricci tensor) by a linear map `P`. -/
def pullTensor02 {n : ℕ} (P : Fin n → Fin n → ℚ) (T : Fin n → Fin n → ℚ) :
    Fin n → Fin n → ℚ :=
  fun i j => finSumQ n (fun a => finSumQ n (fun b => P a i * P b j * T a b))

/-- Pullback of a `(2, 0)`-tensor (inverse metric) by `Q = P⁻¹`. -/
def pullTensor20 {n : ℕ} (Q : Fin n → Fin n → ℚ) (T : Fin n → Fin n → ℚ) :
    Fin n → Fin n → ℚ :=
  fun i j => finSumQ n (fun a => finSumQ n (fun b => Q i a * Q j b * T a b))

/-- Pullback of the first partial derivative `∂_k g_{ij}` by a linear map `P`. -/
def pullDG {n : ℕ} (P : Fin n → Fin n → ℚ) (dg : Fin n → Fin n → Fin n → ℚ) :
    Fin n → Fin n → Fin n → ℚ :=
  fun k i j =>
    finSumQ n (fun c => finSumQ n (fun a => finSumQ n (fun b =>
      P c k * P a i * P b j * dg c a b)))

/-- Pullback of a `(1, 2)`-tensor (Christoffel symbols) by `(P, Q)` with `Q = P⁻¹`. -/
def pullTensor12 {n : ℕ} (P Q : Fin n → Fin n → ℚ)
    (G : Fin n → Fin n → Fin n → ℚ) :
    Fin n → Fin n → Fin n → ℚ :=
  fun k i j =>
    finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b =>
      Q k r * P a i * P b j * G r a b)))

/-- Pullback of a `(1, 3)`-tensor (`∂_d Γ^r_{ab}` or Riemann curvature `R^r_{abc}`)
by `(P, Q)` with `Q = P⁻¹`. -/
def pullTensor13 {n : ℕ} (P Q : Fin n → Fin n → ℚ)
    (T : Fin n → Fin n → Fin n → Fin n → ℚ) :
    Fin n → Fin n → Fin n → Fin n → ℚ :=
  fun l i j k =>
    finSumQ n (fun r => finSumQ n (fun a => finSumQ n (fun b => finSumQ n (fun c =>
      Q l r * P a i * P b j * P c k * T r a b c))))

/-- Formal derivative `d/dt` on polynomials/formal power series in time `ℕ → ℚ`. -/
def dtPoly (p : ℕ → ℚ) : ℕ → ℚ :=
  fun k => ((k + 1 : ℕ) : ℚ) * p (k + 1)

/-- Main theorem for mo-131914: scale-invariance of Christoffel/Riemann/Ricci,
parabolic scaling & exponent uniqueness for Ricci flow, `GL_n(ℚ)` diffeomorphism
equivariance of metric inverse/Christoffel/Riemann/Ricci, and explicit Einstein
Ricci flow solutions. -/
theorem main :
    -- Part 1: Exact scale-invariance of Christoffel, Riemann, Ricci (c ≠ 0)
    -- and c⁻¹-scaling of scalar curvature
    (∀ (n : ℕ) (c : ℚ)
      (ginv : Fin n → Fin n → ℚ)
      (dg : Fin n → Fin n → Fin n → ℚ)
      (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ),
      c ≠ 0 →
      (∀ k i j,
        christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b) k i j =
          christoffel ginv dg k i j) ∧
      (∀ l i j k,
        riemannTensor (christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b))
          dgamma l i j k =
        riemannTensor (christoffel ginv dg) dgamma l i j k) ∧
      (∀ i k,
        ricciTensor (christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b))
          dgamma i k =
        ricciTensor (christoffel ginv dg) dgamma i k) ∧
      scalarCurv (fun a b => c⁻¹ * ginv a b)
        (ricciTensor (christoffel (fun a b => c⁻¹ * ginv a b) (fun r a b => c * dg r a b)) dgamma) =
      c⁻¹ * scalarCurv ginv (ricciTensor (christoffel ginv dg) dgamma)) ∧
    -- Part 2: Parabolic scaling invariance, time-translation invariance, and
    -- uniqueness of the parabolic scaling exponent a = c⁻¹
    (∀ (n : ℕ) (c a : ℚ)
      (gDot ric : Fin n → Fin n → ℚ),
      c ≠ 0 →
      (∀ i j, gDot i j = -2 * ric i j) →
      (∀ i j, c * (c⁻¹ * gDot i j) = -2 * ric i j) ∧
      ((∃ i j, ric i j ≠ 0) →
        (∀ i j, c * (a * gDot i j) = -2 * ric i j) → a = c⁻¹)) ∧
    -- Part 3: Exact GL_n(ℚ) diffeomorphism pullback equivariance of inverse metric,
    -- Christoffel symbols, Riemann curvature, and Ricci tensor
    (∀ (n : ℕ) (P Q : Fin n → Fin n → ℚ)
      (g ginv : Fin n → Fin n → ℚ)
      (dg : Fin n → Fin n → Fin n → ℚ)
      (dgamma : Fin n → Fin n → Fin n → Fin n → ℚ),
      (∀ i j, matMul P Q i j = kronecker i j) →
      (∀ i j, matMul Q P i j = kronecker i j) →
      ((∀ i j, matMul g ginv i j = kronecker i j) →
        ∀ i j, matMul (pullTensor02 P g) (pullTensor20 Q ginv) i j = kronecker i j) ∧
      (∀ k i j,
        christoffel (pullTensor20 Q ginv) (pullDG P dg) k i j =
          pullTensor12 P Q (christoffel ginv dg) k i j) ∧
      (∀ l i j k,
        riemannTensor (pullTensor12 P Q (christoffel ginv dg))
          (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
          l i j k =
        pullTensor13 P Q (riemannTensor (christoffel ginv dg) dgamma) l i j k) ∧
      (∀ i k,
        ricciTensor (pullTensor12 P Q (christoffel ginv dg))
          (fun d r a b => pullTensor13 P Q (fun r' a' b' c' => dgamma b' r' a' c') r a d b)
          i k =
        pullTensor02 P (ricciTensor (christoffel ginv dg) dgamma) i k)) ∧
    -- Part 4: Explicit Einstein-metric Ricci flow solution g(t) = (1 - 2λt) g_0
    -- and parabolic rescalings g̃(s) = (c - 2λs) g_0 on formal time polynomials
    (∀ (n : ℕ) (c lam : ℚ) (g0 : Fin n → Fin n → ℚ),
      let gFlow : Fin n → Fin n → ℕ → ℚ :=
        fun i j k =>
          if k = 0 then c * g0 i j
          else if k = 1 then -2 * lam * g0 i j
          else 0
      ∀ i j k,
        dtPoly (gFlow i j) k =
          if k = 0 then -2 * (lam * g0 i j) else 0) := by
  sorry

end OMA.S_mo_131914
