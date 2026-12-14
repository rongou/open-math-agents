import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic

/-!
# Vector bundle connection over complex manifold vs. over underlying real manifold

Formalizes MathOverflow question 152833 on unitary connections on an Hermitian vector
bundle `(E, h)` of rank `r` over an Hermitian manifold `(X, g)` versus its underlying
Riemannian manifold `(X^R, g^R)`.

In a local unitary frame on a complex coordinate chart `U ⊂ C^n ≅ R^n × R^n`:
1. A unitary connection 1-form `A` is already a real `u(r)`-valued 1-form
   `A ∈ Ω^1(U^R, u(r))`, so `A^R = A` directly induces a unitary connection on `(E, h)`
   over `X^R`. Its `(1,0) + (0,1)` decomposition satisfies `A^{1,0} = -(A^{0,1})*`,
   establishing an exact bijection with `(0,1)`-forms `A^{0,1} ∈ Ω^{0,1}(U, gl(r, C))`.
2. For every `C^k` unitary connection `A`, the pointwise and `W^{k,q}` Sobolev norms
   satisfy exact universal comparability:
   `‖A^R‖_{W^{k,q}} = ‖A‖_{W^{k,q}} = √2 · ‖A^{0,1}‖_{W^{k,q}}`.
3. Curvature `F_A = dA + A ∧ A` is `u(r)`-valued, satisfies `F_A^{2,0} = -(F_A^{0,2})*`,
   so integrability (`F_A^{0,2} = 0`) forces `F_A` to be purely of type `(1,1)`, and
   both unitarity and integrability are preserved under `C^2` unitary gauge changes.
4. Taking the naive real part of a complexified form `A_re + i A_im ∈ Λ^1_C ⊗_R u(r)`
   collapses purely imaginary forms like `(dz^0 - d z̄^0) ⊗ M` to `0`, breaking norm
   comparability precisely because `A_re + i A_im` is `u(r)`-valued iff `A_im = 0`.
-/

namespace OMA.S_mo_152833

noncomputable section

/-- `r × r` complex matrices representing local endomorphisms of an Hermitian bundle of rank `r`. -/
abbrev Mat (r : ℕ) := Fin r → Fin r → ℂ

/-- Real coordinates `(x, y) ∈ ℝ^n × ℝ^n` on a complex chart of dimension `n`. -/
abbrev RealCoord (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- Local `gl(r, ℂ)`-valued real 1-form on a chart `U ⊂ X^ℝ`. -/
abbrev ConnForm (n r : ℕ) := RealCoord n → RealCoord n →L[ℝ] Mat r

/-- `r × r` complex identity matrix. -/
def matId (r : ℕ) : Mat r :=
  fun a b => if a = b then 1 else 0

/-- Complex matrix multiplication. -/
def matMul {r : ℕ} (A B : Mat r) : Mat r :=
  fun a b => ∑ c : Fin r, A a c * B c b

/-- Conjugate transpose `A*` of an `r × r` complex matrix. -/
def matConjTranspose {r : ℕ} (A : Mat r) : Mat r :=
  fun a b => starRingEnd ℂ (A b a)

/-- Skew-Hermitian condition `A* = -A` defining the unitary Lie algebra `u(r)`. -/
def IsSkewHermitian {r : ℕ} (A : Mat r) : Prop :=
  matConjTranspose A = -A

/-- Unitary matrix condition `U* U = I` and `U U* = I` defining `U(r)`. -/
def IsUnitary {r : ℕ} (U : Mat r) : Prop :=
  matMul (matConjTranspose U) U = matId r ∧ matMul U (matConjTranspose U) = matId r

/-- Squared Frobenius (Hilbert-Schmidt) norm `Tr(A* A) = ∑_{a,b} |A_{ab}|^2`. -/
def frobNormSq {r : ℕ} (A : Mat r) : ℝ :=
  ∑ a : Fin r, ∑ b : Fin r, Complex.normSq (A a b)

/-- Standard complex structure `J(v_x, v_y) = (-v_y, v_x)` on `T X^ℝ`. -/
def complexStruct (n : ℕ) : RealCoord n →L[ℝ] RealCoord n :=
  ContinuousLinearMap.prod
    (-ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- Orthonormal real coordinate basis vectors `∂_{x^j}` (`inl j`) and `∂_{y^j}` (`inr j`). -/
def stdBasisVec (n : ℕ) : Fin n ⊕ Fin n → RealCoord n
  | Sum.inl j => (fun i => if i = j then 1 else 0, 0)
  | Sum.inr j => (0, fun i => if i = j then 1 else 0)

/-- Left multiplication by `M` as a continuous `ℝ`-linear map on `Mat r`. -/
def matMulLeftCLM {r : ℕ} (M : Mat r) : Mat r →L[ℝ] Mat r :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.pi fun b =>
      ∑ c : Fin r,
        (M a c • (ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) b).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) c))

/-- Right multiplication by `M` as a continuous `ℝ`-linear map on `Mat r`. -/
def matMulRightCLM {r : ℕ} (M : Mat r) : Mat r →L[ℝ] Mat r :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.pi fun b =>
      ∑ c : Fin r,
        (M c b • (ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) c).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) a))

/-- A local 1-form `A` is a unitary connection 1-form iff `A(p)(v) ∈ u(r)` for all `p, v`. -/
def IsUnitaryConn {n r : ℕ} (A : ConnForm n r) : Prop :=
  ∀ p v, IsSkewHermitian (A p v)

/-- Canonical dictionary `A ↦ A^ℝ` viewing a unitary connection over `X` as one over `X^ℝ`. -/
def connToReal {n r : ℕ} (A : ConnForm n r) : ConnForm n r :=
  A

/-- `(1,0)`-projection of a `gl(r, ℂ)`-valued 1-form: `α^{1,0}(v) = (1/2)(α(v) - i α(Jv))`. -/
def form10 {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) : RealCoord n →L[ℝ] Mat r :=
  (1 / 2 : ℝ) • α -
    (1 / 2 : ℝ) • ((Complex.I • (ContinuousLinearMap.id ℂ (Mat r)).restrictScalars ℝ).comp
      (α.comp (complexStruct n)))

/-- `(0,1)`-projection of a `gl(r, ℂ)`-valued 1-form: `α^{0,1}(v) = (1/2)(α(v) + i α(Jv))`. -/
def form01 {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) : RealCoord n →L[ℝ] Mat r :=
  (1 / 2 : ℝ) • α +
    (1 / 2 : ℝ) • ((Complex.I • (ContinuousLinearMap.id ℂ (Mat r)).restrictScalars ℝ).comp
      (α.comp (complexStruct n)))

/-- Pointwise `(1,0)`-part `A^{1,0}` of a connection 1-form `A`. -/
def conn10 {n r : ℕ} (A : ConnForm n r) : ConnForm n r :=
  fun p => form10 (A p)

/-- Pointwise `(0,1)`-part `A^{0,1}` of a connection 1-form `A`. -/
def conn01 {n r : ℕ} (A : ConnForm n r) : ConnForm n r :=
  fun p => form01 (A p)

/-- Pointwise squared norm of a 1-form with respect to `g^ℝ` and the Frobenius metric. -/
def formNormSq {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) : ℝ :=
  ∑ e : Fin n ⊕ Fin n, frobNormSq (α (stdBasisVec n e))

/-- Pointwise squared norm of the `k`-th Fréchet derivative `∇^k A(p)`. -/
def derivNormSq {n r : ℕ} (k : ℕ) (A : ConnForm n r) (p : RealCoord n) : ℝ :=
  ∑ w : Fin k → Fin n ⊕ Fin n,
    formNormSq (iteratedFDeriv ℝ k A p (fun i => stdBasisVec n (w i)))

/-- Weighted `W^{k,q}` Sobolev norm to the `q`-th power on a finite sample grid `(pts, wts)`. -/
def sobolevPow {n r N : ℕ} (k q : ℕ) (pts : Fin N → RealCoord n) (wts : Fin N → ℝ)
    (A : ConnForm n r) : ℝ :=
  ∑ i : Fin N, wts i * ∑ m ∈ Finset.range (k + 1),
    (Real.sqrt (derivNormSq m A (pts i))) ^ q

/-- Unitary gauge transformation `φ · A = φ* A φ + φ* dφ`. -/
def gaugeAct {n r : ℕ} (φ : RealCoord n → Mat r) (A : ConnForm n r) : ConnForm n r :=
  fun p =>
    (matMulRightCLM (φ p)).comp ((matMulLeftCLM (matConjTranspose (φ p))).comp (A p)) +
    (matMulLeftCLM (matConjTranspose (φ p))).comp (fderiv ℝ φ p)

/-- Curvature 2-form `F_A(u, v) = (dA)(u)(v) - (dA)(v)(u) + [A(u), A(v)]`. -/
def curvature {n r : ℕ} (A : ConnForm n r) (p u v : RealCoord n) : Mat r :=
  fderiv ℝ A p u v - fderiv ℝ A p v u + matMul (A p u) (A p v) - matMul (A p v) (A p u)

/-- `(0,2)`-part of curvature: `F_A^{0,2}(u, v) = F_A(u^{0,1}, v^{0,1})`. -/
def curvature02 {n r : ℕ} (A : ConnForm n r) (p u v : RealCoord n) : Mat r :=
  (1 / 4 : ℝ) •
    (curvature A p u v - curvature A p (complexStruct n u) (complexStruct n v) +
      Complex.I • curvature A p (complexStruct n u) v +
      Complex.I • curvature A p u (complexStruct n v))

/-- `(2,0)`-part of curvature: `F_A^{2,0}(u, v) = F_A(u^{1,0}, v^{1,0})`. -/
def curvature20 {n r : ℕ} (A : ConnForm n r) (p u v : RealCoord n) : Mat r :=
  (1 / 4 : ℝ) •
    (curvature A p u v - curvature A p (complexStruct n u) (complexStruct n v) -
      Complex.I • curvature A p (complexStruct n u) v -
      Complex.I • curvature A p u (complexStruct n v))

/-- Integrability of a connection (`F_A^{0,2} = 0`, Koszul-Malgrange condition). -/
def IsIntegrableConn {n r : ℕ} (A : ConnForm n r) : Prop :=
  ∀ p u v, curvature02 A p u v = 0

/-- Evaluation of a complexified `Λ^1_ℂ ⊗_ℝ u(r)` form `A_re + i A_im` as a `gl(r, ℂ)`-valued 1-form. -/
def complexifiedFormEval {n r : ℕ} (A_re A_im : ConnForm n r) : ConnForm n r :=
  fun p =>
    A_re p + (Complex.I • (ContinuousLinearMap.id ℂ (Mat r)).restrictScalars ℝ).comp (A_im p)

/-- Main theorem answering MathOverflow 152833:
1. Canonical dictionary `A^ℝ = A` and exact Chern bijection `A ↔ A^{0,1}` with `A^{1,0} = -(A^{0,1})*`.
2. Exact pointwise and `W^{k,q}` Sobolev norm comparability with universal constants `1` and `√2`.
3. Curvature unitarity, `(1,1)`-purity under integrability `F_A^{0,2} = 0`, and `U(r)` gauge covariance.
4. Exact diagnosis of the naive real-part failure on `Λ^1_ℂ ⊗_ℝ u(r)`. -/
theorem main :
    (∀ (n r : ℕ) (A : ConnForm n r), IsUnitaryConn A →
      IsUnitaryConn (connToReal A) ∧
      (∀ p v, A p v = conn10 A p v + conn01 A p v) ∧
      (∀ p v, conn10 A p v = -matConjTranspose (conn01 A p v)) ∧
      (∀ p v, A p v = conn01 A p v - matConjTranspose (conn01 A p v))) ∧
    (∀ (n r : ℕ) (C : ConnForm n r),
      (∀ p v, C p (complexStruct n v) = -Complex.I • C p v) →
      ∃! A : ConnForm n r, IsUnitaryConn A ∧ conn01 A = C) ∧
    (∀ (n r k : ℕ) (A : ConnForm n r),
      IsUnitaryConn A → ContDiff ℝ k A →
      (∀ m ≤ k, ∀ p,
        derivNormSq m (connToReal A) p = derivNormSq m A p ∧
        derivNormSq m (conn01 A) p = (1 / 2 : ℝ) * derivNormSq m A p ∧
        derivNormSq m (conn10 A) p = (1 / 2 : ℝ) * derivNormSq m A p) ∧
      (∀ (N q : ℕ) (pts : Fin N → RealCoord n) (wts : Fin N → ℝ),
        sobolevPow k q pts wts (connToReal A) = sobolevPow k q pts wts A ∧
        sobolevPow k q pts wts A =
          (Real.sqrt 2) ^ q * sobolevPow k q pts wts (conn01 A))) ∧
    (∀ (n r : ℕ) (A : ConnForm n r),
      IsUnitaryConn A → Differentiable ℝ A →
      (∀ p u v, IsSkewHermitian (curvature A p u v)) ∧
      (∀ p u v, curvature20 A p u v = -matConjTranspose (curvature02 A p u v)) ∧
      (IsIntegrableConn A →
        ∀ p u v, curvature A p (complexStruct n u) (complexStruct n v) = curvature A p u v)) ∧
    (∀ (n r : ℕ) (φ : RealCoord n → Mat r) (A : ConnForm n r),
      (∀ p, IsUnitary (φ p)) → ContDiff ℝ 2 φ →
      IsUnitaryConn A → Differentiable ℝ A →
      IsUnitaryConn (gaugeAct φ A) ∧
      (∀ p v, conn01 (gaugeAct φ A) p v =
        matMul (matMul (matConjTranspose (φ p)) (conn01 A p v)) (φ p) +
        matMul (matConjTranspose (φ p)) (form01 (fderiv ℝ φ p) v)) ∧
      (∀ p u v, curvature (gaugeAct φ A) p u v =
        matMul (matMul (matConjTranspose (φ p)) (curvature A p u v)) (φ p)) ∧
      (IsIntegrableConn A → IsIntegrableConn (gaugeAct φ A))) ∧
    (∀ (n r : ℕ) (A_re A_im : ConnForm n r),
      IsUnitaryConn A_re → IsUnitaryConn A_im →
      (IsUnitaryConn (complexifiedFormEval A_re A_im) ↔ ∀ p v, A_im p v = 0)) ∧
    (∀ (n r : ℕ), 1 ≤ n → 1 ≤ r →
      ∃ A_re A_im : ConnForm n r,
        IsUnitaryConn A_re ∧ IsUnitaryConn A_im ∧
        (∀ p v, A_re p v = 0) ∧
        (∀ p, 0 < formNormSq (complexifiedFormEval A_re A_im p)) ∧
        ¬ IsUnitaryConn (complexifiedFormEval A_re A_im)) := by
  sorry

end

end OMA.S_mo_152833
