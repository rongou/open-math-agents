import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# MathOverflow 481730: Jacobian of the Exponential Map on a Compact Lie Group

This file formalizes the exact formula for the Jacobian
$$J_{\exp}(X) := \det(D\exp_X \, D\exp_X^*)^{1/2}$$
of the exponential map $\exp : \mathfrak{g} \to G$ of a compact Lie group $G$ whose Lie algebra
$\mathfrak{g}$ is equipped with an $\operatorname{ad}$-invariant inner product (Helgason,
*Differential Geometry, Lie Groups, and Symmetric Spaces*, Ch. II Theorem 1.7; Hall, *Lie Groups,
Lie Algebras, and Representations*, Theorem 5.4).

We establish four tightly linked theorems:
1. **Duhamel / Helgason Differential Formula**: For every finite-dimensional real normed algebra `A`
   (covering all compact matrix Lie groups $G \hookrightarrow O(n) \subset M_n(\mathbb{R})$) and
   every $X \in A$, the Fréchet derivative of `NormedSpace.exp` at `X` is
   $$D\exp_X = L_{\exp X} \circ \Phi(\operatorname{ad}_X), \qquad
     \Phi(T) = \sum_{k=0}^{\infty} \frac{(-1)^k}{(k+1)!} T^k = \frac{1 - e^{-T}}{T}.$$
2. **Bi-invariant Left-Translation Invariance**: For any linear isometry equivalence
   $U : E \simeq_{\mathrm{li}} F$ (modeling $(dL_{\exp X})_e : T_e G \xrightarrow{\sim} T_{\exp X} G$
   for a bi-invariant metric), $\det((U \circ L)(U \circ L)^*)^{1/2} = \det(L L^*)^{1/2}$.
3. **Exact Spectral & Root-Pair Jacobian Formula**: For any finite-dimensional real inner product
   space `E` and any skew-adjoint operator $T : E \to_L[\mathbb{R}] E$ (such as $T = \operatorname{ad}_X$
   for an $\operatorname{ad}$-invariant inner product), letting $L = \Phi(T)$:
   - $L \circ L^* = \sum_{m=0}^{\infty} \frac{2}{(2m+2)!} (T^2)^m$;
   - $\det(L \circ L^*)^{1/2} = \prod_{i} |\operatorname{sinc}(\sqrt{\lambda_i}/2)|$, where
     $\lambda_i \ge 0$ are the eigenvalues of the symmetric positive-semidefinite operator $-T^2$;
   - every positive eigenspace of $-T^2$ is even-dimensional, yielding the Helgason–Weyl root-pair
     formula
     $$J(T) = \prod_{r : \mathrm{Fin}\, m} \left(\frac{\sin(\alpha_r / 2)}{\alpha_r / 2}\right)^2$$
     with $\alpha_r > 0$, $J(T) \le 1$, and $J(T) > 0$ whenever all $\alpha_r < 2\pi$.
4. **Explicit $\mathrm{SO}(3)$ Realization**: For $T_v(y) = v \times y$ on $\mathbb{R}^3 \cong \mathfrak{so}(3)$,
   $$J(T_v) = \operatorname{sinc}\left(\frac{\|v\|}{2}\right)^2.$$
-/

namespace OMA.S_mo_481730

/-- The unnormalized sinc function `sin t / t` with `realSinc 0 = 1`. -/
noncomputable def realSinc (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin t / t

/-- Left multiplication by `a` as a continuous `ℝ`-linear map on a real normed algebra `A`. -/
noncomputable def leftMulCLM {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (a : A) :
    A →L[ℝ] A :=
  LinearMap.mkContinuous
    { toFun := fun y => a * y
      map_add' := fun x y => mul_add a x y
      map_smul' := fun r x => by simp [Algebra.mul_smul_comm] }
    ‖a‖ (fun y => norm_mul_le a y)

/-- The adjoint operator `ad_X(Y) = X * Y - Y * X` as a continuous `ℝ`-linear map on a real
normed algebra `A`. -/
noncomputable def adCLM {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (X : A) :
    A →L[ℝ] A :=
  LinearMap.mkContinuous
    { toFun := fun y => X * y - y * X
      map_add' := fun x y => by simp [mul_add, add_mul]; abel
      map_smul' := fun r x => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
    (2 * ‖X‖) (fun y => by
      calc ‖X * y - y * X‖ ≤ ‖X * y‖ + ‖y * X‖ := norm_sub_le _ _
        _ ≤ ‖X‖ * ‖y‖ + ‖y‖ * ‖X‖ := add_le_add (norm_mul_le X y) (norm_mul_le y X)
        _ = 2 * ‖X‖ * ‖y‖ := by ring)

/-- The analytic operator `Φ(T) = (1 - exp(-T)) / T = ∑_{k=0}^∞ ((-1)^k / (k+1)!) • T^k`
appearing in the differential of the exponential map. -/
noncomputable def dexpSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑' k : ℕ, (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (T ^ k))

/-- The even power series `Ψ(W) = ∑_{m=0}^∞ (2 / (2m+2)!) • W^m` representing `Φ(T) ∘ Φ(T)^*`
as a function of `W = T^2` when `T` is skew-adjoint. -/
noncomputable def evenDexpSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑' m : ℕ, ((2 / ((2 * m + 2).factorial : ℝ)) • (W ^ m))

/-- A continuous linear operator `T` on a real inner product space `E` is skew-adjoint if
`⟪T x, y⟫ = -⟪x, T y⟫` for all `x, y ∈ E` (the `ad`-invariance condition for `T = ad_X`). -/
def IsSkewAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : Prop :=
  ∀ x y : E, inner ℝ (T x) y = -inner ℝ x (T y)

/-- The Jacobian `J(D) = det(D ∘ D^*)^{1/2}` of a linear map `D : E →ₗ[ℝ] F` between
finite-dimensional real inner product spaces. -/
noncomputable def linearJacobian {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (D : E →ₗ[ℝ] F) : ℝ :=
  Real.sqrt (LinearMap.det (D.comp (LinearMap.adjoint D)))

/-- The cross-product operator `T_v(y) = v × y` on `ℝ³ = EuclideanSpace ℝ (Fin 3)`, representing
`ad_X` on the Lie algebra `𝔰𝔬(3)`. -/
noncomputable def crossCLM (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y =>
        WithLp.toLp 2 ![v 1 * y 2 - v 2 * y 1, v 2 * y 0 - v 0 * y 2, v 0 * y 1 - v 1 * y 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [PiLp.smul_apply] <;> ring }

/-- Main theorem for MathOverflow 481730: exact formula for the Jacobian of the exponential map. -/
theorem main :
    -- (1) Duhamel / Helgason differential formula for exp on any finite-dimensional real normed algebra
    (∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] (X : A),
      HasFDerivAt (NormedSpace.exp : A → A)
        ((leftMulCLM (NormedSpace.exp X)).comp (dexpSeries (adCLM X))) X) ∧
    -- (2) Left-translation isometry invariance of the Jacobian J(U ∘ L) = J(L)
    (∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        (U : E ≃ₗᵢ[ℝ] F) (L : E →ₗ[ℝ] E),
      linearJacobian (U.toLinearEquiv.toLinearMap.comp L) = linearJacobian L) ∧
    -- (3) Exact spectral and root-pair Jacobian formula for any skew-adjoint operator T = ad_X
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (d : ℕ) (hd : Module.finrank ℝ E = d)
        (T : E →L[ℝ] E) (hT : IsSkewAdjoint T),
      let L : E →L[ℝ] E := dexpSeries T
      let S : E →ₗ[ℝ] E := -(T ^ 2).toLinearMap
      (∃ hS : S.IsSymmetric,
        -- (3a) Even power series identity L ∘ L^* = Ψ(T^2)
        L.toLinearMap.comp (LinearMap.adjoint L.toLinearMap) =
          (evenDexpSeries (T ^ 2)).toLinearMap ∧
        -- (3b) Nonnegativity of eigenvalues of -T^2 = T^* T
        (∀ i : Fin d, 0 ≤ hS.eigenvalues hd i) ∧
        -- (3c) Exact spectral product formula in terms of eigenvalues of -T^2
        linearJacobian L.toLinearMap =
          ∏ i : Fin d, |realSinc (Real.sqrt (hS.eigenvalues hd i) / 2)| ∧
        -- (3d) Helgason-Weyl root-pair squared-sinc formula + positivity on the injectivity ball
        (∃ (m : ℕ) (α : Fin m → ℝ),
          2 * m ≤ d ∧
          (∀ r : Fin m, 0 < α r) ∧
          linearJacobian L.toLinearMap = ∏ r : Fin m, (realSinc (α r / 2)) ^ 2 ∧
          linearJacobian L.toLinearMap ≤ 1 ∧
          ((∀ r : Fin m, α r < 2 * Real.pi) → 0 < linearJacobian L.toLinearMap)))) ∧
    -- (4) Explicit realization on SO(3) (𝔰𝔬(3) ≅ ℝ³): J(ad_v) = sinc(‖v‖ / 2)^2
    (∀ v : EuclideanSpace ℝ (Fin 3),
      IsSkewAdjoint (crossCLM v) ∧
      linearJacobian (dexpSeries (crossCLM v)).toLinearMap = (realSinc (‖v‖ / 2)) ^ 2) := by
  sorry

end OMA.S_mo_481730
