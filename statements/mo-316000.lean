import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Intersection Cohomology of the Projective Cone over a Smooth Curve

This file formalizes the computation of ordinary cohomology and intersection cohomology
for the projective cone `Y` over a smooth projective curve `C` of genus `g` (Example 2.2.2
of de Cataldo and Migliorini, Bull. AMS 2009), together with the general projective cone
formula over any smooth projective `m`-fold `X`:

1. **Gysin exact sequence for the link `L -> C`**: The `S^1`-bundle link `L` of the cone
   vertex has nonzero Euler class `e : H^0(C, Q) -> H^2(C, Q)`, forcing
   `dim H^*(L, Q) = (1, 2g, 2g, 1, 0, ...)`.
2. **Ordinary cohomology of the cone `Y`**: Via the Mayer-Vietoris sequence for
   `Y = U u (Y \ {v})` with contractible `U`, we obtain
   `dim H^*(Y, Q) = (1, 0, 1, 2g, 1, 0, ...)`, which fails Poincare duality whenever `g >= 1`.
3. **Intersection cohomology of the cone `Y`**: Replacing `H^*(U)` by Deligne's
   middle-perversity local truncation (`IH^k(U) = H^k(L)` for `k <= 1` and `0` for `k >= 2`),
   Mayer-Vietoris yields `dim IH^*(Y, Q) = (1, 2g, 1, 2g, 1, 0, ...)`, restoring Poincare
   duality for every genus `g`.
4. **General projective cone over a smooth projective `m`-fold `X`**: For any `m >= 1`,
   ordinary cohomology satisfies `b_0(Y) = b_0(X)`, `b_1(Y) = 0`, `b_k(Y) = b_{k-2}(X)`
   (`k >= 2`), while middle-perversity intersection cohomology satisfies `b_k^{IH}(Y) = b_k(X)`
   (`k <= m`), `b_{m+1}^{IH}(Y) = rank(e_{m-1})`, and `b_k^{IH}(Y) = b_{k-2}(X)` (`k >= m+2`),
   inheriting Poincare duality in real dimension `2m + 2` from `X`.
5. **Non-vacuous realization**: For every genus `g`, explicit finite-dimensional `Q`-vector
   spaces and linear maps realize both the Gysin and Mayer-Vietoris sequences.
-/

namespace OMA.S_mo_316000

/-- A non-negatively graded finite-dimensional `Q`-vector space (modeling rational cohomology). -/
structure GradedRatSpace where
  space : ℕ → Type
  addCommGroup : ∀ k, AddCommGroup (space k)
  moduleRat : ∀ k, Module ℚ (space k)
  finiteDim : ∀ k, FiniteDimensional ℚ (space k)

instance (H : GradedRatSpace) (k : ℕ) : AddCommGroup (H.space k) :=
  H.addCommGroup k

instance (H : GradedRatSpace) (k : ℕ) : Module ℚ (H.space k) :=
  H.moduleRat k

instance (H : GradedRatSpace) (k : ℕ) : FiniteDimensional ℚ (H.space k) :=
  H.finiteDim k

/-- The `k`-th Betti number `dim_Q H^k`. -/
noncomputable def betti (H : GradedRatSpace) (k : ℕ) : ℕ :=
  Module.finrank ℚ (H.space k)

/-- Exactness of two composable `Q`-linear maps: `range f = ker g`. -/
def IsExactAt {A B C : Type}
    [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) : Prop :=
  LinearMap.range f = LinearMap.ker g

/-- The difference map `(u, v) |-> i(u) - j(v)` appearing in a Mayer-Vietoris sequence. -/
def mvDiff {U V L : Type}
    [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V]
    [AddCommGroup L] [Module ℚ L]
    (iMap : U →ₗ[ℚ] L) (jMap : V →ₗ[ℚ] L) : U × V →ₗ[ℚ] L :=
  iMap.comp (LinearMap.fst ℚ U V) - jMap.comp (LinearMap.snd ℚ U V)

/-- Data of the Gysin long exact sequence for an `S^1`-bundle `L -> X` with Euler class `e`. -/
structure GysinData (HX HL : GradedRatSpace) where
  pullback : ∀ k, HX.space k →ₗ[ℚ] HL.space k
  gysin : ∀ k, HL.space (k + 1) →ₗ[ℚ] HX.space k
  euler : ∀ k, HX.space k →ₗ[ℚ] HX.space (k + 2)
  pullback_zero_bijective : Function.Bijective (pullback 0)
  pullback_one_injective : Function.Injective (pullback 1)
  exact_at_base : ∀ k, IsExactAt (euler k) (pullback (k + 2))
  exact_at_link : ∀ k, IsExactAt (pullback (k + 1)) (gysin k)
  exact_at_gysin : ∀ k, IsExactAt (gysin k) (euler k)

/-- Data of a Mayer-Vietoris long exact sequence for a decomposition `Y = U u V` with `U n V ~ L`. -/
structure MayerVietorisData (HU HV HL HY : GradedRatSpace) where
  resU : ∀ k, HU.space k →ₗ[ℚ] HL.space k
  resV : ∀ k, HV.space k →ₗ[ℚ] HL.space k
  resY : ∀ k, HY.space k →ₗ[ℚ] HU.space k × HV.space k
  delta : ∀ k, HL.space k →ₗ[ℚ] HY.space (k + 1)
  resY_zero_injective : Function.Injective (resY 0)
  exact_at_sum : ∀ k, IsExactAt (resY k) (mvDiff (resU k) (resV k))
  exact_at_link : ∀ k, IsExactAt (mvDiff (resU k) (resV k)) (delta k)
  exact_at_Y : ∀ k, IsExactAt (delta k) (resY (k + 1))

/-- Rational cohomology Betti numbers of a smooth projective curve of genus `g`. -/
def IsSmoothCurveCohomology (HC : GradedRatSpace) (g : ℕ) : Prop :=
  betti HC 0 = 1 ∧ betti HC 1 = 2 * g ∧ betti HC 2 = 1 ∧ ∀ k, 3 ≤ k → betti HC k = 0

/-- Local ordinary cohomology of a contractible cone neighborhood `U` with connected link `L`. -/
def IsContractibleLocalCohomology (HU HL : GradedRatSpace)
    (resU : ∀ k, HU.space k →ₗ[ℚ] HL.space k) : Prop :=
  Function.Bijective (resU 0) ∧ ∀ k, 1 ≤ k → betti HU k = 0

/-- Deligne middle-perversity local intersection cohomology of an isolated cone singularity
over a smooth projective `m`-fold (`dim_C Y = m + 1`): `IH^k(U) ~= H^k(L)` for `k <= m`
and `IH^k(U) = 0` for `k >= m + 1`. -/
def IsMiddlePerversityLocalCohomology (m : ℕ) (IHU HL : GradedRatSpace)
    (resU : ∀ k, IHU.space k →ₗ[ℚ] HL.space k) : Prop :=
  (∀ k, k ≤ m → Function.Bijective (resU k)) ∧ (∀ k, m + 1 ≤ k → betti IHU k = 0)

/-- Poincare duality in real dimension `d`: `b_k = b_{d-k}` for `k <= d` and `b_k = 0` for `k > d`. -/
def SatisfiesPoincareDuality (H : GradedRatSpace) (d : ℕ) : Prop :=
  (∀ k, k ≤ d → betti H k = betti H (d - k)) ∧ (∀ k, d < k → betti H k = 0)

/-- Main theorem establishing:
1. Link cohomology `H^*(L, Q) = (Q, Q^{2g}, Q^{2g}, Q, 0, ...)` from the Gysin sequence.
2. Ordinary cohomology `H^*(Y, Q) = (Q, 0, Q, Q^{2g}, Q, 0, ...)` of the projective cone
   over a smooth curve of genus `g`, with Poincare duality holding iff `g = 0`.
3. Intersection cohomology `IH^*(Y, Q) = (Q, Q^{2g}, Q, Q^{2g}, Q, 0, ...)` restoring
   Poincare duality for every genus `g`.
4. General ordinary cohomology of a projective cone over any smooth projective variety `X`.
5. General intersection cohomology of a projective cone over any smooth projective `m`-fold
   `X` (`m >= 1`) and inheritance of Poincare duality in real dimension `2m + 2`.
6. Explicit non-vacuous realization of all structures for every genus `g`. -/
theorem main :
    (∀ (g : ℕ) (HC HL : GradedRatSpace) (gysin : GysinData HC HL),
      IsSmoothCurveCohomology HC g → gysin.euler 0 ≠ 0 →
      Function.Bijective (gysin.euler 0) ∧
      Function.Bijective (gysin.pullback 1) ∧
      gysin.pullback 2 = 0 ∧
      betti HL 0 = 1 ∧ betti HL 1 = 2 * g ∧ betti HL 2 = 2 * g ∧
      betti HL 3 = 1 ∧ (∀ k, 4 ≤ k → betti HL k = 0)) ∧
    (∀ (g : ℕ) (HC HL HU HY : GradedRatSpace)
      (gysin : GysinData HC HL) (mv : MayerVietorisData HU HC HL HY),
      IsSmoothCurveCohomology HC g → gysin.euler 0 ≠ 0 →
      mv.resV = gysin.pullback → IsContractibleLocalCohomology HU HL mv.resU →
      betti HY 0 = 1 ∧ betti HY 1 = 0 ∧ betti HY 2 = 1 ∧
      betti HY 3 = 2 * g ∧ betti HY 4 = 1 ∧ (∀ k, 5 ≤ k → betti HY k = 0) ∧
      (SatisfiesPoincareDuality HY 4 ↔ g = 0)) ∧
    (∀ (g : ℕ) (HC HL IHU IHY : GradedRatSpace)
      (gysin : GysinData HC HL) (mv : MayerVietorisData IHU HC HL IHY),
      IsSmoothCurveCohomology HC g → gysin.euler 0 ≠ 0 →
      mv.resV = gysin.pullback → IsMiddlePerversityLocalCohomology 1 IHU HL mv.resU →
      betti IHY 0 = 1 ∧ betti IHY 1 = 2 * g ∧ betti IHY 2 = 1 ∧
      betti IHY 3 = 2 * g ∧ betti IHY 4 = 1 ∧ (∀ k, 5 ≤ k → betti IHY k = 0) ∧
      SatisfiesPoincareDuality IHY 4) ∧
    (∀ (HX HL HU HY : GradedRatSpace)
      (gysin : GysinData HX HL) (mv : MayerVietorisData HU HX HL HY),
      mv.resV = gysin.pullback → IsContractibleLocalCohomology HU HL mv.resU →
      betti HY 0 = betti HX 0 ∧ betti HY 1 = 0 ∧
      ∀ k, 2 ≤ k → betti HY k = betti HX (k - 2)) ∧
    (∀ (m : ℕ) (HX HL IHU IHY : GradedRatSpace)
      (gysin : GysinData HX HL) (mv : MayerVietorisData IHU HX HL IHY),
      1 ≤ m → mv.resV = gysin.pullback →
      IsMiddlePerversityLocalCohomology m IHU HL mv.resU →
      (∀ k, k ≤ m → betti IHY k = betti HX k) ∧
      betti IHY (m + 1) = Module.finrank ℚ (LinearMap.range (gysin.euler (m - 1))) ∧
      (∀ k, m + 2 ≤ k → betti IHY k = betti HX (k - 2)) ∧
      (SatisfiesPoincareDuality HX (2 * m) → SatisfiesPoincareDuality IHY (2 * m + 2))) ∧
    (∀ g : ℕ, ∃ (HC HL HU HY IHU IHY : GradedRatSpace)
      (gysin : GysinData HC HL)
      (mvOrd : MayerVietorisData HU HC HL HY)
      (mvIH : MayerVietorisData IHU HC HL IHY),
      IsSmoothCurveCohomology HC g ∧
      gysin.euler 0 ≠ 0 ∧
      mvOrd.resV = gysin.pullback ∧
      IsContractibleLocalCohomology HU HL mvOrd.resU ∧
      mvIH.resV = gysin.pullback ∧
      IsMiddlePerversityLocalCohomology 1 IHU HL mvIH.resU) := by
  sorry

end OMA.S_mo_316000
