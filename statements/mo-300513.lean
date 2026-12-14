import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Dolbeault Cohomology Restriction to the Complement of a Smooth Hypersurface

We formalize the cohomological criterion governing when the restriction homomorphism
  `rho : H^{p,q}(X) -> H^{p,q}(X \ D)`
for a compact complex manifold `X` and a smooth hypersurface `D` is injective:
1. Exact Gysin-Dolbeault sequence criterion: for any short exact sequence of
   cochain complexes `0 -> A -> B -> C -> 0`, a cocycle `b in ker(dB1)` maps to a
   coboundary in `C` iff `[b]` lies in the image of `i_* : H(A) -> H(B)`. Hence
   `rho : H(B) -> H(C)` is injective whenever `i_* = 0`.
2. Fundamental-class obstruction vs negative-bidegree (`q = 0`) injectivity:
   in the exact sequence `H^{p-1,q-1}(D) -> H^{p,q}(X) -> H^{p,q}(X \ D)`,
   `rho` is injective iff the Gysin pushforward vanishes; when `H^{p-1,q-1}(D) = 0`
   (e.g. `q = 0`), `rho` is always injective, whereas `[D] != 0` obstructs `rho^{1,1}`.
3. Explicit projective space model `(CP^n, CP^{n-1})`: `rho^{p,q}` is injective
   iff `p != q` or `(p, q) = (0, 0)`, and fails to be injective for every `1 <= p <= n`
   on the diagonal `p = q`.
4. Explicit Kähler surface polarization contrast `(CP^1 x CP^1, D)` for a smooth
   divisor `D = a H_1 + b H_2`.
-/

namespace OMA.S_mo_300513

/-- A real linear map between two real vector spaces. -/
def IsLinearMap {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (f : U → V) : Prop :=
  (∀ x y, f (x + y) = f x + f y) ∧ (∀ (c : ℝ) x, f (c • x) = c • f x)

/-- Exactness of a three-term chain `U -> V -> W` at the middle space `V`. -/
def IsExactAt {U V W : Type} (f : U → V) (g : V → W)
    [Zero W] : Prop :=
  (∀ u : U, g (f u) = 0) ∧ (∀ v : V, g v = 0 → ∃ u : U, f u = v)

/-- Injectivity of a linear map expressed via trivial kernel. -/
def HasTrivialKernel {V W : Type} [Zero V] [Zero W] (g : V → W) : Prop :=
  ∀ v : V, g v = 0 → v = 0

/-- A cochain differential step `V0 -> V1 -> V2` with `d1 ∘ d0 = 0`. -/
def IsCochainSegment {V0 V1 V2 : Type} [Zero V2]
    (d0 : V0 → V1) (d1 : V1 → V2) : Prop :=
  ∀ x : V0, d1 (d0 x) = 0

/-- Cohomology class equivalence: `v1` and `v2` in `ker(d1)` differ by `im(d0)`. -/
def Cohomologous {V0 V1 : Type} [AddCommGroup V1]
    (d0 : V0 → V1) (v1 v2 : V1) : Prop :=
  ∃ x : V0, v1 - v2 = d0 x

/-- Cohomology-level triviality of a cocycle `v` (`v in im(d0)`). -/
def IsCoboundary {V0 V1 : Type} (d0 : V0 → V1) (v : V1) : Prop :=
  ∃ x : V0, d0 x = v

/-- The explicit `(p, q)` Gysin pushforward `H^{p-1,q-1}(CP^{n-1}) -> H^{p,q}(CP^n)`. -/
def cpGysinPush (n p q : ℕ) : ℝ → ℝ :=
  fun x => if p = q ∧ 1 ≤ p ∧ p ≤ n then x else 0

/-- The explicit restriction map `rho^{p,q} : H^{p,q}(CP^n) -> H^{p,q}(C^n)`. -/
def cpRestrict (p q : ℕ) : ℝ → ℝ :=
  fun x => if p = 0 ∧ q = 0 then x else 0

/-- The `(1,1)` Gysin pushforward on `CP^1 x CP^1` for `D = a H_1 + b H_2`. -/
def quadricGysinPush (a b : ℝ) : ℝ → ℝ × ℝ :=
  fun c => (c * a, c * b)

/-- The `(1,1)` restriction map on `CP^1 x CP^1 \ D`. -/
def quadricRestrict (a b : ℝ) : ℝ × ℝ → ℝ :=
  fun v => b * v.1 - a * v.2

theorem main :
    -- Part 1: General cohomological exactness criterion for `rho : H^1(B) -> H^1(C)`
    (∀ (A0 A1 A2 B0 B1 B2 C0 C1 C2 : Type)
      [AddCommGroup A0] [Module ℝ A0] [AddCommGroup A1] [Module ℝ A1] [AddCommGroup A2] [Module ℝ A2]
      [AddCommGroup B0] [Module ℝ B0] [AddCommGroup B1] [Module ℝ B1] [AddCommGroup B2] [Module ℝ B2]
      [AddCommGroup C0] [Module ℝ C0] [AddCommGroup C1] [Module ℝ C1] [AddCommGroup C2] [Module ℝ C2]
      (dA0 : A0 → A1) (dA1 : A1 → A2)
      (dB0 : B0 → B1) (dB1 : B1 → B2)
      (dC0 : C0 → C1) (dC1 : C1 → C2)
      (i0 : A0 → B0) (i1 : A1 → B1) (i2 : A2 → B2)
      (r0 : B0 → C0) (r1 : B1 → C1),
      IsLinearMap dA0 → IsLinearMap dA1 →
      IsLinearMap dB0 → IsLinearMap dB1 →
      IsLinearMap dC0 → IsLinearMap dC1 →
      IsLinearMap i0 → IsLinearMap i1 → IsLinearMap i2 →
      IsLinearMap r0 → IsLinearMap r1 →
      IsCochainSegment dA0 dA1 → IsCochainSegment dB0 dB1 → IsCochainSegment dC0 dC1 →
      (∀ x, i1 (dA0 x) = dB0 (i0 x)) →
      (∀ x, i2 (dA1 x) = dB1 (i1 x)) →
      (∀ x, r1 (dB0 x) = dC0 (r0 x)) →
      HasTrivialKernel i2 →
      (∀ c : C0, ∃ b0 : B0, r0 b0 = c) →
      IsExactAt i1 r1 →
      (∀ b : B1, dB1 b = 0 →
        (IsCoboundary dC0 (r1 b) ↔
          ∃ a : A1, dA1 a = 0 ∧ Cohomologous dB0 b (i1 a))) ∧
      ((∀ a : A1, dA1 a = 0 → IsCoboundary dB0 (i1 a)) →
        ∀ b : B1, dB1 b = 0 → IsCoboundary dC0 (r1 b) → IsCoboundary dB0 b)) ∧
    -- Part 2: Fundamental-class obstruction vs negative-bidegree (`q = 0`) injectivity
    (∀ (HA HB HC : Type) [AddCommGroup HA] [Module ℝ HA]
      [AddCommGroup HB] [Module ℝ HB] [AddCommGroup HC] [Module ℝ HC]
      (iStar : HA → HB) (rho : HB → HC),
      IsLinearMap iStar → IsLinearMap rho →
      IsExactAt iStar rho →
      ((HasTrivialKernel rho ↔ ∀ a : HA, iStar a = 0) ∧
       ((∀ a : HA, a = 0) → HasTrivialKernel rho) ∧
       (∀ dClass : HA, iStar dClass ≠ 0 →
         ∃ x : HB, x ≠ 0 ∧ rho x = 0))) ∧
    -- Part 3: Complete `(p, q)` classification for `(CP^n, CP^{n-1})`
    (∀ (n p q : ℕ),
      (p = q ∧ p ≤ n →
        IsExactAt (cpGysinPush n p q) (cpRestrict p q) ∧
        (HasTrivialKernel (cpRestrict p q) ↔ p = 0)) ∧
      (∀ (x : ℝ), p = q ∧ 1 ≤ p ∧ p ≤ n →
        cpGysinPush n p q x = x ∧ cpRestrict p q x = 0) ∧
      (q = 0 → ∀ x : ℝ, cpGysinPush n p q x = 0)) ∧
    -- Part 4: Explicit Kähler surface `(CP^1 x CP^1, D)` polarization characterization
    (∀ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) →
      IsLinearMap (quadricGysinPush a b) ∧
      IsLinearMap (quadricRestrict a b) ∧
      IsExactAt (quadricGysinPush a b) (quadricRestrict a b) ∧
      ¬ HasTrivialKernel (quadricRestrict a b) ∧
      (a ≠ 0 → b ≠ 0 →
        quadricRestrict a b (a, -b) = 2 * a * b ∧
        quadricRestrict a b (a, -b) ≠ 0)) := by
  sorry

end OMA.S_mo_300513
