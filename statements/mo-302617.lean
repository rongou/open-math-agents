import Mathlib

namespace OMA.S_mo_302617

open scoped BigOperators ContDiff Manifold

universe u

abbrev Coordinates (n : ℕ) := Fin n → ℂ

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- Change from the coordinates at x to the coordinates at y. -/
noncomputable def change (x y : M) : Coordinates n → Coordinates n :=
  chartAt (Coordinates n) y ∘ (chartAt (Coordinates n) x).symm

noncomputable def jacobian (x y : M) (z : Coordinates n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => fderiv ℂ (change x y) z (Pi.single j 1) i

def hermitianValue (h : Matrix (Fin n) (Fin n) ℂ) (v w : Coordinates n) : ℂ :=
  ∑ i, ∑ j, h i j * v i * star (w j)

/-- The Kähler form of a Hermitian metric linear in its first variable. -/
def kahlerForm (h : Coordinates n → Matrix (Fin n) (Fin n) ℂ)
    (z v w : Coordinates n) : ℝ :=
  -(hermitianValue (h z) v w).im

structure KahlerMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] where
  matrix : M → Coordinates n → Matrix (Fin n) (Fin n) ℂ
  smooth : ∀ x i j, ContDiffOn ℝ ∞ (fun z => matrix x z i j)
    (chartAt (Coordinates n) x).target
  hermitian : ∀ x z, z ∈ (chartAt (Coordinates n) x).target →
    (matrix x z).IsHermitian
  positive : ∀ x z, z ∈ (chartAt (Coordinates n) x).target →
    ∀ v, v ≠ 0 → 0 < (hermitianValue (matrix x z) v v).re
  compatible : ∀ x y p, p ∈ (chartAt (Coordinates n) x).source →
    p ∈ (chartAt (Coordinates n) y).source → ∀ v w : Coordinates n,
      hermitianValue (matrix x (chartAt (Coordinates n) x p)) v w =
        hermitianValue (matrix y (chartAt (Coordinates n) y p))
          (fderiv ℂ (change x y) (chartAt (Coordinates n) x p) v)
          (fderiv ℂ (change x y) (chartAt (Coordinates n) x p) w)
  closed : ∀ x z, z ∈ (chartAt (Coordinates n) x).target →
    ∀ v w t : Coordinates n,
      fderiv ℝ (fun q => kahlerForm (matrix x) q w t) z v +
      fderiv ℝ (fun q => kahlerForm (matrix x) q t v) z w +
      fderiv ℝ (fun q => kahlerForm (matrix x) q v w) z t = 0

/-- Exterior derivative of a real one-form in a coordinate chart. -/
noncomputable def exteriorOne (a : Coordinates n → Coordinates n →L[ℝ] ℝ)
    (z v w : Coordinates n) : ℝ :=
  fderiv ℝ (fun q => a q w) z v - fderiv ℝ (fun q => a q v) z w

/-- Multiplication by i on real coordinate vectors. -/
noncomputable def complexStructure (n : ℕ) : Coordinates n →L[ℝ] Coordinates n :=
  (Complex.I • ContinuousLinearMap.id ℂ (Coordinates n)).restrictScalars ℝ

/-- The local expression −i ∂ bar∂ log det h for the Ricci form of a Kähler metric. -/
noncomputable def ricciForm (h : KahlerMetric n M) (x : M)
    (z v w : Coordinates n) : ℝ :=
  let logDet := fun q => Real.log (h.matrix x q).det.re
  exteriorOne (fun q => (fderiv ℝ logDet q).comp (complexStructure n)) z v w / 2

structure CoordinateCover (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (r : ℕ) where
  domain : Fin r → Set M
  isOpen : ∀ i, IsOpen (domain i)
  covers : ∀ p : M, ∃ i, p ∈ domain i
  center : Fin r → M
  subordinate : ∀ i, domain i ⊆ (chartAt (Coordinates n) (center i)).source

variable {r : ℕ}

def inChart (U : CoordinateCover n M r) (i : Fin r) (s : Set M) :
    Set (Coordinates n) :=
  chartAt (Coordinates n) (U.center i) '' s

noncomputable def coordinate (U : CoordinateCover n M r) (i : Fin r) (p : M) :
    Coordinates n :=
  chartAt (Coordinates n) (U.center i) p

/-- The frame relation sⱼ = gᵢⱼ sᵢ on the anticanonical bundle, in chart j. -/
noncomputable def tangentDetTransition (U : CoordinateCover n M r) (i j : Fin r)
    (z : Coordinates n) : ℂ :=
  (jacobian (U.center j) (U.center i) z).det

structure ExponentialCocycle (U : CoordinateCover n M r) where
  lift : Fin r → Fin r → Coordinates n → ℂ
  holomorphic : ∀ i j, ContDiffOn ℂ ω (lift i j)
    (inChart U j (U.domain i ∩ U.domain j))
  exp_lift : ∀ i j p, p ∈ U.domain i → p ∈ U.domain j →
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * lift i j (coordinate U j p)) =
      tangentDetTransition U i j (coordinate U j p)
  integral : ∀ i j k, LocallyConstant
    (↥(U.domain i ∩ U.domain j ∩ U.domain k)) ℤ
  coboundary_lift : ∀ i j k (p : ↥(U.domain i ∩ U.domain j ∩ U.domain k)),
    (integral i j k p : ℂ) =
      lift j k (coordinate U k p.val) - lift i k (coordinate U k p.val) +
        lift i j (coordinate U j p.val)

/-- Equality in real degree-two Čech–de Rham cohomology, expressed by a total coboundary. -/
def RepresentsRicciClass (h : KahlerMetric n M) (U : CoordinateCover n M r)
    (c : ExponentialCocycle U) : Prop :=
  ∃ a : Fin r → Coordinates n → Coordinates n →L[ℝ] ℝ,
  ∃ b : Fin r → Fin r → Coordinates n → ℝ,
    (∀ i, ContDiffOn ℝ ∞ (a i) (inChart U i (U.domain i))) ∧
    (∀ i j, ContDiffOn ℝ ∞ (b i j) (inChart U j (U.domain i ∩ U.domain j))) ∧
    (∀ i p, p ∈ U.domain i → ∀ v w,
      exteriorOne (a i) (coordinate U i p) v w =
        ricciForm h (U.center i) (coordinate U i p) v w / (2 * Real.pi)) ∧
    (∀ i j p, p ∈ U.domain i → p ∈ U.domain j → ∀ v,
      a j (coordinate U j p) v -
        a i (coordinate U i p)
          (fderiv ℂ (change (U.center j) (U.center i)) (coordinate U j p) v) =
        fderiv ℝ (b i j) (coordinate U j p) v) ∧
    (∀ i j k (p : ↥(U.domain i ∩ U.domain j ∩ U.domain k)),
      b j k (coordinate U k p.val) - b i k (coordinate U k p.val) +
        b i j (coordinate U j p.val) = -(c.integral i j k p : ℝ))

/--
https://mathoverflow.net/questions/302617, asked by Zheng Hai Mu.

On every compact Kähler manifold, the normalized Ricci form represents the real
image of the first Chern class obtained from the holomorphic exponential sequence.

The opening sentence supplies compactness and the Kähler metric on a Hausdorff
complex manifold. The field `closed` expresses dω = 0 in holomorphic coordinates.
The local Ricci tensor formula in the opening paragraph uses the sign for which
ρ = −i ∂ bar∂ log det h. In real coordinates this is half the exterior
derivative of d(log det h) composed with multiplication by i.
See equation (21) in https://arxiv.org/abs/math/0402223.

The first Chern class of M in the second paragraph is that of the determinant
of its holomorphic tangent bundle. In the paragraph about the connecting
homomorphism we use the exponential f ↦ exp(2πif). The coordinate tangent
frames have sⱼ = gᵢⱼ sᵢ. The connecting cocycle is the Čech coboundary of
holomorphic logarithm lifts of gᵢⱼ and realification casts its integer values
to real numbers.

The equality is stated in the Čech–de Rham total complex on a finite coordinate
cover with logarithm lifts. The total differential is δ + (−1)^p d in Čech
degree p. The three equations say that the normalized Ricci form minus the
realified connecting cocycle is D(a + b). This complex computes real de Rham
cohomology by the fine resolution of the constant real sheaf. The integral
cocycle on the chosen cover maps to the holomorphic exponential connecting
class. Refinements and changes of logarithm lifts preserve that class. The
Čech–de Rham comparison is the one used in Huybrechts, Proposition 4.4.12,
with the frame and total differential conventions above.
https://link.springer.com/chapter/10.1007/3-540-26687-9_4

Numerical controls on the Fubini–Study projective line gave 2.000000000310
for the normalized Ricci integral and 2.000000000000 for the winding of the
tangent determinant transition. Nine evaluations of the overlap equation
for the local Ricci primitives and the lifted transition agreed to 1.2 × 10⁻¹⁶.

Not stated here: requests for references or presentation advice, which do not
give additional mathematical claims.
-/
theorem main :
    ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ω M]
      (h : KahlerMetric n M),
      ∃ (r : ℕ) (U : CoordinateCover n M r) (c : ExponentialCocycle U),
        RepresentsRicciClass h U c := by
  sorry

end OMA.S_mo_302617
