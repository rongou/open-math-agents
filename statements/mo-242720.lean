import Mathlib

/-!
# Distances after projecting onto a training span or its principal components

Rajesh Dachiraju compares two Euclidean projections fitted on one part of a
dataset. Centered covariance and coordinatewise Pearson correlation give
different answers when their eigenvectors are used to project the raw points.

The theorem gives an exact squared-distance identity for nested subspaces
and places every nonzero covariance eigendirection inside the raw training
span. For Pearson correlation it constructs an eight-point example in nine
dimensions with two training points. The error in every original distance
under the leading correlation direction can be arbitrarily small in absolute
terms, while raw-span projection can lose an arbitrarily large distance.
The final part constructs distinct discrete iid models compatible with any
nonempty finite sample when an additional, unobserved point is available.

Question and the author's own covariance argument
https://mathoverflow.net/questions/242720/
https://mathoverflow.net/a/242857
-/

open scoped BigOperators Classical RealInnerProductSpace ENNReal
noncomputable section
namespace OMA.S_mo_242720

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def sampleSpan {m d : ℕ} (t : Fin m → Space d) : Submodule ℝ (Space d) :=
  Submodule.span ℝ (Set.range t)

def mean {m d : ℕ} (t : Fin m → Space d) : Space d := (m:ℝ)⁻¹ • ∑ i, t i

def covariance {m d : ℕ} (t : Fin m → Space d) (x : Space d) : Space d :=
  (m:ℝ)⁻¹ • ∑ i, ⟪t i - mean t,x⟫ • (t i - mean t)

def pcs {d k : ℕ} (v : Fin k → Space d) := sampleSpan v

def projected {d : ℕ} (U : Submodule ℝ (Space d)) (x y : Space d) : ℝ :=
  dist (U.starProjection x) (U.starProjection y)

def sd {m d : ℕ} (t : Fin m → Space d) (j : Fin d) : ℝ :=
  Real.sqrt ((m:ℝ)⁻¹ * ∑ i, (t i j - mean t j)^2)

def standardized {m d : ℕ} (t : Fin m → Space d) (i : Fin m) : Space d :=
  WithLp.toLp 2 (fun j => (t i j - mean t j) / sd t j)

def pearson {m d : ℕ} (t : Fin m → Space d) : Space d → Space d := covariance (standardized t)

def direction : Space 9 := WithLp.toLp 2 (fun j => if j = 0 then (31:ℝ)/33 else 4/33)

def diagonal : Space 9 := WithLp.toLp 2 (fun _ => (1:ℝ)/3)

def pair {d : ℕ} (v : Space d) : Fin 2 → Space d := ![v,-v]

def training (a : ℝ) : Fin 2 → Space 9 := pair (a • direction)

def trainCoeff (i : Fin 8) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0

def testCoeff : Fin 8 → ℝ := ![0,0,2,-2,3,-3,4,-4]

def cloud (a L : ℝ) (i : Fin 8) : Space 9 :=
  (a * trainCoeff i) • direction + (L * testCoeff i) • diagonal

def corrLine : Submodule ℝ (Space 9) := Submodule.span ℝ {diagonal}

theorem main :
    (∀ {d : ℕ} {U V : Submodule ℝ (Space d)}, U ≤ V → ∀ x y : Space d,
      projected U x y ≤ projected V x y ∧ projected V x y ≤ dist x y ∧
      projected V x y ^ 2 = projected U x y ^ 2 +
        ‖V.starProjection (x-y) - U.starProjection (x-y)‖^2) ∧
    (∀ {d m k : ℕ} (t : Fin m → Space d) (v : Fin k → Space d),
      (∀ i, ∃ a : ℝ, a ≠ 0 ∧ covariance t (v i) = a • v i) →
        pcs v ≤ sampleSpan t ∧ ∀ x y, projected (pcs v) x y ≤ projected (sampleSpan t) x y) ∧
    (∀ ε M : ℝ, 0 < ε → 0 ≤ M → ∃ a L : ℝ, 0 < a ∧ 0 < L ∧
      Function.Injective (cloud a L) ∧
      (∀ i : Fin 2, cloud a L (i.castLE (by decide)) = training a i) ∧
      ‖diagonal‖ = 1 ∧ pearson (training a) diagonal = (9:ℝ) • diagonal ∧
      (∀ (b : ℝ) (w : Space 9), w ≠ 0 → pearson (training a) w = b • w →
        b = 0 ∨ (b = 9 ∧ w ∈ corrLine)) ∧
      (∀ i j, 0 ≤ dist (cloud a L i) (cloud a L j) - projected corrLine (cloud a L i) (cloud a L j) ∧
        dist (cloud a L i) (cloud a L j) - projected corrLine (cloud a L i) (cloud a L j) < ε) ∧
      M < dist (cloud a L 6) (cloud a L 7) -
        projected (sampleSpan (training a)) (cloud a L 6) (cloud a L 7)) ∧
    ∀ {d m : ℕ}, 0 < m → ∀ (x : Fin m → Space d) (z : Space d), z ∉ Set.range x →
      ∃ law : Set.Ioo (0:ℝ) 1 → PMF (Space d), Function.Injective law ∧
        ∀ q, law q z = ENNReal.ofReal q.val ∧ 0 < ∏ i, law q (x i) := by
  sorry

end OMA.S_mo_242720
