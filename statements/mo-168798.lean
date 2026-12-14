import Mathlib

/-!
# Slicing a Vandermonde parallelotope in every positive dimension

Tom Copeland asks whether the parallel-section argument for Cramer's rule
extends to dimensions above three. The columns of the matrix here are
(1, a, a², …), as in the question. A column box is the image of the closed
unit cube under the matrix. The height of a physical point is its i-th
coordinate in the original column basis.

The theorem proves the measurable slicing principle, identifies the
translations between the relevant hyperplane sections, computes both the
unsigned volume factor and the signed Cramer coefficient, and expresses
the entire inverse using the coefficients of the Lagrange basis polynomials.
It also computes the volume of a pyramid in each positive dimension.

Question by Tom Copeland
https://mathoverflow.net/questions/168798/

A further published example requested in the question is F. M. Malyshev,
Family of Equal-Sized n-Dimensional Polyhedra Satisfying Cavalieri's
Principle, Mathematical Notes 97 (2015), 213–229. It compares parallel
sections of a unit cube and a rectangular simplex with legs 1 through n.
https://doi.org/10.1134/S000143461501023X
-/

open scoped BigOperators Classical ENNReal
open Set MeasureTheory MeasureTheory.Measure Matrix
noncomputable section
namespace OMA.S_mo_168798

abbrev Vec (m : ℕ) := Fin m → ℝ

def box {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Set (Vec m) :=
  A.toLin' '' Set.Icc 0 1

def splitAt {n : ℕ} (i : Fin (n+1)) : Vec (n+1) ≃ᵐ ℝ × Vec n :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i

def sectionAt {n : ℕ} (i : Fin (n+1)) (S : Set (Vec (n+1))) (h : ℝ) : Set (Vec n) :=
  Prod.mk h ⁻¹' (splitAt i '' S)

def height {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (y : Vec m) : ℝ :=
  (A⁻¹ *ᵥ y) i

def face {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (b : Vec m) (h : ℝ) :
    Set (Vec m) := box (A.updateCol i b) ∩ {y | height A i y = h}

def powers {m : ℕ} (a : Vec m) := (Matrix.vandermonde a).transpose

def lagrangeRows {m : ℕ} (a : Vec m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (Lagrange.basis Finset.univ a i).coeff j.val

def pyramid (n : ℕ) : Set (ℝ × Vec n) :=
  {y | y.1 ∈ Icc 0 1 ∧ y.2 ∈ Icc 0 (fun _ => y.1)}

theorem main :
    (∀ (n : ℕ) (i : Fin (n+1)) (S T : Set (Vec (n+1))), MeasurableSet S → MeasurableSet T →
      (∀ᵐ h : ℝ ∂volume, volume (sectionAt i S h) = volume (sectionAt i T h)) →
      volume S = volume T) ∧
    (∀ (n : ℕ) (a : Vec (n+1)), Function.Injective a →
      let A := powers a
      A.det = (∏ i : Fin (n+1), ∏ j ∈ Finset.Ioi i, (a j-a i)) ∧ A⁻¹ = lagrangeRows a ∧
      ∀ b : Vec (n+1), (∀ x : Vec (n+1), A *ᵥ x=b ↔ x=A⁻¹ *ᵥ b) ∧
        ∀ i : Fin (n+1), let k := height A i b
          k = (A.updateCol i b).det/A.det ∧
          volume (box (A.updateCol i b)) = ENNReal.ofReal |k| * volume (box A) ∧
          ∀ h : ℝ, (k ≠ 0 ∨ h ≠ 0) →
            face A i b h = (fun y => (h/k) • (k • A.col i-b)+y) ⁻¹' face A i (k • A.col i) h) ∧
    (∀ n : ℕ, volume (pyramid n) = ENNReal.ofReal (1/((n:ℝ)+1))) := by
  sorry

end OMA.S_mo_168798
