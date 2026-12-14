import Mathlib

/-!
# A moment bug in the three-term connection coefficient code
https://mathoverflow.net/questions/244255
https://github.com/manuels/db_cc3/blob/master/moments.py
https://manuels.github.io/db_cc3/docs/cc3_2.html

The requested hint concerns the order-zero branch of moment(a,i,q).
For the posted (1,0,0) test the two calls are (0,1,0) and (0,0,1).
We put the differentiated shift first in both, transposing the second
array. The solver adds the two arrays with a minus sign after undoing
that transpose. We exhibit the loss of constraints in exact arithmetic.
No claim about a particular floating-point least-squares output is needed.
-/

namespace OMA.S_mo_244255
open MeasureTheory Filter Topology
noncomputable section

def momentZero (φ : ℝ → ℝ) (i : ℤ) : ℝ := ∫ x : ℝ, φ (x - i)

def coded (i : ℤ) : ℝ := if i = 0 then 1 else 0

abbrev Table := ℤ → ℤ → ℝ

def coeff (φ : ℝ → ℝ) (j k : ℤ) : ℝ :=
  ∫ x : ℝ, φ x * deriv φ (x - j) * φ (x - k)

def transposeTable (B : Table) : Table := fun j k => B k j

def shifts (r : ℕ) := Finset.Icc (-(r : ℤ)) (r : ℤ)

def inside (r : ℕ) (j k : ℤ) : Prop :=
  j ∈ shifts r ∧ k ∈ shifts r ∧ |j - k| ≤ (r : ℤ)

/-- The homogeneous degree-one refinement equations, with zero extension.
The filter length is r+2, so db3 uses r=4. -/
def Refines (r : ℕ) (a : ℕ → ℝ) (B : Table) : Prop :=
  (∀ j k, ¬ inside r j k → B j k = 0) ∧
  ∀ j k, inside r j k →
    (∑ i ∈ Finset.range (r+2), ∑ u ∈ Finset.range (r+2), ∑ v ∈ Finset.range (r+2),
      a i * a u * a v * B (2*j + u - i) (2*k + v - i)) = B j k

def row (r : ℕ) (z : ℤ → ℝ) (B : Table) := ∑ j ∈ shifts r, z j * B j 0

def normRow (r : ℕ) (z w : ℤ → ℝ) (B : Table) :=
  ∑ j ∈ shifts r, ∑ k ∈ shifts r, w j * z k * B j k

/-- w is the first moment vector. -/
def Solves (r : ℕ) (a : ℕ → ℝ) (w : ℤ → ℝ) (B : Table) : Prop :=
  Refines r a B ∧ row r coded B = 0 ∧ normRow r coded w B = 1

def output (B D : Table) : Table := fun j k => -B j k - D k j

def first (φ : ℝ → ℝ) (j k : ℤ) : ℝ :=
  ∫ x : ℝ, deriv φ x * φ (x - j) * φ (x - k)

/-- Conditions for integrating the derivative of the triple product. -/
def Regular (φ : ℝ → ℝ) : Prop :=
  Differentiable ℝ φ ∧ ∀ j k : ℤ,
    Integrable (fun x : ℝ => deriv φ x * φ (x - j) * φ (x - k)) ∧
    Integrable (fun x : ℝ => φ x * deriv φ (x - j) * φ (x - k)) ∧
    Tendsto (fun x : ℝ => φ x * φ (x - j) * φ (x - k)) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ => φ x * φ (x - j) * φ (x - k)) atTop (𝓝 0)

theorem main : ∀ (φ : ℝ → ℝ), (∫ x : ℝ, φ x) = 1 →
    (∀ i : ℤ, momentZero φ i = 1 ∧ (coded i = momentZero φ i ↔ i = 0)) ∧
    (∀ j k : ℤ, transposeTable (coeff φ) j k =
      ∫ x : ℝ, φ x * φ (x - j) * deriv φ (x - k)) ∧
    ∀ (r : ℕ) (a : ℕ → ℝ) (w : ℤ → ℝ),
    (∀ B : Table, row r coded B = B 0 0 ∧
      row r (momentZero φ) B = ∑ j ∈ shifts r, B j 0 ∧
      normRow r coded w B = ∑ j ∈ shifts r, w j * B j 0 ∧
      normRow r (momentZero φ) w B =
        ∑ j ∈ shifts r, ∑ k ∈ shifts r, w j * B j k) ∧
    (Regular φ → output (coeff φ) (coeff φ) = first φ ∧
      (¬ Solves r a w (coeff φ) ∨
      ∃ U V : Table, Solves r a w U ∧ Solves r a w V ∧
        (∀ j, output U V j j = first φ j j) ∧
        ∃ j k, inside r j k ∧ j ≠ k ∧ output U V j k ≠ first φ j k)) := by sorry

end
end OMA.S_mo_244255
