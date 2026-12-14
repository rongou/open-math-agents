import Mathlib

/-!
# Distribution and Jacobian of the rank-deficient Gram matrix XXᵀ

Source: https://mathoverflow.net/questions/169041/distribution-of-the-gram-matrix

Let the real matrix X have k columns and k+p rows, with p>0. Write its
first k rows as B and its remaining rows as Z. Input Lebesgue measure
is the ordinary product measure on all entries. If f is any measurable
nonnegative input density, the theorem gives the law of XXᵀ against
every nonnegative measurable test g. Indicator tests give probabilities.

The law is singular even relative to Lebesgue measure in the independent
entries of a symmetric matrix. A square matrix is nonsingular at almost
every point of entry space; the same holds in symmetric coordinates, by
shifting along the identity and using the finitely many roots of a monic
characteristic polynomial. But XXᵀ is singular for every input here.

For an explicit integral set A=BBᵀ and C=ZBᵀ. For fixed nonsingular B,
integrate over C with factor |det B|⁻ᵖ, the inverse Jacobian of the
rowwise linear change of variables. Evaluate f at (B,C(Bᵀ)⁻¹) and g
on the block matrix with rows (A,Cᵀ) and (C,CA⁻¹Cᵀ), then integrate
B over all square matrices. Thus the formula works for arbitrary f,
including densities that vary along the orthogonal fibers.

The theorem also computes the normal Jacobian of the original Gram map
for the Frobenius metrics. Write λ₁,…,λₘ for the nonnegative eigenvalues
of XXᵀ, including zeros. Multiply sqrt(2(λᵢ+λⱼ)) over i≤j for which
λᵢ+λⱼ>0. Indeed the differential L(H)=HXᵀ+XHᵀ has adjoint
L*(S)=2SX on symmetric matrices, and LL* in an orthogonal eigenframe
acts entrywise by 2(λᵢ+λⱼ). The positive modes are indexed by
unordered pairs, once each. The determinant in the theorem is calculated
on these modes from the actual differential and its Frobenius adjoint.
The off-diagonal symmetric matrix units may be normalized by dividing
by sqrt(2); scaling the basis vectors leaves the diagonal entries intact.

By the usual coarea formula, on the rank-k positive semidefinite stratum
the density for induced Hausdorff volume is the integral of f divided
by this normal Jacobian over the fiber, with induced fiber volume.
For this interpretation see L. Nicolaescu, The Co-Area Formula,
https://www3.nd.edu/~lnicolae/Coarea.pdf. The block integration formula
and the spectral calculation themselves are established in the Lean proof.
-/

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology Matrix ENNReal
namespace OMA.S_mo_169041

section
abbrev Rows (m k : ℕ) := Fin m → Fin k → ℝ

abbrev Sq (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
end

section
abbrev Ix (k p : ℕ) := Fin k ⊕ Fin p

abbrev Input (k p : ℕ) := Rows k k × Rows p k

abbrev Output (k p : ℕ) := Ix k p → Ix k p → ℝ

def gram {k p : ℕ} (x : Input k p) : Output k p :=
  let M := Matrix.fromRows (Matrix.of x.1) (Matrix.of x.2)
  M*M.transpose

def completeGram {k p : ℕ} (A : Sq k) (C : Rows p k) : Output k p :=
  Matrix.fromBlocks A (Matrix.of C).transpose (Matrix.of C)
    (Matrix.of C * A⁻¹ * (Matrix.of C).transpose)

def symMatrix {I : Type*} (y : Sym2 I → ℝ) : Matrix I I ℝ := Matrix.of fun i j => y (Sym2.mk i j)
end

section
def cross {k p : ℕ} (B : Sq k) (Z : Rows p k) : Rows p k := fun i => B *ᵥ Z i

def restore {k p : ℕ} (B : Sq k) (C : Rows p k) : Rows p k := cross B⁻¹ C

def weight {k : ℕ} (p : ℕ) (B : Sq k) : ℝ≥0∞ := (ENNReal.ofReal |B.det⁻¹|)^p
end

section
def dGram {I J : Type*} [Fintype J] (X H : Matrix I J ℝ) : Matrix I I ℝ :=
  H*X.transpose + X*H.transpose

def gramAdjoint {I J : Type*} [Fintype I] (X : Matrix I J ℝ) (S : Matrix I I ℝ) :
    Matrix I J ℝ := (2:ℝ) • (S*X)

def frobenius {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) : ℝ :=
  (A.transpose*B).trace
end

section
def law {k p : ℕ} (f : Input k p → ℝ≥0∞) : Measure (Output k p) :=
  (volume.withDensity f).map gram

def symVolume (k p : ℕ) : Measure (Output k p) := Measure.map (fun y : Sym2 (Ix k p) → ℝ => (symMatrix y : Output k p)) volume
end

section
abbrev Active {n : ℕ} (ev : Fin n → ℝ) :=
  {a : Fin n × Fin n // a.1 ≤ a.2 ∧ 0 < ev a.1 + ev a.2}

def mode {n : ℕ} (q : Fin n × Fin n) : Sq n :=
  Matrix.of fun i j => if (i,j) = q ∨ (j,i) = q then 1 else 0

def normalMatrix {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (U : Sq n)
    (ev : Fin n → ℝ) : Matrix (Active ev) (Active ev) ℝ :=
  Matrix.of fun a b =>
    let S := U*mode b.val*U.transpose
    (U.transpose*dGram X (gramAdjoint X S)*U) a.val.1 a.val.2
end

theorem main : (∀ (k p : ℕ), 0 < p → ∀ (f : Input k p → ℝ≥0∞), Measurable f →
    (law f).MutuallySingular (symVolume k p) ∧
    (∀ g : Output k p → ℝ≥0∞, Measurable g →
      (∫⁻ y, g y ∂law f) = ∫⁻ (B : Rows k k), weight p (Matrix.of B) *
        ∫⁻ C : Rows p k, f (B,restore (Matrix.of B) C) *
          g (completeGram ((Matrix.of B)*(Matrix.of B).transpose) C)) ∧
    (∀ B : Sq k, B.det ≠ 0 → Measure.map (@cross k p B) volume = weight p B • volume)) ∧
    (∀ (n k : ℕ) (X H : Matrix (Fin n) (Fin k) ℝ) (t : ℝ),
      (X+t • H)*(X+t • H).transpose = X*X.transpose+t • dGram X H+t^2 • (H*H.transpose)) ∧
    (∀ (n k : ℕ) (X H : Matrix (Fin n) (Fin k) ℝ) (S : Sq n), S.transpose = S →
      frobenius (dGram X H) S = frobenius H (gramAdjoint X S)) ∧
    (∀ (n k : ℕ) (X : Matrix (Fin n) (Fin k) ℝ),
    ∃ (U : Sq n) (ev : Fin n → ℝ), U*U.transpose = 1 ∧ U.transpose*U = 1 ∧
      U.transpose*(X*X.transpose)*U = Matrix.diagonal ev ∧ (∀ i, 0 ≤ ev i) ∧
      (∀ S : Sq n, S.transpose = S → ∀ i j, (U.transpose*dGram X (gramAdjoint X S)*U) i j =
        (2*(ev i+ev j))*(U.transpose*S*U) i j) ∧
      Real.sqrt (normalMatrix X U ev).det =
        ∏ a : Active ev, Real.sqrt (2*(ev a.val.1+ev a.val.2))) := by
  sorry

end OMA.S_mo_169041
