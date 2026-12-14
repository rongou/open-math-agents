import Mathlib

/-!
# Finding the negative eigenspace of a real symmetric matrix

Antoine Levitt asks for the negative eigenspace of a sparse symmetric matrix
arising from a one-dimensional Dirichlet Schrodinger operator. A shift chosen
by guesswork can miss a mode. The first conclusion gives a guaranteed shift
for any real symmetric input. Choose s one unit below the Gershgorin lower
bound. The shifted matrix is invertible. Its inverse has the same eigenvectors,
and eigenvalues strictly above 1/(-s) pick out exactly the negative modes of
the original matrix. In practice one applies this inverse by solving a sparse
linear system. The negative inertia at a threshold counts all modes below it.

For the usual three-point finite difference discretization, the second
conclusion supplies a shift-free bisection method. Input arrays a and b are the
diagonal and upper off-diagonal. The scan follows these arrays once per count.
It handles exact zero pivots, vanishing couplings, repeated eigenvalues and an
eigenvalue at zero. The count at zero specifies how many smallest ordered
eigenvalues to request. For each of those indices, m bisections enclose its
eigenvalue in an interval of width (0-l)/2^m. The kernels at the exact selected
eigenvalues span the entire negative eigenspace. With every internal coupling
nonzero, each such kernel is the line spanned by an explicit scalar recurrence.

The assertions concern exact arithmetic. This is a formalization of classical
numerical linear algebra. LAPACK implements the related Sturm bisection and
inverse iteration methods in DSTEBZ and DSTEIN.
https://mathoverflow.net/questions/81172/
https://www.netlib.org/lapack/explore-html/d3/dc5/group__stebz_gaadc1b1c379dcae1407d95e377806af47.html
-/

noncomputable section
namespace OMA.S_mo_81172

section


def bisect (count : ℝ → ℕ) (k : ℕ) (l u : ℝ) : ℕ → ℝ × ℝ
  | 0 => (l,u)
  | m + 1 =>
    let r := bisect count k l u m
    let t := (r.1 + r.2)/2
    if k < count t then (r.1,t) else (t,r.2)

end

section
open Matrix
open scoped Matrix

def jacobi (n : ℕ) (a b : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  if i=j then a i else if i.val+1=j.val then b i else if j.val+1=i.val then b j else 0

end

section


def neg (v : ℝ) : ℕ := if v < 0 then 1 else 0

def scan (a b : ℕ → ℝ) (k : ℕ) (p : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => neg p
  | n+2 => if p=0 ∧ b k≠0 then 1 + scan a b (k+2) (a (k+2)) n
    else neg p + scan a b (k+1) (a (k+1) - b k^2/p) (n+1)

def countBelow (n : ℕ) (a b : ℕ → ℝ) (t : ℝ) := scan (fun i => a i-t) b 0 (a 0-t) n

end

section
open Matrix
open scoped Matrix

def orderIndex (n : ℕ) : Fin n ≃ Fin n :=
  ((finCongr (Fintype.card_fin n).symm).trans Fin.revPerm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))

def ordered {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) (k : Fin n) :=
  h.eigenvalues (orderIndex n k)

def lowerBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (insert 0 (Finset.univ.image fun i => A i i - ∑ j ∈ Finset.univ.erase i, |A i j|)).min'
    ⟨0,Finset.mem_insert_self ..⟩

end

section
open Matrix
open scoped Matrix

def negativeSpace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Submodule ℝ (Fin n → ℝ) :=
  ⨆ v : {s : ℝ // s < 0}, Module.End.eigenspace (Matrix.toLin' A) v.val

end

section
open Matrix
open scoped Matrix

def seed (a b : ℕ → ℝ) (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (v-a 0)/b 0
  | k+2 => ((v-a (k+1))*seed a b v (k+1) - b k*seed a b v k)/b (k+1)

end

open Matrix QuadraticMap QuadraticForm
open scoped Matrix

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian),
      let s := lowerBound A - 1
      IsUnit (A-s • 1).det ∧
      (∀ x : Fin n → ℝ, x ≠ 0 →
        ((∃ v : ℝ, v < 0 ∧ A *ᵥ x = v • x) ↔
         (∃ t : ℝ, (-s)⁻¹ < t ∧ (A-s • 1)⁻¹ *ᵥ x = t • x))) ∧
      (∀ t : ℝ, sigNeg (A-t • 1).toQuadraticForm' = {i | h.eigenvalues i < t}.ncard)) ∧
    (∀ (n : ℕ) (a b : ℕ → ℝ), ∃ h : (jacobi n a b).IsHermitian,
      let l := lowerBound (jacobi n a b)
      let m := countBelow n a b 0
      (∀ t : ℝ, countBelow n a b t = {i | h.eigenvalues i < t}.ncard) ∧
      (∀ k : Fin n, k.val < m ↔ ordered h k < 0) ∧
      (∀ (k : Fin n), k.val < m → ∀ steps : ℕ,
        let r := bisect (countBelow n a b) k.val l 0 steps
        r.1 ≤ ordered h k ∧ ordered h k ≤ r.2 ∧ r.2-r.1 = (0-l)/(2:ℝ)^steps) ∧
      (negativeSpace (jacobi n a b) = ⨆ k : {i : Fin n // i.val < m},
        LinearMap.ker (Matrix.toLin' (jacobi n a b - ordered h k.val • 1))) ∧
      ((∀ i, i+1 < n → b i ≠ 0) → ∀ v : ℝ,
        Module.End.HasEigenvalue (Matrix.toLin' (jacobi n a b)) v →
        Module.End.eigenspace (Matrix.toLin' (jacobi n a b)) v =
          ℝ ∙ (fun j : Fin n => seed a b v j))) := by
  sorry

end OMA.S_mo_81172
