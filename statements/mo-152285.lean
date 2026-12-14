import Mathlib

/-! # Cone of morphism between semi-free DG modules
Source: https://mathoverflow.net/questions/152285

We use the homogeneous semibasis presentation, for right modules in
cohomological grading. A generator `i` of degree `s i` stands for a shifted
copy of A. The spans of the generators of rank less than n form the
filtration: the differential of each new generator vanishes modulo the
preceding span, so each new quotient is a DG direct sum of shifts of A.
Conversely, lifting homogeneous free generators of each successive quotient
gives these coordinates by graded splitting. Only differential columns on
basis vectors are needed to test semi-freeness.
-/
namespace OMA.S_mo_152285
universe u v w
structure DGA (R : Type u) [Ring R] where
  grade : ℤ → AddSubgroup R
  decompose : ∀ a : R, ∃! x : ℤ →₀ R,
    (∀ n, x n ∈ grade n) ∧ x.sum (fun _ b => b) = a
  one_mem : (1 : R) ∈ grade 0
  mul_mem : ∀ {p q : ℤ} {a b : R}, a ∈ grade p → b ∈ grade q → a * b ∈ grade (p + q)
  d : R →+ R
  d_grade : ∀ {n : ℤ} {a : R}, a ∈ grade n → d a ∈ grade (n + 1)
  d_sq : ∀ a, d (d a) = 0
  leibniz : ∀ {n : ℤ} {a : R}, a ∈ grade n → ∀ b,
    d (a * b) = d a * b + (if Even n then a * d b else -(a * d b))
variable {R : Type u} [Ring R]
def Homogeneous {I : Type*} (A : DGA R) (s : I → ℤ) (n : ℤ) (x : I →₀ R) : Prop :=
  ∀ i, x i ∈ A.grade (n - s i)
noncomputable def rightMul {I : Type*} (x : I →₀ R) (a : R) : I →₀ R := x.mapRange (· * a) (zero_mul a)
structure IsDG {I : Type*} (A : DGA R) (s : I → ℤ) (d : (I →₀ R) →+ (I →₀ R)) : Prop where
  square : ∀ x, d (d x) = 0
  graded : ∀ n x, Homogeneous A s n x → Homogeneous A s (n + 1) (d x)
  leibniz : ∀ n x, Homogeneous A s n x → ∀ a : R,
    d (rightMul x a) = rightMul (d x) a +
      (if Even n then rightMul x (A.d a) else -rightMul x (A.d a))
/-- `col i` gives the differential of the ith homogeneous basis vector. -/
def SemiFree {I : Type*} (col : I → I →₀ R) : Prop :=
  ∃ rank : I → ℕ, ∀ i j, col i j ≠ 0 → rank j < rank i
/-- Differential columns of the cone in the disjoint union basis of M[1] and N. -/
noncomputable def coneCol {I : Type v} {J : Type w}
    (dM : (I →₀ R) →+ (I →₀ R)) (dN : (J →₀ R) →+ (J →₀ R))
    (f : (I →₀ R) →+ (J →₀ R)) : I ⊕ J → (I ⊕ J) →₀ R
  | .inl i => (-dM (Finsupp.single i 1)).sumElim (f (Finsupp.single i 1))
  | .inr j => (0 : I →₀ R).sumElim (dN (Finsupp.single j 1))
theorem main : ∀ (A : DGA R) {I : Type v} {J : Type w}
    (s : I → ℤ) (t : J → ℤ)
    (dM : (I →₀ R) →+ (I →₀ R)) (dN : (J →₀ R) →+ (J →₀ R))
    (f : (I →₀ R) →+ (J →₀ R)),
    IsDG A s dM → IsDG A t dN →
    (∀ n x, Homogeneous A s n x → Homogeneous A t n (f x)) →
    (∀ x (a : R), f (rightMul x a) = rightMul (f x) a) →
    (∀ x, f (dM x) = dN (f x)) →
    SemiFree (fun i => dM (Finsupp.single i 1)) → SemiFree (fun j => dN (Finsupp.single j 1)) →
    SemiFree (coneCol dM dN f) := by sorry
end OMA.S_mo_152285
