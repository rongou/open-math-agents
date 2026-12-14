import Mathlib

/-!
# Positive and nonnegative maxima for elliptic equations

Smoller's strong maximum principle says that a nonconstant elliptic
subsolution cannot attain a positive maximum in the interior.
Han and Lin also exclude the case where the maximum is zero.
Here Smoller's positive-maximum theorem is used as the input
principle on cylinders in one additional spatial dimension.

Write the original elliptic operator as L = A + c, where A contains
the second and first derivatives and the zeroth-order coefficient
c is nonpositive. If u attains its nonnegative maximum M, set
w(x,t) = 1 + exp(t)(u(x) - M). The lifted operator consists of A
on the original coordinates, a second t derivative, and a first t
derivative with coefficient c(x) - 1. It has zero zeroth-order term.
The proof checks that its value on w is exp(t)(Lu(x) - c(x)M),
which is nonnegative. The principal form gains a positive square
in the new coordinate and retains ellipticity.

On every sufficiently small closed cylinder about a point where
u = M, the function w attains its positive maximum 1 in the
interior. Smoller's principle makes w constant there. The maximum
set of u is therefore open. It is relatively closed by continuity,
so connectedness makes u constant throughout the original domain.
Working on cylinders compactly contained in the domain requires
the original differential inequality only in its interior.

The final assertion applies this implication to a bounded domain
with zero boundary data and Laplacian(u) - 2u = exp(u). It proves
that every such classical solution is strictly negative inside.

Original question by Hheepp, including reproductions of the two theorems
https://mathoverflow.net/questions/331571/
-/

open Set Metric Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_331571

section
variable {n : ℕ}

abbrev Space (n : ℕ) := Fin n → ℝ

def direction (i : Fin n) (u : Space n → ℝ) (x : Space n) :=
  deriv (fun s : ℝ => u (x + s • Pi.single i 1)) 0

def spatial (a : Space n → Fin n → Fin n → ℝ) (b : Space n → Fin n → ℝ)
    (u : Space n → ℝ) (x : Space n) :=
  (∑ i, ∑ j, a x i j * direction i (direction j u) x) + ∑ i, b x i * direction i u x

def operator (a : Space n → Fin n → Fin n → ℝ) (b : Space n → Fin n → ℝ)
    (c : Space n → ℝ) (u : Space n → ℝ) (x : Space n) := spatial a b u x + c x * u x

def cylinderOperator (a : Space n → Fin n → Fin n → ℝ) (b : Space n → Fin n → ℝ)
    (c : Space n → ℝ) (w : Space n × ℝ → ℝ) (z : Space n × ℝ) :=
  spatial a b (fun x => w (x,z.2)) z.1 + deriv (deriv (fun t => w (z.1,t))) z.2 +
  (c z.1 - 1) * deriv (fun t => w (z.1,t)) z.2

def lift (u : Space n → ℝ) (M : ℝ) (z : Space n × ℝ) :=
  1 + Real.exp z.2 * (u z.1 - M)
end

section
variable {n : ℕ}

def cylinder (x : Space n) (r : ℝ) := ball x r ×ˢ Ioo (-1:ℝ) 1

def closedCylinder (x : Space n) (r : ℝ) := closedBall x r ×ˢ Icc (-1:ℝ) 1

def smoller (D : Set (Space n)) (a : Space n → Fin n → Fin n → ℝ) (b : Space n → Fin n → ℝ)
    (c : Space n → ℝ) : Prop :=
  ∀ x : Space n, ∀ r > (0:ℝ), closedBall x r ⊆ D →
    ∀ w : Space n × ℝ → ℝ, ContDiffOn ℝ 2 w (cylinder x r) →
    ContinuousOn w (closedCylinder x r) →
    (∀ z ∈ closedCylinder x r, 0 ≤ cylinderOperator a b c w z) →
    ∀ z ∈ cylinder x r, 0 < w z → (∀ y ∈ closedCylinder x r, w y ≤ w z) →
      ∀ y ∈ cylinder x r, w y = w z
end

section
variable {n : ℕ}

def laplace (u : Space n → ℝ) (x : Space n) := ∑ i, direction i (direction i u) x
end

section
variable {n : ℕ}

theorem main :
    ∀ {n : ℕ} (D : Set (Space n)) (a : Space n → Fin n → Fin n → ℝ)
    (b : Space n → Fin n → ℝ) (c : Space n → ℝ),
    (∀ x : Space n, ∀ r > (0:ℝ), IsOpen (cylinder x r) ∧ IsPreconnected (cylinder x r) ∧
      closure (cylinder x r) = closedCylinder x r) ∧
    (∀ (x : Space n) (lo : ℝ), 0 < lo →
      (∀ v : Space n, lo*(∑ i, (v i)^2) ≤ ∑ i, ∑ j, a x i j * v i * v j) →
      0 < min lo 1 ∧ ∀ (v : Space n) (s : ℝ),
      min lo 1*((∑ i, (v i)^2)+s^2) ≤ (∑ i, ∑ j, a x i j * v i * v j)+s^2) ∧
    (∀ (u : Space n → ℝ) (M : ℝ) (x : Space n) (t : ℝ),
      cylinderOperator a b c (lift u M) (x,t) = Real.exp t * (operator a b c u x - c x*M)) ∧
    (IsOpen D → IsPreconnected D → smoller D a b c → (∀ x ∈ D, c x ≤ 0) →
      ∀ u : Space n → ℝ, ContDiffOn ℝ 2 u D → (∀ x ∈ D, 0 ≤ operator a b c u x) →
      ∀ p ∈ D, 0 ≤ u p → (∀ x ∈ D, u x ≤ u p) → ∀ x ∈ D, u x = u p) ∧
    (IsOpen D → IsPreconnected D → IsCompact (closure D) →
      smoller D (fun _ i j => if i=j then 1 else 0) (fun _ _ => 0) (fun _ => -2) →
      ∀ u : Space n → ℝ, ContDiffOn ℝ 2 u D → ContinuousOn u (closure D) →
      (∀ y ∈ frontier D, u y = 0) → (∀ y ∈ D, laplace u y - 2*u y = Real.exp (u y)) →
      ∀ x ∈ D, u x < 0) := by
  sorry
end

end OMA.S_mo_331571
