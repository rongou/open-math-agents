import Mathlib

/-!
# Tangent bundles of polarized period domains

Source: https://mathoverflow.net/questions/167580
The sole comment, https://mathoverflow.net/posts/comments/424312, points to
P. A. Griffiths, Periods of integrals on algebraic manifolds III (1970),
section 8, pp. 150-152, especially (8.4)-(8.6) and Proposition (8.12).
https://www.numdam.org/item/PMIHES_1970__38__125_0/

We use the standard local description of a bundle by its fibers and
transition maps. The period domain is open in its compact dual, so the
positivity condition adds no infinitesimal equations. The calculation works
on the whole polarized flag variety and in particular on locally symmetric
period domains. There is no horizontality requirement on a tangent vector.

A basis vector of degree a represents a vector of E_a = F^a/F^(a+1).
The index type lists a basis with repetitions of degrees according to
the Hodge numbers. In polarized adapted frames Q pairs complementary
degrees perfectly. The full tangent is the quotient of the complex
infinitesimal isometries by the filtration stabilizer. We also start
independently from Griffiths' compatible tangent maps on all flag steps.

In bilinear coordinates the quotient retains precisely entries with
a+b > k. A rectangular block a < b is E_a^* tensor E_b^*. A diagonal
block is Sym²(E_a^*) for odd weight and exterior square of E_a^* for
even weight, realized as symmetric and alternating forms over C.
Polarization identifies E_a^* with E_(k-a). Thus the corresponding
indices on the primal pieces have sum strictly less than k.

The masked congruence is the full holomorphic gluing law. On the graded
piece of total degree d only the degree-preserving part of the frame
change acts. This gives the direct sum formula on the associated graded
and in split Hodge frames, without presuming a holomorphic splitting.
-/

namespace OMA.S_mo_167580

open Matrix
variable {I : Type} [Fintype I]

/-- A change of adapted frame preserves every descending filtration step. -/
def Filtered (p : I → ℤ) (X : Matrix I I ℂ) : Prop :=
  ∀ i j, p i < p j → X i j = 0

/-- The conditions on the polarization in a split Hodge frame. -/
def Polar (k : ℕ) (p : I → ℤ) (Q : Matrix I I ℂ) : Prop :=
  Qᵀ = ((-1 : ℂ) ^ k) • Q ∧ ∀ i j, p i + p j ≠ k → Q i j = 0

noncomputable section

/-- In an adapted basis, F^a is spanned by the columns of degree at least a.
This is restriction to F^a followed by projection modulo F^a. -/
def cut (p : I → ℤ) (X : Matrix I I ℂ) (a : ℤ) : Matrix I I ℂ :=
  Matrix.of fun i j => if p i < a ∧ a ≤ p j then X i j else 0

/-- Full flag tangent in Grassmannian coordinates, with zero padding.
The second condition expresses incidence, the third differentiates
Q(F^a,F^b) = 0 for a+b > k. -/
def Tangent (k : ℕ) (p : I → ℤ) (Q : Matrix I I ℂ)
    (f : ℤ → Matrix I I ℂ) : Prop :=
  (∀ a i j, ¬ (p i < a ∧ a ≤ p j) → f a i j = 0) ∧
  (∀ (a b : ℤ) i j, p i < a → a ≤ b → b ≤ p j → f a i j = f b i j) ∧
  (∀ (a b : ℤ) i j, (k : ℤ) < a + b → a ≤ p i → b ≤ p j →
    ((f a)ᵀ * Q + Q * f b) i j = 0)

/-- Bilinear forms of the indicated symmetry on the pairs of Hodge
summands above the weight cutoff, extended by zero elsewhere. -/
def Blocks (k : ℕ) (p : I → ℤ) (B : Matrix I I ℂ) : Prop :=
  (∀ i j, p i + p j ≤ k → B i j = 0) ∧
  (∀ i j, B j i = -((-1 : ℂ)^k) * B i j)

def collect (p : I → ℤ) (f : ℤ → Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => f (p j) i j

def mask (k : ℕ) (p : I → ℤ) (B : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => if (k : ℤ) < p i + p j then B i j else 0

def encode (p : I → ℤ) (Q : Matrix I I ℂ) :
    (ℤ → Matrix I I ℂ) →ₗ[ℂ] Matrix I I ℂ where
  toFun f := Q * collect p f
  map_add' f g := by
    have h : collect p (f + g) = collect p f + collect p g := by ext; rfl
    rw [h, Matrix.mul_add]
  map_smul' c f := by
    have h : collect p (c • f) = c • collect p f := by ext; rfl
    rw [h, Matrix.mul_smul]; rfl

/-- One independent rectangular block per unordered pair of unequal
degrees with sum > k, and the symmetric (odd k) or alternating (even k)
bilinear forms on each single degree above k/2. -/
def Pieces (k : ℕ) (p : I → ℤ) (U : Matrix I I ℂ) : Prop :=
  (∀ i j, p i + p j ≤ k ∨ p j < p i → U i j = 0) ∧
  (∀ i j, p i = p j → U j i = if Even k then -U i j else U i j)

def upper (p : I → ℤ) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun B := Matrix.of fun i j => if p i ≤ p j then B i j else 0
  map_add' B D := by
    ext i j
    simp only [of_apply, Matrix.add_apply]
    split <;> simp
  map_smul' c B := by
    ext i j
    simp only [of_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

/-- The natural transition on Hom(F^a,V/F^a), with A the new frame
in the old coordinates and C its inverse. -/
def reframe (p : I → ℤ) (A C : Matrix I I ℂ) (f : ℤ → Matrix I I ℂ)
    (a : ℤ) : Matrix I I ℂ := cut p (C * f a * A) a

/-- Transition on the Hodge pieces themselves. -/
def gradedFrame (p : I → ℤ) (A : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => if p i = p j then A i j else 0

end

/-- The holomorphic tangent of a polarized period domain, in adapted frames.
The two presentations are the infinitesimal homogeneous quotient and
the incidence and isotropy equations on Grassmannian tangent maps.
The last clauses give descent and the induced transitions on graded pieces. -/
theorem main :
    ∀ (k : ℕ), 2 ≤ k → ∀ (I : Type) [Fintype I] [DecidableEq I]
      (p : I → ℤ),
    ∀ (Q R : Matrix I I ℂ), Polar k p Q → Q * R = 1 → R * Q = 1 →
    (∀ f, Tangent k p Q f ↔ ∃ X : Matrix I I ℂ, Xᵀ * Q + Q * X = 0 ∧ cut p X = f) ∧
    (∀ X Y : Matrix I I ℂ, cut p X = cut p Y ↔ Filtered p (X - Y)) ∧
    Set.BijOn (encode p Q) {f | Tangent k p Q f} {B | Blocks k p B} ∧
    Set.BijOn (upper p) {B | Blocks k p B} {U | Pieces k p U} ∧
    (∀ A C : Matrix I I ℂ, Filtered p A → Filtered p C → A * C = 1 → C * A = 1 →
      Polar k p (Aᵀ * Q * A) → ∀ f, Tangent k p Q f →
        Tangent k p (Aᵀ * Q * A) (reframe p A C f) ∧
        encode p (Aᵀ * Q * A) (reframe p A C f) = mask k p (Aᵀ * encode p Q f * A)) ∧
    (∀ (A B : Matrix I I ℂ) (d : ℤ), Filtered p A → (k : ℤ) < d →
      (∀ i j, d < p i + p j → B i j = 0) →
      ∀ i j, d ≤ p i + p j →
        mask k p (Aᵀ * B * A) i j =
          ((gradedFrame p A)ᵀ * B * gradedFrame p A) i j) := by
  sorry

end OMA.S_mo_167580
