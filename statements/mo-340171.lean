import Mathlib

/-!
# Gelfand pairs in $SO(p,q)$

Source: https://mathoverflow.net/questions/340171
Asked by Gal Yehoshua.
Credit: @evnsnclr

Does the unipotent radical of an arbitrary real parabolic subgroup of $SO(p,q)$
give a Gelfand pair with $SO(p,q)$?

The phrase $SO(p,q)$ over the reals is interpreted as the full group of real
determinant-one isometries of the diagonal form with $p$ positive and $q$
negative entries. The question gives no bounds on the signature.
The phrase some parabolic subgroup, with the minimal parabolic given as an
example, allows every stabilizer of a real totally isotropic flag. The empty
flag gives the whole group. In the sentence about the Levi decomposition,
the unipotent radical is the kernel of the action on the graded pieces of
the flag completed by its orthogonal complements.

For the question asking whether the pair is Gelfand, we use the GP1
multiplicity-one convention of Aizenbud, Gourevitch and Sayag
(https://arxiv.org/abs/0709.1273, Definition 2.2.1). The space of continuous
$U$-invariant linear functionals on every irreducible admissible smooth
complex Fréchet representation of moderate growth has dimension at most one.
Smoothness is expressed through scalar orbit maps, which detect smoothness
for Fréchet targets. Admissibility uses finite multiplicities for the maximal
compact $S(O(p) × O(q))$. In this category, irreducibility and admissibility
give finite generation of the underlying Harish-Chandra module.

Not stated here: the question about the character twist and the proposed
test involving the Levi factor, since they concern a second pair.

Controls: exact rational matrix checks for the stabilizer of a maximal
isotropic plane in signature $(3,2)$. Three unipotent test matrices preserve
the form and act trivially on the graded pieces. Stacking their differences
from the identity gave rank three, so their common fixed space has dimension
two, matching the isotropic plane that the entire radical fixes. In diagonal
coordinates, determinant-one sign changes gave five distinct coordinate
characters, and four determinant-one isometries mixed adjacent axes. These
checks test the irreducibility of the standard complex representation used
in this signature.
-/

namespace OMA.S_mo_340171

open Filter
open scoped ContDiff Matrix.Norms.Elementwise

universe u

abbrev Index (p q : ℕ) := Fin p ⊕ Fin q

abbrev RealVectors (p q : ℕ) := Index p q → ℝ

abbrev RealMatrices (p q : ℕ) := Matrix (Index p q) (Index p q) ℝ

def form (p q : ℕ) (x y : RealVectors p q) : ℝ :=
  (∑ i : Fin p, x (Sum.inl i) * y (Sum.inl i)) -
    (∑ i : Fin q, x (Sum.inr i) * y (Sum.inr i))

def formIsometries {n : Type} [Fintype n] [DecidableEq n] (B : (n → ℝ) → (n → ℝ) → ℝ) :
    Subgroup (Matrix.SpecialLinearGroup n ℝ) where
  carrier := {g | ∀ x y, B (g.toLin' x) (g.toLin' y) = B x y}
  one_mem' := by
    intro x y
    simp
  mul_mem' := by
    intro g h hg hh x y
    change B ((Matrix.SpecialLinearGroup.toLin' (g * h)) x)
      ((Matrix.SpecialLinearGroup.toLin' (g * h)) y) = B x y
    rw [map_mul]
    change B (g.toLin' (h.toLin' x)) (g.toLin' (h.toLin' y)) = B x y
    exact (hg _ _).trans (hh _ _)
  inv_mem' := by
    intro g hg x y
    have h := hg (g⁻¹.toLin' x) (g⁻¹.toLin' y)
    have cancel (z : n → ℝ) : g.toLin' (g⁻¹.toLin' z) = z := by
      change (g.toLin' * g⁻¹.toLin') z = z
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [cancel, cancel] at h
    exact h.symm

abbrev SO (p q : ℕ) := formIsometries (form p q)

def act {p q : ℕ} (g : SO p q) : RealVectors p q ≃ₗ[ℝ] RealVectors p q :=
  g.val.toLin'

def matrix {p q : ℕ} (g : SO p q) : RealMatrices p q :=
  g.val.val

def maximalCompact (p q : ℕ) : Subgroup (SO p q) :=
  (formIsometries (fun x y : RealVectors p q => ∑ i, x i * y i)).comap (SO p q).subtype

def orthogonalComplement {p q : ℕ} (W : Submodule ℝ (RealVectors p q)) :
    Set (RealVectors p q) :=
  {v | ∀ w ∈ W, form p q v w = 0}

def completedFlag {p q : ℕ} (F : Set (Submodule ℝ (RealVectors p q))) :
    Set (Set (RealVectors p q)) :=
  {{0}, Set.univ} ∪
    ((fun W : Submodule ℝ (RealVectors p q) => (W : Set (RealVectors p q))) '' F) ∪
    (orthogonalComplement '' F)

def IsParabolicWithRadical {p q : ℕ} (P U : Subgroup (SO p q)) : Prop :=
  ∃ F : Set (Submodule ℝ (RealVectors p q)),
    F.Finite ∧ IsChain (· ≤ ·) F ∧
    (∀ W ∈ F, ∀ x ∈ W, ∀ y ∈ W, form p q x y = 0) ∧
    (∀ g, g ∈ P ↔ ∀ W ∈ F, ∀ x ∈ W, act g x ∈ W) ∧
    (∀ g, g ∈ U ↔ g ∈ P ∧
      ∀ A ∈ completedFlag F, ∀ B ∈ completedFlag F,
        A ⊂ B → (¬ ∃ C ∈ completedFlag F, A ⊂ C ∧ C ⊂ B) →
          ∀ x ∈ B, act g x - x ∈ A)

def TopologicallyIrreducible {G E : Type*} [Monoid G] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (π : Representation ℂ G E) : Prop :=
  Nontrivial E ∧ ∀ W : Submodule ℂ E, IsClosed (W : Set E) →
    (∀ g x, x ∈ W → π g x ∈ W) → W = ⊥ ∨ W = ⊤

def Admissible {p q : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E]
    (π : Representation ℂ (SO p q) E) : Prop :=
  ∀ (k : ℕ) (σ : Representation ℂ (maximalCompact p q) (Fin k → ℂ)),
    Continuous (fun z : maximalCompact p q × (Fin k → ℂ) => σ z.1 z.2) →
    TopologicallyIrreducible σ →
      FiniteDimensional ℂ (Representation.IntertwiningMap σ (π.comp (maximalCompact p q).subtype))

def Smooth {p q : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (π : Representation ℂ (SO p q) E) : Prop :=
  ∀ (v : E) (l : E →L[ℂ] ℂ) (g : SO p q),
    ∃ f : RealMatrices p q → ℂ, ContDiff ℝ ∞ f ∧
      ∀ᶠ h in nhds g, f (matrix h) = l (π h v)

def ModerateGrowth {p q : ℕ} {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (π : Representation ℂ (SO p q) E) : Prop :=
  ∀ s : Seminorm ℂ E, Continuous s →
    ∃ (t : Seminorm ℂ E) (d : ℕ), Continuous t ∧
      ∀ g v, s (π g v) ≤ (1 + ‖matrix g‖ + ‖matrix g⁻¹‖) ^ d * t v

def invariantFunctionals {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (U : Subgroup G) (π : Representation ℂ G E) : Submodule ℂ (E →L[ℂ] ℂ) where
  carrier := {l | ∀ g ∈ U, ∀ v, l (π g v) = l v}
  zero_mem' := by simp
  add_mem' := by
    intro l m hl hm g hg v
    change l (π g v) + m (π g v) = l v + m v
    rw [hl g hg v, hm g hg v]
  smul_mem' := by
    intro c l hl g hg v
    change c • l (π g v) = c • l v
    rw [hl g hg v]

def IsGelfandPair {p q : ℕ} (U : Subgroup (SO p q)) : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [CompleteSpace E],
    (∃ s : ℕ → Seminorm ℂ E, WithSeminorms s) →
    ∀ π : Representation ℂ (SO p q) E,
      Continuous (fun z : SO p q × E => π z.1 z.2) →
      Smooth π → ModerateGrowth π → Admissible π → TopologicallyIrreducible π →
      Module.rank ℂ (invariantFunctionals U π) ≤ 1

theorem main : ∀ (p q : ℕ) (P U : Subgroup (SO p q)),
    IsParabolicWithRadical P U → IsGelfandPair.{u} U := by
  sorry

end OMA.S_mo_340171
