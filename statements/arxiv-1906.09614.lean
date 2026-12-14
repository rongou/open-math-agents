import Mathlib

/-!
# Morse-type integrals in nef classes on compact Hermitian manifolds

Source: Kołodziej and Tosatti, https://arxiv.org/abs/1906.09614, Conjecture 1.2.
Credit: @gearashi

We present the compact complex manifold by a finite covering holomorphic atlas;
every compact complex manifold has such a cover. In each chart, a real (1,1)-form
is written `i ∑ Aₐᵦ dzᵦ ∧ dżₐ`. The overlap rule is `A ↦ Jᴴ A J`.
For a real form, closedness is equivalent to the symmetry of its holomorphic
coefficient derivatives and the conjugate equations follow automatically.

The top power of the form in a holomorphic chart has Lebesgue density
`2ⁿ n! det(A)`. We divide both sides by the same positive factor. Assigning each
point to its first chart avoids double counting. The restriction in the paper
is exactly the positive-semidefinite locus, including its degenerate points.
-/

namespace OMA.S_arxiv_1906_09614

open Matrix MeasureTheory Set
open scoped ContDiff ComplexOrder

abbrev V (n : ℕ) := Fin n → ℂ
abbrev Coeff (n k : ℕ) := Fin k → V n → Matrix (Fin n) (Fin n) ℂ
abbrev Charts (X : Type*) [TopologicalSpace X] (n k : ℕ) :=
  Fin k → OpenPartialHomeomorph X (V n)

variable {X : Type*} [TopologicalSpace X] {n k : ℕ}

noncomputable def transition (c : Charts X n k) (i j : Fin k) (z : V n) : V n :=
  c j ((c i).symm z)

def overlap (c : Charts X n k) (i j : Fin k) : Set (V n) :=
  (c i).target ∩ (c i).symm ⁻¹' (c j).source

def isHolomorphicAtlas (c : Charts X n k) : Prop :=
  (∀ x : X, ∃ i, x ∈ (c i).source) ∧
    ∀ i j, DifferentiableOn ℂ (transition c i j) (overlap c i j)

noncomputable def jacobian (c : Charts X n k) (i j : Fin k) (z : V n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun a b => fderiv ℂ (transition c i j) z (Pi.single b 1) a

def realForm (c : Charts X n k) (A : Coeff n k) : Prop :=
  (∀ i a b, ContDiffOn ℝ ∞ (fun z => A i z a b) (c i).target) ∧
  (∀ i z, z ∈ (c i).target → (A i z).IsHermitian) ∧
  ∀ i j z, z ∈ overlap c i j →
    A i z = (jacobian c i j z).conjTranspose * A j (transition c i j z) *
      jacobian c i j z

noncomputable def directional (a : Fin n) (w : ℂ) (f : V n → ℂ) (z : V n) : ℂ :=
  deriv (fun t : ℝ => f (Function.update z a (z a + t * w))) 0

noncomputable def dz (a : Fin n) (f : V n → ℂ) (z : V n) : ℂ :=
  (directional a 1 f z - Complex.I * directional a Complex.I f z) / 2

noncomputable def dbar (a : Fin n) (f : V n → ℂ) (z : V n) : ℂ :=
  (directional a 1 f z + Complex.I * directional a Complex.I f z) / 2

def closedForm (c : Charts X n k) (A : Coeff n k) : Prop :=
  ∀ i z, z ∈ (c i).target → ∀ a b d,
    dz d (fun y => A i y a b) z = dz b (fun y => A i y a d) z

def smoothPotential (c : Charts X n k) (u : X → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun z => u ((c i).symm z)) (c i).target

noncomputable def representative (c : Charts X n k) (A : Coeff n k) (u : X → ℝ) :
    Coeff n k :=
  fun i z a b => A i z a b + dz b (dbar a (fun w => (u ((c i).symm w) : ℂ))) z

def nef (c : Charts X n k) (h A : Coeff n k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : X → ℝ, smoothPotential c u ∧
    ∀ i z, z ∈ (c i).target →
      (representative c A u i z + (ε : ℂ) • h i z).PosSemidef

def chartPiece (c : Charts X n k) (i : Fin k) : Set (V n) :=
  {z | z ∈ (c i).target ∧ ∀ j < i, (c i).symm z ∉ (c j).source}

noncomputable def totalMass (c : Charts X n k) (A : Coeff n k) : ℝ :=
  ∑ i, ∫ z in chartPiece c i, (A i z).det.re

noncomputable def positiveMass (c : Charts X n k) (A : Coeff n k) : ℝ :=
  ∑ i, ∫ z in chartPiece c i ∩ {z | (A i z).PosSemidef}, (A i z).det.re

theorem main : ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (n k : ℕ) (c : Charts X n k), isHolomorphicAtlas c →
    ∀ h A : Coeff n k, realForm c h → (∀ i z, z ∈ (c i).target → (h i z).PosDef) →
    realForm c A → closedForm c A → nef c h A →
    totalMass c A = sInf {r | ∃ u : X → ℝ, smoothPotential c u ∧
      r = positiveMass c (representative c A u)} := by sorry

end OMA.S_arxiv_1906_09614
