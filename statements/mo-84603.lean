import Mathlib

/-!
# Fourier transform of a random coordinate-axis stabilizer rotation

John Jiang asks how to interpret Maslen's auxiliary walk in dimensions above
three and why its Fourier transform averages orthogonal projections. Following
Andreas Blass's explanation in the 2011 discussion, choose a coordinate
uniformly, fix its unit vector, and use normalized Haar measure for rotations
of the complementary space. In three dimensions this amounts to one uniform
angle. The usual Kac walk chooses a coordinate two-plane and an angle in it.

The block formulas identify the full stabilizer after placing the distinguished
coordinate first. The final assertion constructs the subgroup Haar laws and
their mixture on SO(n). Its inversion symmetry covers both Fourier conventions.
For every finite-dimensional real orthogonal or complex unitary representation,
the transform averages the projections onto the subgroup-fixed spaces.
In the defining representation and for n at least three it sends x to x/n.

This formalizes a classical calculation in David Maslen's treatment of Kac's
master equation. The interpretation of the axis in higher dimensions was
already given in the MathOverflow discussion.
https://mathoverflow.net/questions/84603/
https://doi.org/10.1007/s00209-002-0466-y
-/

noncomputable section
namespace OMA.S_mo_84603

section
open MeasureTheory
open scoped InnerProductSpace

variable {𝕜 H E : Type*} [RCLike 𝕜] [Group H] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

def fixed (ρ : H →* (E ≃ₗᵢ[𝕜] E)) : Submodule 𝕜 E where
  carrier := {v | ∀ g, ρ g v = v}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hx hy g => by rw [map_add,hx g,hy g]
  smul_mem' := fun c x hx g => by rw [map_smul,hx g]

variable [MeasurableSpace H] [MeasurableMul H] [NormedSpace ℝ E] [CompleteSpace E]

end

section
open MeasureTheory
open scoped ENNReal InnerProductSpace

def uniformMix {ι G : Type*} [Fintype ι] [MeasurableSpace G] (ν : ι → Measure G) : Measure G :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, ν i

end

section
open Matrix WithLp MeasureTheory
open scoped Matrix RealInnerProductSpace

abbrev Rot (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def rotate {n : ℕ} (g : Rot n) : Space n →ₗ[ℝ] Space n := Matrix.toLpLin 2 2 g.val

def unitVec {n : ℕ} (i : Fin n) : Space n := EuclideanSpace.single i 1

def axisGroup {n : ℕ} (i : Fin n) : Subgroup (Rot n) := by
  have hmul (g h : Rot n) (x : Space n) : rotate (g*h) x = rotate g (rotate h x) := by
    change Matrix.toLpLin 2 2 (g.val*h.val) x = _
    rw [Matrix.toLpLin_mul 2 2 2]; rfl
  have hone (x : Space n) : rotate (1 : Rot n) x = x := by
    change Matrix.toLpLin 2 2 (1 : Matrix (Fin n) (Fin n) ℝ) x = x
    rw [Matrix.toLpLin_one]; rfl
  exact {
    carrier := {g | rotate g (unitVec i) = unitVec i}
    one_mem' := hone _
    mul_mem' := by
      intro g h hg hh
      change rotate g (unitVec i) = unitVec i at hg
      change rotate h (unitVec i) = unitVec i at hh
      change rotate (g*h) (unitVec i) = unitVec i
      rw [hmul,hh,hg]
    inv_mem' := by
      intro g hg
      change rotate g (unitVec i) = unitVec i at hg
      change rotate g⁻¹ (unitVec i) = unitVec i
      calc
        _ = rotate g⁻¹ (rotate g (unitVec i)) := congrArg (rotate g⁻¹) hg.symm
        _ = _ := by rw [← hmul,inv_mul_cancel,hone] }

end

section
open Matrix
open scoped Matrix

def embedBlock {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ := fromBlocks 1 0 0 B

end

open MeasureTheory Matrix WithLp
open scoped ENNReal Matrix

theorem main :
    (∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℝ),
      embedBlock B ∈ specialOrthogonalGroup (Unit ⊕ Fin m) ℝ ↔ B ∈ Rot m) ∧
    (∀ (m : ℕ) (A : specialOrthogonalGroup (Unit ⊕ Fin m) ℝ),
      A.val *ᵥ Pi.single (Sum.inl ()) 1 = Pi.single (Sum.inl ()) 1 ↔
      ∃! B : Rot m, A.val = embedBlock B.val) ∧
    (∀ (n : ℕ), 3 ≤ n →
      letI : MeasurableSpace (Rot n) := borel _
    letI : ∀ i : Fin n, MeasurableSpace (axisGroup i) := fun i => borel (axisGroup i)
    ∃ μ : ∀ i : Fin n, Measure (axisGroup i),
      (∀ i, (μ i).IsHaarMeasure ∧ IsProbabilityMeasure (μ i)) ∧
      IsProbabilityMeasure (uniformMix fun i => (μ i).map (axisGroup i).subtype) ∧
      (uniformMix fun i => (μ i).map (axisGroup i).subtype).IsInvInvariant ∧
      (∀ (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
          [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional 𝕜 E]
          (ρ : Rot n →* (E ≃ₗᵢ[𝕜] E)), (∀ x, Continuous fun g => ρ g x) → ∀ x,
        (∫ g, ρ g x ∂(uniformMix fun i => (μ i).map (axisGroup i).subtype)) =
          (n : ℝ)⁻¹ • ∑ i, (fixed (ρ.comp (axisGroup i).subtype)).starProjection x) ∧
      (∀ x : Space n, (∫ g, rotate g x ∂(uniformMix fun i => (μ i).map (axisGroup i).subtype)) =
          (n : ℝ)⁻¹ • x)) := by
  sorry

end OMA.S_mo_84603
