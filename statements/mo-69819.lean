import Mathlib

/-!
# What is the three-dimensional hyperbolic volume of a four-manifold?

Source: https://mathoverflow.net/questions/69819
Credit: @Eloitor

We state the affirmative conjecture in Bruno Martelli's final, explicit existence
question. The earlier questions ask for a general description and a classification
of the zero case. We use the connected convention implicit in the single
0/1-handlebody of the question. We impose no asphericity or simple connectivity.

Use the Morse description of an index-ordered handle decomposition. A self-indexing
Morse function puts all the 2-handles at height 2. Flow from height 3/2 up to 2
identifies the complement of the attaching circles in the lower level with the
regular part of the level at 2. Indeed the trajectories that end at critical points
are exactly those starting on the attaching circles. See Hughes–Kim–Miller,
arXiv:1804.09169, Definition 2.1 and §3.2. Conversely one can use the standard
quadratic Morse models simultaneously on the disjoint handles of each index,
gluing along the given framed attachments and using product collars between
successive levels. Thus the infimum includes every handle presentation.

We compute the Gromov norm on that open complement. Its ends are torus ends,
so locally finite simplicial volume agrees with relative simplicial volume of
the compact link exterior (Kim–Kuessner, arXiv:1205.1375, Corollary 1.4).
This also gives finiteness, since a compact exterior has a finite relative
fundamental cycle. The explicit upper bound by infinity in the statement
rules out an empty infimum as a witness. We use the Gromov norm in the
question's definition. Multiplying by the volume of a regular ideal
tetrahedron preserves positivity.
-/

namespace OMA.S_mo_69819

open scoped Manifold ContDiff ENNReal

abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

abbrev Chain (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex X n → ℝ

section Chains

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Every compact set meets only finitely many simplices with nonzero coefficient. -/
def IsLocallyFinite (c : Chain X n) : Prop :=
  ∀ K : Set X, IsCompact K →
    {σ : Simplex X n | c σ ≠ 0 ∧ ∃ t, σ t ∈ K}.Finite

noncomputable def face (σ : Simplex X (n + 1)) (i : Fin (n + 2)) : Simplex X n :=
  σ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

/-- Alternating singular boundary. For a locally finite chain each inner sum has
finite support since all contributing simplices meet the image of the given face. -/
noncomputable def boundary (c : Chain X (n + 1)) : Chain X n :=
  fun τ => ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val *
    ∑' σ : {σ : Simplex X (n + 1) // face σ i = τ}, c σ.val

def IsBoundary (c : Chain X n) : Prop :=
  ∃ b : Chain X (n + 1), IsLocallyFinite b ∧ boundary b = c

/-- Integral cycles viewed inside the real locally finite chain complex. -/
def IsIntegralCycle (c : Chain X (n + 1)) : Prop :=
  IsLocallyFinite c ∧ boundary c = 0 ∧ ∀ σ, ∃ k : ℤ, c σ = (k : ℝ)

/-- A nonzero generator of the image of integral homology in real homology.
In top degree on a connected orientable manifold this picks either orientation. -/
def IsFundamental (z : Chain X (n + 1)) : Prop :=
  IsIntegralCycle z ∧ ¬ IsBoundary z ∧
    ∀ w : Chain X (n + 1), IsIntegralCycle w →
      ∃ k : ℤ, IsBoundary (w - (k : ℝ) • z)

/-- Take the infimum over all real representatives of the locally finite fundamental class.
The extended sum allows infinite norm even for locally finite chains. -/
noncomputable def simplicialVolume₃ (Y : Type) [TopologicalSpace Y] : ℝ≥0∞ :=
  ⨅ z : Chain Y 3, ⨅ _ : IsFundamental z,
    ⨅ c : Chain Y 3, ⨅ _ : IsLocallyFinite c ∧ IsBoundary (c - z),
      ∑' σ, ENNReal.ofReal |c σ|

end Chains

abbrev E4 := EuclideanSpace ℝ (Fin 4)

section Handles

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]

/-- Morse normal form in a smooth chart centered at each critical point.
The critical value equals the number of negative squares. -/
def SelfIndexingMorse (f : M → ℝ) : Prop :=
  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧
    ∀ p : M, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f p = 0 →
      ∃ (k : Fin 5) (e : OpenPartialHomeomorph M E4),
        e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ p ∈ e.source ∧ e p = 0 ∧
        ∀ x ∈ e.source, f x = (k.val : ℝ) +
          ∑ i : Fin 4, if i.val < k.val then -((e x i) ^ 2) else (e x i) ^ 2

/-- The link complement in the boundary of the union of the 0- and 1-handles. -/
def middleLevel (f : M → ℝ) : Set M :=
  {p | f p = 2 ∧ mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f p ≠ 0}

noncomputable def hyperbolicVolume₃ (M : Type) [TopologicalSpace M] [ChartedSpace E4 M] :
    ℝ≥0∞ :=
  ⨅ f : M → ℝ, ⨅ _ : SelfIndexingMorse f, simplicialVolume₃ (middleLevel f)

end Handles

/-- Is there a smooth closed connected orientable four-manifold of positive
three-dimensional hyperbolic volume? Orientability is expressed by the
existence of an integral fundamental cycle in dimension four. -/
theorem main :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace E4 M)
      (_ : IsManifold (𝓡 4) ∞ M),
      (∃ z : Chain M 4, IsFundamental z) ∧
      0 < hyperbolicVolume₃ M ∧ hyperbolicVolume₃ M < ⊤ := by
  sorry

end OMA.S_mo_69819

