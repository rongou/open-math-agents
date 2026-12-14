import Mathlib.RepresentationTheory.Character

/-!
# Character Theory for Quaternionic Representations of Finite Groups (`mo-260117`)

Over an algebraically closed field `k` of characteristic zero (in particular `ℂ`),
irreducible finite-dimensional representations of a finite group `G` fall into three
Frobenius-Schur types according to the indicator
`ν₂(ρ) = |G|⁻¹ ∑_{g ∈ G} χ_ρ(g²) ∈ {+1, 0, -1}`:
orthogonal (`+1`), complex (`0`), and quaternionic/symplectic (`-1`).

Whereas Brauer's Permutation Lemma equates the combined count of real-valued irreps
(`N_orth + N_quat`) with the number of real conjugacy classes (`g ∼ g⁻¹`), this file
formalizes both:
1. The complete Frobenius-Schur classification for arbitrary finite groups `G`
   (including vanishing of quaternionic irreps for abelian and odd-order groups);
2. The exact character-theoretic count of quaternionic irreps using the squaring map
   `g ↦ g²`, together with Brauer's Permutation Lemma and the weighted involution identity;
3. The sharp negative obstruction showing that no function of the character table alone
   (even enriched with conjugacy class sizes and the inversion map `C ↦ C⁻¹`) can
   determine the number of quaternionic irreps (witnessed by two groups of order `8`
   with isomorphic character tables, `5` real conjugacy classes each, and `0` vs. `1`
   quaternionic irreps).
-/

namespace OMA.S_mo_260117

universe u v

section BilinearForms

variable {k : Type u} {G : Type v} {V : Type u}
  [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- A bilinear form `B` on `V` is `G`-invariant for `ρ` if `B (ρ g v) (ρ g w) = B v w`. -/
def IsInvariantBilin (ρ : Representation k G V) (B : LinearMap.BilinForm k V) : Prop :=
  ∀ (g : G) (v w : V), B (ρ g v) (ρ g w) = B v w

/-- The `k`-subspace of `G`-invariant bilinear forms on `V`. -/
def invBilinSubmodule (ρ : Representation k G V) : Submodule k (LinearMap.BilinForm k V) where
  carrier := {B | IsInvariantBilin ρ B}
  add_mem' {B₁ B₂} h₁ h₂ g v w := by
    simp only [LinearMap.add_apply, h₁ g v w, h₂ g v w]
  zero_mem' _ _ _ := by
    simp only [LinearMap.zero_apply]
  smul_mem' c {B} h g v w := by
    simp only [LinearMap.smul_apply, h g v w]

/-- The `k`-subspace of `G`-invariant symmetric bilinear forms on `V`. -/
def invSymBilinSubmodule (ρ : Representation k G V) : Submodule k (LinearMap.BilinForm k V) where
  carrier := {B | IsInvariantBilin ρ B ∧ ∀ v w, B v w = B w v}
  add_mem' {B₁ B₂} h₁ h₂ :=
    ⟨fun g v w => by simp only [LinearMap.add_apply, h₁.1 g v w, h₂.1 g v w],
     fun v w => by simp only [LinearMap.add_apply, h₁.2 v w, h₂.2 v w]⟩
  zero_mem' :=
    ⟨fun _ _ _ => by simp only [LinearMap.zero_apply],
     fun _ _ => by simp only [LinearMap.zero_apply]⟩
  smul_mem' c {B} h :=
    ⟨fun g v w => by simp only [LinearMap.smul_apply, h.1 g v w],
     fun v w => by simp only [LinearMap.smul_apply, h.2 v w]⟩

/-- The `k`-subspace of `G`-invariant skew-symmetric (alternating) bilinear forms on `V`. -/
def invAltBilinSubmodule (ρ : Representation k G V) : Submodule k (LinearMap.BilinForm k V) where
  carrier := {B | IsInvariantBilin ρ B ∧ ∀ v w, B v w = -B w v}
  add_mem' {B₁ B₂} h₁ h₂ :=
    ⟨fun g v w => by simp only [LinearMap.add_apply, h₁.1 g v w, h₂.1 g v w],
     fun v w => by simp only [LinearMap.add_apply, h₁.2 v w, h₂.2 v w, neg_add]⟩
  zero_mem' :=
    ⟨fun _ _ _ => by simp only [LinearMap.zero_apply],
     fun _ _ => by simp only [LinearMap.zero_apply, neg_zero]⟩
  smul_mem' c {B} h :=
    ⟨fun g v w => by simp only [LinearMap.smul_apply, h.1 g v w],
     fun v w => by simp only [LinearMap.smul_apply, h.2 v w, smul_neg]⟩

/-- A representation is of orthogonal (real) type if it admits a nonzero `G`-invariant
symmetric bilinear form. -/
def IsOrthogonalRep (ρ : Representation k G V) : Prop :=
  ∃ B : LinearMap.BilinForm k V, B ≠ 0 ∧ IsInvariantBilin ρ B ∧ ∀ v w, B v w = B w v

/-- A representation is of quaternionic (symplectic) type if it admits a nonzero
`G`-invariant skew-symmetric bilinear form. -/
def IsQuaternionicRep (ρ : Representation k G V) : Prop :=
  ∃ B : LinearMap.BilinForm k V, B ≠ 0 ∧ IsInvariantBilin ρ B ∧ ∀ v w, B v w = -B w v

/-- A representation is of complex (non-self-dual) type if it admits no nonzero
`G`-invariant bilinear form. -/
def IsComplexRep (ρ : Representation k G V) : Prop :=
  ∀ B : LinearMap.BilinForm k V, IsInvariantBilin ρ B → B = 0

/-- The Frobenius-Schur indicator `ν₂(ρ) = |G|⁻¹ ∑_{g ∈ G} χ_ρ(g²)`. -/
noncomputable def frobeniusSchurIndicator [Fintype G] [FiniteDimensional k V]
    (ρ : Representation k G V) : k :=
  (Nat.card G : k)⁻¹ * ∑ g : G, ρ.character (g * g)

end BilinearForms

section ConjugacyAndSystems

/-- A conjugacy class `c` of `G` is real (ambivalent) if `g` is conjugate to `g⁻¹` for `g ∈ c`. -/
def IsRealConjClass {G : Type v} [Group G] (c : ConjClasses G) : Prop :=
  ∃ g : G, ConjClasses.mk g = c ∧ ConjClasses.mk g⁻¹ = c

/-- The number of real conjugacy classes of a finite group `G`. -/
noncomputable def realConjClassCount (G : Type v) [Group G] : Nat :=
  Nat.card {c : ConjClasses G // IsRealConjClass c}

/-- The cardinality of a conjugacy class `c` in `G`. -/
noncomputable def conjClassCard (G : Type v) [Group G] (c : ConjClasses G) : Nat :=
  Nat.card {g : G // ConjClasses.mk g = c}

/-- The number of elements `g ∈ G` satisfying `g² = 1` (involutions plus the identity). -/
noncomputable def involutionCount (G : Type v) [Group G] : Nat :=
  Nat.card {g : G // g * g = 1}

/-- A complete system of pairwise non-isomorphic finite-dimensional irreducible
representations of a finite group `G` over `k`. -/
structure CompleteIrrepSystem (k : Type u) (G : Type v)
    [Field k] [Group G] [Fintype G] where
  ι : Type v
  fintypeι : Fintype ι
  decEqι : DecidableEq ι
  V : ι → Type u
  addCommGroup : ∀ i, AddCommGroup (V i)
  module : ∀ i, Module k (V i)
  finDim : ∀ i, FiniteDimensional k (V i)
  rep : ∀ i, letI := addCommGroup i; letI := module i; Representation k G (V i)
  irred : ∀ i, letI := addCommGroup i; letI := module i; (rep i).IsIrreducible
  pairwise_noniso : ∀ i j,
    letI := addCommGroup i; letI := addCommGroup j; letI := module i; letI := module j
    Nonempty ((rep i).Equiv (rep j)) → i = j
  complete : ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k G W) [σ.IsIrreducible],
    ∃ i : ι, letI := addCommGroup i; letI := module i; Nonempty ((rep i).Equiv σ)

/-- Character of the `i`-th representation in a complete system. -/
noncomputable def systemChar {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) (i : S.ι) (g : G) : k :=
  letI := S.addCommGroup i
  letI := S.module i
  (S.rep i).character g

/-- Dimension of the `i`-th representation in a complete system. -/
noncomputable def systemDim {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) (i : S.ι) : Nat :=
  letI := S.addCommGroup i
  letI := S.module i
  Module.finrank k (S.V i)

/-- Frobenius-Schur indicator of the `i`-th representation in a complete system. -/
noncomputable def systemFSIndicator {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) (i : S.ι) : k :=
  letI := S.addCommGroup i
  letI := S.module i
  letI := S.finDim i
  frobeniusSchurIndicator (S.rep i)

/-- Number of orthogonal irreducible representations in a complete system. -/
noncomputable def orthCount {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) : Nat :=
  Nat.card {i : S.ι // letI := S.addCommGroup i; letI := S.module i; IsOrthogonalRep (S.rep i)}

/-- Number of quaternionic irreducible representations in a complete system. -/
noncomputable def quatCount {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) : Nat :=
  Nat.card {i : S.ι // letI := S.addCommGroup i; letI := S.module i; IsQuaternionicRep (S.rep i)}

/-- Number of complex (non-self-dual) irreducible representations in a complete system. -/
noncomputable def complexCount {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
    (S : CompleteIrrepSystem k G) : Nat :=
  Nat.card {i : S.ι // letI := S.addCommGroup i; letI := S.module i; IsComplexRep (S.rep i)}

/-- Two finite groups with complete irrep systems have isomorphic character tables
(preserving conjugacy class cardinalities and the inversion map `C ↦ C⁻¹`). -/
def HasIsomorphicCharacterTable {k : Type u} {G₁ G₂ : Type v}
    [Field k] [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    (S₁ : CompleteIrrepSystem k G₁) (S₂ : CompleteIrrepSystem k G₂) : Prop :=
  ∃ (φ_cl : ConjClasses G₁ ≃ ConjClasses G₂) (φ_irr : S₁.ι ≃ S₂.ι),
    (∀ c : ConjClasses G₁, conjClassCard G₁ c = conjClassCard G₂ (φ_cl c)) ∧
    (∀ (g₁ : G₁) (g₂ : G₂),
      φ_cl (ConjClasses.mk g₁) = ConjClasses.mk g₂ →
      φ_cl (ConjClasses.mk g₁⁻¹) = ConjClasses.mk g₂⁻¹) ∧
    (∀ (i : S₁.ι) (g₁ : G₁) (g₂ : G₂),
      φ_cl (ConjClasses.mk g₁) = ConjClasses.mk g₂ →
      systemChar S₁ i g₁ = systemChar S₂ (φ_irr i) g₂)

end ConjugacyAndSystems

/-- Complete character-theoretic characterization of quaternionic representations of
finite groups over any algebraically closed field `k` of characteristic zero:
1. Frobenius-Schur indicator formula and irreducible trichotomy, plus vanishing for
   abelian and odd-order groups;
2. Brauer's Permutation Lemma (`N_orth + N_quat = N_real_cl`), weighted involution
   identity, and exact quaternionic count formula via the squaring map `g ↦ g²`;
3. Sharp obstruction showing that the character table together with conjugacy class
   cardinalities and the inversion map does not determine the number of quaternionic
   irreps (`D₈` vs. `Q₈`). -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      -- Part 1: Frobenius-Schur classification for arbitrary finite groups
      (∀ (G : Type v) [Group G] [Fintype G]
          (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
          (ρ : Representation k G V),
        frobeniusSchurIndicator ρ =
          (Module.finrank k (invSymBilinSubmodule ρ) : k) -
          (Module.finrank k (invAltBilinSubmodule ρ) : k)) ∧
      (∀ (G : Type v) [Group G] [Fintype G]
          (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
          (ρ : Representation k G V) [ρ.IsIrreducible],
        (frobeniusSchurIndicator ρ = 1 ∨
          frobeniusSchurIndicator ρ = 0 ∨
          frobeniusSchurIndicator ρ = -1) ∧
        (frobeniusSchurIndicator ρ = 1 ↔ IsOrthogonalRep ρ) ∧
        (frobeniusSchurIndicator ρ = -1 ↔ IsQuaternionicRep ρ) ∧
        (frobeniusSchurIndicator ρ = 0 ↔ IsComplexRep ρ) ∧
        Module.finrank k (invBilinSubmodule ρ) ≤ 1) ∧
      (∀ (G : Type v) [CommGroup G] [Fintype G]
          (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
          (ρ : Representation k G V) [ρ.IsIrreducible],
        ¬ IsQuaternionicRep ρ) ∧
      (∀ (G : Type v) [Group G] [Fintype G]
          (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
          (ρ : Representation k G V) [ρ.IsIrreducible],
        Odd (Fintype.card G) → ¬ IsQuaternionicRep ρ) ∧
      -- Part 2: Brauer's Permutation Lemma, involution identity, and exact quaternionic count
      (∀ (G : Type v) [Group G] [Fintype G] (S : CompleteIrrepSystem k G),
        letI := S.fintypeι
        orthCount S + quatCount S + complexCount S = Fintype.card S.ι ∧
        Fintype.card S.ι = Nat.card (ConjClasses G) ∧
        orthCount S + quatCount S = realConjClassCount G ∧
        (∑ i : S.ι, systemFSIndicator S i * (systemDim S i : k) =
          (involutionCount G : k)) ∧
        ((2 * quatCount S : k) =
          (realConjClassCount G : k) -
          (Nat.card G : k)⁻¹ * ∑ g : G, ∑ i : S.ι, systemChar S i (g * g))) ∧
      -- Part 3: Character-table-equivalence obstruction (D₈ vs. Q₈)
      (∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Fintype G₁) (_ : Group G₂) (_ : Fintype G₂)
          (S₁ : CompleteIrrepSystem k G₁) (S₂ : CompleteIrrepSystem k G₂),
        Fintype.card G₁ = 8 ∧ Fintype.card G₂ = 8 ∧
        realConjClassCount G₁ = 5 ∧ realConjClassCount G₂ = 5 ∧
        HasIsomorphicCharacterTable S₁ S₂ ∧
        quatCount S₁ = 0 ∧ quatCount S₂ = 1) := by
  sorry

end OMA.S_mo_260117
