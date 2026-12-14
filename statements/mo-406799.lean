import Mathlib.GroupTheory.PresentedGroup

namespace OMA.S_mo_406799

/-!
# HNN-Extension of the Orbifold Fundamental Group (MathOverflow 406799)

We formalize the affirmative answer to MathOverflow 406799: if `Γ` is the orbifold
fundamental group of a closed orientable 2-orbifold of genus `g = g' + 1 ≥ 1` with `k`
cone points of orders `m : Fin k → ℕ` (`2 ≤ m j`), then cutting along a non-separating
simple closed curve `γ` splits `Γ` as a genuine HNN extension of the fundamental group
`H = π₁ᵒʳᵇ(O \ γ)` of the cut orbifold, even when `Γ` has torsion:

1. **Higman–Neumann–Neumann embedding**: For any group `H`, subgroups `A, B ≤ H`, and
   isomorphism `φ : A ≃* B`, the canonical map `H →* HNNGroup H A B φ` is injective and
   conjugates `A` onto `B` via the stable letter `t`.
2. **Infinite-cyclic boundary subgroups**: In the cut-orbifold fundamental group
   `H = CutOrbifoldGroup g' k m`, both boundary loop elements `u = cutLeft g' k m` and
   `v = cutRight g' k m` have infinite order, yielding a canonical isomorphism
   `φ : Subgroup.closure {u} ≃* Subgroup.closure {v}` sending `u ↦ v`.
3. **HNN splitting of the orbifold fundamental group**: `OrbifoldGroup g' k m` is
   isomorphic to `HNNGroup (CutOrbifoldGroup g' k m) (Subgroup.closure {u}) (Subgroup.closure {v}) φ`
   intertwining the cut-orbifold inclusion and sending the dual loop `b₀` to the stable letter.
4. **Faithful embedding and exact cone-point torsion**: The cut-orbifold inclusion
   `cutToOrb : CutOrbifoldGroup g' k m →* OrbifoldGroup g' k m` is injective, and every
   cone generator `c_j` in `OrbifoldGroup g' k m` has exact finite order `m j`.
-/

/-- Generators of the closed orientable 2-orbifold fundamental group of genus `g' + 1`
with `k` cone points: handle `(a₀, b₀)` cut along `a₀`, remaining handles `(aᵢ, bᵢ)`,
and cone loops `cⱼ`. -/
inductive OrbGen (g' k : ℕ) : Type
  | a0 : OrbGen g' k
  | b0 : OrbGen g' k
  | a : Fin g' → OrbGen g' k
  | b : Fin g' → OrbGen g' k
  | c : Fin k → OrbGen g' k

/-- Generators of the cut-orbifold fundamental group `π₁ᵒʳᵇ(O \ γ)` obtained by cutting
along the non-separating curve `γ = a₀`. -/
inductive CutGen (g' k : ℕ) : Type
  | a0 : CutGen g' k
  | a : Fin g' → CutGen g' k
  | b : Fin g' → CutGen g' k
  | c : Fin k → CutGen g' k

/-- Group commutator `[x, y] = x * y * x⁻¹ * y⁻¹` in a free group. -/
def fgComm {α : Type*} (x y : FreeGroup α) : FreeGroup α :=
  x * y * x⁻¹ * y⁻¹

/-- Tail product `∏ᵢ [aᵢ, bᵢ] * ∏ⱼ cⱼ` in the free group on `OrbGen g' k`. -/
def orbTailWord (g' k : ℕ) : FreeGroup (OrbGen g' k) :=
  ((List.finRange g').map (fun i =>
      fgComm (FreeGroup.of (.a i)) (FreeGroup.of (.b i)))).prod *
  ((List.finRange k).map (fun j => FreeGroup.of (.c j))).prod

/-- Tail product `∏ᵢ [aᵢ, bᵢ] * ∏ⱼ cⱼ` in the free group on `CutGen g' k`. -/
def cutTailWord (g' k : ℕ) : FreeGroup (CutGen g' k) :=
  ((List.finRange g').map (fun i =>
      fgComm (FreeGroup.of (.a i)) (FreeGroup.of (.b i)))).prod *
  ((List.finRange k).map (fun j => FreeGroup.of (.c j))).prod

/-- Defining relators of the closed orientable 2-orbifold fundamental group
`⟨a₀, b₀, aᵢ, bᵢ, cⱼ | [a₀, b₀] ∏ [aᵢ, bᵢ] ∏ cⱼ = 1, cⱼ^{m j} = 1⟩`. -/
def orbRels (g' k : ℕ) (m : Fin k → ℕ) : Set (FreeGroup (OrbGen g' k)) :=
  { r | r = fgComm (FreeGroup.of .a0) (FreeGroup.of .b0) * orbTailWord g' k ∨
        ∃ j : Fin k, r = (FreeGroup.of (.c j)) ^ (m j) }

/-- Defining relators of the cut-orbifold fundamental group
`⟨a₀, aᵢ, bᵢ, cⱼ | cⱼ^{m j} = 1⟩`. -/
def cutRels (g' k : ℕ) (m : Fin k → ℕ) : Set (FreeGroup (CutGen g' k)) :=
  { r | ∃ j : Fin k, r = (FreeGroup.of (.c j)) ^ (m j) }

/-- The closed orientable 2-orbifold fundamental group `π₁ᵒʳᵇ(O_{g'+1; m})`. -/
abbrev OrbifoldGroup (g' k : ℕ) (m : Fin k → ℕ) : Type :=
  PresentedGroup (orbRels g' k m)

/-- The cut-orbifold fundamental group `π₁ᵒʳᵇ(O_{g'+1; m} \ γ)`. -/
abbrev CutOrbifoldGroup (g' k : ℕ) (m : Fin k → ℕ) : Type :=
  PresentedGroup (cutRels g' k m)

/-- First boundary curve `u = a₀⁻¹` in the cut-orbifold fundamental group. -/
def cutLeft (g' k : ℕ) (m : Fin k → ℕ) : CutOrbifoldGroup g' k m :=
  (PresentedGroup.of (rels := cutRels g' k m) .a0)⁻¹

/-- Second boundary curve `v = a₀⁻¹ * W⁻¹` in the cut-orbifold fundamental group,
where `W = ∏ᵢ [aᵢ, bᵢ] * ∏ⱼ cⱼ`. -/
def cutRight (g' k : ℕ) (m : Fin k → ℕ) : CutOrbifoldGroup g' k m :=
  (PresentedGroup.of (rels := cutRels g' k m) .a0)⁻¹ *
    (QuotientGroup.mk (cutTailWord g' k))⁻¹

/-- Canonical map on generators from the cut orbifold into the closed orbifold. -/
def cutToOrbGen {g' k : ℕ} : CutGen g' k → OrbGen g' k
  | .a0 => .a0
  | .a i => .a i
  | .b i => .b i
  | .c j => .c j

/-- Defining relators of the HNN extension `⟨H, t | h₁·h₂ = h₁h₂, t·a·t⁻¹ = φ(a)⟩`. -/
def hnnRels (H : Type*) [Group H] (A B : Subgroup H) (φ : A ≃* B) :
    Set (FreeGroup (Option H)) :=
  { r | (∃ h₁ h₂ : H,
          r = FreeGroup.of (some h₁) * FreeGroup.of (some h₂) *
              (FreeGroup.of (some (h₁ * h₂)))⁻¹) ∨
        (∃ a : A,
          r = FreeGroup.of none * FreeGroup.of (some a.1) *
              (FreeGroup.of none)⁻¹ * (FreeGroup.of (some (φ a).1))⁻¹) }

/-- The HNN extension of `H` along an isomorphism `φ : A ≃* B` of subgroups. -/
abbrev HNNGroup (H : Type*) [Group H] (A B : Subgroup H) (φ : A ≃* B) : Type _ :=
  PresentedGroup (hnnRels H A B φ)

/-- The stable letter `t` of `HNNGroup H A B φ`. -/
def hnnStable {H : Type*} [Group H] {A B : Subgroup H} (φ : A ≃* B) :
    HNNGroup H A B φ :=
  PresentedGroup.of none

/-- An element `x` of a group has infinite order. -/
def HasInfiniteOrder {G : Type*} [Group G] (x : G) : Prop :=
  ∀ n : ℤ, n ≠ 0 → x ^ n ≠ 1

/-- An element `x` of a group has exact finite order `d`. -/
def HasExactOrder {G : Type*} [Group G] (x : G) (d : ℕ) : Prop :=
  x ^ d = 1 ∧ ∀ r : ℕ, 0 < r → r < d → x ^ r ≠ 1

theorem main :
    (∀ (H : Type) [Group H] (A B : Subgroup H) (φ : A ≃* B),
      ∃ ι : H →* HNNGroup H A B φ,
        (∀ h : H, ι h = PresentedGroup.of (some h)) ∧
        Function.Injective ι ∧
        (∀ a : A, hnnStable φ * ι a.1 * (hnnStable φ)⁻¹ = ι (φ a).1)) ∧
    (∀ (g' k : ℕ) (m : Fin k → ℕ), (∀ j : Fin k, 2 ≤ m j) →
      let u := cutLeft g' k m
      let v := cutRight g' k m
      HasInfiniteOrder u ∧
      HasInfiniteOrder v ∧
      ∃ (φ : Subgroup.closure ({u} : Set (CutOrbifoldGroup g' k m)) ≃*
             Subgroup.closure ({v} : Set (CutOrbifoldGroup g' k m)))
        (cutToOrb : CutOrbifoldGroup g' k m →* OrbifoldGroup g' k m)
        (e : OrbifoldGroup g' k m ≃*
             HNNGroup (CutOrbifoldGroup g' k m)
               (Subgroup.closure {u}) (Subgroup.closure {v}) φ),
        (φ ⟨u, Subgroup.subset_closure rfl⟩).1 = v ∧
        (∀ x : CutGen g' k,
          cutToOrb (PresentedGroup.of x) = PresentedGroup.of (cutToOrbGen x)) ∧
        Function.Injective cutToOrb ∧
        (∀ h : CutOrbifoldGroup g' k m,
          e (cutToOrb h) = PresentedGroup.of (some h)) ∧
        e (PresentedGroup.of .b0) = hnnStable φ ∧
        (∀ j : Fin k,
          HasExactOrder (PresentedGroup.of (rels := orbRels g' k m) (.c j)) (m j))) := by
  sorry

end OMA.S_mo_406799
