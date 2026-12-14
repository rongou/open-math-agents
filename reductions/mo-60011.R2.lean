import OMAStatements.S_mo_60011
import Mathlib

/-!
# Trees in groups of exponential growth: Følner amenability dichotomy

-- Credit: @bigdegenenergy

We reduce MathOverflow 60011 along the classical amenability dichotomy via Følner's criterion:

* `H1` (provable special case — Benjamini–Schramm for non-amenable groups): every finitely
  generated group `G` admitting a finite subset `K` and `ε > 0` with uniform right product
  expansion `(1 + ε) * |F| ≤ |F * K|` for all finite `F ⊆ G` has a finite generating set `S`
  whose Cayley graph `Cay(G, S)` contains a binary tree.
* `H2` (complementary open case — amenable groups of exponential growth): every finitely
  generated group `G` of exponential growth satisfying Følner's right-invariance criterion
  (for every finite `K ⊆ G` and `ε > 0`, some nonempty finite `F ⊆ G` satisfies
  `|(F * {k}) \ F| < ε * |F|` for all `k ∈ K`) has a finite generating set `S` whose Cayley
  graph `Cay(G, S)` contains a binary tree.

We prove `not_foelner_iff_expansion`, establishing that failure of Følner's criterion is
equivalent to uniform right product expansion (so the two group classes are disjoint and
exhaustive), and deduce `main` from `H1` and `H2`.
-/

namespace OMA.R_mo_60011_R2

open OMA.S_mo_60011
open scoped Pointwise

/-- Special case 1 (Benjamini–Schramm, non-amenable groups): every finitely generated group
satisfying uniform right product expansion admits a finite generating set whose Cayley graph
contains a binary tree. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G →
    (∃ K : Finset G, ∃ ε : ℝ, 0 < ε ∧
      ∀ F : Finset G, (1 + ε) * (F.card : ℝ) ≤ (((F : Set G) * (K : Set G)).ncard : ℝ)) →
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ContainsBinaryTree (S : Set G)

/-- Complementary open case 2 (amenable groups of exponential growth): every finitely generated
group of exponential growth satisfying Følner's invariant-set criterion admits a finite generating
set whose Cayley graph contains a binary tree. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → ExponentialGrowth G →
    (∀ (K : Finset G) (ε : ℝ), 0 < ε →
      ∃ F : Finset G, F.Nonempty ∧
        ∀ k ∈ K, ((((F : Set G) * ({k} : Set G)) \ (F : Set G)).ncard : ℝ) < ε * (F.card : ℝ)) →
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ContainsBinaryTree (S : Set G)

/-- Failure of Følner's right-invariance criterion implies uniform right product expansion by
adjoining `1` to a witnessing finite set `K₀`. -/
lemma expansion_of_not_foelner {G : Type} [Group G]
    (h : ¬ ∀ (K : Finset G) (ε : ℝ), 0 < ε →
      ∃ F : Finset G, F.Nonempty ∧
        ∀ k ∈ K, ((((F : Set G) * ({k} : Set G)) \ (F : Set G)).ncard : ℝ) < ε * (F.card : ℝ)) :
    ∃ K : Finset G, ∃ ε : ℝ, 0 < ε ∧
      ∀ F : Finset G, (1 + ε) * (F.card : ℝ) ≤ (((F : Set G) * (K : Set G)).ncard : ℝ) := by
  classical
  push_neg at h
  obtain ⟨K₀, ε, hε, hK₀⟩ := h
  refine ⟨insert 1 K₀, ε, hε, fun F => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp
  · obtain ⟨k, hk, hkbound⟩ := hK₀ F hFne
    set K : Finset G := insert 1 K₀
    set B : Set G := ((F : Set G) * ({k} : Set G)) \ (F : Set G)
    have hFK_fin : ((F : Set G) * (K : Set G)).Finite :=
      F.finite_toSet.mul K.finite_toSet
    have hF_sub : (F : Set G) ⊆ (F : Set G) * (K : Set G) := by
      intro x hx
      have h1 : (1 : G) ∈ (K : Set G) := by simp [K]
      simpa using Set.mul_mem_mul hx h1
    have hB_sub : B ⊆ (F : Set G) * (K : Set G) := by
      intro y hy
      have hkK : ({k} : Set G) ⊆ (K : Set G) := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        simp [K, hk]
      exact Set.mul_subset_mul_left hkK hy.1
    have hB_fin : B.Finite := hFK_fin.subset hB_sub
    have hdisj : Disjoint (F : Set G) B := disjoint_sdiff_self_right
    have hcard_nat : F.card + B.ncard ≤ ((F : Set G) * (K : Set G)).ncard := by
      calc F.card + B.ncard
        _ = (F : Set G).ncard + B.ncard := by rw [Set.ncard_coe_finset]
        _ = ((F : Set G) ∪ B).ncard :=
            (Set.ncard_union_eq hdisj F.finite_toSet hB_fin).symm
        _ ≤ ((F : Set G) * (K : Set G)).ncard :=
            Set.ncard_le_ncard (Set.union_subset hF_sub hB_sub) hFK_fin
    have hcard_real : (F.card : ℝ) + (B.ncard : ℝ) ≤ (((F : Set G) * (K : Set G)).ncard : ℝ) := by
      exact_mod_cast hcard_nat
    linarith

/-- Uniform right product expansion and Følner's right-invariance criterion are mutually
exclusive, so failure of Følner's criterion is equivalent to uniform right product expansion. -/
lemma not_foelner_iff_expansion {G : Type} [Group G] :
    (¬ ∀ (K : Finset G) (ε : ℝ), 0 < ε →
      ∃ F : Finset G, F.Nonempty ∧
        ∀ k ∈ K, ((((F : Set G) * ({k} : Set G)) \ (F : Set G)).ncard : ℝ) < ε * (F.card : ℝ)) ↔
    (∃ K : Finset G, ∃ ε : ℝ, 0 < ε ∧
      ∀ F : Finset G, (1 + ε) * (F.card : ℝ) ≤ (((F : Set G) * (K : Set G)).ncard : ℝ)) := by
  refine ⟨expansion_of_not_foelner, ?_⟩
  rintro ⟨K, ε, hε, hK⟩ hfoel
  classical
  have hKne : K.Nonempty := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · have h1 := hK {1}
      simp at h1
      linarith
    · exact hne
  have hKpos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hKne.card_pos
  obtain ⟨F, hFne, hFb⟩ := hfoel K (ε / (K.card : ℝ)) (div_pos hε hKpos)
  set D : G → Set G := fun k => ((F : Set G) * ({k} : Set G)) \ (F : Set G)
  have hsub : (F : Set G) * (K : Set G) ⊆ (F : Set G) ∪ ⋃ k ∈ K, D k := by
    rintro y ⟨x, hx, k, hk, rfl⟩
    by_cases hyF : x * k ∈ (F : Set G)
    · exact Or.inl hyF
    · exact Or.inr (Set.mem_biUnion hk ⟨Set.mul_mem_mul hx (Set.mem_singleton k), hyF⟩)
  have hD_fin : ∀ k, (D k).Finite := fun k =>
    (F.finite_toSet.mul (Set.finite_singleton k)).diff
  have hunion_fin : ((F : Set G) ∪ ⋃ k ∈ K, D k).Finite :=
    F.finite_toSet.union (K.finite_toSet.biUnion fun k _ => hD_fin k)
  have hcard_nat : ((F : Set G) * (K : Set G)).ncard ≤ F.card + ∑ k ∈ K, (D k).ncard := by
    calc ((F : Set G) * (K : Set G)).ncard
      _ ≤ ((F : Set G) ∪ ⋃ k ∈ K, D k).ncard := Set.ncard_le_ncard hsub hunion_fin
      _ ≤ (F : Set G).ncard + (⋃ k ∈ K, D k).ncard := Set.ncard_union_le _ _
      _ = F.card + (⋃ k ∈ K, D k).ncard := by rw [Set.ncard_coe_finset]
      _ ≤ F.card + ∑ k ∈ K, (D k).ncard :=
          Nat.add_le_add_left (Finset.set_ncard_biUnion_le K D) _
  have hcard_real :
      (((F : Set G) * (K : Set G)).ncard : ℝ) ≤ (F.card : ℝ) + ∑ k ∈ K, ((D k).ncard : ℝ) := by
    exact_mod_cast hcard_nat
  have hsum_lt :
      ∑ k ∈ K, ((D k).ncard : ℝ) < ∑ _k ∈ K, (ε / (K.card : ℝ)) * (F.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hKne fun k hk => hFb k hk
  have hsum_eq :
      ∑ _k ∈ K, (ε / (K.card : ℝ)) * (F.card : ℝ) = ε * (F.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hKpos)]
  have hlow := hK F
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_60011.main := by
  intro h1 h2 G _ hfg hexp
  by_cases hfoel :
      ∀ (K : Finset G) (ε : ℝ), 0 < ε →
        ∃ F : Finset G, F.Nonempty ∧
          ∀ k ∈ K, ((((F : Set G) * ({k} : Set G)) \ (F : Set G)).ncard : ℝ) < ε * (F.card : ℝ)
  · exact h2 G hfg hexp hfoel
  · exact h1 G hfg (not_foelner_iff_expansion.mp hfoel)

end OMA.R_mo_60011_R2
