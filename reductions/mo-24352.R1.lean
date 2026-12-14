import OMAStatements.S_mo_24352

/-!
# Reduction of MathOverflow 24352 (Cutting convex sets)

-- Credit: @bigdegenenergy

We reduce `OMA.S_mo_24352.main` (fair convex `n`-partitions of arbitrary bounded convex planar sets
with nonempty interior into pieces of equal area and equal circumference) to two clean hypotheses
on **compact** convex planar bodies with nonempty interior:

* `H1`: the classical `n = 2` bisection theorem (Nandakumar–Ramana Rao, 2012) for compact convex
  planar bodies with nonempty interior.
* `H2`: the complementary `n ≥ 3` fair convex partition problem for compact convex planar bodies
  with nonempty interior.

In this file we prove:
1. Any fair convex `n`-partition of `closure C` restricts via `Q i := Q' i ∩ C` to a fair convex
   `n`-partition of `C` itself, preserving convexity, disjoint interiors, union, Lebesgue area
   (via `Convex.addHaar_frontier`), and 1-dimensional Hausdorff circumference (showing each piece
   has nonempty interior via `IsOpen.measure_ne_zero`, then `frontier (Q' i ∩ C) = frontier (Q' i)`
   via `Convex.interior_closure_eq_interior_of_nonempty_interior` and
   `Convex.closure_interior_eq_closure_of_nonempty_interior`).
2. Combining the `n = 1` base case, `H1` (`n = 2`), and `H2` (`n ≥ 3`) on the compact convex body
   `closure C` yields `OMA.S_mo_24352.main` for all `n ≥ 1` and all bounded convex planar sets `C`
   with nonempty interior.
-/

namespace OMA.R_mo_24352_R1

/-- Special case `n = 2` (Nandakumar–Ramana Rao bisection theorem) for compact convex planar
bodies: every compact convex subset of the Euclidean plane with nonempty interior can be split
into two convex pieces with disjoint interiors, union equal to the body, equal area, and equal
circumference. -/
def H1 : Prop :=
  ∀ C : Set OMA.S_mo_24352.Plane,
    Convex ℝ C → IsCompact C → (interior C).Nonempty →
      ∃ Q₁ Q₂ : Set OMA.S_mo_24352.Plane,
        Convex ℝ Q₁ ∧ Convex ℝ Q₂ ∧
        Disjoint (interior Q₁) (interior Q₂) ∧
        Q₁ ∪ Q₂ = C ∧
        MeasureTheory.volume Q₁ = MeasureTheory.volume Q₂ ∧
        OMA.S_mo_24352.circumference Q₁ = OMA.S_mo_24352.circumference Q₂

/-- Complementary case `n ≥ 3` for compact convex planar bodies: every compact convex subset of
the Euclidean plane with nonempty interior can be partitioned into `n ≥ 3` convex pieces with
pairwise disjoint interiors, union equal to the body, equal area, and equal circumference. -/
def H2 : Prop :=
  ∀ C : Set OMA.S_mo_24352.Plane,
    Convex ℝ C → IsCompact C → (interior C).Nonempty →
      ∀ n : ℕ, 3 ≤ n →
        ∃ Q : Fin n → Set OMA.S_mo_24352.Plane,
          (∀ i : Fin n, Convex ℝ (Q i)) ∧
          (∀ i j : Fin n, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
          (⋃ i : Fin n, Q i) = C ∧
          (∀ i j : Fin n, MeasureTheory.volume (Q i) = MeasureTheory.volume (Q j)) ∧
          (∀ i j : Fin n, OMA.S_mo_24352.circumference (Q i) = OMA.S_mo_24352.circumference (Q j))

/-- A convex subset of the plane with nonzero Lebesgue area has nonempty interior. -/
lemma convex_interior_nonempty_of_volume_ne_zero
    {s : Set OMA.S_mo_24352.Plane} (hs : Convex ℝ s)
    (hvol : MeasureTheory.volume s ≠ 0) :
    (interior s).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  apply hvol
  have hsub : s ⊆ frontier s := by
    intro x hx
    rw [frontier, hemp, Set.sdiff_empty]
    exact subset_closure hx
  exact MeasureTheory.measure_mono_null hsub (hs.addHaar_frontier MeasureTheory.volume)

/-- Every piece in an equal-area finite convex cover of a planar set with nonempty interior has
nonempty interior. -/
lemma piece_interior_nonempty
    {K : Set OMA.S_mo_24352.Plane} (hne : (interior K).Nonempty)
    {n : ℕ} {Q : Fin n → Set OMA.S_mo_24352.Plane}
    (hconv : ∀ i : Fin n, Convex ℝ (Q i))
    (hunion : (⋃ i : Fin n, Q i) = K)
    (hvol : ∀ i j : Fin n, MeasureTheory.volume (Q i) = MeasureTheory.volume (Q j))
    (i : Fin n) :
    (interior (Q i)).Nonempty := by
  apply convex_interior_nonempty_of_volume_ne_zero (hconv i)
  intro h0
  have hall : ∀ j : Fin n, MeasureTheory.volume (Q j) = 0 := fun j => by
    rw [hvol j i, h0]
  have hK0 : MeasureTheory.volume K = 0 := by
    apply nonpos_iff_eq_zero.mp
    calc
      MeasureTheory.volume K = MeasureTheory.volume (⋃ j : Fin n, Q j) := by rw [← hunion]
      _ ≤ ∑ j : Fin n, MeasureTheory.volume (Q j) :=
        MeasureTheory.measure_iUnion_fintype_le MeasureTheory.volume Q
      _ = 0 := by simp [hall]
  have hint0 : MeasureTheory.volume (interior K) = 0 :=
    MeasureTheory.measure_mono_null interior_subset hK0
  exact isOpen_interior.measure_ne_zero MeasureTheory.volume hne hint0

/-- Intersecting a fair convex `n`-partition of `closure C` with `C` yields a fair convex
`n`-partition of `C`. -/
lemma restrict_partition_of_closure
    {C : Set OMA.S_mo_24352.Plane} (hC : Convex ℝ C) (hne : (interior C).Nonempty)
    {n : ℕ} {Q' : Fin n → Set OMA.S_mo_24352.Plane}
    (hconv : ∀ i : Fin n, Convex ℝ (Q' i))
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (interior (Q' i)) (interior (Q' j)))
    (hunion : (⋃ i : Fin n, Q' i) = closure C)
    (hvol : ∀ i j : Fin n, MeasureTheory.volume (Q' i) = MeasureTheory.volume (Q' j))
    (hcirc : ∀ i j : Fin n,
      OMA.S_mo_24352.circumference (Q' i) = OMA.S_mo_24352.circumference (Q' j)) :
    ∃ Q : Fin n → Set OMA.S_mo_24352.Plane,
      (∀ i : Fin n, Convex ℝ (Q i)) ∧
      (∀ i j : Fin n, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
      (⋃ i : Fin n, Q i) = C ∧
      (∀ i j : Fin n, MeasureTheory.volume (Q i) = MeasureTheory.volume (Q j)) ∧
      (∀ i j : Fin n,
        OMA.S_mo_24352.circumference (Q i) = OMA.S_mo_24352.circumference (Q j)) := by
  refine ⟨fun i => Q' i ∩ C, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hconv i).inter hC
  · intro i j hij
    exact (hdisj i j hij).mono
      (interior_mono Set.inter_subset_left) (interior_mono Set.inter_subset_left)
  · rw [← Set.iUnion_inter, hunion]
    exact Set.inter_eq_self_of_subset_right subset_closure
  · have hvol_eq : ∀ i : Fin n, MeasureTheory.volume (Q' i ∩ C) = MeasureTheory.volume (Q' i) := by
      intro i
      apply MeasureTheory.measure_eq_measure_of_null_sdiff Set.inter_subset_left
      have hsub_fr : Q' i \ (Q' i ∩ C) ⊆ frontier C := by
        intro x hx
        have hxQ : x ∈ Q' i := hx.1
        have hxC : x ∉ C := fun hc => hx.2 ⟨hxQ, hc⟩
        have hxcl : x ∈ closure C := by
          rw [← hunion]
          exact Set.mem_iUnion.mpr ⟨i, hxQ⟩
        exact ⟨hxcl, fun hxint => hxC (interior_subset hxint)⟩
      exact MeasureTheory.measure_mono_null hsub_fr (hC.addHaar_frontier MeasureTheory.volume)
    intro i j
    rw [hvol_eq i, hvol_eq j, hvol i j]
  · have hne_cl : (interior (closure C)).Nonempty := hne.mono (interior_mono subset_closure)
    have hfr_eq : ∀ i : Fin n, frontier (Q' i ∩ C) = frontier (Q' i) := by
      intro i
      have hne_i : (interior (Q' i)).Nonempty :=
        piece_interior_nonempty hne_cl hconv hunion hvol i
      have hQi_sub : Q' i ⊆ closure C := by
        rw [← hunion]
        exact Set.subset_iUnion Q' i
      have hint_sub_C : interior (Q' i) ⊆ C := by
        calc
          interior (Q' i) ⊆ interior (closure C) := interior_mono hQi_sub
          _ = interior C := hC.interior_closure_eq_interior_of_nonempty_interior hne
          _ ⊆ C := interior_subset
      have hint_sub : interior (Q' i) ⊆ Q' i ∩ C :=
        Set.subset_inter interior_subset hint_sub_C
      have hint_eq : interior (Q' i ∩ C) = interior (Q' i) :=
        le_antisymm (interior_mono Set.inter_subset_left)
          (by simpa [interior_interior] using interior_mono hint_sub)
      have hcl_eq : closure (Q' i ∩ C) = closure (Q' i) := by
        apply le_antisymm (closure_mono Set.inter_subset_left)
        rw [← (hconv i).closure_interior_eq_closure_of_nonempty_interior hne_i]
        exact closure_mono hint_sub
      simp only [frontier, hcl_eq, hint_eq]
    intro i j
    simp only [OMA.S_mo_24352.circumference, hfr_eq i, hfr_eq j]
    exact hcirc i j

/-- Fair convex `n`-partitions for compact convex planar bodies with nonempty interior follow for
all `n ≥ 1` from `H1` (`n = 2`) and `H2` (`n ≥ 3`). -/
lemma partition_compact (h1 : H1) (h2 : H2)
    {K : Set OMA.S_mo_24352.Plane} (hK : Convex ℝ K) (hcomp : IsCompact K)
    (hne : (interior K).Nonempty) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ Q : Fin n → Set OMA.S_mo_24352.Plane,
        (∀ i : Fin n, Convex ℝ (Q i)) ∧
        (∀ i j : Fin n, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
        (⋃ i : Fin n, Q i) = K ∧
        (∀ i j : Fin n, MeasureTheory.volume (Q i) = MeasureTheory.volume (Q j)) ∧
        (∀ i j : Fin n,
          OMA.S_mo_24352.circumference (Q i) = OMA.S_mo_24352.circumference (Q j)) := by
  intro n hn
  obtain rfl | rfl | hn3 : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · refine ⟨fun _ => K, fun _ => hK, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
    · exact Set.iUnion_const K
  · obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hdisj, hunion, hvol, hcirc⟩ := h1 K hK hcomp hne
    refine ⟨![Q₁, Q₂], ?_, ?_, ?_, ?_, ?_⟩
    · simp [Fin.forall_fin_two, hQ₁, hQ₂]
    · simp [Fin.forall_fin_two, hdisj, hdisj.symm]
    · rw [← hunion]
      ext x
      simp [Fin.exists_fin_two]
    · simp [Fin.forall_fin_two, hvol]
    · simp [Fin.forall_fin_two, hcirc]
  · exact h2 K hK hcomp hne n hn3

theorem main : H1 → H2 → type_of% @OMA.S_mo_24352.main := by
  intro h1 h2 C hC hbdd hne n hn
  have hcl_conv : Convex ℝ (closure C) := hC.closure
  have hcl_comp : IsCompact (closure C) := hbdd.isCompact_closure
  have hcl_ne : (interior (closure C)).Nonempty := hne.mono (interior_mono subset_closure)
  obtain ⟨Q', hconv, hdisj, hunion, hvol, hcirc⟩ :=
    partition_compact h1 h2 hcl_conv hcl_comp hcl_ne n hn
  exact restrict_partition_of_closure hC hne hconv hdisj hunion hvol hcirc

end OMA.R_mo_24352_R1
