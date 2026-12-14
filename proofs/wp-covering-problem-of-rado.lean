import OMAStatements.S_wp_covering_problem_of_rado

/-!
The statement asks only for the existence of a greatest guaranteed area. For a fixed finite
family, the best pairwise disjoint subfamily has a well-defined area `M family` (a maximum over
finitely many subfamilies), and `GuaranteedArea c` holds iff `c ≤ M family` for every family of
union area `1`. So the set of guaranteed areas is the closed ray below `inf M`, and its greatest
element is that infimum (the set of such families is nonempty: the unit square).
This proves existence only; it does not determine the value of Radó's constant.
-/

open OMA.S_wp_covering_problem_of_rado MeasureTheory

namespace Rado

open Classical in
/-- The best area achievable by a pairwise disjoint subfamily. -/
noncomputable def M (family : Finset Square) : ℝ :=
  (family.powerset.filter fun s : Finset Square =>
    (s : Set Square).Pairwise fun a b => Disjoint a.points b.points).sup'
    ⟨∅, by simp⟩ unionArea

theorem unionArea_empty : unionArea ∅ = 0 := by simp [unionArea]

theorem M_nonneg (family : Finset Square) : 0 ≤ M family := by
  classical
  have h : unionArea ∅ ≤ M family := Finset.le_sup' unionArea (by simp)
  rwa [unionArea_empty] at h

theorem G_iff (c : ℝ) :
    GuaranteedArea c ↔ ∀ family : Finset Square, unionArea family = 1 → c ≤ M family := by
  classical
  constructor
  · intro h F hF
    obtain ⟨sel, hs, hp, hc⟩ := h F hF
    exact hc.trans (Finset.le_sup' unionArea
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hp⟩))
  · intro h F hF
    obtain ⟨sel, hmem, heq⟩ := Finset.exists_mem_eq_sup'
      (s := F.powerset.filter fun s : Finset Square =>
        (s : Set Square).Pairwise fun a b => Disjoint a.points b.points) ⟨∅, by simp⟩ unionArea
    rw [Finset.mem_filter] at hmem
    refine ⟨sel, Finset.mem_powerset.mp hmem.1, hmem.2, ?_⟩
    simpa only [M, heq] using h F hF

def sq0 : Square := ⟨(0, 0), 1, one_pos⟩

theorem unit_area : unionArea {sq0} = 1 := by
  have key : volume ((Set.Icc (0 : ℝ) 1).prod (Set.Icc (0 : ℝ) 1)) = 1 := by
    change volume (_ ×ˢ _) = 1
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  simp [unionArea, Square.points, sq0, key]

end Rado

theorem OMA.solution : type_of% @OMA.S_wp_covering_problem_of_rado.main := by
  refine ⟨sInf (Rado.M '' {F | unionArea F = 1}), ?_, ?_⟩
  · show GuaranteedArea _
    rw [Rado.G_iff]
    intro F hF
    exact csInf_le ⟨0, by rintro _ ⟨F, _, rfl⟩; exact Rado.M_nonneg F⟩ ⟨F, hF, rfl⟩
  · intro c hc
    have hc' : GuaranteedArea c := hc
    rw [Rado.G_iff] at hc'
    exact le_csInf ⟨_, {Rado.sq0}, Rado.unit_area, rfl⟩
      (by rintro _ ⟨F, hF, rfl⟩; exact hc' F hF)

