import OMAStatements.S_mo_448036
import Mathlib

open scoped Pointwise

/-- The closure of `{0}` is an ideal, hence `⊥` or `⊤`. If it is `⊥`, `{0}` is closed and the
additive topological group is Hausdorff; if it is `⊤`, any two points are inseparable, so the
topology is indiscrete. An indiscrete field is not Hausdorff since `0 ≠ 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_448036.main := by
  intro K _ _ _
  constructor
  · intro hT hI
    haveI := hT
    haveI := hI
    exact zero_ne_one ((Inseparable.all (0 : K) 1).eq)
  · intro hI
    rcases Ideal.eq_bot_or_top (⊥ : Ideal K).closure with h | h
    · rw [IsTopologicalAddGroup.t2Space_iff_zero_closed]
      have : closure ((⊥ : Ideal K) : Set K) = ({0} : Set K) := by
        rw [← Ideal.coe_closure, h]; rfl
      rw [← closure_eq_iff_isClosed]
      simpa using this
    · exfalso
      apply hI
      refine IndiscreteTopology.of_forall_inseparable fun x y => ?_
      rw [addGroup_inseparable_iff]
      have : closure ((⊥ : Ideal K) : Set K) = Set.univ := by
        rw [← Ideal.coe_closure, h]; rfl
      have e : ((⊥ : Ideal K) : Set K) = (0 : Set K) := by
        ext z; simp
      rw [e] at this
      rw [this]; trivial
