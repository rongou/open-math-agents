import OMAStatements.S_mo_202780
import Mathlib

open OMA.S_mo_202780
open scoped Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202780.main) := by
  intro h
  have hcont : ContinuousConstSMul (Equiv.Perm Bool) Bool :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  have hprim : TopPrimitive (Equiv.Perm Bool) Bool := by
    rintro P ⟨hop, hdisj, -, -⟩ ⟨hcard, hns⟩
    push Not at hns
    obtain ⟨U, hU, hUs⟩ := hns
    obtain ⟨V, hV, hVU⟩ : ∃ V ∈ P, V ≠ U := by
      by_contra hc
      push Not at hc
      have : P ⊆ {U} := fun V hV => hc V hV
      have := (Set.encard_le_encard this).trans_eq (Set.encard_singleton U)
      exact absurd hcard (not_lt.2 this)
    obtain ⟨y, hy⟩ := (hop V hV).2
    have hyU : y ∉ U := fun hyU =>
      Set.disjoint_left.1 (hdisj hV hU hVU) hy hyU
    refine hUs (!y) (Set.ext fun z => ?_)
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hz
      cases y <;> cases z <;> simp_all
    · rintro rfl
      obtain ⟨x, hx⟩ := (hop U hU).2
      cases x <;> cases y <;> simp_all
  obtain ⟨-, h2⟩ := (h (Equiv.Perm Bool) Bool).1 hprim
  obtain ⟨g, hne, hint⟩ := h2 {true} (isOpen_discrete _) (Set.singleton_nonempty _)
  rw [Set.smul_set_singleton] at hne hint
  obtain ⟨z, hz1, hz2⟩ := hint
  simp only [Set.mem_singleton_iff] at hz1 hz2
  subst hz2
  exact hne (by rw [← hz1])
