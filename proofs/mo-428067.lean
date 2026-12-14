import OMAStatements.S_mo_428067
import Mathlib

-- Problem mo-428067: in a finite group in which every element satisfies g^p = 1 (p prime), the set of power
-- neighbours of a (the b with b in <a> or a in <b>) is the whole group when a = 1 and has p elements otherwise.
-- Upstream: statements/mo-428067.lean (declaration OMA.S_mo_428067.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Proof. If a = 1 then 1 lies in every <b>, so every b is a neighbour. If a != 1, every element b != 1 has
-- order p, so <a> and <b> have p elements. If a is in <b> then b != 1 and <a> is contained in <b>, hence
-- <a> = <b> and b is in <a>. So the neighbours of a are exactly the p elements of <a>.

open OMA.S_mo_428067

theorem OMA.solution : type_of% @OMA.S_mo_428067.main := by
  intro G _ _ p hp hexp a
  haveI : Fact p.Prime := ⟨hp⟩
  have hord : ∀ g : G, g ≠ 1 → orderOf g = p := fun g hg => orderOf_eq_prime (hexp g) hg
  constructor
  · rintro rfl
    have h : powerNeighbors (1 : G) = Set.univ := by
      ext b
      simp only [powerNeighbors, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact Or.inr (Subgroup.one_mem _)
    rw [h, Set.ncard_univ]
  · intro ha
    have h : powerNeighbors a = (Subgroup.zpowers a : Set G) := by
      ext b
      simp only [powerNeighbors, Set.mem_setOf_eq, SetLike.mem_coe]
      constructor
      · rintro (h | h)
        · exact h
        · have hb : b ≠ 1 := by
            rintro rfl
            rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at h
            exact ha h
          rw [Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h)
            (by rw [Nat.card_zpowers, Nat.card_zpowers, hord a ha, hord b hb])]
          exact Subgroup.mem_zpowers b
      · intro h
        exact Or.inl h
    rw [h, ← Nat.card_coe_set_eq]
    exact (Nat.card_zpowers a).trans (hord a ha)

