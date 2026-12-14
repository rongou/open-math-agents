import OMAStatements.S_mo_130120
import Mathlib
-- Problem: mo-130120, is there f(N) such that in every bipartite graph (V1, V2) in which each
-- vertex of V1 has between 2 and N neighbours, V2 can be coloured with f(N) colours so that
-- every vertex of V1 sees two colours?
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Shortening: use the nontrivial-type witness and pair-cardinality APIs directly.
--
-- No, already for N = 2. Let V2 have t = f(2) + 2 vertices and let V1 be the set of ordered
-- pairs of distinct vertices of V2, each joined to its two entries. Every vertex of V1 has
-- exactly 2 neighbours and every vertex of V2 has a neighbour. A colouring with f(2) < t
-- colours gives two distinct vertices a, b the same colour, and then the pair (a, b) sees only
-- one colour. (This is the statement that complete graphs have unbounded chromatic number.)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130120.main) := by
  rintro ⟨f, hf⟩
  let V1 := {p : Fin (f 2 + 2) × Fin (f 2 + 2) // p.1 ≠ p.2}
  have h1 : ∀ v : V1,
      2 ≤ {w : Fin (f 2 + 2) | w = v.1.1 ∨ w = v.1.2}.ncard ∧
        {w : Fin (f 2 + 2) | w = v.1.1 ∨ w = v.1.2}.ncard ≤ 2 := by
    intro v
    have hcard := Set.ncard_pair v.2
    exact ⟨hcard.ge, hcard.le⟩
  have h2 : ∀ w : Fin (f 2 + 2),
      ∃ v : V1, w = v.1.1 ∨ w = v.1.2 := by
    intro w
    obtain ⟨u, hu⟩ := exists_ne w
    exact ⟨⟨(w, u), hu.symm⟩, Or.inl rfl⟩
  obtain ⟨c, hc⟩ := hf 2 V1 (Fin (f 2 + 2))
    (fun v w => w = v.1.1 ∨ w = v.1.2) h1 h2
  obtain ⟨a, b, hab, hcab⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  obtain ⟨w, w', hw, hw', hne⟩ := hc ⟨(a, b), hab⟩
  grind

