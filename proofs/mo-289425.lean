import OMAStatements.S_mo_289425

-- Shorter proof by @gearashi, using the original counterexample on main.
-- The graph consists of the join of two five-cycles and a disjoint K₆,₆.
namespace GraphColoringWitness

open SimpleGraph Finset

private def edges (i j : Fin 22) : Prop :=
  (i.val < 10 ∧ j.val < 10 ∧
    (i.val / 5 < j.val / 5 ∨
      (i.val / 5 = j.val / 5 ∧ (i.val + 1) % 5 = j.val % 5))) ∨
  (10 ≤ i.val ∧ i.val < 16 ∧ 16 ≤ j.val)

private instance : DecidableRel edges := fun _ _ => by unfold edges; infer_instance
private abbrev G := SimpleGraph.fromRel edges

-- A five-clique would give a four-clique in the neighborhood of each of its vertices.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem no_clique : G.CliqueFree 5 := by
  have localBound : ∀ v : Fin 22, ((G.neighborFinset v).powersetCard 4).filter
      (fun t : Finset (Fin 22) => G.IsClique (t : Set (Fin 22))) = ∅ := by decide +kernel
  intro s hs
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < s.card by rw [hs.card_eq]; decide)
  have erased := hs.erase_of_mem hv
  have sub : s.erase v ⊆ G.neighborFinset v := fun w hw =>
    (G.mem_neighborFinset v w).mpr (hs.isClique hv (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)
  have mem : s.erase v ∈ ((G.neighborFinset v).powersetCard 4).filter
      (fun t : Finset (Fin 22) => G.IsClique (t : Set (Fin 22))) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub, erased.card_eq⟩, erased.isClique⟩
  exact notMem_empty _ (localBound v ▸ mem)

private def first (i : Fin 5) : Fin 22 := ⟨i.val, by omega⟩
private def second (i : Fin 5) : Fin 22 := ⟨i.val + 5, by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem not_colorable : ¬ G.Colorable 5 := by
  rintro ⟨c⟩
  have cycle : ∀ f : Fin 5 → Fin 5, (∀ i, f i ≠ f (i + 1)) → 3 ≤ (univ.image f).card := by
    decide +kernel
  have edges₁ : ∀ i, G.Adj (first i) (first (i+1)) := by decide
  have edges₂ : ∀ i, G.Adj (second i) (second (i+1)) := by decide
  have joined : ∀ i j, G.Adj (first i) (second j) := by decide
  have left := cycle (c ∘ first) fun i => c.valid (edges₁ i)
  have right := cycle (c ∘ second) fun i => c.valid (edges₂ i)
  have dis : Disjoint (univ.image (c ∘ first)) (univ.image (c ∘ second)) := by
    apply Finset.disjoint_left.mpr
    rintro z hz hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨j, _, eq⟩ := mem_image.mp hw
    exact c.valid (joined i j) eq.symm
  have bound := card_le_univ (univ.image (c ∘ first) ∪ univ.image (c ∘ second))
  rw [card_union_of_disjoint dis, Fintype.card_fin] at bound
  omega

end GraphColoringWitness

open GraphColoringWitness in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289425.main) := by
  intro h
  exact not_colorable (h 5 (Fin 22) G (by decide +kernel) (by decide +kernel) no_clique)
