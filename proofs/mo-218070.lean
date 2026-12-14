import OMAStatements.S_mo_218070
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  classical
  intro s k m l hl hls p hd hb hi
  constructor
  · have hp : Function.Injective p := by
      intro i j hij
      by_contra h
      exact hd i j h (by rw [hij])
    simpa using Fintype.card_le_of_injective p hp
  · let B (q : Fin m × Fin k) := (univ : Finset (Fin (s*k))).filter (fun x => p q.1 x = q.2)
    let A (q : Fin m × Fin k) := (B q).powersetCard (l+1)
    have dis : ∀ i ∈ (univ : Finset (Fin m × Fin k)), ∀ j ∈ univ, i ≠ j → Disjoint (A i) (A j) := by
      intro i _ j _ h
      apply Finset.disjoint_left.mpr
      intro t ht hu
      obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp ht
      obtain ⟨hs', _⟩ := Finset.mem_powersetCard.mp hu
      have eqs (x) (hx : x ∈ t) := And.intro (Finset.mem_filter.mp (hs hx)).2 (Finset.mem_filter.mp (hs' hx)).2
      by_cases e : i.1 = j.1
      · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
        obtain ⟨u,v⟩ := eqs x hx
        rw [e] at u
        exact h (Prod.ext e (u.symm.trans v))
      · have sub : t ⊆ univ.filter (fun x => p i.1 x = i.2 ∧ p j.1 x = j.2) := by
          intro x hx
          exact mem_filter.mpr ⟨mem_univ _, eqs x hx⟩
        have := card_le_card sub
        have := hi i.1 j.1 e i.2 j.2
        omega
    have sub : univ.biUnion A ⊆ (univ : Finset (Fin (s*k))).powersetCard (l+1) := by
      intro t ht
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp ht
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hq).2⟩
    have bound := card_le_card sub
    rw [card_biUnion (by simpa [Set.PairwiseDisjoint, Set.Pairwise] using dis)] at bound
    simpa [A, B, card_powersetCard, hb] using bound
