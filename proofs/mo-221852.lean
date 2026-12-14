import OMAStatements.S_mo_221852

namespace OMA.S_mo_221852

open Finset

end OMA.S_mo_221852

open OMA.S_mo_221852 Finset

theorem OMA.solution : type_of% @OMA.S_mo_221852.main := by
  intro m n S
  have enc : ∀ C, Cover S C → ∃ p, Visits (groups S) p ∧ p.length - 1 = C.card := by
    intro C hc
    refine ⟨none :: C.toList.map some, ⟨?_, ?_⟩, by simp⟩
    · exact List.nodup_cons.mpr ⟨by simp, C.nodup_toList.map (Option.some_injective _)⟩
    · rintro (_ | i)
      · exact ⟨none, by simp, by simp [groups]⟩
      obtain ⟨j,hj,hij⟩ := hc i
      exact ⟨some j, by simp [hj], by simp [groups,hij]⟩
  have dec : ∀ p, Visits (groups S) p →
      Cover S (decode p) ∧ (decode p).card ≤ p.length - 1 := by
    intro p hp
    constructor
    · intro i
      obtain ⟨v,hv,hg⟩ := hp.2 (some i)
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
      exact ⟨j, by simp [decode, hv], (mem_filter.mp hj).2⟩
    · obtain ⟨v,hv,hg⟩ := hp.2 none
      have e : v = none := mem_singleton.mp hg
      subst v
      have h : (decode p).card ≤ (p.toFinset.erase none).card := by
        apply card_le_card_of_injOn some
        · intro j hj
          exact mem_erase.mpr ⟨by simp, List.mem_toFinset.mpr (mem_filter.mp hj).2⟩
        · exact (Option.some_injective _).injOn
      rwa [card_erase_of_mem (List.mem_toFinset.mpr hv), List.toFinset_card_of_nodup hp.1] at h
  refine ⟨enc, dec, ?_⟩
  intro r p hp hr
  refine ⟨(dec p hp).1, ?_⟩
  intro C hc
  obtain ⟨q,hq,e⟩ := enc C hc
  rw [← e]
  exact (dec p hp).2.trans (hr q hq)
