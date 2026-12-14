import OMAReductions.R_Erdos10_erdos_10_R1
open Multiset

-- READY step Erdos10.erdos_10.R1.H1 | PR 73836 | by LD (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1.H1 := by
  rintro ⟨k, N, hN⟩
  refine ⟨k + 1, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with he | ho
  · have ho' : Odd (n - 1) := by
      obtain ⟨r, hr⟩ := he
      exact ⟨r - 1, by omega⟩
    obtain ⟨p, hp, S, hS, heq⟩ := hN (n - 1) (by omega) ho'
    refine ⟨p, S.val + {0}, hp, ?_, ?_⟩
    · rw [card_add, Finset.card_val, card_singleton]
      omega
    · rw [map_add, sum_add, map_singleton, sum_singleton,
        ← Finset.sum_eq_multiset_sum]
      simp only [pow_zero]
      omega
  · obtain ⟨p, hp, S, hS, heq⟩ := hN n (by omega) ho
    refine ⟨p, S.val, hp, ?_, ?_⟩
    · rw [Finset.card_val]
      omega
    · rw [← Finset.sum_eq_multiset_sum]
      omega
