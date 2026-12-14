import OMAReductions.R_oeis_a373613_R1_H2_R1
import Mathlib

namespace L22A373613

open Finset

theorem subset_sums (s : Finset ℕ) :
    (∀ d ∈ s, d ≤ 1 + ∑ e ∈ s.filter (fun e => e < d), e) →
    ∀ m, m ≤ ∑ e ∈ s, e → ∃ t ⊆ s, ∑ e ∈ t, e = m := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro _ m hm
    refine ⟨∅, empty_subset _, ?_⟩
    rw [sum_empty] at hm ⊢
    omega
  | insert a s hlt ih =>
    intro hyp m hm
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hyp' : ∀ d ∈ s, d ≤ 1 + ∑ e ∈ s.filter (fun e => e < d), e := by
      intro d hd
      have h1 := hyp d (mem_insert_of_mem hd)
      have hda : d < a := hlt d hd
      have hf : (insert a s).filter (fun e => e < d) = s.filter (fun e => e < d) := by
        ext x
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxd⟩
          · omega
          · exact ⟨hx, hxd⟩
        · rintro ⟨hx, hxd⟩
          exact ⟨Or.inr hx, hxd⟩
      rwa [hf] at h1
    have hA := hyp a (mem_insert_self a s)
    have hf : (insert a s).filter (fun e => e < a) = s := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxa⟩
        · omega
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hlt x hx⟩
    rw [hf] at hA
    rw [sum_insert ha] at hm
    by_cases hms : m ≤ ∑ e ∈ s, e
    · obtain ⟨t, ht, hsum⟩ := ih hyp' m hms
      exact ⟨t, ht.trans (subset_insert a s), hsum⟩
    · obtain ⟨t, ht, hsum⟩ := ih hyp' (m - a) (by omega)
      refine ⟨insert a t, insert_subset_insert a ht, ?_⟩
      rw [sum_insert (fun h => ha (ht h)), hsum]
      omega

end L22A373613

theorem OMA.solution : OMA.R_oeis_a373613_R1_H2_R1.H1 := by
  intro p hp hyp
  refine And.intro hp (fun m hm => ?_)
  apply L22A373613.subset_sums p.divisors hyp m
  have hmem : p ∈ p.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hp.ne'⟩
  have : p ≤ ∑ e ∈ p.divisors, e :=
    Finset.single_le_sum (fun i _ => Nat.zero_le i) hmem
  omega
