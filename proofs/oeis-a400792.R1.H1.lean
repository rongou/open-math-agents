import OMAReductions.R_oeis_a400792_R1
import Mathlib

-- Step oeis-a400792.R1.H1: hypothesis H1 of reduction oeis-a400792.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a400792


namespace OMA.AuxStep

open OMA.S_oeis_a400792

theorem exists_eligible (s : Finset ℕ) (h1 : 1 ∈ s) :
    ∃ k, eligible s k := by
  let n := s.sup id + 3
  let k := n.factorial
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hnk : n < k := Nat.lt_factorial_self hn
  have hlarge : ∀ x ∈ s, x < k := by
    intro x hx
    have hx' : x ≤ s.sup id := Finset.le_sup (f := id) hx
    dsimp [n] at hnk
    omega
  have hk1 : 1 < k := by omega
  have hg : good s k = 1 := by
    unfold good
    have hf : (s.filter fun x => x < k ∧ Nat.Coprime x k) = {1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, _, hc⟩
        have hx0 : 0 < x := by
          by_contra hh
          have : x = 0 := by omega
          subst x
          have : k = 1 := by simpa using hc
          omega
        have hx' : x ≤ s.sup id := Finset.le_sup (f := id) hx
        have hdiv : x ∣ k := Nat.dvd_factorial hx0 (by dsimp [n]; omega)
        have hself : Nat.Coprime x x := hc.of_dvd_right hdiv
        simpa using hself
      · rintro rfl
        exact ⟨h1, hk1, Nat.coprime_one_left k⟩
    rw [hf, Finset.card_singleton]
  have hb : bad s k = 0 := by
    unfold bad
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hs, hkx, _⟩ := Finset.mem_filter.mp hx
    exact (not_lt_of_ge (hlarge x hs).le) hkx
  refine ⟨k, ?_, ?_, ?_⟩
  · omega
  · intro hk
    exact (lt_irrefl k) (hlarge k hk)
  · rw [hg, hb]

theorem one_mem_seen (t : ℕ) : 1 ∈ seen t := by
  induction t with
  | zero => simp [seen]
  | succ t ih =>
    rw [seen]
    exact Finset.mem_insert_of_mem ih

theorem pick_eligible (t : ℕ) : eligible (seen t) (pick (seen t)) := by
  unfold pick
  exact Nat.sInf_mem (exists_eligible (seen t) (one_mem_seen t))

theorem mem_seen_of_le {i j : ℕ} (h : i ≤ j) : a i ∈ seen j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp [a, seen]
  | succ j ih =>
    by_cases hij : i ≤ j
    · rw [seen]
      exact Finset.mem_insert_of_mem (ih hij)
    · have he : i = j + 1 := by omega
      subst i
      simp [a, seen]

theorem a_ne_of_lt {i j : ℕ} (h : i < j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    have hm := mem_seen_of_le (show i ≤ j by omega)
    rw [he, a] at hm
    exact (pick_eligible j).2.1 hm

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a400792_R1.H1 := by
  unfold OMA.R_oeis_a400792_R1.H1
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact OMA.AuxStep.a_ne_of_lt hlt h
  · exact OMA.AuxStep.a_ne_of_lt hlt h.symm
