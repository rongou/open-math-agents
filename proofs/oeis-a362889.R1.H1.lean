import OMAReductions.R_oeis_a362889_R1
import Mathlib

-- Step oeis-a362889.R1.H1: hypothesis H1 of reduction oeis-a362889.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a362889


namespace OMA.AuxStep

open OMA.S_oeis_a362889

lemma base_pos (x : ℕ) : 0 < base x := by
  unfold base
  split
  · obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (gpf x + 1)
    have h : {q : ℕ | q.Prime ∧ gpf x < q}.Nonempty := ⟨p, hprime, hp⟩
    exact (Nat.sInf_mem h).1.pos
  · unfold missingProd
    exact Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.1.pos

lemma next_pos (l : List ℕ) : 0 < OMA.S_oeis_a362889.next l := by
  let b := base (l.getD 1 0 * l.getD 0 0)
  let t := l.toFinset.sup id
  have hlt : t < b * (t + 1) := by
    exact lt_of_lt_of_le (Nat.lt_succ_self t) (Nat.le_mul_of_pos_left _ (base_pos _))
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧ b ∣ m}.Nonempty := by
    refine ⟨b * (t + 1), Nat.zero_lt_of_lt hlt, ?_, dvd_mul_right _ _⟩
    intro hm
    exact hlt.not_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr hm))
  exact (Nat.sInf_mem h).1

lemma terms_spec (n : ℕ) :
    (terms n).length = n + 2 ∧ ∀ m ∈ terms n, 0 < m := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms]
    refine ⟨by simp [ih.1], ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact next_pos _
    · exact ih.2 m hm

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a362889_R1.H1 := by
  intro n _
  change 0 < (OMA.S_oeis_a362889.terms n).reverse.getD (n - 1) 0
  obtain ⟨hlen, hpos⟩ := OMA.AuxStep.terms_spec n
  have hi : n - 1 < (OMA.S_oeis_a362889.terms n).reverse.length := by
    rw [List.length_reverse, hlen]
    omega
  rw [List.getD_eq_getElem _ _ hi]
  exact hpos _ (List.mem_reverse.mp (List.getElem_mem hi))
