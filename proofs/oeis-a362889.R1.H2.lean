import OMAReductions.R_oeis_a362889_R1
import Mathlib

-- Step oeis-a362889.R1.H2: hypothesis H2 of reduction oeis-a362889.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a362889


namespace OMA.AuxStep

open OMA.S_oeis_a362889

lemma base_pos (x : ℕ) : 0 < base x := by
  unfold base
  split
  · obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (gpf x + 1)
    have h : Set.Nonempty {p : ℕ | p.Prime ∧ gpf x < p} := ⟨p, hprime, hp⟩
    exact (Nat.sInf_mem h).1.pos
  · unfold missingProd
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos

lemma fresh (l : List ℕ) : OMA.S_oeis_a362889.next l ∉ l := by
  let b := base (l.getD 1 0 * l.getD 0 0)
  have h : l.sum < b * (l.sum + 1) :=
    Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (base_pos _))
  have hs : Set.Nonempty {m : ℕ | 0 < m ∧ m ∉ l ∧ b ∣ m} :=
    ⟨b * (l.sum + 1), Nat.zero_lt_of_lt h,
      fun hm => h.not_ge (List.le_sum_of_mem hm), dvd_mul_right _ _⟩
  exact (Nat.sInf_mem hs).2.1

lemma distinct (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih => exact List.nodup_cons.mpr ⟨fresh _, ih⟩

lemma size (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma stable (n k : ℕ) (h : n ≤ k) :
    a n = (terms k).reverse.getD (n - 1) 0 := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [terms, List.reverse_cons, List.getD_append, ← ih]
    rw [List.length_reverse, size]
    omega

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a362889_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := i + j
  have hn := List.nodup_reverse.mpr (OMA.AuxStep.distinct k)
  have hl : (OMA.S_oeis_a362889.terms k).reverse.length = k + 2 := by
    rw [List.length_reverse, OMA.AuxStep.size]
  rw [OMA.AuxStep.stable i k (by omega), OMA.AuxStep.stable j k (by omega),
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    hn.getElem_inj_iff] at he
  omega
