import OMAReductions.R_oeis_a356037_R1

/-! A sparse set of exceptions to four-term representation suffices for the
five-term theorem. Each possible last summand gives a distinct candidate
for the remaining four summands. -/

-- Credit: @mrcoven94
namespace OMA.R_oeis_a356037_R1_H1_R1

open scoped BigOperators Classical

/-- Below the first counting shell, only the shifts 0, 1 and 4 are needed. -/
def H1 : Prop :=
  ∀ n : ℕ, n < Nat.choose 258 3 →
    ∃ j ≤ 2, ∃ v : Fin 4 → ℕ, (j+2).choose 3 + ∑ i, (v i).choose 3 = n

/-- Count exceptions among all smaller integers just once per tetrahedral
endpoint. The permissible number of exceptions grows with the index. -/
def H2 : Prop :=
  ∀ k : ℕ, 256 ≤ k →
    ((Finset.range ((k+3).choose 3)).filter fun r =>
      ¬ ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = r).card ≤ k

theorem main : H1 → H2 → OMA.R_oeis_a356037_R1.H1 := by
  classical
  intro small sparse
  let t (j : ℕ) := (j+2).choose 3
  have inc : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro j
    have he := Nat.choose_succ_succ (j+2) 2
    change (j+2+1).choose 3 = (j+2).choose 2 + (j+2).choose 3 at he
    have hp := Nat.choose_pos (show 2 ≤ j+2 by omega)
    change (j+2).choose 3 < (j+2+1).choose 3
    omega
  have appendTerm {n j : ℕ} {v : Fin 4 → ℕ}
      (h : t j + ∑ i, (v i).choose 3 = n) :
      ∃ w : Fin 5 → ℕ, ∑ i, (w i).choose 3 = n := by
    refine ⟨Fin.cons (j+2) v, ?_⟩
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using! h
  have shells (k : ℕ) : ∀ n < t k, ∃ w : Fin 5 → ℕ, ∑ i, (w i).choose 3 = n := by
    induction k with
    | zero => simp [t]
    | succ k ih =>
      intro n hn
      by_cases hprev : n < t k
      · exact ih n hprev
      by_cases hk : k < 256
      · have hcut := inc.monotone (show k+1 ≤ 256 by omega)
        obtain ⟨j,_,v,hv⟩ := small n (hn.trans_le hcut)
        exact appendTerm (j := j) hv
      let B := (Finset.range (t (k+1))).filter fun r =>
        ¬ ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = r
      have hb : B.card ≤ k := sparse k (by omega)
      have hle (i : ℕ) (hi : i ∈ Finset.range (k+1)) : t i ≤ n := by
        exact (inc.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans (by omega)
      by_contra hnorep
      have hh : (Finset.range (k+1)).card ≤ B.card := by
        apply Finset.card_le_card_of_injOn (fun i ↦ n - t i)
        · intro i hi
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_range.mpr ((Nat.sub_le ..).trans_lt hn), ?_⟩
          rintro ⟨v,hv⟩
          change ∑ a, (v a).choose 3 = n - t i at hv
          exact hnorep (appendTerm (j := i) (v := v) (by rw [hv, Nat.add_sub_of_le (hle i hi)]))
        · intro i hi j hj he
          change n - t i = n - t j at he
          exact inc.injective (by have := hle i hi; have := hle j hj; omega)
      rw [Finset.card_range] at hh
      omega
  intro n
  exact shells (n+1) n ((Nat.lt_succ_self n).trans_le (inc.id_le _))

end OMA.R_oeis_a356037_R1_H1_R1
