import OMAReductions.R_oeis_a387731_R1

/-!
# No repeated positive-index values in A387731

For coprime latest entries `p,q` at least two, a positive multiple of `q`
with multiplier congruent to one modulo `p` supplies an admissible fallback
beyond every value in the history. Induction then keeps each new term
outside the complete preceding history.
-/

namespace OMA.A387731

open OMA.S_oeis_a387731
open OMA.R_oeis_a387731_R1

private theorem next_admissible {p q : ℕ} {t : List ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p.Coprime q) :
    ok (p :: q :: t) p q (next (p :: q :: t)) := by
  classical
  let l := p :: q :: t
  let M := l.sum + 1
  have hM : M ≤ p * M + 1 := by
    have hpM := Nat.mul_le_mul_right M (show 1 ≤ p by omega)
    simpa using hpM.trans (Nat.le_succ _)
  have hk : M ≤ q * (p * M + 1) := by
    exact hM.trans (by
      simpa using Nat.mul_le_mul_right (p * M + 1) (show 1 ≤ q by omega))
  have hlt {u : ℕ} (hu : u ∈ l) : u < q * (p * M + 1) :=
    (Nat.lt_succ_of_le (List.le_sum_of_mem hu)).trans_le hk
  have hcop : (q * (p * M + 1)).Coprime p := by
    apply Nat.Coprime.mul_left hpq.symm
    rw [Nat.add_comm, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left p
  have hgcd : 1 < Nat.gcd (q * (p * M + 1)) q := by
    rw [Nat.gcd_eq_right (dvd_mul_right q _)]
    omega
  have havail : {k : ℕ | p < k ∧ ok l p q k}.Nonempty := by
    have hpk := hlt (u := p) (by simp [l])
    exact ⟨_, hpk, by omega, fun h => (hlt h).false, hcop, hgcd⟩
  change ok l p q
    (if h : ((Finset.range p).filter (fun k => ok l p q k)).Nonempty then
      ((Finset.range p).filter (fun k => ok l p q k)).max' h
    else sInf {k | p < k ∧ ok l p q k})
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · exact (Nat.sInf_mem havail).2

private theorem history_structure (m : ℕ) :
    ∃ p q t, hist m = p :: q :: t ∧ 2 ≤ p ∧ 2 ≤ q ∧ p.Coprime q := by
  induction m with
  | zero => exact ⟨3, 2, [1], rfl, by decide, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨p, q, t, h, hp, hq, hpq⟩ := ih
    let k := next (p :: q :: t)
    have hk : ok (p :: q :: t) p q k := next_admissible hp hq hpq
    have h2 : 2 ≤ k :=
      (show 2 ≤ Nat.gcd k q from hk.2.2.2).trans
        (Nat.le_of_dvd hk.1 (Nat.gcd_dvd_left k q))
    refine ⟨k, p, q :: t, ?_, h2, hp, hk.2.2.1⟩
    simp only [hist, h, k]

private theorem next_fresh (m : ℕ) : next (hist m) ∉ hist m := by
  obtain ⟨p, q, t, h, hp, hq, hpq⟩ := history_structure m
  rw [h]
  exact (next_admissible hp hq hpq).2.1

private theorem value_at_step (m : ℕ) : a (m + 4) = next (hist m) := by
  unfold a
  rw [if_neg (by omega), show m + 4 - 3 = m + 1 by omega]
  rfl

private theorem value_mem_history (m n : ℕ) (hn : 0 < n) (hm : n ≤ m + 3) :
    a n ∈ hist m := by
  induction m with
  | zero =>
    have h : n ≤ 3 := by omega
    have h' : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases h' with rfl | rfl | rfl <;> decide
  | succ m ih =>
    rw [hist, List.mem_cons]
    by_cases heq : n = m + 4
    · exact Or.inl (heq ▸ value_at_step m)
    · exact Or.inr (ih (by omega))

private theorem different_of_lt {n m : ℕ} (hn : 0 < n) (hnm : n < m) :
    a n ≠ a m := by
  by_cases hm : m ≤ 3
  · simp only [a, if_pos hm, if_pos (show n ≤ 3 by omega)]
    exact hnm.ne
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
    rw [value_at_step]
    exact fun h => next_fresh k (h ▸ value_mem_history k n hn (by omega))

end OMA.A387731

theorem OMA.solution : OMA.R_oeis_a387731_R1.H2 := by
  intro n m hn hm eq
  rcases lt_trichotomy n m with lt | same | gt
  · exact (OMA.A387731.different_of_lt hn lt eq).elim
  · exact same
  · exact (OMA.A387731.different_of_lt hm gt eq.symm).elim
