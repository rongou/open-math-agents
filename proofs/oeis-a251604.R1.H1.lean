import OMAReductions.R_oeis_a251604_R1

namespace OMA.Sol_oeis_a251604_R1_H1

open OMA.S_oeis_a251604

theorem pre_length : ∀ n, (pre n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (pre n ++ [next (pre n)]).length = n + 1
    simp [ih]

theorem pre_zero : pre 0 = [] := rfl

theorem pre_one : pre 1 = [1] := by
  show pre 0 ++ [next (pre 0)] = [1]
  rw [pre_zero]
  simp [next]

theorem pre_two : pre 2 = [1, 2] := by
  show pre 1 ++ [next (pre 1)] = [1, 2]
  rw [pre_one]
  simp [next]

theorem pre_three : pre 3 = [1, 2, 3] := by
  show pre 2 ++ [next (pre 2)] = [1, 2, 3]
  rw [pre_two]
  simp [next]

theorem exists_adm (l : List ℕ) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hc : Nat.Coprime x y) :
    ∃ m, 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (x + y) ∧ Nat.Coprime m x := by
  have hs1 : x + y ≠ 1 := by omega
  have hq : (x + y).minFac.Prime := Nat.minFac_prime hs1
  have hqs : (x + y).minFac ∣ x + y := Nat.minFac_dvd _
  have hqx : ¬ (x + y).minFac ∣ x := by
    intro h
    have hqy : (x + y).minFac ∣ y := (Nat.dvd_add_right h).mp hqs
    have hg : (x + y).minFac ∣ Nat.gcd x y := Nat.dvd_gcd h hqy
    rw [Nat.Coprime.gcd_eq_one hc] at hg
    exact hq.one_lt.ne' (Nat.dvd_one.mp hg)
  refine ⟨(x + y).minFac ^ (l.sum + 1), pow_pos hq.pos _, ?_, ?_, ?_⟩
  · intro hm
    have h1 : (x + y).minFac ^ (l.sum + 1) ≤ l.sum := List.le_sum_of_mem hm
    have h2 : l.sum + 1 < (x + y).minFac ^ (l.sum + 1) := Nat.lt_pow_self hq.one_lt
    exact (lt_irrefl _) (lt_of_le_of_lt h1 ((Nat.lt_succ_self _).trans h2))
  · have hqm : (x + y).minFac ∣ (x + y).minFac ^ (l.sum + 1) :=
      dvd_pow_self _ (Nat.succ_ne_zero _)
    have hpos : 0 < Nat.gcd ((x + y).minFac ^ (l.sum + 1)) (x + y) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hqm hqs))
  · exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).2 hqx)

theorem next_mem (l : List ℕ) (hlen : 3 ≤ l.length) (hx : 0 < l.getLastD 0)
    (hy : 0 < l.dropLast.getLastD 0)
    (hc : Nat.Coprime (l.getLastD 0) (l.dropLast.getLastD 0)) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getLastD 0 + l.dropLast.getLastD 0) ∧
      Nat.Coprime (next l) (l.getLastD 0) := by
  have hne : ¬ l.length < 3 := by omega
  obtain ⟨m, hm⟩ := exists_adm l _ _ hx hy hc
  have hmem := Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ l ∧
    1 < Nat.gcd m (l.getLastD 0 + l.dropLast.getLastD 0) ∧ Nat.Coprime m (l.getLastD 0)})
    ⟨m, hm⟩
  rw [Set.mem_setOf_eq] at hmem
  rw [next, if_neg hne]
  exact hmem

theorem pre_inv : ∀ n, 3 ≤ n → 0 < (pre n).getLastD 0 ∧ 0 < (pre n).dropLast.getLastD 0 ∧
    Nat.Coprime ((pre n).getLastD 0) ((pre n).dropLast.getLastD 0) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pre_three]
    refine ⟨by decide, by decide, ?_⟩
    show Nat.Coprime 3 2
    first
    | decide
    | rfl
    | norm_num
  | succ n hn ih =>
    obtain ⟨hx, hy, hc⟩ := ih
    have hlen : 3 ≤ (pre n).length := by rw [pre_length]; exact hn
    obtain ⟨h1, _, _, h4⟩ := next_mem (pre n) hlen hx hy hc
    show 0 < (pre n ++ [next (pre n)]).getLastD 0 ∧
      0 < (pre n ++ [next (pre n)]).dropLast.getLastD 0 ∧
      Nat.Coprime ((pre n ++ [next (pre n)]).getLastD 0)
        ((pre n ++ [next (pre n)]).dropLast.getLastD 0)
    rw [List.getLastD_concat, List.dropLast_concat]
    exact ⟨h1, hx, h4⟩

end OMA.Sol_oeis_a251604_R1_H1

open OMA.S_oeis_a251604 OMA.Sol_oeis_a251604_R1_H1

theorem OMA.solution : OMA.R_oeis_a251604_R1.H1 := by
  show ∀ n, 0 < a n ∧ a n ∉ pre n
  intro n
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · show 0 < next (pre 0) ∧ next (pre 0) ∉ pre 0
      rw [pre_zero]
      simp [next]
    · show 0 < next (pre 1) ∧ next (pre 1) ∉ pre 1
      rw [pre_one]
      simp [next]
    · show 0 < next (pre 2) ∧ next (pre 2) ∉ pre 2
      rw [pre_two]
      simp [next]
  · obtain ⟨hx, hy, hc⟩ := pre_inv n h
    have hlen : 3 ≤ (pre n).length := by rw [pre_length]; exact h
    obtain ⟨h1, h2, _, _⟩ := next_mem (pre n) hlen hx hy hc
    exact ⟨h1, h2⟩
