import OMAReductions.R_oeis_a257313_R1

/- Vladimir Shevelev's A257313. First proof and reduction in PR #174651.
For an odd last term x, Dirichlet supplies fresh candidates divisible by x itself.
Index the finite lists by a single zero-based sequence to read off freshness. -/
open OMA.S_oeis_a257313

private noncomputable def entry : ℕ → ℕ
  | 0 => 10
  | 1 => 11
  | k + 2 => OMA.S_oeis_a257313.next (L k)

private lemma prefix_eq (k : ℕ) : L k = (List.range (k + 2)).map entry := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change L k ++ [entry (k + 2)] = (List.range ((k + 2) + 1)).map entry
    simp only [List.range_succ (n := k + 2), List.map_append, ← ih, List.map_cons, List.map_nil]

private lemma read_entry (i : ℕ) : a (i + 1) = entry i := by
  simp [a, prefix_eq, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le]

private def choices (l : List ℕ) := {m : ℕ | (∃ p : ℕ, p.Prime ∧ m = p + 8) ∧
    m ∉ l ∧ 1 < m.gcd (l.getLastD 1)}

private lemma fresh (l : List ℕ) (x : ℕ) (hx : l.getLastD 1 = x)
    (odd : Odd x) (large : 1 < x) : OMA.S_oeis_a257313.next l ∈ choices l := by
  have : NeZero x := ⟨by omega⟩
  have unit : IsUnit (8 : ZMod x) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 8 x).2 (odd.coprime_two_left.pow_left 3)
  obtain ⟨p, gt, prime, residue⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit.neg l.sum
  have divides : x ∣ p + 8 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [residue]; ring
  apply Nat.sInf_mem
  refine ⟨p + 8, ⟨p, prime, rfl⟩, ?_, ?_⟩
  · intro mem
    have := List.single_le_sum (by simp) _ mem
    omega
  · rwa [hx, Nat.gcd_eq_right divides]

private lemma legal_entry (k : ℕ) : entry (k + 2) ∈ choices (L k) := by
  induction k with
  | zero => exact fresh _ 11 rfl (by decide) (by decide)
  | succ k ih =>
    obtain ⟨⟨p, hp, eq⟩, unused, _⟩ := ih
    have ten : 10 ∈ L k := by
      rw [prefix_eq]; exact List.mem_map.mpr ⟨0, by simp, rfl⟩
    have odd := hp.odd_of_ne_two (by rintro rfl; exact unused (eq ▸ ten))
    apply fresh _ (entry (k + 2)) (by simp [L, entry])
    · rw [eq]; exact odd.add_even (by decide)
    · omega

private lemma distinct {i j : ℕ} (lt : i < j) : entry i ≠ entry j := by
  match j with
  | 0 => omega
  | 1 =>
    obtain rfl : i = 0 := by omega
    decide
  | k + 2 =>
    intro eq
    apply (legal_entry k).2.1
    rw [prefix_eq]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr lt, eq⟩

theorem OMA.solution : OMA.R_oeis_a257313_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n-1, by omega⟩
    rw [read_entry]
    match i with
    | 0 => exact ⟨2, by decide, rfl⟩
    | 1 => exact ⟨3, by decide, rfl⟩
    | k + 2 => exact (legal_entry k).1
  · rintro (_ | m) hm (_ | n) hn eq <;> simp_all [read_entry, Set.mem_Ici]
    rcases lt_trichotomy m n with lt | rfl | gt
    · exact (distinct lt eq).elim
    · rfl
    · exact (distinct gt eq.symm).elim
  · intro n hn p prime gcd unused
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
    rw [read_entry]
    apply Nat.sInf_le
    refine ⟨⟨p, prime, rfl⟩, ?_, ?_⟩
    · rw [prefix_eq]
      rintro mem
      obtain ⟨i, _, eq⟩ := List.mem_map.mp mem
      exact unused (i+1) (by omega) ((read_entry i).trans eq)
    · rw [read_entry] at gcd
      have last : (L k).getLastD 1 = entry (k+1) := by
        cases k with
        | zero => rfl
        | succ k => simp [L, entry]
      rwa [last]
