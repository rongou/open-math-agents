import OMAStatements.S_oeis_a329412
-- Credit: @MBimrose

/-!
# Reduction `oeis-a329412.R1`: A329412 is a bijection, from a known-but-unproved-here Dirichlet/CRT step and two open number-theoretic statements

A329412 (OEIS) is the lexicographically earliest sequence of distinct positive integers such that
any four consecutive terms have exactly two prime sums among their six pairwise sums.  The pinned
statement `OMA.S_oeis_a329412.main` says it is a bijection onto the positive integers.

This reduction proves the pinned statement from three clearly isolated number-theoretic
statements about the greedy step, and proves everything else without `sorry`:

* `H1` (case `c = 1`): if exactly one of the three pairwise sums of the last three terms
  `a (N-2), a (N-1), a N` is prime, some unused `m` makes exactly one of `m + a (N-2)`,
  `m + a (N-1)`, `m + a N` prime.  This is a known-but-unproved-here Dirichlet/CRT step
  (a prime-in-an-arithmetic-progression statement together with a parity case).
* `H2` (case `c = 0`): if none of those three sums is prime, some unused `m` makes exactly two of
  `m + a (N-2)`, `m + a (N-1)`, `m + a N` prime.  This is a prime-pair-with-prescribed-
  difference statement (Dickson / Hardy-Littlewood type); open.
* `H3`: every positive integer is admissible at arbitrarily many stages.  This is the
  quantitative surjectivity input used by the counting argument; the only known justification is
  the k-tuple heuristic (see the OEIS entry and the OEIS wiki page "Prime sums from neighboring
  terms").

The case `c = 2` of the greedy step (all three sums forced composite, by CRT) is *proved* here
(`Ext_two`), and the invariant "at most two of the three pairwise sums of three consecutive terms
are prime" is derived from the hypotheses (`Ext_from_cases`), after which injectivity, positivity
and the counting argument towards surjectivity are all proved.

The auxiliary objects (`Adm`, `primeSums3`, `pw`, `Ext`, `SurjInput`) are file-local `private`
definitions, i.e. notation for this file, so that the reduction declares only the hypotheses
`H1`, `H2`, `H3` and its theorems.

Nothing here restates the target: `Ext_from_cases` + `Ext_two` produce the existence of the greedy
step from `H1` and `H2`, and `SurjInput → SurjOn` is the counting argument (`appears_of_adm_many`,
a pigeonhole bound `s.card ≤ m - 1`).  The assembly is `main`.
-/

namespace OMA.R_oeis_a329412_R1

open OMA.S_oeis_a329412

/-! ## 1. Bookkeeping of the greedy list `tab` (no sorry) -/

lemma tab_succ (N : ℕ) : tab (N + 1) = tab N ++ [next (tab N)] := rfl

@[simp] lemma tab_length (N : ℕ) : (tab N).length = N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [tab_succ, List.length_append, List.length_singleton, ih]

lemma mem_tab_succ {N x : ℕ} : x ∈ tab (N + 1) ↔ x ∈ tab N ∨ x = next (tab N) := by
  rw [tab_succ, List.mem_append, List.mem_singleton]

@[simp] lemma tab_zero : tab 0 = [] := rfl

@[simp] lemma a_zero : a 0 = 0 := rfl

lemma a_succ (N : ℕ) : a (N + 1) = next (tab N) := by
  unfold a
  rw [tab_succ, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [tab_length])]
  simp

/-- Membership of the stored value: `getD` at an index below the length is a list element. -/
lemma getD_mem_of_lt {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x t ih =>
    cases i with
    | zero => simp
    | succ j =>
      rw [List.getD_cons_succ]
      exact List.mem_cons_of_mem x (ih (by simpa using h))

lemma a_mem_tab_self {n : ℕ} (hn : 1 ≤ n) : a n ∈ tab n := by
  unfold a
  exact getD_mem_of_lt (by rw [tab_length]; omega)

lemma tab_getD_lt {N i : ℕ} (h : i < N) : (tab N).getD i 0 = a (i + 1) := by
  induction N generalizing i with
  | zero => omega
  | succ n ih =>
    rw [tab_succ]
    by_cases hi : i < n
    · rw [List.getD_append _ _ _ _ (by rw [tab_length]; exact hi)]
      exact ih hi
    · have hie : i = n := by omega
      rw [hie]
      rw [List.getD_append_right _ _ _ _ (by rw [tab_length]), tab_length, Nat.sub_self,
        List.getD_cons_zero]
      exact (a_succ n).symm

lemma tab_subset {n N : ℕ} (h : n ≤ N) : ∀ x ∈ tab n, x ∈ tab N := by
  induction N generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    exact fun x hx => hx
  | succ N ih =>
    intro x hx
    by_cases hn : n ≤ N
    · exact List.mem_append_left _ (ih hn x hx)
    · have hne : n = N + 1 := by omega
      subst hne
      exact hx

/-! ## 2. The admissible continuations and `next` (no sorry) -/

/-- The set of admissible values at stage `N`: positive, unused, and giving exactly two prime
sums together with the last three terms. -/
private def Adm (N : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ m ∉ tab N ∧ primeSums (a (N - 2)) (a (N - 1)) (a N) m = 2}

/-- Number of prime sums among the three pairwise sums of `x, y, z`. -/
private def primeSums3 (x y z : ℕ) : ℕ :=
  (([x + y, x + z, y + z] : List ℕ).filter (fun s => decide s.Prime)).length

/-- Number of prime sums among `w + x, w + y, w + z`. -/
private def pw (w x y z : ℕ) : ℕ :=
  (([w + x, w + y, w + z] : List ℕ).filter (fun s => decide s.Prime)).length

/-- Splitting the six sums of four terms into the three sums with the first term and the three
pairwise sums of the last three. -/
lemma primeSums_eq (w x y z : ℕ) :
    primeSums w x y z = pw w x y z + primeSums3 x y z := by
  unfold primeSums primeSums3 pw
  rw [show ([w + x, w + y, w + z, x + y, x + z, y + z] : List ℕ)
      = ([w + x, w + y, w + z] : List ℕ) ++ [x + y, x + z, y + z] from rfl]
  rw [List.filter_append, List.length_append]

/-! ### The first three terms (concrete computation, no sorry) -/

lemma sInf_fresh {l : List ℕ} {k : ℕ} (hk : k ∉ l) (hbelow : ∀ j, 1 ≤ j → j < k → j ∈ l)
    (hk1 : 1 ≤ k) : sInf {m : ℕ | 1 ≤ m ∧ m ∉ l} = k := by
  have hne : ({m : ℕ | 1 ≤ m ∧ m ∉ l}).Nonempty := ⟨k, hk1, hk⟩
  have hmem := Nat.sInf_mem hne
  have hle := Nat.sInf_le (show k ∈ {m : ℕ | 1 ≤ m ∧ m ∉ l} from ⟨hk1, hk⟩)
  by_contra hne'
  have hlt : sInf {m : ℕ | 1 ≤ m ∧ m ∉ l} < k := by omega
  exact hmem.2 (hbelow _ hmem.1 hlt)

lemma next_nil : next ([] : List ℕ) = 1 := by
  unfold next
  rw [if_pos (by simp)]
  have hset : {m : ℕ | 1 ≤ m ∧ m ∉ ([] : List ℕ)} = {m : ℕ | 1 ≤ m} := by
    ext m; simp
  rw [hset]
  have hne : ({m : ℕ | 1 ≤ m}).Nonempty := ⟨1, le_refl 1⟩
  have hmem : 1 ≤ sInf {m : ℕ | 1 ≤ m} := Nat.sInf_mem hne
  have hle := Nat.sInf_le (show (1 : ℕ) ∈ {m : ℕ | 1 ≤ m} from le_refl 1)
  omega

lemma next_one : next ([1] : List ℕ) = 2 := by
  unfold next
  rw [if_pos (by simp)]
  exact sInf_fresh (by simp) (by intro j hj hj2; interval_cases j; simp) (by omega)

lemma next_two : next ([1, 2] : List ℕ) = 3 := by
  unfold next
  rw [if_pos (by simp)]
  exact sInf_fresh (by simp) (by intro j hj hj2; interval_cases j <;> simp) (by omega)

lemma tab_one : tab 1 = ([1] : List ℕ) := by
  rw [show tab 1 = [next ([] : List ℕ)] from rfl, next_nil]

lemma tab_two : tab 2 = ([1, 2] : List ℕ) := by
  rw [show tab 2 = tab 1 ++ [next (tab 1)] from rfl, tab_one]
  simp [next_one]

lemma a_one : a 1 = 1 := by
  rw [show a 1 = next ([] : List ℕ) from rfl, next_nil]

lemma a_two : a 2 = 2 := by
  rw [show a 2 = next (tab 1) from rfl, tab_one, next_one]

lemma a_three : a 3 = 3 := by
  rw [show a 3 = next (tab 2) from rfl, tab_two, next_two]

/-- `1, 2, 3` have exactly two prime sums, `3` and `5`. -/
lemma primeSums3_base : primeSums3 (a 1) (a 2) (a 3) = 2 := by
  rw [a_one, a_two, a_three]
  decide

lemma sInf_least {P : ℕ → Prop} {k : ℕ} (hk : P k) (hk1 : 1 ≤ k)
    (hbelow : ∀ j, 1 ≤ j → j < k → ¬ P j) : sInf {m : ℕ | 1 ≤ m ∧ P m} = k := by
  have hne : ({m : ℕ | 1 ≤ m ∧ P m}).Nonempty := ⟨k, hk1, hk⟩
  have hmem := Nat.sInf_mem hne
  have hle := Nat.sInf_le (show k ∈ {m : ℕ | 1 ≤ m ∧ P m} from ⟨hk1, hk⟩)
  by_contra hne'
  have hlt : sInf {m : ℕ | 1 ≤ m ∧ P m} < k := by omega
  exact hbelow _ hmem.1 hlt hmem.2

/-! ### The formal definition reproduces the OEIS data

`a 1, …, a 20` as computed from the definition are `1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13,
16, 15, 17, 20, 21, 18, 19`, exactly the terms listed in A329412 (offset 1).  Each step is
"`k` is the smallest admissible integer": `sInf_least` reduces this to checking the finitely many
smaller candidates. -/

lemma tab_three : tab 3 = ([1, 2, 3] : List ℕ) := by
  rw [show tab 3 = tab 2 ++ [next (tab 2)] from rfl, tab_two]
  simp [next_two]

lemma next_three : next ([1, 2, 3] : List ℕ) = 7 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3] : List ℕ) ∧ primeSums 1 2 3 m = 2) (k := 7)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_four : a 4 = 7 := by
  rw [show a 4 = next (tab 3) from rfl, tab_three, next_three]

lemma tab_four : tab 4 = ([1, 2, 3, 7] : List ℕ) := by
  rw [show tab 4 = tab 3 ++ [next (tab 3)] from rfl, tab_three]
  simp [next_three]

lemma next_four : next ([1, 2, 3, 7] : List ℕ) = 5 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7] : List ℕ) ∧ primeSums 2 3 7 m = 2) (k := 5)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_five : a 5 = 5 := by
  rw [show a 5 = next (tab 4) from rfl, tab_four, next_four]

lemma tab_five : tab 5 = ([1, 2, 3, 7, 5] : List ℕ) := by
  rw [show tab 5 = tab 4 ++ [next (tab 4)] from rfl, tab_four]
  simp [next_four]

lemma next_five : next ([1, 2, 3, 7, 5] : List ℕ) = 4 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5] : List ℕ) ∧ primeSums 3 7 5 m = 2) (k := 4)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_six : a 6 = 4 := by
  rw [show a 6 = next (tab 5) from rfl, tab_five, next_five]

lemma tab_six : tab 6 = ([1, 2, 3, 7, 5, 4] : List ℕ) := by
  rw [show tab 6 = tab 5 ++ [next (tab 5)] from rfl, tab_five]
  simp [next_five]

lemma next_six : next ([1, 2, 3, 7, 5, 4] : List ℕ) = 8 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4] : List ℕ) ∧ primeSums 7 5 4 m = 2) (k := 8)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_seven : a 7 = 8 := by
  rw [show a 7 = next (tab 6) from rfl, tab_six, next_six]

lemma tab_seven : tab 7 = ([1, 2, 3, 7, 5, 4, 8] : List ℕ) := by
  rw [show tab 7 = tab 6 ++ [next (tab 6)] from rfl, tab_six]
  simp [next_six]

lemma next_seven : next ([1, 2, 3, 7, 5, 4, 8] : List ℕ) = 6 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8] : List ℕ) ∧ primeSums 5 4 8 m = 2) (k := 6)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_eight : a 8 = 6 := by
  rw [show a 8 = next (tab 7) from rfl, tab_seven, next_seven]

lemma tab_eight : tab 8 = ([1, 2, 3, 7, 5, 4, 8, 6] : List ℕ) := by
  rw [show tab 8 = tab 7 ++ [next (tab 7)] from rfl, tab_seven]
  simp [next_seven]

lemma next_eight : next ([1, 2, 3, 7, 5, 4, 8, 6] : List ℕ) = 9 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6] : List ℕ) ∧ primeSums 4 8 6 m = 2) (k := 9)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_nine : a 9 = 9 := by
  rw [show a 9 = next (tab 8) from rfl, tab_eight, next_eight]

lemma tab_nine : tab 9 = ([1, 2, 3, 7, 5, 4, 8, 6, 9] : List ℕ) := by
  rw [show tab 9 = tab 8 ++ [next (tab 8)] from rfl, tab_eight]
  simp [next_eight]

lemma next_nine : next ([1, 2, 3, 7, 5, 4, 8, 6, 9] : List ℕ) = 10 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9] : List ℕ) ∧ primeSums 8 6 9 m = 2) (k := 10)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_ten : a 10 = 10 := by
  rw [show a 10 = next (tab 9) from rfl, tab_nine, next_nine]

lemma tab_ten : tab 10 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10] : List ℕ) := by
  rw [show tab 10 = tab 9 ++ [next (tab 9)] from rfl, tab_nine]
  simp [next_nine]

lemma next_ten : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10] : List ℕ) = 11 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10] : List ℕ) ∧ primeSums 6 9 10 m = 2) (k := 11)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_eleven : a 11 = 11 := by
  rw [show a 11 = next (tab 10) from rfl, tab_ten, next_ten]

lemma tab_eleven : tab 11 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11] : List ℕ) := by
  rw [show tab 11 = tab 10 ++ [next (tab 10)] from rfl, tab_ten]
  simp [next_ten]

lemma next_eleven : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11] : List ℕ) = 12 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11] : List ℕ) ∧ primeSums 9 10 11 m = 2) (k := 12)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_twelve : a 12 = 12 := by
  rw [show a 12 = next (tab 11) from rfl, tab_eleven, next_eleven]

lemma tab_twelve : tab 12 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12] : List ℕ) := by
  rw [show tab 12 = tab 11 ++ [next (tab 11)] from rfl, tab_eleven]
  simp [next_eleven]

lemma next_twelve : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12] : List ℕ) = 13 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12] : List ℕ) ∧ primeSums 10 11 12 m = 2) (k := 13)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_thirteen : a 13 = 13 := by
  rw [show a 13 = next (tab 12) from rfl, tab_twelve, next_twelve]

lemma tab_thirteen : tab 13 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13] : List ℕ) := by
  rw [show tab 13 = tab 12 ++ [next (tab 12)] from rfl, tab_twelve]
  simp [next_twelve]

lemma next_thirteen : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13] : List ℕ) = 16 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13] : List ℕ) ∧ primeSums 11 12 13 m = 2) (k := 16)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_fourteen : a 14 = 16 := by
  rw [show a 14 = next (tab 13) from rfl, tab_thirteen, next_thirteen]

lemma tab_fourteen : tab 14 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16] : List ℕ) := by
  rw [show tab 14 = tab 13 ++ [next (tab 13)] from rfl, tab_thirteen]
  simp [next_thirteen]

lemma next_fourteen : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16] : List ℕ) = 15 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16] : List ℕ) ∧ primeSums 12 13 16 m = 2) (k := 15)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_fifteen : a 15 = 15 := by
  rw [show a 15 = next (tab 14) from rfl, tab_fourteen, next_fourteen]

lemma tab_fifteen : tab 15 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15] : List ℕ) := by
  rw [show tab 15 = tab 14 ++ [next (tab 14)] from rfl, tab_fourteen]
  simp [next_fourteen]

lemma next_fifteen : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15] : List ℕ) = 17 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15] : List ℕ) ∧ primeSums 13 16 15 m = 2) (k := 17)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_sixteen : a 16 = 17 := by
  rw [show a 16 = next (tab 15) from rfl, tab_fifteen, next_fifteen]

lemma tab_sixteen : tab 16 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17] : List ℕ) := by
  rw [show tab 16 = tab 15 ++ [next (tab 15)] from rfl, tab_fifteen]
  simp [next_fifteen]

lemma next_sixteen : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17] : List ℕ) = 20 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17] : List ℕ) ∧ primeSums 16 15 17 m = 2) (k := 20)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_seventeen : a 17 = 20 := by
  rw [show a 17 = next (tab 16) from rfl, tab_sixteen, next_sixteen]

lemma tab_seventeen : tab 17 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17, 20] : List ℕ) := by
  rw [show tab 17 = tab 16 ++ [next (tab 16)] from rfl, tab_sixteen]
  simp [next_sixteen]

lemma next_seventeen : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17, 20] : List ℕ) = 21 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17, 20] : List ℕ) ∧ primeSums 15 17 20 m = 2) (k := 21)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_eighteen : a 18 = 21 := by
  rw [show a 18 = next (tab 17) from rfl, tab_seventeen, next_seventeen]

lemma tab_eighteen : tab 18 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17, 20, 21] : List ℕ) := by
  rw [show tab 18 = tab 17 ++ [next (tab 17)] from rfl, tab_seventeen]
  simp [next_seventeen]

lemma next_eighteen : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17, 20, 21] : List ℕ) = 18 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17, 20, 21] : List ℕ) ∧ primeSums 17 20 21 m = 2) (k := 18)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_nineteen : a 19 = 18 := by
  rw [show a 19 = next (tab 18) from rfl, tab_eighteen, next_eighteen]

lemma tab_nineteen : tab 19 = ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17, 20, 21, 18] : List ℕ) := by
  rw [show tab 19 = tab 18 ++ [next (tab 18)] from rfl, tab_eighteen]
  simp [next_eighteen]

lemma next_nineteen : next ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17, 20, 21, 18] : List ℕ) = 19 := by
  unfold next
  rw [if_neg (by decide)]
  refine sInf_least (P := fun m => m ∉ ([1, 2, 3, 7, 5, 4, 8, 6, 9, 10, 11, 12, 13, 16, 15, 17, 20, 21, 18] : List ℕ) ∧ primeSums 20 21 18 m = 2) (k := 19)
    ?_ (by norm_num) ?_
  · decide
  · intro j hj hjv hcon
    interval_cases j <;> exact absurd hcon (by decide)

lemma a_twenty : a 20 = 19 := by
  rw [show a 20 = next (tab 19) from rfl, tab_nineteen, next_nineteen]


/-- Some positive integer is missing from any finite list. -/
lemma exists_fresh (N : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ m ∉ tab N := by
  refine ⟨(tab N).sum + 1, by omega, ?_⟩
  intro hmem
  have h1 : (tab N).sum + 1 ≤ (tab N).sum := List.le_sum_of_mem hmem
  omega

lemma next_small_spec {N : ℕ} (hN : N < 3) :
    next (tab N) = sInf {m : ℕ | 1 ≤ m ∧ m ∉ tab N} := by
  unfold next
  rw [tab_length, if_pos hN]

lemma next_small_pos {N : ℕ} (hN : N < 3) : 1 ≤ next (tab N) := by
  rw [next_small_spec hN]
  exact (Nat.sInf_mem (exists_fresh N)).1

lemma next_small_not_mem {N : ℕ} (hN : N < 3) : next (tab N) ∉ tab N := by
  rw [next_small_spec hN]
  exact (Nat.sInf_mem (exists_fresh N)).2

lemma Adm_iff {N : ℕ} (hN : 3 ≤ N) (m : ℕ) :
    m ∈ Adm N ↔ 1 ≤ m ∧ m ∉ tab N ∧
      primeSums ((tab N).getD (N - 3) 0) ((tab N).getD (N - 2) 0)
        ((tab N).getD (N - 1) 0) m = 2 := by
  have h3 : N - 3 < N := by omega
  have h2 : N - 2 < N := by omega
  have h1 : N - 1 < N := by omega
  have e1 : N - 3 + 1 = N - 2 := by omega
  have e2 : N - 2 + 1 = N - 1 := by omega
  have e3 : N - 1 + 1 = N := by omega
  simp only [Adm, Set.mem_ofPred_eq]
  rw [tab_getD_lt h3, tab_getD_lt h2, tab_getD_lt h1, e1, e2, e3]

lemma next_eq_sInf {N : ℕ} (hN : 3 ≤ N) : next (tab N) = sInf (Adm N) := by
  unfold next
  rw [tab_length, if_neg (by omega)]
  congr 1
  ext m
  exact (Adm_iff hN m).symm

lemma mem_Adm_next {N : ℕ} (hN : 3 ≤ N) (h : (Adm N).Nonempty) : next (tab N) ∈ Adm N := by
  rw [next_eq_sInf hN]
  exact Nat.sInf_mem h

/-- **Hypothesis `Ext`**: at every stage `N ≥ 3` an admissible value exists. -/
private def Ext : Prop := ∀ N, 3 ≤ N → (Adm N).Nonempty

lemma next_pos (hExt : Ext) (N : ℕ) : 1 ≤ next (tab N) := by
  by_cases hN : N < 3
  · exact next_small_pos hN
  · exact (mem_Adm_next (by omega) (hExt N (by omega))).1

lemma next_not_mem (hExt : Ext) (N : ℕ) : next (tab N) ∉ tab N := by
  by_cases hN : N < 3
  · exact next_small_not_mem hN
  · exact (mem_Adm_next (by omega) (hExt N (by omega))).2.1

/-! ## 3. From `Ext` to injectivity and positivity (no sorry) -/

lemma tab_nodup (hExt : Ext) (N : ℕ) : (tab N).Nodup := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [tab_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    intro hxy
    exact next_not_mem hExt N (hxy ▸ hx)

lemma tab_pos (hExt : Ext) (N : ℕ) : ∀ x ∈ tab N, 1 ≤ x := by
  induction N with
  | zero => intro x hx; simp at hx
  | succ N ih =>
    intro x hx
    rw [mem_tab_succ] at hx
    rcases hx with h | rfl
    · exact ih x h
    · exact next_pos hExt N

/-- A term is never repeated later: the next term is always unused. -/
lemma a_ne_of_lt (hExt : Ext) {n m : ℕ} (hn : 1 ≤ n) (h : n < m) : a n ≠ a m := by
  intro hnm
  have hm1 : 1 ≤ m := by omega
  have ham : a m = next (tab (m - 1)) := by
    have hs := a_succ (m - 1)
    rwa [Nat.sub_add_cancel hm1] at hs
  have hmem : a n ∈ tab (m - 1) := tab_subset (by omega) (a n) (a_mem_tab_self hn)
  rw [ham] at hnm
  exact next_not_mem hExt (m - 1) (hnm ▸ hmem)

theorem injOn (hExt : Ext) : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro n hn m hm hnm
  rcases lt_trichotomy n m with h | h | h
  · exact absurd hnm (a_ne_of_lt hExt hn h)
  · exact h
  · exact absurd hnm.symm (a_ne_of_lt hExt hm h)

theorem a_pos (hExt : Ext) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  have h : a n = next (tab (n - 1)) := by
    have hs := a_succ (n - 1)
    rwa [Nat.sub_add_cancel hn] at hs
  rw [h]
  exact next_pos hExt (n - 1)

/-- Four consecutive terms ending at `a (N + 1)` have exactly two prime sums, whenever the
greedy step at stage `N` exists. -/
lemma primeSums_four_of_adm {N : ℕ} (hN : 3 ≤ N) (h : (Adm N).Nonempty) :
    primeSums (a (N - 2)) (a (N - 1)) (a N) (a (N + 1)) = 2 := by
  have h' := (mem_Adm_next hN h).2.2
  rw [← a_succ N] at h'
  exact h'

/-- The invariant: four consecutive terms have exactly two prime sums. -/
lemma primeSums_four (hExt : Ext) {N : ℕ} (hN : 3 ≤ N) :
    primeSums (a (N - 2)) (a (N - 1)) (a N) (a (N + 1)) = 2 :=
  primeSums_four_of_adm hN (hExt N hN)

/-- Consequently at most two of the three pairwise sums of the last three terms are prime. -/
lemma primeSums3_le_two_of_adm {N : ℕ} (hN : 4 ≤ N) (h : (Adm (N - 1)).Nonempty) :
    primeSums3 (a (N - 2)) (a (N - 1)) (a N) ≤ 2 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hf := primeSums_four_of_adm (N := M) (by omega) h
  rw [primeSums_eq] at hf
  have e1 : M + 1 - 2 = M - 1 := by omega
  have e2 : M + 1 - 1 = M := by omega
  rw [e1, e2] at *
  omega

lemma primeSums3_le_two (hExt : Ext) {N : ℕ} (hN : 4 ≤ N) :
    primeSums3 (a (N - 2)) (a (N - 1)) (a N) ≤ 2 :=
  primeSums3_le_two_of_adm hN (hExt (N - 1) (by omega))

/-- Splitting the six sums of four terms into the three sums with the *last* term and the
three pairwise sums of the first three (the mirror of `primeSums_eq`). -/
lemma primeSums_eq_last (w x y z : ℕ) :
    primeSums w x y z = pw z w x y + primeSums3 w x y := by
  have hperm : ([w + x, w + y, w + z, x + y, x + z, y + z] : List ℕ).Perm
      ([z + w, z + x, z + y] ++ [w + x, w + y, x + y]) := by
    have h2 : (([z + w, z + x, z + y] ++ [w + x, w + y, x + y]) : List ℕ)
        = [w + z, x + z, y + z, w + x, w + y, x + y] := by
      rw [Nat.add_comm z w, Nat.add_comm z x, Nat.add_comm z y]
      rfl
    rw [h2]
    grind
  have hf := (hperm.filter (fun s => decide s.Prime)).length_eq
  rw [List.filter_append, List.length_append] at hf
  simpa [primeSums, pw, primeSums3] using hf

/-- `q` divides `q - w % q + w` (the residue `q - w % q` is `-w` modulo `q`). -/
lemma dvd_sub_mod_add {q w : ℕ} (hq : 0 < q) : q ∣ q - w % q + w := by
  set m := w % q with hm
  set t := w / q with ht
  have hmq : m < q := by rw [hm]; exact Nat.mod_lt w hq
  have hdiv : w = q * t + m := by rw [hm, ht]; exact (Nat.div_add_mod w q).symm
  refine ⟨t + 1, ?_⟩
  rw [hdiv, Nat.mul_add, Nat.mul_one]
  have e1 : q - m + (q * t + m) = q + q * t := by
    calc q - m + (q * t + m) = (q - m) + m + q * t := by ac_rfl
      _ = q + q * t := by rw [Nat.sub_add_cancel (le_of_lt hmq)]
  rw [e1, Nat.add_comm q]

/-- Three simultaneous congruences with pairwise coprime moduli. -/
lemma exists_modEq_three {q1 q2 q3 : ℕ} (h12 : q1.Coprime q2)
    (h13 : q1.Coprime q3) (h23 : q2.Coprime q3) (a1 a2 a3 : ℕ) :
    ∃ r : ℕ, r ≡ a1 [MOD q1] ∧ r ≡ a2 [MOD q2] ∧ r ≡ a3 [MOD q3] := by
  obtain ⟨r₁, hr1, hr2⟩ := Nat.chineseRemainder h12 a1 a2
  obtain ⟨r, hr, hr3⟩ := Nat.chineseRemainder (Nat.Coprime.mul_left h13 h23) r₁ a3
  refine ⟨r, ?_, ?_, hr3⟩
  · exact (Nat.ModEq.of_dvd (dvd_mul_right q1 q2) hr).trans hr1
  · exact (Nat.ModEq.of_dvd (dvd_mul_left q2 q1) hr).trans hr2

/-- Divisibility of `m + w` from a residue class of `m` modulo `q`: if `r` is the residue
`-w` modulo `q` and `m = r + M` with `q ∣ M`, then `q ∣ m + w`. -/
lemma dvd_add_of_modEq {q w M m r : ℕ} (hq : 0 < q) (hr : r ≡ q - w % q [MOD q])
    (hM : q ∣ M) (hm : m = r + M) : q ∣ m + w := by
  subst hm
  have h1 : r + M ≡ r [MOD q] := by
    have h0 : M ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hM
    simpa using Nat.ModEq.add_left r h0
  have h2 : q - w % q + w ≡ 0 [MOD q] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_sub_mod_add hq)
  have h3 : r + M + w ≡ 0 [MOD q] := ((h1.add_right w).trans (hr.add_right w)).trans h2
  exact Nat.modEq_zero_iff_dvd.mp h3

/-- For any three natural numbers `w, x, y` and any bound `B` there is `m > B` such that
`m + w`, `m + x` and `m + y` are all composite: choose three distinct primes `q₁ < q₂ < q₃` above
everything, solve the congruences `m ≡ -w [MOD q₁]`, `m ≡ -x [MOD q₂]`, `m ≡ -y [MOD q₃]` and add
a large multiple of `q₁q₂q₃`. -/
lemma exists_m_all_composite (w x y B : ℕ) :
    ∃ m : ℕ, B < m ∧ ¬ (m + w).Prime ∧ ¬ (m + x).Prime ∧ ¬ (m + y).Prime := by
  set S := B + w + x + y + 2 with hS
  obtain ⟨q1, hq1S, hq1p⟩ := Nat.exists_infinite_primes S
  obtain ⟨q2, hq2S, hq2p⟩ := Nat.exists_infinite_primes (q1 + 1)
  obtain ⟨q3, hq3S, hq3p⟩ := Nat.exists_infinite_primes (q2 + 1)
  have hq12 : q1 < q2 := by omega
  have hq23 : q2 < q3 := by omega
  have hq13 : q1 < q3 := by omega
  have hcop12 : q1.Coprime q2 := (Nat.coprime_primes hq1p hq2p).mpr (by omega)
  have hcop13 : q1.Coprime q3 := (Nat.coprime_primes hq1p hq3p).mpr (by omega)
  have hcop23 : q2.Coprime q3 := (Nat.coprime_primes hq2p hq3p).mpr (by omega)
  obtain ⟨r, hr1, hr2, hr3⟩ :=
    exists_modEq_three hcop12 hcop13 hcop23 (q1 - w % q1) (q2 - x % q2) (q3 - y % q3)
  have hprod : q1 ∣ q1 * q2 * q3 := dvd_mul_of_dvd_left (dvd_mul_right q1 q2) q3
  have hM1 : q1 ∣ (S + q1 + q2 + q3 + 1) * (q1 * q2 * q3) := dvd_mul_of_dvd_right hprod _
  have hM2 : q2 ∣ (S + q1 + q2 + q3 + 1) * (q1 * q2 * q3) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left q2 q1) q3) _
  have hM3 : q3 ∣ (S + q1 + q2 + q3 + 1) * (q1 * q2 * q3) :=
    dvd_mul_of_dvd_right (dvd_mul_left q3 (q1 * q2)) _
  have hTm : S + q1 + q2 + q3 + 1 ≤ (S + q1 + q2 + q3 + 1) * (q1 * q2 * q3) := by
    calc S + q1 + q2 + q3 + 1 = (S + q1 + q2 + q3 + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (S + q1 + q2 + q3 + 1) * (q1 * q2 * q3) :=
        Nat.mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos hq1p.pos hq2p.pos) hq3p.pos)
  refine ⟨r + (S + q1 + q2 + q3 + 1) * (q1 * q2 * q3), by omega,
    ?_, ?_, ?_⟩
  · exact Nat.not_prime_of_dvd_of_lt (dvd_add_of_modEq hq1p.pos hr1 hM1 rfl) hq1p.two_le
      (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (dvd_add_of_modEq hq2p.pos hr2 hM2 rfl) hq2p.two_le
      (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (dvd_add_of_modEq hq3p.pos hr3 hM3 rfl) hq3p.two_le
      (by omega)

theorem Ext_two {N : ℕ} (hN : 3 ≤ N)
    (hc : primeSums3 (a (N - 2)) (a (N - 1)) (a N) = 2) : (Adm N).Nonempty := by
  obtain ⟨m, hmB, hm1, hm2, hm3⟩ :=
    exists_m_all_composite (a (N - 2)) (a (N - 1)) (a N) (tab N).sum
  refine ⟨m, by omega, ?_, ?_⟩
  · intro hmem
    exact absurd (List.le_sum_of_mem hmem) (by omega)
  · rw [primeSums_eq_last, hc]
    have hpw : pw m (a (N - 2)) (a (N - 1)) (a N) = 0 := by
      unfold pw
      simp [hm1, hm2, hm3]
    rw [hpw]

/-! ## 4. Assembly: the target from the existence cases and the surjectivity input -/


/-- The invariant propagation: at most two of the three pairwise sums of three consecutive terms
are prime.  Proved by strong induction together with `Ext`: the step `N → N + 1` uses
`primeSums3_le_two_of_adm` (from `Adm (N - 1)`), and the base `N = 3` is the concrete computation
`primeSums3 1 2 3 = 2`. -/
theorem Ext_from_cases
    (h2 : ∀ N, 3 ≤ N → primeSums3 (a (N - 2)) (a (N - 1)) (a N) = 2 → (Adm N).Nonempty)
    (h1 : ∀ N, 3 ≤ N → primeSums3 (a (N - 2)) (a (N - 1)) (a N) = 1 → (Adm N).Nonempty)
    (h0 : ∀ N, 3 ≤ N → primeSums3 (a (N - 2)) (a (N - 1)) (a N) = 0 → (Adm N).Nonempty) :
    Ext := by
  have key : ∀ M, 3 ≤ M → (Adm M).Nonempty ∧ primeSums3 (a (M - 2)) (a (M - 1)) (a M) ≤ 2 := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro hM
      rcases eq_or_lt_of_le hM with h3 | h4
      · subst h3
        refine ⟨?_, ?_⟩
        · exact h2 3 le_rfl (by simpa using primeSums3_base)
        · simpa using le_of_eq primeSums3_base
      · have hprev : (Adm (M - 1)).Nonempty := (ih (M - 1) (by omega) (by omega)).1
        have hle : primeSums3 (a (M - 2)) (a (M - 1)) (a M) ≤ 2 :=
          primeSums3_le_two_of_adm (by omega) hprev
        refine ⟨?_, hle⟩
        rcases Nat.eq_zero_or_pos (primeSums3 (a (M - 2)) (a (M - 1)) (a M)) with hz | hpos
        · exact h0 M hM hz
        · have hcases : primeSums3 (a (M - 2)) (a (M - 1)) (a M) = 1
              ∨ primeSums3 (a (M - 2)) (a (M - 1)) (a M) = 2 := by omega
          rcases hcases with h1' | h2'
          · exact h1 M hM h1'
          · exact h2 M hM h2'
  exact fun N hN => (key N hN).1


theorem primeSums3_le_two_all (hExt : Ext) (N : ℕ) (hN : 3 ≤ N) :
    primeSums3 (a (N - 2)) (a (N - 1)) (a N) ≤ 2 := by
  rcases eq_or_lt_of_le hN with h3 | h4
  · subst h3
    simpa using primeSums3_base.le
  · exact primeSums3_le_two hExt (by omega)

/-- **Surjectivity input** (the open part of the OEIS conjecture): every positive integer `m` is
admissible at `m` distinct stages.  The Hasler wiki justifies it only heuristically, by the
k-tuple conjecture. -/
private def SurjInput : Prop := ∀ m : ℕ, 1 ≤ m → ∃ s : Finset ℕ, s.card = m ∧ ∀ N ∈ s, m ∈ Adm N

/-- **The counting argument** behind surjectivity: if `m` is admissible at `m` distinct stages
and never appears, the map `N ↦ a (N + 1)` is an injection from those `m` stages into the `m - 1`
values `1, …, m - 1` (each is `< m` by minimality, positive by `next_pos`, and distinct by
injectivity of `a`), which is impossible. -/
theorem appears_of_adm_many (hExt : Ext) {m : ℕ} (hm : 1 ≤ m) (s : Finset ℕ)
    (hcard : s.card = m) (hAdm : ∀ N ∈ s, m ∈ Adm N) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra hcon
  have hnever : ∀ n, 1 ≤ n → a n ≠ m := by
    intro n hn h
    exact hcon ⟨n, hn, h⟩
  have hmem : ∀ N ∈ s, 1 ≤ m ∧ m ∉ tab N := by
    intro N hN
    have h := hAdm N hN
    simp only [Adm, Set.mem_ofPred_eq] at h
    exact ⟨h.1, h.2.1⟩
  have hle : ∀ N ∈ s, next (tab N) ≤ m := by
    intro N hN
    obtain ⟨hm1, hm2⟩ := hmem N hN
    by_cases h3 : 3 ≤ N
    · rw [next_eq_sInf h3]
      exact Nat.sInf_le (hAdm N hN)
    · rw [next_small_spec (by omega)]
      exact Nat.sInf_le ⟨hm1, hm2⟩
  have hne : ∀ N ∈ s, next (tab N) ≠ m := by
    intro N hN h
    exact hnever (N + 1) (by omega) (by rw [a_succ]; exact h)
  have hlt : ∀ N ∈ s, next (tab N) < m := fun N hN => lt_of_le_of_ne (hle N hN) (hne N hN)
  have hinj : Set.InjOn (fun N => next (tab N)) ↑s := by
    intro N hN N' hN' h
    have h1 : a (N + 1) = a (N' + 1) := by rw [a_succ, a_succ]; exact h
    have h2 := injOn hExt (show 1 ≤ N + 1 by omega) (show 1 ≤ N' + 1 by omega) h1
    omega
  have hmaps : Set.MapsTo (fun N => next (tab N)) ↑s ↑(Finset.Icc 1 (m - 1)) := by
    intro N hN
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨next_pos hExt N, by have := hlt N hN; omega⟩
  have hbound : s.card ≤ (Finset.Icc 1 (m - 1)).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Icc] at hbound
  omega

theorem surj_of_adm (hExt : Ext) (h : SurjInput) :
    Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  intro m hm
  obtain ⟨s, hcard, hAdm⟩ := h m hm
  obtain ⟨n, hn1, hn2⟩ := appears_of_adm_many hExt hm s hcard hAdm
  exact ⟨n, hn1, hn2⟩

theorem main_of (hExt : Ext) (hsurj : Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  ⟨fun n hn => a_pos hExt (n := n) hn, injOn hExt, hsurj⟩

/-! ## 5. The reduction: the pinned statement from the three open inputs -/

/-- Case `c = 1` of the greedy step: one prime among the three old sums, one prime wanted among the
three new sums. -/
def H1 : Prop :=
  ∀ N, 3 ≤ N → primeSums3 (a (N - 2)) (a (N - 1)) (a N) = 1 → (Adm N).Nonempty

/-- Case `c = 0` of the greedy step: no prime among the three old sums, two wanted among the three
new sums. -/
def H2 : Prop :=
  ∀ N, 3 ≤ N → primeSums3 (a (N - 2)) (a (N - 1)) (a N) = 0 → (Adm N).Nonempty

/-- The surjectivity input: every positive integer is admissible at arbitrarily many stages. -/
def H3 : Prop := SurjInput

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a329412.main := by
  intro h1 h2 h3
  have hExt : Ext := Ext_from_cases (fun N _ hc => Ext_two (by omega) hc) h1 h2
  exact main_of hExt (surj_of_adm hExt h3)

end OMA.R_oeis_a329412_R1
