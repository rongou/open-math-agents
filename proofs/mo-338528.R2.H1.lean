import OMAReductions.R_mo_338528_R2

-- Credit: @bigdegenenergy

namespace OMA.Mo338528Prefix

open OMA.S_mo_338528 (u)

private def admissible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  ∀ j < n, ∀ i < j,
    ((a j : ℤ) - a i) * ((n : ℤ) - j) ≠ ((m : ℤ) - a j) * ((j : ℤ) - i)

private theorem bounded_prefix (n : ℕ) : ∃ b : ℕ, ∀ i < n, u i ≤ b := by
  induction n with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (u n), fun i hi => ?_⟩
    by_cases e : i = n
    · subst i
      exact le_max_right _ _
    · exact (hb i (by omega)).trans (le_max_left _ _)

private theorem greedy (n : ℕ) : IsLeast {m | admissible u n m} (u n) := by
  change IsLeast {m : ℕ | ∀ j < n, ∀ i < j,
    ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((m : ℤ) - u j) * ((j : ℤ) - i)} (u n)
  rw [u.eq_def n]
  refine ⟨Nat.sInf_mem ?_, fun m hm => Nat.sInf_le hm⟩
  obtain ⟨b, hb⟩ := bounded_prefix n
  refine ⟨b + b * n + 1, ?_⟩
  intro j hj i hi
  have hb' : (u j : ℤ) ≤ b := by exact_mod_cast hb j hj
  have hd : 0 ≤ (n : ℤ) - j := by omega
  have he : 1 ≤ (j : ℤ) - i := by omega
  have hz : 0 ≤ (b : ℤ) + (b : ℤ) * n + 1 - u j := by
    have := mul_nonneg (show (0 : ℤ) ≤ b by positivity) (show (0 : ℤ) ≤ n by positivity)
    linarith
  push_cast
  apply ne_of_lt
  calc
    ((u j : ℤ) - u i) * ((n : ℤ) - j) ≤ (b : ℤ) * ((n : ℤ) - j) :=
      mul_le_mul_of_nonneg_right (by omega) hd
    _ ≤ (b : ℤ) * n := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    _ < ((b : ℤ) + (b : ℤ) * n + 1 - u j) * 1 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left he hz

private theorem not_three {i j n v : ℕ} (hij : i < j) (hjn : j < n)
    (hi : u i = v) (hj : u j = v) (hn : u n = v) : False := by
  have ha : admissible u n (u n) := (greedy n).1
  exact ha j hjn i hij (by rw [hi, hj, hn, sub_self, zero_mul, zero_mul])

private theorem fiber_pair {v i j : ℕ} (hij : i < j) (hi : u i = v) (hj : u j = v) :
    Set.ncard {n : ℕ | u n = v} = 2 := by
  refine Set.ncard_eq_two.mpr ⟨i, j, hij.ne, ?_⟩
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    by_contra! h
    by_cases hni : n < i
    · exact not_three hni hij hn hi hj
    · by_cases hnj : n < j
      · exact not_three (by omega) hnj hi hn hj
      · exact not_three hij (by omega) hi hj hn
  · rintro (rfl | rfl) <;> assumption

private def table (n : ℕ) : ℕ :=
  ([0, 0, 1, 1, 4, 3, 8, 2, 2, 5, 7, 4, 5, 8, 16, 3, 7, 14,
    12, 23, 16, 12, 25, 31, 13, 6, 11, 28, 11, 17, 9, 9, 22, 34, 6] : List ℕ)[n]?.getD 0

-- Check the cross-product inequality at every pair of earlier indices.
private def test (n m : ℕ) : Bool :=
  (List.range n).all fun j => (List.range j).all fun i =>
    decide (((table j : ℤ) - table i) * ((n : ℤ) - j) ≠
      ((m : ℤ) - table j) * ((j : ℤ) - i))

private theorem test_spec (n m : ℕ) : test n m = true ↔ admissible table n m := by
  simp [test, admissible, List.all_eq_true, List.mem_range]

-- Check both admissibility of the listed value and exclusion of smaller values.
private def verify (n : ℕ) : Bool :=
  test n (table n) && (List.range (table n)).all (fun m => !test n m)

private theorem verify_spec (n : ℕ) : verify n = true ↔
    admissible table n (table n) ∧ ∀ m < table n, ¬ admissible table n m := by
  have blocked (m : ℕ) : test n m = false ↔ ¬ admissible table n m := by
    rw [← test_spec]
    cases test n m <;> simp
  simp [verify, List.all_eq_true, List.mem_range, test_spec, blocked]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem verified (n : ℕ) (hn : n < 35) : verify n = true := by
  interval_cases n <;> decide

private theorem prefix_correct (n : ℕ) (hn : n < 35) : u n = table n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have same (m : ℕ) : admissible u n m ↔ admissible table n m := by
      unfold admissible
      constructor <;> intro h j hj i hi
      · simpa only [ih j hj (hj.trans hn), ih i (hi.trans hj) (hi.trans (hj.trans hn))]
          using h j hj i hi
      · rw [ih j hj (hj.trans hn), ih i (hi.trans hj) (hi.trans (hj.trans hn))]
        exact h j hj i hi
    have hc := (verify_spec n).mp (verified n hn)
    have hu : admissible u n (u n) := (greedy n).1
    apply le_antisymm ((greedy n).2 ((same _).mpr hc.1))
    exact le_of_not_gt fun hlt => hc.2 _ hlt ((same _).mp hu)

private theorem table_pair (v : ℕ) (hv : v < 10) :
    ∃ i j : ℕ, i < j ∧ j < 35 ∧ table i = v ∧ table j = v := by
  interval_cases v
  · exact ⟨0, 1, by decide, by decide, rfl, rfl⟩
  · exact ⟨2, 3, by decide, by decide, rfl, rfl⟩
  · exact ⟨7, 8, by decide, by decide, rfl, rfl⟩
  · exact ⟨5, 15, by decide, by decide, rfl, rfl⟩
  · exact ⟨4, 11, by decide, by decide, rfl, rfl⟩
  · exact ⟨9, 12, by decide, by decide, rfl, rfl⟩
  · exact ⟨25, 34, by decide, by decide, rfl, rfl⟩
  · exact ⟨10, 16, by decide, by decide, rfl, rfl⟩
  · exact ⟨6, 13, by decide, by decide, rfl, rfl⟩
  · exact ⟨30, 31, by decide, by decide, rfl, rfl⟩

theorem result : ∀ v : ℕ, v < 10 → Set.ncard {n : ℕ | u n = v} = 2 := by
  intro v hv
  obtain ⟨i, j, hij, hj, hi, hjv⟩ := table_pair v hv
  exact fiber_pair hij ((prefix_correct i (hij.trans hj)).trans hi) ((prefix_correct j hj).trans hjv)

end OMA.Mo338528Prefix

theorem OMA.solution : OMA.R_mo_338528_R2.H1 := OMA.Mo338528Prefix.result
