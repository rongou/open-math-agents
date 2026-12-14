import OMAStatements.S_oeis_a340488
open List



open OMA.S_oeis_a340488

namespace OMA.A340488Proof

lemma xPrefix_length (n : ℕ) : (xPrefix n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => simpa only [xPrefix, length_append, length_singleton] using congrArg (· + 1) ih

lemma x_step (n : ℕ) : x (n + 2) = x (n + 1) ^^^ y (n + 1) := by
  unfold x y
  simp only [Nat.add_sub_cancel, xPrefix]
  rw [getD_append_right _ _ _ _ (by simp [xPrefix_length])]
  simp [x, xPrefix_length]

lemma xPrefix_succ (n : ℕ) : xPrefix (n + 1) = xPrefix n ++ [x (n + 1)] := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [x_step]
    rfl

lemma xPrefix_map (n : ℕ) :
    xPrefix n = (range n).map (fun i => x (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xPrefix_succ, ih, range_succ, map_append]
    rfl

lemma y_succ (n : ℕ) : y (n + 1) = (xPrefix n).count (x (n + 1)) := by
  unfold y
  rw [Nat.add_sub_cancel, xPrefix_succ]
  have ht : (xPrefix n ++ [x (n + 1)]).take n = xPrefix n := by
    simpa only [xPrefix_length] using
      (take_left (l₁ := xPrefix n) (l₂ := [x (n + 1)]))
  rw [ht]

lemma y_xor (n : ℕ) : y (n + 1) = x (n + 1) ^^^ x (n + 2) := by
  rw [x_step, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma xor_cancel (u v : ℕ) : u ^^^ v ^^^ v = u := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

lemma telescope (m j c : ℕ) :
    ((range' j m).map (fun t => y (t + 1))).foldl (· ^^^ ·) c =
      c ^^^ x (j + 1) ^^^ x (j + m + 1) := by
  induction m generalizing j c with
  | zero => simp
  | succ m ih =>
    rw [range'_succ, map_cons, foldl_cons, ih, y_xor]
    simp only [← Nat.xor_assoc, xor_cancel]
    congr 2
    omega

lemma suffix_xor (n j : ℕ) (hj : j ≤ n) :
    (((range n).map (fun i => y (i + 1))).drop j).foldl (· ^^^ ·) 0 =
      x (j + 1) ^^^ x (n + 1) := by
  rw [← map_drop, range_eq_range', drop_range']
  simp only [Nat.mul_one, Nat.zero_add, telescope, Nat.zero_xor]
  congr 2
  omega

lemma suffix_count (n : ℕ) :
    ((range n).filter (fun j =>
      (((range n).map (fun i => y (i + 1))).drop j).foldl (· ^^^ ·) 0 = 0)).length =
      y (n + 1) := by
  rw [y_succ, xPrefix_map, count_eq_countP, countP_map,
    countP_eq_length_filter]
  congr 1
  apply filter_congr
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt (mem_range.mp hj)
  apply Bool.eq_iff_iff.mpr
  simp [suffix_xor n j hjn]

lemma aPrefix_map (n : ℕ) :
    aPrefix n = (range n).map (fun i => y (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [aPrefix, ih, suffix_count, range_succ, map_append]
    rfl

end OMA.A340488Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a340488.main := by
  intro n hn
  rw [a, OMA.A340488Proof.aPrefix_map]
  rw [getD_eq_getElem _ _ (by simpa using (show n - 1 < n by omega))]
  simp only [getElem_map, getElem_range]
  congr 1
  omega