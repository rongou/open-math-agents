import OMAStatements.S_oeis_a351723

/-!
# A351723: the upper bound by the preceding two terms

The set contains both every square and its successor. Above any x ≥ 9 the next
such pair is greater than x and bounded by 2x + 1. The remaining x from 2 to 8
can be covered using 4, 5, 8, 9 and 10. Consequently the third clause of the
original statement holds unconditionally. The other clauses remain as hypotheses.
-/

namespace OMA.R_oeis_a351723_R1

open OMA.S_oeis_a351723
open Filter Topology

def H1 : Prop :=
  (∀ n : ℕ, 0 < n → a n < 2 * n) ∧
  (∃ L : ℝ, Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 L))

def H2 : Prop :=
  (∀ m : ℕ, (¬ ∃ w s : ℕ, s ∈ S ∧ m = w ^ 2 + s) ↔ (m = 7 ∨ m = 487)) ∧
  (∀ m : ℕ, (¬ ∃ w s : ℕ, s ∈ S ∧ m = w ^ 3 + s) ↔ (m = 7 ∨ m = 87 ∨ m = 267)) ∧
  (∀ k : ℕ, (k = 2 ∨ k = 3) → ∀ m : ℕ, m % 4 ≠ 3 →
    ∃ w s : ℕ, s ∈ S ∧ m = 4 * w ^ k + s)

private theorem square_mem (t : ℕ) : t ^ 2 ∈ S :=
  ⟨t, 0, 0, by simp⟩

private theorem sq_succ_mem (t : ℕ) : t ^ 2 + 1 ∈ S :=
  ⟨t, 1, 0, by simp⟩

private theorem eight_mem : 8 ∈ S := ⟨2, 2, 0, by norm_num⟩

private theorem two_values_above {x : ℕ} (hx : 2 ≤ x) :
    ∃ u v : ℕ, u ∈ S ∧ v ∈ S ∧ x < u ∧ u < v ∧ v ≤ 2 * x + 1 := by
  have h4 : 4 ∈ S := by simpa using (square_mem 2)
  have h5 : 5 ∈ S := by simpa using (sq_succ_mem 2)
  have h9 : 9 ∈ S := by simpa using (square_mem 3)
  have h10 : 10 ∈ S := by simpa using (sq_succ_mem 3)
  by_cases h : x < 9
  · by_cases h' : x < 4
    · exact ⟨4, 5, h4, h5, h', by decide, by omega⟩
    by_cases h'' : x = 4
    · exact ⟨5, 8, h5, eight_mem, by omega, by decide, by omega⟩
    by_cases h''' : x < 8
    · exact ⟨8, 9, eight_mem, h9, h''', by decide, by omega⟩
    exact ⟨9, 10, h9, h10, h, by decide, by omega⟩
  let t := Nat.sqrt x
  have ht : 3 ≤ t := Nat.le_sqrt'.mpr (by omega)
  have htsq : t ^ 2 ≤ x := Nat.sqrt_le' x
  have hnext : x < (t + 1) ^ 2 := Nat.lt_succ_sqrt' x
  refine ⟨(t + 1) ^ 2, (t + 1) ^ 2 + 1, square_mem _, sq_succ_mem _, hnext, by omega, ?_⟩
  nlinarith [Nat.mul_le_mul_right t ht]

private theorem S_infinite : S.Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun x => ?_)
  exact ⟨(x + 1) ^ 2, square_mem _, by nlinarith⟩

theorem subadditivity (n : ℕ) (hn : 4 < n) :
    a n ≤ a (n - 1) + a (n - 2) := by
  have hinf : (Set.ofPred (· ∈ S)).Infinite := S_infinite
  have hx : 2 ≤ a (n - 2) := by
    have h := Nat.le_nth (p := (· ∈ S)) (n := n - 2 - 1) (fun hf => (hinf hf).elim)
    unfold a
    omega
  have hxy : a (n - 2) < a (n - 1) := Nat.nth_strictMono hinf (by omega)
  obtain ⟨u, v, hu, hv, hxu, huv, hvx⟩ := two_values_above hx
  obtain ⟨i, _, hi⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ S)) hu
  obtain ⟨j, _, hj⟩ := Nat.exists_lt_card_nth_eq (p := (· ∈ S)) hv
  have hxi : n - 2 - 1 < i := (Nat.nth_lt_nth hinf).1 (hi ▸ hxu)
  have hij : i < j := (Nat.nth_lt_nth hinf).1 (by simpa only [hi, hj] using huv)
  have hzv : a n ≤ v := by
    rw [← hj]
    exact (Nat.nth_le_nth hinf).2 (by omega)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351723.main := by
  rintro ⟨hbound, hlimit⟩ ⟨hsq, hcub, hscaled⟩
  exact ⟨hbound, hlimit, subadditivity, hsq, hcub, hscaled⟩

end OMA.R_oeis_a351723_R1
