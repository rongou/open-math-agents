import FormalConjectures.OEIS.«108864»

/-!
The counterexample is 815634435. This shortens the proof merged in
https://github.com/lefttosolve2/open-math-agents/pull/218398 by passing the
computed divisor sum directly into the greedy-fold argument. The counterexample
and the finite certificate for its index are unchanged.
-/

open OeisA108864 ArithmeticFunction

private lemma gsub (n r : ℕ) (ds : List ℕ) (h : (ds.filter fun d => decide (d ∣ n)).sum ≤ r) :
    ds.foldl (fun m d => if d ∣ n ∧ d ≤ m then m - d else m) r =
      r - (ds.filter fun d => decide (d ∣ n)).sum := by
  induction ds generalizing r with
  | nil => simp
  | cons d ds ih =>
    by_cases hd : d ∣ n <;> simp [hd] at h ⊢
    · rw [if_pos (by omega), ih _ (by omega)]; omega
    · exact ih _ h

private lemma pdef (n s : ℕ) (h : ∑ d ∈ n.properDivisors, d = s)
    (h₁ : 0 < s) (h₂ : s ≤ n) : perfectDeficiency n = n - s := by
  let L := (List.range n).filter fun d => decide (d ∣ n)
  have e : L.toFinset = n.properDivisors := by ext; simp [L, Nat.mem_properDivisors, and_comm]
  have hL : L.sum = s := by
    rw [← h, ← e]
    simpa [L] using (List.sum_toFinset id (List.nodup_range.filter _ : L.Nodup)).symm
  rw [perfectDeficiency, List.range_succ, List.foldl_append, gsub n n (List.range n) (hL ▸ h₂), hL]
  simp [show ¬ n ≤ n - s by omega]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OeisA108864.conjecture) := by
  intro hall
  let n := 815634435
  have h : sigma 1 n = 1631268864 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by decide : n ≠ 0)]
    decide +kernel
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have hn : A n := ⟨by decide, by rw [pdef _ 815634429 (by omega) (by decide) (by decide)]; decide⟩
  let S : Finset ℕ :=
    {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24,
      26, 28, 30, 32, 40, 42, 44, 50, 52, 60, 64, 68, 72, 110, 120, 126, 128, 130,
      136, 144, 150, 152, 180, 184, 204, 228, 256, 315, 462, 496, 512, 528, 592,
      656, 750, 884, 1012, 1024, 1155}
  have hc : 58 < Nat.count A n := by
    rw [Nat.count_eq_card_filter_range]
    apply lt_of_lt_of_le (b := S.card) (by decide)
    apply Finset.card_le_card
    simpa [Finset.subset_iff] using (show ∀ d ∈ S, d < n ∧ A d by decide +kernel)
  exact (by decide : ¬Even n) (by simpa [a, Nat.nth_count hn] using hall _ hc)
