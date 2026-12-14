import OMAStatements.S_oeis_a090072

/-!
OEIS A090072, statement #15887, first disproof #20253, desk note #95922,
and the block-duplication argument in #175486.
The first witness separated the two copies of 10001 by 26 decimal places.
For shift k, the first 53 terms contain at least twelve palindromes exactly
when k = 24 or k ≥ 26. At width 24 the two blocks overlap and the orbit
diverges from simple duplication at step 51, then hits a palindrome at
step 52. At width 25 that last term is no longer palindromic.
-/

open OMA.S_oeis_a090072 Nat Finset Function

private def copy (k n : ℕ) := n + 10^k * n

private instance (n : ℕ) : Decidable (isPalindrome n) :=
  by unfold isPalindrome; infer_instance

private def hits (n : ℕ) := (range 53).filter fun i => isPalindrome (revAdd^[i] n)

private lemma block {n k : ℕ} (hn : 0 < n) (hk : (digits 10 n).length ≤ k) :
    revAdd (copy k n) = copy k (revAdd n) ∧ (isPalindrome n → isPalindrome (copy k n)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have split := digits_append_zeroes_append_digits (k := d) (n := n) (by decide : 1 < 10) hn
  unfold revAdd revNum copy isPalindrome
  rw [← split]
  constructor
  · simp [ofDigits_append, pow_add]
    ring
  · intro h; simp [h, List.append_assoc]

private theorem wide (k : ℕ) (hk : 26 ≤ k) : hits 10001 ⊆ hits (copy k 10001) := by
  let u (i : ℕ) := revAdd^[i] 10001
  have sizes : ∀ i : Fin 53, 0 < u i ∧ (digits 10 (u i)).length ≤ 26 := by decide
  have next (i : ℕ) (hi : i < 53) := block (sizes ⟨i, hi⟩).1 ((sizes ⟨i, hi⟩).2.trans hk)
  have orbit (i : ℕ) (hi : i < 53) : revAdd^[i] (copy k 10001) = copy k (u i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega), (next i (by omega)).1]
      simp [u, iterate_succ_apply']
  intro i hi
  obtain ⟨hr, hp⟩ := mem_filter.mp hi
  have h := mem_range.mp hr
  exact mem_filter.mpr ⟨hr, (orbit i h) ▸ (next i h).2 hp⟩

set_option maxRecDepth 16384 in
private theorem widths (k : ℕ) : 12 ≤ (hits (copy k 10001)).card ↔ k = 24 ∨ 26 ≤ k := by
  by_cases h : 26 ≤ k
  · have base : 12 ≤ (hits 10001).card := by decide
    simpa [h] using base.trans (card_le_card (wide k h))
  · have small : ∀ i : Fin 26, 12 ≤ (hits (copy i 10001)).card ↔ i.val = 24 := by decide
    simpa [h] using small ⟨k,by omega⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090072.main) := by
  rintro ⟨bounds, classify⟩
  let n := copy 24 10001
  have hn : 1 ≤ n := by decide
  obtain ⟨hf, hu⟩ := bounds n hn
  have hs : (hits n : Set ℕ) ⊆ palindromeSteps n := fun _ hi => (mem_filter.mp hi).2
  have hl := Set.ncard_le_ncard hs hf
  rw [Set.ncard_coe_finset] at hl
  have hc : 12 ≤ (hits n).card := (widths 24).2 (Or.inl rfl)
  have := (classify n hn).mp (by omega)
  norm_num [n, copy] at this
