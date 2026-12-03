import OMAStatements.S_oeis_a090072

/- @KoaOkano's original counterexample duplicates the first 53 terms of the
orbit of 10001. A sufficiently wide duplication preserves any prescribed
finite set of palindrome times, so the classification contradicts itself. -/
open OMA.S_oeis_a090072

private theorem duplicate (n k : ℕ) (hn : 0 < n) (hk : (Nat.digits 10 n).length ≤ k) :
    revNum ((10^k+1)*n) = (10^k+1)*revNum n ∧
    (isPalindrome n → isPalindrome ((10^k+1)*n)) := by
  let l := Nat.digits 10 n
  have hw : l.length + (k-l.length) = k := by dsimp [l]; omega
  have split := Nat.digits_append_zeroes_append_digits (b := 10) (m := n) (n := n)
    (k := k-l.length) (by decide) hn
  change l ++ List.replicate (k - l.length) 0 ++ l = _ at split
  rw [hw, show n+10^k*n = (10^k+1)*n by ring] at split
  constructor
  · unfold revNum
    rw [← split]
    simp only [List.reverse_append, List.reverse_replicate, Nat.ofDigits_append,
      List.length_reverse, List.length_replicate, Nat.ofDigits_replicate_zero, zero_add]
    rw [← Nat.mul_assoc, ← pow_add, hw]
    ring
  · intro h
    change l.reverse = l at h
    unfold isPalindrome
    rw [← split]
    simp [h, List.append_assoc]

private theorem transfer (i n : ℕ) (hn : 0 < n) :
    ∃ K : ℕ, ∀ k ≥ K, i ∈ palindromeSteps n → i ∈ palindromeSteps ((10^k+1)*n) := by
  induction i generalizing n with
  | zero => exact ⟨(Nat.digits 10 n).length, fun k hk => (duplicate n k hn hk).2⟩
  | succ i ih =>
    obtain ⟨K,hK⟩ := ih (revAdd n) (by unfold revAdd; omega)
    refine ⟨max (Nat.digits 10 n).length K, fun k hk => ?_⟩
    change isPalindrome (revAdd^[i+1] n) → isPalindrome (revAdd^[i+1] ((10^k+1)*n))
    simp only [Function.iterate_succ_apply]
    have step : revAdd ((10^k+1)*n) = (10^k+1)*revAdd n := by
      unfold revAdd
      rw [(duplicate n k hn ((le_max_left _ _).trans hk)).1, Nat.mul_add]
    rw [step]
    exact hK k ((le_max_right _ _).trans hk)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090072.main) := by
  rintro ⟨bounds, classify⟩
  have finite := (bounds 10001 (by decide)).1
  have count := (classify 10001 (by decide)).mpr (Or.inr rfl)
  choose K hK using fun i => transfer i 10001 (by decide)
  let k := finite.toFinset.sup K
  let m := (10 ^ k + 1) * 10001
  have hm : 10001 < m := by
    have hp : 0 < 10^k := pow_pos (by decide) k
    dsimp [m]; omega
  have hm' : 1 ≤ m := by omega
  have sub : palindromeSteps 10001 ⊆ palindromeSteps m :=
    fun i hi => hK i k (Finset.le_sup (f := K) (finite.mem_toFinset.mpr hi)) hi
  have lower := Set.ncard_le_ncard sub (bounds m hm').1
  have upper := (bounds m hm').2
  rcases (classify m hm').mp (by omega) with eq | eq <;> omega
