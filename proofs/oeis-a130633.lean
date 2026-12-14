import OMAStatements.S_oeis_a130633

/-!
OEIS A130633, additive persistence of Fibonacci numbers.
Credit: @OnyxZeroCool (shorter proof).
The folding idea comes from the earlier proof of this theorem by @luizhferreira.
Source: https://github.com/lefttosolve2/open-math-agents/pull/213506

When the digit sum is at most nine, adding blocks of four or five digits
preserves the sum. The folded value is the residue modulo 9999 or 99999.
The low block also satisfies a congruence modulo 400 or 160, respectively.
The five-digit test rules out every index except 0, 60 and 96 modulo 120.
The four-digit test excludes those three classes. Both tests apply from
F(26) onward, and we check F(16) through F(25) directly.
-/

open OMA.S_oeis_a130633

namespace FibBlocks

private lemma splitOne (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  by_cases h : x = 0
  · simp [digitSum, h]
  · simp only [digitSum, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h,
      List.sum_cons]

private lemma noCarry (x y : ℕ) (h : digitSum x + digitSum y < 10) :
    digitSum (x + y) = digitSum x + digitSum y := by
  by_cases hx : x = 0
  · simp [hx, digitSum]
  rw [splitOne x, splitOne y] at h
  have ih := noCarry (x / 10) (y / 10) (by omega)
  rw [splitOne (x + y), splitOne x, splitOne y,
    show (x + y) / 10 = x / 10 + y / 10 by omega, ih]
  omega
termination_by x
decreasing_by omega

private def wt (x : ℕ) : ℕ :=
  x % 10 + x / 10 % 10 + x / 100 % 10 + x / 1000 % 10 + x / 10000

private lemma four (x : ℕ) :
    digitSum x = x % 10 + x / 10 % 10 + x / 100 % 10 + x / 1000 % 10 +
      digitSum (x / 10000) := by
  rw [splitOne x, splitOne (x / 10), splitOne (x / 10 / 10),
    splitOne (x / 10 / 10 / 10)]
  simp only [Nat.div_div_eq_div_mul, Nat.reduceMul, Nat.add_assoc]

private lemma small {x : ℕ} (h : x < 100000) : digitSum x = wt x := by
  rw [four, splitOne (x / 10000), show x / 10000 / 10 = 0 by omega]
  have z : digitSum 0 = 0 := by simp [digitSum]
  unfold wt
  omega

private lemma blocks (x b : ℕ) (hb : b = 10000 ∨ b = 100000) :
    digitSum x = digitSum (x % b) + digitSum (x / b) := by
  rw [small (show x % b < 100000 by rcases hb with rfl | rfl <;> omega), four x]
  unfold wt
  rcases hb with rfl | rfl
  · omega
  · rw [splitOne (x / 10000), Nat.div_div_eq_div_mul]
    norm_num
    omega

-- Folding the higher blocks never causes a carry under the digit budget.
private lemma fold (x b : ℕ) (hb : b = 10000 ∨ b = 100000)
    (hx : 0 < x) (h : digitSum x < 10) :
    0 < x % (b - 1) ∧ digitSum (x % (b - 1)) = digitSum x ∧
      x % (b - 1) = x % b + x / b % (b - 1) := by
  have bound (z : ℕ) (hz : z < b) : z ≤ digitSum z * (b / 10) := by
    rw [small (show z < 100000 by omega)]
    have e1 := Nat.mod_add_div (z / 10) 10
    have e2 := Nat.mod_add_div (z / 100) 10
    have e3 := Nat.mod_add_div (z / 1000) 10
    norm_num [Nat.div_div_eq_div_mul] at e1 e2 e3
    unfold wt
    rcases hb with rfl | rfl <;> norm_num <;> omega
  by_cases hxb : x < b
  · have := bound x hxb
    have lt : x < b - 1 := by rcases hb with rfl | rfl <;> norm_num at * <;> omega
    rw [Nat.mod_eq_of_lt lt]
    exact ⟨hx, rfl, by simp [Nat.mod_eq_of_lt hxb, Nat.div_eq_of_lt hxb]⟩
  have hb' : 1 < b := by omega
  rw [blocks x b hb] at h ⊢
  obtain ⟨hu, he, _⟩ := fold (x / b) b hb (Nat.div_pos (by omega) (by omega)) (by omega)
  have ht := bound (x % b) (Nat.mod_lt _ (by omega))
  have hr := bound (x / b % (b-1)) ((Nat.mod_lt _ (by omega : 0 < b-1)).trans_le (by omega))
  have low : x % b + x / b % (b-1) < b-1 := by
    rw [he] at hr
    rcases hb with rfl | rfl <;> norm_num at ht hr ⊢ <;> omega
  have eq : x % (b-1) = x % b + x / b % (b-1) := by
    rw [← Nat.mod_eq_of_lt low, Nat.add_mod_mod]
    rcases hb with rfl | rfl <;> norm_num <;> omega
  rw [eq, noCarry _ _ (by omega), he]
  exact ⟨by omega, rfl, rfl⟩
termination_by x
decreasing_by exact Nat.div_lt_self hx hb'

-- A candidate last block t must be congruent to x modulo u. Its digit
-- weight plus that of the folded upper blocks must fit in nine units.
private def possible (b u x : ℕ) : Bool :=
  let r := x % (b - 1)
  decide (wt r < 10) && (List.range (r / u + 1)).any fun j =>
    let t := x % u + u * j
    decide (t < r) && decide (wt t + wt (r - t) < 10)

private def special (i : ℕ) : Bool := i == 0 || i == 60 || i == 96

private def scan (M : ℕ) (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, i, a, b => i == 0 && a == 0 && b == 1
  | k+1, i, a, b => ok i a && scan M ok k ((i+1) % 120) b ((a+b) % M)

private def test4 (i a : ℕ) := !special i || !possible 10000 400 a
private def test5 (i a : ℕ) := special i || !possible 100000 160 a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem cycle4 : scan (9999 * 400) test4 600 0 0 1 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem cycle5 : scan (99999 * 160) test5 2160 0 0 1 = true := by decide

private theorem necessary (x b u : ℕ) (hb : b = 10000 ∨ b = 100000)
    (hu : u ∣ b) (hx : b ≤ x) (h : digitSum x < 10) :
    possible b u (x % ((b - 1) * u)) = true := by
  obtain ⟨_, hr, eq⟩ := fold x b hb (by omega) h
  have ht := Nat.mod_lt x (show 0 < b by omega)
  have hl := Nat.mod_lt x (show 0 < b-1 by omega)
  rw [blocks x b hb] at h
  obtain ⟨hp, hv, _⟩ := fold (x/b) b hb (Nat.div_pos hx (by omega)) (by omega)
  unfold possible
  simp only [Nat.mod_mul_right_mod, Nat.mod_mul_left_mod, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.mem_range]
  refine ⟨?_, (x % b) / u, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), ?_⟩
  · rw [← small (by omega), hr, blocks x b hb]
    exact h
  · have last : x % u + u * (x % b / u) = x % b := by
      simpa only [Nat.mod_mod_of_dvd _ hu] using Nat.mod_add_div (x % b) u
    rw [last, eq, Nat.add_sub_cancel_left, ← small (by omega), ← small (by omega), hv]
    exact ⟨by omega, h⟩

-- A successful scan returns to its initial state, so after any number of
-- Fibonacci steps there is a nonempty certified suffix (restart at the end).
private lemma forever {M : ℕ} (hM : 1 < M) {ok : ℕ → ℕ → Bool} {period : ℕ}
    (start : scan M ok (period+1) 0 0 1 = true) (n : ℕ) :
    ok (n % 120) (Nat.fib n % M) = true := by
  have invariant : ∃ k, scan M ok (k+1) (n % 120) (Nat.fib n % M)
      (Nat.fib (n+1) % M) = true := by
    induction n with
    | zero => exact ⟨period, by simpa [Nat.mod_eq_of_lt hM] using start⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      rw [scan, Bool.and_eq_true, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_mod_mod,
        ← Nat.fib_add_two] at hk
      rcases k with _ | k
      · have ht := hk.2
        simp only [scan, Bool.and_eq_true, beq_iff_eq] at ht
        exact ⟨period, by rw [ht.1.1, ht.1.2, ht.2]; exact start⟩
      · exact ⟨k, hk.2⟩
  obtain ⟨k, hk⟩ := invariant
  rw [scan, Bool.and_eq_true] at hk
  exact hk.1

theorem largeSum (n : ℕ) (hn : 15 < n) : 10 ≤ digitSum (Nat.fib n) := by
  by_cases h : n < 26
  · interval_cases n <;> decide
  have big : 100000 ≤ Nat.fib n :=
    le_trans (by decide : 100000 ≤ Nat.fib 26) (Nat.fib_mono (by omega))
  by_contra! hsmall
  cases hi : special (n % 120) with
  | false =>
    have pass := forever (by decide : 1 < 99999 * 160) cycle5 n
    have cand := necessary (Nat.fib n) 100000 160 (.inr rfl) (by decide) big hsmall
    simp only [test5, hi, Bool.false_or, Bool.not_eq_true'] at pass
    exact Bool.false_ne_true (pass.symm.trans cand)
  | true =>
    have pass := forever (by decide : 1 < 9999 * 400) cycle4 n
    have cand := necessary (Nat.fib n) 10000 400 (.inl rfl) (by decide) (by omega) hsmall
    simp only [test4, hi, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at pass
    exact Bool.false_ne_true (pass.symm.trans cand)

private lemma reaches (x : ℕ) : ∃ j : ℕ, digitSum^[j] x < 10 := by
  by_cases h : x < 10
  · exact ⟨0, h⟩
  have lt : digitSum x < x := by
    rw [splitOne]
    have : digitSum (x / 10) ≤ x / 10 := Nat.digit_sum_le _ _
    omega
  obtain ⟨j, hj⟩ := reaches (digitSum x)
  exact ⟨j+1, by rw [Function.iterate_succ_apply]; exact hj⟩
termination_by x

end FibBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a130633.main := by
  intro n hn
  have h := FibBlocks.largeSum n hn
  have h0 := h.trans (Nat.digit_sum_le 10 (Nat.fib n))
  have hmem : digitSum^[persistence (Nat.fib n)] (Nat.fib n) < 10 :=
    Nat.sInf_mem (s := {j : ℕ | digitSum^[j] (Nat.fib n) < 10}) (FibBlocks.reaches _)
  by_contra! hle
  rcases (show persistence (Nat.fib n) = 0 ∨ persistence (Nat.fib n) = 1 by omega) with e | e
  · rw [e] at hmem
    exact (Nat.not_lt.mpr h0) hmem
  · rw [e] at hmem
    exact (Nat.not_lt.mpr h) hmem
