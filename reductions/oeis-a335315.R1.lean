import OMAStatements.S_oeis_a335315
import Mathlib

-- Reduction oeis-a335315.R1 of A335315: Lexicographically earliest sequence of distinct positive integers such that the sum of digits of any consecutive pair of terms div
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves everything except the surjectivity of `a`:
* the greedy step is always defined: if `t` is the digit sum of the last term, the number
  `10^k * 11...1` (with `10^(t+1) - t` ones) is admissible, since the pair digit sum is
  `10^(t+1)`, which divides the concatenation (`adm_nonempty`);
* hence every term is positive and the terms are distinct (`a_pos`, `a_inj`);
* every adjacent concatenation is composite: its digit sum `s` divides it and `2 ≤ s < cat`
  (`composite`), so the second conjecture of the entry holds outright.
Surjectivity is split at 100: `H1` (every `m ≤ 100` occurs; numerically all of them occur among
the first 117 terms) and `H2` (every `m > 100` occurs, the open part).
-/

namespace OMA.R_oeis_a335315_R1

open OMA.S_oeis_a335315

/-- The finite range of the permutation claim: every `m` in `[1, 100]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The open tail of the permutation claim: every `m > 100` occurs. -/
def H2 : Prop := ∀ m : ℕ, 100 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- A positive number has a positive digit sum. -/
theorem digitSum_pos {n : ℕ} (hn : 0 < n) : 0 < digitSum n := by
  unfold digitSum
  by_contra h
  have h0 : (Nat.digits 10 n).sum = 0 := by omega
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast := Nat.getLast_digit_ne_zero 10 (m := n) (by omega)
  have hall := List.sum_eq_zero_iff.mp h0
  exact hlast (hall _ (List.getLast_mem hne))

/-- The digit sum is at most the number. -/
theorem digitSum_le (n : ℕ) : digitSum n ≤ n := Nat.digit_sum_le 10 n

/-- Every step of the greedy rule has an admissible candidate: with `t` the digit sum of the
last term, `m = 10^k * 11...1` (with `10^(t+1) - t` ones) has digit sum `10^(t+1) - t`, so the
pair digit sum is `10^(t+1)`, which divides the concatenation. -/
theorem adm_nonempty (L : List ℕ) :
    ∃ m : ℕ, 0 < m ∧ m ∉ L ∧
      (digitSum (L.getLastD 0) + digitSum m) ∣ cat (L.getLastD 0) m := by
  set x := L.getLastD 0
  set t := digitSum x
  have ht : t < 10 ^ (t + 1) := by
    have : t + 1 < 10 ^ (t + 1) := Nat.lt_pow_self (by norm_num)
    omega
  set r := 10 ^ (t + 1) - t with hr
  have hr1 : 1 ≤ r := by omega
  set y := Nat.ofDigits 10 (List.replicate r 1) with hy
  have hdy : Nat.digits 10 y = List.replicate r 1 := by
    rw [hy]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      rw [List.eq_of_mem_replicate hl]
      norm_num
    · intro h
      rw [List.getLast_replicate]
      norm_num
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · exfalso
      rw [h, Nat.digits_zero] at hdy
      have := congrArg List.length hdy
      simp at this
      omega
    · exact h
  set k := L.sum + t + 1 with hk
  set m := 10 ^ k * y with hm
  have hdm : Nat.digits 10 m = List.replicate k 0 ++ List.replicate r 1 := by
    rw [hm, Nat.digits_base_pow_mul (by norm_num) hy0, hdy]
  have hsum : digitSum m = r := by
    unfold digitSum
    rw [hdm, List.sum_append, List.sum_replicate, List.sum_replicate]
    simp
  have hlen : (Nat.digits 10 m).length = k + r := by
    rw [hdm, List.length_append, List.length_replicate, List.length_replicate]
  have hm0 : 0 < m := by positivity
  refine ⟨m, hm0, ?_, ?_⟩
  · intro hmem
    have h1 : m ≤ L.sum := List.le_sum_of_mem hmem
    have h2 : k < 10 ^ k := Nat.lt_pow_self (by norm_num)
    have h3 : 10 ^ k ≤ m := by
      rw [hm]
      exact Nat.le_mul_of_pos_right _ hy0
    omega
  · have hd : digitSum x + digitSum m = 10 ^ (t + 1) := by
      rw [hsum]
      omega
    rw [hd]
    unfold cat
    rw [hlen]
    apply Nat.dvd_add
    · apply Dvd.dvd.mul_left
      exact Nat.pow_dvd_pow 10 (by omega)
    · rw [hm]
      apply Dvd.dvd.mul_right
      exact Nat.pow_dvd_pow 10 (by omega)

/-- The greedy choice is admissible. -/
theorem next_spec (L : List ℕ) :
    0 < next L ∧ next L ∉ L ∧
      (digitSum (L.getLastD 0) + digitSum (next L)) ∣ cat (L.getLastD 0) (next L) := by
  have hne : ({m : ℕ | 0 < m ∧ m ∉ L ∧
      (digitSum (L.getLastD 0) + digitSum m) ∣ cat (L.getLastD 0) m} : Set ℕ).Nonempty :=
    adm_nonempty L
  have := Nat.sInf_mem hne
  exact this

theorem terms_succ (k : ℕ) : terms (k + 1) = terms k ++ [next (terms k)] := rfl

theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_append, ih]; rfl

theorem terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    rw [terms_succ]
    apply List.Nodup.append ih (List.nodup_singleton _)
    intro z hz hz'
    rw [List.mem_singleton] at hz'
    exact (next_spec (terms k)).2.1 (hz' ▸ hz)

theorem terms_pos (k : ℕ) : ∀ z ∈ terms k, 0 < z := by
  induction k with
  | zero => intro z hz; simp [terms] at hz; omega
  | succ k ih =>
    intro z hz
    rw [terms_succ, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | hz
    · exact ih z hz
    · rw [hz]; exact (next_spec (terms k)).1

theorem terms_getD_succ (k i : ℕ) (h : i < k + 1) :
    (terms (k + 1)).getD i 0 = (terms k).getD i 0 := by
  rw [terms_succ, List.getD_append _ _ _ _ (by rw [terms_length]; exact h)]

theorem terms_getD_le (k K i : ℕ) (hk : k ≤ K) (h : i < k + 1) :
    (terms K).getD i 0 = (terms k).getD i 0 := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    rw [this]
  | succ K ih =>
    rcases Nat.lt_or_ge K k with hK | hK
    · have : k = K + 1 := by omega
      rw [this]
    · rw [terms_getD_succ K i (by omega), ih hK]

theorem a_eq (n K : ℕ) (hn : 1 ≤ n) (hK : n - 1 ≤ K) : a n = (terms K).getD (n - 1) 0 := by
  unfold a
  rw [terms_getD_le (n - 1) n (n - 1) (by omega) (by omega),
    terms_getD_le (n - 1) K (n - 1) hK (by omega)]

theorem getD_mem_terms (K i : ℕ) (h : i < K + 1) : (terms K).getD i 0 ∈ terms K := by
  rw [List.getD_eq_getElem _ _ (by rw [terms_length]; exact h)]
  exact List.getElem_mem _

theorem a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  rw [a_eq n n hn (by omega)]
  exact terms_pos n _ (getD_mem_terms n (n - 1) (by omega))

theorem a_inj (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  set K := max i j
  rw [a_eq i K hi (by omega), a_eq j K hj (by omega)] at h
  have hiK : i - 1 < (terms K).length := by rw [terms_length]; omega
  have hjK : j - 1 < (terms K).length := by rw [terms_length]; omega
  rw [List.getD_eq_getElem _ _ hiK, List.getD_eq_getElem _ _ hjK] at h
  have := (List.Nodup.getElem_inj_iff (terms_nodup K)).mp h
  omega

/-- The last entry of `terms k` is `a (k + 1)`. -/
theorem lastD_terms (k : ℕ) : (terms k).getLastD 0 = a (k + 1) := by
  rw [a_eq (k + 1) k (by omega) (by omega)]
  cases k with
  | zero => rfl
  | succ j =>
    rw [terms_succ]
    have hl := terms_length j
    simp [List.getLastD_eq_getLast?, hl]

/-- The next entry after `terms k` is `a (k + 2)`. -/
theorem next_terms (k : ℕ) : next (terms k) = a (k + 2) := by
  rw [a_eq (k + 2) (k + 1) (by omega) (by omega), terms_succ]
  have hl := terms_length k
  simp [hl]

theorem composite (n : ℕ) (hn : 1 ≤ n) : ¬ (cat (a n) (a (n + 1))).Prime := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hs := (next_spec (terms k)).2.2
  rw [lastD_terms, next_terms] at hs
  have hx := a_pos (k + 1) (by omega)
  have hm := a_pos (k + 2) (by omega)
  set x := a (k + 1)
  set m := a (k + 2)
  show ¬ (cat x m).Prime
  intro hp
  have h2 : 2 ≤ digitSum x + digitSum m := by
    have := digitSum_pos hx
    have := digitSum_pos hm
    omega
  have hlt : digitSum x + digitSum m < cat x m := by
    have h1 := digitSum_le x
    have h2 := digitSum_le m
    have hl : 1 ≤ (Nat.digits 10 m).length := by
      have : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      exact List.length_pos_of_ne_nil this
    have hp10 : 10 ≤ 10 ^ (Nat.digits 10 m).length := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ (Nat.digits 10 m).length := Nat.pow_le_pow_right (by norm_num) hl
    unfold cat
    nlinarith
  rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ hs) with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335315.main := by
  intro h1 h2
  refine ⟨⟨fun n hn => a_pos n hn, fun i hi j hj h => a_inj i j hi hj h, ?_⟩,
    fun n hn => composite n hn⟩
  intro m hm
  have hm1 : 1 ≤ m := hm
  rcases Nat.lt_or_ge 100 m with h | h
  · obtain ⟨n, hn, e⟩ := h2 m h
    exact ⟨n, hn, e⟩
  · obtain ⟨n, hn, e⟩ := h1 m hm1 h
    exact ⟨n, hn, e⟩

end OMA.R_oeis_a335315_R1

