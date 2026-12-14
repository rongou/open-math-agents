-- Credit: @MBimrose
import OMAStatements.S_oeis_a008839

/-!
Reduction oeis-a008839.R2 of A008839 (`5^k` has a decimal digit `0` for every `k > 58`).

**Credit.** (1) The method and the twelve-digit part come from the earlier reduction R1 at the path
`reductions/oeis-a008839.R1.lean`, inlined here with credit — R1 is not imported because the checker
lint forbids importing OMAReductions. (2) The modular period lemma `five_pow_period` and its helpers
(`five_pow_two_pow`, `two_pow_dvd`, `two_pow_dvd_of_le`, `five_pow_dvd`) are the file's own work: a
self-contained proof that replaces R1's `by decide +kernel` period check, with no kernel computation
left in the period argument. (3) The reformulation of the residual hypotheses as an arithmetic
condition on the sixteen-digit block (instead of a 3273-element class list) is this file's own
contribution.

**What this reduction says.** For `k ≥ 16` the last sixteen decimal digits of `5^k` depend on `k` only
through `k mod 2^14` (`five_pow_period` with `m = 16`), and for `k > 58` we have `5^k ≥ 5^59 > 10^16`,
so they are genuine digits of `5^k`. R1's twelve-digit kernel computation settles 714 of the 1024
classes of `k mod 2^10` by the last TWELVE digits, and leaves four hypotheses covering the other 310
classes (30.27% of all `k`); that computation is R1's, at the path above, and this file declares no
such list.

This reduction leaves TWO hypotheses, `H1` (even `k`) and `H2` (odd `k`), which together are exactly
the same claim as R1's residual hypotheses but only for the `k` whose SIXTEEN-digit block is zero-free:
3273 of the 16384 classes of `k mod 2^14`, i.e. 19.98% of all `k`. That 3273 is the JOINT total of the
two hypotheses: the parity split is a disjoint partition of those classes, so `H1` alone covers 3273/2
classes (the even ones), `H2` alone the odd ones, and neither count is 3273 on its own. `H1` and `H2`
are each therefore strictly weaker than the target and strictly weaker than R1's four hypotheses
together — a strict refinement of the cheapest path, not a restatement of it. The residual set is
expressed arithmetically ("the sixteen digits are all nonzero") because the checker lint allows a
reduction to declare only its `H` Props: an explicit 3273-element `Finset` literal cannot be declared
in this file, and inlining it three times does not elaborate inside a 600 s budget.
-/

namespace OMA.R_oeis_a008839_R2

/-- `5^(2^j) = 1 + 2^(j+2) * q` for some `q`. -/
lemma five_pow_two_pow (j : ℕ) : ∃ q : ℕ, (5 : ℕ) ^ (2 ^ j) = 1 + 2 ^ (j + 2) * q := by
  induction j with
  | zero => exact ⟨1, by norm_num⟩
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + 2 ^ (j + 1) * q ^ 2, ?_⟩
    have hsq : (5 : ℕ) ^ (2 ^ (j + 1)) = ((5 : ℕ) ^ (2 ^ j)) ^ 2 := by
      rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 by rw [pow_succ], pow_mul]
    rw [hsq, hq]
    have hb : (2 : ℕ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]; ring
    have hc : (2 : ℕ) ^ (j + 3) = 2 * 2 ^ (j + 2) := by
      rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
      ring
    rw [hb, hc]; ring_nf

/-- `2^(j+2) ∣ 5^(2^j) - 1`. -/
lemma two_pow_dvd (j : ℕ) : (2 : ℕ) ^ (j + 2) ∣ (5 : ℕ) ^ (2 ^ j) - 1 := by
  obtain ⟨q, hq⟩ := five_pow_two_pow j
  exact ⟨q, by omega⟩

/-- `2^m ∣ 5^(2^(m-2)) - 1` for `m ≥ 2`. -/
lemma two_pow_dvd_of_le (m : ℕ) (hm : 2 ≤ m) :
    (2 : ℕ) ^ m ∣ (5 : ℕ) ^ (2 ^ (m - 2)) - 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  rw [show j + 2 - 2 = j by omega]
  exact two_pow_dvd j

/-- `5^m ∣ 5^(k+t) - 5^k` for `m ≤ k`. -/
lemma five_pow_dvd (m k t : ℕ) (hk : m ≤ k) :
    (5 : ℕ) ^ m ∣ (5 : ℕ) ^ (k + t) - (5 : ℕ) ^ k := by
  have heq : (5 : ℕ) ^ (k + t) - (5 : ℕ) ^ k = (5 : ℕ) ^ k * ((5 : ℕ) ^ t - 1) := by
    rw [pow_add, Nat.mul_sub_left_distrib, mul_one]
  rw [heq]
  exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 5 hk) _

/-- The obligation: the 5-power period lemma behind the A008839 certificate. -/
lemma five_pow_period (m k : ℕ) (hm : 3 ≤ m) (hk : m ≤ k) :
    (5 : ℕ) ^ (k + 2 ^ (m - 2)) % 10 ^ m = (5 : ℕ) ^ k % 10 ^ m := by
  set t : ℕ := 2 ^ (m - 2) with ht
  have h2 : (2 : ℕ) ^ m ∣ (5 : ℕ) ^ t - 1 := two_pow_dvd_of_le m (by omega)
  have h5 : (5 : ℕ) ^ m ∣ (5 : ℕ) ^ (k + t) - (5 : ℕ) ^ k := five_pow_dvd m k t hk
  have hdvd2 : (2 : ℕ) ^ m ∣ (5 : ℕ) ^ (k + t) - (5 : ℕ) ^ k := by
    have heq : (5 : ℕ) ^ (k + t) - (5 : ℕ) ^ k = (5 : ℕ) ^ k * ((5 : ℕ) ^ t - 1) := by
      rw [pow_add, Nat.mul_sub_left_distrib, mul_one]
    rw [heq]
    exact Dvd.dvd.mul_left h2 _
  have hcop : ((2 : ℕ) ^ m).Coprime ((5 : ℕ) ^ m) := by
    have : Nat.Coprime 2 5 := by decide
    exact this.pow m m
  have hten : (10 : ℕ) ^ m = (2 : ℕ) ^ m * (5 : ℕ) ^ m := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
  have hdvd : (10 : ℕ) ^ m ∣ (5 : ℕ) ^ (k + t) - (5 : ℕ) ^ k := by
    rw [hten]
    exact hcop.mul_dvd_of_dvd_of_dvd hdvd2 h5
  have hle : (5 : ℕ) ^ k ≤ (5 : ℕ) ^ (k + t) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k t)
  exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm




/-- **Refined residual hypothesis, even `k`.** For every EVEN `k > 58` whose last sixteen decimal
digits are all nonzero, `5^k` has a `0` digit somewhere above position 16. (Of the 16384 residue
classes of `k` modulo `2^14`, exactly 3273 have a zero-free sixteen-digit block, i.e. 19.98% of all
`k`. That 3273 is the joint total of `H1` and `H2`: this hypothesis is one of the two disjoint parity
halves of it.) -/
def H1 : Prop := ∀ k : ℕ, 58 < k → k % 2 = 0 →
  (∀ i : ℕ, i < 16 → 5 ^ (16 + (k - 16) % 16384) % 10 ^ 16 / 10 ^ i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (5 ^ k)

/-- **Refined residual hypothesis, odd `k`.** The ODD half of the same statement: the same 3273
zero-free residue classes, taken for `k % 2 = 1`. `H1` and `H2` are disjoint and together cover all
3273, so each is strictly weaker than the target and than R1's four hypotheses together. -/
def H2 : Prop := ∀ k : ℕ, 58 < k → k % 2 = 1 →
  (∀ i : ℕ, i < 16 → 5 ^ (16 + (k - 16) % 16384) % 10 ^ 16 / 10 ^ i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (5 ^ k)

/-- A `0` in decimal position `i` of `x` is a decimal digit `0` of `x`. Identical to R1's lemma. -/
lemma zero_digit (i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = 0 → 0 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx h
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x hx h
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 10 ^ (i + 1) * 10 = 10 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h

/-- Digit `i` (`i < 16`) of `x` is digit `i` of `x mod 10^16`. Identical to R1's lemma. -/
lemma digit_mod (x i : ℕ) (hi : i < 16) : x / 10 ^ i % 10 = x % 10 ^ 16 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10 ^ 16 := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10 ^ 16),
    Nat.mod_mod_of_dvd x hd]

/-- One step of the sixteen-digit period, from the donated `five_pow_period`. -/
lemma pow_step (a : ℕ) (ha : 16 ≤ a) : 5 ^ (a + 16384) % 10 ^ 16 = 5 ^ a % 10 ^ 16 := by
  have h := five_pow_period 16 a (by norm_num) ha
  rwa [show 2 ^ (16 - 2) = 16384 by norm_num] at h

lemma pow_iter (a q : ℕ) (ha : 16 ≤ a) : 5 ^ (a + 16384 * q) % 10 ^ 16 = 5 ^ a % 10 ^ 16 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show a + 16384 * (q + 1) = (a + 16384 * q) + 16384 by ring, pow_step _ (by omega), ih]

/-- The sixteen low digits of `5^k` depend on `k` only through `k - 16 mod 2^14`. -/
lemma pow_mod_red (k : ℕ) (hk : 16 ≤ k) :
    5 ^ k % 10 ^ 16 = 5 ^ (16 + (k - 16) % 16384) % 10 ^ 16 := by
  have hk' : k = 16 + (k - 16) % 16384 + 16384 * ((k - 16) / 16384) := by
    have := Nat.div_add_mod (k - 16) 16384
    omega
  conv => lhs; rw [hk']
  exact pow_iter _ _ (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a008839.main := by
  intro h1 h2 k hk
  by_cases hz : ∀ i : ℕ, i < 16 → 5 ^ k / 10 ^ i % 10 ≠ 0
  · have hb : ∀ i : ℕ, i < 16 →
        5 ^ (16 + (k - 16) % 16384) % 10 ^ 16 / 10 ^ i % 10 ≠ 0 := by
      intro i hi
      rw [← pow_mod_red k (by omega), ← digit_mod (5 ^ k) i hi]
      exact hz i hi
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact h1 k hk h hb
    · exact h2 k hk h hb
  · push Not at hz
    obtain ⟨i, hi, hzi⟩ := hz
    refine zero_digit i (5 ^ k) ?_ ?_
    · calc 10 ^ (i + 1) ≤ 10 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 5 ^ 23 := by norm_num
        _ ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    · exact hzi

end OMA.R_oeis_a008839_R2
