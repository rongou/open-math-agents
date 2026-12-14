-- Credit: @MBimrose
import OMAStatements.S_oeis_a213187

/-!
# OEIS A213187 — reduction R2: the exact decomposition of the target

Reduction `oeis-a213187.R2` of the target `∀ b ≥ 3, ∃ k, a^[k] b = 4` (statement in
`OMAStatements/S_oeis_a213187.lean`; `p`, `a` are imported, **not** redefined).

Every lemma below is sorry-free and uses no extra assumption: the file reduces the target to the
three hypotheses `H1`, `H2`, `H3` below (and proves the reduction is exact, `characterisation`).

Definitions:
* `p n = sInf {q | n < q ∧ q.Prime ∧ (2*(n+1) - q).Prime}` (`0` when the set is empty);
* `a n = (p n + 1)/2` if `4 ∣ p n + 1`, else `p n`.

## What is proved here (new for this problem in the repo)

* `adm_le_two_mul`, `p_le_two_mul`, `p_le_two_mul_sub_one`: the admissible prime is at most `2n`,
  and at most `2n - 1` for `n ≥ 2` (as `2n` is even, hence not prime).  Hence
  `a_le_two_mul_sub_one : 2 ≤ n → a n ≤ 2n - 1` and `a_le_two_mul : a n ≤ 2n`, with
  `iterate_le_two_pow_mul : a^[k] b ≤ 2^k * b` (the orbit never grows faster than doubling).
* `a_eq_of_not_dvd`, `a_eq_half_of_dvd`, `a_gt_iff`, `a_lt_iff`, `a_odd_prime_of_gt`,
  `even_of_dvd`: for `n ≥ 2` a step does exactly one of three things: it **strictly increases**
  (then `a n = p n`, an odd prime `≡ 1 mod 4`, so this needs `n ≥ 3`), it **strictly decreases**
  (in exactly the two cases of `a_lt_iff`: the halving branch with `p n ≤ 2n - 2`, or `p n = 0`),
  or it **is stationary** (`a n = n`; by `a_self_iff` this means `n` even and `p n = 2n - 1`,
  an instance of which is `n = 2`, where `p 2 = 3`).  A decreasing halving step lands on an
  even number until it reaches `0` (`even_of_dvd`, `a_eq_zero_of_p_eq_zero`).
* `a_self_iff`: `a n = n ↔ 2 ∣ n ∧ p n = 2n - 1`.
* `a_zero_iff`, `a_ge_three`: for `n ≥ 3` the orbit leaves `[3, ∞)` only by hitting `0`; hitting
  `0` is exactly `p n = 0`, i.e. a **failure of Goldbach** at `2(n+1)`.
* `not_zero_of_hits_four`: an orbit that hits `4` never hits `0`.
* `eventually_periodic_of_bounded`: a bounded orbit is eventually periodic (pigeonhole).
* **`characterisation`** — the exact decomposition of the target: it is equivalent to the conjunction of
  (1) `p n ≠ 0` for all `n ≥ 3` (binary Goldbach on the evens `2(n+1) ≥ 8`),
  (2) eventual periodicity of every orbit from `b ≥ 3`,
  (3) every periodic orbit from `b ≥ 3` passing through `4`.
  Hence a counterexample must be (i) a Goldbach zero (`p n = 0`), (ii) an unbounded orbit that
  never becomes eventually periodic, or (iii) a periodic orbit that avoids `4`.
-/

namespace OMA.R_oeis_a213187_R2

open OMA.S_oeis_a213187

/-- **H1** (Goldbach on the evens `2(n+1) ≥ 8`): the least admissible prime never takes its `sInf`
default. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → p n ≠ 0

/-- **H2**: every orbit starting at `b ≥ 3` is eventually periodic. -/
def H2 : Prop := ∀ b : ℕ, 3 ≤ b → ∃ i j : ℕ, i < j ∧ a^[i] b = a^[j] b

/-- **H3**: every periodic orbit starting at `b ≥ 3` passes through `4`. -/
def H3 : Prop := ∀ b : ℕ, 3 ≤ b → ∀ k : ℕ, 1 ≤ k → a^[k] b = b → ∃ i : ℕ, a^[i] b = 4

/-! ### The admissible prime: existence, minimality, size bounds -/

theorem p_eq_zero_iff (n : ℕ) : p n = 0 ↔ ¬ ∃ q, (n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime) := by
  constructor
  · intro h ⟨q, hq⟩
    have hne : ({q | (n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime)} : Set ℕ).Nonempty := ⟨q, hq⟩
    have hmem : p n ∈ {q | (n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime)} := Nat.sInf_mem hne
    rw [h] at hmem
    have := hmem.2.1.two_le
    omega
  · intro h
    have hempty : ({q | n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime} : Set ℕ) = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 h3
      exact h ⟨q, h1, h2, h3⟩
    simp [p, hempty]

theorem p_pos_adm {n : ℕ} (h : 0 < p n) : (n < p n ∧ (p n).Prime ∧ (2 * (n + 1) - p n).Prime) := by
  have hne : ({q | n < q ∧ Nat.Prime q ∧ Nat.Prime (2 * (n + 1) - q)} : Set ℕ).Nonempty :=
    Nat.nonempty_of_pos_sInf (s := {q | n < q ∧ Nat.Prime q ∧ Nat.Prime (2 * (n + 1) - q)})
      (by simpa [p] using h)
  exact Nat.sInf_mem hne

theorem p_le_adm {n q : ℕ} (h : (n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime)) : p n ≤ q :=
  Nat.sInf_le (s := {q | n < q ∧ Nat.Prime q ∧ Nat.Prime (2 * (n + 1) - q)}) h

/-- **Minimality engine.**  If `q` is admissible and no smaller number is, then `p n = q`. -/
theorem p_eq_of_witness {n q : ℕ} (h : (n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime)) (hmin : ∀ q' < q, ¬ (n < q' ∧ q'.Prime ∧ (2 * (n + 1) - q').Prime)) : p n = q := by
  have hle : p n ≤ q := p_le_adm h
  have hpos : 0 < p n := by
    rcases Nat.eq_zero_or_pos (p n) with h0 | h0
    · rw [p_eq_zero_iff] at h0
      exact (h0 ⟨q, h⟩).elim
    · exact h0
  have hadm : (n < p n ∧ (p n).Prime ∧ (2 * (n + 1) - p n).Prime) := p_pos_adm hpos
  have hge : q ≤ p n := by
    by_contra hc
    exact hmin (p n) (by omega) hadm
  omega

/-- An admissible prime for `n` is at most `2n` (`2(n+1) - q ≥ 2`). -/
theorem adm_le_two_mul {n q : ℕ} (h : (n < q ∧ q.Prime ∧ (2 * (n + 1) - q).Prime)) : q ≤ 2 * n := by
  obtain ⟨-, -, hq⟩ := h
  have h2 : 2 ≤ 2 * (n + 1) - q := hq.two_le
  omega

theorem p_le_two_mul (n : ℕ) : p n ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos (p n) with h | h
  · omega
  · exact adm_le_two_mul (p_pos_adm h)

/-- For `n ≥ 2` the admissible prime is at most `2n - 1`: `2n` is even, hence not prime. -/
theorem p_le_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) : p n ≤ 2 * n - 1 := by
  rcases Nat.eq_zero_or_pos (p n) with h | h
  · omega
  · have hle : p n ≤ 2 * n := p_le_two_mul n
    have hne : p n ≠ 2 * n := by
      intro he
      have hprime : (2 * n).Prime := he ▸ (p_pos_adm h).2.1
      rcases hprime.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    omega

/-! ### Behaviour of one step -/

theorem a_eq_of_not_dvd {n : ℕ} (h : ¬ 4 ∣ p n + 1) : a n = p n := by
  unfold a
  rw [if_neg h]

theorem a_eq_half_of_dvd {n : ℕ} (h : 4 ∣ p n + 1) : a n = (p n + 1) / 2 := by
  unfold a
  rw [if_pos h]

/-- In the halving branch, `2 * a n = p n + 1`. -/
theorem two_mul_a_half {n : ℕ} (h : 4 ∣ p n + 1) : 2 * ((p n + 1) / 2) = p n + 1 := by
  rw [mul_comm]
  exact Nat.div_mul_cancel (Nat.dvd_trans (by norm_num : 2 ∣ 4) h)

theorem a_eq_zero_of_p_eq_zero {n : ℕ} (h : p n = 0) : a n = 0 := by
  have h4 : ¬ (4 ∣ 0 + 1) := by norm_num
  simp [a, h, h4]

theorem a_zero_iff (n : ℕ) : a n = 0 ↔ p n = 0 := by
  constructor
  · intro h
    by_contra hp
    have hadm := p_pos_adm (Nat.pos_of_ne_zero hp)
    by_cases h4 : 4 ∣ p n + 1
    · have h2 := two_mul_a_half h4
      rw [a_eq_half_of_dvd h4] at h
      have h3 : 3 ≤ p n := by
        have := hadm.2.1.two_le
        omega
      clear h4
      omega
    · rw [a_eq_of_not_dvd h4] at h
      have := hadm.2.1.two_le
      omega
  · exact a_eq_zero_of_p_eq_zero

theorem a_zero : a 0 = 0 := by
  refine a_eq_zero_of_p_eq_zero ?_
  rw [p_eq_zero_iff]
  rintro ⟨q, hq1, hq2, hq3⟩
  have h1 : 2 ≤ q := hq2.two_le
  have h2 : 2 * (0 + 1) - q = 0 := by omega
  rw [h2] at hq3
  have := hq3.two_le
  omega

/-! ### The five small values -/

/-- No admissible prime below `3` for `n = 1`. -/
theorem p_one : p 1 = 2 := by
  refine p_eq_of_witness ⟨by norm_num, by norm_num, by norm_num⟩ ?_
  intro q' hq' h
  obtain ⟨h1, h2, h3⟩ := h
  omega

theorem p_two : p 2 = 3 := by
  refine p_eq_of_witness ⟨by norm_num, by norm_num, by norm_num⟩ ?_
  intro q' hq' h
  obtain ⟨h1, h2, h3⟩ := h
  omega

/-- `4` is the only candidate for `n = 3`, and it is not prime. -/
theorem p_three : p 3 = 5 := by
  refine p_eq_of_witness ⟨by norm_num, by norm_num, by norm_num⟩ ?_
  intro q' hq' h
  obtain ⟨h1, h2, h3⟩ := h
  have hq4 : q' = 4 := by omega
  subst hq4
  norm_num at h2

theorem p_four : p 4 = 5 := by
  refine p_eq_of_witness ⟨by norm_num, by norm_num, by norm_num⟩ ?_
  intro q' hq' h
  obtain ⟨h1, h2, h3⟩ := h
  omega

/-- `6` is the only candidate for `n = 5`, and it is not prime. -/
theorem p_five : p 5 = 7 := by
  refine p_eq_of_witness ⟨by norm_num, by norm_num, by norm_num⟩ ?_
  intro q' hq' h
  obtain ⟨h1, h2, h3⟩ := h
  have hq6 : q' = 6 := by omega
  subst hq6
  norm_num at h2

theorem a_one : a 1 = 2 := by rw [a, p_one]; norm_num

theorem a_two : a 2 = 2 := by rw [a, p_two]; norm_num

theorem a_three : a 3 = 5 := by rw [a, p_three]; norm_num

theorem a_four : a 4 = 5 := by rw [a, p_four]; norm_num

theorem a_five : a 5 = 4 := by rw [a, p_five]; norm_num

/-- `a n ≤ 2n - 1` for `n ≥ 2`. -/
theorem a_le_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) : a n ≤ 2 * n - 1 := by
  rcases Nat.eq_zero_or_pos (p n) with h | h
  · rw [a_eq_zero_of_p_eq_zero h]
    omega
  · have hle : p n ≤ 2 * n - 1 := p_le_two_mul_sub_one hn
    by_cases h4 : 4 ∣ p n + 1
    · have h2 := two_mul_a_half h4
      rw [a_eq_half_of_dvd h4]
      clear h4
      omega
    · rw [a_eq_of_not_dvd h4]
      omega

/-- **The orbit never grows faster than doubling: `a n ≤ 2n`.** -/
theorem a_le_two_mul (n : ℕ) : a n ≤ 2 * n := by
  match n with
  | 0 => rw [a_zero]
  | 1 => rw [a_one]
  | (m + 2) => have := a_le_two_mul_sub_one (n := m + 2) (by omega); omega

theorem iterate_le_two_pow_mul (b k : ℕ) : a^[k] b ≤ 2 ^ k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc a (a^[k] b) ≤ 2 * a^[k] b := a_le_two_mul _
      _ ≤ 2 * (2 ^ k * b) := by omega
      _ = 2 ^ (k + 1) * b := by ring

/-! ### Increase, decrease, and fixed points -/

/-- A decreasing step (halving branch) gives an even number. -/
theorem even_of_dvd {n : ℕ} (h : 4 ∣ p n + 1) : 2 ∣ a n := by
  rw [a_eq_half_of_dvd h]
  have h2 := two_mul_a_half h
  exact ⟨(p n + 1) / 4, by omega⟩

/-- **Growth criterion.**  For `n ≥ 2`, the orbit strictly increases exactly when the halving
branch is not taken. -/
theorem a_gt_iff {n : ℕ} (hn : 2 ≤ n) : n < a n ↔ ¬ 4 ∣ p n + 1 ∧ n < p n := by
  constructor
  · intro h
    have hnot : ¬ 4 ∣ p n + 1 := by
      intro h4
      have h2 := two_mul_a_half h4
      rw [a_eq_half_of_dvd h4] at h
      have hle : p n ≤ 2 * n - 1 := p_le_two_mul_sub_one hn
      clear h4
      omega
    refine ⟨hnot, ?_⟩
    rw [a_eq_of_not_dvd hnot] at h
    exact h
  · rintro ⟨h4, hlt⟩
    rw [a_eq_of_not_dvd h4]
    exact hlt

/-- **Descent criterion.**  For `n ≥ 2`, the orbit strictly decreases exactly in the two
degenerate cases: the halving branch with `p n ≤ 2n - 2`, or `p n = 0`. -/
theorem a_lt_iff {n : ℕ} (hn : 2 ≤ n) :
    a n < n ↔ (4 ∣ p n + 1 ∧ p n ≤ 2 * n - 2) ∨ p n = 0 := by
  constructor
  · intro h
    by_cases hp : p n = 0
    · exact Or.inr hp
    · have hnlt : n < p n := (p_pos_adm (Nat.pos_of_ne_zero hp)).1
      by_cases h4 : 4 ∣ p n + 1
      · left
        refine ⟨h4, ?_⟩
        have h2 := two_mul_a_half h4
        rw [a_eq_half_of_dvd h4] at h
        clear h4
        omega
      · rw [a_eq_of_not_dvd h4] at h
        omega
  · rintro (⟨h4, hle⟩ | hp)
    · have h2 := two_mul_a_half h4
      rw [a_eq_half_of_dvd h4]
      clear h4
      omega
    · rw [a_eq_zero_of_p_eq_zero hp]
      omega

/-- **For `n ≥ 3`, every increasing step lands on an odd prime `≡ 1 mod 4`.** -/
theorem a_odd_prime_of_gt {n : ℕ} (hn : 3 ≤ n) (h : n < a n) :
    (a n).Prime ∧ a n % 4 = 1 ∧ a n % 2 = 1 := by
  obtain ⟨hnotdvd, hgt⟩ := (a_gt_iff (by omega)).1 h
  have hadm : (n < p n ∧ (p n).Prime ∧ (2 * (n + 1) - p n).Prime) := p_pos_adm (by omega)
  have hprime : (p n).Prime := hadm.2.1
  have h5 : 5 ≤ p n := by
    rcases hadm.2.1.eq_two_or_odd with h2 | hodd
    · omega
    · omega
  have haeq : a n = p n := a_eq_of_not_dvd hnotdvd
  have hmod4 : ¬ (p n + 1) % 4 = 0 := by
    intro hc
    exact hnotdvd (Nat.dvd_of_mod_eq_zero hc)
  have hmod2 : p n % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
  have hmod : p n % 4 = 1 := by omega
  exact ⟨haeq ▸ hprime, haeq ▸ hmod, haeq ▸ hmod2⟩

/-- **Fixed points.**  For `n ≥ 1`, `a n = n` iff `n` is even and `p n = 2n - 1`. -/
theorem a_self_iff {n : ℕ} (hn : 1 ≤ n) : a n = n ↔ 2 ∣ n ∧ p n = 2 * n - 1 := by
  constructor
  · intro h
    by_cases h4 : 4 ∣ p n + 1
    · have hone : p n + 1 = 2 * n := by
        have h2 := two_mul_a_half h4
        rw [a_eq_half_of_dvd h4] at h
        clear h4
        omega
      have heven : 2 ∣ n := by
        obtain ⟨m, hm⟩ := h4
        exact ⟨m, by omega⟩
      exact ⟨heven, by omega⟩
    · rw [a_eq_of_not_dvd h4] at h
      have hp : p n = 0 := by
        by_contra hp
        have hnlt : n < p n := (p_pos_adm (Nat.pos_of_ne_zero hp)).1
        omega
      omega
  · rintro ⟨heven, hp⟩
    have h4 : 4 ∣ p n + 1 := by
      obtain ⟨m, hm⟩ := heven
      exact ⟨m, by omega⟩
    have h2 := two_mul_a_half h4
    rw [a_eq_half_of_dvd h4]
    clear h4
    omega

/-! ### The small orbits: `0`, `1`, `2` and the `4 ↔ 5` cycle -/

theorem iterate_zero_apply (k : ℕ) : a^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, a_zero]

theorem iterate_succ_of_a_eq_zero {n : ℕ} (h : a n = 0) (k : ℕ) : a^[k + 1] n = 0 := by
  have hs : a^[k + 1] n = a^[k] (a n) := Function.iterate_succ_apply (f := a) k n
  rw [hs, h, iterate_zero_apply]

theorem iterates_two (k : ℕ) : a^[k] 2 = 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, a_two]

/-- Iterates of `4` stay in `{4, 5}` (the `2`-cycle). -/
theorem iterates_four_or_five (k : ℕ) : a^[k] 4 = 4 ∨ a^[k] 4 = 5 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · right; rw [h, a_four]
    · left; rw [h, a_five]

theorem iterate_two_four : a^[2] 4 = 4 := by
  rw [show (2 : ℕ) = 1 + 1 by omega, Function.iterate_succ_apply', Function.iterate_one, a_four,
    a_five]

theorem a_ne_one (n : ℕ) : a n ≠ 1 := by
  intro h
  by_cases hp : p n = 0
  · rw [a_eq_zero_of_p_eq_zero hp] at h; omega
  · have hadm := p_pos_adm (Nat.pos_of_ne_zero hp)
    by_cases h4 : 4 ∣ p n + 1
    · have h2 := two_mul_a_half h4
      rw [a_eq_half_of_dvd h4] at h
      have h3 : 3 ≤ p n := by
        have := hadm.2.1.two_le
        omega
      clear h4
      omega
    · rw [a_eq_of_not_dvd h4] at h
      have := hadm.2.1.two_le
      omega

/-- For `n ≥ 3`, if `p n` is not the `sInf` default then one step stays `≥ 3`: the orbit leaves
`[3, ∞)` only through `p n = 0`, i.e. a Goldbach failure. -/
theorem a_ge_three {n : ℕ} (hn : 3 ≤ n) (hp : p n ≠ 0) : 3 ≤ a n := by
  have hadm := p_pos_adm (Nat.pos_of_ne_zero hp)
  have hnlt : n < p n := hadm.1
  have hprime : (p n).Prime := hadm.2.1
  have h5 : 5 ≤ p n := by
    rcases hprime.eq_two_or_odd with h2 | hodd
    · omega
    · omega
  by_cases h4 : 4 ∣ p n + 1
  · have h2 := two_mul_a_half h4
    rw [a_eq_half_of_dvd h4]
    clear h4
    omega
  · rw [a_eq_of_not_dvd h4]
    omega

/-- **Exclusivity of `4` and `0`.**  An orbit that hits `4` never hits `0`. -/
theorem not_zero_of_hits_four {b i j : ℕ} (h : a^[j] b = 4) : a^[i] b ≠ 0 := by
  intro h0
  rcases Nat.le_total j i with hji | hij
  · have step : a^[i] b = a^[i - j] (a^[j] b) := by
      conv_lhs => rw [← Nat.sub_add_cancel hji]
      rw [Function.iterate_add_apply]
    rw [step, h] at h0
    rcases iterates_four_or_five (i - j) with hh | hh <;> rw [hh] at h0 <;> omega
  · have step : a^[j] b = a^[j - i] (a^[i] b) := by
      conv_lhs => rw [← Nat.sub_add_cancel hij]
      rw [Function.iterate_add_apply]
    rw [step, h0, iterate_zero_apply] at h
    omega

/-- From `b ≥ 3` and `p` never defaulting, the whole orbit stays `≥ 3`. -/
theorem orbit_ge_three {b : ℕ} (hb : 3 ≤ b) (hp : ∀ n, 3 ≤ n → p n ≠ 0) :
    ∀ k, 3 ≤ a^[k] b := by
  intro k
  induction k with
  | zero => exact hb
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact a_ge_three ih (hp _ ih)

/-! ### Pigeonhole: bounded orbits are eventually periodic -/

theorem eventually_periodic_of_bounded {b B : ℕ} (h : ∀ k, a^[k] b ≤ B) :
    ∃ i j, i < j ∧ a^[i] b = a^[j] b := by
  let f : Fin (B + 2) → Fin (B + 1) := fun i => ⟨a^[i.val] b, by have := h i.val; omega⟩
  have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by simp
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hval : a^[x.val] b = a^[y.val] b := congrArg Fin.val heq
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨x.val, y.val, hlt, hval⟩
  · exact ⟨y.val, x.val, hlt, hval.symm⟩

/-! ### The exact decomposition of the target -/

/-- **Characterisation.**  The target statement `∀ b ≥ 3, ∃ k, a^[k] b = 4` is equivalent to
the conjunction of

1. `p n ≠ 0` for every `n ≥ 3` (binary Goldbach for the evens `2(n+1) ≥ 8`, via `p_eq_zero_iff`);
2. every orbit starting at `b ≥ 3` is eventually periodic;
3. every periodic orbit starting at `b ≥ 3` passes through `4`.

So a counterexample to the target must be (i) a Goldbach zero (`p n = 0`), (ii) an unbounded orbit
that never becomes eventually periodic, or (iii) a periodic orbit that avoids `4`. -/
theorem characterisation :
    (∀ b : ℕ, 3 ≤ b → ∃ k : ℕ, a^[k] b = 4) ↔
      (∀ n : ℕ, 3 ≤ n → p n ≠ 0) ∧
      (∀ b : ℕ, 3 ≤ b → ∃ i j : ℕ, i < j ∧ a^[i] b = a^[j] b) ∧
      (∀ b : ℕ, 3 ≤ b → ∀ k : ℕ, 1 ≤ k → a^[k] b = b → ∃ i : ℕ, a^[i] b = 4) := by
  constructor
  · intro hmain
    refine ⟨?_, ?_, ?_⟩
    · intro n hn hp
      obtain ⟨k, hk⟩ := hmain n hn
      have hz : a^[1] n = 0 := by
        rw [Function.iterate_one]
        exact a_eq_zero_of_p_eq_zero hp
      exact not_zero_of_hits_four (i := 1) hk hz
    · intro b hb
      obtain ⟨k, hk⟩ := hmain b hb
      refine ⟨k, k + 2, by omega, ?_⟩
      have h4 : a^[k + 2] b = 4 := by
        rw [show k + 2 = 2 + k by omega, Function.iterate_add_apply, hk, iterate_two_four]
      rw [h4, hk]
    · intro b hb k hk _
      exact hmain b hb
  · rintro ⟨hp, hper, hcyc⟩ b hb
    have hstay : ∀ k, 3 ≤ a^[k] b := orbit_ge_three hb hp
    obtain ⟨i, j, hij, heq⟩ := hper b hb
    set y := a^[i] b with hy
    have hge : 3 ≤ y := hstay i
    have hpery : a^[j - i] y = y := by
      rw [hy, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij)]
      exact heq.symm
    obtain ⟨t, ht⟩ := hcyc y hge (j - i) (by omega) hpery
    refine ⟨t + i, ?_⟩
    rw [Function.iterate_add_apply, ← hy]
    exact ht


/-! ### The reduction -/

/-- The three hypotheses together give the target. -/
lemma main_of_hyps (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ b : ℕ, 3 ≤ b → ∃ k : ℕ, a^[k] b = 4 :=
  characterisation.mpr ⟨h1, h2, h3⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a213187.main := main_of_hyps

end OMA.R_oeis_a213187_R2
