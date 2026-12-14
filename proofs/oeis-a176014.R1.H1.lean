import OMAReductions.R_oeis_a176014_R1

/-!
First-hitting levels of the 3x+1 map.

`L n` is the set of positive `m` that reach `1` for the first time after exactly `n` steps, so
`a n = |L n|`.

* `m ∈ L (n + 1)` iff `m > 0`, `m ≠ 1` and `collatz m ∈ L n`.
* `L n` is finite, since `m ≤ 2 ^ n * collatz^[n] m`; it contains `2 ^ n`, and `x ↦ 2 x` injects
  `L n` into `L (n + 1)`.
* For `n ≥ 2` the even part of `L (n + 2)` is `2 • L (n + 1)` (via `y ↦ y / 2`), and the odd part
  is in bijection with `{m ∈ L n | m % 3 = 2}` via `y ↦ (3 y + 1) / 2`, with inverse
  `m ↦ (2 m - 1) / 3`; the inverse never hits the excluded value `1`, as `2 ∉ L n`.
-/

open OMA.S_oeis_a176014

private def L (n : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ collatz^[n] m = 1 ∧ ∀ k : ℕ, k < n → collatz^[k] m ≠ 1}

private lemma mem_L_iff (n m : ℕ) :
    m ∈ L n ↔ 0 < m ∧ collatz^[n] m = 1 ∧ ∀ k : ℕ, k < n → collatz^[k] m ≠ 1 := Iff.rfl

private lemma collatz_even {y : ℕ} (h : y % 2 = 0) : collatz y = y / 2 := by
  unfold collatz
  rw [if_pos h]

private lemma collatz_odd {y : ℕ} (h : y % 2 = 1) : collatz y = 3 * y + 1 := by
  unfold collatz
  rw [if_neg (by omega)]

private lemma collatz_double (x : ℕ) : collatz (2 * x) = x := by
  rw [collatz_even (by omega)]
  omega

private lemma collatz_pos {m : ℕ} (h : 0 < m) : 0 < collatz m := by
  unfold collatz
  split_ifs <;> omega

private lemma le_two_mul_collatz (m : ℕ) : m ≤ 2 * collatz m := by
  unfold collatz
  split_ifs <;> omega

private lemma le_pow_iter (n : ℕ) : ∀ m : ℕ, m ≤ 2 ^ n * collatz^[n] m := by
  induction n with
  | zero => intro m; simp
  | succ n ih =>
    intro m
    rw [Function.iterate_succ_apply, pow_succ]
    calc m ≤ 2 * collatz m := le_two_mul_collatz m
      _ ≤ 2 * (2 ^ n * collatz^[n] (collatz m)) := Nat.mul_le_mul_left 2 (ih (collatz m))
      _ = 2 ^ n * 2 * collatz^[n] (collatz m) := by ring

private lemma L_finite (n : ℕ) : (L n).Finite := by
  apply (Set.finite_Iic (2 ^ n)).subset
  intro m hm
  have h := le_pow_iter n m
  rw [((mem_L_iff n m).1 hm).2.1, mul_one] at h
  exact Set.mem_Iic.2 h

private lemma mem_L_succ (n m : ℕ) : m ∈ L (n + 1) ↔ 0 < m ∧ m ≠ 1 ∧ collatz m ∈ L n := by
  rw [mem_L_iff, mem_L_iff]
  constructor
  · rintro ⟨hm, h1, h2⟩
    refine ⟨hm, fun h => h2 0 (by omega) (by simp [h]), collatz_pos hm, ?_, ?_⟩
    · rwa [Function.iterate_succ_apply] at h1
    · intro k hk
      have h := h2 (k + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h
  · rintro ⟨hm, hne, -, h1, h2⟩
    refine ⟨hm, ?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact h1
    · intro k hk
      cases k with
      | zero => simpa using hne
      | succ k =>
        rw [Function.iterate_succ_apply]
        exact h2 k (by omega)

private lemma double_mem (n x : ℕ) (hx : x ∈ L n) : 2 * x ∈ L (n + 1) := by
  have hpos := ((mem_L_iff n x).1 hx).1
  rw [mem_L_succ, collatz_double]
  exact ⟨by omega, by omega, hx⟩

private lemma pow_mem_L (n : ℕ) : 2 ^ n ∈ L n := by
  induction n with
  | zero =>
    rw [mem_L_iff]
    exact ⟨by norm_num, by simp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    rw [pow_succ']
    exact double_mem n _ ih

theorem OMA.solution : OMA.R_oeis_a176014_R1.H1 := by
  refine ⟨fun n => ⟨?_, ?_⟩, fun n hn => ?_⟩
  · show 0 < (L n).ncard
    exact (Set.ncard_pos (L_finite n)).2 ⟨_, pow_mem_L n⟩
  · show (L n).ncard ≤ (L (n + 1)).ncard
    refine Set.ncard_le_ncard_of_injOn (fun x => 2 * x) (fun x hx => double_mem n x hx) ?_
      (L_finite (n + 1))
    intro x _ y _ h
    try simp only at h
    omega
  · show (L (n + 2)).ncard = (L (n + 1)).ncard + _
    have hsplit : L (n + 2) =
        {y | y ∈ L (n + 2) ∧ y % 2 = 0} ∪ {y | y ∈ L (n + 2) ∧ y % 2 = 1} := by
      ext y
      constructor
      · intro hy
        rcases Nat.mod_two_eq_zero_or_one y with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    have hdisj : Disjoint {y | y ∈ L (n + 2) ∧ y % 2 = 0} {y | y ∈ L (n + 2) ∧ y % 2 = 1} := by
      rw [Set.disjoint_left]
      intro y h1 h2
      have e1 := h1.2
      have e2 := h2.2
      omega
    have hfinE : {y | y ∈ L (n + 2) ∧ y % 2 = 0}.Finite :=
      (L_finite (n + 2)).subset (fun y hy => hy.1)
    have hfinO : {y | y ∈ L (n + 2) ∧ y % 2 = 1}.Finite :=
      (L_finite (n + 2)).subset (fun y hy => hy.1)
    have hE : {y | y ∈ L (n + 2) ∧ y % 2 = 0}.ncard = (L (n + 1)).ncard := by
      apply Set.ncard_congr (fun y _ => y / 2)
      · intro y hy
        have h := ((mem_L_succ (n + 1) y).1 hy.1).2.2
        rwa [collatz_even hy.2] at h
      · intro y1 y2 h1 h2 he
        have e1 := h1.2
        have e2 := h2.2
        try simp only at he
        omega
      · intro x hx
        refine ⟨2 * x, Set.mem_setOf.2 ⟨double_mem (n + 1) x hx, by omega⟩, ?_⟩
        try simp only
        omega
    have hO : {y | y ∈ L (n + 2) ∧ y % 2 = 1}.ncard =
        Set.ncard {m : ℕ | (0 < m ∧ collatz^[n] m = 1 ∧ ∀ k < n, collatz^[k] m ≠ 1) ∧
          m % 3 = 2} := by
      apply Set.ncard_congr (fun y _ => (3 * y + 1) / 2)
      · intro y hy
        have hodd : y % 2 = 1 := hy.2
        have h := ((mem_L_succ (n + 1) y).1 hy.1).2.2
        rw [collatz_odd hodd] at h
        have h' := ((mem_L_succ n (3 * y + 1)).1 h).2.2
        rw [collatz_even (by omega)] at h'
        exact Set.mem_setOf.2 ⟨h', by omega⟩
      · intro y1 y2 h1 h2 he
        have e1 := h1.2
        have e2 := h2.2
        try simp only at he
        omega
      · intro m hm
        have hmL : m ∈ L n := hm.1
        have h3 : m % 3 = 2 := hm.2
        have hpos := ((mem_L_iff n m).1 hmL).1
        have hm2 : m ≠ 2 := by
          rintro rfl
          exact ((mem_L_iff n 2).1 hmL).2.2 1 (by omega) (by decide)
        have hmem : (2 * m - 1) / 3 ∈ L (n + 2) := by
          rw [mem_L_succ]
          refine ⟨by omega, by omega, ?_⟩
          rw [collatz_odd (by omega), show 3 * ((2 * m - 1) / 3) + 1 = 2 * m by omega]
          exact double_mem n m hmL
        refine ⟨(2 * m - 1) / 3, Set.mem_setOf.2 ⟨hmem, by omega⟩, ?_⟩
        try simp only
        omega
    rw [hsplit, Set.ncard_union_eq hdisj hfinE hfinO, hE, hO]
