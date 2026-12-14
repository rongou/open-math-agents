import FormalConjectures.ErdosProblems.«264»

/-! Counterexample: a bounded sequence `a` (values 1..9) with a rational sum of `1/(2^n + a n)`.
Reused from the incumbent proof: the recursive real sequence `s` with values in [2,10] and
`k = floor(s - 1)` (and its bound proof), the remainder `r n = 2/2^(n+8) - s n/4^(n+8)` with its
telescoping identity, the squeeze argument for `r -> 0`, the HasSum tail argument with an 8-term
head, and the side-condition proofs. New here: `a n = floor(s (n-8) - 1)` uniformly (no case split,
head terms are `1/(2^i+1)`), the tail is matched by `convert` after `hasSum_nat_add_iff'` (no
separate full-sum lemma), the limit is inlined, and a shorter `h8`. -/

open Filter Finset
open scoped Topology

private theorem h8 (n : ℕ) : (2 : ℝ) ^ 8 ≤ 2 ^ (n + 8) := pow_le_pow_right₀ one_le_two (by omega)

private noncomputable def s : ℕ → {t : ℝ // 2 ≤ t ∧ t ≤ 10}
  | 0 => ⟨2, by norm_num⟩
  | n + 1 =>
    let t := (s n).1
    let k : ℝ := ⌊t - 1⌋₊
    ⟨4 * (t - k + k ^ 2 / (2 ^ (n + 8) + k)), by
      have := (s n).2
      have : k ≤ t - 1 := Nat.floor_le (by linarith)
      have : t - 1 < k + 1 := Nat.lt_floor_add_one _
      have := h8 n
      have : 0 ≤ k := Nat.cast_nonneg _
      have : k ^ 2 / (2 ^ (n + 8) + k) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
      have : 0 ≤ k ^ 2 / (2 ^ (n + 8) + k) := by positivity
      constructor <;> linarith⟩

theorem OMA.solution : type_of% @Erdos264.erdos_264.parts.i := by
  intro h
  let a (n : ℕ) : ℤ := ⌊(s (n - 8)).1 - 1⌋₊
  let r (n : ℕ) := 2 / 2 ^ (n + 8) - (s n).1 / (2 ^ (n + 8)) ^ 2
  have ha (n : ℕ) : 1 ≤ a n ∧ a n ≤ 9 := by
    have := (s (n - 8)).2
    dsimp [a]; norm_cast
    exact ⟨Nat.le_floor (by norm_num; linarith), Nat.floor_le_of_le (by norm_num; linarith)⟩
  have hstep (n : ℕ) : r n - r (n + 1) = 1 / (2 ^ (n + 8) + a (n + 8)) := by
    simp [a, r, s, pow_succ]
    field_simp; ring
  have htail : HasSum (fun n => 1 / ((2 : ℝ) ^ (n + 8) + a (n + 8))) (r 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by have := (ha (n + 8)).1; positivity)]
    simp_rw [← hstep, sum_range_sub']
    simpa using (tendsto_const_nhds (x := r 0)).sub (squeeze_zero (f := r)
      (fun n => by
        rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [(s n).2, h8 n])
      (fun n => sub_le_self _ (by have := (s n).2.1; positivity))
      (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 8))))
  refine h a ⟨9, by rintro _ ⟨n, rfl⟩; exact (ha n).2⟩ ⟨1, by rintro _ ⟨n, rfl⟩; exact (ha n).1⟩
    (by rintro ⟨n, hn⟩; dsimp at hn; linarith [(ha n).1, Nat.two_pow_pos n])
    (by rintro ⟨n, hn⟩; linarith [(ha n).1])
    ⟨∑ i ∈ range 8, 1 / (2 ^ i + 1) + 255 / 32768, (HasSum.tsum_eq ?_).symm⟩
  rw [← hasSum_nat_add_iff' 8]
  convert htail using 1 <;> first | rfl | norm_num [a, sum_range_succ, r, s]
