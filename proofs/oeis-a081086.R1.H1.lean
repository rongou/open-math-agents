import OMAReductions.R_oeis_a081086_R1

open Filter Finset OMA.S_oeis_a081086
open scoped Topology

namespace GreedyTails

-- On nonnegative arguments, every greedy prefix is increasing and 1-Lipschitz.
private structure Prefix where
  f : ℝ → ℝ
  nonneg : 0 ≤ f 0
  small : f 0 < 1
  large : 1 ≤ f 1
  mono : ∀ {s t}, 0 ≤ s → s ≤ t → f s ≤ f t
  lip : ∀ {s t}, 0 ≤ s → s ≤ t → f t - f s ≤ t - s

private def q0 : Prefix where
  f := id
  nonneg := le_rfl
  small := zero_lt_one
  large := le_rfl
  mono := fun _ h => h
  lip := fun _ _ => le_rfl

private theorem q1 (p : Prefix) : ∃ k : ℕ, 0 < k ∧ p.f (1 / k) < 1 := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr p.small)
  refine ⟨m+1, by omega, ?_⟩
  have h := p.lip (s := 0) (t := 1 / (m+1 : ℕ)) le_rfl (by positivity)
  push_cast at *
  linarith

private noncomputable def q2 (p : Prefix) : ℕ := by
  classical
  exact Nat.find (q1 p)

private theorem q3 (p : Prefix) :
    0 < q2 p ∧ p.f (1 / q2 p) < 1 := by
  classical
  exact Nat.find_spec (q1 p)

private theorem q4 (p : Prefix) {k : ℕ} (hk : 0 < k) (h : p.f (1 / k) < 1) :
    q2 p ≤ k := by
  classical
  exact Nat.find_min' (q1 p) ⟨hk, h⟩

private theorem q5 (p : Prefix) : 2 ≤ q2 p := by
  have ⟨hpos, h⟩ := q3 p
  by_contra! hn
  have heq : q2 p = 1 := by omega
  rw [heq] at h
  norm_num at h
  exact (not_lt_of_ge p.large) h

private theorem q6 (p : Prefix) : 1 ≤ p.f (1 / ((q2 p : ℝ) - 1)) := by
  have htwo := q5 p
  by_contra! h
  have hk : q2 p ≤ q2 p - 1 := by
    apply q4 p (by omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ q2 p), Nat.cast_one]
  omega

private theorem q7 {q10 s t : ℝ} (ha : 1 ≤ q10) (hs : 0 ≤ s) (hst : s ≤ t) :
    1 / (q10+s) - 1 / (q10+t) ≤ t-s := by
  have hs' : 0 < q10+s := by linarith
  have ht' : 0 < q10+t := by linarith
  have hp : 1 ≤ (q10+s)*(q10+t) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have h := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hst)
  field_simp [hs'.ne', ht'.ne']
  nlinarith only [h]

private noncomputable def q8 (p : Prefix) : Prefix where
  f t := t + p.f (1 / ((q2 p : ℝ) + t))
  nonneg := by
    simp only [add_zero, zero_add]
    exact p.nonneg.trans (p.mono le_rfl (by positivity))
  small := by simpa using (q3 p).2
  large := by
    have h := p.nonneg.trans (p.mono (t := 1 / ((q2 p : ℝ) + 1)) le_rfl (by positivity))
    linarith
  mono := by
    intro s t hs hst
    have ha : 1 ≤ (q2 p : ℝ) := by exact_mod_cast (q3 p).1
    have ht : 0 ≤ t := hs.trans hst
    have hrec : 1 / ((q2 p : ℝ) + t) ≤ 1 / ((q2 p : ℝ) + s) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h := p.lip (by positivity) hrec
    linarith [q7 ha hs hst]
  lip := by
    intro s t hs hst
    have ha : 0 < (q2 p : ℝ) := by exact_mod_cast (q3 p).1
    have ht : 0 ≤ t := hs.trans hst
    have hrec : 1 / ((q2 p : ℝ) + t) ≤ 1 / ((q2 p : ℝ) + s) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [p.mono (by positivity) hrec]

private noncomputable def q9 : ℕ → Prefix
  | 0 => q0
  | n+1 => q8 (q9 n)

private noncomputable def q10 (n : ℕ) : ℕ := q2 (q9 n)

private theorem q11 (n : ℕ) (t : ℝ) :
    (q9 (n+1)).f t = t + (q9 n).f (1 / ((q10 n : ℝ) + t)) := rfl

private theorem q12 (p : Prefix) :
    (q2 p : ℝ) * (1 - p.f 0) ≤ 2 := by
  have hk : (2 : ℝ) ≤ q2 p := by exact_mod_cast q5 p
  have hd : 0 < (q2 p : ℝ) - 1 := by linarith
  have h := p.lip (s := 0) (t := 1 / ((q2 p : ℝ) - 1)) le_rfl (by positivity)
  have h' : 1 - p.f 0 ≤ 1 / ((q2 p : ℝ) - 1) := by linarith [q6 p]
  have hmul := (le_div_iff₀ hd).mp h'
  nlinarith [p.nonneg]

-- Compare the failed test at k-1 to the successful test for the next q2.
private theorem q13 (p : Prefix) :
    q2 p * q2 p - q2 p ≤ q2 (q8 p) := by
  let k : ℝ := q2 p
  let b : ℝ := q2 (q8 p)
  let t : ℝ := 1 / b
  have hk : 2 ≤ k := by dsimp [k]; exact_mod_cast q5 p
  have hb : 2 ≤ b := by dsimp [b]; exact_mod_cast q5 (q8 p)
  have ht : 0 < t := by dsimp [t]; positivity
  have hden : 0 < k - 1 := by linarith
  have hden' : 0 < k + t := by linarith
  have hsmall : t + p.f (1 / (k + t)) < 1 := (q3 (q8 p)).2
  have hlarge : 1 ≤ p.f (1 / (k - 1)) := q6 p
  have hrec : 1 / (k+t) ≤ 1 / (k-1) := one_div_le_one_div_of_le hden (by linarith)
  have h := p.lip (by positivity) hrec
  have hgap : t < 1 / (k-1) - 1 / (k+t) := by linarith
  field_simp [hden.ne', hden'.ne'] at hgap
  have hlt : t * (k*k-k-1) < 1 := by
    nlinarith only [hgap, mul_nonneg (sq_nonneg t) hden.le]
  have hlt' : (k*k-k-1) / b < 1 := by simpa [t, div_eq_mul_inv, mul_comm] using hlt
  have hlt'' := (div_lt_iff₀ (by linarith : 0 < b)).mp hlt'
  have hn : q2 p * q2 p < q2 (q8 p) + q2 p + 1 := by
    have hreal : k*k < b+k+1 := by linarith
    dsimp [k, b] at hreal
    exact_mod_cast hreal
  omega

private theorem q14 (i : ℕ) : (2 : ℝ) ≤ q10 i := by
  exact_mod_cast q5 (q9 i)

private abbrev q15 := Set.Icc (0 : ℝ) 1

private noncomputable def q16 (i : ℕ) (z : q15) : q15 :=
  ⟨1 / ((q10 i : ℝ) + z), by
    have hz := z.property.1
    have ha := q14 i
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩⟩

private noncomputable def q17 : ℕ → ℕ → q15
  | 0, _ => ⟨0, by simp⟩
  | k+1, i => q16 i (q17 k (i+1))

-- Every finite system of tail equations has q10 solution by backward recursion.
-- Compactness of the product of unit intervals gives simultaneous infinite tails.
private theorem q18 : ∃ x : ℕ → ℝ, ∀ i,
    0 < x i ∧ x i < 1 ∧ x i = 1 / ((q10 i : ℝ) + x (i+1)) := by
  let C (n : ℕ) : Set (ℕ → q15) :=
    {y | ∀ i < n, (y i : ℝ) * ((q10 i : ℝ) + (y (i+1) : ℝ)) = 1}
  have closedC (n : ℕ) : IsClosed (C n) := by
    have he : C n = ⋂ i, ⋂ (_ : i < n), {y : ℕ → q15 |
        (y i : ℝ) * ((q10 i : ℝ) + (y (i+1) : ℝ)) = 1} := by
      ext y
      simp [C]
    rw [he]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    apply isClosed_eq <;> fun_prop
  have nonemptyC (n : ℕ) : (C n).Nonempty := by
    refine ⟨fun i => q17 (n-i) i, ?_⟩
    intro i hi
    have hn : n-i = (n-(i+1))+1 := by omega
    change (q17 (n-i) i : ℝ) * ((q10 i : ℝ) + (q17 (n-(i+1)) (i+1) : ℝ)) = 1
    rw [hn]
    have hz := (q17 (n-(i+1)) (i+1)).property.1
    have ha := q14 i
    exact div_mul_cancel₀ _ (by linarith)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun _ _ h i hi => h i (by omega)) nonemptyC (closedC 0).isCompact closedC
  refine ⟨fun i => y i, fun i => ?_⟩
  have he := (Set.mem_iInter.mp hy (i+1)) i (by omega)
  have hn := (y (i+1)).property.1
  have ha := q14 i
  have hp : 0 < (q10 i : ℝ) + (y (i+1) : ℝ) := by linarith
  have hrec := (eq_div_iff hp.ne').mpr he
  refine ⟨?_, ?_, hrec⟩
  · change 0 < (y i : ℝ)
    rw [hrec]
    positivity
  · change (y i : ℝ) < 1
    rw [hrec]
    exact (div_lt_one hp).mpr (by linarith)

private theorem q19 (b : ℕ → ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, x i = 1 / ((b i : ℝ) + x (i+1))) (n : ℕ)
    (hprefix : ∀ j < n, q10 j = b j) :
    (q9 n).f (x n) = (∑ i ∈ range n, x i) + x n := by
  induction n with
  | zero => simp [q9, q0]
  | succ n ih =>
    rw [q11, hprefix n (by omega), ← hx n, ih (fun j hj => hprefix j (by omega)),
      sum_range_succ]
    ring

private theorem q20 : Valid q10 ∧ Tendsto (fun i => (q10 i : ℝ)) atTop atTop := by
  obtain ⟨x, hx⟩ := q18
  have hxpos (n : ℕ) := (hx n).1
  have hxlt (n : ℕ) := (hx n).2.1
  have hxrec (n : ℕ) := (hx n).2.2
  have heval (n : ℕ) := q19 q10 x hxrec n (fun _ _ => rfl)
  -- The Lipschitz bound places every partial sum below the prefix value at zero.
  have hbounded (n : ℕ) : ∑ i ∈ range n, x i ≤ 1 := by
    have h := (q9 n).lip (s := 0) (t := x n) le_rfl (hxpos n).le
    linarith [heval n, (q9 n).small]
  have hsum : Summable x := summable_of_sum_range_le (fun n => (hxpos n).le) hbounded
  have hzero := hsum.tendsto_atTop_zero
  -- The failed predecessor test bounds the missing mass by four times the next tail.
  have hone (n : ℕ) : 1 ≤ (∑ i ∈ range n, x i) + 4 * x n := by
    have ha := q14 n
    have hd : 0 < (q10 n : ℝ) - 1 := by linarith
    have he : 0 < (q10 n : ℝ) + x (n+1) := by linarith [hxpos (n+1)]
    have hcmp : 1 / ((q10 n : ℝ) - 1) ≤ 3 * x n := by
      rw [hxrec n]
      field_simp [hd.ne', he.ne']
      linarith [hxlt (n+1)]
    have h := (q9 n).lip (s := 0) (t := 1 / ((q10 n : ℝ)-1)) le_rfl (by positivity)
    have hle := (q9 n).mono (s := 0) (t := x n) le_rfl (hxpos n).le
    have htest : 1 ≤ (q9 n).f (1 / ((q10 n : ℝ) - 1)) := q6 (q9 n)
    linarith [heval n]
  have heq : ∑' n, x n = 1 := by
    refine le_antisymm (hsum.tsum_le_of_sum_range_le hbounded) ?_
    have hl := hsum.hasSum.tendsto_sum_nat.add (tendsto_const_nhds.mul hzero (a := (4 : ℝ)))
    simpa using ge_of_tendsto' hl hone
  refine ⟨⟨fun i => (q3 (q9 i)).1, x, heq ▸ hsum.hasSum, hx⟩, ?_⟩
  apply tendsto_atTop.2
  intro k
  let K := max k 0 + 2
  have hK : 0 < K := by dsimp [K]; linarith [le_max_right k 0]
  filter_upwards [(tendsto_order.1 hzero).2 (1/K) (by positivity)] with i hi
  have hp : 0 < (q10 i : ℝ) + x (i+1) := by linarith [q14 i, hxpos (i+1)]
  rw [hxrec i] at hi
  have hlt := (div_lt_div_iff₀ hp hK).mp hi
  dsimp [K] at hlt
  linarith [le_max_left k 0, hxlt (i+1)]

private theorem q21 (b : ℕ → ℕ) (hb : Valid b) (n : ℕ)
    (hprefix : ∀ j < n, q10 j = b j) : q10 n ≤ b n := by
  obtain ⟨hbpos, x, hsum, hx⟩ := hb
  have heval := q19 b x (fun i => (hx i).2.2) n hprefix
  have hpos : (0 : ℝ) < b n := by exact_mod_cast hbpos n
  have hb1 : (1 : ℝ) ≤ b n := by exact_mod_cast hbpos n
  have hxpos := (hx (n+1)).1
  have hrec := (hx n).2.2
  have hupper : x n ≤ 1 / (b n : ℝ) := by
    rw [hrec]
    exact one_div_le_one_div_of_le hpos (by linarith)
  have hgap := q7 (q10 := (b n : ℝ)) (s := 0) (t := x (n+1)) hb1 le_rfl hxpos.le
  rw [add_zero, ← hrec, sub_zero] at hgap
  have h := (q9 n).lip (hx n).1.le hupper
  have hs : ∑ i ∈ range (n+3), x i ≤ 1 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum _ (fun i _ => (hx i).1.le)
  simp only [sum_range_succ] at hs
  apply q4 _ (hbpos n)
  linarith [(hx (n+2)).1]

private theorem q22 (b : ℕ → ℕ) (hb : Valid b) : q10 = b ∨ Earlier q10 b := by
  classical
  by_cases h : ∃ i, q10 i ≠ b i
  · right
    let n := Nat.find h
    have hn : q10 n ≠ b n := Nat.find_spec h
    have hpre : ∀ j < n, q10 j = b j := by
      intro j hj
      by_contra hne
      exact (not_le.mpr hj) (Nat.find_min' h hne)
    exact ⟨n, hpre, lt_of_le_of_ne (q21 b hb n hpre) hn⟩
  · left
    exact funext (fun i => by_contra (fun hne => h ⟨i, hne⟩))

private noncomputable def q23 (n : ℕ) : ℚ → ℚ := Nat.rec (motive := fun _ => ℚ → ℚ) id
  (fun j H t => t + H (1 / ((q10 j : ℚ) + t))) n

private theorem q24 (n : ℕ) (q : ℚ) :
    ((q23 n q : ℚ) : ℝ) = (q9 n).f (q : ℝ) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    change ((q + q23 n (1 / ((q10 n : ℚ) + q)) : ℚ) : ℝ) = _
    rw [Rat.cast_add, ih, q11]
    push_cast
    rfl

end GreedyTails

open GreedyTails in
theorem OMA.solution : OMA.R_oeis_a081086_R1.H1 := by
  obtain ⟨hvalid, hdiv⟩ := q20
  refine ⟨q10, hvalid, q22, hdiv, fun n => ?_⟩
  change 2 ≤ q10 n ∧ q23 (n+1) 0 < 1 ∧
    1 ≤ q23 n (1 / ((q10 n : ℚ)-1)) ∧
    q10 n * q10 n - q10 n ≤ q10 (n+1) ∧ (q10 (n+1) : ℚ) * (1 - q23 (n+1) 0) ≤ 2
  refine ⟨q5 _, ?_, ?_, q13 _, ?_⟩
  · have h := (q9 (n+1)).small
    exact_mod_cast (show ((q23 (n+1) 0 : ℚ) : ℝ) < 1 by
      simpa [q24] using h)
  · have h : 1 ≤ (q9 n).f (1 / ((q10 n : ℝ) - 1)) := q6 _
    exact_mod_cast (show (1 : ℝ) ≤ (q23 n (1 / ((q10 n : ℚ) - 1)) : ℝ) by
      simpa [q24] using h)
  · have h : (q10 (n+1) : ℝ) * (1 - (q9 (n+1)).f 0) ≤ 2 := q12 _
    exact_mod_cast (show (q10 (n+1) : ℝ) * (1 - (q23 (n+1) 0 : ℝ)) ≤ 2 by
      simpa [q24] using h)
