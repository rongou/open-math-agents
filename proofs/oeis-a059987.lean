import OMAStatements.S_oeis_a059987
import Mathlib

open OMA.S_oeis_a059987
open Filter Topology Finset

namespace OMA.OeisA059987

private noncomputable def step (first t : ℕ) : ℕ :=
  Nat.nth Nat.Prime (stream first t (t + first))

private theorem stream_succ (first t j : ℕ) :
    stream first (t + 1) j = stream first t (retainedIndex (step first t) j) := rfl

private theorem stream_strictMono (first t : ℕ) : StrictMono (stream first t) := by
  induction t with
  | zero => exact strictMono_id
  | succ t ih =>
    intro i j hij
    rw [stream_succ, stream_succ]
    exact ih (Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right hij.le))

private theorem le_stream (first t j : ℕ) : j ≤ stream first t j := by
  induction t generalizing j with
  | zero => exact le_rfl
  | succ t ih =>
    rw [stream_succ]
    exact (Nat.le_add_right j _).trans (ih _)

private theorem add_two_le_step (first t : ℕ) : t + first + 2 ≤ step first t :=
  (Nat.add_le_add_right (le_stream first t (t + first)) 2).trans
    (Nat.add_two_le_nth_prime _)

private theorem stream_stable (first : ℕ) {j t : ℕ} (h : j ≤ t) :
    stream first t j = stream first j j := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [stream_succ, ← ih]
    have hlt : j < step first t - 1 := by
      have := add_two_le_step first t
      omega
    simp [retainedIndex, Nat.div_eq_of_lt hlt]

private theorem stream_range_antitone (first : ℕ) :
    Antitone (fun t => Set.range (stream first t)) := by
  apply antitone_nat_of_succ_le
  rintro t k ⟨j, rfl⟩
  exact ⟨retainedIndex (step first t) j, stream_succ first t j |>.symm⟩

private theorem kept_iff_diagonal (first k : ℕ) :
    kept first k ↔ ∃ j, stream first j j = k := by
  constructor
  · intro hk
    obtain ⟨j, hj⟩ := hk k
    have hjk : j ≤ k := hj ▸ le_stream first k j
    exact ⟨j, (stream_stable first hjk).symm.trans hj⟩
  · rintro ⟨j, rfl⟩ t
    by_cases hjt : j ≤ t
    · exact ⟨j, stream_stable first hjt⟩
    · exact stream_range_antitone first (by omega : t ≤ j) ⟨j, rfl⟩

private theorem term_strictMono (first : ℕ) : StrictMono (term first) := by
  intro i j hij
  unfold term
  rw [← stream_stable first hij.le]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (stream_strictMono first j hij)

private theorem first_terms :
    [term 0 0, term 0 1, term 0 2] = [2, 5, 11] ∧
      [term 1 0, term 1 1, term 1 2] = [2, 3, 7] := by
  norm_num [term, stream, retainedIndex]

private noncomputable def reciprocal (first t : ℕ) : ℝ :=
  1 / ((step first t - 1 : ℕ) : ℝ)

private noncomputable def growth (first t : ℕ) : ℝ :=
  ∏ i ∈ range t, (1 + reciprocal first i)

private theorem reciprocal_nonneg (first t : ℕ) : 0 ≤ reciprocal first t := by
  unfold reciprocal
  positivity

private theorem growth_succ (first t : ℕ) :
    growth first (t + 1) = growth first t * (1 + reciprocal first t) :=
  prod_range_succ _ _

private theorem one_le_growth (first t : ℕ) : 1 ≤ growth first t := by
  unfold growth
  exact one_le_prod fun i _ => le_add_of_nonneg_right (reciprocal_nonneg first i)

/-- The floor in one deletion changes the scaled index by less than one. -/
private theorem retainedIndex_bounds (s j : ℕ) (hs : 2 ≤ s) :
    let a : ℝ := 1 + 1 / ((s - 1 : ℕ) : ℝ)
    (j : ℝ) * a - 1 ≤ retainedIndex s j ∧
      (retainedIndex s j : ℝ) ≤ (j : ℝ) * a := by
  have hd : 0 < s - 1 := by omega
  have hdR : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hfloor :
      (j : ℝ) < (↑(j / (s - 1)) : ℝ) * (↑(s - 1 : ℕ) : ℝ) + (↑(s - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_div_mul_add (a := j) hd
  have hlower : (j : ℝ) / ((s - 1 : ℕ) : ℝ) < (↑(j / (s - 1)) : ℝ) + 1 :=
    (div_lt_iff₀ hdR).2 (by linarith)
  have hupper : (↑(j / (s - 1)) : ℝ) ≤ (j : ℝ) / ((s - 1 : ℕ) : ℝ) :=
    Nat.cast_div_le
  dsimp only
  simp only [retainedIndex, Nat.cast_add, mul_add, mul_one, mul_one_div]
  constructor <;> linarith

/-- After finitely many stages the index is bounded by the product of the
dilation factors, up to a shift of one position per stage. -/
private theorem stream_bounds (first t j : ℕ) :
    ((j : ℝ) - t) * growth first t ≤ stream first t j ∧
      (stream first t j : ℝ) ≤ growth first t * j := by
  induction t generalizing j with
  | zero => simp [growth, stream]
  | succ t ih =>
    let s := step first t
    let a : ℝ := 1 + reciprocal first t
    have ha : 1 ≤ a := le_add_of_nonneg_right (reciprocal_nonneg first t)
    have hg : 0 ≤ growth first t := zero_le_one.trans (one_le_growth first t)
    have hs : 2 ≤ s := (by omega : 2 ≤ t + first + 2).trans (add_two_le_step first t)
    have hb : (j : ℝ) * a - 1 ≤ retainedIndex s j ∧
        (retainedIndex s j : ℝ) ≤ (j : ℝ) * a := retainedIndex_bounds s j hs
    have hshift : ((j : ℝ) - (t + 1)) * a ≤ (retainedIndex s j : ℝ) - t := by
      have h := mul_nonneg (show 0 ≤ (t : ℝ) + 1 by positivity) (sub_nonneg.mpr ha)
      nlinarith [hb.1]
    rw [stream_succ, growth_succ, Nat.cast_succ]
    change ((j : ℝ) - (t + 1)) * (growth first t * a) ≤ _ ∧
      _ ≤ growth first t * a * (j : ℝ)
    constructor
    · calc
        _ = (((j : ℝ) - (t + 1)) * a) * growth first t := by ring
        _ ≤ ((retainedIndex s j : ℝ) - t) * growth first t :=
          mul_le_mul_of_nonneg_right hshift hg
        _ ≤ _ := (ih _).1
    · calc
        _ ≤ growth first t * (retainedIndex s j : ℝ) := (ih _).2
        _ ≤ growth first t * ((j : ℝ) * a) := mul_le_mul_of_nonneg_left hb.2 hg
        _ = _ := by ring

private theorem one_add_sum_le_growth (first t : ℕ) :
    1 + ∑ i ∈ range t, reciprocal first i ≤ growth first t := by
  induction t with
  | zero => simp [growth]
  | succ t ih =>
    rw [sum_range_succ, growth_succ]
    have h := mul_le_mul_of_nonneg_right (one_le_growth first t) (reciprocal_nonneg first t)
    linarith

private noncomputable def primeRecip (n : ℕ) : ℝ :=
  1 / (Nat.nth Nat.Prime n : ℝ)

private theorem primeRecip_antitone : Antitone primeRecip := by
  intro m n h
  have hm : 0 < Nat.nth Nat.Prime m := (Nat.prime_nth_prime m).pos
  exact one_div_le_one_div_of_le (by exact_mod_cast hm)
    (by exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime h)

private theorem not_summable_primeRecip : ¬ Summable primeRecip := by
  intro h
  apply Nat.Primes.not_summable_one_div
  let index : Nat.Primes → ℕ := fun p => Nat.primeCounting' p
  have hindex (p : Nat.Primes) : Nat.nth Nat.Prime (index p) = (p : ℕ) :=
    Nat.nth_count p.prop
  have hinj : Function.Injective index := by
    intro p q hpq
    apply Nat.Primes.coe_nat_injective
    rw [← hindex p, ← hindex q, hpq]
  have heq : primeRecip ∘ index = fun p : Nat.Primes => (1 / p : ℝ) := by
    funext p
    simp only [Function.comp_apply, primeRecip, hindex]
  rw [← heq]
  exact h.comp_injective hinj

/-- Bounded dilation would bound the step indices by a linear function and
make the reciprocals of the primes on an arithmetic progression of indices summable. -/
private theorem exists_lt_growth (first : ℕ) (B : ℝ) :
    ∃ t, B < growth first t := by
  by_contra! hB
  obtain ⟨C, hC⟩ := exists_nat_ge (max B 1)
  have hBC : B ≤ (C : ℝ) := (le_max_left _ _).trans hC
  have hCpos : 0 < C := by
    have : (1 : ℝ) ≤ (C : ℝ) := (le_max_right _ _).trans hC
    exact_mod_cast zero_lt_one.trans_le this
  let _ : NeZero C := ⟨hCpos.ne'⟩
  have hs : Summable (reciprocal first) := by
    refine summable_of_sum_range_le (c := B - 1) (reciprocal_nonneg first) fun t => ?_
    linarith [(one_add_sum_le_growth first t).trans (hB t)]
  have hsub : Summable (fun n => primeRecip (C * (n + first))) := by
    refine hs.of_nonneg_of_le (fun n => by unfold primeRecip; positivity) fun t => ?_
    have hindexR : (stream first t (t + first) : ℝ) ≤ (C : ℝ) * ↑(t + first) :=
      (stream_bounds first t (t + first)).2.trans
        (mul_le_mul_of_nonneg_right ((hB t).trans hBC) (by positivity))
    have hindex : stream first t (t + first) ≤ C * (t + first) := by
      exact_mod_cast hindexR
    have hstep : step first t ≤ Nat.nth Nat.Prime (C * (t + first)) :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime hindex
    have hpos : 0 < step first t - 1 := by
      have := add_two_le_step first t
      omega
    exact one_div_le_one_div_of_le (by exact_mod_cast hpos)
      (by exact_mod_cast (Nat.sub_le (step first t) 1).trans hstep)
  have hmul : Summable (fun n => primeRecip (C * n)) :=
    (summable_nat_add_iff (f := fun n => primeRecip (C * n)) first).mp hsub
  apply not_summable_primeRecip
  apply (summable_indicator_mod_iff primeRecip_antitone (0 : ZMod C)).mp
  simpa using (summable_indicator_mod_iff_summable C 0 primeRecip).mpr (by simpa using hmul)

private theorem survivors_le_of_le_stream (first t x m : ℕ) (hx : x ≤ stream first t m) :
    survivors first x ≤ m := by
  classical
  unfold survivors
  calc
    _ ≤ ((range m).image (stream first t)).card := by
      apply card_le_card
      intro k hk
      obtain ⟨hkx, hkept⟩ := mem_filter.mp hk
      obtain ⟨j, rfl⟩ := hkept t
      refine mem_image.mpr ⟨j, mem_range.mpr ?_, rfl⟩
      exact (stream_strictMono first t).lt_iff_lt.mp ((mem_range.mp hkx).trans_le hx)
    _ ≤ m := card_image_le.trans_eq (card_range m)

private theorem survivors_bound (first t x : ℕ) :
    (survivors first x : ℝ) ≤ x / growth first t + t + 1 := by
  have hg : 0 < growth first t := zero_lt_one.trans_le (one_le_growth first t)
  cases h : survivors first x with
  | zero => exact by push_cast; positivity
  | succ m =>
    have hm : stream first t m < x := by
      by_contra! hx
      have := survivors_le_of_le_stream first t x m hx
      omega
    have hmul := (stream_bounds first t m).1.trans_lt (Nat.cast_lt.mpr hm)
    have hdiv := (lt_div_iff₀ hg).2 hmul
    push_cast
    linarith

private theorem density (first : ℕ) :
    Tendsto (fun x : ℕ => (survivors first x : ℝ) / x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t, ht⟩ := exists_lt_growth first (2 / ε)
  obtain ⟨X, hX⟩ := exists_nat_gt (((t : ℝ) + 1) / (ε / 2))
  refine ⟨max X 1, fun x hx => ?_⟩
  have hxpos : (0 : ℝ) < (x : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le ((le_max_right X 1).trans hx)
  have hg : 0 < growth first t := zero_lt_one.trans_le (one_le_growth first t)
  have hhalf : 0 < ε / 2 := by positivity
  have hinv : 1 / growth first t < ε / 2 := by
    apply (div_lt_iff₀ hg).2
    have h := (div_lt_iff₀ hε).1 ht
    linarith
  have hlarge : (t : ℝ) + 1 < (x : ℝ) * (ε / 2) := by
    apply (div_lt_iff₀ hhalf).1
    exact hX.trans_le (by exact_mod_cast (le_max_left X 1).trans hx)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hxpos]
  have hscaled := mul_lt_mul_of_pos_left hinv hxpos
  rw [mul_one_div] at hscaled
  linarith [survivors_bound first t x]

end OMA.OeisA059987

theorem OMA.solution : type_of% @OMA.S_oeis_a059987.main :=
  ⟨fun first => (OMA.OeisA059987.density first).comp Nat.tendsto_primeCounting,
    OMA.OeisA059987.term_strictMono, OMA.OeisA059987.kept_iff_diagonal,
    OMA.OeisA059987.first_terms⟩
