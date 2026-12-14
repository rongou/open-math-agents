import FormalConjectures.ErdosProblems.«876»

/-! Dyadic-block residue construction near `exp(√n)` for a subset-sum-free sequence with ratio 1. -/

open Filter Finset Real
open scoped Topology BigOperators

private noncomputable def demSeq : ℕ → ℕ
  | 0 => (⌈exp (√(1 : ℝ))⌉₊ / 2 + 1) * 2 + 1
  | n + 1 =>
    let s := Nat.log 2 (n + 2)
    let d := 2 ^ ((s + 1) * (s + 1))
    (max (demSeq n) ⌈exp (√(n + 2 : ℝ))⌉₊ / d + 1) * d + 2 ^ (s * s)

theorem OMA.solution : type_of% @Erdos876.erdos_876.variants.dem_ratio := by
  classical
  let st (n : ℕ) := Nat.log 2 (n + 1)
  let u (s : ℕ) : ℕ := 2 ^ (s * s)
  let base (n : ℕ) : ℝ := exp (√(n + 1 : ℝ))
  have hst_mono : Monotone st := fun _ _ h => Nat.log_monotone (Nat.succ_le_succ h)
  have hudvd {s t} (h : s ≤ t) : u s ∣ u t := pow_dvd_pow 2 (Nat.mul_le_mul h h)
  have husucc (s : ℕ) : u (s + 1) = 2 ^ (2 * s + 1) * u s := by
    simp only [u, ← pow_add]; congr 1; ring
  have hnb (n l : ℕ) : l < (l / u (st n + 1) + 1) * u (st n + 1) + u (st n) ∧
      (l / u (st n + 1) + 1) * u (st n + 1) + u (st n) ≤ l + 2 * u (st n + 1) := by
    let d := u (st n + 1)
    have hd : 0 < d := by positivity
    have hu : u (st n) ≤ d := Nat.le_of_dvd hd (hudvd (Nat.le_succ _))
    have := Nat.div_add_mod l d
    have := Nat.mod_lt l hd
    change l < (l / d + 1) * d + _ ∧ (l / d + 1) * d + _ ≤ l + 2 * d
    rw [Nat.add_mul, one_mul, Nat.mul_comm (l / d) d]; omega
  have hseq_eq (n : ℕ) : ∃ l, demSeq n = (l / u (st n + 1) + 1) * u (st n + 1) + u (st n) ∧
      ⌈base n⌉₊ ≤ l ∧ (∀ k, n = k + 1 → demSeq k ≤ l ∧ l = max (demSeq k) ⌈base (k + 1)⌉₊) := by
    cases n with
    | zero => exact ⟨⌈base 0⌉₊, by simp [demSeq, u, st, base], le_rfl, fun _ h => by omega⟩
    | succ k =>
      refine ⟨max (demSeq k) ⌈base (k + 1)⌉₊, ?_, le_max_right _ _, fun _ h => by
        cases h; exact ⟨le_max_left _ _, rfl⟩⟩
      simp [demSeq, u, st, base, add_assoc]; norm_num
  have hmono : StrictMono demSeq := strictMono_nat_of_lt_succ fun n => by
    obtain ⟨l, hl, _, hk⟩ := hseq_eq (n + 1)
    exact (hk n rfl).1.trans_lt (hl ▸ (hnb (n + 1) l).1)
  have hge (n : ℕ) : base n ≤ (demSeq n : ℝ) := by
    obtain ⟨l, hl, hlb, _⟩ := hseq_eq n
    exact (Nat.le_ceil _).trans (by exact_mod_cast hlb.trans (hl ▸ (hnb n l).1.le))
  have hpos (n : ℕ) : 0 < demSeq n := by exact_mod_cast (exp_pos _).trans_le (hge n)
  have hres (n : ℕ) : demSeq n ≡ u (st n) [MOD u (st n + 1)] := by
    obtain ⟨l, hl, _⟩ := hseq_eq n; rw [hl]; simp [Nat.ModEq, Nat.add_mod]
  have hdvd (n : ℕ) : u (st n) ∣ demSeq n :=
    Nat.modEq_zero_iff_dvd.1 (((hres n).of_dvd (hudvd (Nat.le_succ _))).trans
      (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  have hsf : Erdos876.IsSubsetSumFree (Set.range demSeq) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨hpos n, ?_⟩
    rintro ⟨B, hB, heq⟩
    let T := (range n).filter fun i => demSeq i ∈ B
    have hT : ∀ i ∈ T, i < n := fun _ hi => mem_range.1 (mem_filter.1 hi).1
    have him : T.image demSeq = B := by
      ext x; constructor
      · rintro hx; obtain ⟨i, hi, rfl⟩ := mem_image.1 hx; exact (mem_filter.1 hi).2
      · intro hx; obtain ⟨⟨i, rfl⟩, hlt⟩ := hB hx
        exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 (hmono.lt_iff_lt.1 hlt), hx⟩, rfl⟩
    rw [← him, sum_image fun _ _ _ _ h => hmono.injective h] at heq
    have hne : T.Nonempty := by
      by_contra! hh; rw [hh, sum_empty] at heq; exact (hpos n).ne' heq
    let s := st (T.min' hne)
    let U := T.filter fun i => st i = s
    have hs (i) (hi : i ∈ T) : s ≤ st i := hst_mono (T.min'_le i hi)
    have hU : U.Nonempty := ⟨T.min' hne, mem_filter.2 ⟨T.min'_mem _, rfl⟩⟩
    have hcard : U.card < 2 ^ (2 * s + 1) := by
      have hsub : U ⊆ range (2 ^ (s + 1) - 1) := fun i hi => by
        have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i + 1)
        change i + 1 < 2 ^ (st i + 1) at hx
        rw [(mem_filter.1 hi).2] at hx; exact mem_range.2 (by omega)
      have hc := (card_le_card hsub).trans_eq (card_range _)
      have : 0 < 2 ^ (s + 1) := by positivity
      exact lt_of_lt_of_le (by omega : U.card < 2 ^ (s + 1))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hsum : (∑ i ∈ T, demSeq i) ≡ U.card * u s [MOD u (s + 1)] :=
      calc _ ≡ ∑ i ∈ T, (if st i = s then u s else 0) [MOD u (s + 1)] := Nat.ModEq.sum fun i hi => by
            split_ifs with hi'
            · simpa [hi'] using hres i
            · exact Nat.modEq_zero_iff_dvd.2 ((hudvd (by have := hs i hi; omega)).trans (hdvd i))
        _ = U.card * u s := by simp [U, ← sum_filter]
    rw [← heq, husucc] at hsum
    have hsn : s ≤ st n := hst_mono (hT _ (T.min'_mem hne)).le
    by_cases hn : st n = s
    · have hfull : U = T := filter_true_of_mem fun i hi => le_antisymm (hn ▸ hst_mono (hT i hi).le) (hs i hi)
      have hcon := (hres n).symm; rw [hn, husucc] at hcon
      have hc : 1 * u s ≡ U.card * u s [MOD 2 ^ (2 * s + 1) * u s] := by simpa using hcon.trans hsum
      have hc' : 1 % 2 ^ (2 * s + 1) = U.card % 2 ^ (2 * s + 1) :=
        Nat.ModEq.mul_right_cancel' (by positivity : u s ≠ 0) hc
      have hr : 1 < 2 ^ (2 * s + 1) := Nat.one_lt_pow (by omega) (by decide)
      rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hcard, hfull] at hc'
      obtain ⟨j, hj⟩ := card_eq_one.1 hc'.symm
      exact (hmono (hT j (by simp [hj]))).ne (by simpa [hj] using heq.symm)
    · have hmod : demSeq n ≡ 0 [MOD 2 ^ (2 * s + 1) * u s] := by
        rw [← husucc]; exact Nat.modEq_zero_iff_dvd.2 ((hudvd (by omega)).trans (hdvd n))
      have hc' : 0 % 2 ^ (2 * s + 1) = U.card % 2 ^ (2 * s + 1) :=
        Nat.ModEq.mul_right_cancel' (by positivity : u s ≠ 0) (by simpa using hmod.symm.trans hsum)
      simp [Nat.mod_eq_of_lt hcard] at hc'
      exact (card_pos.2 hU).ne hc'
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have ht' := tendsto_sqrt_atTop.comp ht
  have hbr : Tendsto (fun n => base (n + 1) / base n) atTop (𝓝 1) := by
    have hd : Tendsto (fun n : ℕ => √((n : ℝ) + 1 + 1) - √((n : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => sub_nonneg.2 (sqrt_le_sqrt (by linarith))) (fun n => ?_)
        (tendsto_inv_atTop_zero.comp ht')
      have hx : 0 < √((n : ℝ) + 1) := sqrt_pos.2 (by positivity)
      change _ ≤ (√((n : ℝ) + 1))⁻¹
      rw [← one_div, le_div_iff₀ hx]
      have := sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)
      have := sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1 + 1)
      nlinarith [sq_nonneg (√((n : ℝ) + 1 + 1) - √((n : ℝ) + 1))]
    simpa [base, Nat.cast_add, ← exp_sub, Function.comp_def] using (continuous_exp.tendsto 0).comp hd
  have hus : Tendsto (fun n => (u (st n + 1) : ℝ) / base n) atTop (𝓝 0) := by
    have hlog : 0 < log 2 := log_pos (by norm_num)
    have hsmall := ht.eventually ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1 / 2) (by norm_num)).bound
      (show 0 < log 2 / 8 by positivity))
    have hlim : Tendsto (fun n : ℕ => exp (-(√((n : ℝ) + 1) / 2))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ht'.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (exp_pos _).le) ?_ hlim
    filter_upwards [hsmall, eventually_ge_atTop 1] with n hn h1
    let x : ℝ := n + 1
    have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 2 ≤ n + 1)
    have h : log x ^ 2 ≤ log 2 / 8 * √x := by
      change ‖log x ^ (2 : ℝ)‖ ≤ log 2 / 8 * ‖x ^ (1 / 2 : ℝ)‖ at hn
      rwa [rpow_two, ← sqrt_eq_rpow, norm_of_nonneg (sq_nonneg _), norm_of_nonneg (sqrt_nonneg _)] at hn
    have hs : (st n : ℝ) ≤ log x / log 2 := by simpa [st, logb, x] using natLog_le_logb (n + 1) 2
    have hs' : (st n : ℝ) + 1 ≤ 2 * (log x / log 2) := by
      linarith [(one_le_div hlog).2 (log_le_log (by norm_num) hx)]
    have hsq : ((st n : ℝ) + 1) ^ 2 * log 2 ≤ √x / 2 := calc
      _ ≤ (2 * (log x / log 2)) ^ 2 * log 2 := by gcongr
      _ = log x ^ 2 * (4 / log 2) := by field_simp; ring
      _ ≤ (log 2 / 8 * √x) * (4 / log 2) := by gcongr
      _ = √x / 2 := by field_simp; ring
    have hu : (u (st n + 1) : ℝ) = exp (((st n : ℝ) + 1) ^ 2 * log 2) := by
      rw [show u (st n + 1) = 2 ^ ((st n + 1) * (st n + 1)) from rfl, Nat.cast_pow, Nat.cast_ofNat,
        ← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul, log_exp]; push_cast; congr 1; ring
    rw [hu]; change exp _ / exp (√x) ≤ exp (-(√x / 2)); rw [← exp_sub, exp_le_exp]; linarith
  have hrat : Tendsto (fun n => (demSeq (n + 1) : ℝ) / demSeq n) atTop (𝓝 1) := by
    let r (n : ℕ) := base (n + 1) / base n
    let w (n : ℕ) := (u (st (n + 1) + 1) : ℝ) / base (n + 1)
    have hb : Tendsto (fun n => max 1 (r n) + 3 * w n * r n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).max hbr).add
        (((tendsto_const_nhds (x := (3 : ℝ))).mul (hus.comp (tendsto_add_atTop_nat 1))).mul hbr)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun n => (one_le_div (Nat.cast_pos.2 (hpos n))).2 (Nat.cast_le.2 (hmono (Nat.lt_succ_self n)).le))
      fun n => ?_
    let d : ℝ := u (st (n + 1) + 1)
    have hd : 1 ≤ d := by dsimp [d, u]; exact_mod_cast Nat.one_le_two_pow
    have hcur : (0 : ℝ) < demSeq n := by exact_mod_cast hpos n
    obtain ⟨l, hl, _, hk⟩ := hseq_eq (n + 1)
    have hstep : (demSeq (n + 1) : ℝ) ≤ max (demSeq n : ℝ) (⌈base (n + 1)⌉₊ : ℕ) + 2 * d := by
      have h2 := (hnb (n + 1) l).2
      rw [← hl, (hk n rfl).2] at h2
      dsimp [d]; exact_mod_cast h2
    have hmax : max (demSeq n : ℝ) (⌈base (n + 1)⌉₊ : ℕ) ≤ max (demSeq n : ℝ) (base (n + 1)) + 1 :=
      max_le (by linarith [le_max_left (demSeq n : ℝ) (base (n + 1))])
        (by linarith [(Nat.ceil_lt_add_one (show 0 ≤ base (n + 1) from (exp_pos _).le)).le, le_max_right (demSeq n : ℝ) (base (n + 1))])
    have hc : w n * r n = d / base n := by
      dsimp only [w, r, d]; exact div_mul_div_cancel₀ (exp_pos _).ne'
    change (demSeq (n + 1) : ℝ) / demSeq n ≤ max 1 (r n) + 3 * w n * r n
    rw [mul_assoc, hc]
    calc _ ≤ (max (demSeq n : ℝ) (base (n + 1)) + 3 * d) / demSeq n :=
          div_le_div_of_nonneg_right (by linarith) hcur.le
      _ = max 1 (base (n + 1) / demSeq n) + 3 * (d / demSeq n) := by
          rw [add_div, ← max_div_div_right hcur.le _ _, div_self hcur.ne', mul_div_assoc]
      _ ≤ _ := by dsimp only [r]; gcongr; exact hge n; exact hge n
  have hi := Set.infinite_range_of_injective hmono.injective
  refine ⟨Set.range demSeq, hi, hsf, ?_⟩
  have hh (n : ℕ) : Nat.nth (· ∈ Set.range demSeq) n = demSeq n := by
    simpa [Set.mem_range_self] using (Nat.nth_comp_of_strictMono (p := (· ∈ Set.range demSeq)) (n := n)
      hmono (fun _ h => h) fun hf => (hi hf).elim).symm
  simpa only [hh] using hrat
