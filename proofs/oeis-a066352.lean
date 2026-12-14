import OMAStatements.S_oeis_a066352

namespace OMA.OeisA066352Proof

open OMA.S_oeis_a066352
open Function

private def candidates (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => p = 1 ∨ Nat.Prime p)

private lemma mem_candidates {p n : ℕ} :
    p ∈ candidates n ↔ p ≤ n ∧ (p = 1 ∨ Nat.Prime p) := by
  simp [candidates]

private lemma step_lt {n : ℕ} (hn : 0 < n) : step n < n := by
  have h₁ : 1 ∈ candidates n := mem_candidates.mpr ⟨hn, Or.inl rfl⟩
  have hp : 1 ≤ (candidates n).sup id := Finset.le_sup (f := id) h₁
  change n - (candidates n).sup id < n
  omega

private lemma step_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) : step n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [step]
  · have := step_lt hpos
    omega

private lemma iterate_eq_zero : ∀ k n : ℕ, n ≤ k → (step^[k]) n = 0 := by
  intro k
  induction k with
  | zero =>
      intro n hn
      simpa using hn
  | succ k ih =>
      intro n hn
      rw [Function.iterate_succ_apply]
      apply ih
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [step]
      · have := step_lt hpos
        omega

private lemma termCount_le (n : ℕ) : termCount n ≤ n :=
  Nat.sInf_le (show n ∈ {k : ℕ | (step^[k]) n = 0} from iterate_eq_zero n n le_rfl)

private lemma termCount_le_succ (n : ℕ) : termCount n ≤ termCount (step n) + 1 := by
  have hhit : (step^[termCount (step n)]) (step n) = 0 :=
    Nat.sInf_mem (s := {k : ℕ | (step^[k]) (step n) = 0})
      ⟨step n, iterate_eq_zero (step n) (step n) le_rfl⟩
  apply Nat.sInf_le
  change (step^[termCount (step n) + 1]) n = 0
  rwa [Function.iterate_succ_apply]

/-- The gap containing the input bounds the remainder after a greedy step. -/
private lemma cramer_step_bound (h : Cramer) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (step n : ℝ) ≤ C * Real.log (n : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · have h₂ : 2 ∈ candidates n := mem_candidates.mpr ⟨hn, Or.inr Nat.prime_two⟩
    obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨2, h₂⟩ id
    change (candidates n).sup id = p at hsup
    have hp₂ : 2 ≤ p := by
      have hle : 2 ≤ (candidates n).sup id := Finset.le_sup (f := id) h₂
      rwa [hsup] at hle
    obtain ⟨hpn, hp_prime⟩ := mem_candidates.mp hp
    have hp_prime' : Nat.Prime p := hp_prime.resolve_left (by omega)
    have hex : ∃ q : ℕ, n < q ∧ Nat.Prime q :=
      Nat.exists_infinite_primes (n + 1)
    let q := Nat.find hex
    obtain ⟨hnq, hq_prime⟩ : n < q ∧ Nat.Prime q := Nat.find_spec hex
    have hgap (r : ℕ) (hpr : p < r) (hrq : r < q) (hr : Nat.Prime r) : False := by
      by_cases hrn : r ≤ n
      · have hr_mem : r ∈ candidates n := mem_candidates.mpr ⟨hrn, Or.inr hr⟩
        have hle : r ≤ (candidates n).sup id := Finset.le_sup (f := id) hr_mem
        rw [hsup] at hle
        exact (not_le_of_gt hpr) hle
      · have hle : q ≤ r := Nat.find_min' hex ⟨lt_of_not_ge hrn, hr⟩
        exact (not_le_of_gt hrq) hle
    have hlog : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hpn)
    have hlog₀ : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
    have hstep : step n = n - p := by
      change n - (candidates n).sup id = n - p
      rw [hsup]
    calc
      (step n : ℝ) = (n : ℝ) - (p : ℝ) := by rw [hstep, Nat.cast_sub hpn]
      _ ≤ (q : ℝ) - (p : ℝ) := sub_le_sub_right (by exact_mod_cast hnq.le) _
      _ ≤ C * Real.log (p : ℝ) ^ 2 :=
        hC p q hp_prime' hq_prime (hpn.trans_lt hnq) hgap
      _ ≤ max C 0 * Real.log (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ max C 0 * Real.log (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ hlog₀ (hlog₀.trans hlog)).2 hlog)
          (le_max_right _ _)
  · rw [step_eq_zero_of_le_one (by omega), Nat.cast_zero]
    exact mul_nonneg (le_max_right _ _) (sq_nonneg _)

private lemma tower_mono : Monotone tower :=
  monotone_nat_of_le_succ fun k => (Nat.lt_two_pow_self (n := tower k)).le

private lemma succ_le_tower (k : ℕ) : k + 1 ≤ tower k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)

private lemma logStar_spec (n : ℕ) : n ≤ tower (logStar n) :=
  Nat.sInf_mem (s := {k : ℕ | n ≤ tower k}) ⟨n, (Nat.le_succ n).trans (succ_le_tower n)⟩

/-- Cubing the tower thresholds absorbs the squared logarithm for all sufficiently large heights. -/
private lemma step_le_tower_cube (h : Cramer) :
    ∃ L : ℕ, ∀ k n : ℕ, L ≤ k → n ≤ tower (k + 1) ^ 3 → step n ≤ tower k ^ 3 := by
  obtain ⟨C, hC₀, hC⟩ := cramer_step_bound h
  obtain ⟨L, hL⟩ := exists_nat_ge (C * (3 * Real.log 2) ^ 2)
  refine ⟨L, fun k n hk hn => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · simp [step]
  · have hcoef : C * (3 * Real.log 2) ^ 2 ≤ (tower k : ℝ) := by
      exact hL.trans (by exact_mod_cast hk.trans ((Nat.le_succ k).trans (succ_le_tower k)))
    have hlog : Real.log (n : ℝ) ≤ 3 * Real.log 2 * (tower k : ℝ) := by
      have hle : (n : ℝ) ≤ ((2 : ℝ) ^ tower k) ^ 3 := by
        exact_mod_cast hn
      calc
        Real.log (n : ℝ) ≤ Real.log (((2 : ℝ) ^ tower k) ^ 3) :=
          Real.log_le_log (by exact_mod_cast hn₀) hle
        _ = 3 * Real.log 2 * (tower k : ℝ) := by
          rw [Real.log_pow, Real.log_pow]
          push_cast
          ring
    have hlog₀ : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn₀)
    have hbound : (step n : ℝ) ≤ (tower k : ℝ) ^ 3 := by
      calc
        (step n : ℝ) ≤ C * Real.log (n : ℝ) ^ 2 := hC n
        _ ≤ C * (3 * Real.log 2 * (tower k : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left ((sq_le_sq₀ hlog₀ (hlog₀.trans hlog)).2 hlog) hC₀
        _ = (C * (3 * Real.log 2) ^ 2) * (tower k : ℝ) ^ 2 := by ring
        _ ≤ (tower k : ℝ) * (tower k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = (tower k : ℝ) ^ 3 := by ring
    exact_mod_cast hbound

private lemma termCount_le_tower_height (h : Cramer) :
    ∃ B : ℕ, ∀ k n : ℕ, n ≤ tower k → termCount n ≤ k + B := by
  obtain ⟨L, hL⟩ := step_le_tower_cube h
  refine ⟨tower L ^ 3, fun k n hn => ?_⟩
  have hshift : ∀ j m : ℕ, m ≤ tower (L + j) ^ 3 → termCount m ≤ j + tower L ^ 3 := by
    intro j
    induction j with
    | zero =>
        intro m hm
        exact (termCount_le m).trans (by simpa using hm)
    | succ j ih =>
        intro m hm
        have hstep := hL (L + j) m (Nat.le_add_right L j) hm
        have hcount := ih (step m) hstep
        have := termCount_le_succ m
        omega
  have hshifted : tower k ≤ tower (L + k) ^ 3 := by
    refine (tower_mono (Nat.le_add_left k L)).trans ?_
    have ht : 1 ≤ tower (L + k) := (Nat.zero_lt_succ _).trans_le (succ_le_tower _)
    exact le_self_pow ht (by decide)
  exact hshift k n (hn.trans hshifted)

end OMA.OeisA066352Proof

open OMA.S_oeis_a066352 OMA.OeisA066352Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a066352.main := by
  intro h
  obtain ⟨B, hB⟩ := termCount_le_tower_height h
  constructor
  · apply Asymptotics.IsBigO.of_bound (B + 1 : ℝ)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have ht : n ≤ tower (logStar n) := logStar_spec n
    have hlog : 1 ≤ logStar n := by
      by_contra! hlog
      have hz : logStar n = 0 := by omega
      rw [hz, tower] at ht
      omega
    have hcount : termCount n ≤ (B + 1) * logStar n := by
      calc
        termCount n ≤ logStar n + B := hB _ _ ht
        _ ≤ logStar n + B * logStar n :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hlog) _
        _ = (B + 1) * logStar n := by ring
    simpa only [norm_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      (show (termCount n : ℝ) ≤ (((B + 1) * logStar n : ℕ) : ℝ) by exact_mod_cast hcount)
  · let K := B + 1
    have hK : 0 < K := Nat.succ_pos B
    refine ⟨K, hK, fun n hn hne => ?_⟩
    have ha : termCount (a n) = n := Nat.sInf_mem hne
    have hquot : 1 ≤ n / K := (Nat.le_div_iff_mul_le hK).2 (by simpa using hn)
    by_contra! hsmall
    have hcount := hB (n / K - 1) (a n) hsmall
    rw [ha] at hcount
    have hlt : n / K - 1 + B < K * (n / K) := by
      have hmul : B ≤ B * (n / K) := Nat.le_mul_of_pos_right _ hquot
      calc
        n / K - 1 + B < n / K + B := by omega
        _ ≤ n / K + B * (n / K) := Nat.add_le_add_left hmul _
        _ = K * (n / K) := by dsimp [K]; ring
    exact (not_lt_of_ge (Nat.mul_div_le n K)) (hcount.trans_lt hlt)
