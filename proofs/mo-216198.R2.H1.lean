import OMAReductions.R_mo_216198_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-216198.lean (author @laurilehtinen)
-- The declarations below are copied verbatim from that merged proof, trimmed to the ones this step uses.


namespace MO216198

open OMA.S_mo_216198

section MertensAP

open Filter MeasureTheory Finset
open scoped BigOperators Topology ArithmeticFunction Chebyshev

/-- Discrete summation by parts on `Icc a b` for `a ≤ b`. -/
lemma sum_smul_eq_sub_sum_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, w n • u n =
      w b • (∑ k ∈ Icc a b, u k) -
      ∑ n ∈ Ico a b, (w (n + 1) - w n) • (∑ k ∈ Icc a n, u k) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Icc a (m + 1) = insert (m + 1) (Icc a m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc a m := by simp
    have hIco : Ico a (m + 1) = insert m (Ico a m) := by
      ext k; simp only [mem_Ico, mem_insert]; omega
    have hnot_ico : m ∉ Ico a m := by simp
    rw [hIcc, sum_insert hnot, ih, hIco, sum_insert hnot_ico, sum_insert hnot]
    simp only [smul_add, sub_smul]
    abel

/-- Elementary bounds `X log X - X ≤ ∑_{n=1}^X log n ≤ X log X`. -/
lemma sum_log_Icc_bounds (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) * Real.log X - (X : ℝ) ≤ ∑ n ∈ Icc 1 X, Real.log n ∧
    ∑ n ∈ Icc 1 X, Real.log n ≤ (X : ℝ) * Real.log X := by
  constructor
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) - (k : ℝ) * Real.log k - 1 ≤ Real.log (k + 1 : ℕ) := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log k = Real.log (((k + 1 : ℕ) : ℝ) / k) :=
        (Real.log_div hk1_pos.ne' hk_pos.ne').symm
      have hle : Real.log (((k + 1 : ℕ) : ℝ) / k) ≤ ((k + 1 : ℕ) : ℝ) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hdiv : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / k := by push_cast; field_simp; ring
      rw [hdiv] at hle
      have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) ≤ 1 := by
        rw [hlog]
        calc (k : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / k)
            ≤ (k : ℝ) * (1 / k) := mul_le_mul_of_nonneg_left hle hk_pos.le
          _ = 1 := by field_simp
      push_cast at hmul ⊢; linarith
    induction X, hX using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext k; simp; omega
      rw [hIcc, sum_insert (by simp)]
      have hs := hstep m hm
      push_cast at hs ⊢
      linarith
  · calc ∑ n ∈ Icc 1 X, Real.log n
        ≤ ∑ _n ∈ Icc 1 X, Real.log X := by
          refine sum_le_sum fun n hn => Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) ?_
          exact_mod_cast (mem_Icc.mp hn).2
      _ = (X : ℝ) * Real.log X := by simp

/-- Exact divisor-swap identity `∑_{n=1}^X f(n) g(n)` for `g(n) = ∑_{d | n} h(d)` with `f` completely multiplicative. -/
lemma sum_mul_divisor_sum {E : Type*} [AddCommMonoid E]
    (f : ℕ → E → E) (h : ℕ → ℕ → E) (X : ℕ)
    (hcompat : ∀ d m, f (d * m) (h d m) = h d m) :
    ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f n (h d (n / d)) =
      ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), h d m := by
  let S := (Icc 1 X).sigma fun n => n.divisors
  let T := (Icc 1 X).sigma fun d => Icc 1 (X / d)
  have hLHS : ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f n (h d (n / d)) =
      ∑ p ∈ S, f p.1 (h p.2 (p.1 / p.2)) :=
    Finset.sum_sigma' (Icc 1 X) (fun n => n.divisors) (fun n d => f n (h d (n / d)))
  have hRHS : ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), h d m = ∑ p ∈ T, h p.1 p.2 :=
    Finset.sum_sigma' (Icc 1 X) (fun d => Icc 1 (X / d)) (fun d m => h d m)
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [S, T, mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hn1, hnX⟩, ⟨hdn, _⟩⟩ := hp
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdX : d ≤ X := le_trans (Nat.le_of_dvd (by omega) hdn) hnX
    exact ⟨⟨hd1, hdX⟩, Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega), Nat.div_le_div_right hnX⟩
  · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hdiv⟩
    simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    have h1 := Nat.mul_div_cancel' hp₁.2.1
    have h2 := Nat.mul_div_cancel' hp₂.2.1
    ext
    · dsimp only; rw [← h1, ← h2, hdiv]
    · rfl
  · rintro ⟨d, m⟩ hq
    simp only [S, T, mem_sigma, mem_Icc, Nat.mem_divisors] at hq ⊢
    obtain ⟨⟨hd1, hdX⟩, ⟨hm1, hmd⟩⟩ := hq
    refine ⟨⟨d * m, d⟩, ⟨⟨Nat.mul_pos hd1 hm1, ?_⟩, dvd_mul_right d m, (Nat.mul_pos hd1 hm1).ne'⟩, ?_⟩
    · have := (Nat.le_div_iff_mul_le hd1).mp hmd; linarith [mul_comm d m]
    · simp [Nat.mul_div_cancel_left m hd1]
  · rintro ⟨n, d⟩ hp
    simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hp.2.1
    dsimp only
    conv_lhs => rw [← hmul]
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hp.2.1 (by omega))]
    exact hcompat d (n / d)

/-- Exact identity `∑_{n=1}^X log n = ∑_{d=1}^X Λ(d) * ⌊X / d⌋`. -/
lemma sum_log_eq_sum_vonMangoldt_mul_floor (X : ℕ) :
    ∑ n ∈ Icc 1 X, Real.log n = ∑ d ∈ Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Icc 1 X, Real.log n = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [sum_congr rfl h1]
  have h2 := sum_mul_divisor_sum (f := fun _ x => x) (h := fun d _ => Λ d) X (fun _ _ => rfl)
  rw [h2]
  refine sum_congr rfl fun d _ => by simp [mul_comm]

/-- Chebyshev upper bound on `Icc 1 X`: `∑_{d=1}^X Λ(d) ≤ (log 4 + 4) * X`. -/
lemma sum_vonMangoldt_Icc_le (X : ℕ) :
    ∑ d ∈ Icc 1 X, Λ d ≤ (Real.log 4 + 4) * X := by
  have h1 := Chebyshev.psi_le_const_mul_self (x := (X : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h1
  have h0 : ∑ n ∈ Icc 0 X, Λ n = ∑ n ∈ Icc 1 X, Λ n := by
    have : Icc 0 X = insert 0 (Icc 1 X) := by ext k; simp; omega
    rw [this, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rwa [h0] at h1

/-- Mertens' first theorem for von Mangoldt: `|∑_{d=1}^X Λ(d)/d - log X| ≤ log 4 + 5`. -/
lemma abs_sum_vonMangoldt_div_sub_log_le (X : ℕ) (hX : 1 ≤ X) :
    |(∑ d ∈ Icc 1 X, Λ d / (d : ℝ)) - Real.log X| ≤ Real.log 4 + 5 := by
  have hXpos : (0 : ℝ) < X := by positivity
  have hlog := sum_log_Icc_bounds X hX
  have hid := sum_log_eq_sum_vonMangoldt_mul_floor X
  have hpsi := sum_vonMangoldt_Icc_le X
  have hdiff_nonneg : 0 ≤ (X : ℝ) * (∑ d ∈ Icc 1 X, Λ d / (d : ℝ)) - ∑ d ∈ Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_nonneg fun d hd => ?_
    have hfl : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
    have hL : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc 0 ≤ Λ d * ((X : ℝ) / d - ((X / d : ℕ) : ℝ)) := mul_nonneg hL (sub_nonneg.mpr hfl)
      _ = (X : ℝ) * (Λ d / d) - Λ d * ((X / d : ℕ) : ℝ) := by ring
  have hdiff_le : (X : ℝ) * (∑ d ∈ Icc 1 X, Λ d / (d : ℝ)) - ∑ d ∈ Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) ≤
      (Real.log 4 + 4) * X := by
    rw [mul_sum, ← sum_sub_distrib]
    calc ∑ d ∈ Icc 1 X, ((X : ℝ) * (Λ d / d) - Λ d * ((X / d : ℕ) : ℝ))
        ≤ ∑ d ∈ Icc 1 X, Λ d := by
          refine sum_le_sum fun d hd => ?_
          have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
          have hfl : (X : ℝ) / d - 1 < ((X / d : ℕ) : ℝ) := by
            have hlt : X < (X / d + 1) * d := by
              have := Nat.lt_div_mul_add (a := X) (b := d) (by exact_mod_cast (mem_Icc.mp hd).1)
              linarith
            have hltR : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * d := by exact_mod_cast hlt
            have hdiv : (X : ℝ) / d < ((X / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdpos).mpr hltR
            linarith
          have hL : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          nlinarith [show (X : ℝ) * (Λ d / d) = Λ d * ((X : ℝ) / d) by ring]
      _ ≤ (Real.log 4 + 4) * X := hpsi
  rw [← hid] at hdiff_nonneg hdiff_le
  rw [abs_le]
  constructor
  · have : -((X : ℝ) * 1) ≤ (X : ℝ) * ((∑ d ∈ Icc 1 X, Λ d / d) - Real.log X) := by linarith [hlog.1]
    have hmul : -1 ≤ (∑ d ∈ Icc 1 X, Λ d / d) - Real.log X := by nlinarith
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  · have : (X : ℝ) * ((∑ d ∈ Icc 1 X, Λ d / d) - Real.log X) ≤ (Real.log 4 + 4) * X := by linarith [hlog.2]
    nlinarith

/-- Non-prime prime-power sum `∑_{n} (if n.Prime then 0 else Λ n) / n` is summable. -/
lemma summable_vonMangoldt_nonprime_div :
    Summable fun n : ℕ => (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (a := 0)
  refine h.congr fun n => ?_
  have hrc : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
    simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
  rw [hrc]

/-- Uniform bound on non-prime von Mangoldt reciprocal sums. -/
lemma exists_bound_vonMangoldt_nonprime_div :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) ≤ C := by
  refine ⟨∑' n : ℕ, (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ),
    tsum_nonneg fun n => by split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)],
    fun X => ?_⟩
  have heq : ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) =
      ∑ d ∈ Icc 1 X, (if d.Prime then (0 : ℝ) else Λ d) / (d : ℝ) := by
    rw [sum_filter]; refine sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [heq]
  exact summable_vonMangoldt_nonprime_div.sum_le_tsum (Icc 1 X) fun n _ => by
    split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

/-- Mertens' first theorem for all primes: `|∑_{p ≤ X} (log p) / p - log X| ≤ C`. -/
lemma mertens_first_all :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) - Real.log X| ≤ C := by
  obtain ⟨C₀, hC₀, hnp⟩ := exists_bound_vonMangoldt_nonprime_div
  refine ⟨Real.log 4 + 5 + C₀, by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)], fun X hX => ?_⟩
  have hsplit : ∑ d ∈ Icc 1 X, Λ d / (d : ℝ) =
      (∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) +
      (∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime (fun d => Λ d / (d : ℝ))]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have h1 := abs_sum_vonMangoldt_div_sub_log_le X hX
  have h2 := hnp X
  have h2nn : 0 ≤ ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) :=
    sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-- Partial sums of a nontrivial Dirichlet character mod `q` are bounded by `q`. -/
lemma norm_sum_char_Icc_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ n‖ ≤ q := by
  have hq : 0 < q := NeZero.pos q
  have hfull : ∀ m : ℕ, ∑ j ∈ range q, χ (m * q + 1 + j : ℕ) = 0 := by
    intro m
    have hbij : ∑ j ∈ range q, χ (m * q + 1 + j : ℕ) = ∑ x : ZMod q, χ x := by
      refine Finset.sum_bij (fun j _ => ((m * q + 1 + j : ℕ) : ZMod q)) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [mem_range] at hj₁ hj₂
        have heq' : ((m * q + 1 + j₁ : ℕ) : ZMod q) = ((m * q + 1 + j₂ : ℕ) : ZMod q) := heq
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] at heq'
        have h12 : (j₁ : ZMod q) = (j₂ : ZMod q) := add_left_cancel heq'
        have hv := congr_arg ZMod.val h12
        rw [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at hv
        exact hv
      · intro x _
        let r : ℕ := (x - 1).val
        refine ⟨r, mem_range.mpr (ZMod.val_lt _), ?_⟩
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
          Nat.cast_one, r, ZMod.natCast_zmod_val, add_sub_cancel]
      · intro _ _; rfl
    rw [hbij]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hper : ∀ k : ℕ, ∑ n ∈ Icc 1 (k * q), χ n = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hmul : (m + 1) * q = m * q + q := by ring
      have hsplit : Icc 1 ((m + 1) * q) = Icc 1 (m * q) ∪ Icc (m * q + 1) ((m + 1) * q) := by
        ext n; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 (m * q)) (Icc (m * q + 1) ((m + 1) * q)) := by
        rw [disjoint_left]; intro n h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hsplit, sum_union hdisj, ih, zero_add]
      have hshift : ∑ n ∈ Icc (m * q + 1) ((m + 1) * q), χ n = ∑ j ∈ range q, χ (m * q + 1 + j : ℕ) := by
        refine Finset.sum_bij (fun n _ => n - (m * q + 1)) ?_ ?_ ?_ ?_
        · intro n hn; simp only [mem_Icc, mem_range] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ heq; simp only [mem_Icc] at hn₁ hn₂; omega
        · intro j hj; simp only [mem_range] at hj
          refine ⟨m * q + 1 + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [mem_Icc] at hn
          have hsub : m * q + 1 + (n - (m * q + 1)) = n := by omega
          rw [hsub]
      rw [hshift, hfull m]
  set k := N / q
  set r := N % q
  have hN : N = k * q + r := by rw [mul_comm]; exact (Nat.div_add_mod N q).symm
  have hr : r < q := Nat.mod_lt N hq
  have hsplit : Icc 1 N = Icc 1 (k * q) ∪ Icc (k * q + 1) N := by
    ext n; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (k * q)) (Icc (k * q + 1) N) := by
    rw [disjoint_left]; intro n h1 h2; simp only [mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hdisj, hper k, zero_add]
  calc ‖∑ n ∈ Icc (k * q + 1) N, χ n‖
      ≤ ∑ n ∈ Icc (k * q + 1) N, ‖χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (k * q + 1) N, (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one n
    _ = ((Icc (k * q + 1) N).card : ℝ) := by simp
    _ ≤ q := by
      have hcard : (Icc (k * q + 1) N).card = r := by rw [Nat.card_Icc]; omega
      rw [hcard]; exact_mod_cast hr.le

/-- Quantitative convergence `∑_{n=1}^N χ(n)/n → LFunction χ 1` with error `≤ 2q/N`. -/
lemma norm_sum_char_div_sub_LFunction_one_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    ‖(∑ n ∈ Icc 1 N, χ n / (n : ℂ)) - DirichletCharacter.LFunction χ 1‖ ≤ 2 * (q : ℝ) / N := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Icc 1 n, χ k
  have hS : ∀ n, ‖S n‖ ≤ q := fun n => norm_sum_char_Icc_le χ hχ n
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  -- For every real σ ≥ 1, the series ∑' n, S(n) * (n^(-σ) - (n+1)^(-σ)) converges uniformly on [1, 2]
  let term : ℝ → ℕ → ℂ := fun σ n =>
    if n = 0 then 0 else S n * (((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)
  have hdiff_bound : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℕ, 1 ≤ n →
      0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ∧
      (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 2 / ((n : ℝ) ^ 2) := by
    intro σ hσ n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hmono : ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) := by
      rw [Real.rpow_neg hn1_pos.le, Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos σ)
        (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by linarith [hσ.1]))
    refine ⟨sub_nonneg.mpr hmono, ?_⟩
    have hf : ∀ x ∈ Set.Icc (n : ℝ) (n + 1),
        HasDerivAt (fun t : ℝ => t ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      exact Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-σ)) (Set.Icc (n : ℝ) (n + 1)) := fun x hx =>
      (hf x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-σ))
      (fun x => (-σ) * x ^ (-σ - 1)) (by linarith : (n : ℝ) < n + 1) hcont
      (fun x hx => hf x ⟨hx.1.le, hx.2.le⟩)
    have hsub : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) = σ * ξ ^ (-σ - 1) := by
      have hmvt' : ((n + 1 : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) / 1 = (-σ) * ξ ^ (-σ - 1) := by
        simpa [add_sub_cancel_left] using hmvt.symm
      push_cast; linarith
    rw [hsub]
    have hξ_pos : 0 < ξ := lt_trans hn_pos hξ.1
    have hpow_le : ξ ^ (-σ - 1) ≤ (n : ℝ) ^ (-2 : ℝ) := by
      calc ξ ^ (-σ - 1) ≤ (n : ℝ) ^ (-σ - 1) := by
            rw [show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hξ_pos.le, Real.rpow_neg hn_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
              (Real.rpow_le_rpow hn_pos.le hξ.1.le (by linarith [hσ.1]))
        _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [hσ.1])
    have hn_sq : (n : ℝ) ^ (-2 : ℝ) = 1 / ((n : ℝ) ^ 2) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, one_div]
    rw [hn_sq] at hpow_le
    calc σ * ξ ^ (-σ - 1) ≤ σ * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by linarith [hσ.1])
      _ ≤ 2 * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hσ.2 (by positivity)
      _ = 2 / (n : ℝ) ^ 2 := by ring
  let bound : ℕ → ℝ := fun n => if n = 0 then 0 else (q : ℝ) * (2 / (n : ℝ) ^ 2)
  have hbound_sum : Summable bound := by
    have hsq : Summable (fun n : ℕ => (2 * (q : ℝ)) * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (q : ℝ))
    refine Summable.of_nonneg_of_le (fun n => by dsimp [bound]; split_ifs <;> positivity) (fun n => ?_) hsq
    dsimp [bound]
    split_ifs with h0
    · positivity
    · ring_nf; exact le_rfl
  have hterm_norm : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℕ, ‖term σ n‖ ≤ bound n := by
    intro σ hσ n
    dsimp [term, bound]
    split_ifs with h0
    · simp
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
      have hb := hdiff_bound σ hσ n hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1]
      exact mul_le_mul (hS n) hb.2 hb.1 hq0
  have hterm_summable : ∀ σ ∈ Set.Icc (1 : ℝ) 2, Summable (term σ) := fun σ hσ =>
    Summable.of_norm_bounded hbound_sum (hterm_norm σ hσ)
  -- Step 1: For σ ∈ (1, 2], LFunction χ σ = ∑' n, term σ n
  have hL_eq : ∀ σ ∈ Set.Ioc (1 : ℝ) 2, DirichletCharacter.LFunction χ (σ : ℂ) = ∑' n, term σ n := by
    intro σ hσ
    have hσ1 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ.1
    rw [DirichletCharacter.LFunction_eq_LSeries χ hσ1]
    have hLsumm : LSeriesSummable (fun k => χ k) (σ : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_real (m := 1) (fun n _ => χ.norm_le_one n) hσ.1
    have h1 : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), LSeries.term (fun k => χ k) (σ : ℂ) n)
        atTop (𝓝 (LSeries (fun k => χ k) (σ : ℂ))) := by
      exact (hLsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), LSeries.term (fun k => χ k) (σ : ℂ) n)
        atTop (𝓝 (∑' n, term σ n)) := by
      have heq_sum : ∀ M : ℕ, 1 ≤ M →
          ∑ n ∈ range (M + 1), LSeries.term (fun k => χ k) (σ : ℂ) n =
            ((M : ℝ) ^ (-σ) : ℝ) • S M + ∑ n ∈ range M, term σ n := by
        intro M hM
        have hrange : range (M + 1) = insert 0 (Icc 1 M) := by ext k; simp; omega
        rw [hrange, sum_insert (by simp), LSeries.term_zero, zero_add]
        have hcongr : ∑ n ∈ Icc 1 M, LSeries.term (fun k => χ k) (σ : ℂ) n =
            ∑ n ∈ Icc 1 M, ((n : ℝ) ^ (-σ)) • χ n := by
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
          rw [LSeries.term_of_ne_zero hn0, Complex.real_smul]
          have hcpow : ((n : ℂ) ^ (σ : ℂ))⁻¹ = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              ← Complex.ofReal_inv, Real.rpow_neg (Nat.cast_nonneg n)]
          rw [div_eq_mul_inv, hcpow, mul_comm]
        rw [hcongr, sum_smul_eq_sub_sum_diff (fun k => χ k) (fun n => (n : ℝ) ^ (-σ)) 1 M hM]
        have hIco_eq : -∑ n ∈ Ico 1 M, (((n + 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) • S n =
            ∑ n ∈ range M, term σ n := by
          rw [← sum_neg_distrib]
          have hrM : range M = insert 0 (Ico 1 M) := by ext k; simp; omega
          rw [hrM, sum_insert (by simp)]
          simp only [term, ↓reduceIte, zero_add]
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn).1; omega
          simp only [hn0, ↓reduceIte, Complex.real_smul]
          push_cast; ring
        rw [sub_eq_add_neg, hIco_eq]
      have htail : Tendsto (fun M : ℕ => ((M : ℝ) ^ (-σ) : ℝ) • S M) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun M : ℕ => (M : ℝ) ^ (-σ) * (q : ℝ)) (fun _ => norm_nonneg _) (fun M => ?_) ?_
        · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)]
          exact mul_le_mul_of_nonneg_left (hS M) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
        · have hrp : Tendsto (fun M : ℕ => (M : ℝ) ^ (-σ)) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by linarith [hσ.1])).comp tendsto_natCast_atTop_atTop
          simpa using hrp.mul_const (q : ℝ)
      have hts : Tendsto (fun M : ℕ => ∑ n ∈ range M, term σ n) atTop (𝓝 (∑' n, term σ n)) :=
        (hterm_summable σ ⟨hσ.1.le, hσ.2⟩).hasSum.tendsto_sum_nat
      have hsum := htail.add hts
      rw [zero_add] at hsum
      exact hsum.congr' ((eventually_ge_atTop 1).mono fun M hM => (heq_sum M hM).symm)
    exact tendsto_nhds_unique h1 h2
  -- Step 2: Take σ → 1+ using continuity of LFunction χ and dominated convergence
  have hL_one : DirichletCharacter.LFunction χ 1 = ∑' n, term 1 n := by
    have hLHS : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1)) := by
      have hcont : Continuous (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) :=
        (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
      have h1 := (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      rwa [Complex.ofReal_one] at h1
    have hRHS : Tendsto (fun σ : ℝ => ∑' n, term σ n) (𝓝[>] (1 : ℝ)) (𝓝 (∑' n, term 1 n)) := by
      refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n => ?_) ?_
      · dsimp [term]
        split_ifs with h0
        · exact tendsto_const_nhds
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          have hc1 : Continuous (fun σ : ℝ => (n : ℝ) ^ (-σ)) :=
            continuous_const.rpow continuous_neg (fun _ => Or.inl hn_pos.ne')
          have hc2 : Continuous (fun σ : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
            continuous_const.rpow continuous_neg (fun _ => Or.inl hn1_pos.ne')
          have hc : Continuous (fun σ : ℝ =>
              S n * (((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) :=
            continuous_const.mul (Complex.continuous_ofReal.comp (hc1.sub hc2))
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · have hmem : Set.Ioc (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioc_mem_nhdsGT one_lt_two
        exact Filter.mem_of_superset hmem fun σ hσ n => hterm_norm σ ⟨hσ.1.le, hσ.2⟩ n
    have hev : (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun σ : ℝ => ∑' n, term σ n) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT one_lt_two) hL_eq
    exact tendsto_nhds_unique (hLHS.congr' hev) hRHS
  -- Step 3: Compare partial sum ∑_{n=1}^N χ(n)/n with ∑' n, term 1 n
  have hpartial : ∑ n ∈ Icc 1 N, χ n / (n : ℂ) =
      ((N : ℝ) ^ (-1 : ℝ)) • S N + ∑ n ∈ range N, term 1 n := by
    have hcongr : ∑ n ∈ Icc 1 N, χ n / (n : ℂ) = ∑ n ∈ Icc 1 N, ((n : ℝ) ^ (-1 : ℝ)) • χ n := by
      refine sum_congr rfl fun n _ => ?_
      rw [Complex.real_smul, Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast,
        div_eq_mul_inv, mul_comm]
    rw [hcongr, sum_smul_eq_sub_sum_diff (fun k => χ k) (fun n => (n : ℝ) ^ (-1 : ℝ)) 1 N hN]
    have hIco_eq : -∑ n ∈ Ico 1 N, (((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) - (n : ℝ) ^ (-1 : ℝ)) • S n =
        ∑ n ∈ range N, term 1 n := by
      rw [← sum_neg_distrib]
      have hrN : range N = insert 0 (Ico 1 N) := by ext k; simp; omega
      rw [hrN, sum_insert (by simp)]
      simp only [term, ↓reduceIte, zero_add]
      refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn).1; omega
      simp only [hn0, ↓reduceIte, Complex.real_smul]
      push_cast; ring
    rw [sub_eq_add_neg, hIco_eq]
  have hsplit_tsum : ∑' n, term 1 n = (∑ n ∈ range N, term 1 n) + ∑' k, term 1 (k + N) :=
    ((hterm_summable 1 ⟨le_rfl, by norm_num⟩).sum_add_tsum_nat_add N).symm
  rw [hpartial, hL_one, hsplit_tsum]
  have hsub_eq : (((N : ℝ) ^ (-1 : ℝ)) • S N + ∑ n ∈ range N, term 1 n) -
      ((∑ n ∈ range N, term 1 n) + ∑' k, term 1 (k + N)) =
      ((N : ℝ) ^ (-1 : ℝ)) • S N - ∑' k, term 1 (k + N) := by abel
  rw [hsub_eq]
  have htele : HasSum (fun k : ℕ => (q : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)))
      ((q : ℝ) / (N : ℝ)) := by
    have hbase : HasSum (fun k : ℕ => 1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ))
        (1 / (N : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hsum_eq : ∀ M : ℕ,
            ∑ k ∈ range M, (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) =
              1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
          intro M
          induction M with
          | zero => simp
          | succ m ih =>
            rw [sum_range_succ, ih]
            push_cast; ring
        simp_rw [hsum_eq]
        have h0 : Tendsto (fun M : ℕ => 1 / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) := by
          have : Tendsto (fun M : ℕ => ((M + N : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
          exact tendsto_const_nhds.div_atTop this
        simpa using tendsto_const_nhds.sub h0
      · intro k
        have h1 : (0 : ℝ) < (k + N : ℕ) := by positivity
        have h2 : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + N)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    have hqbase := hbase.mul_left (q : ℝ)
    rwa [mul_one_div] at hqbase
  have htail_le : ‖∑' k, term 1 (k + N)‖ ≤ (q : ℝ) / (N : ℝ) := by
    have hs1 : Summable (fun k => term 1 (k + N)) :=
      (hterm_summable 1 ⟨le_rfl, by norm_num⟩).comp_injective (add_left_injective N)
    have hterm_le : ∀ k : ℕ, ‖term 1 (k + N)‖ ≤
        (q : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) := by
      intro k
      have hk0 : k + N ≠ 0 := by omega
      dsimp [term]
      simp only [hk0, ↓reduceIte, Real.rpow_neg_one, ← one_div]
      have hnn : 0 ≤ 1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < (k + N : ℕ) := by positivity
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by exact_mod_cast Nat.le_succ (k + N)))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (hS (k + N)) hnn
    calc ‖∑' k, term 1 (k + N)‖
        ≤ ∑' k, ‖term 1 (k + N)‖ := norm_tsum_le_tsum_norm hs1.norm
      _ ≤ ∑' k, (q : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) :=
          Summable.tsum_le_tsum hterm_le hs1.norm htele.summable
      _ = (q : ℝ) / (N : ℝ) := htele.tsum_eq
  have hhead_le : ‖((N : ℝ) ^ (-1 : ℝ)) • S N‖ ≤ (q : ℝ) / (N : ℝ) := by
    rw [norm_smul, Real.rpow_neg_one, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hS N) (Nat.cast_nonneg N)
  calc ‖((N : ℝ) ^ (-1 : ℝ)) • S N - ∑' k, term 1 (k + N)‖
      ≤ ‖((N : ℝ) ^ (-1 : ℝ)) • S N‖ + ‖∑' k, term 1 (k + N)‖ := norm_sub_le _ _
    _ ≤ (q : ℝ) / (N : ℝ) + (q : ℝ) / (N : ℝ) := add_le_add hhead_le htail_le
    _ = 2 * (q : ℝ) / (N : ℝ) := by ring

/-- `log n / n` is nonincreasing for `n ≥ 3`. -/
lemma log_div_anti (n : ℕ) (hn : 3 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    calc Real.log (((n + 1 : ℕ) : ℝ) / n)
        ≤ ((n + 1 : ℕ) : ℝ) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (n : ℝ) := by push_cast; field_simp; ring
  rw [div_le_div_iff₀ hn1_pos hn_pos]
  have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
    calc (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hstep hn_pos.le
      _ = 1 := by field_simp
  push_cast at hmul ⊢
  nlinarith

/-- Uniform bound `‖∑_{n=1}^X χ(n) (log n / n)‖ ≤ log 2 / 2 + 2q (log 3 / 3)` for nontrivial `χ`. -/
lemma norm_sum_char_log_div_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ ≤
      Real.log 2 / 2 + 2 * (q : ℝ) * (Real.log 3 / 3) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hlog2 : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hlog3 : 0 ≤ Real.log 3 / 3 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  by_cases hX3 : X < 3
  · interval_cases X
    · simp; positivity
    · simp; positivity
    · have hIcc : Icc 1 2 = {1, 2} := by decide
      rw [hIcc, sum_pair (by decide)]
      simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add,
        Nat.cast_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2]
      have h1 : ‖χ (2 : ℕ)‖ * (Real.log 2 / 2) ≤ 1 * (Real.log 2 / 2) :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one 2) hlog2
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * q) hlog3]
  · push Not at hX3
    have hsplit : Icc 1 X = Icc 1 2 ∪ Icc 3 X := by ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 2) (Icc 3 X) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have h12 : ‖∑ n ∈ Icc (1 : ℕ) 2, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ ≤ Real.log 2 / 2 := by
      have hIcc : Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, sum_pair (by decide)]
      simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add,
        Nat.cast_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2]
      have h1 : ‖χ (2 : ℕ)‖ * (Real.log 2 / 2) ≤ 1 * (Real.log 2 / 2) :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one 2) hlog2
      linarith
    have h3X : ‖∑ n ∈ Icc (3 : ℕ) X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ ≤
        2 * (q : ℝ) * (Real.log 3 / 3) := by
      let w : ℕ → ℝ := fun n => Real.log n / (n : ℝ)
      have hcongr : ∑ n ∈ Icc (3 : ℕ) X, χ n * ((w n : ℝ) : ℂ) = ∑ n ∈ Icc 3 X, w n • χ n :=
        sum_congr rfl fun n _ => by rw [Complex.real_smul, mul_comm]
      rw [hcongr, sum_smul_eq_sub_sum_diff (fun k : ℕ => χ k) w 3 X hX3]
      have hS3 : ∀ m : ℕ, 3 ≤ m → ‖∑ k ∈ Icc (3 : ℕ) m, χ k‖ ≤ 2 * (q : ℝ) := by
        intro m hm
        have hsp : Icc (1 : ℕ) m = Icc 1 2 ∪ Icc 3 m := by ext k; simp only [mem_Icc, mem_union]; omega
        have hd : Disjoint (Icc (1 : ℕ) 2) (Icc 3 m) := by
          rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
        have heq : ∑ k ∈ Icc (3 : ℕ) m, χ k =
            (∑ k ∈ Icc (1 : ℕ) m, χ k) - (∑ k ∈ Icc (1 : ℕ) 2, χ k) := by
          rw [hsp, sum_union hd, add_sub_cancel_left]
        rw [heq]
        calc ‖(∑ k ∈ Icc (1 : ℕ) m, χ k) - (∑ k ∈ Icc (1 : ℕ) 2, χ k)‖
            ≤ ‖∑ k ∈ Icc (1 : ℕ) m, χ k‖ + ‖∑ k ∈ Icc (1 : ℕ) 2, χ k‖ := norm_sub_le _ _
          _ ≤ q + q := add_le_add (norm_sum_char_Icc_le χ hχ m) (norm_sum_char_Icc_le χ hχ 2)
          _ = 2 * (q : ℝ) := by ring
      have hwX : 0 ≤ w X := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) (by positivity)
      have htele_all : ∀ M : ℕ, 3 ≤ M → ∑ n ∈ Ico 3 M, (w n - w (n + 1)) = w 3 - w M := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIco : Ico 3 (m + 1) = insert m (Ico 3 m) := by ext k; simp; omega
          rw [hIco, sum_insert (by simp), ih]; ring
      have htele : ∑ n ∈ Ico 3 X, (w n - w (n + 1)) = w 3 - w X := htele_all X hX3
      calc ‖w X • (∑ k ∈ Icc 3 X, χ k) - ∑ n ∈ Ico 3 X, (w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖
          ≤ ‖w X • (∑ k ∈ Icc 3 X, χ k)‖ + ‖∑ n ∈ Ico 3 X, (w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖ :=
            norm_sub_le _ _
        _ ≤ w X * (2 * q) + ∑ n ∈ Ico 3 X, (w n - w (n + 1)) * (2 * q) := by
            refine add_le_add ?_ ?_
            · rw [norm_smul, Real.norm_of_nonneg hwX]
              exact mul_le_mul_of_nonneg_left (hS3 X hX3) hwX
            · calc ‖∑ n ∈ Ico 3 X, (w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖
                  ≤ ∑ n ∈ Ico 3 X, ‖(w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖ := norm_sum_le _ _
                _ ≤ ∑ n ∈ Ico 3 X, (w n - w (n + 1)) * (2 * q) := by
                    refine sum_le_sum fun n hn => ?_
                    have hn3 : 3 ≤ n := (mem_Ico.mp hn).1
                    have hanti : w (n + 1) ≤ w n := log_div_anti n hn3
                    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
                    exact mul_le_mul_of_nonneg_left (hS3 n hn3) (sub_nonneg.mpr hanti)
        _ = 2 * (q : ℝ) * (w X + ∑ n ∈ Ico 3 X, (w n - w (n + 1))) := by
            rw [← sum_mul]; ring
        _ = 2 * (q : ℝ) * w 3 := by rw [htele]; ring
        _ = 2 * (q : ℝ) * (Real.log 3 / 3) := by simp [w]
    exact le_trans (norm_add_le _ _) (add_le_add h12 h3X)

/-- For any nontrivial Dirichlet character `χ` mod `q`, `∑_{d=1}^X χ(d) Λ(d) / d` is uniformly bounded. -/
lemma norm_sum_char_vonMangoldt_div_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      ‖∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ C := by
  have hLne : DirichletCharacter.LFunction χ 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have hLpos : 0 < ‖DirichletCharacter.LFunction χ 1‖ := norm_pos_iff.mpr hLne
  let Cnum : ℝ := Real.log 2 / 2 + 2 * (q : ℝ) * (Real.log 3 / 3) + 4 * (q : ℝ) * (Real.log 4 + 4)
  have hCnum : 0 ≤ Cnum := by
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨Cnum / ‖DirichletCharacter.LFunction χ 1‖, div_nonneg hCnum hLpos.le, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < X := by positivity
  -- Divisor swap: ∑_{n=1}^X χ(n) (log n / n) = ∑_{d=1}^X (χ(d) Λ(d) / d) * ∑_{m=1}^{X/d} χ(m) / m
  have hswap : ∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ) =
      ∑ d ∈ Icc 1 X, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) := by
    have h1 : ∀ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ) =
        ∑ d ∈ n.divisors, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (χ (n / d) / ((n / d : ℕ) : ℂ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      rw [← ArithmeticFunction.vonMangoldt_sum (n := n)]
      push_cast
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hχmul : χ n = χ d * χ (n / d) := by
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, map_mul]
      have hcast : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by exact_mod_cast hmul.symm
      rw [hχmul, hcast]
      ring
    rw [sum_congr rfl h1]
    have h2 := sum_mul_divisor_sum (f := fun _ x => x)
      (h := fun d m => (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (χ m / (m : ℂ))) X (fun _ _ => rfl)
    rw [h2]
    exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm
  -- Subtract L(1, χ) * ∑_{d=1}^X χ(d) Λ(d) / d
  let T : ℂ := ∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)
  have hdiff : (∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
      T * DirichletCharacter.LFunction χ 1 =
      ∑ d ∈ Icc 1 X, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) *
        ((∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1) := by
    rw [hswap, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  have hdiff_bound : ‖(∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
      T * DirichletCharacter.LFunction χ 1‖ ≤ 4 * (q : ℝ) * (Real.log 4 + 4) := by
    rw [hdiff]
    calc ‖∑ d ∈ Icc 1 X, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) *
            ((∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1)‖
        ≤ ∑ d ∈ Icc 1 X, ‖(χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) *
            ((∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Icc 1 X, (4 * (q : ℝ) / (X : ℝ)) * Λ d := by
          refine sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hdX : d ≤ X := (mem_Icc.mp hd).2
          have hdpos : (0 : ℝ) < d := by positivity
          have hm1 : 1 ≤ X / d := Nat.div_pos hdX hd1
          have hmpos : (0 : ℝ) < (X / d : ℕ) := by positivity
          have hLnn : 0 ≤ Λ d / (d : ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdpos.le
          have h2dm : (X : ℝ) ≤ 2 * (d : ℝ) * ((X / d : ℕ) : ℝ) := by
            have hnat : X ≤ 2 * d * (X / d) := by
              have hlt : X < d * (X / d) + d := by
                have := Nat.div_add_mod X d
                have hmod : X % d < d := Nat.mod_lt X hd1
                omega
              nlinarith
            exact_mod_cast hnat
          have hinv_m : 1 / ((X / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (X : ℝ) := by
            rw [div_le_div_iff₀ hmpos hXpos]; linarith
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLnn]
          have h1 : ‖χ d‖ * (Λ d / (d : ℝ)) ≤ Λ d / (d : ℝ) := by
            have := mul_le_mul_of_nonneg_right (χ.norm_le_one d) hLnn
            simpa using this
          have h2 : ‖(∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1‖ ≤
              2 * (q : ℝ) / ((X / d : ℕ) : ℝ) :=
            norm_sum_char_div_sub_LFunction_one_le χ hχ (X / d) hm1
          calc (‖χ d‖ * (Λ d / (d : ℝ))) *
                ‖(∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1‖
              ≤ (Λ d / (d : ℝ)) * (2 * (q : ℝ) / ((X / d : ℕ) : ℝ)) :=
                mul_le_mul h1 h2 (norm_nonneg _) hLnn
            _ = (Λ d / (d : ℝ)) * (2 * (q : ℝ)) * (1 / ((X / d : ℕ) : ℝ)) := by ring
            _ ≤ (Λ d / (d : ℝ)) * (2 * (q : ℝ)) * (2 * (d : ℝ) / (X : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv_m (by positivity)
            _ = (4 * (q : ℝ) / (X : ℝ)) * Λ d := by field_simp; ring
      _ = (4 * (q : ℝ) / (X : ℝ)) * ∑ d ∈ Icc 1 X, Λ d := by rw [← mul_sum]
      _ ≤ (4 * (q : ℝ) / (X : ℝ)) * ((Real.log 4 + 4) * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_Icc_le X) (by positivity)
      _ = 4 * (q : ℝ) * (Real.log 4 + 4) := by field_simp
  have hT_mul : ‖T‖ * ‖DirichletCharacter.LFunction χ 1‖ ≤ Cnum := by
    have htri : ‖T * DirichletCharacter.LFunction χ 1‖ ≤
        ‖∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ +
        ‖(∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
          T * DirichletCharacter.LFunction χ 1‖ := by
      have : T * DirichletCharacter.LFunction χ 1 =
          (∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
          ((∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
            T * DirichletCharacter.LFunction χ 1) := by ring
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    rw [norm_mul] at htri
    dsimp [Cnum]
    linarith [norm_sum_char_log_div_le χ hχ X, hdiff_bound]
  exact (le_div_iff₀ hLpos).mpr hT_mul

/-- Mertens' first theorem in residue classes modulo `2^k`:
`∑_{p ≤ X, p % 2^k = 2t+1} (log p) / p = (1 / 2^(k-1)) * log X + O(1)`. -/
lemma mertens_first_mod_pow_two (k t : ℕ) (hk : 1 ≤ k) (ht : t < 2 ^ (k - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1),
          Real.log p / (p : ℝ)) -
        ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * Real.log X| ≤ C := by
  let q : ℕ := 2 ^ k
  have : NeZero q := ⟨by positivity⟩
  have htot : q.totient = 2 ^ (k - 1) := by
    have h := Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)
    simpa [q] using h
  have h2t1_lt : 2 * t + 1 < q := by
    have hpow : q = 2 * 2 ^ (k - 1) := by
      dsimp [q]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  let a : ZMod q := ((2 * t + 1 : ℕ) : ZMod q)
  have ha_unit : IsUnit a := by
    rw [ZMod.isUnit_iff_coprime]
    have hcop2 : Nat.Coprime (2 * t + 1) 2 := by
      rw [Nat.coprime_two_right]; exact ⟨t, rfl⟩
    exact hcop2.pow_right k
  -- Collect uniform bounds for every nontrivial character χ mod q
  have hχ_bound : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
        ‖∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖ ≤ C := by
    intro χ hχ
    obtain ⟨C₁, hC₁, hΛ⟩ := norm_sum_char_vonMangoldt_div_le χ hχ
    obtain ⟨C₀, hC₀, hnp⟩ := exists_bound_vonMangoldt_nonprime_div
    refine ⟨C₁ + C₀, add_nonneg hC₁ hC₀, fun X hX => ?_⟩
    have hsplit : ∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ) =
        (∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) +
        (∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) := by
      rw [← sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime
        (fun d => χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ))]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
    have heq : ∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) =
        (∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) -
        (∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) := by
      rw [hsplit, add_sub_cancel_right]
    rw [heq]
    have hnp_norm : ‖∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime),
        χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ C₀ := by
      calc ‖∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖
          ≤ ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), ‖χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) := by
            refine sum_le_sum fun d _ => ?_
            have hnn : 0 ≤ Λ d / (d : ℝ) :=
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
            simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one d) hnn
        _ ≤ C₀ := hnp X
    exact le_trans (norm_sub_le _ _) (add_le_add (hΛ X hX) hnp_norm)
  choose Cχ hCχ_nn hCχ using hχ_bound
  obtain ⟨Call, hCall_nn, hmall⟩ := mertens_first_all
  let Ctot : ℝ := Call + Real.log 2 / 2 +
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      if h : χ ≠ 1 then Cχ χ h else 0
  have hCtot_nn : 0 ≤ Ctot := by
    refine add_nonneg (add_nonneg hCall_nn (by positivity)) (sum_nonneg fun χ _ => ?_)
    split_ifs with h
    · exact hCχ_nn χ h
    · exact le_rfl
  refine ⟨Ctot / (2 : ℝ) ^ (k - 1), div_nonneg hCtot_nn (by positivity), fun X hX => ?_⟩
  -- Orthogonality sum over all characters mod q
  have horth : (q.totient : ℂ) *
      (((∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
          Real.log p / (p : ℝ)) : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q,
        χ a⁻¹ * (∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) := by
    have hswap : ∑ χ : DirichletCharacter ℂ q,
          χ a⁻¹ * (∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) =
        ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ p) * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) := by
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => by rw [← sum_mul]
    rw [hswap]
    have hsimp : ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ p) * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) =
        ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (if p % q = 2 * t + 1 then (q.totient : ℂ) * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) else 0) := by
      refine sum_congr rfl fun p _ => ?_
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (p : ZMod q)]
      have hiff : a = (p : ZMod q) ↔ p % q = 2 * t + 1 := by
        dsimp [a]
        constructor
        · intro heq
          have hv := congr_arg ZMod.val heq.symm
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt h2t1_lt] at hv
          exact hv
        · intro hmod
          rw [← ZMod.natCast_mod p q, hmod]
      by_cases h1 : a = (p : ZMod q)
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2)), zero_mul]
    rw [hsimp, ← sum_filter, ← mul_sum, Complex.ofReal_sum]
    have hfilt : ((Icc 1 X).filter Nat.Prime).filter (fun p => p % q = 2 * t + 1) =
        (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1) := by
      ext p; simp [and_assoc]
    rw [hfilt]
  -- Split off χ = 1 from the character sum
  have htriv : (1 : DirichletCharacter ℂ q) a⁻¹ *
      (∑ p ∈ (Icc 1 X).filter Nat.Prime,
        (1 : DirichletCharacter ℂ q) p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) =
      (((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) -
        (if 2 ≤ X then Real.log 2 / 2 else 0) : ℝ) : ℂ) := by
    have h1a : (1 : DirichletCharacter ℂ q) a⁻¹ = 1 :=
      MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨a, (ZMod.inv_mul_eq_one_of_isUnit ha_unit a).mpr rfl⟩)
    rw [h1a, one_mul]
    have hval : ∀ p ∈ (Icc 1 X).filter Nat.Prime,
        (1 : DirichletCharacter ℂ q) p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) =
        if p = 2 then 0 else (((Real.log p / (p : ℝ)) : ℝ) : ℂ) := by
      intro p hp
      have hpr : p.Prime := (mem_filter.mp hp).2
      by_cases hp2 : p = 2
      · subst hp2
        have hnotu : ¬ IsUnit ((2 : ℕ) : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have hdvd : 2 ∣ q := dvd_pow_self 2 (by omega : k ≠ 0)
          have h2 : 2 ∣ Nat.gcd 2 q := Nat.dvd_gcd dvd_rfl hdvd
          rw [hcop.gcd_eq_one] at h2
          omega
        rw [if_pos rfl, MulChar.map_nonunit _ hnotu, zero_mul]
      · have hu : IsUnit (p : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          have hcop2 : Nat.Coprime p 2 :=
            (hpr.coprime_iff_not_dvd).mpr (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hd))
          exact hcop2.pow_right k
        simp [hp2, MulChar.one_apply hu]
    rw [sum_congr rfl hval]
    have hsum_if : ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (if p = 2 then (0 : ℂ) else (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) =
        (∑ p ∈ (Icc 1 X).filter Nat.Prime, (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) -
        (if 2 ≤ X then (((Real.log 2 / 2 : ℝ) : ℂ)) else 0) := by
      by_cases h2X : 2 ≤ X
      · have h2mem : 2 ∈ (Icc 1 X).filter Nat.Prime := by
          simp [mem_filter, mem_Icc, h2X, Nat.prime_two]
        rw [← add_sum_erase _ _ h2mem, ← add_sum_erase _ _ h2mem]
        simp only [↓reduceIte, h2X, zero_add, Nat.cast_ofNat]
        have hrest : ∑ p ∈ ((Icc 1 X).filter Nat.Prime).erase 2,
              (if p = 2 then (0 : ℂ) else (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) =
            ∑ p ∈ ((Icc 1 X).filter Nat.Prime).erase 2, (((Real.log p / (p : ℝ)) : ℝ) : ℂ) :=
          sum_congr rfl fun p hp => by simp [(mem_erase.mp hp).1]
        rw [hrest]; ring
      · simp only [h2X, ↓reduceIte, sub_zero]
        refine sum_congr rfl fun p hp => ?_
        have hp2 : p ≠ 2 := by have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega
        simp [hp2]
    rw [hsum_if]
    push_cast
    split_ifs <;> simp
  have hnorm_tot : ‖(q.totient : ℂ) *
      (((∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
          Real.log p / (p : ℝ)) : ℝ) : ℂ) - ((Real.log X : ℝ) : ℂ)‖ ≤ Ctot := by
    rw [horth, ← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)), htriv]
    have hrew : ((((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) -
          (if 2 ≤ X then Real.log 2 / 2 else 0) : ℝ) : ℂ) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) - ((Real.log X : ℝ) : ℂ) =
        ((((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) - Real.log X) -
          (if 2 ≤ X then Real.log 2 / 2 else 0) : ℝ) : ℂ) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [hrew]
    refine le_trans (norm_add_le _ _) ?_
    have h1 : ‖((((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) - Real.log X) -
        (if 2 ≤ X then Real.log 2 / 2 else 0) : ℝ) : ℂ)‖ ≤ Call + Real.log 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hsub := abs_sub ((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) - Real.log X)
        (if 2 ≤ X then Real.log 2 / 2 else 0)
      have hif : |if 2 ≤ X then Real.log 2 / 2 else 0| ≤ Real.log 2 / 2 := by
        split_ifs
        · rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
        · simp; positivity
      linarith [hmall X hX]
    have h2 : ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖ ≤
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, if h : χ ≠ 1 then Cχ χ h else 0 := by
      calc ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
              χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖
          ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
              χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, if h : χ ≠ 1 then Cχ χ h else 0 := by
            refine sum_le_sum fun χ hχ => ?_
            have hne : χ ≠ 1 := (mem_erase.mp hχ).1
            rw [dif_pos hne, norm_mul]
            have hna : ‖χ a⁻¹‖ ≤ 1 := χ.norm_le_one a⁻¹
            calc ‖χ a⁻¹‖ * ‖∑ p ∈ (Icc 1 X).filter Nat.Prime,
                    χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖
                ≤ 1 * Cχ χ hne := mul_le_mul hna (hCχ χ hne X hX) (norm_nonneg _) zero_le_one
              _ = Cχ χ hne := one_mul _
    exact add_le_add h1 h2
  have hreal_norm : |(2 : ℝ) ^ (k - 1) *
      (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
        Real.log p / (p : ℝ)) - Real.log X| ≤ Ctot := by
    have hcast : (q.totient : ℂ) *
        (((∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
            Real.log p / (p : ℝ)) : ℝ) : ℂ) - ((Real.log X : ℝ) : ℂ) =
        (((2 : ℝ) ^ (k - 1) *
          (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
            Real.log p / (p : ℝ)) - Real.log X : ℝ) : ℂ) := by
      rw [htot]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hnorm_tot
    exact hnorm_tot
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  calc |(∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1), Real.log p / (p : ℝ)) -
          ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * Real.log X|
      = |(2 : ℝ) ^ (k - 1) *
          (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1), Real.log p / (p : ℝ)) -
          Real.log X| / (2 : ℝ) ^ (k - 1) := by
        rw [show |(2 : ℝ) ^ (k - 1) *
            (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1), Real.log p / (p : ℝ)) -
            Real.log X| / (2 : ℝ) ^ (k - 1) =
            |((2 : ℝ) ^ (k - 1) *
              (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1), Real.log p / (p : ℝ)) -
              Real.log X) / (2 : ℝ) ^ (k - 1)| by rw [abs_div, abs_of_pos hpow_pos]]
        congr 1
        rw [sub_div, mul_div_cancel_left₀ _ hpow_pos.ne', one_div, div_eq_inv_mul]
    _ ≤ Ctot / (2 : ℝ) ^ (k - 1) := div_le_div_of_nonneg_right hreal_norm hpow_pos.le

/-- Generic passage from Mertens' 1st theorem `∑_{n=2}^X u(n) (log n)/n = c log X + O(1)`
to Mertens' 2nd theorem `∑_{n=2}^X u(n)/n = c log(log X) + O(1)` for `X ≥ 3`. -/
lemma mertens_second_of_first (u : ℕ → ℝ) (c C : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h1 : ∀ X : ℕ, 2 ≤ X → |(∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ)) - c * Real.log X| ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ X : ℕ, 3 ≤ X →
      |(∑ n ∈ Icc 2 X, u n / (n : ℝ)) - c * Real.log (Real.log X)| ≤ C' := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq_sum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let Ssq : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ 2)
  have hSsq : 0 ≤ Ssq := tsum_nonneg fun n => by positivity
  let C' : ℝ := c + c * |Real.log (Real.log 2)| + c * (2 / (Real.log 2) ^ 2 * Ssq) +
    2 * C / Real.log 2
  have hC' : 0 ≤ C' := by positivity
  refine ⟨C', hC', fun X hX => ?_⟩
  let a : ℕ → ℝ := fun n => u n * Real.log n / (n : ℝ)
  let S : ℕ → ℝ := fun n => ∑ k ∈ Icc 2 n, a k
  let E : ℕ → ℝ := fun n => S n - c * Real.log n
  have hE : ∀ n : ℕ, 2 ≤ n → |E n| ≤ C := h1
  let w : ℕ → ℝ := fun n => 1 / Real.log n
  have hcongr : ∑ n ∈ Icc 2 X, u n / (n : ℝ) = ∑ n ∈ Icc 2 X, w n • a n := by
    refine sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
    have hln : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    simp only [w, a, smul_eq_mul]; field_simp
  rw [hcongr, sum_smul_eq_sub_sum_diff a w 2 X (by omega)]
  have hrewrite : w X • S X - ∑ n ∈ Ico 2 X, (w (n + 1) - w n) • S n =
      c + c * (∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) +
      (w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n) := by
    have hXln : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    have hhead : w X • S X = c + w X * E X := by
      simp only [w, E, smul_eq_mul]; field_simp; ring
    have htail : -∑ n ∈ Ico 2 X, (w (n + 1) - w n) • S n =
        c * (∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) +
        ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n := by
      rw [← sum_neg_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
      have hln : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hln1 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
      have hSn : S n = c * Real.log n + E n := by dsimp [E]; ring
      simp only [w, smul_eq_mul, hSn]; field_simp; ring
    rw [sub_eq_add_neg, hhead, htail]; ring
  rw [hrewrite]
  have htele_ll_all : ∀ M : ℕ, 2 ≤ M →
      ∑ n ∈ Ico 2 M, (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
        Real.log (Real.log (M : ℝ)) - Real.log (Real.log 2) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIco : Ico 2 (m + 1) = insert m (Ico 2 m) := by ext k; simp; omega
      rw [hIco, sum_insert (by simp), ih]; ring
  have htele_ll := htele_ll_all X (by omega)
  have hstep_ll : ∀ n : ℕ, 2 ≤ n →
      |(1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| ≤
        2 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hln_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hln_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hln_ge
    have hln1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
    have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln_pos hln1_ge
    let d : ℝ := Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)
    have hd_nn : 0 ≤ d := sub_nonneg.mpr hln1_ge
    have hd_le : d ≤ 1 / (n : ℝ) := by
      dsimp [d]
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      calc Real.log (((n + 1 : ℕ) : ℝ) / n)
          ≤ ((n + 1 : ℕ) : ℝ) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (n : ℝ) := by push_cast; field_simp; ring
    let δ : ℝ := d / Real.log (n : ℝ)
    have hδ_nn : 0 ≤ δ := div_nonneg hd_nn hln_pos.le
    have hδ_le : δ ≤ 1 / ((n : ℝ) * Real.log 2) := by
      dsimp [δ]
      calc d / Real.log (n : ℝ) ≤ (1 / (n : ℝ)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hd_le hln_pos.le
        _ ≤ (1 / (n : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) hlog2_pos hln_ge
        _ = 1 / ((n : ℝ) * Real.log 2) := by ring
    have h1δ_pos : (0 : ℝ) < 1 + δ := by linarith
    have hratio : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) = 1 + δ := by
      dsimp [δ, d]; field_simp; ring
    have hlog_sub : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) =
        Real.log (1 + δ) := by
      rw [← Real.log_div hln1_pos.ne' hln_pos.ne', hratio]
    have h1_sub : 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) = δ / (1 + δ) := by
      have h1 : 1 + δ = Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) := hratio.symm
      rw [h1]
      dsimp [δ, d]; field_simp
    rw [hlog_sub, h1_sub]
    have hupper : Real.log (1 + δ) ≤ δ := by
      have := Real.log_le_sub_one_of_pos h1δ_pos; linarith
    have hlower : δ / (1 + δ) ≤ Real.log (1 + δ) := by
      have hpos : 0 < (1 + δ)⁻¹ := inv_pos.mpr h1δ_pos
      have h := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_inv] at h
      have heq : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
      linarith
    have hgap : Real.log (1 + δ) - δ / (1 + δ) ≤ δ ^ 2 := by
      have hdiff_δ : δ - δ / (1 + δ) = δ ^ 2 / (1 + δ) := by field_simp; ring
      have hdiv_le : δ ^ 2 / (1 + δ) ≤ δ ^ 2 :=
        div_le_self (sq_nonneg δ) (by linarith)
      linarith
    have habs : |δ / (1 + δ) - Real.log (1 + δ)| ≤ δ ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hlower), neg_sub]; exact hgap
    calc |δ / (1 + δ) - Real.log (1 + δ)|
        ≤ δ ^ 2 := habs
      _ ≤ (1 / ((n : ℝ) * Real.log 2)) ^ 2 := sq_le_sq' (by linarith [hδ_nn, hδ_le]) hδ_le
      _ = 1 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ 2 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by
          have hnn : 0 ≤ 1 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by positivity
          have h2 : 2 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) =
              2 * (1 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2)) := by ring
          linarith
  have hmain_err : |(∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
      Real.log (Real.log (X : ℝ))| ≤
      |Real.log (Real.log 2)| + 2 / (Real.log 2) ^ 2 * Ssq := by
    have hsplit : (∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
        Real.log (Real.log (X : ℝ)) =
        (∑ n ∈ Ico 2 X, ((1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))) -
        Real.log (Real.log 2) := by
      conv_rhs => rw [sum_sub_distrib, htele_ll]
      ring
    rw [hsplit]
    have hsum_le : |∑ n ∈ Ico 2 X, ((1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))| ≤
        2 / (Real.log 2) ^ 2 * Ssq := by
      calc |∑ n ∈ Ico 2 X, ((1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))|
          ≤ ∑ n ∈ Ico 2 X, |(1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ico 2 X, 2 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) :=
            sum_le_sum fun n hn => hstep_ll n (mem_Ico.mp hn).1
        _ = 2 / (Real.log 2) ^ 2 * ∑ n ∈ Ico 2 X, (1 / (n : ℝ) ^ 2) := by rw [← mul_sum]
        _ ≤ 2 / (Real.log 2) ^ 2 * Ssq :=
            mul_le_mul_of_nonneg_left (hsq_sum.sum_le_tsum (Ico 2 X) fun n _ => by positivity)
              (by positivity)
    linarith [abs_sub (∑ n ∈ Ico 2 X, ((1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))))
      (Real.log (Real.log 2))]
  have hE_err : |w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n| ≤ 2 * C / Real.log 2 := by
    have htele_w_all : ∀ M : ℕ, 2 ≤ M → ∑ n ∈ Ico 2 M, (w n - w (n + 1)) = w 2 - w M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIco : Ico 2 (m + 1) = insert m (Ico 2 m) := by ext k; simp; omega
        rw [hIco, sum_insert (by simp), ih]; ring
    have htele_w := htele_w_all X (by omega)
    have hwX_pos : 0 < w X := one_div_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < X)))
    have hwX_le : w X ≤ 1 / Real.log 2 :=
      one_div_le_one_div_of_le hlog2_pos (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X)))
    have h1 : |w X * E X| ≤ C / Real.log 2 := by
      rw [abs_mul, abs_of_pos hwX_pos]
      calc w X * |E X| ≤ (1 / Real.log 2) * C := mul_le_mul hwX_le (hE X (by omega)) (abs_nonneg _) (by positivity)
        _ = C / Real.log 2 := by ring
    have h2 : |∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n| ≤ C / Real.log 2 := by
      calc |∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n|
          ≤ ∑ n ∈ Ico 2 X, |(w n - w (n + 1)) * E n| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * C := by
            refine sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
            have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have hanti : w (n + 1) ≤ w n :=
              one_div_le_one_div_of_le hln_pos
                (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hanti)]
            exact mul_le_mul_of_nonneg_left (hE n hn2) (sub_nonneg.mpr hanti)
        _ = (w 2 - w X) * C := by rw [← sum_mul, htele_w]
        _ ≤ (1 / Real.log 2) * C := by
            have hw2 : w 2 = 1 / Real.log 2 := by simp [w]
            have : w 2 - w X ≤ 1 / Real.log 2 := by linarith
            exact mul_le_mul_of_nonneg_right this hC
        _ = C / Real.log 2 := by ring
    calc |w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n|
        ≤ |w X * E X| + |∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n| := abs_add_le _ _
      _ ≤ C / Real.log 2 + C / Real.log 2 := add_le_add h1 h2
      _ = 2 * C / Real.log 2 := by ring
  have hfinal : (c + c * (∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) +
      (w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n)) - c * Real.log (Real.log X) =
      c + c * ((∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
        Real.log (Real.log X)) +
      (w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n) := by ring
  rw [hfinal]
  calc |c + c * ((∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
          Real.log (Real.log X)) +
        (w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n)|
      ≤ |c + c * ((∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
          Real.log (Real.log X))| +
        |w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n| := abs_add_le _ _
    _ ≤ (|c| + |c * ((∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
          Real.log (Real.log X))|) + 2 * C / Real.log 2 :=
        add_le_add (abs_add_le _ _) hE_err
    _ ≤ c + c * (|Real.log (Real.log 2)| + 2 / (Real.log 2) ^ 2 * Ssq) + 2 * C / Real.log 2 := by
        rw [abs_of_nonneg hc, abs_mul, abs_of_nonneg hc]
        linarith [mul_le_mul_of_nonneg_left hmain_err hc]
    _ = C' := by dsimp [C']; ring

/-- Mertens' second theorem for all primes: `|∑_{p ≤ X} 1/p - log(log X)| ≤ C` for `X ≥ 3`. -/
lemma mertens_second_all :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 3 ≤ X →
      |(∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X)| ≤ C := by
  obtain ⟨C₁, hC₁, hm1⟩ := mertens_first_all
  let u : ℕ → ℝ := fun n => if n.Prime then 1 else 0
  have h1 : ∀ X : ℕ, 2 ≤ X → |(∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ)) - 1 * Real.log X| ≤ C₁ := by
    intro X hX
    have heq : ∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ) =
        ∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ) := by
      have hIcc : Icc 1 X = insert 1 (Icc 2 X) := by ext k; simp; omega
      rw [hIcc, filter_insert, if_neg Nat.not_prime_one, sum_filter]
      refine sum_congr rfl fun n _ => by dsimp [u]; split_ifs <;> simp
    rw [heq, one_mul]
    exact hm1 X (by omega)
  obtain ⟨C', hC', hm2⟩ := mertens_second_of_first u 1 C₁ zero_le_one hC₁ h1
  refine ⟨C', hC', fun X hX => ?_⟩
  have heq : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) = ∑ n ∈ Icc 2 X, u n / (n : ℝ) := by
    have hIcc : Icc 1 X = insert 1 (Icc 2 X) := by ext k; simp; omega
    rw [hIcc, filter_insert, if_neg Nat.not_prime_one, sum_filter]
    refine sum_congr rfl fun n _ => by dsimp [u]; split_ifs <;> simp
  rw [heq]
  simpa using hm2 X hX

/-- Mertens' second theorem in residue classes modulo `2^k`. -/
lemma mertens_second_mod_pow_two (k t : ℕ) (hk : 1 ≤ k) (ht : t < 2 ^ (k - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 3 ≤ X →
      |(∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1),
          (1 : ℝ) / (p : ℝ)) -
        ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * Real.log (Real.log X)| ≤ C := by
  obtain ⟨C₁, hC₁, hm1⟩ := mertens_first_mod_pow_two k t hk ht
  let u : ℕ → ℝ := fun n => if n.Prime ∧ n % (2 ^ k) = 2 * t + 1 then 1 else 0
  have h1 : ∀ X : ℕ, 2 ≤ X →
      |(∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ)) -
        ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * Real.log X| ≤ C₁ := by
    intro X hX
    have heq : ∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ) =
        ∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1),
          Real.log p / (p : ℝ) := by
      have hIcc : Icc 1 X = insert 1 (Icc 2 X) := by ext k; simp; omega
      rw [hIcc, filter_insert, if_neg (by simp [Nat.not_prime_one]), sum_filter]
      refine sum_congr rfl fun n _ => by dsimp [u]; split_ifs <;> simp
    rw [heq]
    exact hm1 X (by omega)
  obtain ⟨C', hC', hm2⟩ := mertens_second_of_first u ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) C₁
    (by positivity) hC₁ h1
  refine ⟨C', hC', fun X hX => ?_⟩
  have heq : ∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1),
        (1 : ℝ) / (p : ℝ) = ∑ n ∈ Icc 2 X, u n / (n : ℝ) := by
    have hIcc : Icc 1 X = insert 1 (Icc 2 X) := by ext k; simp; omega
    rw [hIcc, filter_insert, if_neg (by simp [Nat.not_prime_one]), sum_filter]
    refine sum_congr rfl fun n _ => by dsimp [u]; split_ifs <;> simp
  rw [heq]
  exact hm2 X hX

/-- Turán–Kubilius variance bound for `primeCount`:
`E_X[(ω(n) - log(log X))²] ≤ 2 log(log X) + C` for all `X ≥ 16`. -/
lemma turan_kubilius_primeCount :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 16 ≤ X →
      (∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2) / (X : ℝ) ≤
        2 * Real.log (Real.log X) + C := by
  obtain ⟨Cm, hCm, hm2⟩ := mertens_second_all
  let B : ℝ := 1 + Cm + Real.log 4
  have hB : 0 ≤ B := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  refine ⟨2 * (Cm + 2) + 2 * B ^ 2, by positivity, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < X := by positivity
  let y : ℕ := Nat.sqrt X
  have hy3 : 3 ≤ y := by
    dsimp [y]
    have : 4 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    omega
  have hy_sq : y * y ≤ X := Nat.sqrt_le X
  have hX_lt : X < (y + 1) * (y + 1) := Nat.lt_succ_sqrt X
  let P : Finset ℕ := (Icc 1 y).filter Nat.Prime
  let ωy : ℕ → ℕ := fun n => (P.filter fun p => p ∣ n).card
  let μy : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hμy_nn : 0 ≤ μy := sum_nonneg fun p _ => by positivity
  have hdiff_le1 : ∀ n ∈ Icc 1 X, (ωy n : ℝ) ≤ primeCount n ∧ (primeCount n : ℝ) - ωy n ≤ 1 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnX : n ≤ X := (mem_Icc.mp hn).2
    have hsub : P.filter (fun p => p ∣ n) ⊆ n.primeFactors := by
      intro p hp
      simp only [mem_filter, P, mem_Icc, Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1.2, hp.2, by omega⟩
    have hcard_le : ωy n ≤ primeCount n := card_le_card hsub
    have hrest_le : (n.primeFactors \ (P.filter fun p => p ∣ n)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      by_contra hne
      obtain ⟨hp_pf, hp_not⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hq_pf, hq_not⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_pf
      obtain ⟨hq_pr, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq_pf
      have hp_gt : y < p := by
        by_contra hle; push Not at hle
        exact hp_not (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.one_le, hle⟩, hp_pr⟩, hp_dvd⟩)
      have hq_gt : y < q := by
        by_contra hle; push Not at hle
        exact hq_not (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq_pr.one_le, hle⟩, hq_pr⟩, hq_dvd⟩)
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hne
      have hdvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
      have hle_n : p * q ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hge : (y + 1) * (y + 1) ≤ p * q := Nat.mul_le_mul hp_gt hq_gt
      omega
    have hcard_eq : primeCount n = ωy n + (n.primeFactors \ (P.filter fun p => p ∣ n)).card := by
      dsimp [primeCount, ωy]
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
    constructor
    · exact_mod_cast hcard_le
    · have : primeCount n ≤ ωy n + 1 := by omega
      have hR : (primeCount n : ℝ) ≤ (ωy n : ℝ) + 1 := by exact_mod_cast this
      linarith
  have hcount_dvd : ∀ d : ℕ, 1 ≤ d →
      ((Icc 1 X).filter fun n => d ∣ n).card = X / d := by
    intro d hd
    have hbij : ((Icc 1 X).filter fun n => d ∣ n).card = (Icc 1 (X / d)).card := by
      refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hd, Nat.div_le_div_right hn.1.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [mem_filter] at hn₁ hn₂
        have h1 := Nat.mul_div_cancel' hn₁.2
        have h2 := Nat.mul_div_cancel' hn₂.2
        rw [← h1, ← h2, heq]
      · intro m hm
        simp only [mem_Icc, mem_filter] at hm ⊢
        refine ⟨d * m, ⟨⟨Nat.mul_pos hd hm.1, ?_⟩, dvd_mul_right d m⟩, Nat.mul_div_cancel_left m hd⟩
        have := (Nat.le_div_iff_mul_le hd).mp hm.2; linarith [mul_comm d m]
    rw [hbij, Nat.card_Icc]; exact Nat.add_sub_cancel (X / d) 1
  have hS1_ge : (X : ℝ) * μy - (y : ℝ) ≤ ∑ n ∈ Icc 1 X, (ωy n : ℝ) := by
    have heq : ∑ n ∈ Icc 1 X, (ωy n : ℝ) = ∑ p ∈ P, ((X / p : ℕ) : ℝ) := by
      have h1 : ∀ n ∈ Icc 1 X, (ωy n : ℝ) = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by
        intro n _; dsimp [ωy]; rw [sum_boole]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
      rw [sum_boole, hcount_dvd p hp1]
    rw [heq]
    have hPcard : (P.card : ℝ) ≤ y := by
      have : P.card ≤ (Icc 1 y).card := card_le_card (filter_subset _ _)
      rw [Nat.card_Icc] at this; exact_mod_cast (by omega : P.card ≤ y)
    have hlow : ∑ p ∈ P, ((X : ℝ) / p - 1) ≤ ∑ p ∈ P, ((X / p : ℕ) : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hp1 : 1 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hp_pos : (0 : ℝ) < p := by positivity
      have hlt : X < (X / p + 1) * p := by
        have := Nat.lt_div_mul_add (a := X) (b := p) hp1; linarith
      have hltR : (X : ℝ) < (((X / p : ℕ) : ℝ) + 1) * p := by exact_mod_cast hlt
      have := (div_lt_iff₀ hp_pos).mpr hltR
      linarith
    have hsum_split : ∑ p ∈ P, ((X : ℝ) / p - 1) = (X : ℝ) * μy - (P.card : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
      congr 1; refine sum_congr rfl fun p _ => by ring
    linarith
  have hS2_le : ∑ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2 ≤ (X : ℝ) * μy + (X : ℝ) * μy ^ 2 := by
    have heq : ∑ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, (((Icc 1 X).filter fun n => p ∣ n ∧ q ∣ n).card : ℝ) := by
      have h1 : ∀ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2 =
          ∑ p ∈ P, ∑ q ∈ P, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
        intro n _
        have hω : (ωy n : ℝ) = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by dsimp [ωy]; rw [sum_boole]
        rw [sq, hω, sum_mul_sum]
        refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> simp_all
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => by rw [sum_boole]
    rw [heq]
    have hterm : ∀ p ∈ P, ∀ q ∈ P,
        (((Icc 1 X).filter fun n => p ∣ n ∧ q ∣ n).card : ℝ) ≤
          (if p = q then (X : ℝ) / p else 0) + (X : ℝ) / ((p : ℝ) * q) := by
      intro p hp q hq
      have hpr : p.Prime := (mem_filter.mp hp).2
      have hqr : q.Prime := (mem_filter.mp hq).2
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        have hf : ((Icc 1 X).filter fun n => p ∣ n ∧ p ∣ n) = (Icc 1 X).filter fun n => p ∣ n := by
          ext n; simp
        rw [hf, hcount_dvd p hpr.one_le]
        have hfl : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / p := Nat.cast_div_le
        linarith [show (0 : ℝ) ≤ (X : ℝ) / ((p : ℝ) * p) by positivity]
      · simp only [hpq, ↓reduceIte, zero_add]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hpr hqr).mpr hpq
        have hf : ((Icc 1 X).filter fun n => p ∣ n ∧ q ∣ n) = (Icc 1 X).filter fun n => p * q ∣ n := by
          ext n; simp only [mem_filter]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩,
            fun ⟨h1, h2⟩ => ⟨h1, dvd_trans (dvd_mul_right p q) h2, dvd_trans (dvd_mul_left q p) h2⟩⟩
        rw [hf, hcount_dvd (p * q) (Nat.mul_pos hpr.pos hqr.pos)]
        have hfl : ((X / (p * q) : ℕ) : ℝ) ≤ (X : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
        simpa [Nat.cast_mul] using hfl
    calc ∑ p ∈ P, ∑ q ∈ P, (((Icc 1 X).filter fun n => p ∣ n ∧ q ∣ n).card : ℝ)
        ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (X : ℝ) / p else 0) + (X : ℝ) / ((p : ℝ) * q)) :=
          sum_le_sum fun p hp => sum_le_sum fun q hq => hterm p hp q hq
      _ = (∑ p ∈ P, (X : ℝ) / p) + ∑ p ∈ P, ∑ q ∈ P, (X : ℝ) / ((p : ℝ) * q) := by
          simp_rw [sum_add_distrib]
          congr 1
          refine sum_congr rfl fun p hp => ?_
          rw [sum_ite_eq]; simp [hp]
      _ = (X : ℝ) * μy + (X : ℝ) * μy ^ 2 := by
          congr 1
          · rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
          · rw [sq, sum_mul_sum, mul_sum]
            refine sum_congr rfl fun p _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun q _ => by ring
  have hvar_y : ∑ n ∈ Icc 1 X, ((ωy n : ℝ) - μy) ^ 2 ≤ (X : ℝ) * μy + 2 * (X : ℝ) := by
    have hexp : ∑ n ∈ Icc 1 X, ((ωy n : ℝ) - μy) ^ 2 =
        (∑ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2) - 2 * μy * (∑ n ∈ Icc 1 X, (ωy n : ℝ)) +
          (X : ℝ) * μy ^ 2 := by
      have hcard : ((Icc 1 X).card : ℝ) = X := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc ∑ n ∈ Icc 1 X, ((ωy n : ℝ) - μy) ^ 2
          = ∑ n ∈ Icc 1 X, ((ωy n : ℝ) ^ 2 - 2 * μy * (ωy n : ℝ) + μy ^ 2) :=
            sum_congr rfl fun n _ => by ring
        _ = (∑ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2) - 2 * μy * (∑ n ∈ Icc 1 X, (ωy n : ℝ)) +
              (X : ℝ) * μy ^ 2 := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard]
    have hμy_le_y : μy ≤ y := by
      calc μy ≤ ∑ _p ∈ P, (1 : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
            exact div_le_one_of_le₀ hp1 (by positivity)
        _ = (P.card : ℝ) := by simp
        _ ≤ y := by
            have : P.card ≤ (Icc 1 y).card := card_le_card (filter_subset _ _)
            rw [Nat.card_Icc] at this; exact_mod_cast (by omega : P.card ≤ y)
    have hy2_le_X : (y : ℝ) * (y : ℝ) ≤ X := by exact_mod_cast hy_sq
    have hμyy : μy * (y : ℝ) ≤ X := le_trans (mul_le_mul_of_nonneg_right hμy_le_y (Nat.cast_nonneg y)) hy2_le_X
    rw [hexp]
    nlinarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlog_comp : Real.log (X : ℝ) / 2 - Real.log 2 ≤ Real.log (y : ℝ) ∧
      Real.log (y : ℝ) ≤ Real.log (X : ℝ) / 2 := by
    constructor
    · have hXle : (X : ℝ) ≤ (2 * (y : ℝ)) ^ 2 := by
        have hnat : X ≤ (2 * y) * (2 * y) := by nlinarith
        have hR : (X : ℝ) ≤ ((2 * y : ℕ) : ℝ) * ((2 * y : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; nlinarith
      have h1 := Real.log_le_log hXpos hXle
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h1
      push_cast at h1; linarith
    · have hy2 : (y : ℝ) ^ 2 ≤ X := by
        have hR : ((y * y : ℕ) : ℝ) ≤ X := by exact_mod_cast hy_sq
        push_cast at hR; nlinarith
      have h1 := Real.log_le_log (by positivity) hy2
      rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hll_diff : |Real.log (Real.log (y : ℝ)) - Real.log (Real.log (X : ℝ))| ≤ Real.log 4 := by
    have hle : Real.log (Real.log (y : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log hlogy_pos (by linarith [hlog_comp.2, hlogX_pos])
    have hlog16 : 4 * Real.log 2 ≤ Real.log (X : ℝ) := by
      have : (2 : ℝ) ^ 4 ≤ X := by norm_num; exact_mod_cast hX
      have h := Real.log_le_log (by positivity) this
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hge : Real.log (Real.log (X : ℝ)) - Real.log 4 ≤ Real.log (Real.log (y : ℝ)) := by
      rw [← Real.log_div hlogX_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
      exact Real.log_le_log (by positivity) (by linarith [hlog_comp.1, hlog16])
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; linarith
  have hμy_diff : |μy - Real.log (Real.log (X : ℝ))| ≤ Cm + Real.log 4 := by
    have hmy := hm2 y hy3
    calc |μy - Real.log (Real.log (X : ℝ))|
        = |(μy - Real.log (Real.log (y : ℝ))) +
            (Real.log (Real.log (y : ℝ)) - Real.log (Real.log (X : ℝ)))| := by ring_nf
      _ ≤ |μy - Real.log (Real.log (y : ℝ))| +
            |Real.log (Real.log (y : ℝ)) - Real.log (Real.log (X : ℝ))| := abs_add_le _ _
      _ ≤ Cm + Real.log 4 := add_le_add hmy hll_diff
  have hμy_le : μy ≤ Real.log (Real.log (X : ℝ)) + Cm := by
    have hmy := hm2 y hy3
    have hle : Real.log (Real.log (y : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log hlogy_pos (by linarith [hlog_comp.2, hlogX_pos])
    rw [abs_le] at hmy; linarith
  have htot : ∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 ≤
      2 * ((X : ℝ) * μy + 2 * (X : ℝ)) + 2 * (X : ℝ) * B ^ 2 := by
    have hpt : ∀ n ∈ Icc 1 X,
        ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 ≤
          2 * ((ωy n : ℝ) - μy) ^ 2 + 2 * B ^ 2 := by
      intro n hn
      have hd := hdiff_le1 n hn
      set u : ℝ := (ωy n : ℝ) - μy
      set v : ℝ := ((primeCount n : ℝ) - ωy n) + (μy - Real.log (Real.log X))
      have heq : (primeCount n : ℝ) - Real.log (Real.log X) = u + v := by dsimp [u, v]; ring
      have hv_abs : |v| ≤ B := by
        calc |v| ≤ |(primeCount n : ℝ) - ωy n| + |μy - Real.log (Real.log X)| := abs_add_le _ _
          _ ≤ 1 + (Cm + Real.log 4) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
              exact add_le_add hd.2 hμy_diff
          _ = B := by dsimp [B]; ring
      have hv_sq : v ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs v]; exact sq_le_sq' (by linarith [abs_nonneg v, hB]) hv_abs
      rw [heq]
      nlinarith [sq_nonneg (u - v)]
    calc ∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2
        ≤ ∑ n ∈ Icc 1 X, (2 * ((ωy n : ℝ) - μy) ^ 2 + 2 * B ^ 2) := sum_le_sum hpt
      _ = 2 * (∑ n ∈ Icc 1 X, ((ωy n : ℝ) - μy) ^ 2) + 2 * (X : ℝ) * B ^ 2 := by
          have hcard : ((Icc 1 X).card : ℝ) = X := by rw [Nat.card_Icc, Nat.add_sub_cancel]
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ 2 * ((X : ℝ) * μy + 2 * (X : ℝ)) + 2 * (X : ℝ) * B ^ 2 := by linarith [hvar_y]
  rw [div_le_iff₀ hXpos]
  nlinarith

end MertensAP

section ErdosKac

open Filter MeasureTheory Finset ProbabilityTheory
open scoped BigOperators Topology ENNReal NNReal

/-- Moments of `N(0, 1)`: `0` for odd `r`, `(2m - 1)!!` for `r = 2m`. -/
def gaussianMoment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℝ) * gaussianMoment n

lemma gaussianMoment_odd (m : ℕ) : gaussianMoment (2 * m + 1) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change ((2 * k + 2 : ℕ) : ℝ) * gaussianMoment (2 * k + 1) = 0
    rw [ih, mul_zero]

lemma gaussianMoment_even_succ (m : ℕ) :
    gaussianMoment (2 * (m + 1)) = (2 * (m : ℝ) + 1) * gaussianMoment (2 * m) := by
  change ((2 * m + 1 : ℕ) : ℝ) * gaussianMoment (2 * m) = _
  push_cast; ring

lemma gaussianMoment_nonneg (r : ℕ) : 0 ≤ gaussianMoment r := by
  induction r using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [gaussianMoment]
    | 1 => simp [gaussianMoment]
    | k + 2 =>
      simp only [gaussianMoment]
      exact mul_nonneg (Nat.cast_nonneg _) (ih k (by omega))

lemma gaussianMoment_even_div_factorial (m : ℕ) :
    gaussianMoment (2 * m) / ((2 * m).factorial : ℝ) = ((1 / 2 : ℝ) ^ m) / (m.factorial : ℝ) := by
  induction m with
  | zero => simp [gaussianMoment]
  | succ k ih =>
    rw [gaussianMoment_even_succ]
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac_k : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, hfac_k]
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hfk : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    calc (2 * (k : ℝ) + 1) * gaussianMoment (2 * k) /
          ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))
        = (gaussianMoment (2 * k) / ((2 * k).factorial : ℝ)) / (2 * ((k : ℝ) + 1)) := by
          field_simp
      _ = (((1 / 2 : ℝ) ^ k) / (k.factorial : ℝ)) / (2 * ((k : ℝ) + 1)) := by rw [ih]
      _ = ((1 / 2 : ℝ) ^ (k + 1)) / (((k : ℝ) + 1) * (k.factorial : ℝ)) := by
          rw [pow_succ]; field_simp

/-- Complex exponential Taylor remainder bound for real arguments:
`‖exp(i x) - ∑_{j < n} (i x)^j / j!‖ ≤ |x|^n / n!`. -/
lemma norm_cexp_I_mul_sub_taylor_le (n : ℕ) (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
      ∑ j ∈ range n, (((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))‖ ≤
      |x| ^ n / (n.factorial : ℝ) := by
  induction n generalizing x with
  | zero =>
    simp [Complex.norm_exp_ofReal_mul_I]
  | succ m ih =>
    let R : ℕ → ℝ → ℂ := fun k t =>
      Complex.exp ((t : ℂ) * Complex.I) -
        ∑ j ∈ range k, (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
    change ‖R (m + 1) x‖ ≤ |x| ^ (m + 1) / ((m + 1).factorial : ℝ)
    have hR0 : R (m + 1) 0 = 0 := by
      dsimp [R]
      rw [Finset.sum_range_succ']
      simp
    have hderiv : ∀ t : ℝ, HasDerivAt (R (m + 1)) (Complex.I * R m t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
        have hid : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        exact hid.cexp
      have h2 : HasDerivAt (fun s : ℝ => ∑ j ∈ range (m + 1), (((s : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)))
          (Complex.I * ∑ j ∈ range m, (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))) t := by
        have hsum := HasDerivAt.fun_sum (u := range (m + 1))
          (A := fun j (s : ℝ) => ((s : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
          (A' := fun j => if j = 0 then (0 : ℂ) else
            Complex.I * (((t : ℂ) * Complex.I) ^ (j - 1) / ((j - 1).factorial : ℂ)))
          (x := t) fun j _ => by
            cases j with
            | zero =>
              simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
              exact hasDerivAt_const t (1 : ℂ)
            | succ k =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              have hbase : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
              have hpow := (hbase.pow (k + 1)).div_const (((k + 1).factorial : ℕ) : ℂ)
              refine hpow.congr_deriv ?_
              rw [Nat.factorial_succ, Nat.add_sub_cancel]
              push_cast
              have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
              have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              field_simp
        refine hsum.congr_deriv ?_
        rw [Finset.sum_range_succ', if_pos rfl, add_zero, Finset.mul_sum]
        refine sum_congr rfl fun k _ => by simp
      have hsub := h1.sub h2
      refine hsub.congr_deriv ?_
      dsimp [R]; ring
    have hcont : Continuous (fun t : ℝ => Complex.I * R m t) := by
      dsimp [R]
      refine continuous_const.mul ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub ?_)
      exact continuous_finsetSum _ fun j _ =>
        ((Complex.continuous_ofReal.mul continuous_const).pow j).div_const _
    have hftc : R (m + 1) x = ∫ t in (0 : ℝ)..x, Complex.I * R m t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hcont.intervalIntegrable 0 x)
      rw [hR0, sub_zero] at h
      exact h.symm
    rw [hftc]
    have hbound_int : ∀ t : ℝ, ‖Complex.I * R m t‖ ≤ |t| ^ m / (m.factorial : ℝ) := by
      intro t
      rw [norm_mul, Complex.norm_I, one_mul]
      exact ih t
    by_cases hx : 0 ≤ x
    · calc ‖∫ t in (0 : ℝ)..x, Complex.I * R m t‖
          ≤ ∫ t in (0 : ℝ)..x, ‖Complex.I * R m t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ t in (0 : ℝ)..x, t ^ m / (m.factorial : ℝ) := by
            refine intervalIntegral.integral_mono_on hx (hcont.norm.intervalIntegrable 0 x)
              (((continuous_pow m).div_const _).intervalIntegrable 0 x) fun t ht => ?_
            simpa [abs_of_nonneg ht.1] using hbound_int t
        _ = (∫ t in (0 : ℝ)..x, t ^ m) / (m.factorial : ℝ) := intervalIntegral.integral_div _ _
        _ = (x ^ (m + 1) / ((m : ℝ) + 1)) / (m.factorial : ℝ) := by
            rw [integral_pow]; simp
        _ = |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
            rw [abs_of_nonneg hx, Nat.factorial_succ]; push_cast; field_simp
    · push Not at hx
      rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ t in x..(0 : ℝ), Complex.I * R m t‖
          ≤ ∫ t in x..(0 : ℝ), ‖Complex.I * R m t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.le
        _ ≤ ∫ t in x..(0 : ℝ), (-t) ^ m / (m.factorial : ℝ) := by
            refine intervalIntegral.integral_mono_on hx.le (hcont.norm.intervalIntegrable x 0)
              ((((continuous_neg.pow m).div_const _)).intervalIntegrable x 0) fun t ht => ?_
            simpa [abs_of_nonpos ht.2] using hbound_int t
        _ = (∫ t in x..(0 : ℝ), (-t) ^ m) / (m.factorial : ℝ) := intervalIntegral.integral_div _ _
        _ = (∫ t in (0 : ℝ)..(-x), t ^ m) / (m.factorial : ℝ) := by
            congr 1
            have h := intervalIntegral.integral_comp_neg (fun t : ℝ => t ^ m) (a := x) (b := 0)
            simpa using h
        _ = ((-x) ^ (m + 1) / ((m : ℝ) + 1)) / (m.factorial : ℝ) := by
            rw [integral_pow]; simp
        _ = |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
            rw [abs_of_neg hx, Nat.factorial_succ]; push_cast; field_simp

/-- Method of moments implies pointwise convergence of empirical characteristic functions to
`exp(-t²/2)`. -/
lemma tendsto_charFun_of_tendsto_moments (Z : ℕ → ℕ → ℝ)
    (hmom : ∀ r : ℕ, Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, (Z X n) ^ r) / (X : ℝ))
      atTop (𝓝 (gaussianMoment r))) (t : ℝ) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ))
      atTop (𝓝 (Complex.exp (-((t : ℂ) ^ 2) / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: pick M large so partial sum of exp(-t²/2) and tail bound (t²/2)^M / M! are both small
  have hexp_sum : Tendsto (fun M : ℕ => ∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ))
      atTop (𝓝 (Complex.exp (-((t : ℂ) ^ 2) / 2))) := by
    have hs := Complex.exp_eq_exp_ℂ ▸ (NormedSpace.expSeries_div_hasSum_exp (-((t : ℂ) ^ 2) / 2))
    simpa [div_eq_mul_inv] using hs.tendsto_sum_nat
  have htail_zero : Tendsto (fun M : ℕ => (t ^ 2 / 2) ^ M / (M.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (t ^ 2 / 2)).tendsto_atTop_zero
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hexp_sum) (ε / 3) (by positivity)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htail_zero) (ε / 4) (by positivity)
  let M : ℕ := max M₁ M₂
  have hM_exp : ‖(∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ)) -
      Complex.exp (-((t : ℂ) ^ 2) / 2)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hM₁ M (le_max_left _ _)
  have hM_tail : (t ^ 2 / 2) ^ M / (M.factorial : ℝ) < ε / 4 := by
    have h := hM₂ M (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  -- Step 2: express the degree 2M Taylor polynomial in moments as the degree M partial sum of exp(-t²/2)
  have hpoly_eq : ∑ j ∈ range (2 * M),
        (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) * (gaussianMoment j : ℂ) =
      ∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ) := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, sum_range_succ, sum_range_succ,
        sum_range_succ, ih, gaussianMoment_odd k, Complex.ofReal_zero, mul_zero, add_zero]
      congr 1
      have hI : Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by
        rw [pow_mul, Complex.I_sq]
      have hm_div : ((gaussianMoment (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) =
          (((1 / 2 : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, gaussianMoment_even_div_factorial]
      calc (((t : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)) * (gaussianMoment (2 * k) : ℂ)
          = ((t : ℂ) ^ (2 * k) * Complex.I ^ (2 * k)) *
              ((gaussianMoment (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) := by
            rw [mul_pow]; ring
        _ = ((t : ℂ) ^ 2) ^ k * (-1 : ℂ) ^ k * (((1 / 2 : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
            rw [hI, hm_div, pow_mul]
        _ = (-((t : ℂ) ^ 2) / 2) ^ k / (k.factorial : ℂ) := by
            push_cast
            rw [mul_div_assoc', ← mul_pow, ← mul_pow]
            ring
  -- Step 3: finite sum of empirical moments converges to hpoly_eq
  have hpoly_lim : Tendsto (fun X : ℕ =>
      ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
        ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ))
      atTop (𝓝 (∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ))) := by
    rw [← hpoly_eq]
    refine tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hmom j))
  -- Step 4: error bound term t^(2M)/(2M)! * E_X[Z^(2M)] converges to (t^2/2)^M / M! < ε / 4
  have herr_lim : Tendsto (fun X : ℕ =>
      (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * ((∑ n ∈ Icc 1 X, (Z X n) ^ (2 * M)) / (X : ℝ)))
      atTop (𝓝 ((t ^ 2 / 2) ^ M / (M.factorial : ℝ))) := by
    have heq_lim : (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * gaussianMoment (2 * M) =
        (t ^ 2 / 2) ^ M / (M.factorial : ℝ) := by
      have hsq : |t| ^ (2 * M) = (t ^ 2) ^ M := by rw [pow_mul, sq_abs]
      calc (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * gaussianMoment (2 * M)
          = (t ^ 2) ^ M * (gaussianMoment (2 * M) / ((2 * M).factorial : ℝ)) := by rw [hsq]; ring
        _ = (t ^ 2) ^ M * (((1 / 2 : ℝ) ^ M) / (M.factorial : ℝ)) := by
            rw [gaussianMoment_even_div_factorial]
        _ = ((t ^ 2) ^ M * (1 / 2 : ℝ) ^ M) / (M.factorial : ℝ) := by ring
        _ = (t ^ 2 / 2) ^ M / (M.factorial : ℝ) := by rw [← mul_pow, mul_one_div]
    rw [← heq_lim]
    exact tendsto_const_nhds.mul (hmom (2 * M))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hpoly_lim) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp herr_lim) (ε / 12) (by positivity)
  refine ⟨max 1 (max N₁ N₂), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (0 : ℝ) < X := by positivity
  have hN₁' := hN₁ X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX)
  have hN₂' := hN₂ X (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX)
  rw [dist_eq_norm] at hN₁' ⊢
  rw [Real.dist_eq] at hN₂'
  have happrox : ‖(∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ) -
      ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
        ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ)‖ ≤
      (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * ((∑ n ∈ Icc 1 X, (Z X n) ^ (2 * M)) / (X : ℝ)) := by
    have hrew : (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ) -
        ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
          ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ) =
        (∑ n ∈ Icc 1 X, (Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I) -
          ∑ j ∈ range (2 * M), ((((Z X n * t : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)))) /
          (X : ℂ) := by
      have hswap : ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
            ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ) =
          (∑ n ∈ Icc 1 X, ∑ j ∈ range (2 * M),
            ((((Z X n * t : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))) / (X : ℂ) := by
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun j _ => ?_
        push_cast
        rw [mul_div_assoc', mul_sum]
        congr 1
        refine sum_congr rfl fun n _ => ?_
        rw [mul_assoc, mul_pow, mul_pow]
        ring
      rw [hswap, ← sub_div, sum_sub_distrib]
    rw [hrew, norm_div, Complex.norm_natCast]
    calc ‖∑ n ∈ Icc 1 X, (Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I) -
            ∑ j ∈ range (2 * M), ((((Z X n * t : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)))‖ /
            (X : ℝ)
        ≤ (∑ n ∈ Icc 1 X, ‖Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I) -
            ∑ j ∈ range (2 * M), ((((Z X n * t : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))‖) /
            (X : ℝ) := div_le_div_of_nonneg_right (norm_sum_le _ _) hXpos.le
      _ ≤ (∑ n ∈ Icc 1 X, |Z X n * t| ^ (2 * M) / ((2 * M).factorial : ℝ)) / (X : ℝ) := by
          refine div_le_div_of_nonneg_right (sum_le_sum fun n _ => ?_) hXpos.le
          exact norm_cexp_I_mul_sub_taylor_le (2 * M) (Z X n * t)
      _ = (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((∑ n ∈ Icc 1 X, (Z X n) ^ (2 * M)) / (X : ℝ)) := by
          have hterm : ∀ n ∈ Icc 1 X,
              |Z X n * t| ^ (2 * M) / ((2 * M).factorial : ℝ) =
                (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * (Z X n) ^ (2 * M) := by
            intro n _
            rw [abs_mul, mul_pow, pow_mul (|Z X n|), sq_abs, ← pow_mul]
            ring
          rw [sum_congr rfl hterm, ← mul_sum, mul_div_assoc]
  have herr_small : (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) *
      ((∑ n ∈ Icc 1 X, (Z X n) ^ (2 * M)) / (X : ℝ)) < ε / 3 := by
    have hlt := (abs_lt.mp hN₂').2
    linarith
  let E₁ : ℂ := (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ) -
    ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
      ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ)
  let E₂ : ℂ := (∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
      ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ)) -
    ∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ)
  let E₃ : ℂ := (∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ)) -
    Complex.exp (-((t : ℂ) ^ 2) / 2)
  have hsub1 : (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ) -
      Complex.exp (-((t : ℂ) ^ 2) / 2) = E₁ + E₂ + E₃ := by dsimp [E₁, E₂, E₃]; ring
  rw [hsub1]
  have h1 : ‖E₁‖ < ε / 3 := lt_of_le_of_lt happrox herr_small
  have h2 : ‖E₂‖ < ε / 3 := hN₁'
  have h3 : ‖E₃‖ < ε / 3 := hM_exp
  calc ‖E₁ + E₂ + E₃‖ ≤ ‖E₁ + E₂‖ + ‖E₃‖ := norm_add_le _ _
    _ ≤ ‖E₁‖ + ‖E₂‖ + ‖E₃‖ := by linarith [norm_add_le E₁ E₂]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Empirical probability measure on `ℝ` for `Z : ℕ → ℝ` over `n ∈ Icc 1 X`. -/
noncomputable def empMeasure (X : ℕ) (Z : ℕ → ℝ) : Measure ℝ :=
  if X = 0 then Measure.dirac 0
  else ((X : ℝ≥0∞)⁻¹) • ∑ n ∈ Icc 1 X, Measure.dirac (Z n)

lemma empMeasure_isProb (X : ℕ) (Z : ℕ → ℝ) : IsProbabilityMeasure (empMeasure X Z) := by
  constructor
  unfold empMeasure
  split_ifs with h0
  · simp
  · simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top X)

lemma gaussianCDF_eq_toReal_gaussianReal (u : ℝ) :
    gaussianCDF u = ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic u)).toReal := by
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) (Set.Iic u),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ =>
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
  unfold gaussianCDF
  refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
  simp [ProbabilityTheory.gaussianPDFReal, div_eq_mul_inv, mul_comm]

lemma continuous_gaussianCDF : Continuous gaussianCDF := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε * Real.sqrt (2 * Real.pi), by positivity, fun v huv => ?_⟩
  have hdiff : ∀ a b : ℝ, a ≤ b →
      gaussianCDF b - gaussianCDF a ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
    intro a b hab
    have hsplit : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; by_cases hxa : x ≤ a; exact Or.inl hxa; exact Or.inr ⟨lt_of_not_ge hxa, hx⟩
      · rintro (h | h); exact le_trans h hab; exact h.2
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
      rw [Set.disjoint_left]; intro x h1 h2; simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2; linarith
    have hint : Integrable (fun y : ℝ => Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)) volume := by
      have h := ProbabilityTheory.integrable_gaussianPDFReal 0 1
      refine h.congr (ae_of_all _ fun y => ?_)
      simp [ProbabilityTheory.gaussianPDFReal, div_eq_mul_inv, mul_comm]
    unfold gaussianCDF
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
      add_sub_cancel_left]
    calc ∫ y in Set.Ioc a b, Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)
        ≤ ∫ _y in Set.Ioc a b, (1 : ℝ) / Real.sqrt (2 * Real.pi) := by
          refine setIntegral_mono_on hint.integrableOn
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y _ => ?_
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
      _ = (b - a) / Real.sqrt (2 * Real.pi) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
          ring
  have hmono : Monotone gaussianCDF := fun a b hab => by
    have hint : Integrable (fun y : ℝ => Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)) volume := by
      have h := ProbabilityTheory.integrable_gaussianPDFReal 0 1
      refine h.congr (ae_of_all _ fun y => ?_)
      simp [ProbabilityTheory.gaussianPDFReal, div_eq_mul_inv, mul_comm]
    exact setIntegral_mono_set hint.integrableOn (ae_of_all _ fun y => by positivity)
      (Eventually.of_forall (Set.Iic_subset_Iic.mpr hab))
  rw [Real.dist_eq] at huv ⊢
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  rcases le_total u v with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hle))]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at huv
    calc gaussianCDF v - gaussianCDF u
        ≤ (v - u) / Real.sqrt (2 * Real.pi) := hdiff u v hle
      _ < (ε * Real.sqrt (2 * Real.pi)) / Real.sqrt (2 * Real.pi) :=
          div_lt_div_of_pos_right huv hsqrt_pos
      _ = ε := mul_div_cancel_right₀ ε hsqrt_pos.ne'
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hle)), neg_sub]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at huv
    calc gaussianCDF u - gaussianCDF v
        ≤ (u - v) / Real.sqrt (2 * Real.pi) := hdiff v u hle
      _ < (ε * Real.sqrt (2 * Real.pi)) / Real.sqrt (2 * Real.pi) :=
          div_lt_div_of_pos_right huv hsqrt_pos
      _ = ε := mul_div_cancel_right₀ ε hsqrt_pos.ne'

/-- Method of moments implies convergence of empirical CDFs to `gaussianCDF u` via Lévy continuity. -/
lemma tendsto_density_of_tendsto_moments (Z : ℕ → ℕ → ℝ)
    (hmom : ∀ r : ℕ, Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, (Z X n) ^ r) / (X : ℝ))
      atTop (𝓝 (gaussianMoment r))) (u : ℝ) :
    Tendsto (fun X : ℕ => density X fun n => Z X n ≤ u) atTop (𝓝 (gaussianCDF u)) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun X => ⟨empMeasure X (Z X), empMeasure_isProb X (Z X)⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩
  have hchar : ∀ t : ℝ, Tendsto (fun X : ℕ => charFun (μs X : Measure ℝ) t) atTop
      (𝓝 (charFun (μ₀ : Measure ℝ) t)) := by
    intro t
    have h0 : charFun (μ₀ : Measure ℝ) t = Complex.exp (-((t : ℂ) ^ 2) / 2) := by
      change charFun (ProbabilityTheory.gaussianReal 0 1) t = _
      rw [ProbabilityTheory.charFun_gaussianReal]
      simp [neg_div]
    rw [h0]
    have hev : (fun X : ℕ => charFun (μs X : Measure ℝ) t) =ᶠ[atTop]
        (fun X : ℕ => (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with X hX
      have hX0 : X ≠ 0 := by omega
      change charFun (empMeasure X (Z X)) t = _
      rw [charFun_apply_real]
      unfold empMeasure
      rw [if_neg hX0, integral_smul_measure]
      have hint : ∀ n ∈ Icc 1 X, Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
          (Measure.dirac (Z X n)) := fun n _ => integrable_dirac (by simp)
      rw [integral_finsetSum_measure hint]
      simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_eq_div]
      congr 1
      exact sum_congr rfl fun n _ => by push_cast; ring
    exact (tendsto_charFun_of_tendsto_moments Z hmom t).congr' hev.symm
  have hweak : Tendsto μs atTop (𝓝 μ₀) := ProbabilityMeasure.tendsto_of_tendsto_charFun hchar
  have hnull : (μ₀ : Measure ℝ) (frontier (Set.Iic u)) = 0 := by
    rw [frontier_Iic]
    change ProbabilityTheory.gaussianReal 0 1 {u} = 0
    have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    exact measure_singleton u
  have hlim_enn := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hnull
  have hlim_real := (ENNReal.tendsto_toReal (measure_ne_top (μ₀ : Measure ℝ) (Set.Iic u))).comp hlim_enn
  change Tendsto (fun X : ℕ => ((μs X : Measure ℝ) (Set.Iic u)).toReal) atTop
    (𝓝 (((ProbabilityTheory.gaussianReal 0 1) (Set.Iic u)).toReal)) at hlim_real
  rw [← gaussianCDF_eq_toReal_gaussianReal u] at hlim_real
  have hev_dens : (fun X : ℕ => ((μs X : Measure ℝ) (Set.Iic u)).toReal) =ᶠ[atTop]
      (fun X : ℕ => density X fun n => Z X n ≤ u) := by
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX0 : X ≠ 0 := by omega
    change ((empMeasure X (Z X)) (Set.Iic u)).toReal = _
    unfold empMeasure density
    rw [if_neg hX0]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hsum_card : ∑ n ∈ Icc 1 X, (if Z X n ≤ u then (1 : ℝ≥0∞) else 0) =
        (((Icc 1 X).filter fun n => Z X n ≤ u).card : ℝ≥0∞) := by
      rw [Finset.sum_boole]
    rw [hsum_card, ENNReal.toReal_natCast, inv_mul_eq_div]
  exact hlim_real.congr' hev_dens

/-- Exact `m`-th central moment of `Bernoulli(1/p)`:
`(1 - 1/p) * (-1/p)^m + (1/p) * (1 - 1/p)^m`. -/
noncomputable def bernoulliMoment (p m : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * (-(1 / (p : ℝ))) ^ m + (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ m

lemma bernoulliMoment_one (p : ℕ) : bernoulliMoment p 1 = 0 := by
  unfold bernoulliMoment; ring

lemma bernoulliMoment_two (p : ℕ) :
    bernoulliMoment p 2 = 1 / (p : ℝ) - 1 / ((p : ℝ) ^ 2) := by
  unfold bernoulliMoment; ring

lemma bernoulliMoment_two_nonneg (p : ℕ) (hp : 1 ≤ p) : 0 ≤ bernoulliMoment p 2 := by
  rw [bernoulliMoment_two]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by positivity
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hp_pos]
  nlinarith

lemma abs_bernoulliMoment_le (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    |bernoulliMoment p m| ≤ 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinv_nn : 0 ≤ 1 / (p : ℝ) := by positivity
  have hinv_le : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h1m_nn : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr hinv_le
  have h1m_le : 1 - 1 / (p : ℝ) ≤ 1 := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  unfold bernoulliMoment
  calc |(1 - 1 / (p : ℝ)) * (-(1 / (p : ℝ))) ^ (k + 1) + (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (k + 1)|
      ≤ |(1 - 1 / (p : ℝ)) * (-(1 / (p : ℝ))) ^ (k + 1)| +
        |(1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (k + 1)| := abs_add_le _ _
    _ = (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (k + 1) +
        (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (k + 1) := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_of_nonneg h1m_nn, abs_of_nonneg hinv_nn]
    _ ≤ 1 * (1 / (p : ℝ)) + (1 / (p : ℝ)) * 1 := by
        refine add_le_add ?_ ?_
        · have hpow : (1 / (p : ℝ)) ^ (k + 1) ≤ 1 / (p : ℝ) := by
            rw [pow_succ']
            exact mul_le_of_le_one_right hinv_nn (pow_le_one₀ hinv_nn hinv_le)
          exact mul_le_mul h1m_le hpow (by positivity) zero_le_one
        · exact mul_le_mul_of_nonneg_left (pow_le_one₀ h1m_nn h1m_le) hinv_nn
    _ = 2 / (p : ℝ) := by ring

/-- Exact sieve approximation for the average over `n ∈ Icc 1 X` of a product of powers of
centered prime-divisibility indicators `∏_{p ∈ S} (1_{p | n} - 1/p)^{m(p)}`. -/
lemma avg_prod_centered_indicators (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (m : ℕ → ℕ) (X : ℕ) (hX : 1 ≤ X) :
    |(∑ n ∈ Icc 1 X, ∏ p ∈ S, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ (m p)) / (X : ℝ) -
      ∏ p ∈ S, bernoulliMoment p (m p)| ≤ (3 : ℝ) ^ S.card / (X : ℝ) := by
  have hXpos : (0 : ℝ) < X := by positivity
  let α : ℕ → ℝ := fun p => (-(1 / (p : ℝ))) ^ (m p)
  let β : ℕ → ℝ := fun p => (1 - 1 / (p : ℝ)) ^ (m p) - (-(1 / (p : ℝ))) ^ (m p)
  have hpt : ∀ n : ℕ, ∀ p ∈ S,
      ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ (m p) =
        (if p ∣ n then β p else 0) + α p := by
    intro n p _
    dsimp [α, β]
    split_ifs <;> ring
  have hdvd_all : ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ S → ((∀ p ∈ A, p ∣ n) ↔ (∏ p ∈ A, p) ∣ n) := by
    intro n A
    induction A using Finset.induction_on with
    | empty => intro _; simp
    | insert q B hqB ih =>
      intro hAS
      have hBS : B ⊆ S := Subset.trans (subset_insert q B) hAS
      have hqpr : q.Prime := hS q (hAS (mem_insert_self q B))
      rw [prod_insert hqB]
      have hcop : Nat.Coprime q (∏ p ∈ B, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : q ≠ p := fun h => hqB (h ▸ hp)
        exact (Nat.coprime_primes hqpr (hS p (hBS hp))).mpr hne
      constructor
      · intro hall
        exact hcop.mul_dvd_of_dvd_of_dvd (hall q (mem_insert_self q B))
          ((ih hBS).mp fun p hp => hall p (mem_insert_of_mem hp))
      · intro hdvd p hp
        rcases mem_insert.mp hp with hpq | hpB
        · rw [hpq]; exact dvd_trans (dvd_mul_right q _) hdvd
        · exact (ih hBS).mpr (dvd_trans (dvd_mul_left _ q) hdvd) p hpB
  have hprod_expand : ∀ n : ℕ,
      ∏ p ∈ S, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ (m p) =
        ∑ A ∈ S.powerset, (∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) *
          (if (∏ p ∈ A, p) ∣ n then (1 : ℝ) else 0) := by
    intro n
    rw [Finset.prod_congr rfl (hpt n), Finset.prod_add]
    refine sum_congr rfl fun A hA => ?_
    have hAS : A ⊆ S := mem_powerset.mp hA
    have hdvd_iff := hdvd_all n A hAS
    by_cases hall : ∀ p ∈ A, p ∣ n
    · rw [if_pos (hdvd_iff.mp hall), mul_one, mul_comm (∏ p ∈ S \ A, α p)]
      congr 1
      exact prod_congr rfl fun p hp => if_pos (hall p hp)
    · rw [if_neg (fun h => hall (hdvd_iff.mpr h)), mul_zero]
      push Not at hall
      obtain ⟨p₀, hp₀A, hp₀n⟩ := hall
      have h0 : ∏ p ∈ A, (if p ∣ n then β p else 0) = 0 :=
        prod_eq_zero hp₀A (if_neg hp₀n)
      rw [h0, zero_mul]
  have hcount_dvd : ∀ D : ℕ, 1 ≤ D →
      ((Icc 1 X).filter fun n => D ∣ n).card = X / D := by
    intro D hD
    have hbij : ((Icc 1 X).filter fun n => D ∣ n).card = (Icc 1 (X / D)).card := by
      refine Finset.card_bij (fun n _ => n / D) ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hD, Nat.div_le_div_right hn.1.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [mem_filter] at hn₁ hn₂
        rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
      · intro k hk
        simp only [mem_Icc, mem_filter] at hk ⊢
        refine ⟨D * k, ⟨⟨Nat.mul_pos hD hk.1, ?_⟩, dvd_mul_right D k⟩, Nat.mul_div_cancel_left k hD⟩
        have := (Nat.le_div_iff_mul_le hD).mp hk.2; linarith [mul_comm D k]
    rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
  have hbern_expand : ∏ p ∈ S, bernoulliMoment p (m p) =
      ∑ A ∈ S.powerset, (∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) * (1 / ((∏ p ∈ A, p : ℕ) : ℝ)) := by
    have hbm : ∀ p ∈ S, bernoulliMoment p (m p) = β p * (1 / (p : ℝ)) + α p := by
      intro p _; dsimp [bernoulliMoment, α, β]; ring
    rw [Finset.prod_congr rfl hbm, Finset.prod_add]
    refine sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Nat.cast_prod]
    simp only [one_div, Finset.prod_inv_distrib]
    ring
  have havg_expand : (∑ n ∈ Icc 1 X, ∏ p ∈ S, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ (m p)) / (X : ℝ) =
      ∑ A ∈ S.powerset, (∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) *
        (((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) := by
    simp_rw [hprod_expand]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun A hA => ?_
    rw [← mul_sum, sum_boole, hcount_dvd (∏ p ∈ A, p)
      (Finset.prod_pos fun p hp => (hS p (mem_powerset.mp hA hp)).pos), mul_div_assoc]
  rw [havg_expand, hbern_expand, ← sum_sub_distrib]
  have hα_le : ∀ p ∈ S, |α p| ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
    dsimp [α]
    rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hp1 (by positivity))
  have hβ_le : ∀ p ∈ S, |β p| ≤ 2 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
    have hinv_le : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
    have h1m_nn : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr hinv_le
    have h1m_le : 1 - 1 / (p : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    dsimp [β]
    calc |(1 - 1 / (p : ℝ)) ^ (m p) - (-(1 / (p : ℝ))) ^ (m p)|
        ≤ |(1 - 1 / (p : ℝ)) ^ (m p)| + |(-(1 / (p : ℝ))) ^ (m p)| := abs_sub _ _
      _ ≤ 1 + 1 := by
          refine add_le_add ?_ ?_
          · rw [abs_pow, abs_of_nonneg h1m_nn]; exact pow_le_one₀ h1m_nn h1m_le
          · rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
            exact pow_le_one₀ (by positivity) hinv_le
      _ = 2 := by norm_num
  calc |∑ A ∈ S.powerset, ((∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) * (((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) -
          (∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) * (1 / ((∏ p ∈ A, p : ℕ) : ℝ)))|
      ≤ ∑ A ∈ S.powerset, |(∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) *
          ((((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) - 1 / ((∏ p ∈ A, p : ℕ) : ℝ))| := by
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun A _ => ?_)
        rw [← mul_sub]
    _ ≤ ∑ A ∈ S.powerset, (2 : ℝ) ^ A.card / (X : ℝ) := by
        refine sum_le_sum fun A hA => ?_
        have hAS : A ⊆ S := mem_powerset.mp hA
        have hDpos : 1 ≤ ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hS p (hAS hp)).pos
        have hDR_pos : (0 : ℝ) < ((∏ p ∈ A, p : ℕ) : ℝ) := by positivity
        have herr : |(((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) - 1 / ((∏ p ∈ A, p : ℕ) : ℝ)| ≤ 1 / (X : ℝ) := by
          set D := ∏ p ∈ A, p
          have hfl_le : ((X / D : ℕ) : ℝ) ≤ (X : ℝ) / D := Nat.cast_div_le
          have hfl_ge : (X : ℝ) / D - 1 < ((X / D : ℕ) : ℝ) := by
            have hlt : X < (X / D + 1) * D := by
              have := Nat.lt_div_mul_add (a := X) (b := D) hDpos; linarith
            have hltR : (X : ℝ) < (((X / D : ℕ) : ℝ) + 1) * D := by exact_mod_cast hlt
            have := (div_lt_iff₀ hDR_pos).mpr hltR
            linarith
          have hle1 : ((X / D : ℕ) : ℝ) / (X : ℝ) ≤ 1 / (D : ℝ) := by
            rw [div_le_div_iff₀ hXpos hDR_pos]
            have := (le_div_iff₀ hDR_pos).mp hfl_le
            linarith
          have hge1 : 1 / (D : ℝ) - 1 / (X : ℝ) ≤ ((X / D : ℕ) : ℝ) / (X : ℝ) := by
            have h1 : ((X : ℝ) / D - 1) / (X : ℝ) ≤ ((X / D : ℕ) : ℝ) / (X : ℝ) :=
              div_le_div_of_nonneg_right hfl_ge.le hXpos.le
            have h2 : ((X : ℝ) / D - 1) / (X : ℝ) = 1 / (D : ℝ) - 1 / (X : ℝ) := by
              field_simp
            linarith
          rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
        have hPα : ∏ p ∈ S \ A, |α p| ≤ 1 :=
          Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => hα_le p (mem_sdiff.mp hp).1)
        have hPβ : ∏ p ∈ A, |β p| ≤ (2 : ℝ) ^ A.card := by
          calc ∏ p ∈ A, |β p| ≤ ∏ _p ∈ A, (2 : ℝ) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => hβ_le p (hAS hp))
            _ = (2 : ℝ) ^ A.card := by simp
        calc (∏ p ∈ S \ A, |α p|) * (∏ p ∈ A, |β p|) *
              |(((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) - 1 / ((∏ p ∈ A, p : ℕ) : ℝ)|
            ≤ (1 * (2 : ℝ) ^ A.card) * (1 / (X : ℝ)) :=
              mul_le_mul (mul_le_mul hPα hPβ (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one)
                herr (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ A.card / (X : ℝ) := by ring
    _ = (∑ A ∈ S.powerset, (2 : ℝ) ^ A.card) / (X : ℝ) := by rw [sum_div]
    _ = (3 : ℝ) ^ S.card / (X : ℝ) := by
        congr 1
        have h := Finset.prod_add (fun _ : ℕ => (2 : ℝ)) (fun _ : ℕ => (1 : ℝ)) S
        simp only [prod_const, one_pow, mul_one] at h
        norm_num at h
        exact h.symm

/-- Elementary bound `∑_{S ∈ P.powersetCard j} ∏_{p ∈ S} a p ≤ (∑_{p ∈ P} a p)^j` for `a ≥ 0`. -/
lemma sum_powersetCard_prod_le (P : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (j : ℕ) :
    ∑ S ∈ P.powersetCard j, ∏ p ∈ S, a p ≤ (∑ p ∈ P, a p) ^ j := by
  induction P using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ k =>
      have h0 : (∅ : Finset ℕ).powersetCard (k + 1) = ∅ := by
        ext S; simp [Finset.mem_powersetCard]; rintro rfl; simp
      rw [h0]; simp
  | insert q B hqB ih =>
    have haq : 0 ≤ a q := ha q (mem_insert_self q B)
    have haB : ∀ p ∈ B, 0 ≤ a p := fun p hp => ha p (mem_insert_of_mem hp)
    have hSB : 0 ≤ ∑ p ∈ B, a p := sum_nonneg haB
    rw [sum_insert hqB]
    cases j with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_succ_insert hqB, sum_union]
      · have hinj : Set.InjOn (insert q) (B.powersetCard k : Set (Finset ℕ)) := by
          intro S₁ hS₁ S₂ hS₂ heq
          have h1 : q ∉ S₁ := fun h => hqB ((mem_powersetCard.mp hS₁).1 h)
          have h2 : q ∉ S₂ := fun h => hqB ((mem_powersetCard.mp hS₂).1 h)
          rw [← erase_insert h1, heq, erase_insert h2]
        rw [sum_image hinj]
        have hprod_ins : ∀ S ∈ B.powersetCard k,
            ∏ p ∈ insert q S, a p = a q * ∏ p ∈ S, a p := fun S hS =>
          prod_insert (fun h => hqB ((mem_powersetCard.mp hS).1 h))
        rw [sum_congr rfl hprod_ins, ← mul_sum]
        have h1 := ih haB (k + 1)
        have h2 := ih haB k
        calc (∑ S ∈ B.powersetCard (k + 1), ∏ p ∈ S, a p) +
              a q * (∑ S ∈ B.powersetCard k, ∏ p ∈ S, a p)
            ≤ (∑ p ∈ B, a p) ^ (k + 1) + a q * (∑ p ∈ B, a p) ^ k :=
              add_le_add h1 (mul_le_mul_of_nonneg_left h2 haq)
          _ = (a q + ∑ p ∈ B, a p) * (∑ p ∈ B, a p) ^ k := by rw [pow_succ]; ring
          _ ≤ (a q + ∑ p ∈ B, a p) * (a q + ∑ p ∈ B, a p) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hSB (by linarith) k) (by linarith)
          _ = (a q + ∑ p ∈ B, a p) ^ (k + 1) := by rw [pow_succ']
      · rw [disjoint_left]
        intro S hS1 hS2
        obtain ⟨T, _, rfl⟩ := mem_image.mp hS2
        exact hqB ((mem_powersetCard.mp hS1).1 (mem_insert_self q T))

/-- Bound on tuples `τ : Fin r → P` whose image has cardinality `≤ k`. -/
lemma sum_tuples_small_image_le (P : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (r k : ℕ) :
    ∑ τ ∈ (Fintype.piFinset fun _ : Fin r => P).filter (fun τ => (univ.image τ).card ≤ k),
      ∏ p ∈ univ.image τ, a p ≤
      ((k + 1 : ℕ) : ℝ) * ((k : ℝ) ^ r) * (1 + ∑ p ∈ P, a p) ^ k := by
  let F := (Fintype.piFinset fun _ : Fin r => P).filter (fun τ => (univ.image τ).card ≤ k)
  let G := P.powerset.filter (fun S => S.card ≤ k)
  have hfiber : ∑ τ ∈ F, ∏ p ∈ univ.image τ, a p =
      ∑ S ∈ G, ((F.filter fun τ => univ.image τ = S).card : ℝ) * ∏ p ∈ S, a p := by
    have hmap : ∀ τ ∈ F, univ.image τ ∈ G := by
      intro τ hτ
      simp only [F, G, mem_filter, Fintype.mem_piFinset, mem_powerset] at hτ ⊢
      exact ⟨fun p hp => by obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact hτ.1 i, hτ.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun S _ => ?_
    calc ∑ τ ∈ F.filter (fun τ => univ.image τ = S), ∏ p ∈ univ.image τ, a p
        = ∑ _τ ∈ F.filter (fun τ => univ.image τ = S), ∏ p ∈ S, a p :=
          sum_congr rfl fun τ hτ => by rw [(mem_filter.mp hτ).2]
      _ = ((F.filter fun τ => univ.image τ = S).card : ℝ) * ∏ p ∈ S, a p := by simp
  rw [hfiber]
  have hcard_le : ∀ S ∈ G, ((F.filter fun τ => univ.image τ = S).card : ℝ) ≤ (k : ℝ) ^ r := by
    intro S hS
    have hSk : S.card ≤ k := (mem_filter.mp hS).2
    have hsub : F.filter (fun τ => univ.image τ = S) ⊆ Fintype.piFinset (fun _ : Fin r => S) := by
      intro τ hτ
      rw [Fintype.mem_piFinset]
      intro i
      rw [← (mem_filter.mp hτ).2]
      exact mem_image_of_mem τ (mem_univ i)
    have hc : (F.filter fun τ => univ.image τ = S).card ≤ S.card ^ r := by
      calc (F.filter fun τ => univ.image τ = S).card
          ≤ (Fintype.piFinset (fun _ : Fin r => S)).card := card_le_card hsub
        _ = S.card ^ r := by simp [Fintype.card_piFinset]
    have hcR : ((F.filter fun τ => univ.image τ = S).card : ℝ) ≤ (S.card : ℝ) ^ r := by
      exact_mod_cast hc
    exact le_trans hcR (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSk) r)
  have hG_sum : ∑ S ∈ G, ∏ p ∈ S, a p ≤ ((k + 1 : ℕ) : ℝ) * (1 + ∑ p ∈ P, a p) ^ k := by
    have hpart : G = (range (k + 1)).biUnion (fun j => P.powersetCard j) := by
      ext S
      simp only [G, mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      constructor
      · intro ⟨hSP, hSk⟩; exact ⟨S.card, by omega, hSP, rfl⟩
      · rintro ⟨j, hj, hSP, hcard⟩; exact ⟨hSP, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · calc ∑ j ∈ range (k + 1), ∑ S ∈ P.powersetCard j, ∏ p ∈ S, a p
          ≤ ∑ j ∈ range (k + 1), (∑ p ∈ P, a p) ^ j :=
            sum_le_sum fun j _ => sum_powersetCard_prod_le P a ha j
        _ ≤ ∑ _j ∈ range (k + 1), (1 + ∑ p ∈ P, a p) ^ k := by
            refine sum_le_sum fun j hj => ?_
            have hSP : 0 ≤ ∑ p ∈ P, a p := sum_nonneg ha
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
            calc (∑ p ∈ P, a p) ^ j ≤ (1 + ∑ p ∈ P, a p) ^ j :=
                  pow_le_pow_left₀ hSP (by linarith) j
              _ ≤ (1 + ∑ p ∈ P, a p) ^ k :=
                  pow_le_pow_right₀ (by linarith) hjk
        _ = ((k + 1 : ℕ) : ℝ) * (1 + ∑ p ∈ P, a p) ^ k := by simp
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun S h1 h2 =>
        hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  calc ∑ S ∈ G, ((F.filter fun τ => univ.image τ = S).card : ℝ) * ∏ p ∈ S, a p
      ≤ ∑ S ∈ G, (k : ℝ) ^ r * ∏ p ∈ S, a p :=
        sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (hcard_le S hS)
          (Finset.prod_nonneg fun p hp => ha p (mem_powerset.mp (mem_filter.mp hS).1 hp))
    _ = (k : ℝ) ^ r * ∑ S ∈ G, ∏ p ∈ S, a p := by rw [← mul_sum]
    _ ≤ (k : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) * (1 + ∑ p ∈ P, a p) ^ k) :=
        mul_le_mul_of_nonneg_left hG_sum (by positivity)
    _ = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) ^ r) * (1 + ∑ p ∈ P, a p) ^ k := by ring

/-- Finset of 2-to-1 tuples `τ : Fin r → P` (every prime in the image appears exactly twice). -/
noncomputable def pairTuples (r : ℕ) (P : Finset ℕ) : Finset (Fin r → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin r => P).filter fun τ =>
    ∀ p ∈ univ.image τ, (univ.filter fun i : Fin r => τ i = p).card = 2

lemma mem_pairTuples {r : ℕ} {P : Finset ℕ} {τ : Fin r → ℕ} :
    τ ∈ pairTuples r P ↔
      (∀ i : Fin r, τ i ∈ P) ∧
      ∀ p ∈ univ.image τ, (univ.filter fun i : Fin r => τ i = p).card = 2 := by
  classical
  unfold pairTuples
  simp only [mem_filter, Fintype.mem_piFinset]

/-- Finset of tuples `τ : Fin r → P` in which every value in the image appears at least twice. -/
noncomputable def survTuples (r : ℕ) (P : Finset ℕ) : Finset (Fin r → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin r => P).filter fun τ =>
    ∀ p ∈ univ.image τ, 2 ≤ (univ.filter fun i : Fin r => τ i = p).card

lemma mem_survTuples {r : ℕ} {P : Finset ℕ} {τ : Fin r → ℕ} :
    τ ∈ survTuples r P ↔
      (∀ i : Fin r, τ i ∈ P) ∧
      ∀ p ∈ univ.image τ, 2 ≤ (univ.filter fun i : Fin r => τ i = p).card := by
  classical
  unfold survTuples
  simp only [mem_filter, Fintype.mem_piFinset]

/-- Sum of `∏_{p ∈ image τ} w p` over all 2-to-1 tuples `τ : Fin (2m) → P`. -/
noncomputable def pairSum (m : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ τ ∈ pairTuples (2 * m) P, ∏ p ∈ univ.image τ, w p

lemma pairSum_mono_subset (m : ℕ) {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (w : ℕ → ℝ) (hw : ∀ p ∈ Q, 0 ≤ w p) :
    pairSum m P w ≤ pairSum m Q w := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun τ hτ _ =>
    Finset.prod_nonneg fun p hp => hw p (by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact (mem_pairTuples.mp hτ).1 i)
  intro τ hτ
  rw [mem_pairTuples] at hτ ⊢
  exact ⟨fun i => hPQ (hτ.1 i), hτ.2⟩

/-- Removing `0` and its unique partner `j.succ` gives the exact recursion
`pairSum (m + 1) P w = (2m + 1) * ∑ p ∈ P, w p * pairSum m (P.erase p) w`. -/
lemma pairSum_succ (m : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    pairSum (m + 1) P w =
      (2 * (m : ℝ) + 1) * ∑ p ∈ P, w p * pairSum m (P.erase p) w := by
  -- Define the bijection between `Σ p ∈ P, Fin (2m + 1) × pairTuples (2m) (P.erase p)` and `pairTuples (2m + 2) P`
  let dom := P.sigma fun p => (univ : Finset (Fin (2 * m + 1))) ×ˢ pairTuples (2 * m) (P.erase p)
  let mk : ((_ : ℕ) × (Fin (2 * m + 1) × (Fin (2 * m) → ℕ))) → (Fin (2 * (m + 1)) → ℕ) :=
    fun x => (0 : Fin (2 * m + 2)).insertNth x.1 (x.2.1.insertNth x.1 x.2.2)
  have hmk_image : ∀ p : ℕ, ∀ j : Fin (2 * m + 1), ∀ τ' : Fin (2 * m) → ℕ,
      univ.image ((0 : Fin (2 * m + 2)).insertNth p (j.insertNth p τ')) =
        insert p (univ.image τ') := by
    intro p j τ'
    ext q
    simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0; left; simp
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
        rw [Fin.insertNth_apply_succAbove]
        by_cases hij : i' = j
        · subst hij; left; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          right; exact ⟨k, by simp⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨(0 : Fin (2 * m + 2)).succAbove (j.succAbove k), by simp⟩
  have hmk_card_eq : ∀ p : ℕ, ∀ j : Fin (2 * m + 1), ∀ τ' ∈ pairTuples (2 * m) (P.erase p),
      ∀ q ∈ insert p (univ.image τ'),
        (univ.filter fun i : Fin (2 * m + 2) => mk ⟨p, j, τ'⟩ i = q).card = 2 := by
    intro p j τ' hτ' q hq
    have hτ'P : ∀ k, τ' k ∈ P.erase p := (mem_pairTuples.mp hτ').1
    have hτ'ne : ∀ k, τ' k ≠ p := fun k => (mem_erase.mp (hτ'P k)).1
    rcases mem_insert.mp hq with hqp | hq'
    · subst hqp
      have hfilt : (univ.filter fun i : Fin (2 * m + 2) => mk ⟨q, j, τ'⟩ i = q) =
          {0, (0 : Fin (2 * m + 2)).succAbove j} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        by_cases hi0 : i = 0
        · subst hi0; simp [mk]
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
          simp only [mk, Fin.insertNth_apply_succAbove]
          by_cases hij : i' = j
          · subst hij; simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
            rw [Fin.insertNth_apply_succAbove]
            simp only [hτ'ne k, false_iff, not_or]
            exact ⟨Fin.succAbove_ne 0 _, fun h => Fin.succAbove_ne j k (Fin.succAbove_right_injective h)⟩
      rw [hfilt, card_pair (Fin.succAbove_ne 0 j).symm]
    · have hqp : q ≠ p := by
        obtain ⟨k, _, rfl⟩ := mem_image.mp hq'; exact hτ'ne k
      have hbij : (univ.filter fun k : Fin (2 * m) => τ' k = q).card =
          (univ.filter fun i : Fin (2 * m + 2) => mk ⟨p, j, τ'⟩ i = q).card := by
        refine Finset.card_bij (fun k _ => (0 : Fin (2 * m + 2)).succAbove (j.succAbove k)) ?_ ?_ ?_
        · intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk ⊢
          simp [mk, hk]
        · intro k₁ _ k₂ _ heq
          exact Fin.succAbove_right_injective (Fin.succAbove_right_injective heq)
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have hi0 : i ≠ 0 := by intro h; subst h; simp [mk] at hi; exact hqp hi.symm
          obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
          simp only [mk, Fin.insertNth_apply_succAbove] at hi
          have hij : i' ≠ j := by intro h; subst h; simp at hi; exact hqp hi.symm
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Fin.insertNth_apply_succAbove] at hi
          exact ⟨k, by simp [hi], rfl⟩
      rw [← hbij]
      exact (mem_pairTuples.mp hτ').2 q hq'
  -- Now establish the exact sum bijection between `dom` and `pairTuples (2 * (m + 1)) P`
  have hRHS : (2 * (m : ℝ) + 1) * ∑ p ∈ P, w p * pairSum m (P.erase p) w =
      ∑ x ∈ dom, w x.1 * ∏ q ∈ univ.image x.2.2, w q := by
    have hsigma := Finset.sum_sigma' P
      (fun p => (univ : Finset (Fin (2 * m + 1))) ×ˢ pairTuples (2 * m) (P.erase p))
      (fun p y => w p * ∏ q ∈ univ.image y.2, w q)
    rw [← hsigma]
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_product]
    dsimp only
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    push_cast
    unfold pairSum
    ring
  rw [hRHS]
  unfold pairSum
  symm
  refine Finset.sum_bij (fun x _ => mk x) ?_ ?_ ?_ ?_
  · rintro ⟨p, j, τ'⟩ hx
    simp only [dom, mem_sigma, mem_product, mem_univ, true_and] at hx
    obtain ⟨hpP, hτ'⟩ := hx
    rw [mem_pairTuples]
    refine ⟨fun i => ?_, fun q hq => ?_⟩
    · by_cases hi0 : i = 0
      · subst hi0; simp [mk, hpP]
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
        simp only [mk, Fin.insertNth_apply_succAbove]
        by_cases hij : i' = j
        · subst hij; simp [hpP]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Fin.insertNth_apply_succAbove]
          exact mem_of_mem_erase ((mem_pairTuples.mp hτ').1 k)
    · have himg : univ.image (mk ⟨p, j, τ'⟩) = insert p (univ.image τ') := hmk_image p j τ'
      rw [himg] at hq
      exact hmk_card_eq p j τ' hτ' q hq
  · rintro ⟨p₁, j₁, τ₁⟩ hx₁ ⟨p₂, j₂, τ₂⟩ hx₂ heq
    simp only [dom, mem_sigma, mem_product, mem_univ, true_and] at hx₁ hx₂
    have hp_eq : p₁ = p₂ := by
      have h0 := congr_fun heq 0
      simpa [mk] using h0
    subst hp_eq
    have hj_eq : j₁ = j₂ := by
      have h1 := congr_fun heq ((0 : Fin (2 * m + 2)).succAbove j₁)
      simp only [mk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h1
      by_contra hne
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
      rw [← hk, Fin.insertNth_apply_succAbove] at h1
      have hmem := (mem_pairTuples.mp hx₂.2).1 k
      exact (mem_erase.mp hmem).1 h1.symm
    subst hj_eq
    have hτ_eq : τ₁ = τ₂ := by
      ext k
      have hk := congr_fun heq ((0 : Fin (2 * m + 2)).succAbove (j₁.succAbove k))
      simpa [mk] using hk
    subst hτ_eq; rfl
  · intro τ hτ
    obtain ⟨hτP, hτ2⟩ := mem_pairTuples.mp hτ
    let p : ℕ := τ 0
    have hp_img : p ∈ univ.image τ := mem_image_of_mem τ (mem_univ 0)
    have hcard_p : (univ.filter fun i : Fin (2 * (m + 1)) => τ i = p).card = 2 := hτ2 p hp_img
    have h0_mem : (0 : Fin (2 * (m + 1))) ∈ univ.filter fun i => τ i = p := by simp [p]
    have herase_card : ((univ.filter fun i : Fin (2 * (m + 1)) => τ i = p).erase 0).card = 1 := by
      rw [card_erase_of_mem h0_mem, hcard_p]
    obtain ⟨i₂, hi₂_eq⟩ := card_eq_one.mp herase_card
    have hi₂_mem : i₂ ∈ (univ.filter fun i : Fin (2 * (m + 1)) => τ i = p).erase 0 := by
      rw [hi₂_eq]; exact mem_singleton_self i₂
    have hi₂_ne0 : i₂ ≠ 0 := (mem_erase.mp hi₂_mem).1
    have hτi₂ : τ i₂ = p := (mem_filter.mp (mem_erase.mp hi₂_mem).2).2
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi₂_ne0
    let τ' : Fin (2 * m) → ℕ := fun k => τ ((0 : Fin (2 * m + 2)).succAbove (j.succAbove k))
    have hτ'_ne_p : ∀ k : Fin (2 * m), τ' k ≠ p := by
      intro k hk
      have hmem : (0 : Fin (2 * m + 2)).succAbove (j.succAbove k) ∈
          (univ.filter fun i : Fin (2 * (m + 1)) => τ i = p).erase 0 := by
        rw [mem_erase, mem_filter]
        exact ⟨Fin.succAbove_ne 0 _, mem_univ _, hk⟩
      rw [hi₂_eq, mem_singleton, ← hj] at hmem
      exact Fin.succAbove_ne j k (Fin.succAbove_right_injective hmem)
    have hτ'_in : τ' ∈ pairTuples (2 * m) (P.erase p) := by
      rw [mem_pairTuples]
      refine ⟨fun k => mem_erase.mpr ⟨hτ'_ne_p k, hτP _⟩, fun q hq => ?_⟩
      obtain ⟨k₀, _, rfl⟩ := mem_image.mp hq
      have hqp : τ' k₀ ≠ p := hτ'_ne_p k₀
      have hbij : (univ.filter fun k : Fin (2 * m) => τ' k = τ' k₀).card =
          (univ.filter fun i : Fin (2 * (m + 1)) => τ i = τ' k₀).card := by
        refine Finset.card_bij (fun k _ => (0 : Fin (2 * m + 2)).succAbove (j.succAbove k)) ?_ ?_ ?_
        · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact hk
        · intro k₁ _ k₂ _ heq
          exact Fin.succAbove_right_injective (Fin.succAbove_right_injective heq)
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have hi0 : i ≠ 0 := by intro h; subst h; exact hqp hi.symm
          obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
          have hij : i' ≠ j := by
            intro h; subst h; rw [hj] at hi; rw [hτi₂] at hi; exact hqp hi.symm
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          exact ⟨k, mem_filter.mpr ⟨mem_univ k, hi⟩, rfl⟩
      rw [hbij]
      exact hτ2 (τ' k₀) (mem_image_of_mem τ (mem_univ _))
    refine ⟨⟨p, j, τ'⟩, ?_, ?_⟩
    · simp only [dom, mem_sigma, mem_product, mem_univ, true_and]
      exact ⟨hτP 0, hτ'_in⟩
    · ext i
      by_cases hi0 : i = 0
      · subst hi0; simp [mk, p]
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
        simp only [mk, Fin.insertNth_apply_succAbove]
        by_cases hij : i' = j
        · subst hij; rw [Fin.insertNth_apply_same, hj, hτi₂]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Fin.insertNth_apply_succAbove]
  · rintro ⟨p, j, τ'⟩ hx
    simp only [dom, mem_sigma, mem_product, mem_univ, true_and] at hx
    have hnot : p ∉ univ.image τ' := by
      intro hmem
      obtain ⟨k, _, hk⟩ := mem_image.mp hmem
      exact (mem_erase.mp ((mem_pairTuples.mp hx.2).1 k)).1 hk
    rw [hmk_image p j τ', prod_insert hnot]

/-- Upper bound on the difference `pairSum (k + 1) P w - pairSum (k + 1) (P.erase p) w`. -/
lemma pairSum_sub_erase_le (k : ℕ) (P : Finset ℕ) (p : ℕ) (w : ℕ → ℝ)
    (hw : ∀ q ∈ P, 0 ≤ w q) (hp : p ∈ P) :
    pairSum (k + 1) P w - pairSum (k + 1) (P.erase p) w ≤
      (((2 * k + 2) * (2 * k + 1) : ℕ) : ℝ) * w p * pairSum k P w := by
  have hsub : pairTuples (2 * (k + 1)) (P.erase p) ⊆ pairTuples (2 * (k + 1)) P := by
    intro τ hτ
    rw [mem_pairTuples] at hτ ⊢
    exact ⟨fun i => mem_of_mem_erase (hτ.1 i), hτ.2⟩
  have hsdiff : pairTuples (2 * (k + 1)) P \ pairTuples (2 * (k + 1)) (P.erase p) =
      (pairTuples (2 * (k + 1)) P).filter fun τ => p ∈ univ.image τ := by
    ext τ
    rw [Finset.mem_sdiff, Finset.mem_filter, mem_pairTuples, mem_pairTuples]
    constructor
    · rintro ⟨⟨hP, h2⟩, hnot⟩
      refine ⟨⟨hP, h2⟩, ?_⟩
      by_contra hnop
      have hne : ∀ i : Fin (2 * (k + 1)), τ i ≠ p := fun i hi =>
        hnop (mem_image.mpr ⟨i, mem_univ i, hi⟩)
      exact hnot ⟨fun i => mem_erase.mpr ⟨hne i, hP i⟩, h2⟩
    · rintro ⟨⟨hP, h2⟩, hp_img⟩
      refine ⟨⟨hP, h2⟩, ?_⟩
      intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp hp_img
      exact (mem_erase.mp (h.1 i)).1 hi
  have hdiff_eq : pairSum (k + 1) P w - pairSum (k + 1) (P.erase p) w =
      ∑ τ ∈ (pairTuples (2 * (k + 1)) P).filter (fun τ => p ∈ univ.image τ),
        ∏ q ∈ univ.image τ, w q := by
    unfold pairSum
    rw [← Finset.sum_sdiff hsub, hsdiff, add_sub_cancel_right]
  rw [hdiff_eq]
  -- Surject from `Fin (2k+2) × Fin (2k+1) × pairTuples (2k) (P.erase p)` onto the filtered set
  let dom := ((univ : Finset (Fin (2 * k + 2))) ×ˢ (univ : Finset (Fin (2 * k + 1)))) ×ˢ
    pairTuples (2 * k) (P.erase p)
  let mk : ((Fin (2 * k + 2) × Fin (2 * k + 1)) × (Fin (2 * k) → ℕ)) → (Fin (2 * (k + 1)) → ℕ) :=
    fun x => x.1.1.insertNth p (x.1.2.insertNth p x.2)
  have hcover : (pairTuples (2 * (k + 1)) P).filter (fun τ => p ∈ univ.image τ) ⊆ dom.image mk := by
    intro τ hτ
    obtain ⟨hτ_pt, hp_img⟩ := mem_filter.mp hτ
    obtain ⟨hτP, hτ2⟩ := mem_pairTuples.mp hτ_pt
    have hcard_p : (univ.filter fun i : Fin (2 * (k + 1)) => τ i = p).card = 2 := hτ2 p hp_img
    obtain ⟨i₁, _, hi₁⟩ := mem_image.mp hp_img
    have hi₁_mem : i₁ ∈ univ.filter fun i : Fin (2 * (k + 1)) => τ i = p := by simp [hi₁]
    have herase_card : ((univ.filter fun i : Fin (2 * (k + 1)) => τ i = p).erase i₁).card = 1 := by
      rw [card_erase_of_mem hi₁_mem, hcard_p]
    obtain ⟨i₂, hi₂_eq⟩ := card_eq_one.mp herase_card
    have hi₂_mem : i₂ ∈ (univ.filter fun i : Fin (2 * (k + 1)) => τ i = p).erase i₁ := by
      rw [hi₂_eq]; exact mem_singleton_self i₂
    have hi₂_ne : i₂ ≠ i₁ := (mem_erase.mp hi₂_mem).1
    have hτi₂ : τ i₂ = p := (mem_filter.mp (mem_erase.mp hi₂_mem).2).2
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi₂_ne
    let τ' : Fin (2 * k) → ℕ := fun l => τ (i₁.succAbove (j.succAbove l))
    have hτ'_ne_p : ∀ l : Fin (2 * k), τ' l ≠ p := by
      intro l hl
      have hmem : i₁.succAbove (j.succAbove l) ∈
          (univ.filter fun i : Fin (2 * (k + 1)) => τ i = p).erase i₁ := by
        rw [mem_erase, mem_filter]
        exact ⟨Fin.succAbove_ne i₁ _, mem_univ _, hl⟩
      rw [hi₂_eq, mem_singleton, ← hj] at hmem
      exact Fin.succAbove_ne j l (Fin.succAbove_right_injective hmem)
    have hτ'_in : τ' ∈ pairTuples (2 * k) (P.erase p) := by
      rw [mem_pairTuples]
      refine ⟨fun l => mem_erase.mpr ⟨hτ'_ne_p l, hτP _⟩, fun q hq => ?_⟩
      obtain ⟨l₀, _, rfl⟩ := mem_image.mp hq
      have hqp : τ' l₀ ≠ p := hτ'_ne_p l₀
      have hbij : (univ.filter fun l : Fin (2 * k) => τ' l = τ' l₀).card =
          (univ.filter fun i : Fin (2 * (k + 1)) => τ i = τ' l₀).card := by
        refine Finset.card_bij (fun l _ => i₁.succAbove (j.succAbove l)) ?_ ?_ ?_
        · intro l hl; simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact hl
        · intro l₁ _ l₂ _ heq
          exact Fin.succAbove_right_injective (Fin.succAbove_right_injective heq)
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have hi1 : i ≠ i₁ := by intro h; subst h; rw [hi₁] at hi; exact hqp hi.symm
          obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi1
          have hij : i' ≠ j := by
            intro h; subst h; rw [hj, hτi₂] at hi; exact hqp hi.symm
          obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
          exact ⟨l, by simp [τ', hi], rfl⟩
      rw [hbij]
      exact hτ2 (τ' l₀) (mem_image_of_mem τ (mem_univ _))
    refine mem_image.mpr ⟨((i₁, j), τ'), ?_, ?_⟩
    · simp only [dom, mem_product, mem_univ, true_and]; exact hτ'_in
    · ext i
      by_cases hi : i = i₁
      · subst hi; simp [mk, hi₁]
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
        dsimp [mk]; rw [Fin.insertNth_apply_succAbove]
        by_cases hij : i' = j
        · subst hij; rw [Fin.insertNth_apply_same, hj, hτi₂]
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Fin.insertNth_apply_succAbove]
  have himg_mk : ∀ x ∈ dom, univ.image (mk x) = insert p (univ.image x.2) ∧ p ∉ univ.image x.2 := by
    rintro ⟨⟨i₁, j⟩, τ'⟩ hx
    simp only [dom, mem_product, mem_univ, true_and] at hx
    constructor
    · ext q
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i = i₁
        · subst hi; left; simp [mk]
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
          dsimp [mk]; rw [Fin.insertNth_apply_succAbove]
          by_cases hij : i' = j
          · subst hij; left; simp
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
            right; exact ⟨l, by simp⟩
      · rintro (rfl | ⟨l, rfl⟩)
        · exact ⟨i₁, by simp [mk]⟩
        · exact ⟨i₁.succAbove (j.succAbove l), by simp [mk]⟩
    · intro hmem
      obtain ⟨l, _, hl⟩ := mem_image.mp hmem
      exact (mem_erase.mp ((mem_pairTuples.mp hx).1 l)).1 hl
  have hnonneg_img : ∀ τ ∈ dom.image mk, 0 ≤ ∏ q ∈ univ.image τ, w q := by
    intro τ hτ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hτ
    obtain ⟨himg, _⟩ := himg_mk x hx
    rw [himg]
    refine Finset.prod_nonneg fun q hq => ?_
    rcases mem_insert.mp hq with hqp | hq'
    · rw [hqp]; exact hw p hp
    · obtain ⟨l, _, rfl⟩ := mem_image.mp hq'
      simp only [dom, mem_product, mem_univ, true_and] at hx
      exact hw _ (mem_of_mem_erase ((mem_pairTuples.mp hx).1 l))
  calc ∑ τ ∈ (pairTuples (2 * (k + 1)) P).filter (fun τ => p ∈ univ.image τ),
          ∏ q ∈ univ.image τ, w q
      ≤ ∑ τ ∈ dom.image mk, ∏ q ∈ univ.image τ, w q :=
        sum_le_sum_of_subset_of_nonneg hcover fun τ hτ _ => hnonneg_img τ hτ
    _ ≤ ∑ x ∈ dom, ∏ q ∈ univ.image (mk x), w q :=
        Finset.sum_image_le_of_nonneg fun τ hτ => hnonneg_img τ hτ
    _ = ∑ x ∈ dom, w p * ∏ q ∈ univ.image x.2, w q := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨himg, hnot⟩ := himg_mk x hx
        rw [himg, prod_insert hnot]
    _ = (((2 * k + 2) * (2 * k + 1) : ℕ) : ℝ) * w p * pairSum k (P.erase p) w := by
        dsimp [dom]
        rw [Finset.sum_product]
        dsimp only
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, ← mul_sum]
        unfold pairSum
        push_cast; ring
    _ ≤ (((2 * k + 2) * (2 * k + 1) : ℕ) : ℝ) * w p * pairSum k P w := by
        refine mul_le_mul_of_nonneg_left
          (pairSum_mono_subset k (erase_subset p P) w hw)
          (mul_nonneg (Nat.cast_nonneg _) (hw p hp))

lemma pairSum_zero (P : Finset ℕ) (w : ℕ → ℝ) : pairSum 0 P w = 1 := by
  have hpt0 : pairTuples 0 P = {Fin.elim0} := by
    ext τ
    simp only [mem_pairTuples, mem_singleton]
    exact ⟨fun _ => by ext i; exact Fin.elim0 i,
      fun h => h ▸ ⟨fun i => Fin.elim0 i, fun p hp => by simp at hp⟩⟩
  unfold pairSum; simp [hpt0]

/-- Upper and lower bounds comparing `pairSum m P w` with `gaussianMoment (2m) * (∑ w)^m`. -/
lemma pairSum_bounds (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset ℕ) (w : ℕ → ℝ), (∀ p ∈ P, 0 ≤ w p) →
      pairSum m P w ≤ gaussianMoment (2 * m) * (∑ p ∈ P, w p) ^ m ∧
      gaussianMoment (2 * m) * (∑ p ∈ P, w p) ^ m - pairSum m P w ≤
        C * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ (m - 1) := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun P w _ => ?_⟩
    simp [pairSum_zero, gaussianMoment]
  | succ k ih =>
    obtain ⟨Ck, hCk, hih⟩ := ih
    let C : ℝ := (2 * (k : ℝ) + 1) * Ck +
      (2 * (k : ℝ) + 1) * ((2 * k) * (2 * k - 1) : ℕ) * gaussianMoment (2 * (k - 1))
    have hC : 0 ≤ C := by
      dsimp [C]
      exact add_nonneg (mul_nonneg (by positivity) hCk)
        (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (gaussianMoment_nonneg _))
    refine ⟨C, hC, fun P w hw => ?_⟩
    have hS_nn : 0 ≤ ∑ p ∈ P, w p := sum_nonneg hw
    have hS2_nn : 0 ≤ ∑ p ∈ P, (w p) ^ 2 := sum_nonneg fun p _ => sq_nonneg _
    have hrec := pairSum_succ k P w
    have hupper : pairSum (k + 1) P w ≤ gaussianMoment (2 * (k + 1)) * (∑ p ∈ P, w p) ^ (k + 1) := by
      rw [hrec, gaussianMoment_even_succ, pow_succ']
      calc (2 * (k : ℝ) + 1) * ∑ p ∈ P, w p * pairSum k (P.erase p) w
          ≤ (2 * (k : ℝ) + 1) * ∑ p ∈ P, w p * pairSum k P w := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (pairSum_mono_subset k (erase_subset p P) w hw) (hw p hp)
        _ = (2 * (k : ℝ) + 1) * (∑ p ∈ P, w p) * pairSum k P w := by rw [← sum_mul]; ring
        _ ≤ (2 * (k : ℝ) + 1) * (∑ p ∈ P, w p) * (gaussianMoment (2 * k) * (∑ p ∈ P, w p) ^ k) :=
            mul_le_mul_of_nonneg_left (hih P w hw).1 (by positivity)
        _ = (2 * (k : ℝ) + 1) * gaussianMoment (2 * k) * ((∑ p ∈ P, w p) * (∑ p ∈ P, w p) ^ k) := by ring
    refine ⟨hupper, ?_⟩
    cases k with
    | zero =>
      have hps1 : pairSum 1 P w = ∑ p ∈ P, w p := by
        rw [pairSum_succ 0 P w]
        simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pairSum_zero, mul_one]
      rw [hps1]
      have hgm2 : gaussianMoment (2 * 1) = 1 := by simp [gaussianMoment]
      rw [hgm2, one_mul, pow_one, sub_self]
      positivity
    | succ j =>
      have hdecomp : gaussianMoment (2 * (j + 1 + 1)) * (∑ p ∈ P, w p) ^ (j + 1 + 1) -
            pairSum (j + 1 + 1) P w =
          (2 * ((j + 1 : ℕ) : ℝ) + 1) * (∑ p ∈ P, w p) *
            (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P, w p) ^ (j + 1) - pairSum (j + 1) P w) +
          (2 * ((j + 1 : ℕ) : ℝ) + 1) *
            ∑ p ∈ P, w p * (pairSum (j + 1) P w - pairSum (j + 1) (P.erase p) w) := by
        rw [hrec, gaussianMoment_even_succ, pow_succ']
        have hsum_sub : ∑ p ∈ P, w p * (pairSum (j + 1) P w - pairSum (j + 1) (P.erase p) w) =
            (∑ p ∈ P, w p) * pairSum (j + 1) P w -
            ∑ p ∈ P, w p * pairSum (j + 1) (P.erase p) w := by
          simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        rw [hsum_sub]; ring
      rw [hdecomp]
      have hterm1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * (∑ p ∈ P, w p) *
            (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P, w p) ^ (j + 1) - pairSum (j + 1) P w) ≤
          (2 * ((j + 1 : ℕ) : ℝ) + 1) * Ck * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ (j + 1) := by
        have h1 := (hih P w hw).2
        simp only [Nat.add_sub_cancel] at h1
        calc (2 * ((j + 1 : ℕ) : ℝ) + 1) * (∑ p ∈ P, w p) *
              (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P, w p) ^ (j + 1) - pairSum (j + 1) P w)
            ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * (∑ p ∈ P, w p) *
              (Ck * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ j) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * Ck * (∑ p ∈ P, (w p) ^ 2) *
              ((∑ p ∈ P, w p) * (1 + ∑ p ∈ P, w p) ^ j) := by ring
          _ ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * Ck * (∑ p ∈ P, (w p) ^ 2) *
              (1 + ∑ p ∈ P, w p) ^ (j + 1) := by
              rw [pow_succ']
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hps_j_upper : pairSum j P w ≤ gaussianMoment (2 * j) * (∑ p ∈ P, w p) ^ j := by
        clear hih hterm1 hdecomp hupper hrec C hC Ck hCk
        induction j with
        | zero => simp [pairSum_zero, gaussianMoment]
        | succ l ihl =>
          rw [pairSum_succ, gaussianMoment_even_succ, pow_succ']
          calc (2 * (l : ℝ) + 1) * ∑ p ∈ P, w p * pairSum l (P.erase p) w
              ≤ (2 * (l : ℝ) + 1) * ∑ p ∈ P, w p * pairSum l P w :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun p hp =>
                  mul_le_mul_of_nonneg_left (pairSum_mono_subset l (erase_subset p P) w hw) (hw p hp))
                  (by positivity)
            _ = (2 * (l : ℝ) + 1) * (∑ p ∈ P, w p) * pairSum l P w := by rw [← sum_mul]; ring
            _ ≤ (2 * (l : ℝ) + 1) * (∑ p ∈ P, w p) * (gaussianMoment (2 * l) * (∑ p ∈ P, w p) ^ l) :=
                mul_le_mul_of_nonneg_left ihl (by positivity)
            _ = (2 * (l : ℝ) + 1) * gaussianMoment (2 * l) * ((∑ p ∈ P, w p) * (∑ p ∈ P, w p) ^ l) := by ring
      have hterm2 : (2 * ((j + 1 : ℕ) : ℝ) + 1) *
            ∑ p ∈ P, w p * (pairSum (j + 1) P w - pairSum (j + 1) (P.erase p) w) ≤
          (2 * ((j + 1 : ℕ) : ℝ) + 1) * (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
            gaussianMoment (2 * j) * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ (j + 1) := by
        have hnat_eq : (2 * j + 2) * (2 * j + 1) = (2 * (j + 1)) * (2 * (j + 1) - 1) := by
          have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
          rw [this]; ring
        calc (2 * ((j + 1 : ℕ) : ℝ) + 1) *
              ∑ p ∈ P, w p * (pairSum (j + 1) P w - pairSum (j + 1) (P.erase p) w)
            ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) *
              ∑ p ∈ P, w p * ((((2 * j + 2) * (2 * j + 1) : ℕ) : ℝ) * w p * pairSum j P w) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left (pairSum_sub_erase_le j P p w hw hp) (hw p hp)
          _ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
              (∑ p ∈ P, (w p) ^ 2) * pairSum j P w := by
              rw [hnat_eq]
              have hrew : ∑ p ∈ P, w p * ((((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) * w p * pairSum j P w) =
                  (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) * pairSum j P w * ∑ p ∈ P, (w p) ^ 2 := by
                rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
              rw [hrew]; ring
          _ ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
              (∑ p ∈ P, (w p) ^ 2) * (gaussianMoment (2 * j) * (∑ p ∈ P, w p) ^ j) :=
              mul_le_mul_of_nonneg_left hps_j_upper (by positivity)
          _ ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
              gaussianMoment (2 * j) * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ (j + 1) := by
              have hpow : (∑ p ∈ P, w p) ^ j ≤ (1 + ∑ p ∈ P, w p) ^ (j + 1) :=
                le_trans (pow_le_pow_left₀ hS_nn (by linarith) j)
                  (pow_le_pow_right₀ (by linarith) (Nat.le_succ j))
              have hge0 : 0 ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) *
                  (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
                  gaussianMoment (2 * j) * (∑ p ∈ P, (w p) ^ 2) :=
                mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
                  (gaussianMoment_nonneg _)) hS2_nn
              nlinarith
      simp only [Nat.add_sub_cancel]
      dsimp [C]
      linarith

/-- Core Granville–Soundararajan method of moments for any bounded additive function
`f(n) = ∑_{p | n} c_p` with mean `O(1)` and variance `v₀ log(log X) + O(1)`. -/
lemma tendsto_moments_additive (c : ℕ → ℝ) (v₀ : ℝ) (hv₀ : 0 < v₀)
    (hc_bound : ∀ p : ℕ, |c p| ≤ 1)
    (hmean : ∃ Cμ : ℝ, 0 ≤ Cμ ∧ ∀ y : ℕ, 3 ≤ y →
      |∑ p ∈ (Icc 1 y).filter Nat.Prime, c p / (p : ℝ)| ≤ Cμ)
    (hvar : ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ y : ℕ, 3 ≤ y →
      |(∑ p ∈ (Icc 1 y).filter Nat.Prime, (c p) ^ 2 / (p : ℝ)) - v₀ * Real.log (Real.log y)| ≤ Cv) :
    ∀ r : ℕ, Tendsto (fun X : ℕ =>
      (∑ n ∈ Icc 1 X, ((∑ p ∈ n.primeFactors, c p) /
        Real.sqrt (v₀ * Real.log (Real.log X))) ^ r) / (X : ℝ))
      atTop (𝓝 (gaussianMoment r)) := by
  obtain ⟨Cμ, hCμ, hmean⟩ := hmean
  obtain ⟨Cv, hCv, hvar⟩ := hvar
  obtain ⟨Cm, hCm, hm2⟩ := mertens_second_all
  have hsq_sum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let Ssq : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ 2)
  have hSsq : 0 ≤ Ssq := tsum_nonneg fun n => by positivity
  -- Helper: log(log X) → ∞
  have hll_atTop : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hfloor_atTop : Tendsto (fun x : ℝ => Nat.floor x) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨(b : ℝ), fun x hx => Nat.le_floor hx⟩
  -- For any fixed truncation exponent K ≥ 1 and y(X) = ⌊X^(1/K)⌋, prove moments of order k < K / 2
  have htrunc_mom : ∀ (K k : ℕ), 2 * k + 1 ≤ K →
      let y : ℕ → ℕ := fun X => Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
      Tendsto (fun X : ℕ =>
        (∑ n ∈ Icc 1 X,
          ((∑ p ∈ (Icc 1 (y X)).filter Nat.Prime,
              c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) /
            Real.sqrt (v₀ * Real.log (Real.log X))) ^ k) / (X : ℝ))
        atTop (𝓝 (gaussianMoment k)) := by
    intro K k hKk
    dsimp only
    let y : ℕ → ℕ := fun X => Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    -- y(X) → ∞
    have hy_atTop : Tendsto y atTop atTop := by
      refine Tendsto.comp hfloor_atTop ?_
      exact (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    -- (3 * y(X))^k / X → 0
    have hsieve_zero : Tendsto (fun X : ℕ => ((3 * (y X : ℝ)) ^ k) / (X : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun X : ℕ => (3 : ℝ) ^ k * (X : ℝ) ^ (((k : ℝ) / (K : ℝ)) - 1))
        (Eventually.of_forall fun X => by positivity) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with X hX
        have hXpos : (0 : ℝ) < X := by positivity
        have hy_le : (y X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Nat.floor_le (by positivity)
        have hpow : (3 * (y X : ℝ)) ^ k / (X : ℝ) ≤
            (3 : ℝ) ^ k * (X : ℝ) ^ (((k : ℝ) / (K : ℝ)) - 1) := by
          rw [mul_pow, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (y X : ℝ) ^ k / (X : ℝ)
              ≤ ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ k / (X : ℝ) :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hy_le k) hXpos.le
            _ = (X : ℝ) ^ ((k : ℝ) / (K : ℝ)) / (X : ℝ) ^ (1 : ℝ) := by
                rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le, Real.rpow_one]
                ring_nf
            _ = (X : ℝ) ^ (((k : ℝ) / (K : ℝ)) - 1) := (Real.rpow_sub hXpos _ _).symm
        exact hpow
      · have hexp_neg : ((k : ℝ) / (K : ℝ)) - 1 < 0 := by
          rw [sub_neg, div_lt_one hK_pos]
          have : k < K := by omega
          exact_mod_cast this
        have h0 : Tendsto (fun X : ℕ => (X : ℝ) ^ (((k : ℝ) / (K : ℝ)) - 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(-(((k : ℝ) / (K : ℝ)) - 1)))) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by linarith : 0 < -(((k : ℝ) / (K : ℝ)) - 1))).comp
              tendsto_natCast_atTop_atTop
          exact h1.congr fun X => by congr 1; ring
        simpa using h0.const_mul ((3 : ℝ) ^ k)
    -- Step A: Compare empirical k-th moment of f_y - μ_y with exact independent moment I_k(P_y)
    let P : ℕ → Finset ℕ := fun X => (Icc 1 (y X)).filter Nat.Prime
    let Ind : ℕ → ℝ := fun X =>
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin k => P X),
        (∏ i : Fin k, c (τ i)) *
        (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card)
    have hdiff_sieve : ∀ X : ℕ, 1 ≤ X →
        |(∑ n ∈ Icc 1 X, (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) ^ k) / (X : ℝ) -
          Ind X| ≤ (3 * (y X : ℝ)) ^ k / (X : ℝ) := by
      intro X hX
      have hexp : ∀ n : ℕ,
          (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) ^ k =
            ∑ τ ∈ Fintype.piFinset (fun _ : Fin k => P X),
              (∏ i : Fin k, c (τ i)) *
              (∏ p ∈ univ.image τ,
                ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                  (univ.filter fun i : Fin k => τ i = p).card) := by
        intro n
        rw [Finset.sum_pow']
        refine sum_congr rfl fun τ _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_fiberwise_of_maps_to (g := τ) (t := univ.image τ)
          (fun i _ => mem_image_of_mem τ (mem_univ i))]
        refine prod_congr rfl fun p _ => ?_
        calc ∏ i ∈ univ.filter (fun i : Fin k => τ i = p),
              ((if τ i ∣ n then (1 : ℝ) else 0) - 1 / ((τ i : ℕ) : ℝ))
            = ∏ _i ∈ univ.filter (fun i : Fin k => τ i = p),
              ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) :=
              prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
          _ = ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                (univ.filter fun i : Fin k => τ i = p).card := by simp
      simp_rw [hexp]
      rw [sum_comm, sum_div]
      dsimp [Ind]
      rw [← sum_sub_distrib]
      calc |∑ τ ∈ Fintype.piFinset (fun _ : Fin k => P X),
              ((∑ n ∈ Icc 1 X, (∏ i : Fin k, c (τ i)) *
                (∏ p ∈ univ.image τ, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                  (univ.filter fun i : Fin k => τ i = p).card)) / (X : ℝ) -
               (∏ i : Fin k, c (τ i)) *
                (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card))|
          ≤ ∑ τ ∈ Fintype.piFinset (fun _ : Fin k => P X),
              |(∏ i : Fin k, c (τ i)) *
                ((∑ n ∈ Icc 1 X, ∏ p ∈ univ.image τ,
                    ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                      (univ.filter fun i : Fin k => τ i = p).card) / (X : ℝ) -
                  ∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card)| := by
            refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun τ _ => ?_)
            rw [← mul_sum, mul_div_assoc, ← mul_sub]
        _ ≤ ∑ _τ ∈ Fintype.piFinset (fun _ : Fin k => P X), (3 : ℝ) ^ k / (X : ℝ) := by
            refine sum_le_sum fun τ hτ => ?_
            have hτP : ∀ i, τ i ∈ P X := Fintype.mem_piFinset.mp hτ
            have hSpr : ∀ p ∈ univ.image τ, p.Prime := by
              intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact (mem_filter.mp (hτP i)).2
            have hcprod : |∏ i : Fin k, c (τ i)| ≤ 1 := by
              rw [Finset.abs_prod]
              exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hc_bound (τ i))
            have hcard : (univ.image τ).card ≤ k :=
              le_trans Finset.card_image_le (by simp)
            rw [abs_mul]
            calc |∏ i : Fin k, c (τ i)| *
                  |(∑ n ∈ Icc 1 X, ∏ p ∈ univ.image τ,
                      ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                        (univ.filter fun i : Fin k => τ i = p).card) / (X : ℝ) -
                    ∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card|
                ≤ 1 * ((3 : ℝ) ^ (univ.image τ).card / (X : ℝ)) :=
                  mul_le_mul hcprod (avg_prod_centered_indicators (univ.image τ) hSpr _ X hX)
                    (abs_nonneg _) zero_le_one
              _ ≤ (3 : ℝ) ^ k / (X : ℝ) := by
                  rw [one_mul]
                  exact div_le_div_of_nonneg_right
                    (pow_le_pow_right₀ (by norm_num) hcard) (Nat.cast_nonneg X)
        _ = ((P X).card : ℝ) ^ k * ((3 : ℝ) ^ k / (X : ℝ)) := by
            simp [Fintype.card_piFinset]
        _ ≤ (y X : ℝ) ^ k * ((3 : ℝ) ^ k / (X : ℝ)) := by
            have hPc : (P X).card ≤ y X := by
              have := card_le_card (filter_subset Nat.Prime (Icc 1 (y X)))
              rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hPc) k) (by positivity)
        _ = (3 * (y X : ℝ)) ^ k / (X : ℝ) := by rw [mul_pow]; ring
    -- Step B: Compare log(log y X) with log(log X)
    have hll_ratio : Tendsto (fun X : ℕ => Real.log (Real.log (y X : ℝ)) / Real.log (Real.log (X : ℝ)))
        atTop (𝓝 1) := by
      have hdiff_bound : ∀ᶠ X : ℕ in atTop,
          |Real.log (Real.log (y X : ℝ)) - Real.log (Real.log (X : ℝ))| ≤ Real.log (2 * (K : ℝ)) := by
        have hev1 : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
          ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually
            (eventually_ge_atTop 2)
        have hev2 : ∀ᶠ X : ℕ in atTop, 2 * (K : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) :=
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
            (eventually_ge_atTop (2 * (K : ℝ) * Real.log 2))
        filter_upwards [hev1, hev2, hy_atTop.eventually (eventually_ge_atTop 3),
          eventually_ge_atTop 3] with X h1 h2 hy3 hX3
        have hXpos : (0 : ℝ) < X := by positivity
        have hy_pos : (0 : ℝ) < y X := by positivity
        have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
        have hlogy_pos : 0 < Real.log (y X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y X))
        have hy_le_X : (y X : ℝ) ≤ (X : ℝ) := by
          calc (y X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Nat.floor_le (by positivity)
            _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
                (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K)) hK_pos.le)
            _ = (X : ℝ) := Real.rpow_one _
        have hle : Real.log (Real.log (y X : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
          Real.log_le_log hlogy_pos (Real.log_le_log hy_pos hy_le_X)
        have hy_ge : (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / 2 ≤ (y X : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
          linarith
        have hlogy_ge : Real.log (X : ℝ) / (2 * (K : ℝ)) ≤ Real.log (y X : ℝ) := by
          have hlog_step := Real.log_le_log (by positivity) hy_ge
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos] at hlog_step
          have hmul : Real.log (X : ℝ) / (2 * (K : ℝ)) ≥ Real.log 2 := by
            rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
          have hdiv_eq : Real.log (X : ℝ) * (1 / (K : ℝ)) = 2 * (Real.log (X : ℝ) / (2 * (K : ℝ))) := by
            field_simp
          linarith
        have hge : Real.log (Real.log (X : ℝ)) - Real.log (2 * (K : ℝ)) ≤ Real.log (Real.log (y X : ℝ)) := by
          rw [← Real.log_div hlogX_pos.ne' (by positivity)]
          exact Real.log_le_log (by positivity) hlogy_ge
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; linarith
      have hdiv0 : Tendsto (fun X : ℕ =>
          (Real.log (Real.log (y X : ℝ)) - Real.log (Real.log (X : ℝ))) / Real.log (Real.log (X : ℝ)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (g := fun X : ℕ => Real.log (2 * (K : ℝ)) / Real.log (Real.log (X : ℝ)))
          (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
        · filter_upwards [hdiff_bound, hll_atTop.eventually (eventually_gt_atTop 0)] with X hd hpos
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
          exact div_le_div_of_nonneg_right hd hpos.le
        · exact tendsto_const_nhds.div_atTop hll_atTop
      have h1 := hdiv0.const_add 1
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
      field_simp [hpos.ne']; ring
    -- Step C: Show Ind X / (v₀ * log(log X))^(k/2) → gaussianMoment k!
    have hInd_lim : Tendsto (fun X : ℕ =>
        Ind X / (Real.sqrt (v₀ * Real.log (Real.log X))) ^ k)
        atTop (𝓝 (gaussianMoment k)) := by
      have hsurv : ∀ X : ℕ, Ind X =
          ∑ τ ∈ survTuples k (P X),
            (∏ i : Fin k, c (τ i)) *
            (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card) := by
        intro X
        dsimp [Ind]
        symm
        refine Finset.sum_subset (fun τ hτ => Fintype.mem_piFinset.mpr (mem_survTuples.mp hτ).1) ?_
        intro τ hτ hnot
        rw [mem_survTuples] at hnot
        push Not at hnot
        obtain ⟨p, hp_img, hlt2⟩ := hnot (Fintype.mem_piFinset.mp hτ)
        obtain ⟨i₀, _, rfl⟩ := mem_image.mp hp_img
        have hge1 : 1 ≤ (univ.filter fun i : Fin k => τ i = τ i₀).card :=
          Finset.card_pos.mpr ⟨i₀, by simp⟩
        have heq1 : (univ.filter fun i : Fin k => τ i = τ i₀).card = 1 := by omega
        have hprod0 : ∏ q ∈ univ.image τ,
            bernoulliMoment q (univ.filter fun i : Fin k => τ i = q).card = 0 :=
          prod_eq_zero hp_img (by rw [heq1, bernoulliMoment_one])
        rw [hprod0, mul_zero]
      -- Auxiliary bound on ∑_{p ∈ P X} (2 / p)
      have hsum2p : ∀ᶠ X : ℕ in atTop,
          ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (X : ℝ)) + 2 * Cm := by
        filter_upwards [hy_atTop.eventually (eventually_ge_atTop 3), eventually_ge_atTop 3] with X hy3 hX3
        have h1 := hm2 (y X) hy3
        have hy_le : (y X : ℝ) ≤ X := by
          calc (y X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Nat.floor_le (by positivity)
            _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
                (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K)) hK_pos.le)
            _ = (X : ℝ) := Real.rpow_one _
        have hll_le : Real.log (Real.log (y X : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
          Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < y X)))
            (Real.log_le_log (by positivity) hy_le)
        have h2eq : ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) = 2 * ∑ p ∈ P X, (1 : ℝ) / (p : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
        rw [h2eq]
        rw [abs_le] at h1
        linarith
      -- Split by parity of k
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- Even case: k = m + m = 2 * m
        have hk2m : k = 2 * m := by omega
        subst hk2m
        let w : ℕ → ℝ := fun p => (c p) ^ 2 * bernoulliMoment p 2
        have hw_nn : ∀ X : ℕ, ∀ p ∈ P X, 0 ≤ w p := fun X p hp =>
          mul_nonneg (sq_nonneg _) (bernoulliMoment_two_nonneg p (mem_filter.mp hp).2.one_le)
        -- Split surviving tuples into pairTuples (card = m) and smaller image (card ≤ m - 1)
        have hsplit_even : ∀ X : ℕ,
            |Ind X - pairSum m (P X) w| ≤
              ∑ τ ∈ (Fintype.piFinset (fun _ : Fin (2 * m) => P X)).filter
                (fun τ => (univ.image τ).card ≤ m - 1),
                ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
          intro X
          rw [hsurv X]
          have hpt_sub : pairTuples (2 * m) (P X) ⊆ survTuples (2 * m) (P X) := by
            intro τ hτ
            obtain ⟨hP, h2⟩ := mem_pairTuples.mp hτ
            exact mem_survTuples.mpr ⟨hP, fun p hp => (h2 p hp).ge⟩
          have hpair_eq : ∀ τ ∈ pairTuples (2 * m) (P X),
              (∏ i : Fin (2 * m), c (τ i)) *
              (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card) =
              ∏ p ∈ univ.image τ, w p := by
            intro τ hτ
            have h2 := (mem_pairTuples.mp hτ).2
            have hc_eq : ∏ i : Fin (2 * m), c (τ i) = ∏ p ∈ univ.image τ, (c p) ^ 2 := by
              rw [← Finset.prod_fiberwise_of_maps_to (g := τ) (t := univ.image τ)
                (fun i _ => mem_image_of_mem τ (mem_univ i))]
              refine prod_congr rfl fun p hp => ?_
              calc ∏ i ∈ univ.filter (fun i : Fin (2 * m) => τ i = p), c (τ i)
                  = ∏ _i ∈ univ.filter (fun i : Fin (2 * m) => τ i = p), c p :=
                    prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
                _ = (c p) ^ (univ.filter fun i : Fin (2 * m) => τ i = p).card := by simp
                _ = (c p) ^ 2 := by rw [h2 p hp]
            rw [hc_eq, ← Finset.prod_mul_distrib]
            refine prod_congr rfl fun p hp => by dsimp [w]; rw [h2 p hp]
          have hps_eq : pairSum m (P X) w =
              ∑ τ ∈ pairTuples (2 * m) (P X),
                (∏ i : Fin (2 * m), c (τ i)) *
                (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card) :=
            sum_congr rfl fun τ hτ => (hpair_eq τ hτ).symm
          rw [hps_eq, ← Finset.sum_sdiff hpt_sub, add_sub_cancel_right]
          have hsdiff_sub : survTuples (2 * m) (P X) \ pairTuples (2 * m) (P X) ⊆
              (Fintype.piFinset (fun _ : Fin (2 * m) => P X)).filter
                (fun τ => (univ.image τ).card ≤ m - 1) := by
            intro τ hτ
            obtain ⟨hS, hnot⟩ := mem_sdiff.mp hτ
            obtain ⟨hpi, hge2⟩ := mem_survTuples.mp hS
            refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hpi, ?_⟩
            have hsum_card : ∑ p ∈ univ.image τ,
                (univ.filter fun i : Fin (2 * m) => τ i = p).card = 2 * m := by
              have h := Finset.card_eq_sum_card_fiberwise (f := τ) (s := univ) (t := univ.image τ)
                (fun i _ => mem_image_of_mem τ (mem_univ i))
              simpa using h.symm
            have hstrict : ∃ p₀ ∈ univ.image τ,
                3 ≤ (univ.filter fun i : Fin (2 * m) => τ i = p₀).card := by
              by_contra hall
              push Not at hall
              exact hnot (mem_pairTuples.mpr ⟨hpi,
                fun p hp => by have := hge2 p hp; have := hall p hp; omega⟩)
            obtain ⟨p₀, hp₀, hp₀3⟩ := hstrict
            have hlb : 2 * (univ.image τ).card + 1 ≤ 2 * m := by
              have h1 : 2 * (univ.image τ).card + 1 =
                  ∑ p ∈ univ.image τ, (if p = p₀ then 3 else 2) := by
                rw [← add_sum_erase _ _ hp₀, if_pos rfl]
                have hrest : ∑ p ∈ (univ.image τ).erase p₀, (if p = p₀ then 3 else 2) =
                    2 * ((univ.image τ).card - 1) := by
                  rw [sum_congr rfl fun p hp => if_neg (mem_erase.mp hp).1, sum_const,
                    card_erase_of_mem hp₀, smul_eq_mul]; ring
                rw [hrest]
                have hpos : 1 ≤ (univ.image τ).card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
                omega
              calc 2 * (univ.image τ).card + 1
                  = ∑ p ∈ univ.image τ, (if p = p₀ then 3 else 2) := h1
                _ ≤ ∑ p ∈ univ.image τ, (univ.filter fun i : Fin (2 * m) => τ i = p).card := by
                    refine sum_le_sum fun p hp => ?_
                    split_ifs with heq
                    · subst heq; exact hp₀3
                    · exact hge2 p hp
                _ = 2 * m := hsum_card
            omega
          calc |∑ τ ∈ survTuples (2 * m) (P X) \ pairTuples (2 * m) (P X),
                  (∏ i : Fin (2 * m), c (τ i)) *
                  (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card)|
              ≤ ∑ τ ∈ survTuples (2 * m) (P X) \ pairTuples (2 * m) (P X),
                  |(∏ i : Fin (2 * m), c (τ i)) *
                   (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card)| :=
                abs_sum_le_sum_abs _ _
            _ ≤ ∑ τ ∈ survTuples (2 * m) (P X) \ pairTuples (2 * m) (P X), ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
                refine sum_le_sum fun τ hτ => ?_
                have hS := (mem_sdiff.mp hτ).1
                obtain ⟨hpi, hge2⟩ := mem_survTuples.mp hS
                rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
                have hc1 : ∏ i : Fin (2 * m), |c (τ i)| ≤ 1 :=
                  Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hc_bound (τ i))
                have hbm : ∏ p ∈ univ.image τ,
                      |bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card| ≤
                    ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
                  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
                  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
                  have hpr : (τ i).Prime := (mem_filter.mp (hpi i)).2
                  exact abs_bernoulliMoment_le (τ i) _ hpr.two_le (by have := hge2 (τ i) hp; omega)
                calc (∏ i : Fin (2 * m), |c (τ i)|) *
                      (∏ p ∈ univ.image τ, |bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card|)
                    ≤ 1 * ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) :=
                      mul_le_mul hc1 hbm (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
                  _ = ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := one_mul _
            _ ≤ ∑ τ ∈ (Fintype.piFinset (fun _ : Fin (2 * m) => P X)).filter
                  (fun τ => (univ.image τ).card ≤ m - 1),
                  ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) :=
                sum_le_sum_of_subset_of_nonneg hsdiff_sub fun τ _ _ =>
                  Finset.prod_nonneg fun p _ => by positivity
        -- Show ∑_{p ∈ P X} w p / (v₀ * log(log X)) → 1
        have hw_ratio : Tendsto (fun X : ℕ => (∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X)))
            atTop (𝓝 1) := by
          have hw_diff : ∀ᶠ X : ℕ in atTop,
              |(∑ p ∈ P X, w p) - v₀ * Real.log (Real.log (y X : ℝ))| ≤ Cv + Ssq := by
            filter_upwards [hy_atTop.eventually (eventually_ge_atTop 3)] with X hy3
            have h1 := hvar (y X) hy3
            have hdiff : (∑ p ∈ P X, (c p) ^ 2 / (p : ℝ)) - ∑ p ∈ P X, w p =
                ∑ p ∈ P X, (c p) ^ 2 / ((p : ℝ) ^ 2) := by
              rw [← sum_sub_distrib]
              refine sum_congr rfl fun p _ => by dsimp [w]; rw [bernoulliMoment_two]; ring
            have h2 : |∑ p ∈ P X, (c p) ^ 2 / ((p : ℝ) ^ 2)| ≤ Ssq := by
              rw [abs_of_nonneg (sum_nonneg fun p _ => by positivity)]
              calc ∑ p ∈ P X, (c p) ^ 2 / ((p : ℝ) ^ 2)
                  ≤ ∑ p ∈ P X, (1 : ℝ) / ((p : ℝ) ^ 2) := by
                    refine sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                    rw [← sq_abs (c p)]; nlinarith [hc_bound p, abs_nonneg (c p)]
                _ ≤ Ssq := hsq_sum.sum_le_tsum (P X) fun n _ => by positivity
            have hrew : (∑ p ∈ P X, w p) - v₀ * Real.log (Real.log (y X : ℝ)) =
                ((∑ p ∈ P X, (c p) ^ 2 / (p : ℝ)) - v₀ * Real.log (Real.log (y X : ℝ))) -
                (∑ p ∈ P X, (c p) ^ 2 / ((p : ℝ) ^ 2)) := by linarith [hdiff]
            rw [hrew]
            exact le_trans (abs_sub _ _) (add_le_add h1 h2)
          have herr0 : Tendsto (fun X : ℕ =>
              ((∑ p ∈ P X, w p) - v₀ * Real.log (Real.log (y X : ℝ))) /
                (v₀ * Real.log (Real.log X))) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero' (g := fun X : ℕ => (Cv + Ssq) / (v₀ * Real.log (Real.log X)))
              (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
            · filter_upwards [hw_diff, hll_atTop.eventually (eventually_gt_atTop 0)] with X hd hpos
              rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hv₀ hpos)]
              exact div_le_div_of_nonneg_right hd (mul_pos hv₀ hpos).le
            · exact tendsto_const_nhds.div_atTop (hll_atTop.const_mul_atTop hv₀)
          have hsum := herr0.add hll_ratio
          rw [zero_add] at hsum
          refine hsum.congr' ?_
          filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
          field_simp [hv₀.ne', hpos.ne']; ring
        -- Now handle m = 0 vs m ≥ 1!
        cases m with
        | zero =>
          -- k = 0: Ind X = 1, denom = 1, gaussianMoment 0 = 1
          have heq1 : ∀ X : ℕ, Ind X / (Real.sqrt (v₀ * Real.log (Real.log X))) ^ (2 * 0) = 1 := by
            intro X
            simp only [mul_zero, pow_zero, div_one, Ind]
            have hpi0 : Fintype.piFinset (fun _ : Fin 0 => P X) = {Fin.elim0} := by
              ext τ
              simp only [Fintype.mem_piFinset, mem_singleton]
              exact ⟨fun _ => by ext i; exact Fin.elim0 i, fun h => h ▸ fun i => Fin.elim0 i⟩
            rw [hpi0, sum_singleton]
            simp
          simp_rw [heq1]
          exact tendsto_const_nhds
        | succ j =>
          -- k = 2 * (j + 1) ≥ 2:
          -- (1) pairSum (j+1) (P X) w / (v₀ log log X)^(j+1) → gaussianMoment (2*(j+1))
          obtain ⟨Cpair, hCpair, hpb⟩ := pairSum_bounds (j + 1)
          have hpair_lim : Tendsto (fun X : ℕ =>
              pairSum (j + 1) (P X) w / (v₀ * Real.log (Real.log X)) ^ (j + 1))
              atTop (𝓝 (gaussianMoment (2 * (j + 1)))) := by
            have hmain_lim : Tendsto (fun X : ℕ =>
                gaussianMoment (2 * (j + 1)) * ((∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X))) ^ (j + 1))
                atTop (𝓝 (gaussianMoment (2 * (j + 1)))) := by
              simpa using (hw_ratio.pow (j + 1)).const_mul (gaussianMoment (2 * (j + 1)))
            have hgap_zero : Tendsto (fun X : ℕ =>
                (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P X, w p) ^ (j + 1) - pairSum (j + 1) (P X) w) /
                  (v₀ * Real.log (Real.log X)) ^ (j + 1)) atTop (𝓝 0) := by
              have hw2_le : ∀ X : ℕ, ∑ p ∈ P X, (w p) ^ 2 ≤ Ssq := by
                intro X
                calc ∑ p ∈ P X, (w p) ^ 2
                    ≤ ∑ p ∈ P X, (1 : ℝ) / ((p : ℝ) ^ 2) := by
                      refine sum_le_sum fun p hp => ?_
                      have hpr : p.Prime := (mem_filter.mp hp).2
                      have hw_le : w p ≤ 1 / (p : ℝ) := by
                        dsimp [w]
                        have hbm_le : bernoulliMoment p 2 ≤ 1 / (p : ℝ) := by
                          rw [bernoulliMoment_two]; linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) by positivity]
                        have hc_le : (c p) ^ 2 ≤ 1 := by
                          rw [← sq_abs]; nlinarith [hc_bound p, abs_nonneg (c p)]
                        exact le_trans (mul_le_mul_of_nonneg_right hc_le (bernoulliMoment_two_nonneg p hpr.one_le))
                          (by rwa [one_mul])
                      have := sq_le_sq' (by linarith [hw_nn X p hp, hw_le]) hw_le
                      simpa [one_div, inv_pow] using this
                  _ ≤ Ssq := hsq_sum.sum_le_tsum (P X) fun n _ => by positivity
              have hbound_lim : Tendsto (fun X : ℕ =>
                  (Cpair * Ssq) * ((1 + ∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X))) ^ j /
                    (v₀ * Real.log (Real.log X))) atTop (𝓝 0) := by
                have hbase : Tendsto (fun X : ℕ => (1 + ∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X)))
                    atTop (𝓝 1) := by
                  have h0 : Tendsto (fun X : ℕ => (1 : ℝ) / (v₀ * Real.log (Real.log X))) atTop (𝓝 0) :=
                    tendsto_const_nhds.div_atTop (hll_atTop.const_mul_atTop hv₀)
                  simpa [add_div] using h0.add hw_ratio
                have hnum : Tendsto (fun X : ℕ =>
                    (Cpair * Ssq) * ((1 + ∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X))) ^ j)
                    atTop (𝓝 (Cpair * Ssq)) := by
                  simpa using (hbase.pow j).const_mul (Cpair * Ssq)
                exact hnum.div_atTop (hll_atTop.const_mul_atTop hv₀)
              refine squeeze_zero' ?_ ?_ hbound_lim
              · filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
                exact div_nonneg (sub_nonneg.mpr (hpb (P X) w (hw_nn X)).1) (by positivity)
              · filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
                have hvL : 0 < v₀ * Real.log (Real.log X) := mul_pos hv₀ hpos
                have h1 := (hpb (P X) w (hw_nn X)).2
                simp only [Nat.add_sub_cancel] at h1
                have h2 : gaussianMoment (2 * (j + 1)) * (∑ p ∈ P X, w p) ^ (j + 1) -
                      pairSum (j + 1) (P X) w ≤
                    Cpair * Ssq * (1 + ∑ p ∈ P X, w p) ^ j := by
                  have hnn : 0 ≤ (1 + ∑ p ∈ P X, w p) ^ j :=
                    pow_nonneg (by linarith [sum_nonneg (hw_nn X)]) j
                  calc _ ≤ Cpair * (∑ p ∈ P X, (w p) ^ 2) * (1 + ∑ p ∈ P X, w p) ^ j := h1
                    _ ≤ Cpair * Ssq * (1 + ∑ p ∈ P X, w p) ^ j :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw2_le X) hCpair) hnn
                calc (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P X, w p) ^ (j + 1) -
                        pairSum (j + 1) (P X) w) / (v₀ * Real.log (Real.log X)) ^ (j + 1)
                    ≤ (Cpair * Ssq * (1 + ∑ p ∈ P X, w p) ^ j) /
                        (v₀ * Real.log (Real.log X)) ^ (j + 1) :=
                      div_le_div_of_nonneg_right h2 (by positivity)
                  _ = (Cpair * Ssq) * ((1 + ∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X))) ^ j /
                        (v₀ * Real.log (Real.log X)) := by
                      rw [pow_succ, div_pow]; field_simp
            have hsub := hmain_lim.sub hgap_zero
            rw [sub_zero] at hsub
            refine hsub.congr' ?_
            filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
            rw [div_pow, ← mul_div_assoc, ← sub_div, sub_sub_cancel]
          -- (2) Non-pair error |Ind X - pairSum (j+1) (P X) w| / (v₀ log log X)^(j+1) → 0
          have hrem_zero : Tendsto (fun X : ℕ =>
              (Ind X - pairSum (j + 1) (P X) w) / (v₀ * Real.log (Real.log X)) ^ (j + 1))
              atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            let Csmall : ℝ := ((j + 1 : ℕ) : ℝ) * ((j : ℝ) ^ (2 * (j + 1)))
            have hlim_b : Tendsto (fun X : ℕ =>
                Csmall * ((1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X))) ^ j /
                  (v₀ * Real.log (Real.log X))) atTop (𝓝 0) := by
              have hbase : Tendsto (fun X : ℕ =>
                  (1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X)))
                  atTop (𝓝 (2 / v₀)) := by
                have h0 : Tendsto (fun X : ℕ => (1 + 2 * Cm) / (v₀ * Real.log (Real.log X)))
                    atTop (𝓝 0) := tendsto_const_nhds.div_atTop (hll_atTop.const_mul_atTop hv₀)
                have h1 := h0.add (tendsto_const_nhds (x := 2 / v₀))
                rw [zero_add] at h1
                refine h1.congr' ?_
                filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
                field_simp [hv₀.ne', hpos.ne']; ring
              exact ((hbase.pow j).const_mul Csmall).div_atTop (hll_atTop.const_mul_atTop hv₀)
            refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_b
            filter_upwards [hsum2p, hll_atTop.eventually (eventually_gt_atTop 0)] with X hs2 hpos
            have hvL : 0 < v₀ * Real.log (Real.log X) := mul_pos hv₀ hpos
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hvL _)]
            have h1 := hsplit_even X
            simp only [Nat.add_sub_cancel] at h1
            have h2 := sum_tuples_small_image_le (P X) (fun p => (2 : ℝ) / (p : ℝ))
              (fun _ _ => by positivity) (2 * (j + 1)) j
            have h3 : 1 + ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) ≤ 1 + 2 * Real.log (Real.log X) + 2 * Cm := by
              linarith
            have hPnn : (0 : ℝ) ≤ ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) :=
              sum_nonneg fun _ _ => by positivity
            have h4 : |Ind X - pairSum (j + 1) (P X) w| ≤
                Csmall * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ j := by
              calc |Ind X - pairSum (j + 1) (P X) w|
                  ≤ Csmall * (1 + ∑ p ∈ P X, (2 : ℝ) / (p : ℝ)) ^ j := le_trans h1 h2
                _ ≤ Csmall * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ j :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by linarith) h3 j) (by positivity)
            calc |Ind X - pairSum (j + 1) (P X) w| / (v₀ * Real.log (Real.log X)) ^ (j + 1)
                ≤ (Csmall * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ j) /
                    (v₀ * Real.log (Real.log X)) ^ (j + 1) :=
                  div_le_div_of_nonneg_right h4 (by positivity)
              _ = Csmall * ((1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X))) ^ j /
                    (v₀ * Real.log (Real.log X)) := by
                  rw [pow_succ, div_pow]; field_simp
          have htot := hpair_lim.add hrem_zero
          rw [add_zero] at htot
          refine htot.congr' ?_
          filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
          have hsq : (Real.sqrt (v₀ * Real.log (Real.log X))) ^ (2 * (j + 1)) =
              (v₀ * Real.log (Real.log X)) ^ (j + 1) := by
            rw [pow_mul, Real.sq_sqrt (mul_pos hv₀ hpos).le]
          rw [hsq]; ring
      · -- Odd case: k = 2 * m + 1; every surviving tuple has |image τ| ≤ m, so Ind X / σ^(2m+1) → 0
        subst hm
        rw [gaussianMoment_odd m]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        let Codd : ℝ := ((m + 1 : ℕ) : ℝ) * ((m : ℝ) ^ (2 * m + 1))
        have hlim_b : Tendsto (fun X : ℕ =>
            Codd * ((1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X))) ^ m /
              Real.sqrt (v₀ * Real.log (Real.log X))) atTop (𝓝 0) := by
          have hbase : Tendsto (fun X : ℕ =>
              (1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X)))
              atTop (𝓝 (2 / v₀)) := by
            have h0 : Tendsto (fun X : ℕ => (1 + 2 * Cm) / (v₀ * Real.log (Real.log X)))
                atTop (𝓝 0) := tendsto_const_nhds.div_atTop (hll_atTop.const_mul_atTop hv₀)
            have h1 := h0.add (tendsto_const_nhds (x := 2 / v₀))
            rw [zero_add] at h1
            refine h1.congr' ?_
            filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
            field_simp [hv₀.ne', hpos.ne']; ring
          have hsqrt : Tendsto (fun X : ℕ => Real.sqrt (v₀ * Real.log (Real.log X))) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp (hll_atTop.const_mul_atTop hv₀)
          exact ((hbase.pow m).const_mul Codd).div_atTop hsqrt
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_b
        filter_upwards [hsum2p, hll_atTop.eventually (eventually_gt_atTop 0)] with X hs2 hpos
        have hvL : 0 < v₀ * Real.log (Real.log X) := mul_pos hv₀ hpos
        have hsq_pos : 0 < Real.sqrt (v₀ * Real.log (Real.log X)) := Real.sqrt_pos.mpr hvL
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hsq_pos _)]
        have hInd_le : |Ind X| ≤
            ∑ τ ∈ (Fintype.piFinset (fun _ : Fin (2 * m + 1) => P X)).filter
              (fun τ => (univ.image τ).card ≤ m),
              ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
          rw [hsurv X]
          have hsub : survTuples (2 * m + 1) (P X) ⊆ (Fintype.piFinset (fun _ : Fin (2 * m + 1) => P X)).filter
              (fun τ => (univ.image τ).card ≤ m) := by
            intro τ hτ
            obtain ⟨hpi, hge2⟩ := mem_survTuples.mp hτ
            refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hpi, ?_⟩
            have hsum_card : ∑ p ∈ univ.image τ,
                (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card = 2 * m + 1 := by
              have h := Finset.card_eq_sum_card_fiberwise (f := τ) (s := univ) (t := univ.image τ)
                (fun i _ => mem_image_of_mem τ (mem_univ i))
              simpa using h.symm
            have hlb : 2 * (univ.image τ).card ≤ 2 * m + 1 := by
              calc 2 * (univ.image τ).card = ∑ _p ∈ univ.image τ, 2 := by simp [mul_comm]
                _ ≤ ∑ p ∈ univ.image τ, (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card :=
                    sum_le_sum fun p hp => hge2 p hp
                _ = 2 * m + 1 := hsum_card
            omega
          calc |∑ τ ∈ survTuples (2 * m + 1) (P X), (∏ i : Fin (2 * m + 1), c (τ i)) *
                  (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card)|
              ≤ ∑ τ ∈ survTuples (2 * m + 1) (P X), |(∏ i : Fin (2 * m + 1), c (τ i)) *
                  (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card)| :=
                abs_sum_le_sum_abs _ _
            _ ≤ ∑ τ ∈ survTuples (2 * m + 1) (P X), ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
                refine sum_le_sum fun τ hτ => ?_
                obtain ⟨hpi, hge2⟩ := mem_survTuples.mp hτ
                rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
                have hc1 : ∏ i : Fin (2 * m + 1), |c (τ i)| ≤ 1 :=
                  Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hc_bound (τ i))
                have hbm : ∏ p ∈ univ.image τ,
                      |bernoulliMoment p (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card| ≤
                    ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
                  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
                  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
                  have hpr : (τ i).Prime := (mem_filter.mp (hpi i)).2
                  exact abs_bernoulliMoment_le (τ i) _ hpr.two_le (by have := hge2 (τ i) hp; omega)
                calc (∏ i : Fin (2 * m + 1), |c (τ i)|) *
                      (∏ p ∈ univ.image τ, |bernoulliMoment p (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card|)
                    ≤ 1 * ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) :=
                      mul_le_mul hc1 hbm (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
                  _ = ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := one_mul _
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                Finset.prod_nonneg fun _ _ => by positivity
        have h2 := sum_tuples_small_image_le (P X) (fun p => (2 : ℝ) / (p : ℝ))
          (fun _ _ => by positivity) (2 * m + 1) m
        have h3 : 1 + ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) ≤ 1 + 2 * Real.log (Real.log X) + 2 * Cm := by
          linarith
        have hPnn : (0 : ℝ) ≤ ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) :=
          sum_nonneg fun _ _ => by positivity
        have h4 : |Ind X| ≤ Codd * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ m :=
          le_trans (le_trans hInd_le h2) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) h3 m) (by positivity))
        have hpow_eq : (Real.sqrt (v₀ * Real.log (Real.log X))) ^ (2 * m + 1) =
            (v₀ * Real.log (Real.log X)) ^ m * Real.sqrt (v₀ * Real.log (Real.log X)) := by
          rw [pow_succ, pow_mul, Real.sq_sqrt hvL.le]
        rw [hpow_eq]
        calc |Ind X| / ((v₀ * Real.log (Real.log X)) ^ m * Real.sqrt (v₀ * Real.log (Real.log X)))
            ≤ (Codd * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ m) /
                ((v₀ * Real.log (Real.log X)) ^ m * Real.sqrt (v₀ * Real.log (Real.log X))) :=
              div_le_div_of_nonneg_right h4 (by positivity)
          _ = Codd * ((1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X))) ^ m /
                Real.sqrt (v₀ * Real.log (Real.log X)) := by
              rw [div_pow]; field_simp
    -- Step D: Combine sieve error (3 * y)^k / X → 0 with Ind X / σ^k → gaussianMoment k!
    have hsieve_div : Tendsto (fun X : ℕ =>
        ((∑ n ∈ Icc 1 X, (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) ^ k) / (X : ℝ) -
          Ind X) / (Real.sqrt (v₀ * Real.log (Real.log X))) ^ k)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsieve_zero
      filter_upwards [eventually_ge_atTop 1,
        (hll_atTop.const_mul_atTop hv₀).eventually (eventually_ge_atTop 1)] with X hX1 hge1
      have hsq1 : 1 ≤ Real.sqrt (v₀ * Real.log (Real.log X)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge1
      have hpow1 : 1 ≤ (Real.sqrt (v₀ * Real.log (Real.log X))) ^ k := one_le_pow₀ hsq1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hpow1)]
      exact le_trans (div_le_self (abs_nonneg _) hpow1) (hdiff_sieve X hX1)
    have hcomb := hInd_lim.add hsieve_div
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hll_atTop.eventually (eventually_gt_atTop 0)] with X hX1 hpos
    have hrew : (∑ n ∈ Icc 1 X,
          ((∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) /
            Real.sqrt (v₀ * Real.log (Real.log X))) ^ k) / (X : ℝ) =
        ((∑ n ∈ Icc 1 X, (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) ^ k) /
          (X : ℝ)) / (Real.sqrt (v₀ * Real.log (Real.log X))) ^ k := by
      simp_rw [div_pow, ← sum_div]
      ring
    rw [hrew]; ring
  -- Now prove the full r-th moment for f(n) = ∑_{p | n} c_p using K = 4 * r + 4!
  intro r
  let K : ℕ := 4 * r + 4
  let y : ℕ → ℕ := fun X => Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
  let P : ℕ → Finset ℕ := fun X => (Icc 1 (y X)).filter Nat.Prime
  let σ : ℕ → ℝ := fun X => Real.sqrt (v₀ * Real.log (Real.log X))
  let A : ℕ → ℕ → ℝ := fun X n =>
    (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) / σ X
  let B : ℕ → ℕ → ℝ := fun X n => (∑ p ∈ n.primeFactors, c p) / σ X - A X n
  have hK_pos : (0 : ℝ) < K := by positivity
  have hy_atTop : Tendsto y atTop atTop :=
    hfloor_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
  -- Uniform bound on |f(n) - (f_y(n) - μ_y)| ≤ K + Cμ
  have hB_bound : ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc 1 X, |B X n| ≤ ((K : ℝ) + Cμ) / σ X := by
    filter_upwards [hy_atTop.eventually (eventually_ge_atTop 3),
      hll_atTop.eventually (eventually_gt_atTop 0)] with X hy3 hpos
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnX : n ≤ X := (mem_Icc.mp hn).2
    have hσ_pos : 0 < σ X := Real.sqrt_pos.mpr (mul_pos hv₀ hpos)
    have hsub : (P X).filter (fun p => p ∣ n) ⊆ n.primeFactors := by
      intro p hp
      simp only [mem_filter, P, mem_Icc, Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1.2, hp.2, by omega⟩
    have hlarge_card : (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card ≤ K := by
      by_contra hgt
      push Not at hgt
      have hK1 : K + 1 ≤ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card := hgt
      have hprod_ge : ((y X + 1 : ℕ) : ℝ) ^ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card ≤ (n : ℝ) := by
        have hnat_ge : (y X + 1) ^ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card ≤
            ∏ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), p := by
          calc (y X + 1) ^ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card
              = ∏ _p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), (y X + 1) := by simp
            _ ≤ ∏ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), p := by
                refine Finset.prod_le_prod' fun p hp => ?_
                obtain ⟨hp_pf, hp_not⟩ := mem_sdiff.mp hp
                obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_pf
                by_contra hle; push Not at hle
                exact hp_not (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.one_le, by omega⟩, hp_pr⟩, hp_dvd⟩)
        have hdvd_n : (∏ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), p) ∣ n := by
          have hsub_pf : n.primeFactors \ ((P X).filter fun p => p ∣ n) ⊆ n.primeFactors := sdiff_subset
          exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub_pf)
            (Nat.prod_primeFactors_dvd n)
        have hle_n : ∏ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), p ≤ n :=
          Nat.le_of_dvd (by omega) hdvd_n
        exact_mod_cast le_trans hnat_ge hle_n
      have hy1_gt : (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) < (y X + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hX_lt : (X : ℝ) < ((y X + 1 : ℕ) : ℝ) ^ K := by
        have h1 : ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ K < ((y X + 1 : ℕ) : ℝ) ^ K :=
          pow_lt_pow_left₀ hy1_gt (by positivity) (by omega)
        rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul (by positivity)] at h1
        have heq : (1 : ℝ) / (K : ℝ) * (K : ℝ) = 1 := one_div_mul_cancel hK_pos.ne'
        rw [heq, Real.rpow_one] at h1
        exact h1
      have hpow_mono : ((y X + 1 : ℕ) : ℝ) ^ K ≤
          ((y X + 1 : ℕ) : ℝ) ^ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y X + 1)) (by omega)
      have hnX_R : (n : ℝ) ≤ X := by exact_mod_cast hnX
      linarith
    have hsplit_f : (∑ p ∈ n.primeFactors, c p) -
        ∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) =
        (∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p) +
        ∑ p ∈ P X, c p / (p : ℝ) := by
      have h1 : ∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) =
          (∑ p ∈ (P X).filter fun p => p ∣ n, c p) - ∑ p ∈ P X, c p / (p : ℝ) := by
        simp_rw [mul_sub, sum_sub_distrib]
        congr 1
        · rw [Finset.sum_filter (s := P X)]; exact sum_congr rfl fun p _ => by split_ifs <;> simp
        · exact sum_congr rfl fun p _ => by ring
      rw [h1, ← Finset.sum_sdiff hsub]; ring
    have hB_eq : B X n = ((∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p) +
        ∑ p ∈ P X, c p / (p : ℝ)) / σ X := by
      dsimp [B, A]; rw [← sub_div, hsplit_f]
    rw [hB_eq, abs_div, abs_of_pos hσ_pos]
    refine div_le_div_of_nonneg_right ?_ hσ_pos.le
    calc |(∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p) + ∑ p ∈ P X, c p / (p : ℝ)|
        ≤ |∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p| + |∑ p ∈ P X, c p / (p : ℝ)| :=
          abs_add_le _ _
      _ ≤ (K : ℝ) + Cμ := by
          refine add_le_add ?_ (hmean (y X) hy3)
          calc |∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p|
              ≤ ∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), |c p| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), (1 : ℝ) :=
                sum_le_sum fun p _ => hc_bound p
            _ = ((n.primeFactors \ ((P X).filter fun p => p ∣ n)).card : ℝ) := by simp
            _ ≤ K := by exact_mod_cast hlarge_card
  -- Expand (A + B)^r - A^r = ∑_{j < r} C(r, j) A^j B^(r - j) and show each term → 0!
  have hAr : Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, (A X n) ^ r) / (X : ℝ))
      atTop (𝓝 (gaussianMoment r)) := htrunc_mom K r (by omega)
  have hdiff_zero : Tendsto (fun X : ℕ =>
      (∑ n ∈ Icc 1 X, ((A X n + B X n) ^ r - (A X n) ^ r)) / (X : ℝ)) atTop (𝓝 0) := by
    have hterm_zero : ∀ j ∈ range r, Tendsto (fun X : ℕ =>
        ((r.choose j : ℕ) : ℝ) * ((∑ n ∈ Icc 1 X, (A X n) ^ j * (B X n) ^ (r - j)) / (X : ℝ)))
        atTop (𝓝 0) := by
      intro j hj
      have hjr : j < r := mem_range.mp hj
      have hA2j : Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, (A X n) ^ (2 * j)) / (X : ℝ))
          atTop (𝓝 (gaussianMoment (2 * j))) := htrunc_mom K (2 * j) (by omega)
      have hBpow : Tendsto (fun X : ℕ => (((K : ℝ) + Cμ) / σ X) ^ (r - j)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun X : ℕ => ((K : ℝ) + Cμ) / σ X) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (hll_atTop.const_mul_atTop hv₀))
        simpa [zero_pow (by omega : r - j ≠ 0)] using h1.pow (r - j)
      have hprod_zero : Tendsto (fun X : ℕ =>
          ((r.choose j : ℕ) : ℝ) * ((((K : ℝ) + Cμ) / σ X) ^ (r - j) *
            (1 + (∑ n ∈ Icc 1 X, (A X n) ^ (2 * j)) / (X : ℝ)))) atTop (𝓝 0) := by
        simpa using (hBpow.mul (tendsto_const_nhds.add hA2j)).const_mul ((r.choose j : ℕ) : ℝ)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hprod_zero
      filter_upwards [hB_bound, eventually_ge_atTop 1,
        hll_atTop.eventually (eventually_gt_atTop 0)] with X hB hX1 hpos
      have hXpos : (0 : ℝ) < X := by positivity
      have hσ_pos : 0 < σ X := Real.sqrt_pos.mpr (mul_pos hv₀ hpos)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos hXpos]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc |∑ n ∈ Icc 1 X, (A X n) ^ j * (B X n) ^ (r - j)| / (X : ℝ)
          ≤ (∑ n ∈ Icc 1 X, |(A X n) ^ j * (B X n) ^ (r - j)|) / (X : ℝ) :=
            div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hXpos.le
        _ ≤ (∑ n ∈ Icc 1 X, (1 + (A X n) ^ (2 * j)) * (((K : ℝ) + Cμ) / σ X) ^ (r - j)) / (X : ℝ) := by
            refine div_le_div_of_nonneg_right (sum_le_sum fun n hn => ?_) hXpos.le
            rw [abs_mul, abs_pow, abs_pow]
            have hAj : |A X n| ^ j ≤ 1 + (A X n) ^ (2 * j) := by
              have hsq : |A X n| ^ (2 * j) = (A X n) ^ (2 * j) := by
                rw [pow_mul, sq_abs, ← pow_mul]
              by_cases h1 : |A X n| ≤ 1
              · have := pow_le_one₀ (abs_nonneg _) h1 (n := j)
                have hnn : 0 ≤ (A X n) ^ (2 * j) := by rw [← hsq]; positivity
                linarith
              · push Not at h1
                have := pow_le_pow_right₀ h1.le (by omega : j ≤ 2 * j)
                rw [hsq] at this; linarith
            have hBj : |B X n| ^ (r - j) ≤ (((K : ℝ) + Cμ) / σ X) ^ (r - j) :=
              pow_le_pow_left₀ (abs_nonneg _) (hB n hn) (r - j)
            exact mul_le_mul hAj hBj (by positivity) (by
              have : 0 ≤ (A X n) ^ (2 * j) := by rw [pow_mul]; positivity
              linarith)
        _ = (((K : ℝ) + Cμ) / σ X) ^ (r - j) * (1 + (∑ n ∈ Icc 1 X, (A X n) ^ (2 * j)) / (X : ℝ)) := by
            rw [← sum_mul, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              nsmul_eq_mul, mul_one, mul_comm, mul_div_assoc]
            congr 1
            rw [add_div, div_self hXpos.ne']
    have hsum_zero : Tendsto (fun X : ℕ =>
        ∑ j ∈ range r, ((r.choose j : ℕ) : ℝ) *
          ((∑ n ∈ Icc 1 X, (A X n) ^ j * (B X n) ^ (r - j)) / (X : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range r) hterm_zero
    refine hsum_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X _
    have hbin : ∀ n : ℕ, (A X n + B X n) ^ r - (A X n) ^ r =
        ∑ j ∈ range r, ((r.choose j : ℕ) : ℝ) * ((A X n) ^ j * (B X n) ^ (r - j)) := by
      intro n
      rw [add_pow, sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
        Nat.cast_one, mul_one, add_sub_cancel_right]
      refine sum_congr rfl fun j _ => by ring
    simp_rw [hbin]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun j _ => by rw [← mul_sum, mul_div_assoc]
  have hfinal := hAr.add hdiff_zero
  rw [add_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X _
  have hAB : ∀ n : ℕ, (∑ p ∈ n.primeFactors, c p) / Real.sqrt (v₀ * Real.log (Real.log X)) =
      A X n + B X n := fun n => by dsimp [B, σ]; ring
  simp_rw [hAB]
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun n _ => by ring

/-- Auxiliary density bound from Turán–Kubilius: for any `δ > 0`,
`density X {n | |primeCount n / log(log X) - 1| > δ} → 0`. -/
lemma tendsto_density_primeCount_ratio_bad (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun X : ℕ =>
      density X fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, htk⟩ := turan_kubilius_primeCount
  have hll_atTop : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun X : ℕ =>
      (2 * Real.log (Real.log X) + C) / (δ * Real.log (Real.log X)) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℕ => (2 / (δ ^ 2)) / Real.log (Real.log X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hll_atTop
    have h2 : Tendsto (fun X : ℕ => (C / (δ ^ 2)) / (Real.log (Real.log X)) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hll_atTop)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
    field_simp [hδ.ne', hpos.ne']
  refine squeeze_zero' (Eventually.of_forall fun X => by unfold density; positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 16, hll_atTop.eventually (eventually_gt_atTop 0)] with X hX16 hpos
  have hXpos : (0 : ℝ) < X := by positivity
  let Bad := (Icc 1 X).filter fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|
  have hmarkov : (Bad.card : ℝ) * (δ * Real.log (Real.log X)) ^ 2 ≤
      ∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 := by
    calc (Bad.card : ℝ) * (δ * Real.log (Real.log X)) ^ 2
        = ∑ _n ∈ Bad, (δ * Real.log (Real.log X)) ^ 2 := by simp
      _ ≤ ∑ n ∈ Bad, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 := by
          refine sum_le_sum fun n hn => ?_
          have hgt : δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1| := (mem_filter.mp hn).2
          have habs : δ * Real.log (Real.log X) < |(primeCount n : ℝ) - Real.log (Real.log X)| := by
            have hrew : |(primeCount n : ℝ) / Real.log (Real.log X) - 1| =
                |(primeCount n : ℝ) - Real.log (Real.log X)| / Real.log (Real.log X) := by
              have h1 : |(primeCount n : ℝ) - Real.log (Real.log X)| / Real.log (Real.log X) =
                  |((primeCount n : ℝ) - Real.log (Real.log X)) / Real.log (Real.log X)| := by
                rw [abs_div, abs_of_pos hpos]
              rw [h1, sub_div, div_self hpos.ne']
            rw [hrew, lt_div_iff₀ hpos] at hgt
            exact hgt
          have hnn1 : 0 ≤ |(primeCount n : ℝ) - Real.log (Real.log X)| := abs_nonneg _
          have hpos2 : 0 < δ * Real.log (Real.log X) := mul_pos hδ hpos
          rw [← sq_abs ((primeCount n : ℝ) - Real.log (Real.log X))]
          exact sq_le_sq' (by linarith) habs.le
      _ ≤ ∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  unfold density
  rw [le_div_iff₀ (pow_pos (mul_pos hδ hpos) 2)]
  calc ((Bad.card : ℝ) / (X : ℝ)) * (δ * Real.log (Real.log X)) ^ 2
      = ((Bad.card : ℝ) * (δ * Real.log (Real.log X)) ^ 2) / (X : ℝ) := by ring
    _ ≤ (∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2) / (X : ℝ) :=
        div_le_div_of_nonneg_right hmarkov hXpos.le
    _ ≤ 2 * Real.log (Real.log X) + C := htk X hX16

/-- Standardized Erdős–Kac CLT for `classCount n k t - p₀ * primeCount n`. -/
lemma tendsto_density_classCount_sub_mul_primeCount (k t : ℕ) (hk : 2 ≤ k) (ht : t < 2 ^ (k - 1)) :
    let p₀ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k - 1)
    let v₀ : ℝ := p₀ * (1 - p₀)
    ∀ u : ℝ, Tendsto (fun X : ℕ =>
      density X fun n =>
        ((classCount n k t : ℝ) - p₀ * (primeCount n : ℝ)) /
          Real.sqrt (v₀ * Real.log (Real.log X)) ≤ u)
      atTop (𝓝 (gaussianCDF u)) := by
  intro p₀ v₀ u
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hp₀_le : p₀ ≤ 1 / 2 := by
    dsimp [p₀]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using (show ((2 : ℕ) : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) by exact_mod_cast this)
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hv₀_pos : 0 < v₀ := mul_pos hp₀_pos (by linarith)
  let c : ℕ → ℝ := fun p => (if p % (2 ^ k) = 2 * t + 1 then (1 : ℝ) else 0) - p₀
  have hc_bound : ∀ p : ℕ, |c p| ≤ 1 := by
    intro p; dsimp [c]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hf_eq : ∀ n : ℕ, ∑ p ∈ n.primeFactors, c p = (classCount n k t : ℝ) - p₀ * (primeCount n : ℝ) := by
    intro n
    dsimp [c, classCount, primeCount]
    rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_comm (n.primeFactors.card : ℝ) p₀]
  obtain ⟨Call, hCall, hmall⟩ := mertens_second_all
  obtain ⟨Ccls, hCcls, hmcls⟩ := mertens_second_mod_pow_two k t (by omega) ht
  have hmean : ∃ Cμ : ℝ, 0 ≤ Cμ ∧ ∀ y : ℕ, 3 ≤ y →
      |∑ p ∈ (Icc 1 y).filter Nat.Prime, c p / (p : ℝ)| ≤ Cμ := by
    refine ⟨Ccls + p₀ * Call, by positivity, fun y hy => ?_⟩
    have hsplit : ∑ p ∈ (Icc 1 y).filter Nat.Prime, c p / (p : ℝ) =
        (∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
        p₀ * (∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
      have h1 : ∀ p ∈ (Icc 1 y).filter Nat.Prime,
          c p / (p : ℝ) = (if p % (2 ^ k) = 2 * t + 1 then (1 : ℝ) / (p : ℝ) else 0) -
            p₀ * ((1 : ℝ) / (p : ℝ)) := by
        intro p _; dsimp [c]; split_ifs <;> ring
      rw [sum_congr rfl h1, sum_sub_distrib, ← sum_filter, ← mul_sum]
      congr 1; refine sum_congr ?_ fun _ _ => rfl
      ext p; simp [and_assoc]
    rw [hsplit]
    have hrew : (∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
          p₀ * (∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        ((∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
          p₀ * Real.log (Real.log y)) -
        p₀ * ((∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)) := by ring
    rw [hrew]
    calc _ ≤ |(∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
              p₀ * Real.log (Real.log y)| +
            |p₀ * ((∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y))| :=
          abs_sub _ _
      _ ≤ Ccls + p₀ * Call := by
          rw [abs_mul, abs_of_pos hp₀_pos]
          exact add_le_add (hmcls y hy) (mul_le_mul_of_nonneg_left (hmall y hy) hp₀_pos.le)
  have hvar : ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ y : ℕ, 3 ≤ y →
      |(∑ p ∈ (Icc 1 y).filter Nat.Prime, (c p) ^ 2 / (p : ℝ)) - v₀ * Real.log (Real.log y)| ≤ Cv := by
    refine ⟨|1 - 2 * p₀| * Ccls + p₀ ^ 2 * Call, by positivity, fun y hy => ?_⟩
    have hsplit : ∑ p ∈ (Icc 1 y).filter Nat.Prime, (c p) ^ 2 / (p : ℝ) =
        (1 - 2 * p₀) *
          (∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) +
        p₀ ^ 2 * (∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
      have h1 : ∀ p ∈ (Icc 1 y).filter Nat.Prime,
          (c p) ^ 2 / (p : ℝ) =
            (1 - 2 * p₀) * (if p % (2 ^ k) = 2 * t + 1 then (1 : ℝ) / (p : ℝ) else 0) +
            p₀ ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
        intro p _; dsimp [c]; split_ifs <;> ring
      rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
      congr 2; refine sum_congr ?_ fun _ _ => rfl
      ext p; simp [and_assoc]
    rw [hsplit]
    have hrew : ((1 - 2 * p₀) *
            (∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) +
          p₀ ^ 2 * (∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) - v₀ * Real.log (Real.log y) =
        (1 - 2 * p₀) *
          ((∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
            p₀ * Real.log (Real.log y)) +
        p₀ ^ 2 * ((∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)) := by
      dsimp [v₀]; ring
    rw [hrew]
    calc _ ≤ |(1 - 2 * p₀) *
              ((∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
                p₀ * Real.log (Real.log y))| +
            |p₀ ^ 2 * ((∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y))| :=
          abs_add_le _ _
      _ ≤ |1 - 2 * p₀| * Ccls + p₀ ^ 2 * Call := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p₀)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hmcls y hy) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hmall y hy) (sq_nonneg p₀))
  have hmom := tendsto_moments_additive c v₀ hv₀_pos hc_bound hmean hvar
  simp_rw [hf_eq] at hmom
  exact tendsto_density_of_tendsto_moments
    (fun X n => ((classCount n k t : ℝ) - p₀ * (primeCount n : ℝ)) /
      Real.sqrt (v₀ * Real.log (Real.log X))) hmom u

/-- Helper: monotonic sandwich inequality on `density X`. -/
lemma density_le_add_of_imp (X : ℕ) (P Q E : ℕ → Prop)
    (h : ∀ n ∈ Icc 1 X, P n → Q n ∨ E n) :
    density X P ≤ density X Q + density X E := by
  classical
  unfold density
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg X)
  have hsub : (Icc 1 X).filter P ⊆ (Icc 1 X).filter Q ∪ (Icc 1 X).filter E := by
    intro n hn
    obtain ⟨hnI, hP⟩ := mem_filter.mp hn
    rcases h n hnI hP with hQ | hE
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, hQ⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hnI, hE⟩)
  have hcard : ((Icc 1 X).filter P).card ≤ ((Icc 1 X).filter Q).card + ((Icc 1 X).filter E).card :=
    le_trans (card_le_card hsub) (card_union_le _ _)
  exact_mod_cast hcard

/-- **Clause 1 of MO216198**: Gaussian transition for a cutoff `r(ω(n))`. -/
theorem clause1 (k t : ℕ) (hk : 2 ≤ k) (ht : t < 2 ^ (k - 1))
    (r : ℕ → ℕ) (u : ℝ)
    (hr : Tendsto (fun m : ℕ =>
      ((r m : ℝ) - ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * (m : ℝ)) /
        Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ (k - 1)) *
          (1 - (1 : ℝ) / (2 : ℝ) ^ (k - 1)) * (m : ℝ)))
      atTop (𝓝 u)) :
    Tendsto (fun X : ℕ =>
      density X fun n => classCount n k t ≤ r (primeCount n))
      atTop (𝓝 (gaussianCDF u)) := by
  let p₀ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k - 1)
  let v₀ : ℝ := p₀ * (1 - p₀)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hp₀_le : p₀ ≤ 1 / 2 := by
    dsimp [p₀]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using (show ((2 : ℕ) : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) by exact_mod_cast this)
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hv₀_pos : 0 < v₀ := mul_pos hp₀_pos (by linarith)
  have hll_atTop : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let Z : ℕ → ℕ → ℝ := fun X n =>
    ((classCount n k t : ℝ) - p₀ * (primeCount n : ℝ)) / Real.sqrt (v₀ * Real.log (Real.log X))
  have hclt : ∀ v : ℝ, Tendsto (fun X : ℕ => density X fun n => Z X n ≤ v)
      atTop (𝓝 (gaussianCDF v)) :=
    tendsto_density_classCount_sub_mul_primeCount k t hk ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose η > 0 so gaussianCDF(u ± η) are within ε / 2 of gaussianCDF(u)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.mp continuous_gaussianCDF u (ε / 2) (by positivity)
  -- Choose δ ∈ (0, 1/2) and M₀ ≥ 1 so |h_r(m) * √s - u| ≤ η/2 whenever m ≥ M₀ and |s - 1| ≤ δ
  have hprod_cont : Continuous (fun q : ℝ × ℝ => q.1 * Real.sqrt q.2) :=
    continuous_fst.mul (Real.continuous_sqrt.comp continuous_snd)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuous_iff.mp hprod_cont (u, 1) (η / 2) (by positivity)
  let δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hr) (δ₀ / 2) (by positivity)
  have hbad0 := tendsto_density_primeCount_ratio_bad δ hδ_pos
  have hlo := hclt (u - η / 2)
  have hhi := hclt (u + η / 2)
  have hcdf_lo : |gaussianCDF (u - η / 2) - gaussianCDF u| < ε / 2 := by
    have h := hη (u - η / 2) (by
      rw [Real.dist_eq, show (u - η / 2) - u = -(η / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]; linarith)
    rwa [Real.dist_eq] at h
  have hcdf_hi : |gaussianCDF (u + η / 2) - gaussianCDF u| < ε / 2 := by
    have h := hη (u + η / 2) (by
      rw [Real.dist_eq, show (u + η / 2) - u = η / 2 by ring,
        abs_of_pos (by positivity)]; linarith)
    rwa [Real.dist_eq] at h
  have hlo_sub : Tendsto (fun X : ℕ =>
      density X (fun n => Z X n ≤ u - η / 2) -
      density X (fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|))
      atTop (𝓝 (gaussianCDF (u - η / 2))) := by
    simpa using hlo.sub hbad0
  have hhi_add : Tendsto (fun X : ℕ =>
      density X (fun n => Z X n ≤ u + η / 2) +
      density X (fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|))
      atTop (𝓝 (gaussianCDF (u + η / 2))) := by
    simpa using hhi.add hbad0
  have hev_lo := hlo_sub.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
  have hev_hi := hhi_add.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
  have hev_ll := hll_atTop.eventually (eventually_ge_atTop (max 2 (((max 1 M₀ : ℕ) : ℝ) / (1 - δ))))
  have hev_all : ∀ᶠ X : ℕ in atTop,
      dist (density X fun n => classCount n k t ≤ r (primeCount n)) (gaussianCDF u) < ε := by
    filter_upwards [hev_lo, hev_hi, hev_ll] with X hXlo hXhi hXll
    have hL_pos : 0 < Real.log (Real.log X) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hXll)
    have hL_big : ((max 1 M₀ : ℕ) : ℝ) ≤ (1 - δ) * Real.log (Real.log X) := by
      have h := le_trans (le_max_right _ _) hXll
      have h1 := (div_le_iff₀ (by linarith : 0 < 1 - δ)).mp h
      linarith
    have hσ_pos : 0 < Real.sqrt (v₀ * Real.log (Real.log X)) := Real.sqrt_pos.mpr (mul_pos hv₀_pos hL_pos)
    let Bad : ℕ → Prop := fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|
    -- On ¬Bad n: Z X n ≤ u - η/2 ⇒ classCount ≤ r(primeCount) ⇒ Z X n ≤ u + η/2!
    have hgood : ∀ n ∈ Icc 1 X, ¬ Bad n →
        |(r (primeCount n) - p₀ * (primeCount n : ℝ)) / Real.sqrt (v₀ * Real.log (Real.log X)) - u| < η / 2 := by
      intro n _ hnb
      dsimp only [Bad] at hnb
      push Not at hnb
      set m := primeCount n
      have hm_ge : ((max 1 M₀ : ℕ) : ℝ) ≤ (m : ℝ) := by
        have h1 := (abs_le.mp hnb).1
        have h2 : (1 - δ) * Real.log (Real.log X) ≤ (m : ℝ) := by
          have := (le_div_iff₀ hL_pos).mp (by linarith : 1 - δ ≤ (m : ℝ) / Real.log (Real.log X))
          linarith
        linarith
      have hm_M0 : M₀ ≤ m := by
        have : (M₀ : ℝ) ≤ (m : ℝ) := le_trans (by exact_mod_cast le_max_right 1 M₀) hm_ge
        exact_mod_cast this
      have hm_pos : (0 : ℝ) < m := by
        have h1le : (1 : ℝ) ≤ ((max 1 M₀ : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 M₀
        linarith
      have hratio_eq : ((r m : ℝ) - p₀ * (m : ℝ)) / Real.sqrt (v₀ * Real.log (Real.log X)) =
          (((r m : ℝ) - p₀ * (m : ℝ)) / Real.sqrt (v₀ * (m : ℝ))) *
            Real.sqrt ((m : ℝ) / Real.log (Real.log X)) := by
        have hsq1 : Real.sqrt (v₀ * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hv₀_pos hm_pos)).ne'
        rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hv₀_pos.le, Real.sqrt_mul hv₀_pos.le]
        have hsqv : Real.sqrt v₀ ≠ 0 := (Real.sqrt_pos.mpr hv₀_pos).ne'
        have hsqm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        have hsqL : Real.sqrt (Real.log (Real.log X)) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
        field_simp
      rw [hratio_eq]
      have hdist_pair : dist ((((r m : ℝ) - p₀ * (m : ℝ)) / Real.sqrt (v₀ * (m : ℝ))),
          ((m : ℝ) / Real.log (Real.log X))) (u, 1) < δ₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · exact lt_trans (hM₀ m hm_M0) (by linarith)
        · rw [Real.dist_eq]
          exact lt_of_le_of_lt hnb (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hclose := hδ₀ _ hdist_pair
      simpa [Real.dist_eq] using hclose
    have hupper_dens : density X (fun n => classCount n k t ≤ r (primeCount n)) ≤
        density X (fun n => Z X n ≤ u + η / 2) + density X Bad := by
      refine density_le_add_of_imp X _ _ Bad fun n hn hle => ?_
      by_cases hb : Bad n
      · exact Or.inr hb
      · left
        have hg := (abs_lt.mp (hgood n hn hb)).2
        have hleR : (classCount n k t : ℝ) ≤ (r (primeCount n) : ℝ) := by exact_mod_cast hle
        have hZle : Z X n ≤ ((r (primeCount n) : ℝ) - p₀ * (primeCount n : ℝ)) /
            Real.sqrt (v₀ * Real.log (Real.log X)) :=
          div_le_div_of_nonneg_right (by linarith) hσ_pos.le
        linarith
    have hlower_dens : density X (fun n => Z X n ≤ u - η / 2) ≤
        density X (fun n => classCount n k t ≤ r (primeCount n)) + density X Bad := by
      refine density_le_add_of_imp X _ _ Bad fun n hn hZ => ?_
      by_cases hb : Bad n
      · exact Or.inr hb
      · left
        have hg := (abs_lt.mp (hgood n hn hb)).1
        have hZle : Z X n ≤ ((r (primeCount n) : ℝ) - p₀ * (primeCount n : ℝ)) /
            Real.sqrt (v₀ * Real.log (Real.log X)) := by linarith
        have hdiff_le : (classCount n k t : ℝ) - p₀ * (primeCount n : ℝ) ≤
            (r (primeCount n) : ℝ) - p₀ * (primeCount n : ℝ) :=
          (div_le_div_iff_of_pos_right hσ_pos).mp hZle
        have hleR : (classCount n k t : ℝ) ≤ (r (primeCount n) : ℝ) := by linarith
        exact_mod_cast hleR
    rw [Real.dist_eq] at hXlo hXhi
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hXlo hXhi hcdf_lo hcdf_hi
    constructor <;> linarith
  exact eventually_atTop.mp hev_all

end ErdosKac

section NewmanPNT

open Filter MeasureTheory Finset Complex
open scoped BigOperators Topology ArithmeticFunction Chebyshev Real ComplexOrder

end NewmanPNT

section LandauRamanujan

open Filter MeasureTheory Finset
open scoped BigOperators Topology ArithmeticFunction Chebyshev Real Polynomial

end LandauRamanujan

end MO216198

-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied lemmas.
namespace F2rMo216198H1

open OMA.S_mo_216198 Filter Topology

theorem density_nonneg' (X : ℕ) (P : ℕ → Prop) : 0 ≤ density X P := by
  unfold density
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem density_false (X : ℕ) : density X (fun _ => False) = 0 := by
  simp [density]

/-- Integers with fewer than `M0` distinct prime factors have density zero. -/
theorem small_primeCount_density (M0 : ℕ) :
    Tendsto (fun X : ℕ => density X fun n => primeCount n < M0) atTop (𝓝 0) := by
  have hbad := MO216198.tendsto_density_primeCount_ratio_bad (1 / 2) (by norm_num)
  have hll : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ X : ℕ in atTop, 2 * (M0 : ℝ) + 1 ≤ Real.log (Real.log X) :=
    hll.eventually (eventually_ge_atTop _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (Eventually.of_forall fun X => density_nonneg' X _) ?_
  filter_upwards [hev] with X hX
  have hL : 0 < Real.log (Real.log X) := by
    have : (0 : ℝ) ≤ M0 := Nat.cast_nonneg _
    linarith
  have h := MO216198.density_le_add_of_imp X (fun n => primeCount n < M0)
    (fun n => 1 / 2 < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|) (fun _ => False)
    (fun n _ hn => by
      left
      have hlt : (primeCount n : ℝ) < M0 := by exact_mod_cast hn
      have hq : (primeCount n : ℝ) / Real.log (Real.log X) < 1 / 2 := by
        rw [div_lt_iff₀ hL]; linarith
      have hq0 : 0 ≤ (primeCount n : ℝ) / Real.log (Real.log X) :=
        div_nonneg (Nat.cast_nonneg _) hL.le
      show 1 / 2 < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith)
  rw [density_false] at h
  simpa using h

/-- Above the cutoff `M0`, the centred count `p m + u √(v m)` is nonnegative. -/
theorem centre_nonneg {p v u m : ℝ} (hp : 0 < p) (hv : 0 < v) (hm : 0 ≤ m)
    (hpm : u ^ 2 * v ≤ p ^ 2 * m) : 0 ≤ p * m + u * Real.sqrt (v * m) := by
  set S := Real.sqrt (v * m) with hSdef
  have hS2 : S ^ 2 = v * m := Real.sq_sqrt (by positivity)
  have key : 0 ≤ (p * m + u * S) * (p * m - u * S) := by
    have e : (p * m + u * S) * (p * m - u * S) = m * (p ^ 2 * m - u ^ 2 * v) := by
      have : (p * m + u * S) * (p * m - u * S) = p ^ 2 * m ^ 2 - u ^ 2 * S ^ 2 := by ring
      rw [this, hS2]; ring
    rw [e]; exact mul_nonneg hm (by linarith)
  by_contra h
  push_neg at h
  have hpm0 : 0 ≤ p * m := mul_nonneg hp.le hm
  have h2 : 0 < p * m - u * S := by linarith
  nlinarith [mul_neg_of_neg_of_pos h h2]

theorem main_H1 : OMA.R_mo_216198_R2.H1 := by
  intro k t hk ht p u
  have hp_pos : 0 < p := by show 0 < 1 / (2 : ℝ) ^ (k - 1); positivity
  have hp_half : p ≤ 1 / 2 := by
    show 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using (show ((2 : ℕ) : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) by exact_mod_cast this)
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hv : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  -- the cutoff and the threshold above which the centre is nonnegative
  let M0 : ℕ := ⌈u ^ 2 * (p * (1 - p)) / p ^ 2⌉₊ + 1
  have hM0 : ∀ m : ℕ, M0 ≤ m → 0 < (m : ℝ) ∧ u ^ 2 * (p * (1 - p)) ≤ p ^ 2 * m := by
    intro m hm
    have hc := Nat.le_ceil (u ^ 2 * (p * (1 - p)) / p ^ 2)
    have hmR : ((⌈u ^ 2 * (p * (1 - p)) / p ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
    have hx : u ^ 2 * (p * (1 - p)) / p ^ 2 ≤ m := by linarith
    refine ⟨by linarith [(Nat.cast_nonneg (⌈u ^ 2 * (p * (1 - p)) / p ^ 2⌉₊) : (0 : ℝ) ≤ _)], ?_⟩
    have hp2 : 0 < p ^ 2 := by positivity
    rw [div_le_iff₀ hp2] at hx
    linarith
  let r : ℕ → ℕ := fun m => ⌊p * m + u * Real.sqrt (p * (1 - p) * m)⌋₊
  have hr : Tendsto (fun m : ℕ =>
      ((r m : ℝ) - ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * (m : ℝ)) /
        Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ (k - 1)) *
          (1 - (1 : ℝ) / (2 : ℝ) ^ (k - 1)) * (m : ℝ)))
      atTop (𝓝 u) := by
    show Tendsto (fun m : ℕ => ((r m : ℝ) - p * (m : ℝ)) / Real.sqrt (p * (1 - p) * (m : ℝ)))
      atTop (𝓝 u)
    have hS : Tendsto (fun m : ℕ => Real.sqrt (p * (1 - p) * (m : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hv)
    have hlow : Tendsto (fun m : ℕ => u - 1 / Real.sqrt (p * (1 - p) * (m : ℝ))) atTop (𝓝 u) := by
      have h0 : Tendsto (fun m : ℕ => 1 / Real.sqrt (p * (1 - p) * (m : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hS
      have h1 : Tendsto (fun m : ℕ => u - 1 / Real.sqrt (p * (1 - p) * (m : ℝ))) atTop
          (𝓝 (u - 0)) := tendsto_const_nhds.sub h0
      rwa [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop M0] with m hm
      obtain ⟨hm0, hpm⟩ := hM0 m hm
      have hSpos : 0 < Real.sqrt (p * (1 - p) * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hy0 := centre_nonneg hp_pos hv hm0.le hpm
      have hy1 := Nat.lt_floor_add_one (p * m + u * Real.sqrt (p * (1 - p) * m))
      rw [le_div_iff₀ hSpos, sub_mul, one_div, inv_mul_cancel₀ hSpos.ne']
      have : (r m : ℝ) = (⌊p * m + u * Real.sqrt (p * (1 - p) * m)⌋₊ : ℝ) := rfl
      linarith
    · filter_upwards [eventually_ge_atTop M0] with m hm
      obtain ⟨hm0, hpm⟩ := hM0 m hm
      have hSpos : 0 < Real.sqrt (p * (1 - p) * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hy0 := centre_nonneg hp_pos hv hm0.le hpm
      have hfl := Nat.floor_le hy0
      rw [div_le_iff₀ hSpos]
      have : (r m : ℝ) = (⌊p * m + u * Real.sqrt (p * (1 - p) * m)⌋₊ : ℝ) := rfl
      linarith
  have hB := MO216198.clause1 k t hk ht r u hr
  have hE := small_primeCount_density M0
  let Pa : ℕ → Prop := fun n => ((classCount n k t : ℝ) - p * (primeCount n : ℝ)) /
    Real.sqrt (p * (1 - p) * (primeCount n : ℝ)) ≤ u
  let Pb : ℕ → Prop := fun n => classCount n k t ≤ r (primeCount n)
  let Pe : ℕ → Prop := fun n => primeCount n < M0
  have hequiv : ∀ n, M0 ≤ primeCount n → (Pa n ↔ Pb n) := by
    intro n hn
    obtain ⟨hm0, hpm⟩ := hM0 _ hn
    have hSpos : 0 < Real.sqrt (p * (1 - p) * (primeCount n : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hy0 := centre_nonneg hp_pos hv hm0.le hpm
    show _ / _ ≤ u ↔ classCount n k t ≤ ⌊_⌋₊
    rw [div_le_iff₀ hSpos, Nat.le_floor_iff hy0]
    constructor <;> intro h <;> linarith
  have hAB : ∀ X, density X Pa ≤ density X Pb + density X Pe := fun X =>
    MO216198.density_le_add_of_imp X Pa Pb Pe fun n _ hn => by
      by_cases hm : M0 ≤ primeCount n
      · exact Or.inl ((hequiv n hm).mp hn)
      · exact Or.inr (Nat.lt_of_not_le hm)
  have hBA : ∀ X, density X Pb ≤ density X Pa + density X Pe := fun X =>
    MO216198.density_le_add_of_imp X Pb Pa Pe fun n _ hn => by
      by_cases hm : M0 ≤ primeCount n
      · exact Or.inl ((hequiv n hm).mpr hn)
      · exact Or.inr (Nat.lt_of_not_le hm)
  show Tendsto (fun X : ℕ => density X Pa) atTop (𝓝 (gaussianCDF u))
  have hlow : Tendsto (fun X : ℕ => density X Pb - density X Pe) atTop (𝓝 (gaussianCDF u)) := by
    simpa using hB.sub hE
  have hupp : Tendsto (fun X : ℕ => density X Pb + density X Pe) atTop (𝓝 (gaussianCDF u)) := by
    simpa using hB.add hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun X => ?_) (fun X => hAB X)
  have := hBA X
  show density X Pb - density X Pe ≤ density X Pa
  linarith

end F2rMo216198H1

theorem OMA.solution : OMA.R_mo_216198_R2.H1 := F2rMo216198H1.main_H1
