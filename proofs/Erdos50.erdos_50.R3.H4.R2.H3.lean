import OMAReductions.R_Erdos50_erdos_50_R3_H4_R2
import Mathlib

-- Step Erdos50.erdos_50.R3.H4.R2.H3: hypothesis H3 (the core estimate) of reduction Erdos50.erdos_50.R3.H4.R2.
-- Credit: @adanthar
-- Statement: given the short-interval prime bound, the transfer bounds at y (density L, small atoms) and the
-- super-light bound at y, there are c > 0 and j1 such that at every level Z = e^j, j >= j1, and every window
-- I near y of length between u/100 and 8u (u = 1/Z), the compensator of the eligible hits is at most
-- 0.7 L |I| and their realised mass exceeds it by at least c L |I|.
-- Plan of the proof (sections, each proved below):
--   Mertens' three theorems (qualitative), from Chebyshev's bound in Mathlib;
--   domination of the compensator by a potential, and the split of an atom by its largest prime;
--   Lemma P: the potential of a window is at most |I| times an integral over the exponent theta of a
--     majorant of the threshold masses, with a Mertens factor that tends to 1;
--   Claim D: the atoms whose largest prime exceeds Z^0.7 carry at most (1 + eps) times their potential,
--     by the short-interval prime bound (this is where the exponent below 4/7 is used);
--   Lemma R: a Rankin bound for atoms with very many prime factors;
--   Lemma 6' and Corollary 8': propagation of the profile bound over all scales by induction;
--   R1 (i), (ii), (iii): at the point y the eligible compensator is at most (0.7 - c(a')) L |I|, the dense
--     mass at most (0.3 L + kappa)|I|, while the total mass is at least (L - kappa)|I|; the difference is
--     the excess.

/-!
# Section-level skeleton of the proof of `CoreR1` (Theorem R1 for the real primes)

* Part M: lines 3–493 of `lean/sec/mertens/Mertens.lean`, VERBATIM, inside `namespace E50Mertens`
  (`E50Mertens.mertens3_unconditional` is definitionally `E50.PrimeBounds`).
* Part A: the preamble, VERBATIM from `lean/dev/E50Stmt.lean`, lines 31–420, 423–449, 564–574,
  661–731 (the definitions up to `CoreR1` and the proved sanity lemmas), namespace `E50`.
* Part B: auxiliary definitions, the section statements `S_…` (namespace `E50.Core`) and the
  proved assembly `coreR1'_of_sections`, `coreR1'_of_tasks`.  Report: `lit50/LEAN_BP_CORE_50.md`.
-/

/- ## Part M. Mertens' theorems (verbatim block) -/

namespace E50Mertens

/-! Mertens' three theorems in the qualitative forms used for Erdős 50: assembled from three
independently proved and verified files (mertens1, mertens2, mertens3). -/

section Mertens1


lemma m1_logfact_upper (N : ℕ) : Real.log (Nat.factorial N : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h : ((Nat.factorial N : ℕ) : ℝ) ≤ (N:ℝ)^N := by exact_mod_cast Nat.factorial_le_pow N
    calc Real.log (Nat.factorial N : ℝ) ≤ Real.log ((N:ℝ)^N) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) h
      _ = N * Real.log N := by rw [Real.log_pow]

lemma m1_logfact_lower (N : ℕ) : N * Real.log N - N ≤ Real.log (Nat.factorial N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h := Real.pow_div_factorial_le_exp (N:ℝ) (Nat.cast_nonneg N) N
    have hf : (0:ℝ) < Nat.factorial N := by exact_mod_cast Nat.factorial_pos N
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have h2 := Real.log_le_log (by positivity) h
    rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
    linarith

lemma m1_logfact_eq (N : ℕ) : Real.log (Nat.factorial N : ℝ) =
    ∑ p ∈ Nat.primesBelow (N+1), ((Nat.factorial N).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
  intro p hp
  rw [Nat.support_factorization] at hp
  have h1 := Nat.prime_of_mem_primeFactors hp
  have h2 := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.mem_primesBelow]
  exact ⟨Nat.lt_succ_of_le ((h1.dvd_factorial).1 h2), h1⟩

lemma m1_fact_ge {p : ℕ} (hp : p.Prime) (N : ℕ) : N / p ≤ (Nat.factorial N).factorization p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_le_self p N))]
    have h1 : 1 ∈ Finset.Ico 1 (N+1) := by simp; omega
    calc N / p = N / p^1 := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun i => N / p^i) (fun _ _ => Nat.zero_le _) h1

lemma m1_series : ∃ C : ℝ, ∀ N : ℕ,
    ∑ p ∈ Nat.primesBelow (N+1), Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) ≤ C := by
  have hs : Summable (fun n : ℕ => 4 * (n:ℝ) ^ (-(3/2:ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4
  refine ⟨∑' n : ℕ, 4 * (n:ℝ) ^ (-(3/2:ℝ)), fun N => ?_⟩
  calc _ ≤ ∑ p ∈ Nat.primesBelow (N+1), 4 * (p:ℝ) ^ (-(3/2:ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Nat.mem_primesBelow] at hp
        have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.2.two_le
        have hp0 : (0:ℝ) < p := by linarith
        have hl : Real.log p ≤ (p:ℝ)^(1/2:ℝ) / (1/2) :=
          Real.log_le_rpow_div hp0.le (by norm_num)
        have e : (p:ℝ)^(-(3/2:ℝ)) = (p:ℝ)^(1/2:ℝ) / (p:ℝ)^(2:ℝ) := by
          rw [← Real.rpow_sub hp0]; norm_num
        rw [e, Real.rpow_two]
        have hs0 : 0 ≤ (p:ℝ)^(1/2:ℝ) := Real.rpow_nonneg hp0.le _
        set s := (p:ℝ)^(1/2:ℝ)
        have hp1 : (0:ℝ) < p * (p - 1) := by nlinarith
        rw [div_le_iff₀ hp1]
        have : 4 * (s / (p:ℝ)^2) * (p * (p - 1)) = 4 * s * (p - 1) / p := by
          field_simp
        rw [this, le_div_iff₀ hp0]
        nlinarith
    _ ≤ ∑ n ∈ Finset.range (N+1), 4 * (n:ℝ) ^ (-(3/2:ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Nat.mem_primesBelow] at hp
          simpa using hp.1
        · intros; positivity
    _ ≤ _ := hs.sum_le_tsum _ (fun n _ => by positivity)

lemma m1_upper (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesBelow (N+1), Real.log p / p ≤ Real.log N + Real.log 4 := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hθ : ∑ p ∈ Nat.primesBelow (N+1), Real.log p ≤ Real.log 4 * N := by
    have := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    rwa [Chebyshev.theta_eq_sum_primesLE_log] at this
  have key : (N:ℝ) * ∑ p ∈ Nat.primesBelow (N+1), Real.log p / p
      - ∑ p ∈ Nat.primesBelow (N+1), Real.log p ≤ Real.log (Nat.factorial N : ℝ) := by
    rw [m1_logfact_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.2.pos
    have h1 : (N:ℝ) < p * (((N/p : ℕ):ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ N hp.2.pos
    have h2 : (((N/p:ℕ)):ℝ) ≤ ((Nat.factorial N).factorization p : ℝ) := by
      exact_mod_cast m1_fact_ge hp.2 N
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
    have h3 : (N:ℝ)/p - 1 ≤ ((Nat.factorial N).factorization p : ℝ) := by
      have : (N:ℝ)/p < ((N/p:ℕ):ℝ) + 1 := by rw [div_lt_iff₀ hp0]; linarith
      linarith
    calc (N:ℝ) * (Real.log p / p) - Real.log p = ((N:ℝ)/p - 1) * Real.log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hl
  have hu := m1_logfact_upper N
  have : (N:ℝ) * ∑ p ∈ Nat.primesBelow (N+1), Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNpos

lemma m1_lower (N : ℕ) (hN : 1 ≤ N) (C : ℝ)
    (hC : ∑ p ∈ Nat.primesBelow (N+1), Real.log p / ((p:ℝ) * ((p:ℝ) - 1)) ≤ C) :
    Real.log N - 1 - C ≤ ∑ p ∈ Nat.primesBelow (N+1), Real.log p / p := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have key : Real.log (Nat.factorial N : ℝ) ≤ (N:ℝ) * (∑ p ∈ Nat.primesBelow (N+1), Real.log p / p
      + ∑ p ∈ Nat.primesBelow (N+1), Real.log p / ((p:ℝ) * ((p:ℝ) - 1))) := by
    rw [m1_logfact_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    have h2p : (2:ℝ) ≤ p := by exact_mod_cast hp.2.two_le
    have hp1 : (p:ℝ) - 1 ≠ 0 := by intro h; linarith
    have hp0 : (p:ℝ) ≠ 0 := by intro h; linarith
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have h2 : ((Nat.factorial N).factorization p : ℝ) ≤ (N:ℝ)/((p:ℝ)-1) := by
      have h := Nat.factorization_factorial_le_div_pred hp.2 N
      have h' : (((Nat.factorial N).factorization p : ℕ) : ℝ) ≤ ((N/(p-1):ℕ):ℝ) := by
        exact_mod_cast h
      refine h'.trans ?_
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := p-1)
      rwa [Nat.cast_sub hp.2.one_le, Nat.cast_one] at this
    calc ((Nat.factorial N).factorization p : ℝ) * Real.log p
        ≤ (N:ℝ)/((p:ℝ)-1) * Real.log p := mul_le_mul_of_nonneg_right h2 hl
      _ = N * (Real.log p / p + Real.log p / (p*(p-1))) := by field_simp; ring
  have hl := m1_logfact_lower N
  have : (N:ℝ) * (Real.log N - 1 - C) ≤ N * ∑ p ∈ Nat.primesBelow (N+1), Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNpos

theorem mertens1 :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ C := by
  obtain ⟨C, hC⟩ := m1_series
  refine ⟨|C| + 1 + Real.log 2 + Real.log 4, fun x hx => ?_⟩
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hNpos : (0:ℝ) < ⌊x⌋₊ := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have hxN : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h1 : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log hNpos hNx
  have h2 : Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
    have : x ≤ ⌊x⌋₊ * 2 := by linarith
    calc Real.log x ≤ Real.log (⌊x⌋₊*2) := Real.log_le_log (by linarith) this
      _ = _ := Real.log_mul hNpos.ne' (by norm_num)
  have hu := m1_upper ⌊x⌋₊ hN
  have hl := m1_lower ⌊x⌋₊ hN C (hC _)
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have c1 := le_abs_self C
  have c2 := abs_nonneg C
  rw [abs_le]; constructor <;> linarith


end Mertens1

section Mertens2


open Filter

noncomputable def m2_A (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N+1), if n.Prime then Real.log (n:ℝ) / (n:ℝ) else 0
noncomputable def m2_S (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N+1), if n.Prime then (1:ℝ) / (n:ℝ) else 0
noncomputable def m2_l (m : ℕ) : ℝ := Real.log ((m:ℝ) + 2)
noncomputable def m2_w (m : ℕ) : ℝ := 1 / m2_l m - 1 / m2_l (m+1)

lemma m2_A_eq (N : ℕ) : ∑ p ∈ Nat.primesBelow (N+1), Real.log (p:ℝ) / (p:ℝ) = m2_A N := by
  simp [m2_A, Nat.primesBelow, Finset.sum_filter]

lemma m2_S_eq (N : ℕ) : ∑ p ∈ Nat.primesBelow (N+1), (1:ℝ) / (p:ℝ) = m2_S N := by
  simp [m2_S, Nat.primesBelow, Finset.sum_filter]

lemma m2_abel (N : ℕ) : m2_S N = m2_A N / Real.log (N:ℝ) +
    ∑ n ∈ Finset.range N, m2_A n * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1)) := by
  induction N with
  | zero => simp [m2_S, m2_A]
  | succ N ih =>
    have hS : m2_S (N+1) = m2_S N + (if (N+1).Prime then (1:ℝ)/((N+1:ℕ):ℝ) else 0) := by
      unfold m2_S; rw [Finset.sum_range_succ]
    have hA : m2_A (N+1) = m2_A N +
        (if (N+1).Prime then Real.log ((N+1:ℕ):ℝ)/((N+1:ℕ):ℝ) else 0) := by
      unfold m2_A; rw [Finset.sum_range_succ]
    rw [Finset.sum_range_succ, hS, ih]
    have hcast : ((N+1:ℕ):ℝ) = (N:ℝ)+1 := by push_cast; ring
    by_cases hp : (N+1).Prime
    · have h1 : (1:ℝ) < (N:ℝ)+1 := by rw [← hcast]; exact_mod_cast hp.one_lt
      have hl : Real.log ((N:ℝ)+1) ≠ 0 := (Real.log_pos h1).ne'
      have hpos : (N:ℝ)+1 ≠ 0 := by positivity
      rw [hA, if_pos hp, if_pos hp, hcast]
      field_simp
      ring
    · rw [hA, if_neg hp, if_neg hp, hcast]
      ring

lemma m2_key (l l' : ℝ) (hl : 0 < l) (hll : l ≤ l') (hd : l' - l ≤ 1) :
    l * (1/l - 1/l') ≤ Real.log l' - Real.log l ∧
    (Real.log l' - Real.log l) - l * (1/l - 1/l') ≤ 1/l - 1/l' ∧
    Real.log l' - Real.log l ≤ 1/l := by
  have hl' : 0 < l' := lt_of_lt_of_le hl hll
  have hw : 0 ≤ 1/l - 1/l' := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hl hll
  have e1 : Real.log l' - Real.log l = Real.log (l'/l) := by
    rw [Real.log_div hl'.ne' hl.ne']
  have e2 : Real.log l - Real.log l' = Real.log (l/l') := by
    rw [Real.log_div hl.ne' hl'.ne']
  have h1 : Real.log (l'/l) ≤ l'/l - 1 := Real.log_le_sub_one_of_pos (div_pos hl' hl)
  have h2 : Real.log (l/l') ≤ l/l' - 1 := Real.log_le_sub_one_of_pos (div_pos hl hl')
  have ht : l * (1/l - 1/l') = 1 - l/l' := by field_simp
  have hq : l'/l - 1 - (1 - l/l') = (l' - l) * (1/l - 1/l') := by field_simp
  have hq2 : l'/l - 1 = (l' - l) * (1/l) := by field_simp
  have hinv : 0 ≤ 1/l := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]; linarith
  · rw [ht]; nlinarith [mul_le_mul_of_nonneg_right hd hw]
  · nlinarith [mul_le_mul_of_nonneg_right hd hinv]

lemma m2_log_step (y : ℝ) (hy : 1 ≤ y) : Real.log (y+1) - Real.log y ≤ 1 := by
  have hy0 : 0 < y := by linarith
  rw [← Real.log_div (by linarith) hy0.ne']
  have := Real.log_le_sub_one_of_pos (show 0 < (y+1)/y from by positivity)
  have h2 : (y+1)/y - 1 ≤ 1 := by
    rw [div_sub_one hy0.ne', div_le_one hy0]; linarith
  linarith

lemma m2_l_pos (m : ℕ) : 0 < m2_l m := by
  unfold m2_l; apply Real.log_pos
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma m2_l_mono (m : ℕ) : m2_l m ≤ m2_l (m+1) := by
  unfold m2_l
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  apply Real.log_le_log (by positivity); push_cast; linarith

lemma m2_l_step (m : ℕ) : m2_l (m+1) - m2_l m ≤ 1 := by
  unfold m2_l
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have := m2_log_step ((m:ℝ)+2) (by linarith)
  push_cast
  rw [show (m:ℝ)+1+2 = (m:ℝ)+2+1 by ring]
  exact this

lemma m2_w_nonneg (m : ℕ) : 0 ≤ m2_w m := by
  unfold m2_w; rw [sub_nonneg]
  exact one_div_le_one_div_of_le (m2_l_pos m) (m2_l_mono m)

lemma m2_w_sum (M : ℕ) : ∑ m ∈ Finset.range M, m2_w m = 1 / m2_l 0 - 1 / m2_l M :=
  Finset.sum_range_sub' (fun m => 1 / m2_l m) M

lemma m2_w_summable : Summable m2_w := by
  apply summable_of_sum_range_le (c := 1 / m2_l 0) m2_w_nonneg
  intro M; rw [m2_w_sum]
  have : 0 ≤ 1 / m2_l M := by have := m2_l_pos M; positivity
  linarith

noncomputable def m2_b (m : ℕ) : ℝ :=
  m2_A (m+2) * m2_w m - (Real.log (m2_l (m+1)) - Real.log (m2_l m))

lemma m2_b_bound (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → |m2_A N - Real.log (N:ℝ)| ≤ C) (m : ℕ) :
    |m2_b m| ≤ (C + 1) * m2_w m := by
  obtain ⟨k1, k2, -⟩ := m2_key (m2_l m) (m2_l (m+1)) (m2_l_pos m) (m2_l_mono m) (m2_l_step m)
  have hw := m2_w_nonneg m
  have hR := hC (m+2) (by omega)
  have hcast : Real.log ((m+2:ℕ):ℝ) = m2_l m := by unfold m2_l; push_cast; rfl
  rw [hcast] at hR
  have k1' : m2_l m * m2_w m ≤ Real.log (m2_l (m+1)) - Real.log (m2_l m) := k1
  have k2' : (Real.log (m2_l (m+1)) - Real.log (m2_l m)) - m2_l m * m2_w m ≤ m2_w m := k2
  have hR' := abs_le.mp hR
  have p1 := mul_le_mul_of_nonneg_right hR'.2 hw
  have p2 := mul_le_mul_of_nonneg_right hR'.1 hw
  unfold m2_b
  rw [abs_le]
  constructor <;> nlinarith

lemma m2_b_summable (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → |m2_A N - Real.log (N:ℝ)| ≤ C) :
    Summable m2_b :=
  Summable.of_norm_bounded (m2_w_summable.mul_left (C+1))
    (fun m => by simpa [Real.norm_eq_abs] using m2_b_bound C hC m)

lemma m2_l_tendsto : Tendsto m2_l atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

lemma m2_main (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → |m2_A N - Real.log (N:ℝ)| ≤ C) :
    Tendsto (fun N : ℕ => m2_S N - Real.log (Real.log (N:ℝ))) atTop
      (nhds (1 + ∑' m, m2_b m - Real.log (m2_l 0))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have hb := (m2_b_summable C hC).hasSum.tendsto_sum_nat
  have hcast : ∀ M : ℕ, Real.log ((M+2:ℕ):ℝ) = m2_l M := by
    intro M; unfold m2_l; push_cast; rfl
  have hR : Tendsto (fun M : ℕ => m2_A (M+2) / m2_l M) atTop (nhds 1) := by
    have h0 : Tendsto (fun M : ℕ => (m2_A (M+2) - m2_l M) / m2_l M) atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun M => C / m2_l M) (fun M => ?_)
        (tendsto_const_nhds.div_atTop m2_l_tendsto)
      have := hC (M+2) (by omega)
      rw [hcast] at this
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (m2_l_pos M)]
      exact div_le_div_of_nonneg_right this (m2_l_pos M).le
    have := h0.const_add 1
    rw [add_zero] at this
    refine this.congr (fun M => ?_)
    have := (m2_l_pos M).ne'
    field_simp
    ring
  have := (hR.add hb).sub_const (Real.log (m2_l 0))
  refine this.congr (fun M => ?_)
  have hsum : ∑ n ∈ Finset.range (M+2), m2_A n * (1 / Real.log (n:ℝ) - 1 / Real.log ((n:ℝ)+1))
      = ∑ m ∈ Finset.range M, m2_A (m+2) * m2_w m := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : m2_A 0 = 0 := by simp [m2_A]
    have h1 : m2_A 1 = 0 := by simp [m2_A, Finset.sum_range_succ]
    simp only [h0, h1, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro m _
    have e1 : ((m+1+1:ℕ):ℝ) = (m:ℝ)+2 := by push_cast; ring
    have e2 : ((m:ℝ)+2)+1 = ((m+1:ℕ):ℝ)+2 := by push_cast; ring
    simp only [m2_w, m2_l]
    rw [e1, e2]
  have hd : ∑ m ∈ Finset.range M, (Real.log (m2_l (m+1)) - Real.log (m2_l m))
      = Real.log (m2_l M) - Real.log (m2_l 0) :=
    Finset.sum_range_sub (fun m => Real.log (m2_l m)) M
  have hsplit : ∑ m ∈ Finset.range M, m2_A (m+2) * m2_w m
      = ∑ m ∈ Finset.range M, m2_b m + ∑ m ∈ Finset.range M, (Real.log (m2_l (m+1)) - Real.log (m2_l m)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _; unfold m2_b; ring
  rw [m2_abel (M+2), hsum, hsplit, hd, hcast]
  ring

lemma m2_floor (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊:ℝ)) ∧
    Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊:ℝ)) ≤ (Real.log (⌊x⌋₊:ℝ))⁻¹ := by
  have hN2' : 2 ≤ ⌊x⌋₊ := Nat.le_floor (α := ℝ) (by exact_mod_cast hx)
  have hN2 : (2:ℝ) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast hN2'
  have hNx : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < (⌊x⌋₊:ℝ) + 1 := Nat.lt_floor_add_one x
  have hl : 0 < Real.log (⌊x⌋₊:ℝ) := Real.log_pos (by linarith)
  have h1 : Real.log (⌊x⌋₊:ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hNx
  have h2 : Real.log x ≤ Real.log ((⌊x⌋₊:ℝ)+1) := Real.log_le_log (by linarith) hxN.le
  have h3 : Real.log ((⌊x⌋₊:ℝ)+1) - Real.log (⌊x⌋₊:ℝ) ≤ 1 := m2_log_step _ (by linarith)
  obtain ⟨-, -, k3⟩ := m2_key _ _ hl (h1.trans h2) h3
  have a1 : Real.log (Real.log (⌊x⌋₊:ℝ)) ≤ Real.log (Real.log x) := Real.log_le_log hl h1
  have a2 : Real.log (Real.log x) ≤ Real.log (Real.log ((⌊x⌋₊:ℝ)+1)) :=
    Real.log_le_log (hl.trans_le h1) h2
  rw [one_div] at k3
  constructor <;> linarith

/-- Mertens' second theorem, qualitative: given the first theorem in bounded form, the sum of
`1 / p` over primes `p ≤ x` minus `log log x` has a limit. -/
theorem mertens2
    (h1 : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ C) :
    ∃ b : ℝ, Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x))
      Filter.atTop (nhds b) := by
  obtain ⟨C, hC⟩ := h1
  have hC' : ∀ N : ℕ, 1 ≤ N → |m2_A N - Real.log (N:ℝ)| ≤ C := by
    intro N hN
    have := hC (N:ℝ) (by exact_mod_cast hN)
    rwa [Nat.floor_natCast, m2_A_eq] at this
  refine ⟨1 + ∑' m, m2_b m - Real.log (m2_l 0), ?_⟩
  have hF := (m2_main C hC').comp (tendsto_nat_floor_atTop (α := ℝ))
  have hg : Tendsto (fun x : ℝ => Real.log (Real.log (⌊x⌋₊:ℝ)) - Real.log (Real.log x))
      atTop (nhds 0) := by
    have hlo : Tendsto (fun x : ℝ => -(Real.log (⌊x⌋₊:ℝ))⁻¹) atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ)))))
      simpa using this.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2:ℝ)] with x hx
      have := (m2_floor x hx).2
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (2:ℝ)] with x hx
      have := (m2_floor x hx).1
      linarith
  have := hF.add hg
  rw [add_zero] at this
  refine this.congr (fun x => ?_)
  simp only [Function.comp]
  rw [m2_S_eq]
  ring


end Mertens2

section Mertens3


noncomputable def m3_f (n : ℕ) : ℝ :=
  if n.Prime then -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0

lemma m3_f_nonneg (n : ℕ) : 0 ≤ m3_f n := by
  unfold m3_f
  split_ifs with hp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have ht : 0 < 1 / (n : ℝ) := by positivity
    have ht1 : 1 / (n : ℝ) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num) h2
    have := Real.log_le_sub_one_of_pos (x := 1 - 1 / (n : ℝ)) (by linarith)
    linarith
  · exact le_refl _

lemma m3_f_le (n : ℕ) : m3_f n ≤ 2 * (1 / (n : ℝ) ^ 2) := by
  unfold m3_f
  split_ifs with hp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    set t : ℝ := 1 / (n : ℝ) with ht_def
    have ht : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num) h2
    have hsq : 1 / (n : ℝ) ^ 2 = t ^ 2 := by rw [ht_def]; ring
    rw [hsq]
    have hl := Real.one_sub_inv_le_log_of_pos (x := 1 - t) (by linarith)
    have hinv : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0:ℝ) ≤ 1 - 2 * t)]
    linarith
  · positivity

lemma m3_summable : Summable m3_f := by
  refine Summable.of_nonneg_of_le m3_f_nonneg m3_f_le ?_
  have := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  exact this.mul_left 2

lemma m3_sum_eq (n : ℕ) :
    ∑ p ∈ Nat.primesBelow n, (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))
      = ∑ i ∈ Finset.range n, m3_f i := by
  unfold Nat.primesBelow
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold m3_f
  split_ifs <;> rfl

lemma m3_tendsto_H : Filter.Tendsto
    (fun z : ℝ => ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ)))
    Filter.atTop (nhds (∑' n, m3_f n)) := by
  simp_rw [m3_sum_eq]
  exact m3_summable.hasSum.tendsto_sum_nat.comp
    (Filter.tendsto_atTop_mono (fun z : ℝ => Nat.le_succ ⌊z⌋₊) tendsto_nat_floor_atTop)

lemma m3_eq (z : ℝ) (hz : 3 ≤ z) :
    (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - 1 / (p : ℝ))) * Real.log z
      = Real.exp (-((∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 : ℝ) / (p : ℝ)) - Real.log (Real.log z))
        - ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hpos : ∀ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp' := (Nat.mem_primesBelow).1 hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have h1 : -((∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 : ℝ) / (p : ℝ)) - Real.log (Real.log z))
        - ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (-Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))
      = Real.log (Real.log z) + ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), Real.log (1 - 1 / (p : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [h1, Real.exp_add, Real.exp_log hlz, Real.exp_sum, mul_comm]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [Real.exp_log (hpos p hp)]

theorem mertens3
    (h2 : ∃ b : ℝ, Filter.Tendsto
      (fun x : ℝ => (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x))
      Filter.atTop (nhds b)) :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
      (fun z : ℝ => (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - 1 / (p : ℝ))) * Real.log z)
      Filter.atTop (nhds c) := by
  obtain ⟨b, hb⟩ := h2
  refine ⟨Real.exp (-b - ∑' n, m3_f n), Real.exp_pos _, ?_⟩
  have hlim := (Real.continuous_exp.tendsto _).comp ((hb.neg).sub m3_tendsto_H)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with z hz
  rw [m3_eq z hz]
  rfl


end Mertens3

/-- Mertens' third theorem, qualitative: `∏_{p ≤ z} (1 - 1/p) · log z` tends to a positive limit. -/
theorem mertens3_unconditional :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
      (fun z : ℝ => (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - 1 / (p : ℝ))) * Real.log z)
      Filter.atTop (nhds c) :=
  mertens3 (mertens2 mertens1)

end E50Mertens

/- ## Part A. Preamble (verbatim blocks of E50Stmt.lean) -/

open Real Set
open scoped Classical

namespace E50

/- ## Part 0 objects over the real primes -/

/-- `λ(t) = −log(1 − 1/t)` for real `t` (used at primes and at the real variable of the
compensator). -/
noncomputable def lam (t : ℝ) : ℝ := -log (1 - 1 / t)

/-- `φ(D) = ∏_{p ∈ D} (p − 1)`; `φ(∅) = 1`. -/
noncomputable def phiD (D : Finset ℕ) : ℝ := ∏ p ∈ D, ((p : ℝ) - 1)

/-- `a_D = Σ_{p ∈ D} λ(p)`; `a_∅ = 0`. -/
noncomputable def atomPos (D : Finset ℕ) : ℝ := ∑ p ∈ D, lam p

/-- `𝒫_z = 𝒫 ∩ [2, z]`: the primes `p ≤ z` (`z` real). -/
noncomputable def primesUpTo (z : ℝ) : Finset ℕ := Nat.primesBelow (⌊z⌋₊ + 1)

/-- The primes `p < t` (`t` real): the possible elements of a source `D′` of a hit at `t`. -/
noncomputable def primesLt (t : ℝ) : Finset ℕ := Nat.primesBelow ⌈t⌉₊

/-- `M(z) = ∏_{p ≤ z} (1 − 1/p)`. -/
noncomputable def mertensM (z : ℝ) : ℝ := ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ))

/-- `ν_z(S) = Σ_{D ⊂ 𝒫_z, a_D ∈ S} M(z)/φ(D)`, the law of `Σ_{p ≤ z} ξ_p λ(p)`. -/
noncomputable def nu (z : ℝ) (S : Set ℝ) : ℝ :=
  ∑ D ∈ (primesUpTo z).powerset, if atomPos D ∈ S then mertensM z / phiD D else 0

/-- `g_t^ℰ(B)` (I.§2.1) for the deterministic rule `ℰ = {φ(H) ≥ Φ}`: sum over the sources
`D′ ⊂ 𝒫 ∩ [2, t)` of the hit `H = D′ ∪ {t}` with `φ(H) = φ(D′)(t − 1) ≥ Φ` and
`a_H = a_{D′} + λ(t) ∈ B`, of `1/φ(H)`.  Both rules used (`el_u`, `SL_u^𝒲`) have this form. -/
noncomputable def g (Φ t : ℝ) (B : Set ℝ) : ℝ :=
  ∑ D ∈ (primesLt t).powerset,
    if Φ ≤ phiD D * (t - 1) ∧ atomPos D + lam t ∈ B then 1 / (phiD D * (t - 1)) else 0

/-- Realised hit mass `c^ℰ(B) = M(Z) Σ_{p prime, 31 ≤ p ≤ T} g_p^ℰ(B)` (rule `φ(H) ≥ Φ`, hit primes
up to `T`).  The prime `p = 31` is included, as in REALPRIMES rev. 4 §2.1 ("31 ≤ t ≤ B′"); Part I
has `31 < t` (the same almost surely for Poisson primes).  For the real primes `p = 31` contributes
nothing once `Φ > φ(𝒫 ∩ [2, 31)) · 30 ≈ 3·10^{10}`, so the choice is immaterial (audit C2). -/
noncomputable def hitMass (Φ Z T : ℝ) (B : Set ℝ) : ℝ :=
  mertensM Z * ∑ p ∈ primesUpTo T with 31 ≤ p, g Φ p B

/-- Compensator `A^ℰ(B) = M(Z) ∫_{31}^{T} g_t^ℰ(B) dt / log t` (a genuine Lebesgue integral for
every window used: `integrand_intervalIntegrable` below). -/
noncomputable def comp (Φ Z T : ℝ) (B : Set ℝ) : ℝ :=
  mertensM Z * ∫ t in (31 : ℝ)..T, g Φ t B / log t

/-- Excess `X^ℰ = c^ℰ − A^ℰ` (same `t`-range `[31, T]` for both, as for `el`). -/
noncomputable def excess (Φ Z T : ℝ) (B : Set ℝ) : ℝ := hitMass Φ Z T B - comp Φ Z T B

/- ## Scales, levels, thresholds, windows -/

/-- Discrete level `Z_j = e^j`. -/
noncomputable def level (j : ℕ) : ℝ := exp j

/-- `ϑ₀ = 7/10`; `B′ = Z^{ϑ₀}`. -/
noncomputable def Bp (Z : ℝ) : ℝ := Z ^ (0.7 : ℝ)

/-- Amendment A1: `B′₊ = Z^{0.7} + (log Z)^3` (upper end of the SL compensator). -/
noncomputable def BpPlus (Z : ℝ) : ℝ := Z ^ (0.7 : ℝ) + log Z ^ 3

/-- Threshold of `el_u`: `φ(H) ≥ Z/(log Z)^2`. -/
noncomputable def PhiEl (Z : ℝ) : ℝ := Z / log Z ^ 2

/-- `V*(u) = 3 log Z / log log Z`, `Z = 1/u`. -/
noncomputable def Vstar (u : ℝ) : ℝ := 3 * log u⁻¹ / log (log u⁻¹)

/-- The four intervals with endpoints `s ≤ t` (closed, half-open, open); `|I| = t − s`. -/
def ivls (s t : ℝ) : Set (Set ℝ) := {Icc s t, Ico s t, Ioc s t, Ioo s t}

/- Windows (I.§3): `I ∈ 𝒲_c(u)` about `y` means `I` is an interval with endpoints `s, t` (any of the
four types), `I ⊂ (y − cu, y + cu)` and `u/K ≤ |I| ≤ 2cu`, `K = 100`.  `c = 24`: `𝒲_24(u)` (length
`≤ 48u`); `c = 4`: `𝒲(u, y)` of REALPRIMES §2.1 (length `≤ 8u`).  Written out (curried) below. -/

/-- `I⁺`: the closed interval concentric with `[s, t]` of length `1.1 (t − s)`. -/
def Iplus (s t : ℝ) : Set ℝ := Icc (s - (t - s) / 20) (t + (t - s) / 20)

/- ## (H-SL^U′): (H-SL^U) with amendment A1 and the density premise -/

/-- Density premise of (H-SL^U′) at a window with centre `c` and scale `u`: for every `v ∈ [u, 1/30]`
and every interval `J` (any type) inside `(c − 20v, c + 20v)` with `v/100 ≤ |J| ≤ 40v`,
`ν_{1/v}(J) ≤ D |J|`.  The constant `20` is the largest for which this follows from (P1) at a point
`y₀` for every window of `𝒲(u, y₀)`: the centre lies within `4u ≤ 4v` of `y₀`, so
`J ⊂ (y₀ − 24v, y₀ + 24v)` and `J ∈ 𝒲_24(v)` (see `HSLat_of_HSLU'`). -/
def DensBound (D u c : ℝ) : Prop :=
  ∀ v : ℝ, u ≤ v → v ≤ 1 / 30 → ∀ s t : ℝ, ∀ J ∈ ivls s t,
    J ⊆ Ioo (c - 20 * v) (c + 20 * v) → v / 100 ≤ t - s → t - s ≤ 40 * v → nu v⁻¹ J ≤ D * (t - s)

/-- **(H-SL^U′)** (revision 2 of H1).  For `R′ = [1/m, m]` and every density bound `D` there are
`a₀`, `u₅ > 0` such that for all `u ∈ (0, u₅)`, every closed window `[x, y] ⊂ R′` with
`u/100 ≤ |I| ≤ 8u` satisfying `DensBound D u ((x + y)/2)`, and every integer
`𝒲 ∈ [a₀ log Z, V*(u) log Z]`: the inequality of (H-SL) with additive term `|I|/log Z` and A1.
This is §2.4 Remark (iii) with the density premise made explicit (audit S1).  Closed windows suffice:
`hitMass_mono`. -/
def HSLU' : Prop :=
  ∀ m : ℝ, 1 ≤ m → ∀ D : ℝ, ∃ a₀ u₅ : ℝ, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ →
    ∀ x y : ℝ, m⁻¹ ≤ x → y ≤ m → u / 100 ≤ y - x → y - x ≤ 8 * u →
    DensBound D u ((x + y) / 2) →
    ∀ W : ℤ, a₀ * log u⁻¹ ≤ W → W ≤ Vstar u * log u⁻¹ →
      hitMass (exp W) u⁻¹ (Bp u⁻¹) (Icc x y) ≤
        2 * comp (exp W) u⁻¹ (BpPlus u⁻¹) (Iplus x y) + (y - x) / log u⁻¹

/-- Revision 1 of H1 (superseded): (H-SL^U) with A1 at every window of `[1/m, m]`. -/
def HSLU : Prop :=
  ∀ m : ℝ, 1 ≤ m → ∃ a₀ u₅ : ℝ, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ →
    ∀ x y : ℝ, m⁻¹ ≤ x → y ≤ m → u / 100 ≤ y - x → y - x ≤ 8 * u →
    ∀ W : ℤ, a₀ * log u⁻¹ ≤ W → W ≤ Vstar u * log u⁻¹ →
      hitMass (exp W) u⁻¹ (Bp u⁻¹) (Icc x y) ≤
        2 * comp (exp W) u⁻¹ (BpPlus u⁻¹) (Iplus x y) + (y - x) / log u⁻¹

/-- (H-SL^U′) is weaker than revision 1's (H-SL^U). -/
theorem HSLU'_of_HSLU (h : HSLU) : HSLU' := by
  intro m hm D
  obtain ⟨a₀, u₅, hu₅, H⟩ := h m hm
  exact ⟨a₀, u₅, hu₅, fun u hu hu' x y hx hy h1 h2 _ W hW1 hW2 => H u hu hu' x y hx hy h1 h2 W hW1 hW2⟩

/- ## (H-exc^U_w) (unchanged) -/

/-- Premise (S): `|y′ − a_C| ≥ 1/(j₀ φ(C)(1 + log φ(C)))` for every finite set of primes `C`
(`∅` included) with `φ(C) ≤ e^{1.9 j₀}`. -/
def PremS (j₀ : ℕ) (y : ℝ) : Prop :=
  ∀ C : Finset ℕ, (∀ p ∈ C, p.Prime) → phiD C ≤ exp (1.9 * j₀) →
    1 / (j₀ * phiD C * (1 + log (phiD C))) ≤ |y - atomPos C|

/-- Premise (A): every atom of `ν_{e^j}` within `24 u_j` of `y′` has weight `≤ ε u_j / 2`. -/
def PremA (ε : ℝ) (j : ℕ) (y : ℝ) : Prop :=
  ∀ x : ℝ, |x - y| < 24 * (level j)⁻¹ → nu (level j) {x} ≤ ε * (level j)⁻¹ / 2

/-- Premise (D): `|ν_{e^j}(J) − L₀|J|| ≤ δ L₀ |J|` for every `J ∈ 𝒲_24(u_j)` about `y′`. -/
def PremD (δ : ℝ) (L₀ : ℚ) (j : ℕ) (y : ℝ) : Prop :=
  ∀ s t : ℝ, ∀ J ∈ ivls s t, J ⊆ Ioo (y - 24 * (level j)⁻¹) (y + 24 * (level j)⁻¹) →
    (level j)⁻¹ / 100 ≤ t - s → t - s ≤ 48 * (level j)⁻¹ →
    |nu (level j) J - L₀ * (t - s)| ≤ δ * L₀ * (t - s)

/-- Premises (B) and (X) for every `I ∈ 𝒲(u_j, y′)`, rule `el_j`:
`A^{el_j}(I) ≤ 0.75 L₀ |I|` and `X^{el_j}(I) ≥ τ L₀ |I|`. -/
def PremBX (τ L₀ : ℚ) (j : ℕ) (y : ℝ) : Prop :=
  ∀ s t : ℝ, ∀ I ∈ ivls s t, I ⊆ Ioo (y - 4 * (level j)⁻¹) (y + 4 * (level j)⁻¹) →
    (level j)⁻¹ / 100 ≤ t - s → t - s ≤ 8 * (level j)⁻¹ →
    comp (PhiEl (level j)) (level j) (Bp (level j)) I ≤ 0.75 * L₀ * (t - s) ∧
    τ * L₀ * (t - s) ≤ excess (PhiEl (level j)) (level j) (Bp (level j)) I

/-- **(H-exc^U_w)**, REALPRIMES_50 §2.4.  Quantifiers: `∀ R ∀ τ ∃ δ ∀ L₀ ∃ ε ∃ j₁`, then "for no
`j₀ ≥ j₁` and `y′ ∈ R`".  `τ`, `L₀` rational as in the paper; `R = [1/m, m]`.  The chain `𝒞_{y′}`
named in the paper occurs in none of (S), (A), (D), (B), (X) and is therefore omitted. -/
def HexcUw : Prop :=
  ∀ m : ℝ, 1 ≤ m → ∀ τ : ℚ, 0 < τ → τ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ L₀ : ℚ, 0 < L₀ →
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ j₁ : ℕ, ∀ j₀ : ℕ, j₁ ≤ j₀ → ∀ y : ℝ, m⁻¹ ≤ y → y ≤ m →
      ¬ (PremS j₀ y ∧ ∀ j : ℕ, j₀ ≤ j → j ≤ 2 * j₀ →
          PremA ε j y ∧ PremD δ L₀ j y ∧ PremBX τ L₀ j y)

/- ## Prime-number inputs (unchanged) -/

/-- Short intervals, upper bound only, at some exponent `β < 4/7 = 2 − 1/ϑ₀` (Claim D needs
`ϑ₀(2 − β) > 1`): `π(x + h) − π(x) ≤ (1 + ε) h / log x` for `x^β ≤ h ≤ 3 x^β`, `x ≥ x₀(ε)`.
Implied by Guth–Maynard Cor. 1.3 (`y ∈ [x^{17/30+ε}, x^{0.99}]`) with `β = 0.57`. -/
def ShortPNT : Prop :=
  ∃ β : ℝ, β < 4 / 7 ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x h : ℝ, x₀ ≤ x → x ^ β ≤ h → h ≤ 3 * x ^ β →
    (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤ (1 + ε) * h / log x

/-- Mertens' third theorem, qualitative: `M(z) log z → c > 0` (`c = e^{−γ}`; not in Mathlib v4.33.1).
It replaces the explicit Rosser–Schoenfeld input of REALPRIMES_50 §1; that it suffices for R1 after
re-proving Lemma P, Lemma 6′ and Cor. 8′ with `1 + o(1)` in place of `1 + 11/(θ log Z)` is the
assessment of the audit REVIEW15 Part 5 (not machine-checked).  Chebyshev's bound, the other prime
input, is in Mathlib (`Chebyshev.pi_le_log4_mul_div`). -/
def PrimeBounds : Prop :=
  ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun z : ℝ => mertensM z * log z) Filter.atTop (nhds c)

/-- The explicit Mertens input REALPRIMES_50 §1 cites ("Rosser–Schoenfeld 1962, Thm 7, read in three
citing papers").  Its constants have NOT been checked against the original; it is used nowhere. -/
def PrimeBoundsRS : Prop :=
  ∀ W Z : ℝ, 285 ≤ W → W ≤ Z →
    |log (mertensM Z * log Z / (mertensM W * log W))| ≤ 1.1 / log W ^ 2

/- ## The interface of Theorem R1 -/

/-- (P1) and (P2) at `y` with density `L` (Lemma 1′ (a±), (b) of Part I) at the natural level
`z = 1/v` only (audit C3): Lemma 1′ gives every `z ≥ 1/v`, and the proof of R1 (Lemma P steps 2, 4,
Claim D cases (α), (β), (γ), R1(i), (iii)) and Proposition U_w use only `z = 1/v`. -/
def TransferAt (y L : ℝ) : Prop :=
  ∀ κ > (0 : ℝ), ∃ v₀ > (0 : ℝ), ∀ v : ℝ, 0 < v → v < v₀ →
    (∀ x : ℝ, |x - y| < 24 * v → nu v⁻¹ {x} ≤ κ * v) ∧
    ∀ s t : ℝ, ∀ J ∈ ivls s t, J ⊆ Ioo (y - 24 * v) (y + 24 * v) → v / 100 ≤ t - s →
      t - s ≤ 48 * v → |nu v⁻¹ J - L * (t - s)| ≤ κ * (t - s)

/-- The pointwise **(H-SL)** of REALPRIMES §2.2 at `y` (with `L = F′(y)`) and amendment A1: there are
`a₀`, `u₅ > 0` such that for all `u < u₅`, all `I ∈ 𝒲(u, y)` (any interval type) and all integers
`𝒲 ∈ [a₀ log Z, V*(u) log Z]`: `c^{SL}(I) ≤ 2 A^{SL}(I⁺) + L |I| log log Z / log Z`. -/
def HSLat (y L : ℝ) : Prop :=
  ∃ a₀ u₅ : ℝ, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ →
    ∀ s t : ℝ, ∀ I ∈ ivls s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
    ∀ W : ℤ, a₀ * log u⁻¹ ≤ W → W ≤ Vstar u * log u⁻¹ →
      hitMass (exp W) u⁻¹ (Bp u⁻¹) I ≤
        2 * comp (exp W) u⁻¹ (BpPlus u⁻¹) (Iplus s t) + L * (t - s) * log (log u⁻¹) / log u⁻¹

/-- Conclusion of Theorem R1 (ii), (iii) at the levels `Z = e^j`, in the form Proposition U_w uses:
`A^{el}(I) ≤ 0.7 L |I|` (R1(ii) gives `(ϑ₀ − c(a′)/2) L |I|`) and `X^{el}(I) ≥ c L |I|`, `c = c(a′)/2`. -/
def R1Concl (y L : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ j₁ : ℕ, ∀ j ≥ j₁,
    ∀ s t : ℝ, ∀ I ∈ ivls s t, I ⊆ Ioo (y - 4 * (level j)⁻¹) (y + 4 * (level j)⁻¹) →
      (level j)⁻¹ / 100 ≤ t - s → t - s ≤ 8 * (level j)⁻¹ →
      comp (PhiEl (level j)) (level j) (Bp (level j)) I ≤ 0.7 * L * (t - s) ∧
      c * L * (t - s) ≤ excess (PhiEl (level j)) (level j) (Bp (level j)) I

/-- **Theorem R1** for the real primes (REALPRIMES §2.2–2.3; uses Part I §4–§9, Claim D, Lemma R) with
the pointwise hypothesis (H-SL) at `y`, as in the paper, and the transfer bounds in place of
flatness.  Statement only; proved on paper, not in Lean. -/
def CoreR1 : Prop :=
  ShortPNT → PrimeBounds → ∀ y L : ℝ, 0 < y → 0 < L → TransferAt y L → HSLat y L → R1Concl y L

/- ## Sanity lemmas (revision 1, all proved) -/

lemma one_le_of_mem_primesUpTo {z : ℝ} {p : ℕ} (hp : p ∈ primesUpTo z) : (2 : ℝ) ≤ p := by
  have := Nat.prime_of_mem_primesBelow hp
  exact_mod_cast this.two_le

/-- `ν_z` is a probability measure: total mass `1` (checks the normalisation `M(z)/φ(D)`). -/
theorem nu_univ (z : ℝ) : nu z univ = 1 := by
  unfold nu
  simp only [mem_univ, if_true]
  have key : ∑ D ∈ (primesUpTo z).powerset, (1 / phiD D) =
      ∏ p ∈ primesUpTo z, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun D _ => ?_
    unfold phiD
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  have h1 : ∑ D ∈ (primesUpTo z).powerset, mertensM z / phiD D =
      mertensM z * ∑ D ∈ (primesUpTo z).powerset, (1 / phiD D) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => by ring
  rw [h1, key]
  unfold mertensM
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp => ?_
  have h2 := one_le_of_mem_primesUpTo hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- `e^{−a_D} = ∏_{p∈D} (1 − 1/p)`: the atom `a_D` is `−log(φ(d)/d)` for `d = ∏ D`. -/
theorem exp_neg_atomPos (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    exp (-atomPos D) = ∏ p ∈ D, (1 - 1 / (p : ℝ)) := by
  unfold atomPos lam
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hD p hp).two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  rw [neg_neg, Real.exp_log hpos]

/-- The same, as a totient ratio: `e^{−a_D} = φ(d)/d` for `d = ∏_{p∈D} p` (`D` a set of primes). -/
theorem exp_neg_atomPos_eq_totient (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    exp (-atomPos D) = (Nat.totient (∏ p ∈ D, p) : ℝ) / (∏ p ∈ D, p : ℕ) := by
  rw [exp_neg_atomPos D hD]
  have hpf : (∏ p ∈ D, p).primeFactors = D := Nat.primeFactors_prod hD
  have hne : (∏ p ∈ D, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hD p hp).ne_zero
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors (∏ p ∈ D, p))
  push_cast at h
  rw [h, hpf]
  have hne' : ((∏ p ∈ D, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hne
  push_cast at hne' ⊢
  field_simp

/-- `el` at level `e^j`: threshold `e^j / j^2` and hit range `e^{0.7 j}`. -/
theorem PhiEl_level (j : ℕ) : PhiEl (level j) = exp j / (j : ℝ) ^ 2 := by
  simp [PhiEl, level, Real.log_exp]

theorem Bp_level (j : ℕ) : Bp (level j) = exp (0.7 * j) := by
  rw [Bp, level, ← Real.exp_mul]; ring_nf

/-- Membership in `𝒫_z` is `p ≤ z` (`z ≥ 0`). -/
theorem mem_primesUpTo {z : ℝ} (hz : 0 ≤ z) {p : ℕ} : p ∈ primesUpTo z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  unfold primesUpTo
  rw [Nat.mem_primesBelow, Nat.lt_succ_iff, Nat.le_floor_iff hz, and_comm]

/-- The last-prime identity (Lemma 2, second form) for one prime `p ≤ Z`: `M(Z) g_p(B)` is the
`ν_Z`-mass of the atoms `D ⊂ 𝒫_Z` in `B` with largest prime `p` and `φ(D) ≥ Φ`
(checks that `g` enumerates exactly the hits `D′ ∪ {p}`). -/
theorem hit_identity (Φ Z : ℝ) (p : ℕ) (hp : p.Prime) (hpZ : (p : ℝ) ≤ Z) (B : Set ℝ) :
    mertensM Z * g Φ p B =
      ∑ D ∈ (primesUpTo Z).powerset with (p ∈ D ∧ ∀ q ∈ D, q ≤ p),
        if Φ ≤ phiD D ∧ atomPos D ∈ B then mertensM Z / phiD D else 0 := by
  have hZ : 0 ≤ Z := le_trans (Nat.cast_nonneg p) hpZ
  have hLt : primesLt (p : ℝ) = Nat.primesBelow p := by simp [primesLt]
  unfold g
  rw [hLt, Finset.mul_sum]
  refine Finset.sum_nbij' (fun E => insert p E) (fun D => D.erase p) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    rw [Finset.mem_powerset] at hE
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact (mem_primesUpTo hZ).mpr ⟨hp, hpZ⟩
      · have := hE hq
        rw [Nat.mem_primesBelow] at this
        refine (mem_primesUpTo hZ).mpr ⟨this.2, le_trans ?_ hpZ⟩
        exact_mod_cast this.1.le
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact le_rfl
      · exact (Nat.mem_primesBelow.mp (hE hq)).1.le
  · intro D hD
    rw [Finset.mem_filter, Finset.mem_powerset] at hD
    rw [Finset.mem_powerset]
    intro q hq
    have hqD := Finset.mem_of_mem_erase hq
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq
    have hq' := (mem_primesUpTo hZ).mp (hD.1 hqD)
    exact Nat.mem_primesBelow.mpr ⟨lt_of_le_of_ne (hD.2.2 q hqD) hqp, hq'.1⟩
  · intro E hE
    rw [Finset.mem_powerset] at hE
    have : p ∉ E := fun h => lt_irrefl p (Nat.mem_primesBelow.mp (hE h)).1
    exact Finset.erase_insert this
  · intro D hD
    rw [Finset.mem_filter] at hD
    exact Finset.insert_erase hD.2.1
  · intro E hE
    rw [Finset.mem_powerset] at hE
    have hpE : p ∉ E := fun h => lt_irrefl p (Nat.mem_primesBelow.mp (hE h)).1
    have hφ : phiD (insert p E) = phiD E * ((p : ℝ) - 1) := by
      unfold phiD; rw [Finset.prod_insert hpE, mul_comm]
    have ha : atomPos (insert p E) = atomPos E + lam p := by
      unfold atomPos; rw [Finset.sum_insert hpE, add_comm]
    rw [hφ, ha]
    split_ifs <;> simp [div_eq_mul_inv]

/-- Membership in the source primes at `t` is `p < t`. -/
theorem mem_primesLt {t : ℝ} {p : ℕ} : p ∈ primesLt t ↔ p.Prime ∧ (p : ℝ) < t := by
  unfold primesLt
  rw [Nat.mem_primesBelow, Nat.lt_ceil, and_comm]

/-- `g` is monotone in the window when `t ≥ 2` (all terms are `≥ 0`). -/
theorem g_mono {Φ t : ℝ} (ht : 2 ≤ t) {B B' : Set ℝ} (h : B ⊆ B') : g Φ t B ≤ g Φ t B' := by
  unfold g
  refine Finset.sum_le_sum fun D hD => ?_
  have hφ : 0 ≤ phiD D := by
    unfold phiD
    refine Finset.prod_nonneg fun p hp => ?_
    have hp' := Finset.mem_powerset.mp hD hp
    have := (Nat.prime_of_mem_primesBelow hp').two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have hnn : 0 ≤ 1 / (phiD D * (t - 1)) := by
    have : 0 ≤ t - 1 := by linarith
    positivity
  by_cases h1 : Φ ≤ phiD D * (t - 1) ∧ atomPos D + lam t ∈ B
  · rw [if_pos h1, if_pos ⟨h1.1, h h1.2⟩]
  · rw [if_neg h1]; split_ifs
    · exact hnn
    · exact le_refl 0

theorem mertensM_nonneg (z : ℝ) : 0 ≤ mertensM z := by
  unfold mertensM
  refine Finset.prod_nonneg fun p hp => ?_
  have := one_le_of_mem_primesUpTo hp
  have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
  linarith

/-- The realised hit mass is monotone in the window. -/
theorem hitMass_mono {Φ Z T : ℝ} {B B' : Set ℝ} (h : B ⊆ B') :
    hitMass Φ Z T B ≤ hitMass Φ Z T B' := by
  unfold hitMass
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (mertensM_nonneg Z)
  have h31 := (Finset.mem_filter.mp hp).2
  exact g_mono (by exact_mod_cast (show 2 ≤ p by omega)) h

/-- (H-SL^U) as stated (closed windows) implies the version over windows of every interval type
(`I⁺` built from the endpoints).  The converse is trivial. -/
theorem HSLU_of_closed_all_types (h : HSLU) :
    ∀ m : ℝ, 1 ≤ m → ∃ a₀ u₅ : ℝ, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ →
      ∀ x y : ℝ, m⁻¹ ≤ x → y ≤ m → u / 100 ≤ y - x → y - x ≤ 8 * u → ∀ I ∈ ivls x y,
      ∀ W : ℤ, a₀ * log u⁻¹ ≤ W → W ≤ Vstar u * log u⁻¹ →
        hitMass (exp W) u⁻¹ (Bp u⁻¹) I ≤
          2 * comp (exp W) u⁻¹ (BpPlus u⁻¹) (Iplus x y) + (y - x) / log u⁻¹ := by
  intro m hm
  obtain ⟨a₀, u₅, hu₅, H⟩ := h m hm
  refine ⟨a₀, u₅, hu₅, fun u hu hu' x y hx hy h1 h2 I hI W hW1 hW2 => ?_⟩
  have hsub : I ⊆ Icc x y := by
    simp only [ivls, mem_insert_iff, mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact subset_rfl
    · exact Ico_subset_Icc_self
    · exact Ioc_subset_Icc_self
    · exact Ioo_subset_Icc_self
  exact (hitMass_mono hsub).trans (H u hu hu' x y hx hy h1 h2 W hW1 hW2)

/- ## Revision 2: further lemmas -/

/-- `φ(C) ≥ 1` for a set of primes (from the audit, REVIEW15, `audit/Audit1.lean`). -/
lemma one_le_phiD (C : Finset ℕ) (hC : ∀ p ∈ C, p.Prime) : 1 ≤ phiD C := by
  unfold phiD
  refine Finset.prod_induction _ (fun x => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun p hp => ?_)
  have := (hC p hp).two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  linarith

/-- `ν_z` is monotone in the set. -/
theorem nu_mono_set (z : ℝ) {S S' : Set ℝ} (h : S ⊆ S') : nu z S ≤ nu z S' := by
  unfold nu
  refine Finset.sum_le_sum fun D hD => ?_
  have h1 : 1 ≤ phiD D :=
    one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
  have h0 : 0 ≤ mertensM z / phiD D := div_nonneg (mertensM_nonneg z) (by linarith)
  by_cases ha : atomPos D ∈ S
  · rw [if_pos ha, if_pos (h ha)]
  · rw [if_neg ha]; split_ifs
    · exact h0
    · exact le_refl 0

/-- `ν_z(S) ≤ 1`. -/
theorem nu_le_one (z : ℝ) (S : Set ℝ) : nu z S ≤ 1 :=
  (nu_mono_set z (subset_univ S)).trans (nu_univ z).le

lemma lam_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ lam p := by
  unfold lam
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  have h3 : 1 - 1 / (p : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have := Real.log_nonpos h1.le h3
  linarith

/-- `t ↦ g Φ t B` is measurable for measurable `B` (audit, `audit/Audit2.lean`). -/
theorem g_measurable (Φ : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable fun t => g Φ t B := by
  have hF : ∀ D : Finset ℕ, Measurable fun t : ℝ =>
      (if Φ ≤ phiD D * (t - 1) ∧ atomPos D + lam t ∈ B then 1 / (phiD D * (t - 1)) else 0 : ℝ) := by
    intro D
    have hlam : Measurable fun t : ℝ => atomPos D + lam t := by
      unfold lam; fun_prop
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    rw [Set.ofPred_and]
    exact (measurableSet_le measurable_const (by fun_prop)).inter (hB.preimage hlam)
  let G : ℝ × ℕ → ℝ := fun q => ∑ D ∈ (Nat.primesBelow q.2).powerset,
      (if Φ ≤ phiD D * (q.1 - 1) ∧ atomPos D + lam q.1 ∈ B then 1 / (phiD D * (q.1 - 1)) else 0)
  have hG : Measurable G := measurable_from_prod_countable_left fun n =>
    Finset.measurable_sum (Nat.primesBelow n).powerset fun D _ => hF D
  have e : (fun t => g Φ t B) = G ∘ fun t => (t, ⌈t⌉₊) := by
    funext t; rfl
  rw [e]
  exact hG.comp (measurable_id.prodMk Nat.measurable_ceil)

/-- `|g_t| ≤ 2^{⌈t⌉}` for `t ≥ 2` (audit). -/
theorem g_abs_le (Φ t : ℝ) (B : Set ℝ) (ht : 2 ≤ t) : |g Φ t B| ≤ 2 ^ ⌈t⌉₊ := by
  unfold g
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard : ((primesLt t).powerset.card : ℝ) ≤ 2 ^ ⌈t⌉₊ := by
    rw [Finset.card_powerset]
    have : (primesLt t).card ≤ ⌈t⌉₊ := by
      unfold primesLt Nat.primesBelow
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  calc ∑ D ∈ (primesLt t).powerset, |(if Φ ≤ phiD D * (t - 1) ∧ atomPos D + lam t ∈ B
          then 1 / (phiD D * (t - 1)) else 0 : ℝ)|
        ≤ ∑ D ∈ (primesLt t).powerset, (1 : ℝ) := by
          refine Finset.sum_le_sum fun D hD => ?_
          have hφ : 1 ≤ phiD D := one_le_phiD D
            (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
          have h0 : 0 < phiD D * (t - 1) := by nlinarith
          have hpos : 1 ≤ phiD D * (t - 1) := by nlinarith
          split_ifs
          · rw [abs_of_pos (one_div_pos.mpr h0)]; exact (div_le_one h0).mpr hpos
          · simp
      _ = (primesLt t).powerset.card := by simp
      _ ≤ 2 ^ ⌈t⌉₊ := hcard

/-- The compensator integrand is interval integrable on `[31, T]` for measurable windows (audit),
so `comp` is never the junk value of a non-integrable Bochner integral. -/
theorem integrand_intervalIntegrable (Φ : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (T : ℝ)
    (hT : 31 ≤ T) :
    IntervalIntegrable (fun t => g Φ t B / log t) MeasureTheory.volume 31 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  refine MeasureTheory.IntegrableOn.of_bound (by simp) ?_ (2 ^ ⌈T⌉₊) ?_
  · exact ((g_measurable Φ hB).div Real.measurable_log).aestronglyMeasurable
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht => ?_)
    have h31 : (31 : ℝ) < t := ht.1
    have hlog : 1 ≤ log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < log t by linarith)]
    have hg := g_abs_le Φ t B (by linarith)
    have hc : (2 : ℝ) ^ ⌈t⌉₊ ≤ 2 ^ ⌈T⌉₊ := pow_le_pow_right₀ (by norm_num) (Nat.ceil_mono ht.2)
    calc |g Φ t B| / log t ≤ |g Φ t B| := div_le_self (abs_nonneg _) hlog
      _ ≤ 2 ^ ⌈T⌉₊ := hg.trans hc

/-- Hence `comp` over every window type used (the four types and `Iplus`) is a Lebesgue integral. -/
theorem integrand_intervalIntegrable_ivls (Φ s t T : ℝ) (hT : 31 ≤ T) : ∀ I ∈ ivls s t,
    IntervalIntegrable (fun r => g Φ r I / log r) MeasureTheory.volume 31 T := by
  intro I hI
  simp only [ivls, Set.mem_insert_iff, Set.mem_singleton_iff] at hI
  rcases hI with rfl | rfl | rfl | rfl <;>
    exact integrand_intervalIntegrable Φ (by measurability) T hT

/- ## END OF PREAMBLE -/

end E50

/-! # Part B. The section statements of Theorem R1 (namespace `E50.Core`)

Sources: `REALPRIMES_50.md` rev. 5 (§1, §2.1–§2.3, amendments A1, A2) and `REF_PART01.md`
(Part 0, I.§3–§9), with the obligations (F1) (qualitative Mertens: Lemma P's factor is `1 + η`
only at small scales, `C₀` elsewhere; the loss is absorbed by the θ-integration) and (F2) (Claim D
for every `β < 4/7` of `ShortPNT`, error term through a bounded density, not `K/u`) of REVIEW15
Part 5 and REVIEW16 Q5.

Conventions.  `u ∈ (0, 1)` is a scale, `Z = u⁻¹` its level, `B′ = Bp Z = Z^{0.7}`,
`B′₊ = BpPlus Z`.  Windows are written out as in the preamble: `J ∈ ivls s t`,
`J ⊆ Ioo (y − c w) (y + c w)`, `w/100 ≤ t − s ≤ 2 c w` (`𝒲_c(w)` about `y`, `K = 100`).
Suprema (`σ_w(W)`, `D_w^♯`, `D̄_u`) are never formed: `SigmaLe y w W X` and `DsharpLe y w X` say
"the supremum is `≤ X`".  Every integral over `θ` is a set integral over a closed interval `Icc`
(empty, hence `0`, when the endpoints are reversed) of a nonnegative bounded measurable function.

Dependency graph (each arrow = "the proof of the target may use the statement of the source"):
`S_PM → S_P`; `S_D1 → S_D`; `S_dom, S_split, S_P, S_D → S_6`; `S_6, S_7a, S_R → S_8`;
`S_dom, S_P, S_7b → S_9a`; `S_D, S_P → S_9b`; `S_split → S_9i`;
`S_8, S_9a, S_9b, S_9i → CoreR1'` (proved below: `coreR1'_of_top`).

Proved in B.5 as interface tests: `s6_of : S_dom → S_split → S_P → S_D → S_6`,
`s8_of : S_6 → S_7a → S_R → S_8`, `s9b_of : S_D → S_P → S_9b`, `s9i_of : S_split → S_9i`.
Open: `S_dom`, `S_split`, `S_PM`, `S_P`, `S_D1`, `S_D`, `S_R`, `S_7a`, `S_7b`, `S_9a`
(`coreR1'_of_open_tasks`). -/

namespace E50

namespace Core

open MeasureTheory

/- ## B.1 Auxiliary definitions -/

/-- `ψ_a(x) = min(1, a/x)` for `x > 0`, `ψ_a(x) = 1` for `x ≤ 0` (I.§7). -/
noncomputable def psiA (a x : ℝ) : ℝ := if x ≤ 0 then 1 else min 1 (a / x)

/-- `c(a) = 1 − a log(1 + 1/a)` (I.§7; REALPRIMES §2.1). -/
noncomputable def cA (a : ℝ) : ℝ := 1 - a * log (1 + 1 / a)

/-- `ν_z({D : a_D ∈ B, φ(D) ≥ Φ})`: the atoms of `ν_z` in `B` above the threshold `Φ`. -/
noncomputable def nuTh (z Φ : ℝ) (B : Set ℝ) : ℝ :=
  ∑ D ∈ (primesUpTo z).powerset, if atomPos D ∈ B ∧ Φ ≤ phiD D then mertensM z / phiD D else 0

/-- `σ_w(W) ≤ X` at `y` (I.§3: `σ_w(W) = sup_{J ∈ 𝒲_4(w)} ν_{1/w}(a_D ∈ J, φ(D) ≥ w^{−W})/|J|`). -/
def SigmaLe (y w W X : ℝ) : Prop :=
  ∀ s t : ℝ, ∀ J ∈ ivls s t, J ⊆ Ioo (y - 4 * w) (y + 4 * w) → w / 100 ≤ t - s → t - s ≤ 8 * w →
    nuTh w⁻¹ (w⁻¹ ^ W) J ≤ X * (t - s)

/-- `D_w^♯ ≤ X` at `y` (I.§3: `D_w^♯ = sup_{J ∈ 𝒲_24(w)} ν_{1/w}(J)/|J|`; `D̄_u ≤ X` is
`∀ v ∈ [u, 1/30], DsharpLe y v X`). -/
def DsharpLe (y w X : ℝ) : Prop :=
  ∀ s t : ℝ, ∀ J ∈ ivls s t, J ⊆ Ioo (y - 24 * w) (y + 24 * w) → w / 100 ≤ t - s →
    t - s ≤ 48 * w → nu w⁻¹ J ≤ X * (t - s)

/-- `T₁(D′) = T₀(D′) ∩ (max(t₁, P⁺(D′)), t₂]` (I.§4), `T₀(D′) = {t : a_{D′} + λ(t) ∈ B}`. -/
def srcRange (t₁ t₂ : ℝ) (B : Set ℝ) (D : Finset ℕ) : Set ℝ :=
  {t | t₁ < t ∧ t ≤ t₂ ∧ (∀ p ∈ D, (p : ℝ) < t) ∧ atomPos D + lam t ∈ B}

/-- The potential `P_{Φ;t₁,t₂}(B)` (I.§4): sum over the sources `D′ ⊂ 𝒫_Z` in `𝒮` (some
`t ∈ T₁(D′)` has `φ(D′)(t − 1) ≥ Φ`) of `M(Z)/φ(D′) · ∫_{T₁(D′)} dt/((t − 1) log t)`. -/
noncomputable def potP (Φ Z t₁ t₂ : ℝ) (B : Set ℝ) : ℝ :=
  ∑ D ∈ (primesUpTo Z).powerset,
    if ∃ t ∈ srcRange t₁ t₂ B D, Φ ≤ phiD D * (t - 1) then
      mertensM Z / phiD D * ∫ t in srcRange t₁ t₂ B D, 1 / ((t - 1) * log t)
    else 0

/-- `dense_Φ(B) = ν_Z({D : a_D ∈ B, P⁺(D) > B′, φ(D) ≥ Φ})` (I.§5 with `B′ = Z^{0.7}`). -/
noncomputable def denseMass (Φ Z : ℝ) (B : Set ℝ) : ℝ :=
  ∑ D ∈ (primesUpTo Z).powerset,
    if atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D then mertensM Z / phiD D else 0

/-- `W_θ = log Φ/(θ log Z) − 1` (I.§4): the exponent the threshold `Φ` leaves to a source at scale
`w = u^θ` (`(1/w)^{W_θ} = Φ w` for `Φ > 0`). -/
noncomputable def Wexp (Φ Z θ : ℝ) : ℝ := log Φ / (θ * log Z) - 1

/-- `θ₁` of Lemma P: `u^{θ₁} = w_max = λ(t₁)/2`. -/
noncomputable def thLo (u t₁ : ℝ) : ℝ := log (lam t₁ / 2) / log u

/-- `θ₂` of Lemma P: `u^{θ₂} = w_min = max(3u, (λ(t₂) − |I|)/2.02)` (`ℓ = |I|`). -/
noncomputable def thHi (u t₂ ℓ : ℝ) : ℝ := log (max (3 * u) ((lam t₂ - ℓ) / 2.02)) / log u

/-- Lemma P's Mertens factor in step form (F1): `1 + η` at scales `u^θ ≤ w`, `C₀` above. -/
noncomputable def mfac (C₀ η w u θ : ℝ) : ℝ := if u ^ θ ≤ w then 1 + η else C₀

/-- `c̃(w)` of Lemma P step 3: `(1 + 4w) · M(Z) log Z/(M(1/w) log(1/w)) · log(1/w)/log(1/(4w))`. -/
noncomputable def mertBr (w Z : ℝ) : ℝ :=
  (1 + 4 * w) * (mertensM Z * log Z / (mertensM w⁻¹ * log w⁻¹)) * (log w⁻¹ / log (4 * w)⁻¹)

/-- The right side of Lemma 6′ (REALPRIMES §2.3, §6) at scale `u`, exponent `V`, majorant
`Dm·ψ_a`: `Dm·[2.2 ∫_0^{ϑ₀+1/log Z} m ψ_a(W_θ) + (1+η) ∫_{ϑ₀}^1 m ψ_a(W_θ)] + 19 Dm/log Z
+ L log log Z/log Z`, with `m = mfac`, `W_θ = ⌊V log Z⌋/(θ log Z) − 1` (`Φ = e^{⌊V log Z⌋}`). -/
noncomputable def bnd6 (C₀ η w u V a Dm L : ℝ) : ℝ :=
  Dm * (2.2 * (∫ θ in Icc (0 : ℝ) (0.7 + 1 / log u⁻¹),
          mfac C₀ η w u θ * psiA a ((⌊V * log u⁻¹⌋ : ℝ) / (θ * log u⁻¹) - 1)) +
        (1 + η) * ∫ θ in Icc (0.7 : ℝ) 1,
          mfac C₀ η w u θ * psiA a ((⌊V * log u⁻¹⌋ : ℝ) / (θ * log u⁻¹) - 1)) +
    19 * Dm / log u⁻¹ + L * log (log u⁻¹) / log u⁻¹

/-- **Target.** `CoreR1` without the premise `PrimeBounds` (proved: `E50Mertens.mertens3_unconditional`). -/
def CoreR1' : Prop :=
  ShortPNT → ∀ y L : ℝ, 0 < y → 0 < L → TransferAt y L → HSLat y L → R1Concl y L

theorem coreR1_of_coreR1' (h : CoreR1') : CoreR1 := fun hS _ => h hS

/- ## B.2 The sections -/

/-- **S_dom (domination, I.§4).**  The compensator of the rule `{31 < t ≤ T, φ(H) ≥ Φ}` is at most
the potential `P_{Φ;31,T}`.  [bookkeeping: Tonelli for a finite sum] -/
def S_dom : Prop :=
  ∀ (Φ Z T : ℝ) (B : Set ℝ), MeasurableSet B → 31 ≤ T → T ≤ Z →
    comp Φ Z T B ≤ potP Φ Z 31 T B

/-- **S_split (last-prime split, Lemma 2).**  Above the threshold `10^{10} > φ(𝒫 ∩ [2, 31))`, every
atom is either dense (`P⁺(D) > B′`) or a hit at a prime `31 ≤ p ≤ B′`.  [bookkeeping] -/
def S_split : Prop :=
  ∀ (Z Φ : ℝ) (B : Set ℝ), 1 ≤ Z → 10 ^ 10 < Φ →
    nuTh Z Φ B ≤ hitMass Φ Z (Bp Z) B + denseMass Φ Z B

/-- **S_PM (Mertens factor, Lemma P step 3, F1).**  From the qualitative Mertens theorem: `c̃(w)` is
bounded by an absolute `C₀` on `w ≤ 1/60`, and is `≤ 1 + η` at small scales, uniformly in `Z ≥ 3/w`. -/
def S_PM : Prop :=
  PrimeBounds → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ η : ℝ, 0 < η → ∃ w₀ : ℝ, 0 < w₀ ∧
    ∀ w Z : ℝ, 0 < w → w ≤ 1 / 60 → 3 / w ≤ Z →
      mertBr w Z ≤ C₀ ∧ (w ≤ w₀ → mertBr w Z ≤ 1 + η)

/-- **S_P (Lemma P, the potential lemma, I.§4, with F1).**  For a closed window `I = [x₁, x₂]`
within `5u` of `y` and of length `≤ 10u`, `31 ≤ t₁ < t₂ ≤ Z`, `Φ ≥ 0`, and any integrable
majorant `S(θ) ≥ σ_{u^θ}(W_θ)` on `[θ₁, θ₂]`:
`P_{Φ;t₁,t₂}(I) ≤ |I| ∫_{θ₁}^{θ₂} m(θ) S(θ) dθ + 𝟙[λ(t₂) < 17u]·17 D |I|/log Z`, `D ≥ D_u^♯`.
[analysis: sliding shells, one-source integral, Mertens factor] -/
def S_P : Prop :=
  PrimeBounds → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ η : ℝ, 0 < η → ∃ w₀ : ℝ, 0 < w₀ ∧ ∃ uP : ℝ, 0 < uP ∧
    ∀ u : ℝ, 0 < u → u < uP → ∀ (y x₁ x₂ t₁ t₂ Φ D : ℝ) (S : ℝ → ℝ),
      y - 5 * u < x₁ → x₁ ≤ x₂ → x₂ < y + 5 * u → x₂ - x₁ ≤ 10 * u →
      31 ≤ t₁ → t₁ < t₂ → t₂ ≤ u⁻¹ → 0 ≤ Φ →
      IntegrableOn S (Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁))) →
      (∀ θ ∈ Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)),
        0 ≤ S θ ∧ SigmaLe y (u ^ θ) (Wexp Φ u⁻¹ θ) (S θ)) →
      0 ≤ D → DsharpLe y u D →
      potP Φ u⁻¹ t₁ t₂ (Icc x₁ x₂) ≤
        (x₂ - x₁) * (∫ θ in Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)), mfac C₀ η w₀ u θ * S θ) +
          (if lam t₂ < 17 * u then 17 * D * (x₂ - x₁) / log u⁻¹ else 0)

/-- **S_D1 (primes in intervals of length `≥ s^β`, from `ShortPNT`; F2).**  There is `β ∈ [1/2, 4/7)`
(take `max(β_ShortPNT, 1/2)`) such that for large `lo`: (long) on every `(lo, hi]` with
`hi − lo ≥ lo^β`, `Σ_p 1/(p − 1) ≤ (1 + ε) ∫ dt/((t − 1) log t)`; (short) `(lo, lo + lo^β]` contains
at most `(1 + ε) lo^β/log lo` primes.  [prime counting in short intervals] -/
def S_D1 : Prop :=
  ShortPNT → ∃ β : ℝ, 1 / 2 ≤ β ∧ β < 4 / 7 ∧ ∀ ε : ℝ, 0 < ε → ∃ x₁ : ℝ, 2 ≤ x₁ ∧
    (∀ lo hi : ℝ, x₁ ≤ lo → lo ^ β ≤ hi - lo →
      ∑ p ∈ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
        (1 + ε) * ∫ t in lo..hi, 1 / ((t - 1) * log t)) ∧
    (∀ lo : ℝ, x₁ ≤ lo →
      (((Finset.Ioc ⌊lo⌋₊ ⌊lo + lo ^ β⌋₊).filter Nat.Prime).card : ℝ) ≤ (1 + ε) * lo ^ β / log lo)

/-- **S_D (Claim D, REALPRIMES §2.3, replacing I.§5; F2).**  The dense atoms (`P⁺(D) > B′`) of a
window are at most `(1 + ε)` times the potential `P_{Φ;B′,Z}` plus `ε Dm |I|/log Z`, where `Dm`
bounds `D_v^♯` on the scales `v ∈ [u, 1/(2B′)]` actually used.  [short intervals + sources] -/
def S_D : Prop :=
  ShortPNT → ∀ ε : ℝ, 0 < ε → ∃ uD : ℝ, 0 < uD ∧ ∀ u : ℝ, 0 < u → u < uD →
    ∀ y x₁ x₂ Φ Dm : ℝ, y - 5 * u < x₁ → x₂ < y + 5 * u → u / 100 ≤ x₂ - x₁ →
      x₂ - x₁ ≤ 10 * u → 0 ≤ Dm → (∀ v : ℝ, u ≤ v → v ≤ 1 / (2 * Bp u⁻¹) → DsharpLe y v Dm) →
      denseMass Φ u⁻¹ (Icc x₁ x₂) ≤
        (1 + ε) * potP Φ u⁻¹ (Bp u⁻¹) u⁻¹ (Icc x₁ x₂) + ε * Dm * (x₂ - x₁) / log u⁻¹

/-- **S_R (Lemma R, Rankin, I.§8).**  `ν_Z(φ(D) ≥ Z^V) ≤ u^{5/2}` for `V ≥ V*(u)`, small `u`.
Uniform (no point `y`).  [Markov + Chebyshev] -/
def S_R : Prop :=
  ∃ uR : ℝ, 0 < uR ∧ ∀ u : ℝ, 0 < u → u < uR → ∀ V : ℝ, Vstar u ≤ V →
    nuTh u⁻¹ (u⁻¹ ^ V) univ ≤ u ^ (5 / 2 : ℝ)

/-- **S_6 (Lemma 6′, propagation, REALPRIMES §2.3 §6).**  If `D_v^♯ ≤ Dm` on `[u, 1/30]` and
`σ_w(W) ≤ Dm ψ_a(W)` on `w ∈ [3u, 1/60]`, then `σ_u(V) ≤ bnd6` for `a < V ≤ V*(u)`,
`a ≥ max(200, a₀ + 1)`.  `a₀` is that of `HSLat`; `C₀` and `w` are those of Lemma P.  The thresholds
do not depend on `a` or `Dm`.  [bookkeeping: S_split, Claim D, (H-SL), domination, Lemma P]
PROVED below from its dependencies: `s6_of`. -/
def S_6 : Prop :=
  ShortPNT → PrimeBounds → ∀ y L : ℝ, 0 < L → HSLat y L → ∃ a₀ C₀ : ℝ,
    ∀ η : ℝ, 0 < η → η ≤ 1 / 10 → ∃ w : ℝ, 0 < w ∧ ∃ u₄ : ℝ, 0 < u₄ ∧
      ∀ u : ℝ, 0 < u → u < u₄ → ∀ a V Dm : ℝ, max 200 (a₀ + 1) ≤ a → a < V → V ≤ Vstar u →
        0 ≤ Dm → (∀ v : ℝ, u ≤ v → v ≤ 1 / 30 → DsharpLe y v Dm) →
        (∀ v : ℝ, 3 * u ≤ v → v ≤ 1 / 60 → ∀ W : ℝ, SigmaLe y v W (Dm * psiA a W)) →
        SigmaLe y u V (bnd6 C₀ η w u V a Dm L)

/-- **S_7a (Lemma 7′ in the form of the step of Cor. 8′; REALPRIMES §2.3 §7–§8).**  For a fixed
small `η`, every `C₀`, `w`, and small `u` (not depending on `a`, `V`, `Dm`, `L`):
`bnd6 ≤ Dm·a/V` whenever `200 ≤ a < V ≤ V*(u)` and `0 ≤ L ≤ Dm`.  (Calculus: `ψ_a(V⁻/θ − 1) ≤
aθ/(V⁻ − 1)`, `2.2·ϑ₀²/2 + (1 − ϑ₀²)/2 = 0.794`, margins.)  [calculus] -/
def S_7a : Prop :=
  ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧ ∀ C₀ w : ℝ, 0 < w → ∃ u₆ : ℝ, 0 < u₆ ∧
    ∀ u : ℝ, 0 < u → u < u₆ → ∀ a V Dm L : ℝ, 200 ≤ a → a < V → V ≤ Vstar u → 0 ≤ L →
      L ≤ Dm → bnd6 C₀ η w u V a Dm L ≤ Dm * (a / V)

/-- **S_7b (Lemma 7′(c) with the perturbation of R1(ii)).**  `∫_0^b ψ_{a′}((1 − e)/θ − 1) dθ ≤
ϑ₀ − c(a′) + ε` for `b ≤ ϑ₀ + δ`, `0 ≤ e ≤ δ`.  [calculus] -/
def S_7b : Prop :=
  ∀ a' : ℝ, 2 ≤ a' → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ e b : ℝ, 0 ≤ e → e ≤ δ →
    b ≤ 0.7 + δ → ∫ θ in Icc (0 : ℝ) b, psiA a' ((1 - e) / θ - 1) ≤ 0.7 - cA a' + ε

/-- **S_8 (Corollary 8′ (i), (ii), I.§8; REALPRIMES §2.3 §7–§8).**  At `y` with the transfer
bounds and (H-SL): there are `D_max ≥ L` and `a ≥ 200` with `D_v^♯ ≤ D_max` and
`σ_v(W) ≤ D_max ψ_a(W)` for all `v ∈ (0, 1/30]` and all `W`.  [induction over scales `3^{−n}u₁`]
PROVED below from its dependencies: `s8_of`. -/
def S_8 : Prop :=
  ShortPNT → PrimeBounds → ∀ y L : ℝ, 0 < L → TransferAt y L → HSLat y L →
    ∃ Dmax a : ℝ, L ≤ Dmax ∧ 200 ≤ a ∧
      (∀ v : ℝ, 0 < v → v ≤ 1 / 30 → DsharpLe y v Dmax) ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 / 30 → ∀ W : ℝ, SigmaLe y v W (Dmax * psiA a W)

/-- **S_9i (R1(i), REALPRIMES §2.2; I.§9 (i)).**  For small `u`, every atom of `ν_Z` within `4u` of
`y` has `P⁺(D) ≥ 31` and `φ(D) ≥ Z/(log Z)²`, so `ν_Z(I)` is the realised el-hit mass plus the dense
mass.  [(P2) with `κ = 1`, Mertens, S_split]  PROVED below from `S_split`: `s9i_of`. -/
def S_9i : Prop :=
  PrimeBounds → ∀ y L : ℝ, TransferAt y L → ∃ u₉ : ℝ, 0 < u₉ ∧ ∀ u : ℝ, 0 < u → u < u₉ →
    ∀ I : Set ℝ, I ⊆ Ioo (y - 4 * u) (y + 4 * u) →
      nu u⁻¹ I ≤ hitMass (PhiEl u⁻¹) u⁻¹ (Bp u⁻¹) I + denseMass 0 u⁻¹ I

/-- **S_9a (R1(ii), REALPRIMES §2.3 §9 (ii)).**  Given Cor. 8′(ii): `A^{el_u}(I) ≤
((L + κ)(ϑ₀ − c(a′)) + ε)|I|` on `𝒲(u, y)` for small `u`, `a′ = a D_max/L`.  (Cor. 8′(iii) is
inside the proof.)  [domination + Lemma P + S_7b] -/
def S_9a : Prop :=
  PrimeBounds → ∀ y L Dmax a : ℝ, 0 < L → L ≤ Dmax → 200 ≤ a → TransferAt y L →
    (∀ v : ℝ, 0 < v → v ≤ 1 / 30 → ∀ W : ℝ, SigmaLe y v W (Dmax * psiA a W)) →
    ∀ κ ε : ℝ, 0 < κ → 0 < ε → ∃ u₇ : ℝ, 0 < u₇ ∧ ∀ u : ℝ, 0 < u → u < u₇ →
      ∀ s t : ℝ, ∀ I ∈ ivls s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s →
        t - s ≤ 8 * u →
        comp (PhiEl u⁻¹) u⁻¹ (Bp u⁻¹) I ≤ ((L + κ) * (0.7 - cA (a * Dmax / L)) + ε) * (t - s)

/-- **S_9b (dense mass at a flat point, REALPRIMES §2.3 after Claim D).**  `dense_0(I) ≤
(0.3 L + κ)|I|` for windows within `5u` of `y`, small `u`.  [Claim D + Lemma P with `Σ ≡ L + κ`]
PROVED below from its dependencies: `s9b_of`. -/
def S_9b : Prop :=
  ShortPNT → PrimeBounds → ∀ y L : ℝ, 0 < L → TransferAt y L → ∀ κ : ℝ, 0 < κ →
    ∃ u₈ : ℝ, 0 < u₈ ∧ ∀ u : ℝ, 0 < u → u < u₈ → ∀ x₁ x₂ : ℝ, y - 5 * u < x₁ →
      x₂ < y + 5 * u → u / 100 ≤ x₂ - x₁ → x₂ - x₁ ≤ 10 * u →
      denseMass 0 u⁻¹ (Icc x₁ x₂) ≤ (0.3 * L + κ) * (x₂ - x₁)

/- ## B.3 Sanity lemmas used by the assembly (proved) -/

/-- `c(a) > 0` for `a > 0` (`log(1 + x) < x`). -/
theorem cA_pos {a : ℝ} (ha : 0 < a) : 0 < cA a := by
  unfold cA
  have h1 : (0 : ℝ) < 1 + 1 / a := by positivity
  have h2 : 1 + 1 / a ≠ 1 := by
    have : 0 < 1 / a := by positivity
    linarith
  have h3 := Real.log_lt_sub_one_of_pos h1 h2
  have h4 : a * log (1 + 1 / a) < a * (1 + 1 / a - 1) := mul_lt_mul_of_pos_left h3 ha
  have h5 : a * (1 + 1 / a - 1) = 1 := by field_simp; ring
  linarith

/-- The dense mass is monotone in the window. -/
theorem denseMass_mono {Φ Z : ℝ} {B B' : Set ℝ} (h : B ⊆ B') :
    denseMass Φ Z B ≤ denseMass Φ Z B' := by
  unfold denseMass
  refine Finset.sum_le_sum fun D hD => ?_
  have h1 : 1 ≤ phiD D :=
    one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
  have h0 : 0 ≤ mertensM Z / phiD D := div_nonneg (mertensM_nonneg Z) (by linarith)
  by_cases ha : atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D
  · rw [if_pos ha, if_pos ⟨h ha.1, ha.2⟩]
  · rw [if_neg ha]; split_ifs
    · exact h0
    · exact le_refl 0

/-- Interval facts for a window `I ∈ ivls s t` inside `(y − c, y + c)` with `s < t`. -/
theorem ivls_bounds {s t y c : ℝ} {I : Set ℝ} (hI : I ∈ ivls s t) (hst : s < t)
    (hsub : I ⊆ Ioo (y - c) (y + c)) : I ⊆ Icc s t ∧ y - c ≤ s ∧ t ≤ y + c := by
  have hIoo : Ioo s t ⊆ I := by
    simp only [ivls, mem_insert_iff, mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact Ioo_subset_Icc_self
    · exact Ioo_subset_Ico_self
    · exact Ioo_subset_Ioc_self
    · exact subset_rfl
  have hIcc : I ⊆ Icc s t := by
    simp only [ivls, mem_insert_iff, mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact subset_rfl
    · exact Ico_subset_Icc_self
    · exact Ioc_subset_Icc_self
    · exact Ioo_subset_Icc_self
  have h' : Ioo s t ⊆ Ioo (y - c) (y + c) := hIoo.trans hsub
  rw [Set.Ioo_subset_Ioo_iff hst] at h'
  exact ⟨hIcc, h'.1, h'.2⟩

/- ## B.3′ Checks of the definitions (proved): parsing, thresholds, degenerate cases -/

/-- `bnd6` parses as intended (two integrals inside `Dm * (…)`, then the two additive terms). -/
theorem bnd6_eq (C₀ η w u V a Dm L : ℝ) : bnd6 C₀ η w u V a Dm L =
    Dm * (2.2 * (∫ θ in Icc (0 : ℝ) (0.7 + 1 / log u⁻¹),
        mfac C₀ η w u θ * psiA a ((⌊V * log u⁻¹⌋ : ℝ) / (θ * log u⁻¹) - 1)) +
      (1 + η) * (∫ θ in Icc (0.7 : ℝ) 1,
        mfac C₀ η w u θ * psiA a ((⌊V * log u⁻¹⌋ : ℝ) / (θ * log u⁻¹) - 1))) +
    (19 * Dm / log u⁻¹ + L * log (log u⁻¹) / log u⁻¹) := by
  unfold bnd6; ring

/-- `ψ_a ≤ 1`. -/
theorem psiA_le_one (a x : ℝ) : psiA a x ≤ 1 := by
  unfold psiA; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- `ψ_a ≥ 0` for `a ≥ 0`. -/
theorem psiA_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 ≤ psiA a x := by
  unfold psiA; split_ifs with h
  · exact zero_le_one
  · push Not at h; exact le_min zero_le_one (div_nonneg ha h.le)

/-- `ψ_a(x) = 1` for `x ≤ a` (`a > 0`), `= a/x` for `x ≥ a`. -/
theorem psiA_eq_one {a x : ℝ} (ha : 0 < a) (hx : x ≤ a) : psiA a x = 1 := by
  unfold psiA; split_ifs with h
  · rfl
  · push Not at h; exact min_eq_left ((one_le_div h).mpr hx)

theorem psiA_eq_div {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) : psiA a x = a / x := by
  unfold psiA
  have hx0 : 0 < x := lt_of_lt_of_le ha hx
  rw [if_neg (not_le.mpr hx0)]
  exact min_eq_right ((div_le_one hx0).mpr hx)

/-- The threshold of `SigmaLe` at `W_θ` is exactly `Φ u^θ` (`(1/w)^{W_θ} = Φ w`, `w = u^θ`): the
exponent that Lemma P's step 2 needs (sources with `φ(D′) ≥ Φ s ≥ Φ w`). -/
theorem rpow_Wexp {u Φ θ : ℝ} (hu : 0 < u) (hu1 : u < 1) (hΦ : 0 < Φ) (hθ : 0 < θ) :
    (u ^ θ)⁻¹ ^ (Wexp Φ u⁻¹ θ) = Φ * u ^ θ := by
  have hlu : log u < 0 := Real.log_neg hu hu1
  have hw : 0 < u ^ θ := Real.rpow_pos_of_pos hu θ
  have hl : log (u ^ θ)⁻¹ = θ * log u⁻¹ := by
    rw [Real.log_inv, Real.log_rpow hu, Real.log_inv]; ring
  rw [Real.rpow_def_of_pos (inv_pos.mpr hw), hl, Wexp]
  have hne : θ * log u⁻¹ ≠ 0 := by
    rw [Real.log_inv]; exact mul_ne_zero hθ.ne' (by linarith)
  have h1 : (log Φ / (θ * log u⁻¹) - 1) * (θ * log u⁻¹) = log Φ - θ * log u⁻¹ := by
    rw [sub_mul, div_mul_cancel₀ _ hne, one_mul]
  have e2 : exp (θ * log u⁻¹) = (u ^ θ)⁻¹ := by
    rw [Real.rpow_def_of_pos hu, Real.log_inv, ← Real.exp_neg]; ring_nf
  rw [mul_comm, h1, Real.exp_sub, Real.exp_log hΦ, e2, div_inv_eq_mul]

/-- `u^{θ(w)} = w`: `thLo`, `thHi` are the exponents of `w_max`, `w_min`. -/
theorem rpow_log_div_log {u w : ℝ} (hu : 0 < u) (hu1 : u < 1) (hw : 0 < w) :
    u ^ (log w / log u) = w := by
  have hlu : log u ≠ 0 := (Real.log_neg hu hu1).ne
  rw [Real.rpow_def_of_pos hu, mul_div_cancel₀ _ hlu, Real.exp_log hw]

/-- `ν_z(· , φ ≥ Φ) ≤ ν_z`. -/
theorem nuTh_le_nu (z Φ : ℝ) (B : Set ℝ) : nuTh z Φ B ≤ nu z B := by
  unfold nuTh nu
  refine Finset.sum_le_sum fun D hD => ?_
  have h1 : 1 ≤ phiD D :=
    one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
  have h0 : 0 ≤ mertensM z / phiD D := div_nonneg (mertensM_nonneg z) (by linarith)
  by_cases ha : atomPos D ∈ B ∧ Φ ≤ phiD D
  · rw [if_pos ha, if_pos ha.1]
  · rw [if_neg ha]; split_ifs
    · exact h0
    · exact le_refl 0

/-- `D_w^♯ ≤ X ⇒ σ_w(W) ≤ X` (`𝒲_4(w) ⊂ 𝒲_24(w)`): the case `W ≤ a` of Cor. 8′(ii). -/
theorem SigmaLe_of_DsharpLe {y w X : ℝ} (hw : 0 < w) (h : DsharpLe y w X) (W : ℝ) :
    SigmaLe y w W X := by
  intro s t J hJ hsub h1 h2
  refine (nuTh_le_nu _ _ _).trans (h s t J hJ (hsub.trans (Ioo_subset_Ioo ?_ ?_)) h1 ?_)
  · linarith
  · linarith
  · linarith

/-- `SigmaLe` is monotone in the bound. -/
theorem SigmaLe_mono {y w W X X' : ℝ} (hw : 0 < w) (h : SigmaLe y w W X) (hX : X ≤ X') :
    SigmaLe y w W X' := by
  intro s t J hJ hsub h1 h2
  have hts : 0 ≤ t - s := le_trans (by positivity) h1
  exact (h s t J hJ hsub h1 h2).trans (mul_le_mul_of_nonneg_right hX hts)

/-- Degenerate case: the empty source range contributes nothing, so `potP` is `0` when
`t₂ ≤ t₁`. -/
theorem potP_of_le {Φ Z t₁ t₂ : ℝ} {B : Set ℝ} (h : t₂ ≤ t₁) : potP Φ Z t₁ t₂ B = 0 := by
  unfold potP
  refine Finset.sum_eq_zero fun D _ => ?_
  rw [if_neg]
  rintro ⟨t, ht, -⟩
  exact absurd (lt_of_lt_of_le ht.1 ht.2.1) (not_lt.mpr h)

/-- The value `c(a′)` used: `0 < c(a) < 1/(2a)` is Lemma 7′(c); here only `c(a) ≤ 1`, which with
`cA_pos` keeps `ϑ₀ − c(a′) ∈ [−0.3, 0.7)`. -/
theorem cA_le_one {a : ℝ} (ha : 0 < a) : cA a ≤ 1 := by
  unfold cA
  have h0 : 0 < 1 / a := by positivity
  have : 0 ≤ log (1 + 1 / a) := Real.log_nonneg (by linarith)
  nlinarith

/- ## B.4 The assembly (proved, no `sorry`) -/

/-- **Theorem R1 from its top sections.**  R1(iii) is done here: by S_9i, `ν_Z(I) ≤ c^{el}(I) +
dense_0(I)`; by (P1), `ν_Z(I) ≥ (L − κ)|I|`; by S_9b and S_9a,
`X^{el}(I) ≥ (L − κ − 0.3L − κ − (L + κ)(0.7 − c) − κ)|I| ≥ (c/2) L |I|` with `κ = cL/16`,
`c = c(a D_max/L)`; and `A^{el}(I) ≤ 0.7 L |I|`. -/
theorem coreR1'_of_top (hPB : PrimeBounds) (h8 : S_8) (h9i : S_9i) (h9a : S_9a) (h9b : S_9b) :
    CoreR1' := by
  intro hSP y L _hy hL hT hH
  obtain ⟨Dmax, a, hLD, ha, -, hSig⟩ := h8 hSP hPB y L hL hT hH
  have ha' : 0 < a * Dmax / L := by
    have : 0 < Dmax := lt_of_lt_of_le hL hLD
    positivity
  set c : ℝ := cA (a * Dmax / L) with hc_def
  have hc : 0 < c := cA_pos ha'
  set κ : ℝ := c * L / 16 with hκ_def
  have hκ : 0 < κ := by positivity
  obtain ⟨u₇, hu₇, H7⟩ := h9a hPB y L Dmax a hL hLD ha hT hSig κ κ hκ hκ
  obtain ⟨u₈, hu₈, H8⟩ := h9b hSP hPB y L hL hT κ hκ
  obtain ⟨u₉, hu₉, H9⟩ := h9i hPB y L hT
  obtain ⟨v₀, hv₀, HT⟩ := hT κ hκ
  set m : ℝ := min (min u₇ u₈) (min u₉ v₀) with hm_def
  have hm : 0 < m := lt_min (lt_min hu₇ hu₈) (lt_min hu₉ hv₀)
  obtain ⟨N, hN⟩ := exists_nat_gt (-log m)
  refine ⟨c / 2, by positivity, N, fun j hj s t I hI hsub hl1 hl2 => ?_⟩
  set u : ℝ := (level j)⁻¹ with hu_def
  have hu0 : 0 < u := by rw [hu_def, level]; positivity
  have hum : u < m := by
    have e : u = exp (-(j : ℝ)) := by rw [hu_def, level, Real.exp_neg]
    have hjr : (N : ℝ) ≤ j := by exact_mod_cast hj
    rw [e, ← Real.exp_log hm]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hu7 : u < u₇ := lt_of_lt_of_le hum (le_trans (min_le_left _ _) (min_le_left _ _))
  have hu8 : u < u₈ := lt_of_lt_of_le hum (le_trans (min_le_left _ _) (min_le_right _ _))
  have hu9 : u < u₉ := lt_of_lt_of_le hum (le_trans (min_le_right _ _) (min_le_left _ _))
  have hv : u < v₀ := lt_of_lt_of_le hum (le_trans (min_le_right _ _) (min_le_right _ _))
  have huinv : u⁻¹ = level j := inv_inv _
  have hts : 0 < t - s := lt_of_lt_of_le (by positivity) hl1
  obtain ⟨hIcc, hs, ht⟩ := ivls_bounds hI (by linarith) hsub
  -- the four inputs at this window
  have hA := H7 u hu0 hu7 s t I hI hsub hl1 hl2
  have hD := H8 u hu0 hu8 s t (by linarith) (by linarith) hl1 (by linarith)
  have hS := H9 u hu0 hu9 I hsub
  have hnu := (HT u hu0 hv).2 s t I hI
    (hsub.trans (Ioo_subset_Ioo (by linarith) (by linarith))) hl1 (by linarith)
  have hdm : denseMass 0 u⁻¹ I ≤ denseMass 0 u⁻¹ (Icc s t) := denseMass_mono hIcc
  rw [huinv] at hA hD hS hdm hnu
  have hnu' := (abs_le.mp hnu).1
  have hcL : 0 < c * L := mul_pos hc hL
  have hcκ : 0 < c * κ := mul_pos hc hκ
  constructor
  · calc comp (PhiEl (level j)) (level j) (Bp (level j)) I
        ≤ ((L + κ) * (0.7 - c) + κ) * (t - s) := hA
      _ ≤ 0.7 * L * (t - s) := by
          apply mul_le_mul_of_nonneg_right _ hts.le
          rw [hκ_def]; nlinarith
  · unfold excess
    have key : c / 2 * L * (t - s) ≤
        ((L - κ) - (0.3 * L + κ) - ((L + κ) * (0.7 - c) + κ)) * (t - s) := by
      apply mul_le_mul_of_nonneg_right _ hts.le
      rw [hκ_def]; nlinarith
    nlinarith

/-- **The requested assembly**: all sections (and `PrimeBounds`, now a theorem) give `CoreR1'`.
Only `S_8`, `S_9i`, `S_9a`, `S_9b` are used directly; the others enter through the dependency
graph, checked in `coreR1'_of_tasks`. -/
theorem coreR1'_of_sections (hPB : PrimeBounds) :
    S_dom → S_split → S_PM → S_P → S_D1 → S_D → S_R → S_6 → S_7a → S_7b → S_8 → S_9i → S_9a →
      S_9b → CoreR1' :=
  fun _ _ _ _ _ _ _ _ _ _ h8 h9i h9a h9b => coreR1'_of_top hPB h8 h9i h9a h9b

/-- **The dependency graph closes**: each hypothesis `t_X` has the signature of the task proving
section `X` from the sections its proof may use. -/
theorem coreR1'_of_tasks (hPB : PrimeBounds)
    (t_dom : S_dom) (t_split : S_split) (t_PM : S_PM) (t_P : S_PM → S_P) (t_D1 : S_D1)
    (t_D : S_D1 → S_D) (t_R : S_R) (t_6 : S_dom → S_split → S_P → S_D → S_6) (t_7a : S_7a)
    (t_7b : S_7b) (t_8 : S_6 → S_7a → S_R → S_8) (t_9i : S_split → S_9i)
    (t_9a : S_dom → S_P → S_7b → S_9a) (t_9b : S_D → S_P → S_9b) : CoreR1' := by
  have hP := t_P t_PM
  have hD := t_D t_D1
  have h6 := t_6 t_dom t_split hP hD
  have h8 := t_8 h6 t_7a t_R
  exact coreR1'_of_top hPB h8 (t_9i t_split) (t_9a t_dom hP t_7b) (t_9b hD hP)

/-- **Unconditional in `PrimeBounds`**: with the Mertens block (`E50Mertens.mertens3_unconditional`,
definitionally `PrimeBounds`), the sections give `CoreR1'` and hence `CoreR1`. -/
theorem coreR1'_of_tasks' (t_dom : S_dom) (t_split : S_split) (t_PM : S_PM) (t_P : S_PM → S_P)
    (t_D1 : S_D1) (t_D : S_D1 → S_D) (t_R : S_R) (t_6 : S_dom → S_split → S_P → S_D → S_6)
    (t_7a : S_7a) (t_7b : S_7b) (t_8 : S_6 → S_7a → S_R → S_8) (t_9i : S_split → S_9i)
    (t_9a : S_dom → S_P → S_7b → S_9a) (t_9b : S_D → S_P → S_9b) : CoreR1' :=
  coreR1'_of_tasks E50Mertens.mertens3_unconditional t_dom t_split t_PM t_P t_D1 t_D t_R t_6
    t_7a t_7b t_8 t_9i t_9a t_9b

theorem coreR1'_of_sections' :
    S_dom → S_split → S_PM → S_P → S_D1 → S_D → S_R → S_6 → S_7a → S_7b → S_8 → S_9i → S_9a →
      S_9b → CoreR1' :=
  coreR1'_of_sections E50Mertens.mertens3_unconditional

/- ## B.5 Interface tests: sections proved from the statements of their dependencies -/

theorem nuTh_nonneg (z Φ : ℝ) (B : Set ℝ) : 0 ≤ nuTh z Φ B := by
  unfold nuTh
  refine Finset.sum_nonneg fun D hD => ?_
  have h1 : 1 ≤ phiD D :=
    one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
  split_ifs
  · exact div_nonneg (mertensM_nonneg z) (by linarith)
  · exact le_rfl

theorem nuTh_mono_set (z Φ : ℝ) {B B' : Set ℝ} (h : B ⊆ B') : nuTh z Φ B ≤ nuTh z Φ B' := by
  unfold nuTh
  refine Finset.sum_le_sum fun D hD => ?_
  have h1 : 1 ≤ phiD D :=
    one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
  have h0 : 0 ≤ mertensM z / phiD D := div_nonneg (mertensM_nonneg z) (by linarith)
  by_cases ha : atomPos D ∈ B ∧ Φ ≤ phiD D
  · rw [if_pos ha, if_pos ⟨h ha.1, ha.2⟩]
  · rw [if_neg ha]; split_ifs
    · exact h0
    · exact le_refl 0

/-- Every atom of `ν_z` has `φ(D) ≤ z^{z+1}` (`z ≥ 1`). -/
theorem phiD_le_rpow {z : ℝ} (hz : 1 ≤ z) {D : Finset ℕ} (hD : D ∈ (primesUpTo z).powerset) :
    phiD D ≤ z ^ (z + 1) := by
  have hD' := Finset.mem_powerset.mp hD
  have h1 : phiD D ≤ ∏ _p ∈ D, z := by
    unfold phiD
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have := one_le_of_mem_primesUpTo (hD' hp); linarith
    · have := ((mem_primesUpTo (by linarith)).mp (hD' hp)).2; linarith
  have hcard : D.card ≤ ⌊z⌋₊ + 1 := by
    calc D.card ≤ (primesUpTo z).card := Finset.card_le_card hD'
      _ ≤ ⌊z⌋₊ + 1 := by
        unfold primesUpTo Nat.primesBelow
        exact (Finset.card_filter_le _ _).trans (by simp)
  have h5 : z ^ (((⌊z⌋₊ + 1 : ℕ) : ℝ)) ≤ z ^ (z + 1) := by
    apply Real.rpow_le_rpow_of_exponent_le hz
    push_cast
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ z)]
  calc phiD D ≤ ∏ _p ∈ D, z := h1
    _ = z ^ D.card := Finset.prod_const z
    _ ≤ z ^ (⌊z⌋₊ + 1) := pow_le_pow_right₀ hz hcard
    _ = z ^ (((⌊z⌋₊ + 1 : ℕ) : ℝ)) := (Real.rpow_natCast z _).symm
    _ ≤ z ^ (z + 1) := h5

/-- No atom of `ν_z` lies above the threshold `Φ > z^{z+1}`. -/
theorem nuTh_eq_zero {z Φ : ℝ} (hz : 1 ≤ z) (hΦ : z ^ (z + 1) < Φ) (B : Set ℝ) :
    nuTh z Φ B = 0 := by
  unfold nuTh
  refine Finset.sum_eq_zero fun D hD => ?_
  rw [if_neg]
  rintro ⟨-, h⟩
  linarith [phiD_le_rpow hz hD]

/-- **Interface test: Corollary 8′ from Lemma 6′, the step calculus and Lemma R** (`S_6 → S_7a →
S_R → S_8`, proved).  `D_max = max(3L/2, 100/v₀(L/2))`; `u₁ = min(u₄, u₆, u_R, 1/90, L²)`;
`a = max(200, a₀ + 1, 1/u₁ + 1)`; induction over the scales `3^{−n} u₁`.  This checks that the
quantifier orders of `S_6`, `S_7a`, `S_R` compose (in particular `u₄`, `u₆` do not depend on `a`,
which is chosen after them). -/
theorem s8_of (h6 : S_6) (h7 : S_7a) (hR : S_R) : S_8 := by
  intro hSP hPB y L hL hT hH
  obtain ⟨v₀, hv₀, HT⟩ := hT (L / 2) (by positivity)
  set Dmax : ℝ := max (3 * L / 2) (100 / v₀) with hDmax
  have hLD : L ≤ Dmax := le_trans (by linarith) (le_max_left _ _)
  have hD0 : 0 ≤ Dmax := le_trans hL.le hLD
  have hDs : ∀ v : ℝ, 0 < v → v ≤ 1 / 30 → DsharpLe y v Dmax := by
    intro v hv _ s t J hJ hsub h1 h2
    have hts : 0 < t - s := lt_of_lt_of_le (by positivity) h1
    by_cases hvv : v < v₀
    · have hb := (HT v hv hvv).2 s t J hJ hsub h1 h2
      have h3 := (abs_le.mp hb).2
      have h4 : (L + L / 2) * (t - s) ≤ Dmax * (t - s) :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) hts.le
      linarith
    · push Not at hvv
      have h3 := nu_le_one v⁻¹ J
      have h4 : 1 ≤ 100 / v₀ * (t - s) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hv₀]; linarith
      have h5 : 100 / v₀ * (t - s) ≤ Dmax * (t - s) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hts.le
      linarith
  obtain ⟨η, hη, hη1, H7⟩ := h7
  obtain ⟨a₀, C₀, H6⟩ := h6 hSP hPB y L hL hH
  obtain ⟨w, hw, u₄, hu₄, H6'⟩ := H6 η hη hη1
  obtain ⟨u₆, hu₆, H7'⟩ := H7 C₀ w hw
  obtain ⟨uR, huR, HR⟩ := hR
  set u₁ : ℝ := min (min u₄ u₆) (min uR (min (1 / 90) (L ^ 2))) with hu₁
  have hu₁0 : 0 < u₁ :=
    lt_min (lt_min hu₄ hu₆) (lt_min huR (lt_min (by norm_num) (by positivity)))
  have hu₁4 : u₁ ≤ u₄ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hu₁6 : u₁ ≤ u₆ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hu₁R : u₁ ≤ uR := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu₁L : u₁ ≤ L ^ 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  set a : ℝ := max (max 200 (a₀ + 1)) (u₁⁻¹ + 1) with ha_def
  have ha200 : 200 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have ha₀ : max 200 (a₀ + 1) ≤ a := le_max_left _ _
  have hau : u₁⁻¹ + 1 ≤ a := le_max_right _ _
  have ha0 : 0 < a := by linarith
  have hsmall : ∀ v W : ℝ, 0 < v → v ≤ 1 / 30 → W ≤ a → SigmaLe y v W (Dmax * psiA a W) := by
    intro v W hv hv30 hW
    rw [psiA_eq_one ha0 hW, mul_one]
    exact SigmaLe_of_DsharpLe hv (hDs v hv hv30) W
  have hzero : ∀ v W : ℝ, 0 < v → v ≤ 1 / 30 → v⁻¹ + 1 < W →
      SigmaLe y v W (Dmax * psiA a W) := by
    intro v W hv hv30 hW s t J hJ hsub h1 h2
    have hz : (1 / 30 : ℝ)⁻¹ ≤ v⁻¹ := inv_anti₀ hv hv30
    norm_num at hz
    have hz1 : 1 < v⁻¹ := by linarith
    have hΦ : v⁻¹ ^ (v⁻¹ + 1) < v⁻¹ ^ W := Real.rpow_lt_rpow_of_exponent_lt hz1 hW
    rw [nuTh_eq_zero hz1.le hΦ]
    have hts : 0 ≤ t - s := le_trans (by positivity) h1
    exact mul_nonneg (mul_nonneg hD0 (psiA_nonneg ha0.le W)) hts
  have key : ∀ n : ℕ, ∀ v : ℝ, ((3 : ℝ)⁻¹) ^ n * u₁ ≤ v → v ≤ 1 / 30 → ∀ W : ℝ,
      SigmaLe y v W (Dmax * psiA a W) := by
    intro n
    induction n with
    | zero =>
      intro v hv hv30 W
      simp only [pow_zero, one_mul] at hv
      have hv0 : 0 < v := lt_of_lt_of_le hu₁0 hv
      by_cases hW : W ≤ a
      · exact hsmall v W hv0 hv30 hW
      · push Not at hW
        refine hzero v W hv0 hv30 ?_
        have : v⁻¹ ≤ u₁⁻¹ := inv_anti₀ hu₁0 hv
        linarith
    | succ n ih =>
      intro v hv hv30 W
      have hpos : 0 < ((3 : ℝ)⁻¹) ^ (n + 1) * u₁ := by positivity
      have hv0 : 0 < v := lt_of_lt_of_le hpos hv
      by_cases hvn : ((3 : ℝ)⁻¹) ^ n * u₁ ≤ v
      · exact ih v hvn hv30 W
      push Not at hvn
      have hp1 : ((3 : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hvu₁ : v < u₁ := lt_of_lt_of_le hvn (mul_le_of_le_one_left hu₁0.le hp1)
      by_cases hW : W ≤ a
      · exact hsmall v W hv0 hv30 hW
      push Not at hW
      rw [psiA_eq_div ha0 hW.le]
      by_cases hWV : W ≤ Vstar v
      · have hmaj : ∀ v' : ℝ, 3 * v ≤ v' → v' ≤ 1 / 60 → ∀ W' : ℝ,
            SigmaLe y v' W' (Dmax * psiA a W') := by
          intro v' hv' hv'60 W'
          refine ih v' ?_ (by linarith) W'
          have e : ((3 : ℝ)⁻¹) ^ (n + 1) * u₁ * 3 = ((3 : ℝ)⁻¹) ^ n * u₁ := by
            rw [pow_succ]; ring
          linarith
        have hDs' : ∀ v' : ℝ, v ≤ v' → v' ≤ 1 / 30 → DsharpLe y v' Dmax :=
          fun v' h1 h2 => hDs v' (lt_of_lt_of_le hv0 h1) h2
        have H := H6' v hv0 (lt_of_lt_of_le hvu₁ hu₁4) a W Dmax ha₀ hW hWV hD0 hDs' hmaj
        have Hb := H7' v hv0 (lt_of_lt_of_le hvu₁ hu₁6) a W Dmax L ha200 hW hWV hL.le hLD
        exact SigmaLe_mono hv0 H Hb
      · push Not at hWV
        by_cases hWbig : v⁻¹ + 1 < W
        · have := hzero v W hv0 hv30 hWbig
          rwa [psiA_eq_div ha0 hW.le] at this
        push Not at hWbig
        intro s t J hJ hsub h1 h2
        have hR' := HR v hv0 (lt_of_lt_of_le hvu₁ hu₁R) W hWV.le
        have hJu := nuTh_mono_set v⁻¹ (v⁻¹ ^ W) (subset_univ J)
        refine le_trans hJu (le_trans hR' ?_)
        have hW0 : 0 < W := lt_trans ha0 hW
        have hvinv : v * v⁻¹ = 1 := mul_inv_cancel₀ hv0.ne'
        have hv1 : v ≤ 1 := by linarith
        have hvW : v * W ≤ v * (v⁻¹ + 1) := mul_le_mul_of_nonneg_left hWbig hv0.le
        have haW : 100 * v ≤ a / W := by
          rw [le_div_iff₀ hW0]
          nlinarith
        have hsq : v ^ (1 / 2 : ℝ) ≤ L := by
          rw [← Real.sqrt_eq_rpow]
          calc √v ≤ √(L ^ 2) := Real.sqrt_le_sqrt (le_trans hvu₁.le hu₁L)
            _ = L := Real.sqrt_sq hL.le
        have h52 : v ^ (5 / 2 : ℝ) = v ^ 2 * v ^ (1 / 2 : ℝ) := by
          rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hv0, Real.rpow_two]
        rw [h52]
        have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
        calc v ^ 2 * v ^ (1 / 2 : ℝ) ≤ v ^ 2 * L := mul_le_mul_of_nonneg_left hsq hv2
          _ = L * (100 * v) * (v / 100) := by ring
          _ ≤ Dmax * (a / W) * (t - s) := by
            apply mul_le_mul (mul_le_mul hLD haW (by positivity) hD0) h1 (by positivity)
            exact mul_nonneg hD0 (le_trans (by positivity) haW)
  refine ⟨Dmax, a, hLD, ha200, hDs, fun v hv hv30 W => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hv hu₁0) (by norm_num : (3 : ℝ)⁻¹ < 1)
  refine key n v ?_ hv30 W
  rw [lt_div_iff₀ hu₁0] at hn
  exact hn.le

/-- `λ(t) > 0` for `t > 1`. -/
theorem lam_pos {t : ℝ} (ht : 1 < t) : 0 < lam t := by
  unfold lam
  have h0 : 0 < 1 / t := by positivity
  have h1 : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
  have := Real.log_neg (by linarith : 0 < 1 - 1 / t) (by linarith)
  linarith

/-- `λ(t) ≤ 1/(t − 1) ≤ 2/t` for `t ≥ 2`. -/
theorem lam_le_two_div {t : ℝ} (ht : 2 ≤ t) : lam t ≤ 2 / t := by
  unfold lam
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have e : 1 - 1 / t = (t - 1) / t := by field_simp
  have h1 : 0 < 1 - 1 / t := by rw [e]; positivity
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  rw [e, inv_div] at h2
  rw [e]
  have h4 : 1 - t / (t - 1) = -(1 / (t - 1)) := by field_simp; ring
  have h5 : 1 / (t - 1) ≤ 2 / t := by
    rw [div_le_div_iff₀ ht1 ht0]; linarith
  linarith

theorem rpow07_le {u c : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) (h : u ≤ c ^ (10 / 7 : ℝ)) :
    u ^ (0.7 : ℝ) ≤ c := by
  calc u ^ (0.7 : ℝ) ≤ (c ^ (10 / 7 : ℝ)) ^ (0.7 : ℝ) := Real.rpow_le_rpow hu h (by norm_num)
    _ = c := by rw [← Real.rpow_mul hc]; norm_num

/-- **Interface test: the dense mass at a flat point from Claim D and Lemma P** (`S_D → S_P →
S_9b`, proved).  Checks that the hypotheses of `S_D` and `S_P` (θ-range `[θ₁, θ₂] ⊂ [ϑ₀, 1]`,
majorant `σ ≤ D^♯ ≤ L + κ′` from the transfer bounds, the D^♯-range `[u, 1/(2B′)]`, the sliver)
can be discharged in the case `Φ = 0`, `(t₁, t₂) = (B′, Z)`. -/
theorem s9b_of (hD : S_D) (hP : S_P) : S_9b := by
  intro hSP hPB y L hL hT κ hκ
  have hκ'0 : 0 < κ / 4 := by positivity
  set δ : ℝ := min (1 / 10) (κ / (4 * (L + κ))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ2 : δ ≤ κ / (4 * (L + κ)) := min_le_right _ _
  obtain ⟨uD, huD, HD⟩ := hD hSP δ hδ0
  obtain ⟨C₀, _hC₀, HP⟩ := hP hPB
  obtain ⟨w₀, hw₀, uP, huP, HP'⟩ := HP δ hδ0
  obtain ⟨v₀, hv₀, HT⟩ := hT (κ / 4) hκ'0
  have hDs : ∀ v : ℝ, 0 < v → v < v₀ → DsharpLe y v (L + (κ / 4)) := by
    intro v hv hvv s t J hJ hsub h1 h2
    have hb := (HT v hv hvv).2 s t J hJ hsub h1 h2
    have := (abs_le.mp hb).2
    linarith
  set c₁ : ℝ := min (min w₀ 1) (min (v₀ / 2) (1 / 31)) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (lt_min hw₀ one_pos) (lt_min (by positivity) (by norm_num))
  have hc₁w : c₁ ≤ w₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc₁v : c₁ ≤ v₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc₁31 : c₁ ≤ 1 / 31 := le_trans (min_le_right _ _) (min_le_right _ _)
  set M : ℝ := 76 * (L + (κ / 4)) / κ with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min (min uD uP) (min (c₁ ^ (10 / 7 : ℝ)) (min v₀ (min (exp (-M)) (1 / 2)))),
    lt_min (lt_min huD huP) (lt_min (by positivity) (lt_min hv₀ (lt_min (exp_pos _)
      (by norm_num)))), ?_⟩
  intro u hu hu8 x₁ x₂ h1 h2 h3 h4
  have huD' : u < uD := lt_of_lt_of_le hu8 (le_trans (min_le_left _ _) (min_le_left _ _))
  have huP' : u < uP := lt_of_lt_of_le hu8 (le_trans (min_le_left _ _) (min_le_right _ _))
  have huc : u ≤ c₁ ^ (10 / 7 : ℝ) :=
    (lt_of_lt_of_le hu8 (le_trans (min_le_right _ _) (min_le_left _ _))).le
  have huv : u < v₀ := lt_of_lt_of_le hu8
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have huM : u ≤ exp (-M) := (lt_of_lt_of_le hu8 (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))).le
  have hu1 : u < 1 := by
    have := lt_of_lt_of_le hu8 (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    linarith
  have hlu : log u < 0 := Real.log_neg hu hu1
  have hℓ : M ≤ log u⁻¹ := by
    have := Real.log_le_log hu huM
    rw [Real.log_exp] at this
    rw [Real.log_inv]; linarith
  have hℓ0 : 0 < log u⁻¹ := lt_of_lt_of_le hM0 hℓ
  -- the scale u^{0.7} = 1/B′
  have h07 : u ^ (0.7 : ℝ) ≤ c₁ := rpow07_le hu.le hc₁0.le huc
  have h07pos : 0 < u ^ (0.7 : ℝ) := Real.rpow_pos_of_pos hu _
  have hBp : Bp u⁻¹ = (u ^ (0.7 : ℝ))⁻¹ := by rw [Bp, Real.inv_rpow hu.le]
  have hB31 : 31 ≤ Bp u⁻¹ := by
    rw [hBp]
    have : u ^ (0.7 : ℝ) ≤ 1 / 31 := le_trans h07 hc₁31
    rw [le_inv_comm₀ (by norm_num) h07pos]; linarith
  have hBZ : Bp u⁻¹ < u⁻¹ := by
    rw [hBp]
    have : u ^ (1 : ℝ) < u ^ (0.7 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt hu hu1 (by norm_num)
    rw [Real.rpow_one] at this
    exact inv_strictAnti₀ hu this
  -- θ-range of Lemma P inside [0.7, 1]
  have hθ1 : 0.7 ≤ thLo u (Bp u⁻¹) := by
    unfold thLo
    rw [le_div_iff_of_neg hlu]
    have hl0 : 0 < lam (Bp u⁻¹) / 2 := by have := lam_pos (by linarith : (1 : ℝ) < Bp u⁻¹); linarith
    have hl1 : lam (Bp u⁻¹) / 2 ≤ u ^ (0.7 : ℝ) := by
      have h := lam_le_two_div (by linarith : (2 : ℝ) ≤ Bp u⁻¹)
      have e : 2 / Bp u⁻¹ = 2 * u ^ (0.7 : ℝ) := by rw [hBp, div_inv_eq_mul]
      rw [e] at h
      linarith
    calc log (lam (Bp u⁻¹) / 2) ≤ log (u ^ (0.7 : ℝ)) := Real.log_le_log hl0 hl1
      _ = 0.7 * log u := Real.log_rpow hu _
  have hθ2 : thHi u u⁻¹ (x₂ - x₁) ≤ 1 := by
    unfold thHi
    rw [div_le_iff_of_neg hlu, one_mul]
    exact Real.log_le_log hu (le_trans (by linarith) (le_max_left _ _))
  have hpow : ∀ θ ∈ Icc (thLo u (Bp u⁻¹)) (thHi u u⁻¹ (x₂ - x₁)), u ^ θ ≤ c₁ := by
    intro θ hθ
    exact le_trans (Real.rpow_le_rpow_of_exponent_ge hu hu1.le (le_trans hθ1 hθ.1)) h07
  -- Lemma P with the constant majorant L + κ′
  have hPb := HP' u hu huP' y x₁ x₂ (Bp u⁻¹) u⁻¹ 0 (L + (κ / 4)) (fun _ => L + (κ / 4)) h1 (by linarith) h2 h4
    hB31 hBZ le_rfl le_rfl (integrableOn_const (by simp) (by simp))
    (fun θ hθ => ⟨by positivity, SigmaLe_of_DsharpLe (Real.rpow_pos_of_pos hu θ)
      (hDs _ (Real.rpow_pos_of_pos hu θ) (by linarith [hpow θ hθ])) _⟩)
    (by positivity) (hDs u hu huv)
  -- Claim D with Dm = L + κ′
  have hDb := HD u hu huD' y x₁ x₂ 0 (L + (κ / 4)) h1 h2 h3 h4 (by positivity) (fun v hv1 hv2 => by
    refine hDs v (lt_of_lt_of_le hu hv1) (lt_of_le_of_lt hv2 ?_)
    rw [hBp, one_div, mul_inv, inv_inv]
    linarith)
  -- the θ-integral
  set th1 := thLo u (Bp u⁻¹)
  set th2 := thHi u u⁻¹ (x₂ - x₁)
  have hIθ : ∫ θ in Icc th1 th2, mfac C₀ δ w₀ u θ * (L + (κ / 4)) ≤ (1 + δ) * (L + (κ / 4)) * 0.3 := by
    have hcongr : ∫ θ in Icc th1 th2, mfac C₀ δ w₀ u θ * (L + (κ / 4)) =
        ∫ θ in Icc th1 th2, (1 + δ) * (L + (κ / 4)) :=
      setIntegral_congr_fun measurableSet_Icc (fun θ hθ => by
        simp only [mfac, if_pos (le_trans (hpow θ hθ) hc₁w)])
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    have hmax : max (th2 - th1) 0 ≤ 0.3 := max_le (by linarith) (by norm_num)
    have hpos : 0 ≤ (1 + δ) * (L + (κ / 4)) := by positivity
    nlinarith
  -- arithmetic
  have hIθ' : ∫ θ in Icc th1 th2, mfac C₀ δ w₀ u θ * (L + (κ / 4)) ≤
      (1 + δ) * (L + (κ / 4)) * 0.3 := hIθ
  clear_value th1 th2
  clear HD HP HP' hT HT
  set X := x₂ - x₁ with hX
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) h3
  set A := (L + (κ / 4)) * X / log u⁻¹ with hA
  have hA0 : 0 ≤ A := by positivity
  have hAle : A ≤ κ * X / 76 := by
    rw [hA, div_le_div_iff₀ hℓ0 (by norm_num)]
    have e : (L + (κ / 4)) * X * 76 = κ * X * M := by rw [hM]; field_simp
    calc (L + (κ / 4)) * X * 76 = κ * X * M := e
      _ ≤ κ * X * log u⁻¹ := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have hsl : (if lam u⁻¹ < 17 * u then 17 * (L + (κ / 4)) * X / log u⁻¹ else 0) ≤ 17 * A := by
    split_ifs
    · rw [hA]; ring_nf; exact le_refl _
    · linarith
  have hP2 : potP 0 u⁻¹ (Bp u⁻¹) u⁻¹ (Icc x₁ x₂) ≤
      X * ((1 + δ) * (L + (κ / 4)) * 0.3) + 17 * A :=
    hPb.trans (add_le_add (mul_le_mul_of_nonneg_left hIθ' hX0.le) hsl)
  have hδδ : δ * δ ≤ δ / 10 := by
    have := mul_le_mul_of_nonneg_left hδ1 hδ0.le; linarith
  have hδL : δ * (L + κ) ≤ κ / 4 := by
    have h := hδ2; rw [le_div_iff₀ (by positivity)] at h; linarith
  have hcoef : (1 + δ) * ((1 + δ) * (L + (κ / 4)) * 0.3) ≤ 0.3 * L + 0.3 * κ := by
    have e : (1 + δ) * ((1 + δ) * (L + (κ / 4)) * 0.3) =
        0.3 * (L + κ / 4) + 0.6 * (δ * (L + κ / 4)) + 0.3 * (δ * δ * (L + κ / 4)) := by ring
    have h1 : δ * δ * (L + κ / 4) ≤ δ / 10 * (L + κ / 4) :=
      mul_le_mul_of_nonneg_right hδδ (by positivity)
    have h2 : δ * (L + κ / 4) ≤ δ * (L + κ) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    have h3 : δ / 10 * (L + κ / 4) = (δ * (L + κ / 4)) / 10 := by ring
    rw [e]; linarith
  have hkX : 0 ≤ κ * X := by positivity
  calc denseMass 0 u⁻¹ (Icc x₁ x₂)
      ≤ (1 + δ) * potP 0 u⁻¹ (Bp u⁻¹) u⁻¹ (Icc x₁ x₂) + δ * (L + (κ / 4)) * X / log u⁻¹ := hDb
    _ ≤ (1 + δ) * (X * ((1 + δ) * (L + (κ / 4)) * 0.3) + 17 * A) + δ * A := by
        have e : δ * (L + (κ / 4)) * X / log u⁻¹ = δ * A := by rw [hA]; ring
        rw [e]
        exact add_le_add (mul_le_mul_of_nonneg_left hP2 (by positivity : (0 : ℝ) ≤ 1 + δ)) le_rfl
    _ = X * ((1 + δ) * ((1 + δ) * (L + (κ / 4)) * 0.3)) + ((1 + δ) * 17 + δ) * A := by ring
    _ ≤ X * (0.3 * L + 0.3 * κ) + 19 * A :=
        add_le_add (mul_le_mul_of_nonneg_left hcoef hX0.le)
          (mul_le_mul_of_nonneg_right (by linarith) hA0)
    _ ≤ (0.3 * L + κ) * X := by linarith

/- ### Interface test of Lemma 6′ -/

theorem lam_le_inv_sub_one {t : ℝ} (ht : 2 ≤ t) : lam t ≤ 1 / (t - 1) := by
  unfold lam
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have e : 1 - 1 / t = (t - 1) / t := by field_simp
  have h1 : 0 < 1 - 1 / t := by rw [e]; positivity
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  rw [e, inv_div] at h2
  rw [e]
  have h4 : 1 - t / (t - 1) = -(1 / (t - 1)) := by field_simp; ring
  linarith

theorem one_div_le_lam {t : ℝ} (ht : 1 < t) : 1 / t ≤ lam t := by
  unfold lam
  have h0 : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
  have h1 : 0 < 1 - 1 / t := by linarith
  have := Real.log_le_sub_one_of_pos h1
  linarith

theorem rpow_le_of {u c r : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) (hr : 0 < r) (h : u ≤ c ^ (1 / r)) :
    u ^ r ≤ c := by
  calc u ^ r ≤ (c ^ (1 / r)) ^ r := Real.rpow_le_rpow hu h hr.le
    _ = c := by rw [← Real.rpow_mul hc, one_div_mul_cancel hr.ne', Real.rpow_one]

theorem g_anti {Φ Φ' t : ℝ} (ht : 2 ≤ t) (h : Φ' ≤ Φ) (B : Set ℝ) : g Φ t B ≤ g Φ' t B := by
  unfold g
  refine Finset.sum_le_sum fun D hD => ?_
  have hφ : 1 ≤ phiD D :=
    one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
  have hnn : 0 ≤ 1 / (phiD D * (t - 1)) := by
    have : 0 ≤ t - 1 := by linarith
    positivity
  by_cases h1 : Φ ≤ phiD D * (t - 1) ∧ atomPos D + lam t ∈ B
  · rw [if_pos h1, if_pos ⟨le_trans h h1.1, h1.2⟩]
  · rw [if_neg h1]; split_ifs
    · exact hnn
    · exact le_refl 0

theorem hitMass_anti {Φ Φ' Z T : ℝ} {B : Set ℝ} (h : Φ' ≤ Φ) :
    hitMass Φ Z T B ≤ hitMass Φ' Z T B := by
  unfold hitMass
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (mertensM_nonneg Z)
  have h31 := (Finset.mem_filter.mp hp).2
  exact g_anti (by exact_mod_cast (show 2 ≤ p by omega)) h B

theorem denseMass_anti {Φ Φ' Z : ℝ} {B : Set ℝ} (h : Φ' ≤ Φ) :
    denseMass Φ Z B ≤ denseMass Φ' Z B := by
  unfold denseMass
  refine Finset.sum_le_sum fun D hD => ?_
  have h1 : 1 ≤ phiD D :=
    one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
  have h0 : 0 ≤ mertensM Z / phiD D := div_nonneg (mertensM_nonneg Z) (by linarith)
  by_cases ha : atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D
  · rw [if_pos ha, if_pos ⟨ha.1, ha.2.1, le_trans h ha.2.2⟩]
  · rw [if_neg ha]; split_ifs
    · exact h0
    · exact le_refl 0

theorem psiA_measurable (a : ℝ) : Measurable (psiA a) := by
  unfold psiA
  exact Measurable.ite measurableSet_Iic measurable_const
    (measurable_const.min (measurable_const.div measurable_id))

theorem mfac_measurable (C₀ η w u : ℝ) : Measurable (fun θ => mfac C₀ η w u θ) := by
  unfold mfac
  exact Measurable.ite (measurableSet_le (measurable_const.pow measurable_id) measurable_const)
    measurable_const measurable_const

theorem integrableOn_mfac_psiA (C₀ η w u a c ℓ lo hi : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun θ => mfac C₀ η w u θ * psiA a (c / (θ * ℓ) - 1)) (Icc lo hi) := by
  refine MeasureTheory.IntegrableOn.of_bound (by simp) ?_ (max |C₀| |1 + η|) ?_
  · exact ((mfac_measurable C₀ η w u).mul ((psiA_measurable a).comp
      (by fun_prop))).aestronglyMeasurable
  · refine ae_of_all _ fun θ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |mfac C₀ η w u θ| ≤ max |C₀| |1 + η| := by
      unfold mfac; split_ifs
      · exact le_max_right _ _
      · exact le_max_left _ _
    have h2 : |psiA a (c / (θ * ℓ) - 1)| ≤ 1 := by
      rw [abs_of_nonneg (psiA_nonneg ha _)]; exact psiA_le_one _ _
    calc |mfac C₀ η w u θ| * |psiA a (c / (θ * ℓ) - 1)| ≤ max |C₀| |1 + η| * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)
      _ = max |C₀| |1 + η| := mul_one _

theorem integrableOn_psiA (Dm a c ℓ lo hi : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun θ => Dm * psiA a (c / (θ * ℓ) - 1)) (Icc lo hi) := by
  refine MeasureTheory.IntegrableOn.of_bound (by simp) ?_ |Dm| ?_
  · exact (measurable_const.mul ((psiA_measurable a).comp (by fun_prop))).aestronglyMeasurable
  · refine ae_of_all _ fun θ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : |psiA a (c / (θ * ℓ) - 1)| ≤ 1 := by
      rw [abs_of_nonneg (psiA_nonneg ha _)]; exact psiA_le_one _ _
    calc |Dm| * |psiA a (c / (θ * ℓ) - 1)| ≤ |Dm| * 1 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |Dm| := mul_one _

/-- From Lemma P's integral with the majorant `Dm ψ_a(W_θ)` to a larger θ-range. -/
theorem int_majorant_le {C₀ η w u a c ℓ Dm lo hi lo' hi' : ℝ} (hC₀ : 0 ≤ C₀) (hη : 0 ≤ η)
    (ha : 0 ≤ a) (hDm : 0 ≤ Dm) (hsub : Icc lo hi ⊆ Icc lo' hi') :
    ∫ θ in Icc lo hi, mfac C₀ η w u θ * (Dm * psiA a (c / (θ * ℓ) - 1)) ≤
      Dm * ∫ θ in Icc lo' hi', mfac C₀ η w u θ * psiA a (c / (θ * ℓ) - 1) := by
  have e : (fun θ => mfac C₀ η w u θ * (Dm * psiA a (c / (θ * ℓ) - 1))) =
      fun θ => Dm * (mfac C₀ η w u θ * psiA a (c / (θ * ℓ) - 1)) := by
    funext θ; ring
  rw [e, MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hDm
  refine setIntegral_mono_set (integrableOn_mfac_psiA C₀ η w u a c ℓ lo' hi' ha) ?_
    (Filter.Eventually.of_forall hsub)
  refine ae_of_all _ fun θ => ?_
  have h1 : 0 ≤ mfac C₀ η w u θ := by unfold mfac; split_ifs <;> linarith
  exact mul_nonneg h1 (psiA_nonneg ha _)

set_option maxHeartbeats 2000000 in
/-- **Interface test: Lemma 6′ from domination, the split, Lemma P and Claim D, with (H-SL)**
(`S_dom → S_split → S_P → S_D → S_6`, proved).  It checks the hit part (HSLat at
`𝒲 = ⌊V log Z⌋`, domination at `B′₊`, Lemma P on `I⁺` with `[θ₁, θ₂] ⊂ [0, ϑ₀ + 1/log Z]`, no
sliver) and the dense part (Claim D, Lemma P on `[s, t]` with `[θ₁, θ₂] ⊂ [ϑ₀, 1]`). -/
theorem s6_of (hdom : S_dom) (hsplit : S_split) (hP : S_P) (hD : S_D) : S_6 := by
  intro hSP hPB y L _hL hH
  obtain ⟨a₀, u₅, hu₅, H⟩ := hH
  obtain ⟨C₀, hC₀, HP⟩ := hP hPB
  refine ⟨a₀, C₀, fun η hη hη1 => ?_⟩
  obtain ⟨w₀, hw₀, uP, huP, HP'⟩ := HP η hη
  obtain ⟨uD, huD, HD⟩ := hD hSP η hη
  have hc₂ : 0 < (1 / 200 : ℝ) ^ (1 / (0.3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hc₃ : 0 < (1 / 5000 : ℝ) ^ (1 / (0.4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨w₀, hw₀, min (min (min u₅ uP) (min uD (exp (-1))))
    (min ((1 / 200 : ℝ) ^ (1 / (0.3 : ℝ))) ((1 / 5000 : ℝ) ^ (1 / (0.4 : ℝ)))),
    lt_min (lt_min (lt_min hu₅ huP) (lt_min huD (exp_pos _))) (lt_min hc₂ hc₃), ?_⟩
  intro u hu hu4 a V Dm ha hav hVV hDm hDs hmaj s t I hI hsub h1 h2
  -- thresholds
  have hu5 : u < u₅ := lt_of_lt_of_le hu4
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have huP' : u < uP := lt_of_lt_of_le hu4
    (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have huD' : u < uD := lt_of_lt_of_le hu4
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hue : u ≤ exp (-1) := (lt_of_lt_of_le hu4
    (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))).le
  have hu2 : u ≤ (1 / 200 : ℝ) ^ (1 / (0.3 : ℝ)) :=
    (lt_of_lt_of_le hu4 (le_trans (min_le_right _ _) (min_le_left _ _))).le
  have hu3 : u ≤ (1 / 5000 : ℝ) ^ (1 / (0.4 : ℝ)) :=
    (lt_of_lt_of_le hu4 (le_trans (min_le_right _ _) (min_le_right _ _))).le
  have he2 : exp (-1 : ℝ) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hu12 : u ≤ 1 / 2 := le_trans hue he2
  have hu1 : u < 1 := by linarith
  have hlu : log u < 0 := Real.log_neg hu hu1
  have hℓ1 : 1 ≤ log u⁻¹ := by
    have := Real.log_le_log hu hue
    rw [Real.log_exp] at this
    rw [Real.log_inv]; linarith
  have hℓ0 : 0 < log u⁻¹ := by linarith
  -- powers of u
  set p : ℝ := u ^ (0.7 : ℝ) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hu _
  have hq3 : u ^ (0.3 : ℝ) ≤ 1 / 200 := rpow_le_of hu.le (by norm_num) (by norm_num) hu2
  have hq4 : u ^ (0.4 : ℝ) ≤ 1 / 5000 := rpow_le_of hu.le (by norm_num) (by norm_num) hu3
  have hq30 : 0 < u ^ (0.3 : ℝ) := Real.rpow_pos_of_pos hu _
  have hq40 : 0 < u ^ (0.4 : ℝ) := Real.rpow_pos_of_pos hu _
  have hup : u = u ^ (0.3 : ℝ) * p := by
    rw [hp, ← Real.rpow_add hu]; norm_num
  have hpq : p = u ^ (0.3 : ℝ) * u ^ (0.4 : ℝ) := by
    rw [hp, ← Real.rpow_add hu]; norm_num
  have hup' : u ≤ p / 200 := by rw [hup]; nlinarith
  have hBp : Bp u⁻¹ = p⁻¹ := by rw [Bp, Real.inv_rpow hu.le]
  have hp1 : p ≤ 1 / 1000000 := by rw [hpq]; nlinarith
  have hB31 : 31 ≤ Bp u⁻¹ := by
    rw [hBp, le_inv_comm₀ (by norm_num) hp0]; linarith
  have hBZ : Bp u⁻¹ < u⁻¹ := by
    rw [hBp]; exact inv_strictAnti₀ hu (by linarith)
  -- B′₊
  have hlog3 : log u⁻¹ ^ 3 ≤ 1000 * (u ^ (0.3 : ℝ))⁻¹ := by
    have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ u⁻¹) (by norm_num : (0 : ℝ) < 0.1)
    have h' : log u⁻¹ ≤ 10 * u⁻¹ ^ (0.1 : ℝ) := by
      have e : u⁻¹ ^ (0.1 : ℝ) / 0.1 = 10 * u⁻¹ ^ (0.1 : ℝ) := by ring
      linarith
    have h3 : (10 * u⁻¹ ^ (0.1 : ℝ)) ^ 3 = 1000 * (u ^ (0.3 : ℝ))⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (u⁻¹ ^ (0.1 : ℝ)), ← Real.rpow_mul (by positivity),
        Real.inv_rpow hu.le]
      norm_num
    calc log u⁻¹ ^ 3 ≤ (10 * u⁻¹ ^ (0.1 : ℝ)) ^ 3 := pow_le_pow_left₀ hℓ0.le h' 3
      _ = 1000 * (u ^ (0.3 : ℝ))⁻¹ := h3
  have hBpl : BpPlus u⁻¹ ≤ 1.2 / p := by
    have e : BpPlus u⁻¹ = p⁻¹ + log u⁻¹ ^ 3 := by rw [BpPlus, Real.inv_rpow hu.le]
    rw [e]
    have : 1000 * (u ^ (0.3 : ℝ))⁻¹ ≤ 0.2 / p := by
      rw [hpq, ← div_eq_mul_inv, div_le_div_iff₀ hq30 (by positivity)]
      nlinarith
    have : p⁻¹ = 1 / p := (one_div p).symm
    rw [this]
    have : 1.2 / p = 1 / p + 0.2 / p := by ring
    linarith
  have hBpl31 : 31 < BpPlus u⁻¹ := by
    have : Bp u⁻¹ < BpPlus u⁻¹ := by
      unfold Bp BpPlus; have := pow_pos hℓ0 3; linarith
    linarith
  have hBplZ : BpPlus u⁻¹ ≤ u⁻¹ := by
    refine le_trans hBpl ?_
    rw [hup, mul_inv, div_le_iff₀ hp0]
    have : (u ^ (0.3 : ℝ))⁻¹ ≥ 200 := by rw [ge_iff_le, le_inv_comm₀ (by norm_num) hq30]; linarith
    have e : (u ^ (0.3 : ℝ))⁻¹ * p⁻¹ * p = (u ^ (0.3 : ℝ))⁻¹ := by field_simp
    rw [e]; linarith
  have hlamB : p / 1.2 ≤ lam (BpPlus u⁻¹) := by
    refine le_trans ?_ (one_div_le_lam (by linarith))
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have := mul_le_mul_of_nonneg_left hBpl hp0.le
    rw [mul_div_assoc', mul_comm p 1.2, mul_div_assoc, div_self hp0.ne', mul_one] at this
    linarith
  have hts : 0 < t - s := lt_of_lt_of_le (by positivity) h1
  obtain ⟨hIcc, hs, ht⟩ := ivls_bounds hI (by linarith) hsub
  -- the threshold
  set 𝒲 : ℤ := ⌊V * log u⁻¹⌋ with h𝒲
  have hW1 : a₀ * log u⁻¹ ≤ 𝒲 := by
    have h := Int.sub_one_lt_floor (V * log u⁻¹)
    have : a₀ + 1 ≤ V := le_trans (le_max_right _ _) (le_trans ha hav.le)
    have h' := mul_le_mul_of_nonneg_right this hℓ0.le
    have e : (a₀ + 1) * log u⁻¹ = a₀ * log u⁻¹ + log u⁻¹ := by ring
    linarith
  have hW2 : (𝒲 : ℝ) ≤ Vstar u * log u⁻¹ :=
    le_trans (Int.floor_le _) (mul_le_mul_of_nonneg_right hVV hℓ0.le)
  have hΦV : exp (𝒲 : ℝ) ≤ u⁻¹ ^ V := by
    rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    exact Real.exp_le_exp.mpr (Int.floor_le _)
  have hV200 : 200 < V := lt_of_le_of_lt (le_trans (le_max_left _ _) ha) hav
  have hbig : (10 : ℝ) ^ 10 < u⁻¹ ^ V := by
    have h2u : 2 ≤ u⁻¹ := by rw [le_inv_comm₀ (by norm_num) hu]; linarith
    have e1 : (2 : ℝ) ^ (200 : ℝ) ≤ u⁻¹ ^ (200 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h2u (by norm_num)
    have e2 : u⁻¹ ^ (200 : ℝ) ≤ u⁻¹ ^ V :=
      Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) h2u) hV200.le
    have e3 : (10 : ℝ) ^ 10 < (2 : ℝ) ^ (200 : ℝ) := by
      rw [show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    linarith
  -- the majorant
  have hWexp : ∀ θ : ℝ, Wexp (exp (𝒲 : ℝ)) u⁻¹ θ = (𝒲 : ℝ) / (θ * log u⁻¹) - 1 := by
    intro θ; rw [Wexp, Real.log_exp]
  have ha0 : 0 ≤ a := by linarith [le_trans (le_max_left _ _) ha]
  have hmajθ : ∀ t₁ t₂ ℓ : ℝ, 31 ≤ t₁ → ∀ θ ∈ Icc (thLo u t₁) (thHi u t₂ ℓ),
      0 ≤ Dm * psiA a ((𝒲 : ℝ) / (θ * log u⁻¹) - 1) ∧
      SigmaLe y (u ^ θ) (Wexp (exp (𝒲 : ℝ)) u⁻¹ θ) (Dm * psiA a ((𝒲 : ℝ) / (θ * log u⁻¹) - 1)) := by
    intro t₁ t₂ ℓ ht₁ θ hθ
    refine ⟨mul_nonneg hDm (psiA_nonneg ha0 _), ?_⟩
    rw [hWexp]
    refine hmaj (u ^ θ) ?_ ?_ _
    · have hm : 0 < max (3 * u) ((lam t₂ - ℓ) / 2.02) := lt_of_lt_of_le (by positivity)
        (le_max_left _ _)
      have e := rpow_log_div_log hu hu1 hm
      rw [← thHi] at e
      calc 3 * u ≤ max (3 * u) ((lam t₂ - ℓ) / 2.02) := le_max_left _ _
        _ = u ^ thHi u t₂ ℓ := e.symm
        _ ≤ u ^ θ := Real.rpow_le_rpow_of_exponent_ge hu hu1.le hθ.2
    · have hl0 : 0 < lam t₁ / 2 := by have := lam_pos (by linarith : (1 : ℝ) < t₁); linarith
      have e := rpow_log_div_log hu hu1 hl0
      rw [← thLo] at e
      have hl : lam t₁ ≤ 1 / 30 := by
        have := lam_le_inv_sub_one (by linarith : (2 : ℝ) ≤ t₁)
        have : 1 / (t₁ - 1) ≤ 1 / 30 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      calc u ^ θ ≤ u ^ thLo u t₁ := Real.rpow_le_rpow_of_exponent_ge hu hu1.le hθ.1
        _ = lam t₁ / 2 := e
        _ ≤ 1 / 60 := by linarith
  have hDsu : DsharpLe y u Dm := hDs u le_rfl (by linarith)
  -- θ-range facts
  have hthLo31 : 0 ≤ thLo u 31 := by
    unfold thLo
    have : log (lam 31 / 2) < 0 := by
      have h0 : 0 < lam 31 / 2 := by have := lam_pos (by norm_num : (1 : ℝ) < 31); linarith
      have h1' : lam 31 / 2 < 1 := by
        have := lam_le_inv_sub_one (by norm_num : (2 : ℝ) ≤ 31); linarith
      exact Real.log_neg h0 h1'
    exact (div_nonneg_iff.mpr (Or.inr ⟨this.le, hlu.le⟩))
  have hthHiPl : thHi u (BpPlus u⁻¹) (t + (t - s) / 20 - (s - (t - s) / 20)) ≤
      0.7 + 1 / log u⁻¹ := by
    unfold thHi
    rw [div_le_iff_of_neg hlu]
    have hq : exp (-1) * p ≤ (lam (BpPlus u⁻¹) - (t + (t - s) / 20 - (s - (t - s) / 20))) / 2.02 := by
      rw [le_div_iff₀ (by norm_num)]
      have he : exp (-1 : ℝ) ≤ 0.37 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
        norm_num; linarith
      have hlen8 : t + (t - s) / 20 - (s - (t - s) / 20) ≤ 8.8 * (p / 200) := by linarith
      have hep : exp (-1) * p ≤ 0.37 * p := mul_le_mul_of_nonneg_right he hp0.le
      have hlB := hlamB
      norm_num at hlB hlen8 hep ⊢
      linarith
    have hq0 : 0 < exp (-1) * p := by positivity
    have hlu0 : log u ≠ 0 := hlu.ne
    calc (0.7 + 1 / log u⁻¹) * log u = 0.7 * log u + -1 := by
          rw [Real.log_inv, add_mul, div_mul_eq_mul_div, one_mul, div_neg, div_self hlu0]
      _ = log (exp (-1) * p) := by
          rw [Real.log_mul (exp_pos _).ne' hp0.ne', Real.log_exp, hp, Real.log_rpow hu]; ring
      _ ≤ log (max (3 * u) ((lam (BpPlus u⁻¹) - (t + (t - s) / 20 - (s - (t - s) / 20))) / 2.02)) :=
          Real.log_le_log hq0 (le_trans hq (le_max_right _ _))
  have hnosl : ¬ lam (BpPlus u⁻¹) < 17 * u := by
    have h17 : 17 * u ≤ p / 1.2 := by
      have := hup'; have := hp0; norm_num; linarith
    exact not_lt.mpr (le_trans h17 hlamB)
  have hthLoB : 0.7 ≤ thLo u (Bp u⁻¹) := by
    unfold thLo
    rw [le_div_iff_of_neg hlu]
    have hl0 : 0 < lam (Bp u⁻¹) / 2 := by
      have := lam_pos (by linarith : (1 : ℝ) < Bp u⁻¹); linarith
    have hl1 : lam (Bp u⁻¹) / 2 ≤ p := by
      have h := lam_le_two_div (by linarith : (2 : ℝ) ≤ Bp u⁻¹)
      have e : 2 / Bp u⁻¹ = 2 * p := by rw [hBp, div_inv_eq_mul]
      rw [e] at h
      linarith
    calc log (lam (Bp u⁻¹) / 2) ≤ log p := Real.log_le_log hl0 hl1
      _ = 0.7 * log u := Real.log_rpow hu _
  have hthHiZ : thHi u u⁻¹ (t - s) ≤ 1 := by
    unfold thHi
    rw [div_le_iff_of_neg hlu, one_mul]
    exact Real.log_le_log hu (le_trans (by linarith) (le_max_left _ _))
  -- hit part
  have hS1 := hsplit u⁻¹ (u⁻¹ ^ V) I (by rw [le_inv_comm₀ one_pos hu]; linarith) hbig
  have hhit := H u hu hu5 s t I hI hsub h1 h2 𝒲 hW1 hW2
  have hdomI := hdom (exp (𝒲 : ℝ)) u⁻¹ (BpPlus u⁻¹) (Iplus s t) measurableSet_Icc hBpl31.le hBplZ
  have hP3 := HP' u hu huP' y (s - (t - s) / 20) (t + (t - s) / 20) 31 (BpPlus u⁻¹)
    (exp (𝒲 : ℝ)) Dm (fun θ => Dm * psiA a ((𝒲 : ℝ) / (θ * log u⁻¹) - 1))
    (by linarith) (by linarith) (by linarith) (by linarith) le_rfl hBpl31 hBplZ (exp_pos _).le
    (integrableOn_psiA _ _ _ _ _ _ ha0) (hmajθ 31 _ _ le_rfl) hDm hDsu
  rw [if_neg hnosl, add_zero] at hP3
  have hJ3 := int_majorant_le (C₀ := C₀) (η := η) (w := w₀) (u := u) (c := (𝒲 : ℝ))
    (ℓ := log u⁻¹) (lo' := 0) (hi' := 0.7 + 1 / log u⁻¹) (by linarith) hη.le ha0 hDm
    (Icc_subset_Icc hthLo31 hthHiPl)
  -- dense part
  have hdense := HD u hu huD' y s t (exp (𝒲 : ℝ)) Dm (by linarith) (by linarith) h1 (by linarith)
    hDm (fun v hv1 hv2 => hDs v hv1 (le_trans hv2 (by
      rw [hBp, one_div, mul_inv, inv_inv]; linarith)))
  have hP2 := HP' u hu huP' y s t (Bp u⁻¹) u⁻¹ (exp (𝒲 : ℝ)) Dm
    (fun θ => Dm * psiA a ((𝒲 : ℝ) / (θ * log u⁻¹) - 1))
    (by linarith) (by linarith) (by linarith) (by linarith) hB31 hBZ le_rfl (exp_pos _).le
    (integrableOn_psiA _ _ _ _ _ _ ha0) (hmajθ (Bp u⁻¹) _ _ hB31) hDm hDsu
  have hJ2 := int_majorant_le (C₀ := C₀) (η := η) (w := w₀) (u := u) (c := (𝒲 : ℝ))
    (ℓ := log u⁻¹) (lo' := 0.7) (hi' := 1) (by linarith) hη.le ha0 hDm
    (Icc_subset_Icc hthLoB hthHiZ)
  have hsl2 : (if lam u⁻¹ < 17 * u then 17 * Dm * (t - s) / log u⁻¹ else 0) ≤
      17 * Dm * (t - s) / log u⁻¹ := by
    split_ifs
    · exact le_rfl
    · positivity
  -- combine
  set J3 := ∫ θ in Icc (0 : ℝ) (0.7 + 1 / log u⁻¹),
    mfac C₀ η w₀ u θ * psiA a ((𝒲 : ℝ) / (θ * log u⁻¹) - 1) with hJ3def
  set J2 := ∫ θ in Icc (0.7 : ℝ) 1,
    mfac C₀ η w₀ u θ * psiA a ((𝒲 : ℝ) / (θ * log u⁻¹) - 1) with hJ2def
  have hbnd : bnd6 C₀ η w₀ u V a Dm L = Dm * (2.2 * J3 + (1 + η) * J2) + 19 * Dm / log u⁻¹ +
      L * log (log u⁻¹) / log u⁻¹ := rfl
  have hmono1 := hitMass_anti (Z := u⁻¹) (T := Bp u⁻¹) (B := I) hΦV
  have hmono2 := denseMass_anti (Z := u⁻¹) (B := I) hΦV
  have hmono3 := denseMass_mono (Φ := exp (𝒲 : ℝ)) (Z := u⁻¹) hIcc
  have hA : 0 ≤ Dm * (t - s) / log u⁻¹ := by positivity
  have hhit' : hitMass (exp (𝒲 : ℝ)) u⁻¹ (Bp u⁻¹) I ≤
      2 * ((t + (t - s) / 20 - (s - (t - s) / 20)) * (Dm * J3)) +
        L * (t - s) * log (log u⁻¹) / log u⁻¹ := by
    have := mul_le_mul_of_nonneg_left hJ3
      (by linarith : (0 : ℝ) ≤ t + (t - s) / 20 - (s - (t - s) / 20))
    unfold Iplus at hhit hdomI
    beta_reduce at hP3
    linarith
  have hdense' : denseMass (exp (𝒲 : ℝ)) u⁻¹ (Icc s t) ≤
      (1 + η) * ((t - s) * (Dm * J2) + 17 * Dm * (t - s) / log u⁻¹) +
        η * Dm * (t - s) / log u⁻¹ := by
    have h' : potP (exp (𝒲 : ℝ)) u⁻¹ (Bp u⁻¹) u⁻¹ (Icc s t) ≤
        (t - s) * (Dm * J2) + 17 * Dm * (t - s) / log u⁻¹ :=
      hP2.trans (add_le_add (mul_le_mul_of_nonneg_left hJ2 hts.le) hsl2)
    have := mul_le_mul_of_nonneg_left h' (by linarith : (0 : ℝ) ≤ 1 + η)
    linarith
  rw [hbnd]
  have e17 : 17 * Dm * (t - s) / log u⁻¹ = 17 * (Dm * (t - s) / log u⁻¹) := by ring
  have eη : η * Dm * (t - s) / log u⁻¹ = η * (Dm * (t - s) / log u⁻¹) := by ring
  have e19 : 19 * Dm / log u⁻¹ * (t - s) = 19 * (Dm * (t - s) / log u⁻¹) := by ring
  rw [e17] at hdense'
  rw [eη] at hdense'
  have hc : (1 + η) * 17 + η ≤ 19 := by linarith
  have hfin : (1 + η) * (17 * (Dm * (t - s) / log u⁻¹)) + η * (Dm * (t - s) / log u⁻¹) ≤
      19 * (Dm * (t - s) / log u⁻¹) := by nlinarith
  calc nuTh u⁻¹ (u⁻¹ ^ V) I ≤ hitMass (u⁻¹ ^ V) u⁻¹ (Bp u⁻¹) I + denseMass (u⁻¹ ^ V) u⁻¹ I := hS1
    _ ≤ hitMass (exp (𝒲 : ℝ)) u⁻¹ (Bp u⁻¹) I + denseMass (exp (𝒲 : ℝ)) u⁻¹ (Icc s t) :=
        add_le_add hmono1 (hmono2.trans hmono3)
    _ ≤ (Dm * (2.2 * J3 + (1 + η) * J2) + 19 * Dm / log u⁻¹ +
          L * log (log u⁻¹) / log u⁻¹) * (t - s) := by
        rw [add_mul, add_mul, e19]
        have e1 : Dm * (2.2 * J3 + (1 + η) * J2) * (t - s) =
            2 * ((t + (t - s) / 20 - (s - (t - s) / 20)) * (Dm * J3)) +
              (1 + η) * ((t - s) * (Dm * J2)) := by
          rw [show (2.2 : ℝ) = 2 * (11 / 10) by norm_num]; ring
        have e2 : L * log (log u⁻¹) / log u⁻¹ * (t - s) =
            L * (t - s) * log (log u⁻¹) / log u⁻¹ := by ring
        rw [e1, e2]
        linarith

/-- **Interface test: R1(i) from the split** (`S_split → S_9i`, proved).  `(P2)` with `κ = 1` gives
`M(Z)/φ(D) ≤ u`, so `φ(D) ≥ M(Z) Z ≥ Z/(log Z)²` (Mertens); `Φ_el > 10^{10}` from
`(log Z)² = o(Z)`. -/
theorem s9i_of (hsplit : S_split) : S_9i := by
  intro hPB y L hT
  obtain ⟨c, hc, hlim⟩ := hPB
  have hev : ∀ᶠ z in Filter.atTop, c / 2 < mertensM z * log z :=
    hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨z₀, hz₀⟩ := Filter.eventually_atTop.mp hev
  have hev2 : ∀ᶠ z in Filter.atTop, ‖log z ^ 2‖ ≤ (1 / 10 ^ 11) * ‖id z‖ :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (by norm_num)
  obtain ⟨z₁, hz₁⟩ := Filter.eventually_atTop.mp hev2
  obtain ⟨v₀, hv₀, HT⟩ := hT 1 one_pos
  set Z₀ : ℝ := max (max z₀ z₁) (max (exp (2 / c)) (exp 1)) with hZ₀
  have hZ₀pos : 0 < Z₀ := lt_of_lt_of_le (exp_pos 1) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨min v₀ Z₀⁻¹, lt_min hv₀ (inv_pos.mpr hZ₀pos), fun u hu hu9 I hsub => ?_⟩
  have huv : u < v₀ := lt_of_lt_of_le hu9 (min_le_left _ _)
  have huZ : u < Z₀⁻¹ := lt_of_lt_of_le hu9 (min_le_right _ _)
  have hZ : Z₀ < u⁻¹ := by rw [lt_inv_comm₀ hZ₀pos hu]; exact huZ
  have hZz₀ : z₀ ≤ u⁻¹ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hZ.le
  have hZz₁ : z₁ ≤ u⁻¹ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZ.le
  have hZc : exp (2 / c) ≤ u⁻¹ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hZ.le
  have hZe : exp 1 ≤ u⁻¹ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hZ.le
  have hZpos : 0 < u⁻¹ := inv_pos.mpr hu
  have hℓ1 : 1 ≤ log u⁻¹ := by
    have := Real.log_le_log (exp_pos 1) hZe; rwa [Real.log_exp] at this
  have hℓc : 2 / c ≤ log u⁻¹ := by
    have := Real.log_le_log (exp_pos _) hZc; rwa [Real.log_exp] at this
  have hℓ0 : 0 < log u⁻¹ := by linarith
  have hM := hz₀ u⁻¹ hZz₀
  -- every atom in the window has φ(D) ≥ Φ_el
  have hatom : ∀ D ∈ (primesUpTo u⁻¹).powerset, atomPos D ∈ I → PhiEl u⁻¹ ≤ phiD D := by
    intro D hD hDI
    have hφ : 1 ≤ phiD D :=
      one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
    have hx := hsub hDI
    have hxy : |atomPos D - y| < 24 * u := by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have h1 := (HT u hu huv).1 (atomPos D) hxy
    have h2 : mertensM u⁻¹ / phiD D ≤ nu u⁻¹ {atomPos D} := by
      unfold nu
      have := Finset.single_le_sum (f := fun D' => if atomPos D' ∈ ({atomPos D} : Set ℝ) then
          mertensM u⁻¹ / phiD D' else 0) (fun D' hD' => by
            have : 1 ≤ phiD D' := one_le_phiD D' (fun p hp =>
              Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD' hp))
            split_ifs
            · exact div_nonneg (mertensM_nonneg _) (by linarith)
            · exact le_rfl) hD
      simpa using this
    have h3 : mertensM u⁻¹ / phiD D ≤ u := by linarith
    have h4 : mertensM u⁻¹ * u⁻¹ ≤ phiD D := by
      rw [div_le_iff₀ (by linarith)] at h3
      have := mul_le_mul_of_nonneg_right h3 (inv_pos.mpr hu).le
      have e : u * phiD D * u⁻¹ = phiD D := by field_simp
      linarith
    have h5 : 1 / log u⁻¹ ^ 2 ≤ mertensM u⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / log u⁻¹ ≤ c / 2 := by
        rw [div_le_iff₀ hℓ0]; rw [div_le_iff₀ hc] at hℓc; linarith
      have h6 : 1 ≤ mertensM u⁻¹ * log u⁻¹ * log u⁻¹ := by
        have := mul_le_mul_of_nonneg_right (le_trans this hM.le) hℓ0.le
        rwa [div_mul_cancel₀ _ hℓ0.ne'] at this
      nlinarith
    unfold PhiEl
    calc u⁻¹ / log u⁻¹ ^ 2 = 1 / log u⁻¹ ^ 2 * u⁻¹ := by ring
      _ ≤ mertensM u⁻¹ * u⁻¹ := mul_le_mul_of_nonneg_right h5 hZpos.le
      _ ≤ phiD D := h4
  have hnu : nu u⁻¹ I ≤ nuTh u⁻¹ (PhiEl u⁻¹) I := by
    unfold nu nuTh
    refine Finset.sum_le_sum fun D hD => ?_
    by_cases hDI : atomPos D ∈ I
    · rw [if_pos hDI, if_pos ⟨hDI, hatom D hD hDI⟩]
    · rw [if_neg hDI, if_neg (fun h => hDI h.1)]
  have hΦ : (10 : ℝ) ^ 10 < PhiEl u⁻¹ := by
    have h := hz₁ u⁻¹ hZz₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), id,
      abs_of_pos hZpos] at h
    unfold PhiEl
    rw [lt_div_iff₀ (by positivity)]
    have hl2 : 0 < log u⁻¹ ^ 2 := by positivity
    nlinarith
  have hS := hsplit u⁻¹ (PhiEl u⁻¹) I (by linarith [Real.add_one_le_exp (1 : ℝ)]) hΦ
  have hd := denseMass_anti (Z := u⁻¹) (B := I) (le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) hΦ.le)
  linarith

/-- **What remains open** (the final plug-in): with `s6_of`, `s8_of`, `s9b_of`, `s9i_of` proved
above, `CoreR1'` (hence `CoreR1`) follows from the ten open tasks, each given with the signature of
its proof (the sections its proof may use). -/
theorem coreR1'_of_open_tasks (t_dom : S_dom) (t_split : S_split) (t_PM : S_PM)
    (t_P : S_PM → S_P) (t_D1 : S_D1) (t_D : S_D1 → S_D) (t_R : S_R) (t_7a : S_7a) (t_7b : S_7b)
    (t_9a : S_dom → S_P → S_7b → S_9a) : CoreR1' :=
  coreR1'_of_tasks' t_dom t_split t_PM t_P t_D1 t_D t_R s6_of t_7a t_7b s8_of s9i_of t_9a s9b_of

theorem coreR1_of_open_tasks (t_dom : S_dom) (t_split : S_split) (t_PM : S_PM)
    (t_P : S_PM → S_P) (t_D1 : S_D1) (t_D : S_D1 → S_D) (t_R : S_R) (t_7a : S_7a) (t_7b : S_7b)
    (t_9a : S_dom → S_P → S_7b → S_9a) : CoreR1 :=
  coreR1_of_coreR1' (coreR1'_of_open_tasks t_dom t_split t_PM t_P t_D1 t_D t_R t_7a t_7b t_9a)

end Core

end E50

/-! ## Section task dom (proved separately, verified) -/
section CoreTask_dom
open E50 E50.Core

/- ## TASK dom: section S_dom of the proof of CoreR1

Plan from the blueprint (paper notation; `Z = u⁻¹`; see the definitions in part B.1 above):

### S_dom (domination) — open
`comp Φ Z T B ≤ potP Φ Z 31 T B` for measurable B, 31 ≤ T ≤ Z. Source: I.§4 "Domination".
Unchanged for the real primes. Outline: for t ∈ (31, T], `primesLt t` ⊂ 𝒫_Z, so
g_t(B)/log t = Σ_{D′⊂𝒫_Z} 𝟙[t ∈ T₁(D′), Φ ≤ φ(D′)(t−1)]/(φ(D′)(t−1) log t); swap the finite sum
and the integral (`integral_finset_sum`), turn ∫_{31}^{T} 𝟙_{T₁(D′)} into the set integral over
T₁(D′) ⊂ (31, T]; drop the threshold indicator (integrand ≥ 0) when D′ ∈ 𝒮, and note the term is
0 when D′ ∉ 𝒮. Sub-lemmas: `g_eq_sum_powerset`, `integrableOn_srcRange`. 150–250 lines. Mathlib:
`integral_finset_sum`, `setIntegral_mono_set`, `integral_indicator`. P = 0.99. Checked: T = 31.
-/

open MeasureTheory

noncomputable def tdom_f (Φ T : ℝ) (B : Set ℝ) (D : Finset ℕ) (t : ℝ) : ℝ :=
  if t ∈ srcRange 31 T B D ∧ Φ ≤ phiD D * (t - 1) then 1 / (phiD D * (t - 1) * Real.log t) else 0

noncomputable def tdom_G (T : ℝ) (B : Set ℝ) (D : Finset ℕ) (t : ℝ) : ℝ :=
  (srcRange 31 T B D).indicator (fun t => 1 / phiD D * (1 / ((t - 1) * Real.log t))) t

theorem tdom_mem_primesLt {p : ℕ} {t : ℝ} : p ∈ primesLt t ↔ p.Prime ∧ (p : ℝ) < t := by
  unfold primesLt
  rw [Nat.mem_primesBelow, Nat.lt_ceil]
  tauto

theorem tdom_mem_primesUpTo {p : ℕ} {Z : ℝ} : p ∈ primesUpTo Z ↔ p.Prime ∧ p ≤ ⌊Z⌋₊ := by
  unfold primesUpTo
  rw [Nat.mem_primesBelow, Nat.lt_succ_iff]
  tauto

theorem tdom_phiD_pos {D : Finset ℕ} {Z : ℝ} (hD : D ⊆ primesUpTo Z) : 0 < phiD D := by
  unfold phiD
  refine Finset.prod_pos fun p hp => ?_
  have := (tdom_mem_primesUpTo.1 (hD hp)).1.two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  linarith

theorem tdom_M_nonneg (Z : ℝ) : 0 ≤ mertensM Z := by
  unfold mertensM
  refine Finset.prod_nonneg fun p hp => ?_
  have := (tdom_mem_primesUpTo.1 hp).1.two_le
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast this
  have : 1 / (p : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

theorem tdom_g (Φ Z T t : ℝ) (B : Set ℝ) (ht : t ∈ Ioc 31 T) (hTZ : T ≤ Z) :
    g Φ t B / Real.log t = ∑ D ∈ (primesUpTo Z).powerset, tdom_f Φ T B D t := by
  have hsub : (primesLt t).powerset ⊆ (primesUpTo Z).powerset := by
    intro D hD
    rw [Finset.mem_powerset] at *
    intro p hp
    have := tdom_mem_primesLt.1 (hD hp)
    exact tdom_mem_primesUpTo.2 ⟨this.1, Nat.le_floor (by linarith [this.2, ht.2])⟩
  unfold g
  rw [Finset.sum_div]
  refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
  · refine Finset.sum_congr rfl fun D hD => ?_
    rw [Finset.mem_powerset] at hD
    have hall : ∀ p ∈ D, (p : ℝ) < t := fun p hp => (tdom_mem_primesLt.1 (hD hp)).2
    have key : (t ∈ srcRange 31 T B D ∧ Φ ≤ phiD D * (t - 1)) ↔
        (Φ ≤ phiD D * (t - 1) ∧ atomPos D + lam t ∈ B) := by
      constructor
      · rintro ⟨⟨_, _, _, h⟩, h2⟩; exact ⟨h2, h⟩
      · rintro ⟨h2, h⟩; exact ⟨⟨ht.1, ht.2, hall, h⟩, h2⟩
    unfold tdom_f
    by_cases hc : Φ ≤ phiD D * (t - 1) ∧ atomPos D + lam t ∈ B
    · rw [if_pos hc, if_pos (key.2 hc), div_div]
    · rw [if_neg hc, if_neg (fun h => hc (key.1 h)), zero_div]
  · intro D hD hD'
    rw [Finset.mem_powerset] at hD hD'
    unfold tdom_f
    rw [if_neg]
    rintro ⟨⟨_, _, hall, _⟩, _⟩
    apply hD'
    intro p hp
    exact tdom_mem_primesLt.2 ⟨(tdom_mem_primesUpTo.1 (hD hp)).1, hall p hp⟩

theorem tdom_srcRange_meas (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B) (D : Finset ℕ) :
    MeasurableSet (srcRange 31 T B D) := by
  have h1 : MeasurableSet {t : ℝ | ∀ p ∈ D, (p : ℝ) < t} := by
    have : {t : ℝ | ∀ p ∈ D, (p : ℝ) < t} = ⋂ p ∈ D, Ioi (p : ℝ) := by
      ext t; simp
    rw [this]
    exact Finset.measurableSet_biInter D fun p _ => measurableSet_Ioi
  have hlam : Measurable fun t : ℝ => atomPos D + lam t := by
    unfold lam
    fun_prop
  have h2 : MeasurableSet ((fun t : ℝ => atomPos D + lam t) ⁻¹' B) := hlam hB
  have : srcRange 31 T B D = Ioi 31 ∩ Iic T ∩ {t : ℝ | ∀ p ∈ D, (p : ℝ) < t} ∩
      ((fun t : ℝ => atomPos D + lam t) ⁻¹' B) := by
    ext t; simp [srcRange, and_assoc]
  rw [this]
  exact ((measurableSet_Ioi.inter measurableSet_Iic).inter h1).inter h2

theorem tdom_point {D : Finset ℕ} {Z : ℝ} (hD : D ⊆ primesUpTo Z) (Φ T : ℝ) (B : Set ℝ) (t : ℝ) :
    0 ≤ tdom_f Φ T B D t ∧ tdom_f Φ T B D t ≤ tdom_G T B D t := by
  have hφ := tdom_phiD_pos hD
  by_cases hs : t ∈ srcRange 31 T B D
  · have h31 : 31 < t := hs.1
    have h1 : 0 < t - 1 := by linarith
    have h2 : 0 < Real.log t := Real.log_pos (by linarith)
    have hv : 0 ≤ 1 / (phiD D * (t - 1) * Real.log t) := by positivity
    unfold tdom_f tdom_G
    rw [Set.indicator_of_mem hs]
    have e : 1 / (phiD D * (t - 1) * Real.log t) = 1 / phiD D * (1 / ((t - 1) * Real.log t)) := by
      field_simp
    by_cases hc : Φ ≤ phiD D * (t - 1)
    · rw [if_pos ⟨hs, hc⟩, e]; exact ⟨by rw [← e]; exact hv, le_rfl⟩
    · rw [if_neg (fun h => hc h.2)]
      exact ⟨le_rfl, by rw [← e]; exact hv⟩
  · have : tdom_f Φ T B D t = 0 := by
      unfold tdom_f; rw [if_neg (fun h => hs h.1)]
    have h0 : tdom_G T B D t = 0 := by
      unfold tdom_G; rw [Set.indicator_of_notMem hs]
    rw [this, h0]; exact ⟨le_rfl, le_rfl⟩

theorem tdom_hint (T : ℝ) (B : Set ℝ) (D : Finset ℕ) :
    IntegrableOn (fun t : ℝ => 1 / ((t - 1) * Real.log t)) (srcRange 31 T B D) := by
  have hc : ContinuousOn (fun t : ℝ => 1 / ((t - 1) * Real.log t)) (Icc 31 T) := by
    refine continuousOn_const.div (ContinuousOn.mul (by fun_prop) ?_) ?_
    · exact Real.continuousOn_log.mono (fun t ht => by simp only [mem_compl_iff, mem_singleton_iff]; linarith [ht.1])
    · intro t ht
      have : 0 < t - 1 := by linarith [ht.1]
      have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity
  refine (hc.integrableOn_Icc).mono_set ?_
  intro t ht
  exact ⟨le_of_lt ht.1, ht.2.1⟩

theorem tdom_G_int {D : Finset ℕ} (T : ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    Integrable (tdom_G T B D) := by
  unfold tdom_G
  exact (integrable_indicator_iff (tdom_srcRange_meas T B hB D)).2 ((tdom_hint T B D).const_mul (1 / phiD D))

theorem tdom_f_int {D : Finset ℕ} {Z : ℝ} (hD : D ⊆ primesUpTo Z) (Φ T : ℝ) (B : Set ℝ)
    (hB : MeasurableSet B) : Integrable (tdom_f Φ T B D) := by
  have hm : Measurable (tdom_f Φ T B D) := by
    have : tdom_f Φ T B D = (srcRange 31 T B D ∩ {t | Φ ≤ phiD D * (t - 1)}).indicator
        (fun t => 1 / (phiD D * (t - 1) * Real.log t)) := by
      funext t
      unfold tdom_f
      by_cases h : t ∈ srcRange 31 T B D ∧ Φ ≤ phiD D * (t - 1)
      · rw [if_pos h, Set.indicator_of_mem (show t ∈ _ from h)]
      · rw [if_neg h, Set.indicator_of_notMem (show t ∉ _ from h)]
    rw [this]
    refine Measurable.indicator (by fun_prop) ((tdom_srcRange_meas T B hB D).inter ?_)
    exact measurableSet_le measurable_const (by fun_prop)
  refine (tdom_G_int (D := D) T B hB).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have := tdom_point hD Φ T B t
  rw [Real.norm_of_nonneg this.1]; exact this.2

theorem tdom_term {D : Finset ℕ} {Z : ℝ} (hD : D ⊆ primesUpTo Z) (Φ T : ℝ) (B : Set ℝ)
    (hB : MeasurableSet B) (hT : 31 ≤ T) :
    ∫ t in Ioc 31 T, tdom_f Φ T B D t ≤
      if ∃ t ∈ srcRange 31 T B D, Φ ≤ phiD D * (t - 1) then
        1 / phiD D * ∫ t in srcRange 31 T B D, 1 / ((t - 1) * Real.log t) else 0 := by
  have hsub : srcRange 31 T B D ⊆ Ioc 31 T := fun t ht => ⟨ht.1, ht.2.1⟩
  split_ifs with h
  · calc ∫ t in Ioc 31 T, tdom_f Φ T B D t ≤ ∫ t in Ioc 31 T, tdom_G T B D t := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => (tdom_point hD Φ T B t).1)
            (tdom_G_int T B hB).integrableOn (Filter.Eventually.of_forall fun t => (tdom_point hD Φ T B t).2)
      _ = 1 / phiD D * ∫ t in srcRange 31 T B D, 1 / ((t - 1) * Real.log t) := by
          unfold tdom_G
          rw [setIntegral_indicator (tdom_srcRange_meas T B hB D), Set.inter_eq_right.2 hsub,
            integral_const_mul]
  · have : ∀ t, tdom_f Φ T B D t = 0 := by
      intro t
      unfold tdom_f
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h ⟨t, h1, h2⟩
    simp [this]

theorem t_dom : S_dom := by
  intro Φ Z T B hB hT hTZ
  unfold comp potP
  rw [intervalIntegral.integral_of_le hT]
  have h1 : ∫ t in Ioc (31 : ℝ) T, g Φ t B / Real.log t =
      ∫ t in Ioc (31 : ℝ) T, ∑ D ∈ (primesUpTo Z).powerset, tdom_f Φ T B D t :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht => tdom_g Φ Z T t B ht hTZ)
  rw [h1, integral_finsetSum _ (fun D hD =>
    (tdom_f_int (Finset.mem_powerset.1 hD) Φ T B hB).integrableOn), Finset.mul_sum]
  refine Finset.sum_le_sum fun D hD => ?_
  have hD' := Finset.mem_powerset.1 hD
  have := tdom_term hD' Φ T B hB hT
  have hM := tdom_M_nonneg Z
  split_ifs at this ⊢
  · calc mertensM Z * _ ≤ mertensM Z * (1 / phiD D * ∫ t in srcRange 31 T B D, 1 / ((t - 1) * Real.log t)) :=
          mul_le_mul_of_nonneg_left this hM
      _ = _ := by ring
  · have : mertensM Z * ∫ t in Ioc 31 T, tdom_f Φ T B D t ≤ mertensM Z * 0 :=
      mul_le_mul_of_nonneg_left (by assumption) hM
    simpa using this
end CoreTask_dom

/-! ## Section task split (proved separately, verified) -/
section CoreTask_split
open E50 E50.Core

/- ## TASK split: section S_split of the proof of CoreR1

Plan from the blueprint (paper notation; `Z = u⁻¹`; see the definitions in part B.1 above):

### S_split (last-prime split) — open
For 1 ≤ Z, Φ > 10^{10}: `nuTh Z Φ B ≤ hitMass Φ Z (Bp Z) B + denseMass Φ Z B`. Source: Lemma 2,
REALPRIMES §2.3 §6 item 1. Outline: each atom D with φ(D) ≥ Φ is nonempty with P⁺(D) ≥ 31
(φ(𝒫∩[2,31)) = 1 021 870 080 < 10^{10}); if P⁺(D) > B′ it is a dense term, else it is the term
D = D′ ∪ {p} of `hit_identity` (preamble) at p = P⁺(D) ∈ [31, B′] ⊂ [31, Z]. Sum over p via
`Finset.sum_fiberwise_of_maps_to`, `Finset.max'`. 120–200 lines. P = 0.99.
-/


lemma tsplit_phi_small (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (h : ∀ p ∈ D, p < 31) :
    phiD D ≤ 1021870080 := by
  have hsub : D ⊆ Nat.primesBelow 31 := by
    intro p hp
    rw [Nat.mem_primesBelow]; exact ⟨h p hp, hD p hp⟩
  have hP : Nat.primesBelow 31 = {2,3,5,7,11,13,17,19,23,29} := by decide
  have hval : phiD (Nat.primesBelow 31) = 1021870080 := by
    rw [hP]; unfold phiD
    simp [Finset.prod_insert]
    norm_num
  have hpr : ∀ p ∈ Nat.primesBelow 31, p.Prime := fun p hp => (Nat.mem_primesBelow.mp hp).2
  have := Finset.prod_sdiff hsub (f := fun p : ℕ => ((p : ℝ) - 1))
  have h1 : 1 ≤ phiD (Nat.primesBelow 31 \ D) :=
    one_le_phiD _ (fun p hp => hpr p (Finset.sdiff_subset hp))
  have hn : 0 ≤ phiD D := le_trans zero_le_one (one_le_phiD D hD)
  unfold phiD at *
  rw [← hval, ← this]
  nlinarith

lemma tsplit_term_nonneg (Z Φ : ℝ) (B : Set ℝ) (hZ : 0 ≤ Z) (D : Finset ℕ) (hD : D ∈ (primesUpTo Z).powerset) :
    0 ≤ (if Φ ≤ phiD D ∧ atomPos D ∈ B then mertensM Z / phiD D else 0) := by
  split_ifs
  · have hpr : ∀ p ∈ D, p.Prime := fun p hp =>
      ((mem_primesUpTo hZ).mp (Finset.mem_powerset.mp hD hp)).1
    exact div_nonneg (mertensM_nonneg Z) (le_trans zero_le_one (one_le_phiD D hpr))
  · exact le_rfl

lemma tsplit_point (Z Φ : ℝ) (B : Set ℝ) (hZ : 1 ≤ Z) (hΦ : 10 ^ 10 < Φ)
    (D : Finset ℕ) (hD : D ∈ (primesUpTo Z).powerset) :
    (if atomPos D ∈ B ∧ Φ ≤ phiD D then mertensM Z / phiD D else 0) ≤
      (if atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D then mertensM Z / phiD D else 0)
      + ∑ p ∈ (primesUpTo (Bp Z)).filter (fun p => 31 ≤ p),
          (if (p ∈ D ∧ ∀ q ∈ D, q ≤ p) then
            (if Φ ≤ phiD D ∧ atomPos D ∈ B then mertensM Z / phiD D else 0) else 0) := by
  have hZ0 : 0 ≤ Z := le_trans zero_le_one hZ
  have hpr : ∀ p ∈ D, p.Prime := fun p hp =>
      ((mem_primesUpTo hZ0).mp (Finset.mem_powerset.mp hD hp)).1
  have hq : 0 ≤ mertensM Z / phiD D :=
    div_nonneg (mertensM_nonneg Z) (le_trans zero_le_one (one_le_phiD D hpr))
  have hdn : 0 ≤ (if atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D then mertensM Z / phiD D else 0) := by
    split_ifs
    · exact hq
    · exact le_refl _
  by_cases hc : atomPos D ∈ B ∧ Φ ≤ phiD D
  · have hc' : Φ ≤ phiD D ∧ atomPos D ∈ B := ⟨hc.2, hc.1⟩
    simp only [if_pos hc']
    have hsn : ∀ p ∈ (primesUpTo (Bp Z)).filter (fun p => 31 ≤ p),
        0 ≤ (if (p ∈ D ∧ ∀ q ∈ D, q ≤ p) then mertensM Z / phiD D else 0) := by
      intro p _
      split_ifs
      · exact hq
      · exact le_refl _
    by_cases hd : ∃ p ∈ D, Bp Z < (p : ℝ)
    · rw [if_pos hc, if_pos ⟨hc.1, hd, hc.2⟩]
      have := Finset.sum_nonneg hsn
      linarith
    · push Not at hd
      have hne : D.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        have h1 : phiD ∅ = 1 := by simp [phiD]
        have := hc.2; rw [h1] at this; linarith
      have hpD : D.max' hne ∈ D := Finset.max'_mem D hne
      have h31 : 31 ≤ D.max' hne := by
        by_contra hlt
        push Not at hlt
        have hall : ∀ q ∈ D, q < 31 := fun q hq =>
          lt_of_le_of_lt (Finset.le_max' D q hq) hlt
        have := tsplit_phi_small D hpr hall
        have := hc.2
        linarith
      have hmem : D.max' hne ∈ (primesUpTo (Bp Z)).filter (fun p => 31 ≤ p) := by
        rw [Finset.mem_filter, mem_primesUpTo (show 0 ≤ Bp Z from Real.rpow_nonneg hZ0 _)]
        exact ⟨⟨hpr _ hpD, hd _ hpD⟩, h31⟩
      have hsingle := Finset.single_le_sum hsn hmem
      rw [if_pos ⟨hpD, fun q hq => Finset.le_max' D q hq⟩] at hsingle
      rw [if_pos hc]
      linarith
  · rw [if_neg hc]
    have hsn : ∀ p ∈ (primesUpTo (Bp Z)).filter (fun p => 31 ≤ p),
        0 ≤ (if (p ∈ D ∧ ∀ q ∈ D, q ≤ p) then
            (if Φ ≤ phiD D ∧ atomPos D ∈ B then mertensM Z / phiD D else 0) else 0) := by
      intro p _
      split_ifs
      · exact hq
      · exact le_refl _
      · exact le_refl _
    have := Finset.sum_nonneg hsn
    linarith

theorem t_split : S_split := by
  intro Z Φ B hZ hΦ
  have hZ0 : 0 ≤ Z := le_trans zero_le_one hZ
  unfold nuTh denseMass hitMass
  calc _ ≤ ∑ D ∈ (primesUpTo Z).powerset,
      ((if atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D then mertensM Z / phiD D else 0)
      + ∑ p ∈ (primesUpTo (Bp Z)).filter (fun p => 31 ≤ p),
          (if (p ∈ D ∧ ∀ q ∈ D, q ≤ p) then
            (if Φ ≤ phiD D ∧ atomPos D ∈ B then mertensM Z / phiD D else 0) else 0)) :=
        Finset.sum_le_sum (fun D hD => tsplit_point Z Φ B hZ hΦ D hD)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [Finset.mem_filter] at hp
      have hBp : 0 ≤ Bp Z := Real.rpow_nonneg hZ0 _
      obtain ⟨hpr, hpB⟩ := (mem_primesUpTo hBp).mp hp.1
      have hBZ : Bp Z ≤ Z := by
        unfold Bp
        calc Z ^ (0.7 : ℝ) ≤ Z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)
          _ = Z := Real.rpow_one Z
      rw [hit_identity Φ Z p hpr (le_trans hpB hBZ) B, Finset.sum_filter]
end CoreTask_split

/-! ## Section task PM (proved separately, verified) -/
section CoreTask_PM
open E50 E50.Core

/- ## TASK PM: section S_PM of the proof of CoreR1

Plan from the blueprint (paper notation; `Z = u⁻¹`; see the definitions in part B.1 above):

### S_PM (Mertens factor, F1) — open
PrimeBounds ⇒ ∃ C₀ ≥ 1, ∀ η > 0, ∃ w₀ > 0: for 0 < w ≤ 1/60, Z ≥ 3/w, c̃(w,Z) ≤ C₀, and
c̃ ≤ 1 + η when w ≤ w₀. Source: I.§4 step 3; REVIEW15 Part 5, REVIEW16 Q5. Real primes: the rate
(R1′) is replaced by the limit c of M(z) log z; this is where F1 enters. Outline: f(z) := M(z) log z
→ c > 0; f > 0 on [60, ∞) and M is a step function, so f ∈ [m₀, m₁] there (on [60, z₀] use
M(z₀) log 60 ≤ f ≤ log z₀); bracket ≤ m₁/m₀; (1 + 4w) ≤ 1.07; ℓ/(ℓ − log 4) ≤ log 60/log 15 for
ℓ = log(1/w) ≥ log 60. For η: pick z₀ with |f/c − 1| ≤ η/4 beyond z₀, then w₀ ≤ 1/z₀ small enough
that (1 + 4w₀)(1 + η/4)/(1 − η/4)·ℓ₀/(ℓ₀ − log 4) ≤ 1 + η. 120–200 lines. Mathlib:
`Filter.Tendsto`, `Metric.tendsto_atTop`, `Real.log` monotonicity. P = 0.99. Numerically C₀ ≈ 2.1.
-/


theorem tPM_M_pos (z : ℝ) : 0 < mertensM z := by
  unfold mertensM
  refine Finset.prod_pos fun p hp => ?_
  have := one_le_of_mem_primesUpTo hp
  have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
  linarith

theorem tPM_M_le_one (z : ℝ) : mertensM z ≤ 1 := by
  unfold mertensM
  refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
  · have := one_le_of_mem_primesUpTo hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  · have h : (0 : ℝ) < 1 / (p : ℝ) := by
      have := one_le_of_mem_primesUpTo hp
      positivity
    linarith

theorem tPM_M_anti {z z' : ℝ} (hz : 0 ≤ z) (h : z ≤ z') : mertensM z' ≤ mertensM z := by
  have hsub : primesUpTo z ⊆ primesUpTo z' := by
    intro p hp
    rw [mem_primesUpTo hz] at hp
    rw [mem_primesUpTo (hz.trans h)]
    exact ⟨hp.1, hp.2.trans h⟩
  unfold mertensM
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ p ∈ primesUpTo z' \ primesUpTo z, (1 - 1 / (p : ℝ)) ≤ 1 := by
    refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
    · have := one_le_of_mem_primesUpTo (Finset.mem_sdiff.1 hp).1
      have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
      linarith
    · have h : (0 : ℝ) < 1 / (p : ℝ) := by
        have := one_le_of_mem_primesUpTo (Finset.mem_sdiff.1 hp).1
        positivity
      linarith
  have h2 : 0 ≤ ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ)) := (tPM_M_pos z).le
  nlinarith

theorem tPM_bounds (c : ℝ) (hc : 0 < c)
    (ht : Filter.Tendsto (fun z : ℝ => mertensM z * Real.log z) Filter.atTop (nhds c)) :
    ∃ m0 m1 : ℝ, 0 < m0 ∧ ∀ z : ℝ, 60 ≤ z → m0 ≤ mertensM z * Real.log z ∧
      mertensM z * Real.log z ≤ m1 := by
  have hev := ht.eventually (Ioo_mem_nhds (show c / 2 < c by linarith) (show c < 2 * c by linarith))
  obtain ⟨z1, hz1⟩ := Filter.eventually_atTop.1 hev
  set z0 := max z1 60 with hz0
  have h60 : (60 : ℝ) ≤ z0 := le_max_right _ _
  have hl60 : 0 < Real.log 60 := Real.log_pos (by norm_num)
  refine ⟨min (c / 2) (mertensM z0 * Real.log 60), max (2 * c) (Real.log z0), ?_, ?_⟩
  · exact lt_min (by linarith) (mul_pos (tPM_M_pos _) hl60)
  · intro z hz
    by_cases hzz : z0 ≤ z
    · have := hz1 z (le_trans (le_max_left _ _) hzz)
      exact ⟨le_trans (min_le_left _ _) this.1.le, le_trans this.2.le (le_max_left _ _)⟩
    · push_neg at hzz
      have hlz : 0 < Real.log z := Real.log_pos (by linarith)
      constructor
      · refine le_trans (min_le_right _ _) ?_
        have h1 := tPM_M_anti (by linarith) hzz.le
        have h2 : Real.log 60 ≤ Real.log z := Real.log_le_log (by norm_num) hz
        have := tPM_M_pos z
        nlinarith [tPM_M_pos z0]
      · refine le_trans ?_ (le_max_right _ _)
        have h2 : Real.log z ≤ Real.log z0 := Real.log_le_log (by linarith) hzz.le
        have := tPM_M_le_one z
        nlinarith

theorem tPM_log (w : ℝ) (hw : 0 < w) : Real.log (4 * w)⁻¹ = Real.log w⁻¹ - Real.log 4 := by
  rw [Real.log_inv, Real.log_mul (by norm_num) hw.ne', Real.log_inv]
  ring

theorem tPM_fac_le2 (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1 / 60) :
    Real.log w⁻¹ / Real.log (4 * w)⁻¹ ≤ 2 := by
  rw [tPM_log w hw]
  have h4 : 2 * Real.log 4 ≤ Real.log w⁻¹ := by
    have : Real.log 16 ≤ Real.log w⁻¹ :=
      Real.log_le_log (by norm_num) ((le_inv_comm₀ (by norm_num) hw).2 (by norm_num; linarith))
    have e : Real.log 16 = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem tPM_fac_small (e : ℝ) (he : 0 < e) :
    ∃ w1 : ℝ, 0 < w1 ∧ ∀ w : ℝ, 0 < w → w ≤ w1 →
      Real.log w⁻¹ / Real.log (4 * w)⁻¹ ≤ 1 + e := by
  have hp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨min (1 / 60) (Real.exp (-((1 + e) * Real.log 4 / e))), lt_min (by norm_num) (Real.exp_pos _), ?_⟩
  intro w hw hwle
  have hw60 : w ≤ 1 / 60 := hwle.trans (min_le_left _ _)
  have hwe : w ≤ Real.exp (-((1 + e) * Real.log 4 / e)) := hwle.trans (min_le_right _ _)
  have hL : (1 + e) * Real.log 4 / e ≤ Real.log w⁻¹ := by
    rw [Real.log_inv]
    have := Real.log_le_log hw hwe
    rw [Real.log_exp] at this
    linarith
  have h4 : 2 * Real.log 4 ≤ Real.log w⁻¹ := by
    have : Real.log 16 ≤ Real.log w⁻¹ :=
      Real.log_le_log (by norm_num) ((le_inv_comm₀ (by norm_num) hw).2 (by norm_num; linarith))
    have e' : Real.log 16 = 2 * Real.log 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  rw [tPM_log w hw, div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ he] at hL
  nlinarith

theorem tPM_L_ge (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1 / 60) :
    2 * Real.log 4 ≤ Real.log w⁻¹ := by
  have : Real.log 16 ≤ Real.log w⁻¹ :=
    Real.log_le_log (by norm_num) ((le_inv_comm₀ (by norm_num) hw).2 (by norm_num; linarith))
  have e : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

theorem tPM_fac_nonneg (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1 / 60) :
    0 ≤ Real.log w⁻¹ / Real.log (4 * w)⁻¹ := by
  rw [tPM_log w hw]
  have := tPM_L_ge w hw hw1
  have hp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact div_nonneg (by linarith) (by linarith)

theorem tPM_inv_ge (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1 / 60) : (60 : ℝ) ≤ w⁻¹ :=
  (le_inv_comm₀ (by norm_num) hw).2 (by norm_num; linarith)

theorem t_PM : S_PM := by
  intro hPB
  obtain ⟨c, hc, ht⟩ := hPB
  obtain ⟨m0, m1, hm0, hmb⟩ := tPM_bounds c hc ht
  have hm1 : 0 < m1 := lt_of_lt_of_le hm0 (le_trans (hmb 60 le_rfl).1 (hmb 60 le_rfl).2)
  refine ⟨max 1 ((1 + 4 / 60) * (m1 / m0) * 2), le_max_left _ _, ?_⟩
  intro η hη
  set e1 : ℝ := min η 1 / 4 with he1
  have he1pos : 0 < e1 := by positivity
  have he1le : e1 ≤ 1 / 4 := by
    have : min η 1 ≤ 1 := min_le_right _ _
    rw [he1]; linarith
  have he1η : 4 * e1 ≤ η := by
    have : min η 1 ≤ η := min_le_left _ _
    rw [he1]; linarith
  set δ : ℝ := e1 / 3 with hδ
  have hδpos : 0 < δ := by positivity
  have hev := ht.eventually (Ioo_mem_nhds (show c * (1 - δ) < c by nlinarith)
    (show c < c * (1 + δ) by nlinarith))
  obtain ⟨z1, hz1⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨w1, hw1, hw1f⟩ := tPM_fac_small e1 he1pos
  have hZ1 : 0 < max z1 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min (min (1 / max z1 1) w1) (e1 / 4), lt_min (lt_min (by positivity) hw1) (by positivity), ?_⟩
  intro w Z hw hw60 hZ
  have hW60 := tPM_inv_ge w hw hw60
  have hZ3 : 3 * w⁻¹ ≤ Z := by rwa [div_eq_mul_inv] at hZ
  have hZ60 : (60 : ℝ) ≤ Z := by linarith
  have hfW := hmb _ hW60
  have hfZ := hmb _ hZ60
  have hfWpos : 0 < mertensM w⁻¹ * Real.log w⁻¹ := lt_of_lt_of_le hm0 hfW.1
  have hs0 := tPM_fac_nonneg w hw hw60
  have hs2 := tPM_fac_le2 w hw hw60
  unfold mertBr
  have hr0 : 0 ≤ mertensM Z * Real.log Z / (mertensM w⁻¹ * Real.log w⁻¹) :=
    div_nonneg (le_trans hm0.le hfZ.1) hfWpos.le
  have hw0 : 0 ≤ 1 + 4 * w := by linarith
  constructor
  · have hr : mertensM Z * Real.log Z / (mertensM w⁻¹ * Real.log w⁻¹) ≤ m1 / m0 :=
      div_le_div₀ hm1.le hfZ.2 hm0 hfW.1
    have : (1 + 4 * w) * (mertensM Z * Real.log Z / (mertensM w⁻¹ * Real.log w⁻¹)) *
        (Real.log w⁻¹ / Real.log (4 * w)⁻¹) ≤ (1 + 4 / 60) * (m1 / m0) * 2 := by
      gcongr
      · linarith
    exact this.trans (le_max_right _ _)
  · intro hwle
    have hwa : w ≤ 1 / max z1 1 := hwle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hwb : w ≤ w1 := hwle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hwc : w ≤ e1 / 4 := hwle.trans (min_le_right _ _)
    have hWz : max z1 1 ≤ w⁻¹ := by
      rw [le_inv_comm₀ hZ1 hw]; simpa using hwa
    have hzW : z1 ≤ w⁻¹ := (le_max_left _ _).trans hWz
    have hzZ : z1 ≤ Z := by linarith [le_max_right z1 1]
    have h1 := hz1 _ hzW
    have h2 := hz1 _ hzZ
    have hr : mertensM Z * Real.log Z / (mertensM w⁻¹ * Real.log w⁻¹) ≤ 1 + e1 := by
      rw [div_le_iff₀ hfWpos]
      have a1 := h1.1
      have a2 := h2.2
      have : c * (1 + δ) ≤ (1 + e1) * (c * (1 - δ)) := by
        have : 0 ≤ c * (e1 * (1 - e1)) := by
          apply mul_nonneg hc.le; apply mul_nonneg he1pos.le; linarith
        rw [hδ]; nlinarith
      nlinarith
    have hs := hw1f w hw hwb
    have hA : 1 + 4 * w ≤ 1 + e1 := by linarith
    have h3 : (1 + 4 * w) * (mertensM Z * Real.log Z / (mertensM w⁻¹ * Real.log w⁻¹)) *
        (Real.log w⁻¹ / Real.log (4 * w)⁻¹) ≤ (1 + e1) * (1 + e1) * (1 + e1) := by
      gcongr
    refine h3.trans ?_
    nlinarith [mul_pos he1pos he1pos, mul_pos (mul_pos he1pos he1pos) he1pos]
end CoreTask_PM

/-! ## Section task D1 (proved separately, verified) -/
section CoreTask_D1
open E50 E50.Core

/- ## TASK D1: section S_D1 of the proof of CoreR1

Plan from the blueprint (paper notation; `Z = u⁻¹`; see the definitions in part B.1 above):

### S_D1 (primes in intervals, F2) — open
ShortPNT ⇒ ∃ β ∈ [1/2, 4/7), ∀ ε, ∃ x₁ ≥ 2: (long) Σ_{p∈(lo,hi]} 1/(p−1) ≤ (1 + ε)∫_{lo}^{hi}
dt/((t−1) log t) if hi − lo ≥ lo^β; (short) #primes in (lo, lo + lo^β] ≤ (1 + ε) lo^β/log lo.
Source: REALPRIMES §2.3 Claim D, first two bullets. F2: β is the existential exponent of
ShortPNT, β₀ < 4/7 arbitrary (even ≤ 0); take β = max(β₀, 1/2). Outline: greedy cut of (lo, hi]
into pieces (s, s′] with s′ − s ∈ [s^{β₀}, 3s^{β₀}] (invariant: remainder ≥ s^{β₀}); ShortPNT on each;
Σ_{p∈(s,s′]} 1/(p−1) ≤ (1+ε)(s′−s)/((s−1) log s) ≤ (1+ε)·[(s′−1) log s′/((s−1) log s)]∫_s^{s′};
the bracket → 1 uniformly. Short part: same cutting of (lo, lo + lo^β]. Sub-lemmas:
`greedy_partition` (finite list of pieces, by strong induction on ⌈(hi−lo)/lo^{β₀}⌉);
`piece_bound`. 250–400 lines. Mathlib: `Nat.primeCounting`, `Finset.filter`, `Finset.sum_Ioc_consecutive`.
P = 0.97 (the choice β ≥ 1/2 removes the endpoint problem for β₀ ≤ 0).
-/


lemma tD1_sum_add (f : ℕ → ℝ) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊c⌋₊).filter Nat.Prime, f p =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, f p +
        ∑ p ∈ (Finset.Ioc ⌊b⌋₊ ⌊c⌋₊).filter Nat.Prime, f p := by
  simp only [Finset.sum_filter]
  exact (Finset.sum_Ioc_consecutive _ (Nat.floor_mono hab) (Nat.floor_mono hbc)).symm

lemma tD1_card (a b : ℕ) (h : a ≤ b) :
    (((Finset.Ioc a b).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting b : ℝ) - Nat.primeCounting a := by
  have h1 : ∀ n, Nat.primeCounting n = ∑ p ∈ Finset.range (n + 1), if Nat.Prime p then 1 else 0 := by
    intro n
    simp only [Nat.primeCounting, Nat.primeCounting']
    rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  have h2 : ((Finset.Ioc a b).filter Nat.Prime).card = ∑ p ∈ Finset.Ioc a b, if Nat.Prime p then 1 else 0 := by
    rw [Finset.card_filter]
  rw [h1, h1, h2]
  have h3 : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
    ext x; simp [Finset.mem_Ioc, Finset.mem_Ico, Nat.succ_le_iff, Nat.lt_succ_iff]
  rw [h3, Finset.range_eq_Ico, Finset.range_eq_Ico]
  have := Finset.sum_Ico_consecutive (fun p => if Nat.Prime p then (1:ℕ) else 0) (Nat.zero_le (a+1)) (Nat.succ_le_succ h)
  have h4 := congrArg (Nat.cast : ℕ → ℝ) this
  push_cast at h4 ⊢
  linarith

lemma tD1_greedy (β₀ : ℝ) (hβ : β₀ ≤ 1) (F G : ℝ → ℝ → ℝ) (x₁ : ℝ) (hx : 1 ≤ x₁)
    (hF : ∀ a b c, x₁ ≤ a → a ≤ b → b ≤ c → F a c = F a b + F b c)
    (hG : ∀ a b c, x₁ ≤ a → a ≤ b → b ≤ c → G a c = G a b + G b c)
    (hp : ∀ s h, x₁ ≤ s → s ^ β₀ ≤ h → h ≤ 3 * s ^ β₀ → F s (s + h) ≤ G s (s + h)) :
    ∀ s hi : ℝ, x₁ ≤ s → s ^ β₀ ≤ hi - s → F s hi ≤ G s hi := by
  intro s0 hi hs0 hR0
  set m : ℝ := min 1 (hi ^ β₀) with hm
  have hs0pos : 0 < s0 ^ β₀ := Real.rpow_pos_of_pos (by linarith) _
  have hhi : s0 < hi := by linarith
  have hmpos : 0 < m := lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hmle : ∀ s, 1 ≤ s → s ≤ hi → m ≤ s ^ β₀ := by
    intro s hs hsh
    rcases le_or_gt 0 β₀ with h0 | h0
    · exact (min_le_left _ _).trans (Real.one_le_rpow hs h0)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith) hsh h0.le)
  have key : ∀ n : ℕ, ∀ s : ℝ, x₁ ≤ s → s ^ β₀ ≤ hi - s → hi - s ≤ n * m → F s hi ≤ G s hi := by
    intro n
    induction n with
    | zero =>
      intro s hs hR hn
      have := Real.rpow_pos_of_pos (show 0 < s by linarith) β₀
      simp at hn; linarith
    | succ n ih =>
      intro s hs hR hn
      have hspos : 0 < s ^ β₀ := Real.rpow_pos_of_pos (by linarith) _
      by_cases hc : hi - s ≤ 3 * s ^ β₀
      · have := hp s (hi - s) hs hR hc
        simpa using this
      · push Not at hc
        set s' := s + s ^ β₀ with hs'
        have h1 : s ^ β₀ ≤ s := by
          calc s ^ β₀ ≤ s ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ
            _ = s := Real.rpow_one s
        have hs'le : s' ≤ hi := by linarith
        have hmm : m ≤ s ^ β₀ := hmle s (by linarith) (by linarith)
        have h2 : s' ^ β₀ ≤ 2 * s ^ β₀ := by
          rcases le_or_gt 0 β₀ with h0 | h0
          · have : s' ≤ 2 * s := by linarith
            calc s' ^ β₀ ≤ (2 * s) ^ β₀ := Real.rpow_le_rpow (by linarith) this h0
              _ = 2 ^ β₀ * s ^ β₀ := Real.mul_rpow (by norm_num) (by linarith)
              _ ≤ 2 * s ^ β₀ := by
                apply mul_le_mul_of_nonneg_right _ hspos.le
                calc (2:ℝ) ^ β₀ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ
                  _ = 2 := Real.rpow_one 2
          · calc s' ^ β₀ ≤ s ^ β₀ := Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) h0.le
              _ ≤ 2 * s ^ β₀ := by linarith
        have hA := hp s (s ^ β₀) hs le_rfl (by linarith)
        have hB := ih s' (by linarith) (by linarith) (by push_cast at hn; nlinarith)
        rw [hF s s' hi hs (by linarith) hs'le, hG s s' hi hs (by linarith) hs'le]
        linarith
  exact key ⌈(hi - s0) / m⌉₊ s0 hs0 hR0 (by
    have := Nat.le_ceil ((hi - s0) / m)
    rw [div_le_iff₀ hmpos] at this
    exact this)


lemma tD1_ratio (δ : ℝ) (hδ : 0 < δ) : ∃ X : ℝ, 3 ≤ X ∧ ∀ s h : ℝ, X ≤ s → 0 ≤ h →
    h ≤ 3 * s ^ (4 / 7 : ℝ) → (s + h - 1) * log (s + h) ≤ (1 + δ) * ((s - 1) * log s) := by
  have hev : ∀ᶠ s : ℝ in Filter.atTop, s ^ (-(3 / 7) : ℝ) ≤ min 1 (δ / 27) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3 / 7)).eventually
      (ge_mem_nhds (lt_min one_pos (by positivity)))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (hev.and (Filter.eventually_ge_atTop (3:ℝ)))
  refine ⟨max X 3, le_max_right _ _, ?_⟩
  intro s h hs h0 hh
  obtain ⟨ht, hs3⟩ := hX s (le_trans (le_max_left _ _) hs)
  set t := s ^ (-(3 / 7) : ℝ) with ht'
  have hspos : 0 < s := by linarith
  have h1 : s ^ (4 / 7 : ℝ) = s * t := by
    calc s ^ (4 / 7 : ℝ) = s ^ ((1:ℝ) + -(3 / 7)) := by norm_num
      _ = s ^ (1:ℝ) * t := Real.rpow_add hspos _ _
      _ = s * t := by rw [Real.rpow_one]
  have htpos : 0 < t := Real.rpow_pos_of_pos hspos _
  have hh' : h ≤ 3 * t * s := by rw [h1] at hh; linarith
  obtain ⟨ht1, ht2⟩ := le_min_iff.1 ht
  have hlogs : 1 ≤ log s := by
    apply (Real.le_log_iff_exp_le hspos).2
    have := Real.exp_one_lt_d9
    linarith
  have hlog : log (s + h) ≤ log s * (1 + 3 * t) := by
    have e1 : log (s + h) ≤ log (s * (1 + 3 * t)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul hspos.ne' (by positivity)] at e1
    have e2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * t by positivity)
    nlinarith
  have hA : s + h - 1 ≤ (s - 1) * (1 + 6 * t) := by nlinarith
  have hlpos : 0 < log s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  calc (s + h - 1) * log (s + h) ≤ ((s - 1) * (1 + 6 * t)) * (log s * (1 + 3 * t)) :=
        mul_le_mul hA hlog (Real.log_nonneg (by linarith)) (by positivity)
    _ = ((s - 1) * log s) * ((1 + 6 * t) * (1 + 3 * t)) := by ring
    _ ≤ ((s - 1) * log s) * (1 + δ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = _ := by ring


lemma tD1_integrable (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / ((t - 1) * log t)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  have ht2 : 2 ≤ t := le_trans ha ht.1
  have hl : 0 < log t := Real.log_pos (by linarith)
  have hne : (t - 1) * log t ≠ 0 := (mul_pos (by linarith) hl).ne'
  refine ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.div continuousAt_const
    ((continuousAt_id.sub continuousAt_const).mul (Real.continuousAt_log (by linarith))) hne

lemma tD1_piece (β₀ : ℝ) (hβ : β₀ < 4 / 7) (a : ℝ) (ha : 0 < a) (x₀ X : ℝ) (hX : 3 ≤ X)
    (hR : ∀ s h : ℝ, X ≤ s → 0 ≤ h → h ≤ 3 * s ^ (4 / 7 : ℝ) →
      (s + h - 1) * log (s + h) ≤ (1 + a) * ((s - 1) * log s))
    (hS : ∀ x h : ℝ, x₀ ≤ x → x ^ β₀ ≤ h → h ≤ 3 * x ^ β₀ →
      (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤ (1 + a) * h / log x)
    (s h : ℝ) (hs : max x₀ X ≤ s) (h1 : s ^ β₀ ≤ h) (h2 : h ≤ 3 * s ^ β₀) :
    ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊s + h⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
      (1 + a) ^ 2 * ∫ t in s..(s + h), 1 / ((t - 1) * log t) := by
  have hs0 : x₀ ≤ s := le_trans (le_max_left _ _) hs
  have hsX : X ≤ s := le_trans (le_max_right _ _) hs
  have hs3 : 3 ≤ s := le_trans hX hsX
  have hspos : 0 < s := by linarith
  have hpos : 0 < s ^ β₀ := Real.rpow_pos_of_pos hspos _
  have hh0 : 0 < h := lt_of_lt_of_le hpos h1
  have hle : s ^ β₀ ≤ s ^ (4 / 7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hβ.le
  have hcnt := hS s h hs0 h1 h2
  have hfl : ⌊s⌋₊ ≤ ⌊s + h⌋₊ := Nat.floor_mono (by linarith)
  have hcard := tD1_card _ _ hfl
  have hlogs : 0 < log s := Real.log_pos (by linarith)
  have hs1 : 0 < s - 1 := by linarith
  have hsum : ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊s + h⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
      (((Finset.Ioc ⌊s⌋₊ ⌊s + h⌋₊).filter Nat.Prime).card : ℝ) * (1 / (s - 1)) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).1
    have : s < p := (Nat.floor_lt (by linarith)).1 (Finset.mem_Ioc.1 hp').1
    exact one_div_le_one_div_of_le hs1 (by linarith)
  set P := (s - 1) * log s with hP
  set Q := (s + h - 1) * log (s + h) with hQ
  have hPpos : 0 < P := mul_pos hs1 hlogs
  have hlogsh : 0 < log (s + h) := Real.log_pos (by linarith)
  have hQpos : 0 < Q := mul_pos (by linarith) hlogsh
  have hQP := hR s h hsX hh0.le (by linarith)
  have hint : h * (1 / Q) ≤ ∫ t in s..(s + h), 1 / ((t - 1) * log t) := by
    have e : h * (1 / Q) = ∫ t in s..(s + h), 1 / Q := by simp
    rw [e]
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (tD1_integrable s (s + h) (by linarith) (by linarith))
    intro t ht
    have ht1 : 0 < t - 1 := by linarith [ht.1]
    have htl : 0 < log t := Real.log_pos (by linarith [ht.1])
    apply one_div_le_one_div_of_le (mul_pos ht1 htl)
    exact mul_le_mul (by linarith [ht.2]) (Real.log_le_log (by linarith [ht.1]) ht.2) htl.le (by linarith)
  have hstep : 1 / P ≤ (1 + a) / Q := by
    rw [div_le_div_iff₀ hPpos hQpos]; linarith
  calc _ ≤ (((Finset.Ioc ⌊s⌋₊ ⌊s + h⌋₊).filter Nat.Prime).card : ℝ) * (1 / (s - 1)) := hsum
    _ ≤ ((1 + a) * h / log s) * (1 / (s - 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [hcard]; exact hcnt
    _ = (1 + a) * h * (1 / P) := by rw [hP]; field_simp
    _ ≤ (1 + a) * h * ((1 + a) / Q) := by
        apply mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (1 + a) ^ 2 * (h * (1 / Q)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (by positivity)

theorem t_D1 : S_D1 := by
  intro hSP
  obtain ⟨β₀, hβ₀, hSP⟩ := hSP
  refine ⟨max β₀ (1 / 2), le_max_right _ _, max_lt hβ₀ (by norm_num), ?_⟩
  intro ε hε
  set a : ℝ := min (ε / 3) 1 with ha_def
  have ha : 0 < a := lt_min (by positivity) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have ha2 : a ≤ ε / 3 := min_le_left _ _
  have hsq : (1 + a) ^ 2 ≤ 1 + ε := by nlinarith
  obtain ⟨x₀, hx₀⟩ := hSP a ha
  obtain ⟨X, hX3, hXr⟩ := tD1_ratio a ha
  set x₁ : ℝ := max x₀ X with hx₁
  have hx₁3 : 3 ≤ x₁ := le_trans hX3 (le_max_right _ _)
  refine ⟨x₁, by linarith, ?_, ?_⟩
  · intro lo hi hlo hlen
    have hlo1 : 1 ≤ lo := by linarith
    have hmono : lo ^ β₀ ≤ lo ^ (max β₀ (1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hlo1 (le_max_left _ _)
    have hint : ∀ a b c : ℝ, x₁ ≤ a → a ≤ b → b ≤ c →
        (∫ t in a..c, 1 / ((t - 1) * log t)) =
          (∫ t in a..b, 1 / ((t - 1) * log t)) + ∫ t in b..c, 1 / ((t - 1) * log t) := by
      intro a b c ha hab hbc
      rw [intervalIntegral.integral_add_adjacent_intervals
        (tD1_integrable a b (by linarith) hab) (tD1_integrable b c (by linarith) hbc)]
    have hmain := tD1_greedy β₀ (by linarith)
      (fun u v => ∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1))
      (fun u v => (1 + a) ^ 2 * ∫ t in u..v, 1 / ((t - 1) * log t)) x₁ (by linarith)
      (fun u v w _ huv hvw => tD1_sum_add _ u v w huv hvw)
      (fun u v w hu huv hvw => by beta_reduce; rw [hint u v w hu huv hvw]; ring)
      (fun s h hs h1 h2 => tD1_piece β₀ hβ₀ a ha x₀ X hX3 hXr hx₀ s h hs h1 h2) lo hi hlo (le_trans hmono hlen)
    have hnn : 0 ≤ ∫ t in lo..hi, 1 / ((t - 1) * log t) := by
      apply intervalIntegral.integral_nonneg (by linarith [hmono, hlen, Real.rpow_pos_of_pos (show 0 < lo by linarith) (max β₀ (1/2))])
      intro t ht
      have : 0 < t - 1 := by linarith [ht.1]
      have : 0 < log t := Real.log_pos (by linarith [ht.1])
      positivity
    refine le_trans hmain ?_
    exact mul_le_mul_of_nonneg_right hsq hnn
  · intro lo hlo
    have hlo1 : 1 ≤ lo := by linarith
    have hlolog : 0 < log lo := Real.log_pos (by linarith)
    have hmono : lo ^ β₀ ≤ lo ^ (max β₀ (1 / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hlo1 (le_max_left _ _)
    have hpos : 0 < lo ^ (max β₀ (1 / 2)) := Real.rpow_pos_of_pos (by linarith) _
    have hmain := tD1_greedy β₀ (by linarith)
      (fun u v => ∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (1 : ℝ))
      (fun u v => (1 + a) * (v - u) / log lo) lo hlo1
      (fun u v w _ huv hvw => tD1_sum_add _ u v w huv hvw)
      (fun u v w hu huv hvw => by beta_reduce; ring)
      (fun s h hs h1 h2 => by
        beta_reduce
        have hs0 : x₀ ≤ s := le_trans (le_trans (le_max_left _ _) hlo) hs
        have hcnt := hx₀ s h hs0 h1 h2
        have hfl : ⌊s⌋₊ ≤ ⌊s + h⌋₊ := Nat.floor_mono (by
          have := Real.rpow_pos_of_pos (show 0 < s by linarith) β₀
          linarith)
        have hcard := tD1_card _ _ hfl
        have hh : 0 ≤ h := le_trans (Real.rpow_pos_of_pos (show 0 < s by linarith) β₀).le h1
        have e : s + h - s = h := by ring
        rw [e, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        refine le_trans hcnt ?_
        have : log lo ≤ log s := Real.log_le_log (by linarith) hs
        exact div_le_div_of_nonneg_left (by positivity) hlolog this)
      lo (lo + lo ^ (max β₀ (1 / 2))) le_rfl (by linarith)
    beta_reduce at hmain
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hmain
    refine le_trans hmain ?_
    have e : lo + lo ^ (max β₀ (1 / 2)) - lo = lo ^ (max β₀ (1 / 2)) := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hlolog.le
    nlinarith
end CoreTask_D1

/-! ## Section task R (proved separately, verified) -/
section CoreTask_R
open E50 E50.Core

/- ## TASK R: section S_R of the proof of CoreR1

Plan from the blueprint (paper notation; `Z = u⁻¹`; see the definitions in part B.1 above):

### S_R (Lemma R) — open
∃ u_R, ∀ u < u_R, ∀ V ≥ V*(u): ν_Z(φ(D) ≥ Z^V) ≤ u^{5/2}. Source: I.§8 Lemma R. Real primes:
(G1) is Chebyshev (`Chebyshev.theta_le_log4_mul_x`). Outline: Markov for φ^s, s = log V*/log Z:
ν_Z(φ ≥ Z^V) ≤ Z^{−sV}∏_{p≤Z}(1 + ((p−1)^s − 1)/p) ≤ exp(−V log V + Σ_{p≤Z} p^{s−1}); split at
√Z: Σ_{p≤√Z} ≤ √V(log log Z + 1) (Mertens 2, in Part M), Σ_{√Z<p≤Z} ≤ (2/log Z)Σ p^{s−1} log p ≤
C V/log V by dyadic blocks and θ(x) ≤ x log 4; V log V ≥ 2.9 log Z for large Z. Sub-lemmas:
`markov_phi_pow`; `prod_le_exp_sum`; `sum_p_pow_le`; `VlogV_ge`. 400–600 lines. Mathlib:
`Chebyshev.theta_le_log4_mul_x`, `Real.add_one_le_exp`, `Real.rpow` API. P = 0.95 (paper's
numerical check at Z = 10⁶ already satisfies the bound).
-/


lemma tR_factor {p : ℕ} (hp : 2 ≤ p) {s Zs : ℝ} (hs : 0 ≤ s) (hZs : (p:ℝ)^s ≤ Zs) :
    (1 - 1/(p:ℝ)) * (1 + ((p:ℝ)-1)^(s-1)) ≤ Real.exp (Zs / p) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hq0 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have h1 : ((p:ℝ)-1)^s ≤ (p:ℝ)^s := Real.rpow_le_rpow hq0.le (by linarith) hs
  have h2 : ((p:ℝ)-1)^(s-1) = ((p:ℝ)-1)^s / ((p:ℝ)-1) := Real.rpow_sub_one hq0.ne' s
  have hp0 : (0:ℝ) < p := by linarith
  have h3 : (1 - 1/(p:ℝ)) * (1 + ((p:ℝ)-1)^(s-1)) = (((p:ℝ)-1) + ((p:ℝ)-1)^s)/p := by
    rw [h2]; field_simp
  rw [h3]
  have h4 : (((p:ℝ)-1) + ((p:ℝ)-1)^s)/p ≤ 1 + Zs/p := by
    rw [div_le_iff₀ hp0]
    have : (1 + Zs/p) * p = p + Zs := by field_simp
    rw [this]; linarith
  exact h4.trans (by have := Real.add_one_le_exp (Zs/p); linarith)

lemma tR_markov {Z : ℝ} (hZ : 0 < Z) (s V : ℝ) (hs : 0 ≤ s) :
    nuTh Z (Z^V) univ ≤
      Real.exp (-(s*V*Real.log Z) + Z^s * ∑ p ∈ primesUpTo Z, 1/(p:ℝ)) := by
  set Φ := Z^V with hΦ
  have hΦ0 : 0 < Φ := Real.rpow_pos_of_pos hZ V
  have hΦs : 0 < Φ^s := Real.rpow_pos_of_pos hΦ0 s
  have hprime : ∀ D ∈ (primesUpTo Z).powerset, ∀ p ∈ D, p.Prime := fun D hD p hp =>
    Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp)
  have hM := mertensM_nonneg Z
  have hq : ∀ p ∈ primesUpTo Z, (0:ℝ) < (p:ℝ) - 1 := fun p hp => by
    have := one_le_of_mem_primesUpTo hp; linarith
  have step1 : nuTh Z Φ univ ≤
      ∑ D ∈ (primesUpTo Z).powerset, mertensM Z / Φ^s * ∏ p ∈ D, (((p:ℝ)-1)^(s-1)) := by
    unfold nuTh
    refine Finset.sum_le_sum fun D hD => ?_
    have hpr := hprime D hD
    have hφ1 : 1 ≤ phiD D := one_le_phiD D hpr
    have hDsub : D ⊆ primesUpTo Z := Finset.mem_powerset.mp hD
    have hprod : phiD D ^ s / phiD D = ∏ p ∈ D, (((p:ℝ)-1)^(s-1)) := by
      unfold phiD
      rw [← Real.finsetProd_rpow D _ (fun p hp => (hq p (hDsub hp)).le) s,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Real.rpow_sub_one (hq p (hDsub hp)).ne']
    rw [← hprod]
    split_ifs with h
    · have hge : 1 ≤ phiD D ^ s / Φ ^ s :=
        (one_le_div hΦs).mpr (Real.rpow_le_rpow hΦ0.le h.2 hs)
      have h0 : 0 ≤ mertensM Z / phiD D := div_nonneg hM (by linarith)
      calc mertensM Z / phiD D ≤ mertensM Z / phiD D * (phiD D ^ s / Φ ^ s) :=
            le_mul_of_one_le_right h0 hge
        _ = mertensM Z / Φ ^ s * (phiD D ^ s / phiD D) := by
            field_simp
    · have : 0 ≤ phiD D ^ s / phiD D := div_nonneg (Real.rpow_nonneg (by linarith) s) (by linarith)
      exact mul_nonneg (div_nonneg hM hΦs.le) this
  have step2 : ∑ D ∈ (primesUpTo Z).powerset, mertensM Z / Φ^s * ∏ p ∈ D, (((p:ℝ)-1)^(s-1))
      = mertensM Z / Φ^s * ∏ p ∈ primesUpTo Z, (1 + ((p:ℝ)-1)^(s-1)) := by
    rw [← Finset.mul_sum, Finset.prod_one_add]
  have step3 : mertensM Z / Φ^s * ∏ p ∈ primesUpTo Z, (1 + ((p:ℝ)-1)^(s-1))
      = (1/Φ^s) * ∏ p ∈ primesUpTo Z, ((1 - 1/(p:ℝ)) * (1 + ((p:ℝ)-1)^(s-1))) := by
    rw [Finset.prod_mul_distrib]; unfold mertensM; ring
  have step4 : ∏ p ∈ primesUpTo Z, ((1 - 1/(p:ℝ)) * (1 + ((p:ℝ)-1)^(s-1)))
      ≤ Real.exp (Z^s * ∑ p ∈ primesUpTo Z, 1/(p:ℝ)) := by
    calc _ ≤ ∏ p ∈ primesUpTo Z, Real.exp (Z^s / p) := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
          · have h2 := one_le_of_mem_primesUpTo hp
            have : 1/(p:ℝ) ≤ 1/2 := by gcongr
            have h5 : 0 ≤ ((p:ℝ)-1)^(s-1) := Real.rpow_nonneg (by linarith) _
            exact mul_nonneg (by linarith) (by linarith)
          · have hp' := (mem_primesUpTo hZ.le).mp hp
            refine tR_factor hp'.1.two_le hs ?_
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) hp'.2 hs
      _ = _ := by
          rw [← Real.exp_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          ring
  have step5 : 1 / Φ^s = Real.exp (-(s*V*Real.log Z)) := by
    rw [Real.rpow_def_of_pos hΦ0, hΦ, Real.log_rpow hZ, one_div, ← Real.exp_neg]
    congr 1; ring
  calc nuTh Z Φ univ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ (1/Φ^s) * Real.exp (Z^s * ∑ p ∈ primesUpTo Z, 1/(p:ℝ)) :=
        mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = _ := by rw [step5, ← Real.exp_add]


lemma tR_final (C : ℝ) (hC : 0 ≤ C) : ∃ L0 : ℝ, 3 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L →
    -(9/10 * (3*L/Real.log L) * Real.log (3*L/Real.log L)) +
      (3*L/Real.log L)^(9/10:ℝ) * (Real.log L + C) ≤ -(5/2) * L := by
  have e1 : ∀ᶠ L : ℝ in Filter.atTop, ‖Real.log (Real.log L)‖ ≤ (1/50) * ‖Real.log L‖ :=
    Real.tendsto_log_atTop.eventually
      (Real.isLittleO_log_id_atTop.def (by norm_num : (0:ℝ) < 1/50))
  have e2 : ∀ᶠ L : ℝ in Filter.atTop, ‖Real.log L‖ ≤ (1/50) * ‖L^(1/10:ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).def (by norm_num)
  have e3 := Real.tendsto_log_atTop.eventually_ge_atTop (max C 1)
  have e4 := Filter.eventually_ge_atTop (3:ℝ)
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp (e1.and (e2.and (e3.and e4)))
  refine ⟨max L0 3, le_max_right _ _, fun L hL => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hL0 L (le_trans (le_max_left _ _) hL)
  have hL3 : (3:ℝ) ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  set l := Real.log L with hl
  have hlC : C ≤ l := le_trans (le_max_left _ _) h3
  have hl1 : 1 ≤ l := le_trans (le_max_right _ _) h3
  have hl0 : 0 < l := by linarith
  have hLr : 0 < L^(1/10:ℝ) := Real.rpow_pos_of_pos hLpos _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0] at h2
  rw [abs_of_pos hLr] at h2
  have hll : Real.log l ≤ l/50 := by
    have := h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0] at this
    exact le_trans (le_abs_self _) (by linarith)
  set V := 3*L/l with hV
  have hVpos : 0 < V := by positivity
  have hVl : V * l = 3 * L := by rw [hV]; field_simp
  have hV3 : V ≤ 3 * L := by
    rw [hV, div_le_iff₀ hl0]; nlinarith
  have hlogV : l - l/50 ≤ Real.log V := by
    have : Real.log V = Real.log 3 + l - Real.log l := by
      rw [hV, Real.log_div (by positivity) hl0.ne', Real.log_mul (by norm_num) hLpos.ne']
    have h3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  have hT1 : 9/10 * V * (49/50 * l) ≤ 9/10 * V * Real.log V := by
    have : 49/50 * l ≤ Real.log V := by linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hT1' : 9/10 * V * (49/50 * l) = 9/10*49/50 * (V*l) := by ring
  have hV9 : V^(9/10:ℝ) ≤ 3 * L^(9/10:ℝ) := by
    calc V^(9/10:ℝ) ≤ (3*L)^(9/10:ℝ) := Real.rpow_le_rpow hVpos.le hV3 (by norm_num)
      _ = 3^(9/10:ℝ) * L^(9/10:ℝ) := Real.mul_rpow (by norm_num) hLpos.le
      _ ≤ 3 * L^(9/10:ℝ) := by
          have : (3:ℝ)^(9/10:ℝ) ≤ 3^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at this
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hLpos.le _)
  have hLL : L^(9/10:ℝ) * L^(1/10:ℝ) = L := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hLnn : 0 ≤ L^(9/10:ℝ) := Real.rpow_nonneg hLpos.le _
  have hT2 : V^(9/10:ℝ) * (l + C) ≤ 6 * (L^(9/10:ℝ) * l) := by
    calc V^(9/10:ℝ) * (l + C) ≤ (3 * L^(9/10:ℝ)) * (2 * l) :=
          mul_le_mul hV9 (by linarith) (by linarith) (by positivity)
      _ = 6 * (L^(9/10:ℝ) * l) := by ring
  have hT3 : L^(9/10:ℝ) * l ≤ L^(9/10:ℝ) * (1/50 * L^(1/10:ℝ)) :=
    mul_le_mul_of_nonneg_left h2 hLnn
  have hT4 : L^(9/10:ℝ) * (1/50 * L^(1/10:ℝ)) = L/50 := by
    calc L^(9/10:ℝ) * (1/50 * L^(1/10:ℝ)) = (L^(9/10:ℝ) * L^(1/10:ℝ))/50 := by ring
      _ = L/50 := by rw [hLL]
  nlinarith [hT1, hT1', hVl, hT2, hT3, hT4]

theorem t_R : S_R := by
  obtain ⟨b, hb⟩ := E50Mertens.mertens2 E50Mertens.mertens1
  have hS : ∀ᶠ x : ℝ in Filter.atTop,
      (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1:ℝ) / (p:ℝ)) ≤
        Real.log (Real.log x) + (max b 0 + 1) := by
    filter_upwards [hb.eventually (gt_mem_nhds (show b < b + 1 by linarith))] with x hx
    have := le_max_left b 0
    linarith
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hS
  obtain ⟨L0, hL03, hL0⟩ := tR_final (max b 0 + 1) (by have := le_max_right b 0; linarith)
  set Lm := max L0 X0 with hLm
  refine ⟨(Real.exp Lm)⁻¹, by positivity, fun u hu huR V hV => ?_⟩
  have hZ : Real.exp Lm < u⁻¹ := by
    rw [lt_inv_comm₀ (Real.exp_pos _) hu]; exact huR
  have hZ0 : 0 < u⁻¹ := inv_pos.mpr hu
  have hLlt : Lm < Real.log u⁻¹ := (Real.lt_log_iff_exp_lt hZ0).mpr hZ
  set L := Real.log u⁻¹ with hL
  have hL3 : 3 ≤ L := by
    have := le_max_left L0 X0; linarith
  have hLpos : 0 < L := by linarith
  have hl1 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hLpos
  have hl0 : 0 < Real.log L := Real.log_pos (by linarith)
  set l := Real.log L with hl
  have hV0 : Vstar u = 3 * L / l := rfl
  set V0 := Vstar u with hV0d
  have hV0pos : 0 < V0 := by rw [hV0]; positivity
  have hV01 : 1 ≤ V0 := by
    rw [hV0, le_div_iff₀ hl0]; linarith
  have hlogV0 : 0 ≤ Real.log V0 := Real.log_nonneg hV01
  set s := 9/10 * Real.log V0 / L with hs
  have hs0 : 0 ≤ s := by positivity
  have hmk := tR_markov hZ0 s V hs0
  have hXZ : X0 ≤ u⁻¹ := by
    have := Real.add_one_le_exp Lm
    have := le_max_right L0 X0
    linarith
  have hSS := hX0 u⁻¹ hXZ
  have hsV : s * V0 * L = 9/10 * V0 * Real.log V0 := by
    rw [hs]; field_simp
  have hZs : u⁻¹ ^ s = V0 ^ (9/10:ℝ) := by
    rw [Real.rpow_def_of_pos hZ0, Real.rpow_def_of_pos hV0pos, ← hL, hs]
    congr 1; field_simp
  have hZs0 : 0 ≤ u⁻¹ ^ s := Real.rpow_nonneg hZ0.le _
  have h1 : s * V0 * L ≤ s * V * L := by
    have : s * V0 ≤ s * V := mul_le_mul_of_nonneg_left hV hs0
    exact mul_le_mul_of_nonneg_right this hLpos.le
  have h2 : u⁻¹ ^ s * ∑ p ∈ primesUpTo u⁻¹, 1/(p:ℝ) ≤ V0 ^ (9/10:ℝ) * (l + (max b 0 + 1)) := by
    rw [← hZs]
    exact mul_le_mul_of_nonneg_left hSS hZs0
  have h3 := hL0 L (by have := le_max_left L0 X0; linarith)
  have hu52 : u ^ (5/2:ℝ) = Real.exp (-(5/2) * L) := by
    rw [Real.rpow_def_of_pos hu, hL, Real.log_inv]; congr 1; ring
  rw [hu52]
  refine hmk.trans (Real.exp_le_exp.mpr ?_)
  rw [← hV0] at h3
  nlinarith [h1, h2, h3, hsV]
end CoreTask_R

/-! ## Section task 7a (proved separately, verified) -/
section CoreTask_7a
open E50 E50.Core

/- ## TASK 7a: section S_7a of the proof of CoreR1

Plan from the blueprint (paper notation; `Z = u⁻¹`; see the definitions in part B.1 above):

### S_7a (Cor. 8′ step calculus) — open
∃ η ∈ (0, 1/10], ∀ C₀, w > 0, ∃ u₆, ∀ u < u₆, 200 ≤ a < V ≤ V*(u), 0 ≤ L ≤ Dm:
bnd6 ≤ Dm·a/V. Source: REALPRIMES §2.3 §7–§8. Outline (η = 1/500): W_θ ≥ V⁻/θ − 1,
ψ_a(W_θ) ≤ aθ/(V⁻ − 1) on (0, 1]; m ≤ (1+η) + C₀𝟙[θ < θ_w], θ_w = log w/log u → 0; integrals ≤
(a/(V⁻−1))[2.2(1+η)(0.7+1/log Z)²/2 + (1+η)²·0.255 + 1.6·|C₀|θ_w²] ≤ 0.81 a/V; 19Dm/log Z ≤
(57/(a log log Z)) Dm a/V ≤ 0.1 Dm a/V (log log Z ≥ 3, from V ≤ V*); L log log Z/log Z ≤ 3L/V ≤
0.015 Dm a/V. Total ≤ 0.93 Dm a/V. `checks/s7a_margin.py`. 250–400 lines. Mathlib:
`setIntegral_mono_on`, `integral_id`-type interval integrals. P = 0.97. Checked: C₀ < 0, w ≥ 1
(m ≡ 1+η), Dm = L = 0 (both sides 0).
-/

open MeasureTheory

theorem t7a_psi {a Φ ℓ θ : ℝ} (ha : 0 ≤ a) (hℓ : 0 < ℓ) (hq : 1 < Φ / ℓ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) : psiA a (Φ / (θ * ℓ) - 1) ≤ a * θ / (Φ / ℓ - 1) := by
  set q := Φ / ℓ with hqdef
  have e : Φ / (θ * ℓ) = q / θ := by rw [hqdef]; field_simp
  rw [e]
  have h1 : 1 ≤ 1 / θ := (one_le_div hθ).mpr hθ1
  have h2 : (q - 1) / θ = q / θ - 1 / θ := sub_div _ _ _
  have hy : 0 < (q - 1) / θ := div_pos (by linarith) hθ
  have hx : (q - 1) / θ ≤ q / θ - 1 := by
    have : q / θ - 1 / θ ≤ q / θ - 1 := by linarith
    linarith
  unfold psiA
  rw [if_neg (not_le.mpr (lt_of_lt_of_le hy (by linarith)))]
  refine (min_le_right _ _).trans ?_
  have : a / (q / θ - 1) ≤ a / ((q - 1) / θ) :=
    div_le_div_of_nonneg_left ha hy hx
  refine this.trans (le_of_eq ?_)
  have : q - 1 ≠ 0 := by linarith
  field_simp

theorem t7a_mfac {C₀ η w u θ : ℝ} (hu : 0 < u) (hu1 : u < 1) (hw : 0 < w) (hη : 0 ≤ η)
    (hθ : 0 < θ) :
    mfac C₀ η w u θ ≤ (1 + η) +
      |C₀| * (Set.Icc (0:ℝ) (max (Real.log w / Real.log u) 0)).indicator (fun _ => (1:ℝ)) θ := by
  have hlu : Real.log u < 0 := Real.log_neg hu hu1
  unfold mfac
  split_ifs with h
  · have : 0 ≤ |C₀| * (Set.Icc (0:ℝ) (max (Real.log w / Real.log u) 0)).indicator
        (fun _ => (1:ℝ)) θ :=
      mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    linarith
  · push Not at h
    have h1 : Real.log w < Real.log (u ^ θ) := Real.log_lt_log hw h
    rw [Real.log_rpow hu] at h1
    have h2 : θ < Real.log w / Real.log u := by
      rw [lt_div_iff_of_neg hlu]; linarith
    have hm : θ ∈ Set.Icc (0:ℝ) (max (Real.log w / Real.log u) 0) :=
      ⟨hθ.le, le_trans h2.le (le_max_left _ _)⟩
    rw [Set.indicator_of_mem hm]
    have := le_abs_self C₀
    linarith

theorem t7a_int {C₀ η w u a Φ c b : ℝ} (hu : 0 < u) (hu1 : u < 1) (hw : 0 < w) (hη : 0 ≤ η)
    (ha : 0 ≤ a) (hq : 1 < Φ / Real.log u⁻¹) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) :
    ∫ θ in Set.Icc c b, mfac C₀ η w u θ * psiA a (Φ / (θ * Real.log u⁻¹) - 1) ≤
      (1 + η) * (a / (Φ / Real.log u⁻¹ - 1)) * ((b ^ 2 - c ^ 2) / 2) +
      |C₀| * (a / (Φ / Real.log u⁻¹ - 1)) * ((max (Real.log w / Real.log u) 0) ^ 2 / 2) := by
  have hlu : Real.log u < 0 := Real.log_neg hu hu1
  have hℓ : 0 < Real.log u⁻¹ := by rw [Real.log_inv]; linarith
  set ℓ := Real.log u⁻¹ with hℓdef
  set s := max (Real.log w / Real.log u) 0 with hs
  have hs0 : 0 ≤ s := le_max_right _ _
  set K := a / (Φ / ℓ - 1) with hK
  have hK0 : 0 ≤ K := div_nonneg ha (by linarith)
  have hind : ∀ θ : ℝ, (Set.Icc (0:ℝ) s).indicator (fun _ => (1:ℝ)) θ * θ =
      (Set.Icc (0:ℝ) s).indicator (fun θ => θ) θ := by
    intro θ
    by_cases hm : θ ∈ Set.Icc (0:ℝ) s
    · simp [Set.indicator_of_mem hm]
    · simp [Set.indicator_of_notMem hm]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  set G : ℝ → ℝ := fun θ => (1 + η) * K * θ +
      |C₀| * K * (Set.Icc (0:ℝ) s).indicator (fun θ => θ) θ with hG
  have hI : IntegrableOn (fun θ : ℝ => θ) (Set.Ioc c b) := continuous_id.integrableOn_Ioc
  have hI2 : IntegrableOn ((Set.Icc (0:ℝ) s).indicator (fun θ : ℝ => θ)) (Set.Ioc c b) :=
    Integrable.indicator hI measurableSet_Icc
  have hGi : IntegrableOn G (Set.Ioc c b) :=
    (hI.const_mul ((1 + η) * K)).add (hI2.const_mul (|C₀| * K))
  have hint1 : ∫ θ in Set.Ioc c b, θ = (b ^ 2 - c ^ 2) / 2 := by
    rw [← intervalIntegral.integral_of_le hcb, integral_id]
  have hint2 : ∫ θ in Set.Ioc c b, (Set.Icc (0:ℝ) s).indicator (fun θ : ℝ => θ) θ ≤ s ^ 2 / 2 := by
    rw [setIntegral_indicator measurableSet_Icc]
    have hmono : ∫ θ in Set.Ioc c b ∩ Set.Icc (0:ℝ) s, θ ≤ ∫ θ in Set.Icc (0:ℝ) s, θ := by
      refine setIntegral_mono_set continuous_id.integrableOn_Icc ?_ ?_
      · exact (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun θ h => h.1)
      · exact Filter.Eventually.of_forall Set.inter_subset_right
    refine hmono.trans (le_of_eq ?_)
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs0, integral_id]
    ring
  have hGint : ∫ θ in Set.Ioc c b, G θ ≤
      (1 + η) * K * ((b ^ 2 - c ^ 2) / 2) + |C₀| * K * (s ^ 2 / 2) := by
    rw [hG]
    rw [integral_add (hI.const_mul ((1 + η) * K)) (hI2.const_mul (|C₀| * K)),
      integral_const_mul, integral_const_mul, hint1]
    have : 0 ≤ |C₀| * K := mul_nonneg (abs_nonneg _) hK0
    nlinarith
  by_cases hF : IntegrableOn (fun θ => mfac C₀ η w u θ * psiA a (Φ / (θ * ℓ) - 1)) (Set.Ioc c b)
  · refine le_trans (setIntegral_mono_on hF hGi measurableSet_Ioc ?_) hGint
    intro θ hθ
    have hθ0 : 0 < θ := lt_of_le_of_lt hc hθ.1
    have hθ1 : θ ≤ 1 := hθ.2.trans hb
    have hp := t7a_psi (a := a) (Φ := Φ) ha hℓ hq hθ0 hθ1
    have hp0 := psiA_nonneg ha (Φ / (θ * ℓ) - 1)
    have hm := t7a_mfac (C₀ := C₀) (η := η) hu hu1 hw hη hθ0
    have hM : 0 ≤ (1 + η) + |C₀| * (Set.Icc (0:ℝ) s).indicator (fun _ => (1:ℝ)) θ :=
      add_nonneg (by linarith) (mul_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    have hp' : psiA a (Φ / (θ * ℓ) - 1) ≤ K * θ := by
      refine hp.trans (le_of_eq ?_); rw [hK]; ring
    calc mfac C₀ η w u θ * psiA a (Φ / (θ * ℓ) - 1)
        ≤ ((1 + η) + |C₀| * (Set.Icc (0:ℝ) s).indicator (fun _ => (1:ℝ)) θ) *
            psiA a (Φ / (θ * ℓ) - 1) := mul_le_mul_of_nonneg_right hm hp0
      _ ≤ ((1 + η) + |C₀| * (Set.Icc (0:ℝ) s).indicator (fun _ => (1:ℝ)) θ) * (K * θ) :=
          mul_le_mul_of_nonneg_left hp' hM
      _ = G θ := by
          rw [hG]; simp only
          rw [← hind θ]; ring
  · rw [integral_undef hF]
    have : 0 ≤ (b ^ 2 - c ^ 2) / 2 := by nlinarith
    have h1 : 0 ≤ (1 + η) * K * ((b ^ 2 - c ^ 2) / 2) := by positivity
    have h2 : 0 ≤ |C₀| * K * (s ^ 2 / 2) := by positivity
    linarith

theorem t7a_num (x e : ℝ) (hx : x ≤ 0.491401) (he : e ≤ 1 / 100) :
    2.2 * ((1 + 1/500) * (x - 0 ^ 2) / 2 + e / 2)
      + (1 + 1/500) * ((1 + 1/500) * ((1:ℝ) ^ 2 - 0.7 ^ 2) / 2 + e / 2) ≤ 0.8137 := by
  norm_num
  linarith

theorem t7a_tail (K r Y : ℝ) (hK0 : 0 ≤ K) (hKr : K ≤ 1.006 * r) (hY : Y ≤ 0.8137) :
    K * Y ≤ 0.82 * r := by
  have h1 := mul_le_mul_of_nonneg_left hY hK0
  linarith

set_option maxHeartbeats 1600000 in
theorem t7a_core : S_7a := by
  refine ⟨1/500, by norm_num, by norm_num, ?_⟩
  intro C₀ w hw
  set L₀ : ℝ := 1000 + 10 * (|C₀| + 1) * (|Real.log w| + 1) with hL₀
  refine ⟨Real.exp (-L₀), Real.exp_pos _, ?_⟩
  intro u hu hu6 a V Dm L ha haV hV hL hLD
  have hC : 0 ≤ |C₀| := abs_nonneg _
  have hlw : 0 ≤ |Real.log w| := abs_nonneg _
  have hL₀1000 : 1000 ≤ L₀ := by
    have : 0 ≤ 10 * (|C₀| + 1) * (|Real.log w| + 1) := by positivity
    linarith
  have hlu : Real.log u < -L₀ := by
    have := Real.log_lt_log hu hu6
    rwa [Real.log_exp] at this
  have hu1 : u < 1 := by
    have : Real.exp (-L₀) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    linarith
  set ℓ := Real.log u⁻¹ with hℓdef
  have hℓu : ℓ = - Real.log u := by rw [hℓdef, Real.log_inv]
  have hℓ : L₀ < ℓ := by linarith
  have hℓ1000 : 1000 < ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlog3 : 3 ≤ Real.log ℓ := by
    rw [Real.le_log_iff_exp_le hℓ0]
    have h := Real.exp_one_lt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h0 := Real.exp_pos 1
    nlinarith [pow_le_pow_left₀ h0.le h.le 3]
  have hlogpos : 0 < Real.log ℓ := by linarith
  have hDm : 0 ≤ Dm := le_trans hL hLD
  have hV0 : 0 < V := by linarith
  have hVs : V * Real.log ℓ ≤ 3 * ℓ := by
    have : V ≤ 3 * ℓ / Real.log ℓ := hV
    rwa [le_div_iff₀ hlogpos] at this
  have hVℓ : V ≤ ℓ := by nlinarith
  -- s
  set s := max (Real.log w / Real.log u) 0 with hs
  have hs0 : 0 ≤ s := le_max_right _ _
  have hsℓ : s * ℓ ≤ |Real.log w| := by
    rcases max_cases (Real.log w / Real.log u) 0 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hs, h]
      have hne : Real.log u ≠ 0 := by linarith
      have : Real.log w / Real.log u * ℓ = - Real.log w := by rw [hℓu]; field_simp
      rw [this]; exact neg_le_abs _
    · rw [hs, h]; simpa using hlw
  have hs10 : s * (10 * (|C₀| + 1)) ≤ 1 := by
    have h1 : s * (10 * (|C₀| + 1)) * (|Real.log w| + 1) ≤ 1 * (|Real.log w| + 1) := by
      have : 10 * (|C₀| + 1) * (|Real.log w| + 1) ≤ ℓ := by linarith
      nlinarith
    exact le_of_mul_le_mul_right h1 (by linarith)
  have he : |C₀| * s ^ 2 ≤ 1 / 100 := by
    have h2 : (s * (10 * (|C₀| + 1))) ^ 2 ≤ 1 := by
      have : 0 ≤ s * (10 * (|C₀| + 1)) := by positivity
      nlinarith
    nlinarith [sq_nonneg s, mul_nonneg hC (sq_nonneg s)]
  -- floor
  set Φ : ℝ := (⌊V * ℓ⌋ : ℝ) with hΦ
  have hΦ1 : V * ℓ - 1 < Φ := Int.sub_one_lt_floor _
  have hq : V - 1 / ℓ < Φ / ℓ := by
    rw [lt_div_iff₀ hℓ0, sub_mul, one_div, inv_mul_cancel₀ hℓ0.ne']; exact hΦ1
  have hinv : 1 / ℓ ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hℓ1000.le
  have hq1 : 1 < Φ / ℓ := by linarith
  have hqm : V - 1.001 < Φ / ℓ - 1 := by
    have : (1.001:ℝ) = 1 + 1/1000 := by norm_num
    linarith
  have hqpos : 0 < Φ / ℓ - 1 := by linarith
  set K := a / (Φ / ℓ - 1) with hK
  have hK0 : 0 ≤ K := div_nonneg (by linarith) hqpos.le
  have hKr : K ≤ 1.006 * (a / V) := by
    rw [hK, div_le_iff₀ hqpos]
    have : a / V * V = a := div_mul_cancel₀ _ hV0.ne'
    have hr : 0 < a / V := div_pos (by linarith) hV0
    nlinarith
  have hr : 0 < a / V := div_pos (by linarith) hV0
  have I1 := t7a_int (C₀ := C₀) (η := 1/500) (w := w) (u := u) (a := a) (Φ := Φ) (c := 0)
    (b := 0.7 + 1 / ℓ) hu hu1 hw (by norm_num) (by linarith) hq1 le_rfl (by positivity)
    (by have : (0.7:ℝ) = 7/10 := by norm_num
        linarith)
  have I2 := t7a_int (C₀ := C₀) (η := 1/500) (w := w) (u := u) (a := a) (Φ := Φ) (c := 0.7)
    (b := 1) hu hu1 hw (by norm_num) (by linarith) hq1 (by norm_num) (by norm_num) le_rfl
  rw [bnd6_eq]
  have hb1 : (0.7:ℝ) + 1 / ℓ ≤ 0.701 := by
    have : (0.7:ℝ) = 7/10 := by norm_num
    have : (0.701:ℝ) = 7/10 + 1/1000 := by norm_num
    linarith
  have hb10 : 0 ≤ (0.7:ℝ) + 1 / ℓ := by positivity
  have hbsq : ((0.7:ℝ) + 1 / ℓ) ^ 2 ≤ 0.491401 := by nlinarith [hb1, hb10]
  have hY := t7a_num _ _ hbsq he
  have hbr : 2.2 * ((1 + 1/500) * K * (((0.7:ℝ) + 1 / ℓ) ^ 2 - 0 ^ 2) / 2 + |C₀| * K * (s ^ 2 / 2))
      + (1 + 1/500) * ((1 + 1/500) * K * ((1:ℝ) ^ 2 - 0.7 ^ 2) / 2 + |C₀| * K * (s ^ 2 / 2))
      ≤ 0.82 * (a / V) := by
    have e : 2.2 * ((1 + 1/500) * K * (((0.7:ℝ) + 1 / ℓ) ^ 2 - 0 ^ 2) / 2 + |C₀| * K * (s ^ 2 / 2))
      + (1 + 1/500) * ((1 + 1/500) * K * ((1:ℝ) ^ 2 - 0.7 ^ 2) / 2 + |C₀| * K * (s ^ 2 / 2))
      = K * (2.2 * ((1 + 1/500) * (((0.7:ℝ) + 1 / ℓ) ^ 2 - 0 ^ 2) / 2 + |C₀| * s ^ 2 / 2)
      + (1 + 1/500) * ((1 + 1/500) * ((1:ℝ) ^ 2 - 0.7 ^ 2) / 2 + |C₀| * s ^ 2 / 2)) := by ring
    rw [e]
    exact t7a_tail _ _ _ hK0 hKr hY
  have hmain : Dm * (2.2 * (∫ θ in Set.Icc (0:ℝ) (0.7 + 1 / ℓ),
        mfac C₀ (1/500) w u θ * psiA a (Φ / (θ * ℓ) - 1)) +
      (1 + 1/500) * (∫ θ in Set.Icc (0.7:ℝ) 1,
        mfac C₀ (1/500) w u θ * psiA a (Φ / (θ * ℓ) - 1))) ≤ Dm * (0.82 * (a / V)) := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hbr) hDm
    linarith
  have h19 : 19 / ℓ ≤ 0.1 * (a / V) := by
    have : 190 / ℓ ≤ a / V := by
      rw [div_le_div_iff₀ hℓ0 hV0]; nlinarith
    have e : (19:ℝ) / ℓ = 0.1 * (190 / ℓ) := by ring
    rw [e]; nlinarith
  have hlg : Real.log ℓ / ℓ ≤ 0.015 * (a / V) := by
    have : Real.log ℓ / ℓ ≤ 0.015 * (a / V) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hℓ0 hV0]; nlinarith
    exact this
  have hlg0 : 0 ≤ Real.log ℓ / ℓ := by positivity
  have hA : 19 * Dm / ℓ ≤ Dm * (0.1 * (a / V)) := by
    rw [mul_div_right_comm]; nlinarith
  have hB : L * Real.log ℓ / ℓ ≤ Dm * (0.015 * (a / V)) := by
    rw [mul_div_assoc]
    calc L * (Real.log ℓ / ℓ) ≤ Dm * (Real.log ℓ / ℓ) := mul_le_mul_of_nonneg_right hLD hlg0
      _ ≤ _ := mul_le_mul_of_nonneg_left hlg hDm
  nlinarith

theorem t_7a : S_7a := t7a_core
end CoreTask_7a

/-! ## Section task 7b (proved separately, verified) -/
section CoreTask_7b
open E50 E50.Core

/- ## TASK 7b: section S_7b of the proof of CoreR1

Plan from the blueprint (paper notation; `Z = u⁻¹`; see the definitions in part B.1 above):

### S_7b (Lemma 7′(c), perturbed) — open
∀ a′ ≥ 2, ∀ ε, ∃ δ: ∫_{[0,b]} ψ_{a′}((1−e)/θ − 1) dθ ≤ 0.7 − c(a′) + ε for 0 ≤ e ≤ δ,
b ≤ 0.7 + δ. Source: I.§7 Lemma 7′(c); REALPRIMES §2.3 §9(ii). Outline: substitute θ = (1−e)θ′;
∫_0^{1/2} ψ_{a′}(1/θ′ − 1) = 1/2 − c(a′) (explicit: 1 on [1/(1+a′), 1/2], a′θ/(1−θ) below; FTC
with log); ψ ≤ 1 on [1/2, b/(1−e)]. Cases b < 0 (empty) and b/(1−e) < 1/2. 150–250 lines.
Mathlib: `intervalIntegral.integral_comp_mul_left`, `integral_eq_sub_of_hasDerivAt`. P = 0.98.
-/

lemma t7b_meas (a s : ℝ) : Measurable (fun θ : ℝ => psiA a (s / θ - 1)) := by
  unfold psiA
  have h1 : Measurable (fun θ : ℝ => s / θ - 1) := by fun_prop
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_le h1 measurable_const
  · exact measurable_const.min (measurable_const.div h1)

lemma t7b_intOn {a : ℝ} (ha : 0 ≤ a) (s B : ℝ) :
    MeasureTheory.IntegrableOn (fun θ : ℝ => psiA a (s / θ - 1)) (Set.Icc 0 B) := by
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := 1) (by simp) (t7b_meas a s).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (psiA_nonneg ha _)]
  exact psiA_le_one _ _

lemma t7b_calc {a s : ℝ} (ha : 2 ≤ a) (hs : 0 < s) :
    ∫ θ in (0:ℝ)..(s/2), psiA a (s / θ - 1) = s * (1/2 - cA a) := by
  have ha0 : 0 < a := by linarith
  set p := s / (1 + a) with hp
  have hp0 : 0 < p := by positivity
  have hpm : p ≤ s / 2 := by
    rw [hp]; apply div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith)
  have hint : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      IntervalIntegrable (fun θ : ℝ => psiA a (s / θ - 1)) MeasureTheory.volume u v := by
    intro u v hu huv
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le huv).2
      ((t7b_intOn ha0.le s v).mono_set (Set.Icc_subset_Icc hu le_rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := p) (hint 0 p le_rfl hp0.le)
    (hint p _ hp0.le hpm)]
  have h2 : ∫ θ in p..(s/2), psiA a (s / θ - 1) = s/2 - p := by
    have : ∫ θ in p..(s/2), psiA a (s / θ - 1) = ∫ θ in p..(s/2), (1:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le hpm] at hx
      obtain ⟨hx1, hx2⟩ := hx
      have hx0 : 0 < x := lt_of_lt_of_le hp0 hx1.le
      apply psiA_eq_one ha0
      have : s / x ≤ s / p := div_le_div_of_nonneg_left hs.le hp0 hx1.le
      have : s / p = 1 + a := by rw [hp]; field_simp
      linarith
    rw [this]; simp
  have h1 : ∫ θ in (0:ℝ)..p, psiA a (s / θ - 1) = -a * p + a * s * log (1 + 1 / a) := by
    have : ∫ θ in (0:ℝ)..p, psiA a (s / θ - 1) = ∫ θ in (0:ℝ)..p, a * θ / (s - θ) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le hp0.le] at hx
      obtain ⟨hx1, hx2⟩ := hx
      have hsx : 0 < s - x := by
        have : p < s := by rw [hp]; rw [div_lt_iff₀ (by linarith)]; nlinarith
        linarith
      have hge : a ≤ s / x - 1 := by
        have : s / p ≤ s / x := div_le_div_of_nonneg_left hs.le hx1 hx2
        have : s / p = 1 + a := by rw [hp]; field_simp
        linarith
      rw [psiA_eq_div ha0 hge]
      have : s / x - 1 = (s - x) / x := by field_simp
      rw [this]; field_simp
    rw [this]
    have hsp : 0 < s - p := by
      have : p < s := by rw [hp]; rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) p, HasDerivAt (fun θ : ℝ => -a * θ - a * s * log (s - θ))
        (a * x / (s - x)) x := by
      intro x hx
      rw [Set.uIcc_of_le hp0.le] at hx
      have hsx : 0 < s - x := by
        have : p < s := by rw [hp]; rw [div_lt_iff₀ (by linarith)]; nlinarith
        linarith [hx.2]
      have h1 : HasDerivAt (fun θ : ℝ => s - θ) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub s
      have h2 := h1.log hsx.ne'
      have h3 := ((hasDerivAt_id x).const_mul (-a)).sub (h2.const_mul (a * s))
      refine h3.congr_deriv ?_
      field_simp
      ring
    have hcont : ContinuousOn (fun x : ℝ => a * x / (s - x)) (Set.uIcc 0 p) := by
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      rw [Set.uIcc_of_le hp0.le] at hx
      have : p < s := by rw [hp]; rw [div_lt_iff₀ (by linarith)]; nlinarith
      linarith [hx.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
    have hk : s - p = s / (1 + 1 / a) := by
      rw [hp]; field_simp; ring
    have hl : log (s - p) = log s - log (1 + 1 / a) := by
      rw [hk, Real.log_div hs.ne' (by positivity)]
    simp only [mul_zero, sub_zero, hl]
    ring
  rw [h1, h2]
  have hap : a * p + p = s := by rw [hp]; field_simp; ring
  have : s * (1/2 - cA a) = s/2 - s + a * s * log (1 + 1 / a) := by unfold cA; ring
  rw [this]; linarith

lemma t7b_cle {a : ℝ} (ha : 2 ≤ a) : cA a ≤ 1 / 3 := by
  have ha0 : 0 < a := by linarith
  have h := Real.add_one_le_exp (0:ℝ)
  have hl : 1 / (a + 1) ≤ log (1 + 1 / a) := by
    have := Real.one_sub_inv_le_log_of_pos (x := 1 + 1 / a) (by positivity)
    have e : 1 - (1 + 1 / a)⁻¹ = 1 / (a + 1) := by field_simp; ring
    linarith
  have : a * (1 / (a + 1)) ≤ a * log (1 + 1 / a) := mul_le_mul_of_nonneg_left hl ha0.le
  have e2 : a * (1 / (a + 1)) = a / (a + 1) := by ring
  have : 2 / 3 ≤ a / (a + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  unfold cA; linarith

theorem t_7b : S_7b := by
  intro a' ha ε hε
  have ha0 : 0 < a' := by linarith
  refine ⟨min (ε/2) (1/2), by positivity, ?_⟩
  intro e b he heδ hb
  have hd1 : min (ε/2) (1/2) ≤ ε/2 := min_le_left _ _
  have hd2 : min (ε/2) (1/2) ≤ 1/2 := min_le_right _ _
  have hc := t7b_cle ha
  have hcp := cA_pos ha0
  set s := 1 - e with hsdef
  have hs : 1/2 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  set m := s / 2 with hm
  have hm0 : 0 ≤ m := by positivity
  set B := max b m with hB
  have hmB : m ≤ B := le_max_right _ _
  have hBle : B ≤ 0.7 + min (ε/2) (1/2) := by
    apply max_le hb; norm_num; linarith
  have hfi : ∀ B' : ℝ, MeasureTheory.IntegrableOn (fun θ : ℝ => psiA a' (s / θ - 1)) (Set.Icc 0 B') :=
    fun B' => t7b_intOn ha0.le s B'
  have hsub : Set.Icc 0 b ⊆ Set.Icc 0 m ∪ Set.Ioc m B := by
    intro x hx
    by_cases h : x ≤ m
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨lt_of_not_ge h, le_trans hx.2 (le_max_left _ _)⟩
  have hU : Set.Icc 0 m ∪ Set.Ioc m B ⊆ Set.Icc (0:ℝ) B := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨hx.1, le_trans hx.2 hmB⟩
    · exact ⟨le_trans hm0 hx.1.le, hx.2⟩
  have hI2 : MeasureTheory.IntegrableOn (fun θ : ℝ => psiA a' (s / θ - 1)) (Set.Ioc m B) :=
    (hfi B).mono_set (fun x hx => ⟨le_trans hm0 hx.1.le, hx.2⟩)
  have hI1 : MeasureTheory.IntegrableOn (fun θ : ℝ => psiA a' (s / θ - 1)) (Set.Icc 0 m) :=
    hfi m
  have step1 : ∫ θ in Set.Icc (0:ℝ) b, psiA a' (s / θ - 1) ≤
      ∫ θ in Set.Icc (0:ℝ) m ∪ Set.Ioc m B, psiA a' (s / θ - 1) := by
    apply MeasureTheory.setIntegral_mono_set ((hfi B).mono_set hU)
    · exact Filter.Eventually.of_forall (fun x => psiA_nonneg ha0.le _)
    · exact hsub.eventuallyLE
  have step2 : ∫ θ in Set.Icc (0:ℝ) m ∪ Set.Ioc m B, psiA a' (s / θ - 1) =
      (∫ θ in Set.Icc (0:ℝ) m, psiA a' (s / θ - 1)) + ∫ θ in Set.Ioc m B, psiA a' (s / θ - 1) := by
    apply MeasureTheory.setIntegral_union _ measurableSet_Ioc hI1 hI2
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_le.2 hx'.1)
  have step3 : ∫ θ in Set.Ioc m B, psiA a' (s / θ - 1) ≤ B - m := by
    have : ∫ θ in Set.Ioc m B, psiA a' (s / θ - 1) ≤ ∫ θ in Set.Ioc m B, (1:ℝ) :=
      MeasureTheory.setIntegral_mono hI2 (by simp) (fun x => psiA_le_one _ _)
    simpa [Real.volume_real_Ioc_of_le hmB] using this
  have step4 : ∫ θ in Set.Icc (0:ℝ) m, psiA a' (s / θ - 1) = s * (1/2 - cA a') := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hm0]
    exact t7b_calc ha (by linarith)
  have hsm : s * (1/2 - cA a') ≤ 1/2 - cA a' := by nlinarith
  have := step1.trans (step2.le.trans (add_le_add (step4.le.trans hsm) step3))
  have e3 : B - m ≤ 0.2 + 1.5 * min (ε/2) (1/2) := by
    rw [hm]; norm_num at hBle ⊢; linarith [hsdef]
  norm_num at e3 ⊢
  linarith [hd1]
end CoreTask_7b

/-! ## Section task 9a (proved separately, verified) -/
section CoreTask_9a
open E50 E50.Core

/- ## TASK 9a: section S_9a of the proof of CoreR1

Plan from the blueprint (paper notation; `Z = u⁻¹`; see the definitions in part B.1 above):

### S_9a (R1(ii)) — open
Given Cor. 8′(ii), for κ, ε > 0 and small u: A^{el_u}(I) ≤ ((L+κ)(0.7 − c(a′)) + ε)|I| on 𝒲(u,y),
a′ = a D_max/L. Source: REALPRIMES §2.3 §9(ii); I.§9(ii). Outline: comp(I) ≤ comp([s,t]) (`g_mono`)
≤ P_{Φ_el;31,B′} (S_dom) ≤ |I|∫ m S (S_P, no sliver), with S(θ) = (L+κ)ψ_{a′}(W_θ) if u^θ < v₀(κ),
else D_max ψ_a(W_θ) (Cor. 8′(iii): min(L+κ, D_max ψ_a(W)) ≤ (L+κ)ψ_{a′}(W)); W_θ = (1−ε_u)/θ − 1,
ε_u = 2 log log Z/log Z; θ < θ_f (u^θ ≥ v₀): ψ_a ≤ 2aθ, contributes O(θ_f²) → 0; C₀ part
O(θ_w²) → 0; main part by S_7b with e = ε_u, b = θ₂ ≤ 0.7 + 1/log Z; choose η ≤ ε/(2(L+κ)).
300–500 lines. P = 0.95.
-/

open MeasureTheory

lemma t9a_psiA_mono {a a' : ℝ} (h : a ≤ a') (x : ℝ) : psiA a x ≤ psiA a' x := by
  unfold psiA; split_ifs with hx
  · exact le_rfl
  · push Not at hx
    exact min_le_min le_rfl (div_le_div_of_nonneg_right h hx.le)

lemma t9a_psiA_meas (a : ℝ) : Measurable (psiA a) := by
  unfold psiA
  exact Measurable.ite measurableSet_Iic measurable_const
    (measurable_const.min (measurable_const.div measurable_id))

lemma t9a_Wexp_eq (Φ u θ : ℝ) :
    Wexp Φ u⁻¹ θ = (1 - (1 - log Φ / log u⁻¹)) / θ - 1 := by
  unfold Wexp
  rw [div_mul_eq_div_div_swap]; ring

lemma t9a_psiA_small {a' θ e : ℝ} (ha : 0 < a') (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (he : e ≤ 1 / 4) :
    psiA a' ((1 - e) / θ - 1) ≤ 2 * a' * θ := by
  have h4 : 4 ≤ 1 / θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hx : 1 / (2 * θ) ≤ (1 - e) / θ - 1 := by
    have e1 : (1 - e) / θ = (1 - e) * (1 / θ) := by ring
    have e2 : 1 / (2 * θ) = (1 / θ) / 2 := by field_simp
    rw [e1, e2]
    nlinarith
  have hx0 : 0 < (1 - e) / θ - 1 := lt_of_lt_of_le (by positivity) hx
  unfold psiA
  rw [if_neg (not_le.mpr hx0)]
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ hx0]
  calc a' = 2 * a' * θ * (1 / (2 * θ)) := by field_simp
    _ ≤ 2 * a' * θ * ((1 - e) / θ - 1) :=
        mul_le_mul_of_nonneg_left hx (by positivity)

lemma t9a_comp_mono (Φ Z T s t : ℝ) (hT : 31 ≤ T) {I : Set ℝ} (hI : I ∈ ivls s t) :
    comp Φ Z T I ≤ comp Φ Z T (Icc s t) := by
  have hsub : I ⊆ Icc s t := by
    simp only [ivls, Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact subset_rfl
    · exact Ico_subset_Icc_self
    · exact Ioc_subset_Icc_self
    · exact Ioo_subset_Icc_self
  unfold comp
  refine mul_le_mul_of_nonneg_left ?_ (mertensM_nonneg Z)
  refine intervalIntegral.integral_mono_on hT (integrand_intervalIntegrable_ivls Φ s t T hT I hI)
    (integrand_intervalIntegrable_ivls Φ s t T hT (Icc s t) (by simp [ivls])) ?_
  intro r hr
  have hlog : 0 < log r := Real.log_pos (by linarith [hr.1])
  exact div_le_div_of_nonneg_right (g_mono (by linarith [hr.1]) hsub) hlog.le

noncomputable def t9aS (u v₀ c Dmax a a' Φ θ : ℝ) : ℝ :=
  if u ^ θ < v₀ then c * psiA a' (Wexp Φ u⁻¹ θ) else Dmax * psiA a (Wexp Φ u⁻¹ θ)

lemma t9aS_nonneg {u v₀ c Dmax a a' Φ : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ Dmax) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (θ : ℝ) : 0 ≤ t9aS u v₀ c Dmax a a' Φ θ := by
  unfold t9aS; split_ifs
  · exact mul_nonneg hc (psiA_nonneg ha' _)
  · exact mul_nonneg hD (psiA_nonneg ha _)

lemma t9aS_le {u v₀ c Dmax a a' Φ : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ Dmax) (ha : 0 ≤ a) (haa : a ≤ a')
    (θ : ℝ) : t9aS u v₀ c Dmax a a' Φ θ ≤ max c Dmax * psiA a' (Wexp Φ u⁻¹ θ) := by
  have hp := psiA_nonneg (ha.trans haa) (Wexp Φ u⁻¹ θ)
  unfold t9aS; split_ifs
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp
  · exact (mul_le_mul_of_nonneg_left (t9a_psiA_mono haa _) hD).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

lemma t9aS_integrable (u v₀ c Dmax a a' Φ lo hi : ℝ) (hc : 0 ≤ c) (hD : 0 ≤ Dmax) (ha : 0 ≤ a)
    (haa : a ≤ a') :
    IntegrableOn (t9aS u v₀ c Dmax a a' Φ) (Icc lo hi) := by
  refine MeasureTheory.IntegrableOn.of_bound (by simp) ?_ (max c Dmax) ?_
  · have : Measurable (t9aS u v₀ c Dmax a a' Φ) := by
      unfold t9aS
      refine Measurable.ite (measurableSet_lt (measurable_const.pow measurable_id) measurable_const)
        ?_ ?_
      · exact measurable_const.mul ((t9a_psiA_meas a').comp (by unfold Wexp; fun_prop))
      · exact measurable_const.mul ((t9a_psiA_meas a).comp (by unfold Wexp; fun_prop))
    exact this.aestronglyMeasurable
  · refine ae_of_all _ fun θ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (t9aS_nonneg hc hD ha (ha.trans haa) θ)]
    refine (t9aS_le hc hD ha haa θ).trans ?_
    calc max c Dmax * psiA a' (Wexp Φ u⁻¹ θ) ≤ max c Dmax * 1 :=
          mul_le_mul_of_nonneg_left (psiA_le_one _ _) (le_trans hc (le_max_left _ _))
      _ = max c Dmax := mul_one _

/-- the majorant is admissible -/
lemma t9a_sigma {y w v₀ L κ' Dmax a : ℝ} (hL : 0 < L) (hLD : L ≤ Dmax) (ha : 200 ≤ a) (hκ : 0 < κ')
    (hw : 0 < w) (hDs : w < v₀ → DsharpLe y w (L + κ'))
    (hSig : ∀ W : ℝ, SigmaLe y w W (Dmax * psiA a W)) (W : ℝ) :
    SigmaLe y w W (if w < v₀ then (L + κ') * psiA (a * Dmax / L) W else Dmax * psiA a W) := by
  have ha0 : 0 < a := by linarith
  have hD0 : 0 < Dmax := lt_of_lt_of_le hL hLD
  have haa : a ≤ a * Dmax / L := by
    rw [le_div_iff₀ hL]; nlinarith
  split_ifs with hwv
  · by_cases hW : W ≤ a * Dmax / L
    · rw [psiA_eq_one (by linarith) hW, mul_one]
      exact SigmaLe_of_DsharpLe hw (hDs hwv) W
    · push Not at hW
      refine SigmaLe_mono hw (hSig W) ?_
      have hW' : a ≤ W := by linarith
      have hW0 : 0 < W := by linarith
      rw [psiA_eq_div ha0 hW', psiA_eq_div (by linarith) hW.le]
      have e1 : Dmax * (a / W) = (a * Dmax) / W := by ring
      have e2 : (L + κ') * (a * Dmax / L / W) = ((L + κ') * (a * Dmax / L)) / W := by ring
      rw [e1, e2]
      refine div_le_div_of_nonneg_right ?_ hW0.le
      have : (L + κ') * (a * Dmax / L) = a * Dmax + κ' * (a * Dmax / L) := by field_simp
      rw [this]
      have : 0 ≤ κ' * (a * Dmax / L) := by positivity
      linarith
  · exact hSig W

/-- the integral of the pointwise bound -/
lemma t9a_int {f ψ : ℝ → ℝ} {θ₁ θ₂ θc A Kc : ℝ} (hθ₁ : 0 ≤ θ₁) (hθc : 0 ≤ θc) (hA : 0 ≤ A)
    (hKc : 0 ≤ Kc) (hψ0 : ∀ θ, 0 ≤ ψ θ) (hψ : IntegrableOn ψ (Icc 0 θ₂))
    (hf : IntegrableOn f (Icc θ₁ θ₂))
    (hF : ∀ θ ∈ Icc θ₁ θ₂, f θ ≤ A * ψ θ + (Iio θc).indicator (fun _ => Kc) θ) :
    ∫ θ in Icc θ₁ θ₂, f θ ≤ A * (∫ θ in Icc 0 θ₂, ψ θ) + Kc * θc := by
  have hsub : Icc θ₁ θ₂ ⊆ Icc 0 θ₂ := Icc_subset_Icc_left hθ₁
  have hψ1 : IntegrableOn ψ (Icc θ₁ θ₂) := hψ.mono_set hsub
  have hind : IntegrableOn ((Iio θc).indicator (fun _ => Kc)) (Icc θ₁ θ₂) :=
    (integrableOn_const (by simp) (by simp)).indicator measurableSet_Iio
  have h1 : ∫ θ in Icc θ₁ θ₂, f θ ≤
      ∫ θ in Icc θ₁ θ₂, (A * ψ θ + (Iio θc).indicator (fun _ => Kc) θ) :=
    setIntegral_mono_on hf ((hψ1.const_mul A).add hind) measurableSet_Icc hF
  have h2 : ∫ θ in Icc θ₁ θ₂, ψ θ ≤ ∫ θ in Icc 0 θ₂, ψ θ :=
    setIntegral_mono_set hψ (ae_of_all _ fun θ => hψ0 θ) (Filter.Eventually.of_forall hsub)
  have h3 : ∫ θ in Icc θ₁ θ₂, (Iio θc).indicator (fun _ => Kc) θ ≤ Kc * θc := by
    rw [setIntegral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul]
    have hv : volume.real (Icc θ₁ θ₂ ∩ Iio θc) ≤ θc := by
      calc volume.real (Icc θ₁ θ₂ ∩ Iio θc) ≤ volume.real (Icc θ₁ θc) := by
            refine measureReal_mono (fun θ hθ => ⟨hθ.1.1, hθ.2.le⟩) (by simp)
        _ = max (θc - θ₁) 0 := Real.volume_real_Icc
        _ ≤ θc := max_le (by linarith) hθc
    nlinarith
  rw [integral_add (hψ1.const_mul A) hind, integral_const_mul] at h1
  have h4 := mul_le_mul_of_nonneg_left h2 hA
  refine h1.trans ?_
  exact add_le_add h4 h3

lemma t9a_mfac_le {C₀ η w u θ : ℝ} (hC₀ : 1 ≤ C₀) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    0 ≤ mfac C₀ η w u θ ∧ mfac C₀ η w u θ ≤ C₀ + 2 := by
  unfold mfac; split_ifs <;> constructor <;> linarith

lemma t9a_point {u w₀ v₀ C₀ η c Dmax a a' Φ c₁ θc θ e : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hc₁ : 0 < c₁) (hc₁w : c₁ ≤ w₀) (hc₁v : c₁ < v₀) (hC₀ : 1 ≤ C₀) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hc : 0 ≤ c) (hD : 0 ≤ Dmax) (ha : 0 ≤ a) (haa : a ≤ a') (ha' : 0 < a') (hθ : 0 < θ)
    (he : e = 1 - log Φ / log u⁻¹) (he4 : e ≤ 1 / 4) (hθc : θc = log c₁ / log u) (hθc0 : 0 ≤ θc)
    (hθc4 : θc ≤ 1 / 4) :
    mfac C₀ η w₀ u θ * t9aS u v₀ c Dmax a a' Φ θ ≤
      (1 + η) * c * psiA a' (Wexp Φ u⁻¹ θ) +
        (Iio θc).indicator (fun _ => 2 * (C₀ + 2) * max c Dmax * a' * θc) θ := by
  have hlu : log u < 0 := Real.log_neg hu hu1
  have hK : 0 ≤ 2 * (C₀ + 2) * max c Dmax * a' * θc := by
    have : 0 ≤ max c Dmax := le_trans hc (le_max_left _ _)
    positivity
  have hψ := psiA_nonneg ha'.le (Wexp Φ u⁻¹ θ)
  by_cases h : u ^ θ ≤ c₁
  · have e1 : mfac C₀ η w₀ u θ = 1 + η := by simp only [mfac, if_pos (le_trans h hc₁w)]
    have e2 : t9aS u v₀ c Dmax a a' Φ θ = c * psiA a' (Wexp Φ u⁻¹ θ) := by
      simp only [t9aS, if_pos (lt_of_le_of_lt h hc₁v)]
    rw [e1, e2]
    have : 0 ≤ (Iio θc).indicator (fun _ => 2 * (C₀ + 2) * max c Dmax * a' * θc) θ :=
      Set.indicator_nonneg (fun _ _ => hK) _
    nlinarith
  · push Not at h
    have hθθc : θ < θc := by
      have h1 : log c₁ < log (u ^ θ) := Real.log_lt_log hc₁ h
      rw [Real.log_rpow hu] at h1
      rw [hθc, lt_div_iff_of_neg hlu]; linarith
    rw [Set.indicator_of_mem (show θ ∈ Iio θc from hθθc)]
    obtain ⟨hm0, hm1⟩ := t9a_mfac_le (u := u) (w := w₀) (θ := θ) hC₀ hη0 hη1
    have hS := t9aS_le (u := u) (v₀ := v₀) (Φ := Φ) hc hD ha haa θ
    have hS0 := t9aS_nonneg (u := u) (v₀ := v₀) (Φ := Φ) hc hD ha ha'.le θ
    have hsm : psiA a' (Wexp Φ u⁻¹ θ) ≤ 2 * a' * θ := by
      rw [t9a_Wexp_eq, ← he]
      exact t9a_psiA_small ha' hθ (by linarith) he4
    have h1 : mfac C₀ η w₀ u θ * t9aS u v₀ c Dmax a a' Φ θ ≤
        (C₀ + 2) * (max c Dmax * (2 * a' * θ)) :=
      mul_le_mul hm1 (hS.trans (mul_le_mul_of_nonneg_left hsm (le_trans hc (le_max_left _ _))))
        hS0 (by linarith)
    have h2 : (C₀ + 2) * (max c Dmax * (2 * a' * θ)) ≤ 2 * (C₀ + 2) * max c Dmax * a' * θc := by
      have : 0 ≤ max c Dmax := le_trans hc (le_max_left _ _)
      have h3 : θ ≤ θc := hθθc.le
      have : (C₀ + 2) * (max c Dmax * (2 * a')) * θ ≤ (C₀ + 2) * (max c Dmax * (2 * a')) * θc :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith
    have h4 : 0 ≤ (1 + η) * c * psiA a' (Wexp Φ u⁻¹ θ) := by positivity
    linarith

lemma t9a_lam_pos {t : ℝ} (ht : 1 < t) : 0 < lam t := by
  unfold lam
  have h0 : 0 < 1 / t := by positivity
  have h1 : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
  have := Real.log_neg (by linarith : 0 < 1 - 1 / t) (by linarith)
  linarith

lemma t9a_lam_le_inv {t : ℝ} (ht : 2 ≤ t) : lam t ≤ 1 / (t - 1) := by
  unfold lam
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have e : 1 - 1 / t = (t - 1) / t := by field_simp
  have h1 : 0 < 1 - 1 / t := by rw [e]; positivity
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  rw [e, inv_div] at h2
  rw [e]
  have h4 : 1 - t / (t - 1) = -(1 / (t - 1)) := by field_simp; ring
  linarith

lemma t9a_one_div_le_lam {t : ℝ} (ht : 1 < t) : 1 / t ≤ lam t := by
  unfold lam
  have h0 : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
  have h1 : 0 < 1 - 1 / t := by linarith
  have := Real.log_le_sub_one_of_pos h1
  linarith

lemma t9a_Bp {u : ℝ} (hu : 0 < u) (hℓ : 100 ≤ log u⁻¹) :
    71 ≤ Bp u⁻¹ ∧ Bp u⁻¹ ≤ u⁻¹ ∧ exp (-(0.7 * log u⁻¹)) ≤ lam (Bp u⁻¹) ∧
      17 * u ≤ exp (-(0.7 * log u⁻¹)) := by
  have hZ : u⁻¹ = exp (log u⁻¹) := (Real.exp_log (inv_pos.2 hu)).symm
  have hu' : u = exp (-log u⁻¹) := by
    rw [Real.exp_neg, ← hZ, inv_inv]
  generalize log u⁻¹ = ℓ at hℓ hZ hu' ⊢
  have hBp : Bp u⁻¹ = exp (0.7 * ℓ) := by
    unfold Bp; rw [hZ, ← Real.exp_mul]; ring_nf
  have h70 : 70 + 1 ≤ exp (0.7 * ℓ) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (by linarith : (70 : ℝ) ≤ 0.7 * ℓ))
    exact Real.add_one_le_exp 70
  have h31 : 71 ≤ Bp u⁻¹ := by rw [hBp]; linarith
  refine ⟨h31, ?_, ?_, ?_⟩
  · rw [hBp, hZ]
    exact Real.exp_le_exp.2 (by linarith)
  · have h1 := t9a_one_div_le_lam (by linarith : (1 : ℝ) < Bp u⁻¹)
    refine le_trans (le_of_eq ?_) h1
    rw [hBp, one_div, ← Real.exp_neg]
  · have h3 : 30 + 1 ≤ exp (0.3 * ℓ) := by
      refine le_trans ?_ (Real.exp_le_exp.2 (by linarith : (30 : ℝ) ≤ 0.3 * ℓ))
      exact Real.add_one_le_exp 30
    have e : exp (-(0.7 * ℓ)) = exp (-ℓ) * exp (0.3 * ℓ) := by
      rw [← Real.exp_add]; ring_nf
    rw [e, hu']
    have := Real.exp_pos (-ℓ)
    nlinarith

lemma t9a_theta2 {u δ X : ℝ} (hu : 0 < u) (hu1 : u < 1) (hδ : 0 < δ) (hℓ : 100 ≤ log u⁻¹)
    (hℓδ : 5 / δ ≤ log u⁻¹) (hX : X ≤ 8 * u) :
    thHi u (Bp u⁻¹) X ≤ 0.7 + δ := by
  obtain ⟨hB31, hBZ, hlam, h17⟩ := t9a_Bp hu hℓ
  have hlu : log u = -log u⁻¹ := by rw [Real.log_inv]; ring
  have hℓδ' : 5 ≤ δ * log u⁻¹ := by
    rw [div_le_iff₀ hδ] at hℓδ; linarith
  have hE := Real.exp_pos (-(0.7 * log u⁻¹))
  have hpos : 0 < (lam (Bp u⁻¹) - X) / 2.02 := by
    apply div_pos _ (by norm_num); linarith
  unfold thHi
  rw [div_le_iff_of_neg (Real.log_neg hu hu1)]
  refine le_trans ?_ (Real.log_le_log hpos (le_max_right _ _))
  rw [Real.le_log_iff_exp_le hpos]
  have e : exp ((0.7 + δ) * log u) = exp (-(0.7 * log u⁻¹)) * exp (-(δ * log u⁻¹)) := by
    rw [← Real.exp_add, hlu]; ring_nf
  rw [e]
  have h6 : 5 + 1 ≤ exp (δ * log u⁻¹) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have h7 : exp (-(δ * log u⁻¹)) ≤ 1 / 6 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

lemma t9a_e {ℓ δ : ℝ} (hδ : 0 < δ) (hℓ1 : 1 ≤ ℓ) (hℓ : 16 / δ ^ 2 ≤ ℓ) :
    0 ≤ 2 * log ℓ / ℓ ∧ 2 * log ℓ / ℓ ≤ δ := by
  have hℓ0 : 0 < ℓ := by linarith
  refine ⟨div_nonneg (by have := Real.log_nonneg hℓ1; linarith) hℓ0.le, ?_⟩
  set s := √ℓ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hℓ0
  have hss : s * s = ℓ := Real.mul_self_sqrt hℓ0.le
  have hlog : log ℓ ≤ 2 * s := by
    have h1 : log ℓ = 2 * log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have h2 := Real.log_le_sub_one_of_pos hs0
    linarith
  have hsδ : 4 / δ ≤ s := by
    have : (4 / δ) ^ 2 ≤ s ^ 2 := by
      rw [div_pow, sq s, hss]; norm_num; exact hℓ
    exact le_of_sq_le_sq (by simpa using this) hs0.le |> fun h => by simpa using h
  rw [div_le_iff₀ hℓ0]
  have : 4 ≤ δ * s := by rw [div_le_iff₀ hδ] at hsδ; linarith
  nlinarith

lemma t9a_Phi {u : ℝ} (hu : 0 < u) (hℓ : 1 ≤ log u⁻¹) :
    1 - log (PhiEl u⁻¹) / log u⁻¹ = 2 * log (log u⁻¹) / log u⁻¹ := by
  have hℓ0 : 0 < log u⁻¹ := by linarith
  have h1 : log (PhiEl u⁻¹) = log u⁻¹ - 2 * log (log u⁻¹) := by
    unfold PhiEl
    rw [Real.log_div (inv_pos.2 hu).ne' (pow_pos hℓ0 2).ne', Real.log_pow]; push_cast; ring
  rw [h1, sub_div, div_self hℓ0.ne']; ring

lemma t9a_mfac_meas (C₀ η w u : ℝ) : Measurable (fun θ => mfac C₀ η w u θ) := by
  unfold mfac
  exact Measurable.ite (measurableSet_le (measurable_const.pow measurable_id) measurable_const)
    measurable_const measurable_const

lemma t9aS_meas (u v₀ c Dmax a a' Φ : ℝ) : Measurable (t9aS u v₀ c Dmax a a' Φ) := by
  unfold t9aS
  refine Measurable.ite (measurableSet_lt (measurable_const.pow measurable_id) measurable_const)
    ?_ ?_
  · exact measurable_const.mul ((t9a_psiA_meas a').comp (by unfold Wexp; fun_prop))
  · exact measurable_const.mul ((t9a_psiA_meas a).comp (by unfold Wexp; fun_prop))

lemma t9a_f_int (C₀ η w₀ u v₀ c Dmax a a' Φ lo hi : ℝ) (hC₀ : 1 ≤ C₀) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hc : 0 ≤ c) (hD : 0 ≤ Dmax) (ha : 0 ≤ a) (haa : a ≤ a') :
    IntegrableOn (fun θ => mfac C₀ η w₀ u θ * t9aS u v₀ c Dmax a a' Φ θ) (Icc lo hi) := by
  refine MeasureTheory.IntegrableOn.of_bound (by simp) ?_ ((C₀ + 2) * max c Dmax) ?_
  · exact ((t9a_mfac_meas C₀ η w₀ u).mul (t9aS_meas u v₀ c Dmax a a' Φ)).aestronglyMeasurable
  · refine ae_of_all _ fun θ => ?_
    obtain ⟨hm0, hm1⟩ := t9a_mfac_le (u := u) (w := w₀) (θ := θ) hC₀ hη0 hη1
    have hS0 := t9aS_nonneg (u := u) (v₀ := v₀) (Φ := Φ) hc hD ha (ha.trans haa) θ
    have hS1 : t9aS u v₀ c Dmax a a' Φ θ ≤ max c Dmax := by
      refine (t9aS_le hc hD ha haa θ).trans ?_
      calc max c Dmax * psiA a' (Wexp Φ u⁻¹ θ) ≤ max c Dmax * 1 :=
            mul_le_mul_of_nonneg_left (psiA_le_one _ _) (le_trans hc (le_max_left _ _))
        _ = max c Dmax := mul_one _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 hS0)]
    exact mul_le_mul hm1 hS1 hS0 (by linarith)

lemma t9a_psi_int (a' u Φ lo hi : ℝ) (ha' : 0 ≤ a') :
    IntegrableOn (fun θ => psiA a' (Wexp Φ u⁻¹ θ)) (Icc lo hi) := by
  refine MeasureTheory.IntegrableOn.of_bound (by simp) ?_ 1 ?_
  · exact ((t9a_psiA_meas a').comp (by unfold Wexp; fun_prop)).aestronglyMeasurable
  · refine ae_of_all _ fun θ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (psiA_nonneg ha' _)]
    exact psiA_le_one _ _

set_option maxHeartbeats 2000000 in
lemma t9a_main (hdom : S_dom) (hP : S_P) (h7b : S_7b) : S_9a := by
  intro hPB y L Dmax a hL hLD ha hT hSig κ ε hκ hε
  have hD0 : 0 < Dmax := lt_of_lt_of_le hL hLD
  have ha0 : 0 < a := by linarith
  set a' : ℝ := a * Dmax / L with ha'
  have haa : a ≤ a' := by rw [ha', le_div_iff₀ hL]; nlinarith
  have ha'0 : 0 < a' := by linarith
  set κ' : ℝ := κ / 2 with hκ'
  have hκ'0 : 0 < κ' := by positivity
  obtain ⟨v₀, hv₀, HT⟩ := hT κ' hκ'0
  have hDs0 : ∀ v : ℝ, 0 < v → v < v₀ → DsharpLe y v (L + κ') := by
    intro v hv hvv s t J hJ hsub h1 h2
    have hb := (HT v hv hvv).2 s t J hJ hsub h1 h2
    have := (abs_le.mp hb).2
    linarith
  set ε' : ℝ := ε / (4 * (L + κ)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ₇, hδ₇, H7⟩ := h7b a' (by linarith) ε' hε'0
  have hm : 0 ≤ 0.7 - cA a' := by
    by_contra hneg
    push Not at hneg
    obtain ⟨δ, hδ, H⟩ := h7b a' (by linarith) (-(0.7 - cA a') / 2) (by linarith)
    have h1 := H 0 0 le_rfl hδ.le (by linarith)
    have h0 : 0 ≤ ∫ θ in Icc (0 : ℝ) 0, psiA a' ((1 - 0) / θ - 1) :=
      setIntegral_nonneg measurableSet_Icc (fun θ _ => psiA_nonneg ha'0.le _)
    linarith
  set η : ℝ := min (1 / 10) (κ / (2 * L + κ)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 10 := min_le_left _ _
  have hη2 : η ≤ κ / (2 * L + κ) := min_le_right _ _
  have hA : (1 + η) * (L + κ') ≤ L + κ := by
    have h := hη2
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨C₀, hC₀, HP⟩ := hP hPB
  obtain ⟨w₀, hw₀, uP, huP, HP'⟩ := HP η hη0
  set c₁ : ℝ := min (min w₀ (v₀ / 2)) (1 / 2) with hc₁
  have hc₁0 : 0 < c₁ := lt_min (lt_min hw₀ (by positivity)) (by norm_num)
  have hc₁w : c₁ ≤ w₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc₁v : c₁ < v₀ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hc₁2 : c₁ ≤ 1 / 2 := min_le_right _ _
  have hlc₁ : log c₁ < 0 := Real.log_neg hc₁0 (by linarith)
  set M₁ : ℝ := max (L + κ') Dmax with hM₁
  have hM₁0 : 0 < M₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set K : ℝ := 2 * (C₀ + 2) * M₁ * a' with hK
  have hK0 : 0 < K := by positivity
  set δc : ℝ := min (1 / 4) (ε / (4 * K)) with hδc
  have hδc0 : 0 < δc := lt_min (by norm_num) (by positivity)
  set δe : ℝ := min δ₇ (1 / 4) with hδe
  have hδe0 : 0 < δe := lt_min hδ₇ (by norm_num)
  set ℓ₀ : ℝ := max (max 100 (5 / δ₇)) (max (16 / δe ^ 2) ((-log c₁) / δc)) with hℓ₀
  refine ⟨min (min uP v₀) (min (exp (-ℓ₀)) (1 / 2)), lt_min (lt_min huP hv₀)
    (lt_min (exp_pos _) (by norm_num)), ?_⟩
  intro u hu hu7 s t I hI hIsub h1 h2
  have huP' : u < uP := lt_of_lt_of_le hu7 (le_trans (min_le_left _ _) (min_le_left _ _))
  have huv : u < v₀ := lt_of_lt_of_le hu7 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hue : u < exp (-ℓ₀) := lt_of_lt_of_le hu7 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hu1 : u < 1 := by
    have := lt_of_lt_of_le hu7 (le_trans (min_le_right _ _) (min_le_right _ _)); linarith
  have hlu : log u < 0 := Real.log_neg hu hu1
  have hℓ : ℓ₀ < log u⁻¹ := by
    have := Real.log_lt_log hu hue
    rw [Real.log_exp] at this
    rw [Real.log_inv]; linarith
  set ℓ : ℝ := log u⁻¹ with hℓdef
  have hlu' : log u = -ℓ := by rw [hℓdef, Real.log_inv]; ring
  have hℓ100 : 100 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ.le
  have hℓ7 : 5 / δ₇ ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ.le
  have hℓe : 16 / δe ^ 2 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ.le
  have hℓc : (-log c₁) / δc ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ.le
  have hst : s < t := by linarith
  obtain ⟨hIsub', hs, ht⟩ := ivls_bounds hI hst hIsub
  obtain ⟨hB71, hBZ, hlam, h17⟩ := t9a_Bp hu hℓ100
  have hsl : ¬ lam (Bp u⁻¹) < 17 * u := not_lt.2 (le_trans h17 hlam)
  -- e
  set e : ℝ := 1 - log (PhiEl u⁻¹) / log u⁻¹ with he
  obtain ⟨he0, heδ⟩ := t9a_e hδe0 (by linarith) hℓe
  have hePhi : e = 2 * log ℓ / ℓ := t9a_Phi hu (by linarith)
  have he7 : e ≤ δ₇ := by rw [hePhi]; exact heδ.trans (min_le_left _ _)
  have he4 : e ≤ 1 / 4 := by rw [hePhi]; exact heδ.trans (min_le_right _ _)
  have he0' : 0 ≤ e := by rw [hePhi]; exact he0
  -- θc
  set θc : ℝ := log c₁ / log u with hθc
  have hθc0 : 0 ≤ θc := div_nonneg_of_nonpos hlc₁.le hlu.le
  have hθcδ : θc ≤ δc := by
    rw [hθc, div_le_iff_of_neg hlu, hlu']
    rw [div_le_iff₀ hδc0] at hℓc
    linarith
  have hθc4 : θc ≤ 1 / 4 := hθcδ.trans (min_le_left _ _)
  have hKθ : K * θc ≤ ε / 4 := by
    have h1 : θc ≤ ε / (4 * K) := hθcδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the θ range
  set θ₁ : ℝ := thLo u 31 with hθ₁
  set θ₂ : ℝ := thHi u (Bp u⁻¹) (t - s) with hθ₂
  have hlam31 : lam 31 ≤ 1 / 30 := by
    have := t9a_lam_le_inv (by norm_num : (2 : ℝ) ≤ 31); norm_num at this ⊢; linarith
  have hlam31' : 0 < lam 31 := t9a_lam_pos (by norm_num)
  have hθ₁pos : 0 < θ₁ := by
    rw [hθ₁, thLo]
    exact div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) hlu
  have hθ₂ : θ₂ ≤ 0.7 + δ₇ := t9a_theta2 hu hu1 hδ₇ hℓ100 hℓ7 (by linarith)
  have hupow : ∀ θ ∈ Icc θ₁ θ₂, u ^ θ ≤ 1 / 60 := by
    intro θ hθ
    have h1 : u ^ θ ≤ u ^ θ₁ := Real.rpow_le_rpow_of_exponent_ge hu hu1.le hθ.1
    have h2 : u ^ θ₁ = lam 31 / 2 := by
      rw [hθ₁, thLo]; exact rpow_log_div_log hu hu1 (by linarith)
    linarith
  -- Lemma P
  have hSint := t9aS_integrable u v₀ (L + κ') Dmax a a' (PhiEl u⁻¹) θ₁ θ₂ (by positivity) hD0.le
    ha0.le haa
  have hΦ0 : 0 ≤ PhiEl u⁻¹ := by
    unfold PhiEl; have : 0 < u⁻¹ := inv_pos.2 hu
    positivity
  have hPb := HP' u hu huP' y s t 31 (Bp u⁻¹) (PhiEl u⁻¹) (L + κ')
    (t9aS u v₀ (L + κ') Dmax a a' (PhiEl u⁻¹)) (by linarith) hst.le (by linarith) (by linarith)
    le_rfl (by linarith) hBZ hΦ0 hSint
    (fun θ hθ => ⟨t9aS_nonneg (by positivity) hD0.le ha0.le (by linarith) θ, by
      have hw0 : 0 < u ^ θ := Real.rpow_pos_of_pos hu θ
      exact t9a_sigma hL hLD ha hκ'0 hw0 (fun hv => hDs0 _ hw0 hv)
        (hSig (u ^ θ) hw0 (by linarith [hupow θ hθ])) _⟩)
    (by positivity) (hDs0 u hu huv)
  rw [if_neg hsl, add_zero] at hPb
  -- the integral
  have hf := t9a_f_int C₀ η w₀ u v₀ (L + κ') Dmax a a' (PhiEl u⁻¹) θ₁ θ₂ hC₀ hη0.le (by linarith)
    (by positivity) hD0.le ha0.le haa
  have hψ := t9a_psi_int a' u (PhiEl u⁻¹) 0 θ₂ ha'0.le
  have hint := t9a_int (f := fun θ => mfac C₀ η w₀ u θ * t9aS u v₀ (L + κ') Dmax a a' (PhiEl u⁻¹) θ)
    (ψ := fun θ => psiA a' (Wexp (PhiEl u⁻¹) u⁻¹ θ)) (θ₁ := θ₁) (θ₂ := θ₂) (θc := θc)
    (A := (1 + η) * (L + κ')) (Kc := 2 * (C₀ + 2) * max (L + κ') Dmax * a' * θc)
    hθ₁pos.le hθc0 (by positivity) (by positivity)
    (fun θ => psiA_nonneg ha'0.le _) hψ hf (fun θ hθ => by
      have hθpos : 0 < θ := lt_of_lt_of_le hθ₁pos hθ.1
      exact t9a_point hu hu1 hc₁0 hc₁w hc₁v hC₀ hη0.le (by linarith) (by positivity) hD0.le ha0.le
        haa ha'0 hθpos he he4 hθc hθc0 hθc4)
  have hψe : ∫ θ in Icc (0 : ℝ) θ₂, psiA a' (Wexp (PhiEl u⁻¹) u⁻¹ θ) ≤ 0.7 - cA a' + ε' := by
    have := H7 e θ₂ he0' he7 hθ₂
    simpa only [t9a_Wexp_eq] using this
  -- assemble
  have hcomp := (t9a_comp_mono (PhiEl u⁻¹) u⁻¹ (Bp u⁻¹) s t (by linarith) hI).trans
    (hdom (PhiEl u⁻¹) u⁻¹ (Bp u⁻¹) (Icc s t) measurableSet_Icc (by linarith) hBZ)
  have hX : 0 ≤ t - s := by linarith
  have hfin : (1 + η) * (L + κ') * (0.7 - cA a' + ε') + 2 * (C₀ + 2) * max (L + κ') Dmax * a' * θc * θc
      ≤ (L + κ) * (0.7 - cA a') + ε := by
    have hAm := mul_le_mul_of_nonneg_right hA hm
    have hAe := mul_le_mul_of_nonneg_right hA hε'0.le
    have hLe : (L + κ) * ε' = ε / 4 := by rw [hε']; field_simp
    have hKe : 2 * (C₀ + 2) * max (L + κ') Dmax * a' * θc = K * θc := by rw [hK, hM₁]
    have hK2 : K * θc * θc ≤ ε / 16 := by
      have h1 := mul_le_mul_of_nonneg_right hKθ hθc0
      have h2 := mul_le_mul_of_nonneg_left hθc4 (by positivity : (0 : ℝ) ≤ ε / 4)
      linarith
    rw [hKe]
    have e : (1 + η) * (L + κ') * (0.7 - cA a' + ε') =
        (1 + η) * (L + κ') * (0.7 - cA a') + (1 + η) * (L + κ') * ε' := mul_add _ _ _
    rw [e]
    linarith
  have hA0 : 0 ≤ (1 + η) * (L + κ') := by positivity
  have hint2 := hint.trans (add_le_add (mul_le_mul_of_nonneg_left hψe hA0) le_rfl)
  calc comp (PhiEl u⁻¹) u⁻¹ (Bp u⁻¹) I ≤ (t - s) * ∫ θ in Icc θ₁ θ₂,
        mfac C₀ η w₀ u θ * t9aS u v₀ (L + κ') Dmax a a' (PhiEl u⁻¹) θ := hcomp.trans hPb
    _ ≤ (t - s) * (((1 + η) * (L + κ')) * (0.7 - cA a' + ε') +
          2 * (C₀ + 2) * max (L + κ') Dmax * a' * θc * θc) :=
        mul_le_mul_of_nonneg_left hint2 hX
    _ ≤ (t - s) * ((L + κ) * (0.7 - cA a') + ε) := mul_le_mul_of_nonneg_left hfin hX
    _ = ((L + κ) * (0.7 - cA (a * Dmax / L)) + ε) * (t - s) := by rw [mul_comm]

theorem t_9a (hdom : S_dom) (hP : S_P) (h7b : S_7b) : S_9a := t9a_main hdom hP h7b
end CoreTask_9a

/-! ## Section task P (proved separately, verified) -/
section CoreTask_P
open E50 E50.Core

/- # Blueprint of section `S_P` (Lemma P, the potential lemma)

Report: `lit50/LEAN_BP_P_50.md`.  Notation (paper : Lean): `Z = u⁻¹`, `ℓ = |I| = x₂ − x₁`,
`d = d(D′) = x₁ − a_{D′}` (`x₁ - atomPos D`), `T₁(D′)` = `srcRange t₁ t₂ (Icc x₁ x₂) D`,
`D′ ∈ 𝒮` = `∃ t ∈ srcRange …, Φ ≤ phiD D * (t - 1)`, `t(λ) = λ⁻¹` = `tinv`,
`w = u^θ`, the θ-shell of a source = `shell u d` (`d ∈ [2u^θ, 2.02u^θ]`), `c̃(w)` = `mertBr w Z`.

Proof of `S_P` (I.§4, with F1), as split below.  `potP` = (far sources, `d ≥ 7u`) + (near, `d < 7u`).
Far: one source `∫_{T₁} ≤ ℓ t_b/log t_b`, `t_b = tinv d` (`P_srcFar` ← `P_intFar`, `P_lam`); the
shell identity `1/d = 50 log Z ∫_{shell u d} u^{−θ} dθ` (`P_shell`) puts each source on a θ-interval
inside `[θ₁, θ₂]` (`P_shellSub`, `P_farFacts`); after swapping the finite sum and the θ-integral, at
fixed θ the sources live in the window `J_θ = [x₁ − 2.02w, x₁ − 2w] ∈ 𝒲₄(w)` at level `1/w` above the
threshold `(1/w)^{W_θ}` (`P_innerTerm`, `window_facts`), so their sum is `≤ c̃(w) S(θ) w/(50 log Z)`
(`inner_of`); `c̃ ≤ mfac` by `S_PM`.  Near: `∫_{T₁} ≤ (ℓ/u)(1+u)/log(Z/17)` (`P_srcNear` ← `P_intNear`),
they exist only if `λ(t₂) < 17u` and sit in `(x₁ − 7u, x₂ − u) ∈ 𝒲₂₄(u)` (`P_nearFacts`), total
`≤ 16(1+u) D ℓ/log(Z/17) ≤ 17 D ℓ/log Z` (`P_arith`, `u < e^{−60}`).
-/

namespace E50.CoreP

open MeasureTheory

/- ## Auxiliary definitions -/

/-- `t(x) = λ⁻¹(x) = 1/(1 − e^{−x})`: the inverse of `lam` on `(1, ∞)` (`x > 0`). -/
noncomputable def tinv (x : ℝ) : ℝ := 1 / (1 - exp (-x))

/-- The θ-shell of a source at distance `d` from `x₁`: `{θ : d/2.02 ≤ u^θ ≤ d/2}` (for `0 < u < 1`,
`d > 0`), i.e. `d ∈ [2u^θ, 2.02u^θ]` (I.§4 step 2 with `s = 2u^θ`, `K = 100`). -/
noncomputable def shell (u d : ℝ) : Set ℝ := Icc (log (d / 2) / log u) (log (d / 2.02) / log u)

/- ## The intermediate statements -/

/-- **P_lam** (λ and its inverse).  For `x > 0`: `tinv x > 1`, `λ(tinv x) = x`,
`1/x ≤ tinv x ≤ 1/x + 1`, and for `t > 1`: `λ(t) ≤ x ⇔ t ≥ tinv x`, `λ(t) ≥ x ⇔ t ≤ tinv x`. -/
def P_lam : Prop :=
  ∀ x : ℝ, 0 < x →
    1 < tinv x ∧ lam (tinv x) = x ∧ 1 / x ≤ tinv x ∧ tinv x ≤ 1 / x + 1 ∧
      ∀ t : ℝ, 1 < t → (lam t ≤ x ↔ tinv x ≤ t) ∧ (x ≤ lam t ↔ t ≤ tinv x)

/-- **P_lam2** (monotonicity and size of λ).  `λ` is strictly decreasing on `(1, ∞)`;
`0 < λ(t) < 1/(t − 1)` for `t > 1`; `λ(1/u) > u` for `0 < u < 1`. -/
def P_lam2 : Prop :=
  (∀ s t : ℝ, 1 < s → s < t → lam t < lam s) ∧
    (∀ t : ℝ, 1 < t → 0 < lam t ∧ lam t < 1 / (t - 1)) ∧
    ∀ u : ℝ, 0 < u → u < 1 → u < lam u⁻¹

/-- **P_intFar** (one-source integral, far form; calculus).  For `31 ≤ a ≤ b`:
`∫_{[a,b]} dt/((t−1) log t) ≤ (b/log b)(λ(a) − λ(b))`  (`1/((t−1) log t) = (t/log t)·(−λ′(t))`,
`t/log t` increasing on `[e, ∞)`). -/
def P_intFar : Prop :=
  ∀ a b : ℝ, 31 ≤ a → a ≤ b →
    ∫ t in Icc a b, 1 / ((t - 1) * log t) ≤ b / log b * (lam a - lam b)

/-- **P_intNear** (one-source integral, near form; calculus).  For `31 ≤ a ≤ b`:
`∫_{[a,b]} dt/((t−1) log t) ≤ (log(λ(a)/λ(b)) + λ(a) − λ(b))/log a`  (`t ≤ 1 + 1/λ(t)`, `log t ≥ log a`,
antiderivative `−(λ + log λ)`). -/
def P_intNear : Prop :=
  ∀ a b : ℝ, 31 ≤ a → a ≤ b →
    ∫ t in Icc a b, 1 / ((t - 1) * log t) ≤ (log (lam a / lam b) + (lam a - lam b)) / log a

/-- **P_srcFar** (I.§4 step 1).  A source at distance `d = x₁ − a_{D′} > 0`:
`∫_{T₁(D′)} dt/((t−1) log t) ≤ ℓ · t_b/log t_b`, `t_b = tinv d`. -/
def P_srcFar : Prop :=
  ∀ (x₁ x₂ t₁ t₂ : ℝ) (D : Finset ℕ), x₁ ≤ x₂ → 31 ≤ t₁ → 0 < x₁ - atomPos D →
    ∫ t in srcRange t₁ t₂ (Icc x₁ x₂) D, 1 / ((t - 1) * log t) ≤
      (x₂ - x₁) * (tinv (x₁ - atomPos D) / log (tinv (x₁ - atomPos D)))

/-- **P_srcNear** (I.§4 step 4, the integral).  A source with `d < 7u`, `ℓ ≤ 10u`, `t₂ ≤ Z`:
`∫_{T₁(D′)} dt/((t−1) log t) ≤ (ℓ/u)(1 + u)/log(Z/17)`. -/
def P_srcNear : Prop :=
  ∀ (u x₁ x₂ t₁ t₂ : ℝ) (D : Finset ℕ), 0 < u → u < 1 / 100 → x₁ ≤ x₂ → x₂ - x₁ ≤ 10 * u →
    31 ≤ t₁ → t₂ ≤ u⁻¹ → x₁ - atomPos D < 7 * u →
    ∫ t in srcRange t₁ t₂ (Icc x₁ x₂) D, 1 / ((t - 1) * log t) ≤
      (x₂ - x₁) / u * (1 + u) / log (u⁻¹ / 17)

/-- **P_farFacts** (I.§4 steps 1–2, the range of a far source).  A source `D′ ∈ 𝒮` of primes at
distance `d > 0` has `d < λ(t₁)`, `d ≥ λ(t₂) − ℓ`, `φ(D′) ≥ Φ d` and `P⁺(D′) < t_b = tinv d`. -/
def P_farFacts : Prop :=
  ∀ (Φ x₁ x₂ t₁ t₂ : ℝ) (D : Finset ℕ), x₁ ≤ x₂ → 31 ≤ t₁ → 0 ≤ Φ → (∀ p ∈ D, p.Prime) →
    0 < x₁ - atomPos D → (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) →
      x₁ - atomPos D < lam t₁ ∧ lam t₂ - (x₂ - x₁) ≤ x₁ - atomPos D ∧
        Φ * (x₁ - atomPos D) ≤ phiD D ∧ ∀ p ∈ D, (p : ℝ) < tinv (x₁ - atomPos D)

/-- **P_nearFacts** (I.§4 step 4, where near sources sit).  A source with `d < 7u` and nonempty
`T₁(D′)` (`ℓ ≤ 10u`, `t₂ ≤ Z`) forces `λ(t₂) < 17u`, and `a_{D′} ∈ (x₁ − 7u, x₂ − u)`. -/
def P_nearFacts : Prop :=
  ∀ (u x₁ x₂ t₁ t₂ : ℝ) (D : Finset ℕ), 0 < u → u < 1 → x₂ - x₁ ≤ 10 * u → 31 ≤ t₁ →
    t₂ ≤ u⁻¹ → x₁ - atomPos D < 7 * u → (srcRange t₁ t₂ (Icc x₁ x₂) D).Nonempty →
      lam t₂ < 17 * u ∧ atomPos D ∈ Ioo (x₁ - 7 * u) (x₂ - u)

/-- **P_shell** (sliding shells in θ, I.§4 step 2).  `1/d = 50 log Z ∫_{shell u d} u^{−θ} dθ`
(this is `1/d = K ∫_{d/1.01}^{d} ds/s²` after `s = 2u^θ`, `K = 100`). -/
def P_shell : Prop :=
  ∀ u d : ℝ, 0 < u → u < 1 → 0 < d →
    50 * log u⁻¹ * ∫ θ in shell u d, (u ^ θ)⁻¹ = 1 / d

/-- **P_shellSub** (the shell of a far source lies in `[θ₁, θ₂]`).  If `7u ≤ d ≤ λ(t₁)` and
`d ≥ λ(t₂) − ℓ`, then `shell u d ⊆ [thLo u t₁, thHi u t₂ ℓ]` (`d/2 ≤ w_max`, `d/2.02 ≥ w_min`). -/
def P_shellSub : Prop :=
  ∀ u t₁ t₂ ℓ d : ℝ, 0 < u → u < 1 → 7 * u ≤ d → d ≤ lam t₁ → lam t₂ - ℓ ≤ d →
    shell u d ⊆ Icc (thLo u t₁) (thHi u t₂ ℓ)

/-- **P_innerTerm** (I.§4 step 2, one source at fixed θ).  A far source `D′ ∈ 𝒮` of primes whose
shell contains θ (`w = u^θ ≤ 1/60`): `D′ ⊂ 𝒫_{1/w}`, `a_{D′} ∈ J_θ = [x₁ − 2.02w, x₁ − 2w]`,
`φ(D′) ≥ (1/w)^{W_θ}`, `w ≥ 3u`, and `d·t_b/log t_b ≤ (1 + 4w)/log(1/(4w))`. -/
def P_innerTerm : Prop :=
  ∀ (u x₁ x₂ t₁ t₂ Φ θ : ℝ) (D : Finset ℕ), 0 < u → u < 1 / 100 → x₁ ≤ x₂ → 31 ≤ t₁ → 0 ≤ Φ →
    0 < θ → u ^ θ ≤ 1 / 60 → (∀ p ∈ D, p.Prime) →
    (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) → 7 * u ≤ x₁ - atomPos D →
    θ ∈ shell u (x₁ - atomPos D) →
      D ⊆ primesUpTo (u ^ θ)⁻¹ ∧ atomPos D ∈ Icc (x₁ - 2.02 * u ^ θ) (x₁ - 2 * u ^ θ) ∧
        (u ^ θ)⁻¹ ^ Wexp Φ u⁻¹ θ ≤ phiD D ∧ 3 * u ≤ u ^ θ ∧
        (x₁ - atomPos D) * (tinv (x₁ - atomPos D) / log (tinv (x₁ - atomPos D))) ≤
          (1 + 4 * u ^ θ) / log (4 * u ^ θ)⁻¹

/-- **P_inner** (I.§4 step 2, the inner sum at fixed θ; PROVED below from `P_innerTerm`:
`inner_of`).  The far sources whose shell contains θ have
`Σ M(Z)/φ(D′) · d t_b/log t_b ≤ (1+4w)/log(1/(4w)) · M(Z)/M(1/w) · X · w/50` when `σ_w(W_θ) ≤ X`. -/
def P_inner : Prop :=
  ∀ (u y x₁ x₂ t₁ t₂ Φ θ X : ℝ), 0 < u → u < 1 / 100 → y - 5 * u < x₁ → x₁ ≤ x₂ →
    x₂ < y + 5 * u → 31 ≤ t₁ → 0 ≤ Φ → 0 < θ → u ^ θ ≤ 1 / 60 → 0 ≤ X →
    SigmaLe y (u ^ θ) (Wexp Φ u⁻¹ θ) X →
    ∑ D ∈ (primesUpTo u⁻¹).powerset,
      (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          7 * u ≤ x₁ - atomPos D ∧ θ ∈ shell u (x₁ - atomPos D)
        then mertensM u⁻¹ / phiD D *
          ((x₁ - atomPos D) * (tinv (x₁ - atomPos D) / log (tinv (x₁ - atomPos D))))
        else 0) ≤
      (1 + 4 * u ^ θ) / log (4 * u ^ θ)⁻¹ * (mertensM u⁻¹ / mertensM (u ^ θ)⁻¹) *
        (X * (u ^ θ / 50))

/-- **P_arith** (the sliver constant).  `16(1 + u)/log(Z/17) ≤ 17/log Z` for `u < e^{−60}`. -/
def P_arith : Prop :=
  ∀ u : ℝ, 0 < u → u < exp (-60) → 16 * (1 + u) / log (u⁻¹ / 17) ≤ 17 / log u⁻¹

end E50.CoreP

open E50.CoreP

/- ## Proved: helpers, the inner sum, the near part, the far part, the assembly -/

namespace E50.CoreP

open MeasureTheory

theorem mertensM_pos (z : ℝ) : 0 < mertensM z := by
  unfold mertensM
  refine Finset.prod_pos fun p hp => ?_
  have := one_le_of_mem_primesUpTo hp
  have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
  linarith

theorem one_le_phiD_of_mem {z : ℝ} {D : Finset ℕ} (hD : D ∈ (primesUpTo z).powerset) :
    1 ≤ phiD D :=
  one_le_phiD D (fun _ hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))

theorem primes_of_mem {z : ℝ} {D : Finset ℕ} (hD : D ∈ (primesUpTo z).powerset) :
    ∀ p ∈ D, p.Prime :=
  fun _ hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp)

theorem weight_nonneg {z Z : ℝ} {D : Finset ℕ} (hD : D ∈ (primesUpTo z).powerset) :
    0 ≤ mertensM Z / phiD D :=
  div_nonneg (mertensM_nonneg Z) (by linarith [one_le_phiD_of_mem hD])

/-- The window of step 2: `J_θ = [x₁ − 2.02w, x₁ − 2w] ∈ 𝒲₄(w)` about `y` when `w ≥ 3u`. -/
theorem window_facts {u y x₁ w : ℝ} (hu : 0 < u) (hx₁ : y - 5 * u < x₁) (hx₁' : x₁ < y + 5 * u)
    (hw : 3 * u ≤ w) :
    Icc (x₁ - 2.02 * w) (x₁ - 2 * w) ∈ ivls (x₁ - 2.02 * w) (x₁ - 2 * w) ∧
    Icc (x₁ - 2.02 * w) (x₁ - 2 * w) ⊆ Ioo (y - 4 * w) (y + 4 * w) ∧
    w / 100 ≤ x₁ - 2 * w - (x₁ - 2.02 * w) ∧ x₁ - 2 * w - (x₁ - 2.02 * w) ≤ 8 * w := by
  refine ⟨by simp [ivls], Icc_subset_Ioo (by norm_num; linarith) (by linarith),
    by norm_num; linarith, by norm_num; linarith⟩

/-- θ-range facts: on `[θ₁, θ₂]`, `θ > 0` and `3u ≤ u^θ ≤ λ(t₁)/2 < 1/60`. -/
theorem theta_range (hl2 : P_lam2) {u t₁ t₂ ℓ θ : ℝ} (hu : 0 < u) (hu1 : u < 1) (ht₁ : 31 ≤ t₁)
    (hθ : θ ∈ Icc (thLo u t₁) (thHi u t₂ ℓ)) : 0 < θ ∧ 3 * u ≤ u ^ θ ∧ u ^ θ ≤ 1 / 60 := by
  obtain ⟨-, hl, -⟩ := hl2
  have hlt := hl t₁ (by linarith)
  have hlu : log u < 0 := Real.log_neg hu hu1
  have hl0 : 0 < lam t₁ / 2 := by linarith [hlt.1]
  have hl30 : lam t₁ < 1 / 30 := by
    have : 1 / (t₁ - 1) ≤ 1 / 30 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [hlt.2]
  have hlo : 0 < thLo u t₁ := by
    unfold thLo
    exact div_pos_of_neg_of_neg (Real.log_neg hl0 (by linarith)) hlu
  refine ⟨lt_of_lt_of_le hlo hθ.1, ?_, ?_⟩
  · have hm : 0 < max (3 * u) ((lam t₂ - ℓ) / 2.02) :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have e := rpow_log_div_log hu hu1 hm
    rw [← thHi] at e
    calc 3 * u ≤ max (3 * u) ((lam t₂ - ℓ) / 2.02) := le_max_left _ _
      _ = u ^ thHi u t₂ ℓ := e.symm
      _ ≤ u ^ θ := Real.rpow_le_rpow_of_exponent_ge hu hu1.le hθ.2
  · have e := rpow_log_div_log hu hu1 hl0
    rw [← thLo] at e
    calc u ^ θ ≤ u ^ thLo u t₁ := Real.rpow_le_rpow_of_exponent_ge hu hu1.le hθ.1
      _ = lam t₁ / 2 := e
      _ ≤ 1 / 60 := by linarith

/-- **The inner sum at fixed θ** (`P_inner`) from the one-source facts. -/
theorem inner_of (hit : P_innerTerm) : P_inner := by
  intro u y x₁ x₂ t₁ t₂ Φ θ X hu hu1 hx₁ hx₁₂ hx₂ ht₁ hΦ hθ hw60 hX hSig
  have hw0 : 0 < u ^ θ := Real.rpow_pos_of_pos hu θ
  have h4w : 0 < log (4 * u ^ θ)⁻¹ := by
    apply Real.log_pos
    rw [one_lt_inv₀ (by positivity)]
    linarith
  have hc : 0 ≤ (1 + 4 * u ^ θ) / log (4 * u ^ θ)⁻¹ := by positivity
  have hMr : 0 ≤ mertensM u⁻¹ / mertensM (u ^ θ)⁻¹ :=
    div_nonneg (mertensM_nonneg _) (mertensM_nonneg _)
  have step1 : ∑ D ∈ (primesUpTo u⁻¹).powerset,
      (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          7 * u ≤ x₁ - atomPos D ∧ θ ∈ shell u (x₁ - atomPos D)
        then mertensM u⁻¹ / phiD D *
          ((x₁ - atomPos D) * (tinv (x₁ - atomPos D) / log (tinv (x₁ - atomPos D))))
        else 0) ≤
      (1 + 4 * u ^ θ) / log (4 * u ^ θ)⁻¹ * ∑ D ∈ (primesUpTo u⁻¹).powerset,
      (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          7 * u ≤ x₁ - atomPos D ∧ θ ∈ shell u (x₁ - atomPos D)
        then mertensM u⁻¹ / phiD D else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD => ?_
    by_cases h : (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          7 * u ≤ x₁ - atomPos D ∧ θ ∈ shell u (x₁ - atomPos D)
    · rw [if_pos h, if_pos h]
      have he := (hit u x₁ x₂ t₁ t₂ Φ θ D hu hu1 hx₁₂ ht₁ hΦ hθ hw60 (primes_of_mem hD) h.1
        h.2.1 h.2.2).2.2.2.2
      calc _ ≤ mertensM u⁻¹ / phiD D * ((1 + 4 * u ^ θ) / log (4 * u ^ θ)⁻¹) :=
            mul_le_mul_of_nonneg_left he (weight_nonneg hD)
        _ = _ := mul_comm _ _
    · rw [if_neg h, if_neg h, mul_zero]
  refine step1.trans ?_
  by_cases hex : ∃ D ∈ (primesUpTo u⁻¹).powerset,
      (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          7 * u ≤ x₁ - atomPos D ∧ θ ∈ shell u (x₁ - atomPos D)
  · obtain ⟨D₁, hD₁, hc₁⟩ := hex
    have h3u : 3 * u ≤ u ^ θ := (hit u x₁ x₂ t₁ t₂ Φ θ D₁ hu hu1 hx₁₂ ht₁ hΦ hθ hw60
      (primes_of_mem hD₁) hc₁.1 hc₁.2.1 hc₁.2.2).2.2.2.1
    obtain ⟨hJ1, hJ2, hJ3, hJ4⟩ := window_facts (y := y) hu hx₁ (by linarith) h3u
    have hS := hSig _ _ _ hJ1 hJ2 hJ3 hJ4
    have hlen : x₁ - 2 * u ^ θ - (x₁ - 2.02 * u ^ θ) = u ^ θ / 50 := by ring
    rw [hlen] at hS
    have hMw := mertensM_pos (u ^ θ)⁻¹
    have step3 : ∑ D ∈ (primesUpTo u⁻¹).powerset,
        (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          7 * u ≤ x₁ - atomPos D ∧ θ ∈ shell u (x₁ - atomPos D)
        then mertensM u⁻¹ / phiD D else 0) ≤
        mertensM u⁻¹ / mertensM (u ^ θ)⁻¹ * nuTh (u ^ θ)⁻¹ ((u ^ θ)⁻¹ ^ Wexp Φ u⁻¹ θ)
          (Icc (x₁ - 2.02 * u ^ θ) (x₁ - 2 * u ^ θ)) := by
      rw [← Finset.sum_filter]
      calc ∑ D ∈ (primesUpTo u⁻¹).powerset with
            ((∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
              7 * u ≤ x₁ - atomPos D ∧ θ ∈ shell u (x₁ - atomPos D)), mertensM u⁻¹ / phiD D
          ≤ ∑ D ∈ (primesUpTo (u ^ θ)⁻¹).powerset with
            (atomPos D ∈ Icc (x₁ - 2.02 * u ^ θ) (x₁ - 2 * u ^ θ) ∧
              (u ^ θ)⁻¹ ^ Wexp Φ u⁻¹ θ ≤ phiD D), mertensM u⁻¹ / phiD D := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro D hD
              rw [Finset.mem_filter] at hD ⊢
              obtain ⟨h1, h2, h3, -, -⟩ := hit u x₁ x₂ t₁ t₂ Φ θ D hu hu1 hx₁₂ ht₁ hΦ hθ hw60
                (primes_of_mem hD.1) hD.2.1 hD.2.2.1 hD.2.2.2
              exact ⟨Finset.mem_powerset.mpr h1, h2, h3⟩
            · intro D hD _
              exact weight_nonneg (Finset.mem_filter.mp hD).1
        _ = ∑ D ∈ (primesUpTo (u ^ θ)⁻¹).powerset, mertensM u⁻¹ / mertensM (u ^ θ)⁻¹ *
            (if atomPos D ∈ Icc (x₁ - 2.02 * u ^ θ) (x₁ - 2 * u ^ θ) ∧
              (u ^ θ)⁻¹ ^ Wexp Φ u⁻¹ θ ≤ phiD D then mertensM (u ^ θ)⁻¹ / phiD D else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun D _ => ?_
            split_ifs
            · exact (div_mul_div_cancel₀ hMw.ne').symm
            · rw [mul_zero]
        _ = _ := by
            rw [← Finset.mul_sum]
            unfold nuTh
            congr 1
            refine Finset.sum_congr rfl fun D _ => ?_
            split_ifs <;> simp_all
    calc (1 + 4 * u ^ θ) / log (4 * u ^ θ)⁻¹ * ∑ D ∈ (primesUpTo u⁻¹).powerset,
        (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          7 * u ≤ x₁ - atomPos D ∧ θ ∈ shell u (x₁ - atomPos D)
        then mertensM u⁻¹ / phiD D else 0)
        ≤ (1 + 4 * u ^ θ) / log (4 * u ^ θ)⁻¹ * (mertensM u⁻¹ / mertensM (u ^ θ)⁻¹ *
          nuTh (u ^ θ)⁻¹ ((u ^ θ)⁻¹ ^ Wexp Φ u⁻¹ θ) (Icc (x₁ - 2.02 * u ^ θ) (x₁ - 2 * u ^ θ))) :=
          mul_le_mul_of_nonneg_left step3 hc
      _ ≤ (1 + 4 * u ^ θ) / log (4 * u ^ θ)⁻¹ * (mertensM u⁻¹ / mertensM (u ^ θ)⁻¹ *
          (X * (u ^ θ / 50))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hMr) hc
      _ = _ := by ring
  · rw [Finset.sum_eq_zero (fun D hD => if_neg (fun h => hex ⟨D, hD, h⟩)), mul_zero]
    have : 0 ≤ X * (u ^ θ / 50) := by positivity
    exact mul_nonneg (mul_nonneg hc hMr) this

/-- **The near sources** (I.§4 step 4) from `P_srcNear` and `P_nearFacts`. -/
theorem near_bound (hsN : P_srcNear) (hnf : P_nearFacts)
    {u y x₁ x₂ t₁ t₂ Φ D₀ : ℝ} (hu : 0 < u) (hu1 : u < 1 / 100)
    (hx₁ : y - 5 * u < x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ < y + 5 * u) (hℓ : x₂ - x₁ ≤ 10 * u)
    (ht₁ : 31 ≤ t₁) (ht₂ : t₂ ≤ u⁻¹) (hD0 : 0 ≤ D₀) (hDs : DsharpLe y u D₀) :
    ∑ D ∈ (primesUpTo u⁻¹).powerset,
      (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          ¬ 7 * u ≤ x₁ - atomPos D
        then mertensM u⁻¹ / phiD D * ∫ t in srcRange t₁ t₂ (Icc x₁ x₂) D, 1 / ((t - 1) * log t)
        else 0) ≤
      if lam t₂ < 17 * u then 16 * (1 + u) / log (u⁻¹ / 17) * D₀ * (x₂ - x₁) else 0 := by
  have hu1' : u < 1 := by linarith
  have h17 : (17 : ℝ) < u⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hu]; linarith
  have hlog : 0 < log (u⁻¹ / 17) := Real.log_pos (by rw [one_lt_div (by norm_num)]; exact h17)
  have hℓ0 : 0 ≤ x₂ - x₁ := by linarith
  by_cases hs : lam t₂ < 17 * u
  · rw [if_pos hs]
    have hκ : 0 ≤ (x₂ - x₁) / u * (1 + u) / log (u⁻¹ / 17) := by positivity
    have step1 : ∑ D ∈ (primesUpTo u⁻¹).powerset,
        (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          ¬ 7 * u ≤ x₁ - atomPos D
        then mertensM u⁻¹ / phiD D * ∫ t in srcRange t₁ t₂ (Icc x₁ x₂) D, 1 / ((t - 1) * log t)
        else 0) ≤
        ∑ D ∈ (primesUpTo u⁻¹).powerset, (x₂ - x₁) / u * (1 + u) / log (u⁻¹ / 17) *
          (if atomPos D ∈ Ioo (x₁ - 7 * u) (x₂ - u) then mertensM u⁻¹ / phiD D else 0) := by
      refine Finset.sum_le_sum fun D hD => ?_
      by_cases h : (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          ¬ 7 * u ≤ x₁ - atomPos D
      · rw [if_pos h]
        obtain ⟨⟨t, ht, -⟩, hd⟩ := h
        have hd' : x₁ - atomPos D < 7 * u := not_le.mp hd
        obtain ⟨-, hJ⟩ := hnf u x₁ x₂ t₁ t₂ D hu hu1' hℓ ht₁ ht₂ hd' ⟨t, ht⟩
        rw [if_pos hJ]
        have hI := hsN u x₁ x₂ t₁ t₂ D hu hu1 hx₁₂ hℓ ht₁ ht₂ hd'
        calc _ ≤ mertensM u⁻¹ / phiD D * ((x₂ - x₁) / u * (1 + u) / log (u⁻¹ / 17)) :=
              mul_le_mul_of_nonneg_left hI (weight_nonneg hD)
          _ = _ := mul_comm _ _
      · rw [if_neg h]
        split_ifs
        · exact mul_nonneg hκ (weight_nonneg hD)
        · rw [mul_zero]
    have hnu := hDs (x₁ - 7 * u) (x₂ - u) (Ioo (x₁ - 7 * u) (x₂ - u)) (by simp [ivls])
      (Ioo_subset_Ioo (by linarith) (by linarith)) (by linarith) (by linarith)
    rw [← Finset.mul_sum] at step1
    have e1 : ∑ D ∈ (primesUpTo u⁻¹).powerset,
        (if atomPos D ∈ Ioo (x₁ - 7 * u) (x₂ - u) then mertensM u⁻¹ / phiD D else 0) =
        nu u⁻¹ (Ioo (x₁ - 7 * u) (x₂ - u)) := by
      unfold nu
      refine Finset.sum_congr rfl fun D _ => ?_
      split_ifs <;> simp_all
    rw [e1] at step1
    have hfin : (x₂ - x₁) / u * (1 + u) / log (u⁻¹ / 17) * (D₀ * (x₂ - u - (x₁ - 7 * u))) ≤
        16 * (1 + u) / log (u⁻¹ / 17) * D₀ * (x₂ - x₁) := by
      have e2 : (x₂ - x₁) / u * (1 + u) / log (u⁻¹ / 17) * (D₀ * (x₂ - u - (x₁ - 7 * u))) =
          ((x₂ - x₁) * (1 + u) / log (u⁻¹ / 17) * D₀) * ((x₂ - x₁ + 6 * u) / u) := by
        field_simp; ring
      have e3 : 16 * (1 + u) / log (u⁻¹ / 17) * D₀ * (x₂ - x₁) =
          ((x₂ - x₁) * (1 + u) / log (u⁻¹ / 17) * D₀) * 16 := by ring
      rw [e2, e3]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hu]; linarith
    calc _ ≤ _ := step1
      _ ≤ (x₂ - x₁) / u * (1 + u) / log (u⁻¹ / 17) * (D₀ * (x₂ - u - (x₁ - 7 * u))) :=
          mul_le_mul_of_nonneg_left hnu hκ
      _ ≤ _ := hfin
  · rw [if_neg hs]
    refine le_of_eq (Finset.sum_eq_zero fun D _ => if_neg ?_)
    rintro ⟨⟨t, ht, -⟩, hd⟩
    exact hs (hnf u x₁ x₂ t₁ t₂ D hu hu1' hℓ ht₁ ht₂ (not_le.mp hd) ⟨t, ht⟩).1

/-- **The far sources** (I.§4 steps 1–3, without the Mertens factor) from the one-source bound,
the shell identity, the shell range and the inner sum.  `m` is any majorant of `c̃(u^θ)`. -/
theorem far_bound (hsF : P_srcFar) (hff : P_farFacts) (hsh : P_shell) (hss : P_shellSub)
    (hin : P_inner) (hl2 : P_lam2)
    {u y x₁ x₂ t₁ t₂ Φ : ℝ} {S m : ℝ → ℝ} (hu : 0 < u) (hu1 : u < 1 / 100)
    (hx₁ : y - 5 * u < x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ < y + 5 * u) (ht₁ : 31 ≤ t₁) (hΦ : 0 ≤ Φ)
    (hS : ∀ θ ∈ Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)),
      0 ≤ S θ ∧ SigmaLe y (u ^ θ) (Wexp Φ u⁻¹ θ) (S θ))
    (hm : ∀ θ ∈ Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)), mertBr (u ^ θ) u⁻¹ ≤ m θ)
    (hmS : IntegrableOn (fun θ => m θ * S θ) (Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)))) :
    ∑ D ∈ (primesUpTo u⁻¹).powerset,
      (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧ 7 * u ≤ x₁ - atomPos D
        then mertensM u⁻¹ / phiD D * ∫ t in srcRange t₁ t₂ (Icc x₁ x₂) D, 1 / ((t - 1) * log t)
        else 0) ≤
      (x₂ - x₁) * ∫ θ in Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)), m θ * S θ := by
  have hu1' : u < 1 := by linarith
  have hlu : log u < 0 := Real.log_neg hu hu1'
  have hL : 0 < log u⁻¹ := by rw [Real.log_inv]; linarith
  have hℓ : 0 ≤ x₂ - x₁ := by linarith
  have hcont : Continuous fun θ : ℝ => (u ^ θ)⁻¹ :=
    (continuous_const.rpow continuous_id fun _ => Or.inl hu.ne').inv₀
      fun θ => (Real.rpow_pos_of_pos hu θ).ne'
  -- the θ-integrand of the source `D`
  let K : Finset ℕ → ℝ := fun D => mertensM u⁻¹ / phiD D *
    ((x₁ - atomPos D) * (tinv (x₁ - atomPos D) / log (tinv (x₁ - atomPos D)))) *
    ((x₂ - x₁) * (50 * log u⁻¹))
  let F : Finset ℕ → ℝ → ℝ := fun D θ =>
    if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧ 7 * u ≤ x₁ - atomPos D then
      (shell u (x₁ - atomPos D)).indicator (fun θ => K D * (u ^ θ)⁻¹) θ else 0
  have hFint : ∀ D ∈ (primesUpTo u⁻¹).powerset,
      IntegrableOn (F D) (Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁))) := by
    intro D _
    by_cases hf : (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
        7 * u ≤ x₁ - atomPos D
    · have e : F D = (shell u (x₁ - atomPos D)).indicator (fun θ => K D * (u ^ θ)⁻¹) := by
        funext θ; simp only [F, if_pos hf]
      rw [e]
      exact ((continuous_const.mul hcont).continuousOn.integrableOn_Icc).indicator
        measurableSet_Icc
    · have e : F D = fun _ => 0 := by funext θ; simp only [F, if_neg hf]
      rw [e]; exact integrableOn_zero
  -- step A: each far source is the θ-integral of its shell term
  have stepA : ∀ D ∈ (primesUpTo u⁻¹).powerset,
      (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧ 7 * u ≤ x₁ - atomPos D
        then mertensM u⁻¹ / phiD D * ∫ t in srcRange t₁ t₂ (Icc x₁ x₂) D, 1 / ((t - 1) * log t)
        else 0) ≤ ∫ θ in Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)), F D θ := by
    intro D hD
    by_cases hf : (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
        7 * u ≤ x₁ - atomPos D
    · rw [if_pos hf]
      have hd : 0 < x₁ - atomPos D := by linarith [hf.2]
      obtain ⟨hdl, hdl2, -, -⟩ := hff Φ x₁ x₂ t₁ t₂ D hx₁₂ ht₁ hΦ (primes_of_mem hD) hd hf.1
      have hsub := hss u t₁ t₂ (x₂ - x₁) (x₁ - atomPos D) hu hu1' hf.2 hdl.le hdl2
      have e : (fun θ => F D θ) =
          (shell u (x₁ - atomPos D)).indicator (fun θ => K D * (u ^ θ)⁻¹) := by
        funext θ; simp only [F, if_pos hf]
      rw [e, setIntegral_indicator (by unfold shell; exact measurableSet_Icc),
        Set.inter_eq_right.mpr hsub,
        integral_const_mul]
      have hshell := hsh u (x₁ - atomPos D) hu hu1' hd
      have hone := hsF x₁ x₂ t₁ t₂ D hx₁₂ ht₁ hd
      have hI : ∫ θ in shell u (x₁ - atomPos D), (u ^ θ)⁻¹ =
          1 / (x₁ - atomPos D) / (50 * log u⁻¹) := by
        rw [eq_div_iff (by positivity), ← hshell]; ring
      calc mertensM u⁻¹ / phiD D * ∫ t in srcRange t₁ t₂ (Icc x₁ x₂) D, 1 / ((t - 1) * log t)
          ≤ mertensM u⁻¹ / phiD D *
              ((x₂ - x₁) * (tinv (x₁ - atomPos D) / log (tinv (x₁ - atomPos D)))) :=
            mul_le_mul_of_nonneg_left hone (weight_nonneg hD)
        _ = K D * ∫ θ in shell u (x₁ - atomPos D), (u ^ θ)⁻¹ := by
            have hL' : log (1 / u) ≠ 0 := by rw [one_div]; exact hL.ne'
            rw [hI]; simp only [K]; field_simp
    · rw [if_neg hf]
      have e : (fun θ => F D θ) = fun _ => 0 := by funext θ; simp only [F, if_neg hf]
      rw [e, integral_zero]
  -- step B: the pointwise bound of the swapped integrand by the inner sum
  have stepB : ∀ θ ∈ Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)),
      ∑ D ∈ (primesUpTo u⁻¹).powerset, F D θ ≤ (x₂ - x₁) * (m θ * S θ) := by
    intro θ hθ
    obtain ⟨hθ0, -, hw60⟩ := theta_range hl2 hu hu1' ht₁ hθ
    obtain ⟨hS0, hSig⟩ := hS θ hθ
    have hw0 : 0 < u ^ θ := Real.rpow_pos_of_pos hu θ
    have hinner := hin u y x₁ x₂ t₁ t₂ Φ θ (S θ) hu hu1 hx₁ hx₁₂ hx₂ ht₁ hΦ hθ0 hw60 hS0 hSig
    have e : ∑ D ∈ (primesUpTo u⁻¹).powerset, F D θ =
        (∑ D ∈ (primesUpTo u⁻¹).powerset,
          (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
            7 * u ≤ x₁ - atomPos D ∧ θ ∈ shell u (x₁ - atomPos D)
          then mertensM u⁻¹ / phiD D *
            ((x₁ - atomPos D) * (tinv (x₁ - atomPos D) / log (tinv (x₁ - atomPos D))))
          else 0)) * ((x₂ - x₁) * (50 * log u⁻¹) * (u ^ θ)⁻¹) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun D _ => ?_
      simp only [F, K, Set.indicator]
      by_cases h1 : (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
          7 * u ≤ x₁ - atomPos D
      · by_cases h2 : θ ∈ shell u (x₁ - atomPos D)
        · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h1.2, h2⟩]; ring
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2.2), zero_mul]
      · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩), zero_mul]
    rw [e]
    have hpos : 0 ≤ (x₂ - x₁) * (50 * log u⁻¹) * (u ^ θ)⁻¹ := by positivity
    have hMw := mertensM_pos (u ^ θ)⁻¹
    have hlw : 0 < log (u ^ θ)⁻¹ := Real.log_pos ((one_lt_inv₀ hw0).mpr (by linarith))
    have h4w : 0 < log (4 * u ^ θ)⁻¹ := Real.log_pos ((one_lt_inv₀ (by positivity)).mpr
      (by linarith))
    calc _ ≤ ((1 + 4 * u ^ θ) / log (4 * u ^ θ)⁻¹ * (mertensM u⁻¹ / mertensM (u ^ θ)⁻¹) *
          (S θ * (u ^ θ / 50))) * ((x₂ - x₁) * (50 * log u⁻¹) * (u ^ θ)⁻¹) :=
          mul_le_mul_of_nonneg_right hinner hpos
      _ = (x₂ - x₁) * (mertBr (u ^ θ) u⁻¹ * S θ) := by
          unfold mertBr
          have hlw' : log (1 / u ^ θ) ≠ 0 := by rw [one_div]; exact hlw.ne'
          field_simp
      _ ≤ (x₂ - x₁) * (m θ * S θ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm θ hθ) hS0) hℓ
  calc _ ≤ ∑ D ∈ (primesUpTo u⁻¹).powerset,
        ∫ θ in Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)), F D θ := Finset.sum_le_sum stepA
    _ = ∫ θ in Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)), ∑ D ∈ (primesUpTo u⁻¹).powerset, F D θ :=
        (integral_finsetSum _ hFint).symm
    _ ≤ ∫ θ in Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)), (x₂ - x₁) * (m θ * S θ) :=
        setIntegral_mono_on (integrable_finsetSum _ hFint) (hmS.const_mul _) measurableSet_Icc
          stepB
    _ = _ := integral_const_mul _ _

theorem mfac_measurable' (C₀ η w u : ℝ) : Measurable (fun θ => mfac C₀ η w u θ) := by
  unfold mfac
  exact Measurable.ite (measurableSet_le (measurable_const.pow measurable_id) measurable_const)
    measurable_const measurable_const

theorem exp_neg60_lt : exp (-60 : ℝ) < 1 / 100 := by
  have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 60)
  rw [Real.exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
  norm_num at h ⊢
  linarith

/-- **Assembly of `S_P` from the mid-level statements** (the potential splits into far and near
sources; far: `far_bound` with `m = mfac` via `S_PM`; near: `near_bound`, then `P_arith`). -/
theorem t_P_of_mid (hPM : S_PM) (hl2 : P_lam2) (hsF : P_srcFar) (hsN : P_srcNear)
    (hff : P_farFacts) (hnf : P_nearFacts) (hsh : P_shell) (hss : P_shellSub)
    (hit : P_innerTerm) (har : P_arith) : S_P := by
  intro hPB
  obtain ⟨C₀, hC₀, HM⟩ := hPM hPB
  refine ⟨C₀, hC₀, fun η hη => ?_⟩
  obtain ⟨w₀, hw₀, HMη⟩ := HM η hη
  refine ⟨w₀, hw₀, exp (-60), exp_pos _, ?_⟩
  intro u hu huP y x₁ x₂ t₁ t₂ Φ D₀ S hx₁ hx₁₂ hx₂ hℓ ht₁ _ht₁₂ ht₂ hΦ hSint hS hD0 hDs
  have hu1 : u < 1 / 100 := lt_trans huP exp_neg60_lt
  -- the Mertens factor `c̃ ≤ mfac` on `[θ₁, θ₂]` (S_PM)
  have hm : ∀ θ ∈ Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁)),
      mertBr (u ^ θ) u⁻¹ ≤ mfac C₀ η w₀ u θ := by
    intro θ hθ
    obtain ⟨-, h3u, hw60⟩ := theta_range hl2 hu (by linarith) ht₁ hθ
    have hw0 : 0 < u ^ θ := Real.rpow_pos_of_pos hu θ
    have h3 : 3 / u ^ θ ≤ u⁻¹ := by
      rw [div_le_iff₀ hw0, inv_mul_eq_div, le_div_iff₀ hu]; linarith
    obtain ⟨hC, hη'⟩ := HMη (u ^ θ) u⁻¹ hw0 hw60 h3
    unfold mfac
    split_ifs with h
    · exact hη' h
    · exact hC
  have hmS : IntegrableOn (fun θ => mfac C₀ η w₀ u θ * S θ)
      (Icc (thLo u t₁) (thHi u t₂ (x₂ - x₁))) := by
    refine Integrable.bdd_mul (c := max |C₀| |1 + η|) hSint
      (mfac_measurable' C₀ η w₀ u).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs]
    unfold mfac
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hfar := far_bound hsF hff hsh hss (inner_of hit) hl2 hu hu1 hx₁ hx₁₂ hx₂ ht₁ hΦ hS hm hmS
  have hnear := near_bound (Φ := Φ) hsN hnf hu hu1 hx₁ hx₁₂ hx₂ hℓ ht₁ ht₂ hD0 hDs
  have hsplit : potP Φ u⁻¹ t₁ t₂ (Icc x₁ x₂) =
      (∑ D ∈ (primesUpTo u⁻¹).powerset,
        (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧ 7 * u ≤ x₁ - atomPos D
          then mertensM u⁻¹ / phiD D * ∫ t in srcRange t₁ t₂ (Icc x₁ x₂) D, 1 / ((t - 1) * log t)
          else 0)) +
      ∑ D ∈ (primesUpTo u⁻¹).powerset,
        (if (∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1)) ∧
            ¬ 7 * u ≤ x₁ - atomPos D
          then mertensM u⁻¹ / phiD D * ∫ t in srcRange t₁ t₂ (Icc x₁ x₂) D, 1 / ((t - 1) * log t)
          else 0) := by
    unfold potP
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases h1 : ∃ t ∈ srcRange t₁ t₂ (Icc x₁ x₂) D, Φ ≤ phiD D * (t - 1) <;>
      by_cases h2 : 7 * u ≤ x₁ - atomPos D <;> simp [h1, h2]
  have hsl : (if lam t₂ < 17 * u then 16 * (1 + u) / log (u⁻¹ / 17) * D₀ * (x₂ - x₁) else 0) ≤
      (if lam t₂ < 17 * u then 17 * D₀ * (x₂ - x₁) / log u⁻¹ else 0) := by
    split_ifs
    · have h := har u hu huP
      have h0 : 0 ≤ D₀ * (x₂ - x₁) := mul_nonneg hD0 (by linarith)
      calc 16 * (1 + u) / log (u⁻¹ / 17) * D₀ * (x₂ - x₁) =
            16 * (1 + u) / log (u⁻¹ / 17) * (D₀ * (x₂ - x₁)) := by ring
        _ ≤ 17 / log u⁻¹ * (D₀ * (x₂ - x₁)) := mul_le_mul_of_nonneg_right h h0
        _ = 17 * D₀ * (x₂ - x₁) / log u⁻¹ := by ring
    · exact le_rfl
  rw [hsplit]
  linarith

end E50.CoreP

/- ## Proved: the mid-level statements from the open leaves -/

namespace E50.CoreP

open MeasureTheory

theorem lam_anti (hl2 : P_lam2) {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) : lam t ≤ lam s := by
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  · exact (hl2.1 s t hs h).le

theorem f_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ 1 / ((t - 1) * log t) := by
  have := Real.log_pos ht
  have : 0 < t - 1 := by linarith
  positivity

theorem integrableOn_f {a b : ℝ} (ha : 31 ≤ a) :
    IntegrableOn (fun t => 1 / ((t - 1) * log t)) (Icc a b) := by
  refine ContinuousOn.integrableOn_Icc ?_
  refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).mul
    (Real.continuousOn_log.mono ?_)) ?_
  · intro t ht
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ne_of_gt (by linarith [ht.1])
  · intro t ht
    have h1 : 1 < t := by linarith [ht.1]
    have := Real.log_pos h1
    have : 0 < t - 1 := by linarith
    positivity

/-- Monotonicity of the one-source integral in the set (`T₁(D′) ⊂ [a, b] ⊂ [31, ∞)`). -/
theorem setIntegral_le_Icc {A : Set ℝ} {a b : ℝ} (ha : 31 ≤ a) (hA : A ⊆ Icc a b) :
    ∫ t in A, 1 / ((t - 1) * log t) ≤ ∫ t in Icc a b, 1 / ((t - 1) * log t) :=
  setIntegral_mono_set (integrableOn_f ha)
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun t ht => f_nonneg (by linarith [ht.1])))
    (Filter.Eventually.of_forall hA)

/-- `P_farFacts` from `P_lam`, `P_lam2`. -/
theorem farFacts_of (hl : P_lam) (hl2 : P_lam2) : P_farFacts := by
  intro Φ x₁ x₂ t₁ t₂ D _hx₁₂ ht₁ hΦ hpr hd hS
  obtain ⟨t, ht, hΦt⟩ := hS
  simp only [srcRange, mem_ofPred_eq] at ht
  obtain ⟨ht1, ht2, hpt, hmem⟩ := ht
  have ht1' : 1 < t := by linarith
  obtain ⟨-, -, -, htb, hiff⟩ := hl (x₁ - atomPos D) hd
  have hlt : x₁ - atomPos D ≤ lam t := by linarith [hmem.1]
  have htle : t ≤ tinv (x₁ - atomPos D) := ((hiff t ht1').2).1 hlt
  refine ⟨lt_of_le_of_lt hlt (hl2.1 t₁ t (by linarith) ht1), ?_, ?_, fun p hp =>
    lt_of_lt_of_le (hpt p hp) htle⟩
  · have := lam_anti hl2 ht1' ht2
    linarith [hmem.2]
  · have hφ : 1 ≤ phiD D := one_le_phiD D hpr
    have h1 : t - 1 ≤ 1 / (x₁ - atomPos D) := by linarith
    have h2 : phiD D * (t - 1) ≤ phiD D * (1 / (x₁ - atomPos D)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : Φ ≤ phiD D / (x₁ - atomPos D) := by rw [div_eq_mul_one_div]; linarith
    rwa [le_div_iff₀ hd] at h3

/-- `P_nearFacts` from `P_lam2`. -/
theorem nearFacts_of (hl2 : P_lam2) : P_nearFacts := by
  intro u x₁ x₂ t₁ t₂ D hu hu1 hℓ ht₁ ht₂ hd hne
  obtain ⟨t, ht⟩ := hne
  simp only [srcRange, mem_ofPred_eq] at ht
  obtain ⟨ht1, ht2, -, hmem⟩ := ht
  have ht1' : 1 < t := by linarith
  have hlt2 := lam_anti hl2 ht1' ht2
  have hlZ := lam_anti hl2 (by linarith) ht₂
  have hZu := hl2.2.2 u hu hu1
  refine ⟨by linarith [hmem.2], by linarith, by linarith [hmem.2]⟩

/-- `P_srcFar` from `P_lam`, `P_intFar`. -/
theorem srcFar_of (hl : P_lam) (hif : P_intFar) : P_srcFar := by
  intro x₁ x₂ t₁ t₂ D hx₁₂ ht₁ hd
  have hdl : 0 < x₁ - atomPos D + (x₂ - x₁) := by linarith
  obtain ⟨htb1, htbl, -, -, hiff⟩ := hl (x₁ - atomPos D) hd
  obtain ⟨-, -, -, -, hiff2⟩ := hl (x₁ - atomPos D + (x₂ - x₁)) hdl
  have ha31 : 31 ≤ max t₁ (tinv (x₁ - atomPos D + (x₂ - x₁))) := le_trans ht₁ (le_max_left _ _)
  have hsub : srcRange t₁ t₂ (Icc x₁ x₂) D ⊆
      Icc (max t₁ (tinv (x₁ - atomPos D + (x₂ - x₁)))) (tinv (x₁ - atomPos D)) := by
    intro t ht
    simp only [srcRange, mem_ofPred_eq] at ht
    obtain ⟨ht1, -, -, hmem⟩ := ht
    have ht1' : 1 < t := by linarith
    exact ⟨max_le ht1.le ((hiff2 t ht1').1.1 (by linarith [hmem.2])),
      (hiff t ht1').2.1 (by linarith [hmem.1])⟩
  have hlogb : 0 < log (tinv (x₁ - atomPos D)) := Real.log_pos htb1
  have hq : 0 ≤ tinv (x₁ - atomPos D) / log (tinv (x₁ - atomPos D)) :=
    div_nonneg (by linarith) hlogb.le
  refine (setIntegral_le_Icc ha31 hsub).trans ?_
  by_cases hab : max t₁ (tinv (x₁ - atomPos D + (x₂ - x₁))) ≤ tinv (x₁ - atomPos D)
  · refine (hif _ _ ha31 hab).trans ?_
    have hla : lam (max t₁ (tinv (x₁ - atomPos D + (x₂ - x₁)))) ≤ x₁ - atomPos D + (x₂ - x₁) :=
      (hiff2 _ (by linarith)).1.2 (le_max_right _ _)
    rw [htbl, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hq
  · rw [Icc_eq_empty hab, setIntegral_empty]
    exact mul_nonneg (by linarith) hq

/-- `P_srcNear` from `P_lam`, `P_lam2`, `P_intNear`. -/
theorem srcNear_of (hl : P_lam) (hl2 : P_lam2) (hin : P_intNear) : P_srcNear := by
  intro u x₁ x₂ t₁ t₂ D hu hu1 hx₁₂ hℓ ht₁ ht₂ hd
  have hu1' : u < 1 := by linarith
  have h17 : (17 : ℝ) < u⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hu]; linarith
  have hlog : 0 < log (u⁻¹ / 17) := Real.log_pos (by rw [one_lt_div (by norm_num)]; exact h17)
  have hℓ0 : 0 ≤ x₂ - x₁ := by linarith
  have hR : 0 ≤ (x₂ - x₁) / u * (1 + u) / log (u⁻¹ / 17) := by positivity
  by_cases hdl : x₁ - atomPos D + (x₂ - x₁) ≤ 0
  · have e : srcRange t₁ t₂ (Icc x₁ x₂) D = ∅ := by
      ext t
      simp only [srcRange, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨ht1, -, -, hmem⟩
      have := (hl2.2.1 t (by linarith)).1
      linarith [hmem.2]
    rw [e, setIntegral_empty]
    exact hR
  · push Not at hdl
    have hmm : 0 < max (x₁ - atomPos D) u := lt_of_lt_of_le hu (le_max_right _ _)
    obtain ⟨-, hlb, -, -, hiffb⟩ := hl _ hmm
    obtain ⟨-, -, ha_ge, -, hiffa⟩ := hl _ hdl
    have ha31 : 31 ≤ max t₁ (tinv (x₁ - atomPos D + (x₂ - x₁))) := le_trans ht₁ (le_max_left _ _)
    have hsub : srcRange t₁ t₂ (Icc x₁ x₂) D ⊆
        Icc (max t₁ (tinv (x₁ - atomPos D + (x₂ - x₁)))) (tinv (max (x₁ - atomPos D) u)) := by
      intro t ht
      simp only [srcRange, mem_ofPred_eq] at ht
      obtain ⟨ht1, ht2, -, hmem⟩ := ht
      have ht1' : 1 < t := by linarith
      have hlt2 := lam_anti hl2 ht1' ht2
      have hlZ := lam_anti hl2 (by linarith) ht₂
      have hZu := hl2.2.2 u hu hu1'
      exact ⟨max_le ht1.le ((hiffa t ht1').1.1 (by linarith [hmem.2])),
        (hiffb t ht1').2.1 (max_le (by linarith [hmem.1]) (by linarith))⟩
    refine (setIntegral_le_Icc ha31 hsub).trans ?_
    by_cases hab : max t₁ (tinv (x₁ - atomPos D + (x₂ - x₁))) ≤ tinv (max (x₁ - atomPos D) u)
    · refine (hin _ _ ha31 hab).trans ?_
      set a := max t₁ (tinv (x₁ - atomPos D + (x₂ - x₁))) with hadef
      have ha1 : 1 < a := by linarith
      have hla : lam a ≤ x₁ - atomPos D + (x₂ - x₁) := (hiffa a ha1).1.2 (le_max_right _ _)
      have hlab : lam (tinv (max (x₁ - atomPos D) u)) ≤ lam a := lam_anti hl2 ha1 hab
      rw [hlb] at hlab ⊢
      have hnum : log (lam a / max (x₁ - atomPos D) u) + (lam a - max (x₁ - atomPos D) u) ≤
          (x₂ - x₁) / u * (1 + u) := by
        have h1 : log (lam a / max (x₁ - atomPos D) u) ≤ lam a / max (x₁ - atomPos D) u - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hmm hlab) hmm)
        have hdm := le_max_left (x₁ - atomPos D) u
        have hum := le_max_right (x₁ - atomPos D) u
        have h3 : lam a - max (x₁ - atomPos D) u ≤ x₂ - x₁ := by linarith
        have h2 : lam a / max (x₁ - atomPos D) u - 1 ≤ (x₂ - x₁) / u := by
          rw [div_sub_one hmm.ne', div_le_div_iff₀ hmm hu]
          have h4 : 0 ≤ lam a - max (x₁ - atomPos D) u := by linarith
          nlinarith
        have e : (x₂ - x₁) / u * (1 + u) = (x₂ - x₁) / u + (x₂ - x₁) := by field_simp
        linarith
      have hnum0 : 0 ≤ log (lam a / max (x₁ - atomPos D) u) + (lam a - max (x₁ - atomPos D) u) := by
        have : 1 ≤ lam a / max (x₁ - atomPos D) u := by rw [le_div_iff₀ hmm]; linarith
        have := Real.log_nonneg this
        linarith
      have hloga : log (u⁻¹ / 17) ≤ log a := by
        apply Real.log_le_log (by positivity)
        have h2 : u⁻¹ / 17 ≤ 1 / (x₁ - atomPos D + (x₂ - x₁)) := by
          rw [div_le_div_iff₀ (by norm_num) hdl, one_mul, inv_mul_eq_div, div_le_iff₀ hu]
          linarith
        linarith [le_max_right t₁ (tinv (x₁ - atomPos D + (x₂ - x₁)))]
      calc (log (lam a / max (x₁ - atomPos D) u) + (lam a - max (x₁ - atomPos D) u)) / log a
          ≤ ((x₂ - x₁) / u * (1 + u)) / log a :=
            div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (x₂ - x₁) / u * (1 + u) / log (u⁻¹ / 17) :=
            div_le_div_of_nonneg_left (by positivity) hlog hloga
    · rw [Icc_eq_empty hab, setIntegral_empty]
      exact hR

/-- `P_innerTerm` from `P_lam`, `P_farFacts`. -/
theorem innerTerm_of (hl : P_lam) (hff : P_farFacts) : P_innerTerm := by
  intro u x₁ x₂ t₁ t₂ Φ θ D hu hu1 hx₁₂ ht₁ hΦ hθ hw60 hpr hS h7 hsh
  have hu1' : u < 1 := by linarith
  have hd : 0 < x₁ - atomPos D := by linarith
  have hlu : log u < 0 := Real.log_neg hu hu1'
  have hw0 : 0 < u ^ θ := Real.rpow_pos_of_pos hu θ
  have hwd : (x₁ - atomPos D) / 2.02 ≤ u ^ θ ∧ u ^ θ ≤ (x₁ - atomPos D) / 2 := by
    obtain ⟨h1, h2⟩ := hsh
    rw [div_le_iff_of_neg hlu] at h1
    rw [le_div_iff_of_neg hlu] at h2
    have hlw : log (u ^ θ) = θ * log u := Real.log_rpow hu θ
    constructor
    · rw [← Real.log_le_log_iff (by positivity) hw0, hlw]; linarith
    · rw [← Real.log_le_log_iff hw0 (by positivity), hlw]; linarith
  obtain ⟨hwd1, hwd2⟩ := hwd
  have hd2 : x₁ - atomPos D ≤ 2.02 * u ^ θ := by
    rw [div_le_iff₀ (by norm_num)] at hwd1; linarith
  have hd1 : 2 * u ^ θ ≤ x₁ - atomPos D := by
    rw [le_div_iff₀ (by norm_num)] at hwd2; linarith
  obtain ⟨-, -, hφd, hpt⟩ := hff Φ x₁ x₂ t₁ t₂ D hx₁₂ ht₁ hΦ hpr hd hS
  obtain ⟨htb1, -, htb_ge, htb_le, -⟩ := hl (x₁ - atomPos D) hd
  refine ⟨?_, ⟨by linarith, by linarith⟩, ?_, by norm_num at hd2 ⊢; linarith, ?_⟩
  · intro p hp
    rw [mem_primesUpTo (by positivity)]
    refine ⟨hpr p hp, ?_⟩
    have h1 := hpt p hp
    have h3 : 1 / (x₁ - atomPos D) ≤ 1 / (2 * u ^ θ) :=
      one_div_le_one_div_of_le (by positivity) hd1
    have h4 : 1 / (2 * u ^ θ) + 1 ≤ (u ^ θ)⁻¹ := by
      rw [div_add_one (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) hw0]
      nlinarith
    linarith
  · rcases eq_or_lt_of_le hΦ with h0 | h0
    · have e : Wexp Φ u⁻¹ θ = -1 := by rw [Wexp, ← h0, Real.log_zero, zero_div]; ring
      rw [e, Real.rpow_neg_one, inv_inv]
      have := one_le_phiD D hpr
      linarith
    · rw [rpow_Wexp hu hu1' h0 hθ]
      have : Φ * u ^ θ ≤ Φ * (x₁ - atomPos D) := mul_le_mul_of_nonneg_left (by linarith) hΦ
      linarith
  · have h4w : 0 < log (4 * u ^ θ)⁻¹ :=
      Real.log_pos (by rw [one_lt_inv₀ (by positivity)]; linarith)
    have hlogtb : log (4 * u ^ θ)⁻¹ ≤ log (tinv (x₁ - atomPos D)) := by
      apply Real.log_le_log (by positivity)
      have : (4 * u ^ θ)⁻¹ ≤ 1 / (x₁ - atomPos D) := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hd (by linarith)
      linarith
    have hnum : (x₁ - atomPos D) * tinv (x₁ - atomPos D) ≤ 1 + 4 * u ^ θ := by
      have := mul_le_mul_of_nonneg_left htb_le hd.le
      rw [mul_add, mul_one_div_cancel hd.ne', mul_one] at this
      linarith
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) hnum h4w hlogtb

/-- `P_shellSub`, proved (monotonicity of `log` and division by `log u < 0`). -/
theorem shellSub_proof : P_shellSub := by
  intro u t₁ t₂ ℓ d hu hu1 h7 hd1 hd2 θ hθ
  have hlu : log u < 0 := Real.log_neg hu hu1
  have hd : 0 < d := by linarith
  obtain ⟨h1, h2⟩ := hθ
  constructor
  · unfold thLo
    refine le_trans (div_le_div_of_nonpos_of_le hlu.le ?_) h1
    exact Real.log_le_log (by positivity) (by linarith)
  · unfold thHi
    refine le_trans h2 (div_le_div_of_nonpos_of_le hlu.le ?_)
    refine Real.log_le_log (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (max_le ?_ ?_)
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · exact div_le_div_of_nonneg_right hd2 (by norm_num)

/-- `P_arith`, proved (`log Z > 60`, `log 17 < 3`). -/
theorem arith_proof : P_arith := by
  intro u hu hu60
  have hL : 60 < log u⁻¹ := by
    rw [Real.log_inv]
    have := Real.log_lt_log hu hu60
    rw [Real.log_exp] at this
    linarith
  have hu' : u < 1 / 1000 := by
    refine lt_trans hu60 ?_
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 60)
    rw [Real.exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    norm_num at h ⊢
    linarith
  have h17 : log (u⁻¹ / 17) = log u⁻¹ - log 17 :=
    Real.log_div (inv_pos.mpr hu).ne' (by norm_num)
  have hl17 : log 17 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have e : exp (3 : ℝ) = exp 1 * exp 1 * exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [e]
    have h2 : (2.7 : ℝ) ^ 3 < exp 1 * exp 1 * exp 1 := by
      have h3 : (2.7 : ℝ) < exp 1 := by linarith
      have h4 : (0 : ℝ) < 2.7 := by norm_num
      calc (2.7 : ℝ) ^ 3 = 2.7 * 2.7 * 2.7 := by ring
        _ < exp 1 * exp 1 * exp 1 := by gcongr
    norm_num at h2 ⊢
    linarith
  have hl0 : 0 < log 17 := Real.log_pos (by norm_num)
  rw [h17, div_le_div_iff₀ (by linarith) (by linarith)]
  have huL : u * log u⁻¹ ≤ 1 / 1000 * log u⁻¹ := mul_le_mul_of_nonneg_right hu'.le (by linarith)
  nlinarith

/-- `P_lam2`, proved (`log` strictly increasing, `log x < x − 1` for `x ≠ 1`). -/
theorem lam2_proof : P_lam2 := by
  refine ⟨fun s t hs hst => ?_, fun t ht => ?_, fun u hu hu1 => ?_⟩
  · unfold lam
    have h1 : 1 / t < 1 / s := one_div_lt_one_div_of_lt (by linarith) hst
    have h0 : 1 / s < 1 := by rw [div_lt_one (by linarith)]; exact hs
    have := Real.log_lt_log (by linarith : 0 < 1 - 1 / s) (by linarith : 1 - 1 / s < 1 - 1 / t)
    linarith
  · unfold lam
    have h0 : 0 < 1 / t := by positivity
    have h1 : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
    have hpos : 0 < 1 - 1 / t := by linarith
    refine ⟨by have := Real.log_neg hpos (by linarith); linarith, ?_⟩
    have ht1 : 0 < t - 1 := by linarith
    have e : 1 - 1 / t = (t - 1) / t := by field_simp
    have hne : t / (t - 1) ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq ht1.ne'] at h; linarith
    have h3 := Real.log_lt_sub_one_of_pos (by positivity : 0 < t / (t - 1)) hne
    rw [Real.log_div (by linarith) ht1.ne'] at h3
    rw [e, Real.log_div ht1.ne' (by linarith)]
    have e2 : t / (t - 1) - 1 = 1 / (t - 1) := by field_simp; ring
    linarith
  · unfold lam
    rw [one_div, inv_inv]
    have := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - u) (by intro h; linarith)
    linarith

/-- **`S_P` from the open leaves** (the deliverable): `S_PM`, `P_lam`, `P_intFar`, `P_intNear`,
`P_shell`; the other statements are proved above (`lam2_proof`, `shellSub_proof`, `arith_proof`,
`farFacts_of`, `nearFacts_of`, `srcFar_of`, `srcNear_of`, `innerTerm_of`, `inner_of`). -/
theorem t_P_of_lemmas (hPM : S_PM) (hl : P_lam) (hif : P_intFar) (hin : P_intNear)
    (hsh : P_shell) : S_P :=
  t_P_of_mid hPM lam2_proof (srcFar_of hl hif) (srcNear_of hl lam2_proof hin)
    (farFacts_of hl lam2_proof) (nearFacts_of lam2_proof) hsh shellSub_proof
    (innerTerm_of hl (farFacts_of hl lam2_proof)) arith_proof

/-- **The plug-in for the task files** `TASK_P_1` (`p_lam`), `TASK_P_2` (`p_intFar`, `p_intNear`),
`TASK_P_3` (`p_shell`): `t_P hPM = t_P_of_tasks hPM p_lam p_intFar p_intNear p_shell`. -/
theorem t_P_of_tasks (hPM : S_PM) (p_lam : P_lam) (p_intFar : P_lam2 → P_intFar)
    (p_intNear : P_lam2 → P_intNear) (p_shell : P_shell) : S_P :=
  t_P_of_lemmas hPM p_lam (p_intFar lam2_proof) (p_intNear lam2_proof) p_shell

end E50.CoreP

/-! ## Lemma P, level-2 task 1 (proved separately, verified) -/
section LemmaPTask1
/- ## TASK P_1: `P_lam` (λ and its inverse `tinv`; algebra of exp/log, no integrals)

Statement in words: for `x > 0`, `tinv x = 1/(1 − e^{−x}) > 1`, `λ(tinv x) = x`,
`1/x ≤ tinv x ≤ 1/x + 1`, and for `t > 1`: `λ(t) ≤ x ↔ tinv x ≤ t`, `x ≤ λ(t) ↔ t ≤ tinv x`
(`lam t = -log (1 - 1/t)`).
Sketch.  Put `q := exp (-x)`; `0 < q < 1` (`Real.exp_pos`, `Real.exp_lt_one_iff`), so
`0 < 1 - q < 1` and `tinv x = 1/(1 - q) > 1` (`one_lt_one_div`, or `lt_div_iff₀`).
* `λ(tinv x)`: `1 - 1/(1/(1 - q)) = q` (`one_div_one_div`), `-log q = x` (`Real.log_exp`).
* `1/x ≤ tinv x` ⇔ `1 - q ≤ x` (`one_div_le_one_div_of_le`): `Real.add_one_le_exp (-x)`.
* `tinv x ≤ 1/x + 1` ⇔ `x ≤ (1 + x)(1 - q)` ⇔ `(1 + x) q ≤ 1`: from `Real.add_one_le_exp x` and
  `Real.exp_neg` (`q = (exp x)⁻¹`); clear denominators with `div_le_iff₀`/`le_div_iff₀`, `field_simp`.
* For `t > 1`, `0 < 1 - 1/t`.  `λ t ≤ x ↔ -x ≤ log (1 - 1/t) ↔ q ≤ 1 - 1/t`
  (`Real.le_log_iff_exp_le`) `↔ 1/t ≤ 1 - q ↔ 1/(1 - q) ≤ t` (`div_le_iff₀`, `le_div_iff₀`,
  `one_div_le_one_div_iff`).  The second equivalence is the same with `<`/`≤` swapped
  (`Real.log_le_iff_le_exp`).  `unfold lam tinv` first.  About 50–80 lines.
-/

theorem p_lam : P_lam := by
  intro x hx
  have hq0 : 0 < exp (-x) := Real.exp_pos _
  have hq1 : exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have ha : 0 < 1 - exp (-x) := by linarith
  have ha1 : 1 - exp (-x) < 1 := by linarith
  have htin : tinv x = 1 / (1 - exp (-x)) := rfl
  have h1 : 1 < tinv x := by rw [htin]; exact (one_lt_div ha).2 ha1
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · unfold lam
    have : 1 - 1 / tinv x = exp (-x) := by rw [htin, one_div_one_div]; ring
    rw [this, Real.log_exp]; ring
  · rw [htin]
    apply one_div_le_one_div_of_le ha
    have := Real.add_one_le_exp (-x)
    linarith
  · rw [htin]
    have hex : exp (-x) = (exp x)⁻¹ := Real.exp_neg x
    have hE := Real.add_one_le_exp x
    have hE0 : 0 < exp x := Real.exp_pos x
    have key : x ≤ (1 + x) * (1 - exp (-x)) := by
      rw [hex]
      have : (1 + x) * (exp x)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hE0]; linarith
      nlinarith
    rw [div_le_iff₀ ha]
    have : (1 / x + 1) * (1 - exp (-x)) = (1 + x) * (1 - exp (-x)) / x := by
      field_simp
    rw [this, le_div_iff₀ hx]
    nlinarith
  · intro t ht
    have ht0 : 0 < t := by linarith
    have hs : 0 < 1 - 1 / t := by
      have : 1 / t < 1 := (div_lt_one ht0).2 ht
      linarith
    have hinv : 1 / (1 - exp (-x)) ≤ t ↔ 1 / t ≤ 1 - exp (-x) := one_div_le ha ht0
    have hinv2 : t ≤ 1 / (1 - exp (-x)) ↔ 1 - exp (-x) ≤ 1 / t := (le_one_div ha ht0).symm
    constructor
    · unfold lam
      rw [htin, hinv, neg_le, Real.le_log_iff_exp_le hs]
      constructor <;> intro h <;> linarith
    · unfold lam
      rw [htin, hinv2, le_neg, Real.log_le_iff_le_exp hs]
      constructor <;> intro h <;> linarith
end LemmaPTask1

/-! ## Lemma P, level-2 task 2 (proved separately, verified) -/
section LemmaPTask2
/- ## TASK P_2: `P_intFar`, `P_intNear` (the one-source integral; FTC for λ)

Statements in words, for `31 ≤ a ≤ b`, `f t = 1/((t − 1) log t)`:
(far)  `∫_{[a,b]} f ≤ (b/log b)(λ(a) − λ(b))`;
(near) `∫_{[a,b]} f ≤ (log(λ(a)/λ(b)) + (λ(a) − λ(b)))/log a`.
The hypothesis `P_lam2` (proved in the blueprint) gives: `λ` strictly decreasing on `(1, ∞)`,
`0 < λ t < 1/(t − 1)` for `t > 1`.
Common steps.
1. `∫ t in Icc a b, f t = ∫ t in a..b, f t`: `MeasureTheory.integral_Icc_eq_integral_Ioc`,
   `intervalIntegral.integral_of_le`.
2. Derivative of λ: for `t > 1`, `HasDerivAt lam (-(1 / (t * (t - 1)))) t`.  Write
   `lam = fun t => -log (1 - t⁻¹)` (`funext`, `one_div`), then
   `(((hasDerivAt_inv _).const_sub 1).log _).neg` and simplify the value (`field_simp; ring`).
3. Integrability on `[a, b]` of continuous functions: `ContinuousOn.intervalIntegrable`
   (`uIcc_of_le`); `Real.continuousOn_log`, `ContinuousOn.div`, `ContinuousOn.mul`.
4. Comparison: `intervalIntegral.integral_mono_on (hab) (hf) (hg) (h : ∀ x ∈ Icc a b, f x ≤ g x)`.
5. FTC: `intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv : ∀ x ∈ uIcc a b, HasDerivAt F (F' x) x)
   (hint : IntervalIntegrable F' volume a b)`; constants out: `intervalIntegral.integral_const_mul`.
(far) For `t ∈ [a, b]`: `f t = (t / log t) * (1/(t (t − 1))) ≤ (b / log b) * (1/(t (t − 1)))`, since
   `t ↦ t/log t` is increasing on `[e, ∞)`: for `e ≤ s ≤ t`, `s log t − t log s = s log(t/s) + (s − t) log s
   ≤ (t − s)(1 − log s) ≤ 0` (`Real.log_le_sub_one_of_pos`, `Real.log_div`; `log s ≥ 1` from
   `Real.exp_one_lt_d9` and `31 ≤ s`).  Then `∫_a^b 1/(t(t−1)) = λ(a) − λ(b)` by step 5 with `F = -lam`.
(near) For `t ∈ [a, b]`: `f t ≤ (1/log a) * (1/(t − 1))` (`log t ≥ log a > 0`), and
   `1/(t − 1) = t * (1/(t(t−1))) ≤ (1 + 1/λ t) * (1/(t(t−1)))` because `t ≤ 1 + 1/λ t` ⇔
   `λ t ≤ 1/(t − 1)` (`P_lam2`).  `G t := -(lam t + log (lam t))` has derivative
   `(1 + 1/λ t)/(t (t − 1))` (step 2 and `HasDerivAt.log`, `λ t > 0`), so
   `∫_a^b (1 + 1/λ)/(t(t−1)) = G b − G a = log(λ a/λ b) + (λ a − λ b)` (`Real.log_div`).
   Pull out `1/log a` (`div_eq_mul_inv`, `intervalIntegral.integral_const_mul`).
About 80–130 lines each; prove the shared facts (steps 1–3) once as `tP2_` helpers.
-/

lemma tP2_deriv {t : ℝ} (ht : 1 < t) : HasDerivAt lam (-(1 / (t * (t - 1)))) t := by
  have h0 : t ≠ 0 := by positivity
  have h1 : (1 - t⁻¹) ≠ 0 := by
    have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
    linarith
  have h := (((hasDerivAt_inv h0).const_sub 1).log h1).neg
  have e : lam = fun t => -Real.log (1 - t⁻¹) := by funext x; simp [lam, one_div]
  rw [e]
  have h2 : HasDerivAt (fun t => -Real.log (1 - t⁻¹)) (-(- -(t ^ 2)⁻¹ / (1 - t⁻¹))) t := h
  refine h2.congr_deriv ?_
  have : t - 1 ≠ 0 := by linarith
  field_simp

lemma tP2_mono {s t : ℝ} (hs : 31 ≤ s) (hst : s ≤ t) : s / Real.log s ≤ t / Real.log t := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hl1 : 1 ≤ Real.log s := by
    rw [Real.le_log_iff_exp_le hs0]
    have := Real.exp_one_lt_d9
    linarith
  have hlt : Real.log s ≤ Real.log t := Real.log_le_log hs0 hst
  have hlog : Real.log t ≤ Real.log s + (t / s - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
    rw [Real.log_div ht0.ne' hs0.ne'] at this
    linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h2 : s * Real.log t ≤ s * Real.log s + (t - s) := by
    have := mul_le_mul_of_nonneg_left hlog hs0.le
    have e : s * (Real.log s + (t / s - 1)) = s * Real.log s + (t - s) := by
      field_simp
    linarith
  nlinarith

lemma tP2_Icc {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]

lemma tP2_int1 {a b : ℝ} (ha : 31 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / ((t - 1) * Real.log t)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div continuousOn_const
  · exact (continuousOn_id.sub continuousOn_const).mul
      (Real.continuousOn_log.mono (by intro x hx; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hx.1]))
  · intro x hx
    have : 1 < x := by linarith [hx.1]
    have := Real.log_pos this
    apply mul_ne_zero <;> [linarith [hx.1]; linarith]

lemma tP2_int2 {a b : ℝ} (ha : 31 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / (t * (t - 1))) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div continuousOn_const
  · exact continuousOn_id.mul (continuousOn_id.sub continuousOn_const)
  · intro x hx
    apply mul_ne_zero <;> linarith [hx.1]

theorem p_intFar (hl2 : P_lam2) : P_intFar := by
  intro a b ha hab
  rw [tP2_Icc hab]
  have hb : 31 ≤ b := le_trans ha hab
  have hF : ∫ t in a..b, 1 / (t * (t - 1)) = lam a - lam b := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -lam t)
      (f' := fun t => 1 / (t * (t - 1))) (a := a) (b := b)
      (fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        have h := (tP2_deriv (by linarith [hx.1] : 1 < x)).neg
        have h2 : HasDerivAt (fun t => -lam t) (-(-(1 / (x * (x - 1))))) x := h
        simpa using h2) (tP2_int2 ha hab)
    rw [this]; ring
  rw [← hF, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (tP2_int1 ha hab)
  · exact (tP2_int2 ha hab).const_mul _
  · intro x hx
    have hx1 : 31 ≤ x := by linarith [hx.1]
    have hm := tP2_mono hx1 hx.2
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 : 0 < x - 1 := by linarith
    have : 1 / ((x - 1) * Real.log x) = (x / Real.log x) * (1 / (x * (x - 1))) := by
      field_simp
    rw [this]
    have : 0 ≤ 1 / (x * (x - 1)) := by positivity
    exact mul_le_mul_of_nonneg_right hm this

theorem p_intNear (hl2 : P_lam2) : P_intNear := by
  intro a b ha hab
  rw [tP2_Icc hab]
  have hb : 31 ≤ b := le_trans ha hab
  obtain ⟨hdec, hpos, -⟩ := hl2
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hG : ∫ t in a..b, (1 + 1 / lam t) * (1 / (t * (t - 1))) =
      Real.log (lam a / lam b) + (lam a - lam b) := by
    have hpa := (hpos a (by linarith)).1
    have hpb := (hpos b (by linarith)).1
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(lam t + Real.log (lam t)))
      (f' := fun t => (1 + 1 / lam t) * (1 / (t * (t - 1)))) (a := a) (b := b)
      (fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        have hx1 : 1 < x := by linarith [hx.1]
        have hp := (hpos x hx1).1
        have h := ((tP2_deriv hx1).add ((tP2_deriv hx1).log hp.ne')).neg
        have h2 : HasDerivAt (fun t => -(lam t + Real.log (lam t)))
          (-(-(1 / (x * (x - 1))) + -(1 / (x * (x - 1))) / lam x)) x := h
        refine h2.congr_deriv ?_
        have : x * (x - 1) ≠ 0 := by apply mul_ne_zero <;> linarith
        field_simp
        ring)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hab]
        have hc : ContinuousOn lam (Set.Icc a b) := by
          intro x hx
          exact (tP2_deriv (by linarith [hx.1] : 1 < x)).continuousAt.continuousWithinAt
        apply ContinuousOn.mul
        · apply ContinuousOn.add continuousOn_const
          apply ContinuousOn.div continuousOn_const hc
          intro x hx; exact (hpos x (by linarith [hx.1])).1.ne'
        · apply ContinuousOn.div continuousOn_const
          · exact continuousOn_id.mul (continuousOn_id.sub continuousOn_const)
          · intro x hx; apply mul_ne_zero <;> linarith [hx.1])
    rw [this, Real.log_div hpa.ne' hpb.ne']
    ring
  have hC : ∫ t in a..b, (1 / Real.log a) * ((1 + 1 / lam t) * (1 / (t * (t - 1)))) =
      (Real.log (lam a / lam b) + (lam a - lam b)) / Real.log a := by
    rw [intervalIntegral.integral_const_mul, hG]; ring
  rw [← hC]
  apply intervalIntegral.integral_mono_on hab (tP2_int1 ha hab)
  · apply IntervalIntegrable.const_mul
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    have hc : ContinuousOn lam (Set.Icc a b) := by
      intro x hx
      exact (tP2_deriv (by linarith [hx.1] : 1 < x)).continuousAt.continuousWithinAt
    apply ContinuousOn.mul
    · apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.div continuousOn_const hc
      intro x hx; exact (hpos x (by linarith [hx.1])).1.ne'
    · apply ContinuousOn.div continuousOn_const
      · exact continuousOn_id.mul (continuousOn_id.sub continuousOn_const)
      · intro x hx; apply mul_ne_zero <;> linarith [hx.1]
  · intro x hx
    have hx1 : 31 ≤ x := by linarith [hx.1]
    have h1 : 0 < x - 1 := by linarith
    have hlx : Real.log a ≤ Real.log x := Real.log_le_log (by linarith) hx.1
    obtain ⟨hp, hlt⟩ := hpos x (by linarith)
    have hinv : x - 1 < 1 / lam x := by
      rw [lt_div_iff₀ hp]
      rw [lt_div_iff₀ h1] at hlt
      linarith
    have e1 : 1 / ((x - 1) * Real.log x) ≤ (1 / Real.log a) * (1 / (x - 1)) := by
      have : 1 / ((x - 1) * Real.log x) = (1 / Real.log x) * (1 / (x - 1)) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hla hlx) (by positivity)
    have e2 : 1 / (x - 1) ≤ (1 + 1 / lam x) * (1 / (x * (x - 1))) := by
      have : 1 / (x - 1) = x * (1 / (x * (x - 1))) := by field_simp
      rw [this]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    calc _ ≤ _ := e1
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 (by positivity)
end LemmaPTask2

/-! ## Lemma P, level-2 task 3 (proved separately, verified) -/
section LemmaPTask3
/- ## TASK P_3: `P_shell` (the sliding-shell identity in θ)

Statement in words: for `0 < u < 1`, `d > 0`:
`50 log(1/u) ∫_{shell u d} u^{−θ} dθ = 1/d`, where `shell u d = Icc α β`,
`α = log(d/2)/log u`, `β = log(d/2.02)/log u` (`unfold shell`).
Sketch.  `log u < 0` (`Real.log_neg`); `c := log u⁻¹ = -log u > 0` (`Real.log_inv`).
1. `α ≤ β`: `log (d/2.02) < log (d/2)` (`Real.log_lt_log`) and division by `log u < 0` reverses
   (`div_le_div_of_nonpos_of_le`).
2. `(u ^ θ)⁻¹ = exp (c * θ)`: `Real.rpow_def_of_pos` (`u ^ θ = exp (log u * θ)`), `Real.exp_neg`.
3. `∫ θ in Icc α β, exp (c * θ) = ∫ θ in α..β, exp (c * θ)` (`MeasureTheory.integral_Icc_eq_integral_Ioc`,
   `intervalIntegral.integral_of_le`) `= (exp (c * β) - exp (c * α)) / c`: FTC
   `intervalIntegral.integral_eq_sub_of_hasDerivAt` with `F θ = exp (c * θ) / c`
   (`(hasDerivAt_id θ).const_mul c |>.exp |>.div_const c`), or `intervalIntegral.integral_comp_mul_left`
   with `integral_exp`.
4. `c * β = -log (d/2.02)` and `c * α = -log (d/2)` (`field_simp`), so `exp (c β) = 2.02/d`,
   `exp (c α) = 2/d` (`Real.exp_neg`, `Real.exp_log`).  Then `50 * c * ((2.02/d − 2/d)/c) = 1/d`
   (`field_simp; ring`).  About 40–70 lines.
-/

theorem p_shell : P_shell := by
  intro u d hu hu1 hd
  have hl : log u < 0 := Real.log_neg hu hu1
  set c := log u⁻¹ with hc
  have hc' : c = - log u := by rw [hc, Real.log_inv]
  have hcp : 0 < c := by rw [hc']; linarith
  have hfun : ∀ θ : ℝ, (u ^ θ)⁻¹ = Real.exp (c * θ) := by
    intro θ
    rw [Real.rpow_def_of_pos hu, ← Real.exp_neg, hc']; congr 1; ring
  unfold shell
  have hab : log (d / 2) / log u ≤ log (d / 2.02) / log u := by
    apply div_le_div_of_nonpos_of_le hl.le
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_left hd.le (by norm_num) (by norm_num)
  simp_rw [hfun]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hcp.ne', integral_exp]
  have h1 : c * (log (d / 2.02) / log u) = - log (d / 2.02) := by
    rw [hc', neg_mul, mul_div_cancel₀ _ hl.ne]
  have h2 : c * (log (d / 2) / log u) = - log (d / 2) := by
    rw [hc', neg_mul, mul_div_cancel₀ _ hl.ne]
  rw [h1, h2, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have := hcp.ne'
  have := hd.ne'
  field_simp
  norm_num
  field_simp
end LemmaPTask3

open E50 E50.Core

theorem t_P (hPM : S_PM) : S_P :=
  E50.CoreP.t_P_of_tasks hPM p_lam p_intFar p_intNear p_shell
end CoreTask_P

/-! ## Section task D (proved separately, verified) -/
section CoreTask_D
open E50 E50.Core

/- # Blueprint of section `S_D` (Claim D, dense atoms)

Report: `lit50/LEAN_BP_D_50.md`.  Notation (paper : Lean): `Z = u⁻¹`, `B′ = Bp Z`, `I = [x₁, x₂]`,
`ℓ = x₂ − x₁`, `a = a_{D′}` (`atomPos D`), `P⁺(D′)` (`Pplus D`, `0` for `∅`), `T₁(D′)` =
`srcRange (Bp Z) Z (Icc x₁ x₂) D`, `t(λ) = λ⁻¹` = `tinv`, `T₁(D′) ≈ [lo, hi]` with `lo = loT`,
`hi = hiT`, the dyadic scales `T_k = B′ 2^k` (`Tk Z k`).

Proof of `S_D` as split below (REALPRIMES §2.3 Claim D, simplified; the paper's "uncut T₀ is long"
and its case split (α), (β), (γ) are NOT needed):
1. `D_red` (combinatorics, Lemma 2 per prime + swap of sums): `dense_Φ(I) ≤ Σ_{D′ ∈ 𝒮} (M(Z)/φ(D′))
   · hitSum(D′)`, `hitSum(D′) = Σ_{p ∈ T₁(D′)} 1/(p − 1)`.
2. Per source (`D_src`, proved here from `D_T1`, `D_long`/`D_short` via `LongProp`/`ShortProp`,
   `D_eBound`, `D_dyadic`): `T₁(D′)` lies between `(lo, hi)` and `[lo, hi]` (`D_T1`).  If
   `hi − lo ≥ lo^β` (long), `hitSum ≤ (1 + ε) ∫_{lo}^{hi} ≤ (1 + ε) ∫_{T₁}` (`LongProp`).  Otherwise
   (short, with a hit `p`): `hitSum ≤ (1 + 2lo^β/log lo)/(lo − 1) ≤ 10 T_k^{β−1}/log T_k` for the `k`
   with `T_k ≤ lo < 2T_k` (`ShortProp`, `D_eBound`); every prime of `D′` is `≤ P⁺(D′) ≤ lo < 2T_k`,
   and `a ∈ J(T_k) := [x₁ − λ(T_k), x₂]` because `a + λ(p) ∈ I` with `p ≥ T_k`.
3. `J(T)` is a window of `𝒲₂₄(v)` about `y` at `v = 1/min(2T, Z) ∈ [u, 1/(2B′)]`, so the short sources
   of class `k` weigh `≤ ν_{min(2T_k,Z)}(J(T_k)) ≤ 12 Dm/T_k` (`D_level`, `D_window`).
4. `Σ_k 10 T_k^{β−1}/log T_k · 12/T_k ≤ ε/(100 Z log Z) ≤ ε ℓ/log Z` for large `Z` (`D_large`; this is
   where `β < 4/7`, i.e. `0.7(2 − β) > 1`, is used).
-/

namespace E50.CoreD

open MeasureTheory

/- ## Auxiliary definitions -/

/-- `t(x) = λ⁻¹(x) = 1/(1 − e^{−x})`: the inverse of `lam` on `(1, ∞)` (`x > 0`); the same as
`E50.CoreP.tinv` of the Lemma P blueprint. -/
noncomputable def tinv (x : ℝ) : ℝ := 1 / (1 - exp (-x))

/-- `P⁺(D)` as a real number (`0` for `D = ∅`). -/
noncomputable def Pplus (D : Finset ℕ) : ℝ := ((D.sup id : ℕ) : ℝ)

/-- The lower end of `T₁(D′)`: `lo = max(B′, P⁺(D′), t_a)`, `t_a = λ⁻¹(x₂ − a_{D′})`. -/
noncomputable def loT (Z x₂ : ℝ) (D : Finset ℕ) : ℝ :=
  max (max (Bp Z) (Pplus D)) (tinv (x₂ - atomPos D))

/-- The upper end of `T₁(D′)`: `hi = min(Z, t_b)`, `t_b = λ⁻¹(x₁ − a_{D′})` (`t_b = ∞`, here `Z`,
when `x₁ ≤ a_{D′}`). -/
noncomputable def hiT (Z x₁ : ℝ) (D : Finset ℕ) : ℝ :=
  min Z (if 0 < x₁ - atomPos D then tinv (x₁ - atomPos D) else Z)

/-- `Σ_{p ∈ T₁(D′)} 1/(p − 1)`: the hits of the source `D′` (primes `p ≤ Z` in `srcRange`). -/
noncomputable def hitSum (Z : ℝ) (B : Set ℝ) (D : Finset ℕ) : ℝ :=
  ∑ p ∈ (primesUpTo Z).filter (fun p : ℕ => (p : ℝ) ∈ srcRange (Bp Z) Z B D), 1 / ((p : ℝ) - 1)

/-- `Σ_{p prime, lo ≤ p ≤ hi} 1/(p − 1)` (closed at both ends). -/
noncomputable def primeRecip (lo hi : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime, 1 / ((p : ℝ) - 1)

/-- The dyadic scales `T_k = B′ 2^k`. -/
noncomputable def Tk (Z : ℝ) (k : ℕ) : ℝ := Bp Z * 2 ^ k

/-- The long clause of `S_D1` at `(β, ε, x₁)`, verbatim. -/
def D1long (β ε x₁ : ℝ) : Prop :=
  ∀ lo hi : ℝ, x₁ ≤ lo → lo ^ β ≤ hi - lo →
    ∑ p ∈ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
      (1 + ε) * ∫ t in lo..hi, 1 / ((t - 1) * log t)

/-- The short clause of `S_D1` at `(β, ε, x₁)`, verbatim. -/
def D1short (β ε x₁ : ℝ) : Prop :=
  ∀ lo : ℝ, x₁ ≤ lo →
    (((Finset.Ioc ⌊lo⌋₊ ⌊lo + lo ^ β⌋₊).filter Nat.Prime).card : ℝ) ≤ (1 + ε) * lo ^ β / log lo

/-- Long intervals, closed form: for `lo ≥ x₀` and `hi − lo ≥ lo^β`,
`Σ_{lo ≤ p ≤ hi} 1/(p − 1) ≤ (1 + ε) ∫_{lo}^{hi} dt/((t − 1) log t)`. -/
def LongProp (β ε x₀ : ℝ) : Prop :=
  ∀ lo hi : ℝ, x₀ ≤ lo → lo ^ β ≤ hi - lo →
    primeRecip lo hi ≤ (1 + ε) * ∫ t in lo..hi, 1 / ((t - 1) * log t)

/-- Short intervals, closed form: for `lo ≥ x₀` and `hi ≤ lo + lo^β`,
`Σ_{lo ≤ p ≤ hi} 1/(p − 1) ≤ (1 + 2 lo^β/log lo)/(lo − 1)`. -/
def ShortProp (β x₀ : ℝ) : Prop :=
  ∀ lo hi : ℝ, x₀ ≤ lo → hi ≤ lo + lo ^ β →
    primeRecip lo hi ≤ (1 + 2 * lo ^ β / log lo) / (lo - 1)

/- ## The intermediate statements -/

/-- **D_lam** (λ and its inverse; the statement `P_lam` of the Lemma P blueprint).  For `x > 0`:
`tinv x > 1`, `λ(tinv x) = x`, `1/x ≤ tinv x ≤ 1/x + 1`, and for `t > 1`:
`λ(t) ≤ x ⇔ t ≥ tinv x`, `λ(t) ≥ x ⇔ t ≤ tinv x`. -/
def D_lam : Prop :=
  ∀ x : ℝ, 0 < x →
    1 < tinv x ∧ lam (tinv x) = x ∧ 1 / x ≤ tinv x ∧ tinv x ≤ 1 / x + 1 ∧
      ∀ t : ℝ, 1 < t → (lam t ≤ x ↔ tinv x ≤ t) ∧ (x ≤ lam t ↔ t ≤ tinv x)

/-- **D_lam2** (monotonicity and size of λ).  `λ` is strictly decreasing on `(1, ∞)`, and
`1/t ≤ λ(t) < 1/(t − 1)`, `0 < λ(t)` for `t > 1`. -/
def D_lam2 : Prop :=
  (∀ s t : ℝ, 1 < s → s < t → lam t < lam s) ∧
    (∀ t : ℝ, 1 < t → 0 < lam t ∧ lam t < 1 / (t - 1)) ∧
    ∀ t : ℝ, 1 < t → 1 / t ≤ lam t

/-- **D_red** (reduction to sources; Lemma 2 for each prime `p > B′`, then swap the sums).  Every
dense atom `D` (`P⁺(D) > B′`, `φ(D) ≥ Φ`, `a_D ∈ B`) is `D′ ∪ {p}` with `p = P⁺(D)` a hit of the source
`D′ = D \ {p}` (`p ∈ T₁(D′)`, and `D′ ∈ 𝒮` with witness `t = p`), and `M(Z)/φ(D) =
(M(Z)/φ(D′))·1/(p − 1)`. -/
def D_red : Prop :=
  ∀ (Φ Z : ℝ) (B : Set ℝ), 1 ≤ Z →
    denseMass Φ Z B ≤ ∑ D ∈ (primesUpTo Z).powerset,
      if ∃ t ∈ srcRange (Bp Z) Z B D, Φ ≤ phiD D * (t - 1) then
        mertensM Z / phiD D * hitSum Z B D else 0

/-- **D_level** (comparison of levels).  For `1 ≤ z ≤ Z`, the atoms `D ⊂ 𝒫_Z` with all primes
`≤ z` and `a_D ∈ J` weigh, at level `Z`, at most `ν_z(J)` (`M(Z) ≤ M(z)`). -/
def D_level : Prop :=
  ∀ (z Z : ℝ) (J : Set ℝ), 1 ≤ z → z ≤ Z →
    ∑ D ∈ (primesUpTo Z).powerset,
      (if (∀ p ∈ D, (p : ℝ) ≤ z) ∧ atomPos D ∈ J then mertensM Z / phiD D else 0) ≤ nu z J

/-- **D_T1** (proved; geometry of `T₁(D′)`).  For `B′ > 1`: if `x₂ − a > 0` then
`(lo, hi) ⊆ T₁(D′) ⊆ [lo, hi]`; if `x₂ − a ≤ 0` then `T₁(D′) = ∅`. -/
def D_T1 : Prop :=
  ∀ (Z x₁ x₂ : ℝ) (D : Finset ℕ), 1 < Bp Z →
    (0 < x₂ - atomPos D →
      srcRange (Bp Z) Z (Icc x₁ x₂) D ⊆ Icc (loT Z x₂ D) (hiT Z x₁ D) ∧
      Ioo (loT Z x₂ D) (hiT Z x₁ D) ⊆ srcRange (Bp Z) Z (Icc x₁ x₂) D) ∧
    (x₂ - atomPos D ≤ 0 → srcRange (Bp Z) Z (Icc x₁ x₂) D = ∅)

/-- **D_long** (long intervals with a closed lower end, from the long clause of `S_D1` at `ε/2`).
The prime `⌈lo⌉` that `S_D1`'s `(⌊lo⌋, ⌊hi⌋]` may miss costs `1/(lo − 1) ≤ (ε/2)∫_{lo}^{hi}`, since
`∫_{lo}^{hi} ≥ lo^β/(2lo log 2lo)` and `8 log(2lo) ≤ ε lo^β` for large `lo`. -/
def D_long : Prop :=
  ∀ β ε x₁ : ℝ, 1 / 2 ≤ β → β < 1 → 0 < ε → 2 ≤ x₁ → D1long β (ε / 2) x₁ →
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ LongProp β ε x₀

/-- **D_short** (short intervals, from the short clause of `S_D1` at `ε = 1`): at most
`1 + 2lo^β/log lo` primes in `[lo, hi]`, each with `1/(p − 1) ≤ 1/(lo − 1)`. -/
def D_short : Prop :=
  ∀ β x₁ : ℝ, 1 / 2 ≤ β → β < 1 → 2 ≤ x₁ → D1short β 1 x₁ →
    ∀ x₀ : ℝ, x₁ ≤ x₀ → 3 ≤ x₀ → ShortProp β x₀

/-- **D_eBound** (calculus).  For `T ≤ lo < 2T`, `T ≥ 3`, `β ∈ [1/2, 1]`:
`(1 + 2lo^β/log lo)/(lo − 1) ≤ 10 T^{β−1}/log T`  (`lo^β ≤ 2T^β`, `log T ≤ 2T^{1/2} ≤ 2T^β`,
`lo − 1 ≥ 2T/3`). -/
def D_eBound : Prop :=
  ∀ β T lo : ℝ, 1 / 2 ≤ β → β ≤ 1 → 3 ≤ T → T ≤ lo → lo < 2 * T →
    (1 + 2 * lo ^ β / log lo) / (lo - 1) ≤ 10 * T ^ (β - 1) / log T

/-- **D_large** (the asymptotics; uses `β < 4/7`).  For large `Z`: `B′ ≥ x₀`, `2B′ ≤ Z`, and
`Σ_{k ≤ ⌊Z⌋} 120 T_k^{β−2}/log T_k ≤ ε/(100 Z log Z)`  (geometric sum `≤ 2B′^{β−2}`, `log T_k ≥ log B′
= 0.7 log Z`, and `Z^{1 + 0.7(β−2)} = Z^{−(0.4 − 0.7β)} → 0`). -/
def D_large : Prop :=
  ∀ β : ℝ, 1 / 2 ≤ β → β < 4 / 7 → ∀ ε : ℝ, 0 < ε → ∀ x₀ : ℝ, ∃ Z₀ : ℝ, 1 < Z₀ ∧
    ∀ Z : ℝ, Z₀ ≤ Z →
      x₀ ≤ Bp Z ∧ 2 * Bp Z ≤ Z ∧
      ∑ k ∈ Finset.range (⌊Z⌋₊ + 1), 120 * Tk Z k ^ (β - 2) / log (Tk Z k) ≤
        ε / (100 * Z * log Z)

/-- **D_dyadic** (proved).  `B ≤ x` lies in a dyadic block `[B 2^k, B 2^{k+1})`, with `k < x/B`. -/
def D_dyadic : Prop :=
  ∀ B x : ℝ, 0 < B → B ≤ x → ∃ k : ℕ, B * 2 ^ k ≤ x ∧ x < B * 2 ^ (k + 1) ∧ (k : ℝ) < x / B

/-- **D_window** (proved).  `J(T) = [x₁ − λ(T), x₂]` is a window of `𝒲₂₄(v)` about `y` at
`v = 1/min(2T, Z)` when `3 ≤ T ≤ Z`, so `D_v^♯ ≤ Dm` gives `ν_{min(2T,Z)}(J(T)) ≤ 12 Dm/T`. -/
def D_window : Prop :=
  ∀ (u y x₁ x₂ T Dm : ℝ), 0 < u → y - 5 * u < x₁ → x₁ ≤ x₂ → x₂ < y + 5 * u →
    x₂ - x₁ ≤ 10 * u → 3 ≤ T → T ≤ u⁻¹ → 0 ≤ Dm → DsharpLe y (min (2 * T) u⁻¹)⁻¹ Dm →
      nu (min (2 * T) u⁻¹) (Icc (x₁ - lam T) x₂) ≤ Dm * (12 / T)

/-- **D_src** (proved; one source).  Either the long bound `hitSum ≤ (1 + ε) ∫_{T₁}` holds, or the
source is short and lies in class `k` (`T_k ≤ Z`, primes `≤ min(2T_k, Z)`, `a ∈ J(T_k)`) with
`hitSum ≤ 10 T_k^{β−1}/log T_k`. -/
def D_src : Prop :=
  ∀ β ε x₀ : ℝ, 1 / 2 ≤ β → β ≤ 1 → 0 < ε → 3 ≤ x₀ → LongProp β ε x₀ → ShortProp β x₀ →
    ∀ (Z x₁ x₂ : ℝ) (D : Finset ℕ), x₀ ≤ Bp Z → 2 * Bp Z ≤ Z → D ∈ (primesUpTo Z).powerset →
      hitSum Z (Icc x₁ x₂) D ≤
          (1 + ε) * ∫ t in srcRange (Bp Z) Z (Icc x₁ x₂) D, 1 / ((t - 1) * log t) ∨
        ∃ k ∈ Finset.range (⌊Z⌋₊ + 1), Tk Z k ≤ Z ∧ (∀ p ∈ D, (p : ℝ) ≤ min (2 * Tk Z k) Z) ∧
          atomPos D ∈ Icc (x₁ - lam (Tk Z k)) x₂ ∧
          hitSum Z (Icc x₁ x₂) D ≤ 10 * Tk Z k ^ (β - 1) / log (Tk Z k)

end E50.CoreD

open E50.CoreD

/- ## Proved: λ facts, dyadic blocks, windows, one source, the assembly -/

namespace E50.CoreD

open MeasureTheory

/-- `D_lam`, proved (the proof of `p_lam` of the Lemma P tasks, `bp_P/q1`, with `tinv` renamed). -/
theorem lam_proof : D_lam := by
  intro x hx
  have hq0 : 0 < exp (-x) := Real.exp_pos _
  have hq1 : exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have ha : 0 < 1 - exp (-x) := by linarith
  have ha1 : 1 - exp (-x) < 1 := by linarith
  have htin : tinv x = 1 / (1 - exp (-x)) := rfl
  have h1 : 1 < tinv x := by rw [htin]; exact (one_lt_div ha).2 ha1
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · unfold lam
    have : 1 - 1 / tinv x = exp (-x) := by rw [htin, one_div_one_div]; ring
    rw [this, Real.log_exp]; ring
  · rw [htin]
    apply one_div_le_one_div_of_le ha
    have := Real.add_one_le_exp (-x)
    linarith
  · rw [htin]
    have hex : exp (-x) = (exp x)⁻¹ := Real.exp_neg x
    have hE := Real.add_one_le_exp x
    have hE0 : 0 < exp x := Real.exp_pos x
    have key : x ≤ (1 + x) * (1 - exp (-x)) := by
      rw [hex]
      have : (1 + x) * (exp x)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hE0]; linarith
      nlinarith
    rw [div_le_iff₀ ha]
    have : (1 / x + 1) * (1 - exp (-x)) = (1 + x) * (1 - exp (-x)) / x := by
      field_simp
    rw [this, le_div_iff₀ hx]
    nlinarith
  · intro t ht
    have ht0 : 0 < t := by linarith
    have hs : 0 < 1 - 1 / t := by
      have : 1 / t < 1 := (div_lt_one ht0).2 ht
      linarith
    have hinv : 1 / (1 - exp (-x)) ≤ t ↔ 1 / t ≤ 1 - exp (-x) := one_div_le ha ht0
    have hinv2 : t ≤ 1 / (1 - exp (-x)) ↔ 1 - exp (-x) ≤ 1 / t := (le_one_div ha ht0).symm
    constructor
    · unfold lam
      rw [htin, hinv, neg_le, Real.le_log_iff_exp_le hs]
      constructor <;> intro h <;> linarith
    · unfold lam
      rw [htin, hinv2, le_neg, Real.log_le_iff_le_exp hs]
      constructor <;> intro h <;> linarith

/-- `D_lam2`, proved (`log` strictly increasing, `log x ≤ x − 1`). -/
theorem lam2_proof : D_lam2 := by
  refine ⟨fun s t hs hst => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · unfold lam
    have h1 : 1 / t < 1 / s := one_div_lt_one_div_of_lt (by linarith) hst
    have h0 : 1 / s < 1 := by rw [div_lt_one (by linarith)]; exact hs
    have := Real.log_lt_log (by linarith : 0 < 1 - 1 / s) (by linarith : 1 - 1 / s < 1 - 1 / t)
    linarith
  · unfold lam
    have h0 : 0 < 1 / t := by positivity
    have h1 : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
    have hpos : 0 < 1 - 1 / t := by linarith
    refine ⟨by have := Real.log_neg hpos (by linarith); linarith, ?_⟩
    have ht1 : 0 < t - 1 := by linarith
    have e : 1 - 1 / t = (t - 1) / t := by field_simp
    have hne : t / (t - 1) ≠ 1 := by
      intro h; rw [div_eq_one_iff_eq ht1.ne'] at h; linarith
    have h3 := Real.log_lt_sub_one_of_pos (by positivity : 0 < t / (t - 1)) hne
    rw [Real.log_div (by linarith) ht1.ne'] at h3
    rw [e, Real.log_div ht1.ne' (by linarith)]
    have e2 : t / (t - 1) - 1 = 1 / (t - 1) := by field_simp; ring
    linarith
  · unfold lam
    have h1 : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
    have hpos : 0 < 1 - 1 / t := by linarith
    have := Real.log_le_sub_one_of_pos hpos
    linarith

theorem lam_anti (hl2 : D_lam2) {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) : lam t ≤ lam s := by
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  · exact (hl2.1 s t hs h).le

/-- `D_dyadic`, proved (`exists_nat_pow_near`, `k < 2^k`). -/
theorem dyadic_proof : D_dyadic := by
  intro B x hB hBx
  have hx1 : 1 ≤ x / B := by rw [le_div_iff₀ hB]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hB] at hn1; linarith
  · rw [div_lt_iff₀ hB] at hn2; linarith
  · have : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    linarith

theorem mertensM_pos (z : ℝ) : 0 < mertensM z := by
  unfold mertensM
  refine Finset.prod_pos fun p hp => ?_
  have := one_le_of_mem_primesUpTo hp
  have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
  linarith

theorem one_le_phiD_of_mem {z : ℝ} {D : Finset ℕ} (hD : D ∈ (primesUpTo z).powerset) :
    1 ≤ phiD D :=
  one_le_phiD D (fun _ hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))

theorem weight_nonneg {z Z : ℝ} {D : Finset ℕ} (hD : D ∈ (primesUpTo z).powerset) :
    0 ≤ mertensM Z / phiD D :=
  div_nonneg (mertensM_nonneg Z) (by linarith [one_le_phiD_of_mem hD])

theorem f_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ 1 / ((t - 1) * log t) := by
  have := Real.log_pos ht
  have : 0 < t - 1 := by linarith
  positivity

theorem integrableOn_f {a b : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t => 1 / ((t - 1) * log t)) (Icc a b) := by
  refine ContinuousOn.integrableOn_Icc ?_
  refine continuousOn_const.div ((continuousOn_id.sub continuousOn_const).mul
    (Real.continuousOn_log.mono ?_)) ?_
  · intro t ht
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ne_of_gt (by linarith [ht.1])
  · intro t ht
    have h1 : 1 < t := by linarith [ht.1]
    have := Real.log_pos h1
    have : 0 < t - 1 := by linarith
    positivity

/-- The one-source integral over any `A ⊆ (1, ∞)` is `≥ 0`. -/
theorem setIntegral_f_nonneg {A : Set ℝ} (hA : A ⊆ Ioi 1) :
    0 ≤ ∫ t in A, 1 / ((t - 1) * log t) :=
  integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hA
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun _ ht => f_nonneg ht)))

/-- `D_window`, proved from `D_lam2` (`1/T ≤ λ(T) < 1/(T − 1) ≤ 3/(2T)`). -/
theorem window_of (hl2 : D_lam2) : D_window := by
  intro u y x₁ x₂ T Dm hu hx₁ hx₁₂ hx₂ hℓ hT hTZ hDm hD
  set m := min (2 * T) u⁻¹ with hm
  have hT0 : 0 < T := by linarith
  have hm2 : m ≤ 2 * T := min_le_left _ _
  have hmZ : m ≤ u⁻¹ := min_le_right _ _
  have hTm : T ≤ m := le_min (by linarith) hTZ
  have hm0 : 0 < m := by linarith
  have hA : T⁻¹ / 2 ≤ m⁻¹ := by
    have := inv_anti₀ hm0 hm2
    rw [mul_inv] at this; linarith
  have hB : m⁻¹ ≤ T⁻¹ := inv_anti₀ hT0 hTm
  have hC : u ≤ m⁻¹ := by
    have := inv_anti₀ hm0 hmZ
    rwa [inv_inv] at this
  have hlU := (hl2.2.1 T (by linarith)).2
  have hlL := hl2.2.2 T (by linarith)
  have hE : 1 / (T - 1) ≤ 3 / 2 * T⁻¹ := by
    rw [div_le_iff₀ (by linarith)]
    have : 3 / 2 * T⁻¹ * (T - 1) = 3 / 2 - 3 / 2 * T⁻¹ := by field_simp
    rw [this]
    have : T⁻¹ ≤ 1 / 3 := by rw [inv_le_comm₀ hT0 (by norm_num)]; linarith
    linarith
  rw [one_div] at hlL
  have hD' := hD (x₁ - lam T) x₂ (Icc (x₁ - lam T) x₂) (by simp [ivls])
    (Icc_subset_Ioo (by linarith) (by linarith)) (by linarith) (by linarith)
  rw [inv_inv] at hD'
  refine hD'.trans (mul_le_mul_of_nonneg_left ?_ hDm)
  rw [div_eq_mul_inv]
  linarith

/-- `T_k ≥ B′` (`2^k ≥ 1`). -/
theorem Bp_le_Tk (Z : ℝ) (hB : 0 ≤ Bp Z) (k : ℕ) : Bp Z ≤ Tk Z k := by
  unfold Tk
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith

/-- `(∀ p ∈ D, p < t) ↔ P⁺(D) < t` for `t > 0`. -/
theorem Pplus_lt_iff {D : Finset ℕ} {t : ℝ} (ht : 0 < t) :
    (∀ p ∈ D, (p : ℝ) < t) ↔ Pplus D < t := by
  constructor
  · intro h
    rcases D.eq_empty_or_nonempty with hD | hD
    · simp [Pplus, hD, ht]
    · obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup D hD id
      unfold Pplus
      rw [hmeq]
      exact h m hm
  · intro h p hp
    have h1 : p ≤ D.sup id := Finset.le_sup (f := id) hp
    have h2 : (p : ℝ) ≤ Pplus D := by unfold Pplus; exact_mod_cast h1
    linarith

/-- `D_T1`, proved from `D_lam`, `D_lam2` (first written as the task `TASK_D_4` and checked with
`verify_D.py`). -/
theorem T1_of (hl : D_lam) (hl2 : D_lam2) : D_T1 := by
  intro Z x₁ x₂ D hB
  refine ⟨fun hx => ⟨?_, ?_⟩, fun hx => ?_⟩
  · intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    have ht1 : 1 < t := lt_trans hB h1
    have hPt := (Pplus_lt_iff (by linarith)).mp h3
    have hlx : lam t ≤ x₂ - atomPos D := by linarith [h4.2]
    have hA := ((hl _ hx).2.2.2.2 t ht1).1.mp hlx
    show max (max (Bp Z) (Pplus D)) (tinv (x₂ - atomPos D)) ≤ t ∧
      t ≤ min Z (if 0 < x₁ - atomPos D then tinv (x₁ - atomPos D) else Z)
    refine ⟨max_le (max_le h1.le hPt.le) hA, le_min h2 ?_⟩
    split_ifs with hc
    · exact ((hl _ hc).2.2.2.2 t ht1).2.mp (by linarith [h4.1])
    · exact h2
  · intro t ht
    obtain ⟨hlo, hhi⟩ := ht
    change max (max (Bp Z) (Pplus D)) (tinv (x₂ - atomPos D)) < t at hlo
    change t < min Z (if 0 < x₁ - atomPos D then tinv (x₁ - atomPos D) else Z) at hhi
    have hBt : Bp Z < t := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlo
    have hPt : Pplus D < t := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlo
    have hAt : tinv (x₂ - atomPos D) < t := lt_of_le_of_lt (le_max_right _ _) hlo
    have ht1 : 1 < t := lt_trans hB hBt
    have htZ : t < Z := lt_of_lt_of_le hhi (min_le_left _ _)
    refine ⟨hBt, htZ.le, (Pplus_lt_iff (by linarith)).mpr hPt, ?_, ?_⟩
    · by_cases hc : 0 < x₁ - atomPos D
      · have h5 : t ≤ tinv (x₁ - atomPos D) := by
          have := lt_of_lt_of_le hhi (min_le_right _ _)
          rw [if_pos hc] at this
          exact this.le
        have := ((hl _ hc).2.2.2.2 t ht1).2.mpr h5
        linarith
      · have := (hl2.2.1 t ht1).1
        linarith
    · have := ((hl _ hx).2.2.2.2 t ht1).1.mpr hAt.le
      linarith
  · ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ht
    obtain ⟨h1, -, -, h4⟩ := ht
    have := (hl2.2.1 t (lt_trans hB h1)).1
    linarith [h4.2]

/-- Primes of a source are `≤ P⁺`. -/
theorem le_Pplus {D : Finset ℕ} {q : ℕ} (hq : q ∈ D) : (q : ℝ) ≤ Pplus D := by
  unfold Pplus
  exact_mod_cast Finset.le_sup (f := id) hq

/-- `hitSum = 0` when `T₁(D′) = ∅`. -/
theorem hitSum_of_empty {Z : ℝ} {B : Set ℝ} {D : Finset ℕ} (h : srcRange (Bp Z) Z B D = ∅) :
    hitSum Z B D = 0 := by
  unfold hitSum
  rw [h]
  simp

/-- `hitSum ≤ Σ_{lo ≤ p ≤ hi} 1/(p − 1)` when `T₁(D′) ⊆ [lo, hi]`. -/
theorem hitSum_le_primeRecip {Z lo hi : ℝ} {B : Set ℝ} {D : Finset ℕ}
    (h : srcRange (Bp Z) Z B D ⊆ Icc lo hi) : hitSum Z B D ≤ primeRecip lo hi := by
  unfold hitSum primeRecip
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    have hpr : p.Prime := Nat.prime_of_mem_primesBelow hp.1
    have hmem := h hp.2
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hmem.1, Nat.le_floor hmem.2⟩, hpr⟩
  · intro p hp _
    have hpr := (Finset.mem_filter.mp hp).2
    have : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    exact div_nonneg zero_le_one (by linarith)

/-- **`D_src` from `D_T1`, `D_lam2`, `D_dyadic`, `D_eBound`.** -/
theorem src_of (hl2 : D_lam2) (hT1 : D_T1) (hdy : D_dyadic) (heB : D_eBound) : D_src := by
  intro β ε x₀ hβ1 hβ2 hε hx₀ hLong hShort Z x₁ x₂ D hBx₀ h2B hD
  have hB1 : 1 < Bp Z := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hSsub : srcRange (Bp Z) Z (Icc x₁ x₂) D ⊆ Ioi 1 := fun t ht => lt_trans hB1 ht.1
  have hint0 := setIntegral_f_nonneg hSsub
  by_cases hx : 0 < x₂ - atomPos D
  · obtain ⟨hsub, hsup⟩ := (hT1 Z x₁ x₂ D hB1).1 hx
    have hlo : Bp Z ≤ loT Z x₂ D := le_trans (le_max_left _ _) (le_max_left _ _)
    have hPlo : Pplus D ≤ loT Z x₂ D := le_trans (le_max_right _ _) (le_max_left _ _)
    have hhiZ : hiT Z x₁ D ≤ Z := min_le_left _ _
    have hhp := hitSum_le_primeRecip hsub
    by_cases hlong : loT Z x₂ D ^ β ≤ hiT Z x₁ D - loT Z x₂ D
    · left
      have h1 := hLong _ _ (by linarith) hlong
      have hlohi : loT Z x₂ D ≤ hiT Z x₁ D := by
        have : 0 ≤ loT Z x₂ D ^ β := Real.rpow_nonneg (by linarith) β
        linarith
      have hSI : srcRange (Bp Z) Z (Icc x₁ x₂) D ⊆ Icc (Bp Z) Z :=
        fun t ht => ⟨ht.1.le, ht.2.1⟩
      have h2 : ∫ t in (loT Z x₂ D)..(hiT Z x₁ D), 1 / ((t - 1) * log t) ≤
          ∫ t in srcRange (Bp Z) Z (Icc x₁ x₂) D, 1 / ((t - 1) * log t) := by
        rw [intervalIntegral.integral_of_le hlohi, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_mono_set ((integrableOn_f hB1).mono_set hSI)
          (ae_restrict_of_ae_restrict_of_subset hSsub
            ((ae_restrict_iff' measurableSet_Ioi).mpr
              (Filter.Eventually.of_forall fun _ ht => f_nonneg ht)))
          (Filter.Eventually.of_forall hsup)
      calc hitSum Z (Icc x₁ x₂) D ≤ primeRecip (loT Z x₂ D) (hiT Z x₁ D) := hhp
        _ ≤ (1 + ε) * ∫ t in (loT Z x₂ D)..(hiT Z x₁ D), 1 / ((t - 1) * log t) := h1
        _ ≤ (1 + ε) * ∫ t in srcRange (Bp Z) Z (Icc x₁ x₂) D, 1 / ((t - 1) * log t) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
    · push Not at hlong
      by_cases hempty :
          (primesUpTo Z).filter (fun p : ℕ => (p : ℝ) ∈ srcRange (Bp Z) Z (Icc x₁ x₂) D) = ∅
      · left
        have : hitSum Z (Icc x₁ x₂) D = 0 := by unfold hitSum; rw [hempty]; simp
        rw [this]
        exact mul_nonneg (by linarith) hint0
      · right
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hpS := (Finset.mem_filter.mp hp).2
        have hpI := hsub hpS
        obtain ⟨k, hk1, hk2, hk3⟩ := hdy (Bp Z) (loT Z x₂ D) (by linarith) hlo
        have hTk : Tk Z k = Bp Z * 2 ^ k := rfl
        have hTkB : Bp Z ≤ Tk Z k := Bp_le_Tk Z (by linarith) k
        have hk2' : loT Z x₂ D < 2 * Tk Z k := by rw [hTk]; rw [pow_succ] at hk2; linarith
        have hloZ : loT Z x₂ D ≤ Z := le_trans hpI.1 (le_trans hpI.2 hhiZ)
        refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.mem_range]
          refine Nat.lt_succ_of_le (Nat.le_floor ?_)
          have : loT Z x₂ D / Bp Z ≤ loT Z x₂ D := div_le_self (by linarith) hB1.le
          linarith
        · rw [hTk]; linarith
        · intro q hq
          have h1 := le_Pplus hq
          have h2 : (q : ℝ) ≤ Z := by
            have := Finset.mem_powerset.mp hD hq
            exact ((mem_primesUpTo hZ0).mp this).2
          exact le_min (by linarith) h2
        · have hp1 : 1 < (p : ℝ) := by linarith [hpI.1]
          have hlp := (hl2.2.1 p hp1).1
          have hlT := lam_anti hl2 (by linarith : 1 < Tk Z k) (show Tk Z k ≤ (p : ℝ) by
            rw [hTk]; linarith [hpI.1])
          obtain ⟨-, -, -, hmem⟩ := hpS
          exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        · calc hitSum Z (Icc x₁ x₂) D ≤ primeRecip (loT Z x₂ D) (hiT Z x₁ D) := hhp
            _ ≤ (1 + 2 * loT Z x₂ D ^ β / log (loT Z x₂ D)) / (loT Z x₂ D - 1) :=
              hShort _ _ (by linarith) (by linarith)
            _ ≤ 10 * Tk Z k ^ (β - 1) / log (Tk Z k) :=
              heB β (Tk Z k) (loT Z x₂ D) hβ1 hβ2 (by linarith) (by rw [hTk]; linarith) hk2'
  · left
    have hS0 := (hT1 Z x₁ x₂ D hB1).2 (not_lt.mp hx)
    rw [hitSum_of_empty hS0]
    exact mul_nonneg (by linarith) hint0

/-- The two prime-counting forms used, from `S_D1` (via `D_long`, `D_short`) and `ShortPNT`. -/
theorem primes_of (hD1 : S_D1) (hlong : D_long) (hshort : D_short) (hS : ShortPNT) :
    ∃ β : ℝ, 1 / 2 ≤ β ∧ β < 4 / 7 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ x₀ : ℝ, 3 ≤ x₀ ∧ LongProp β ε x₀ ∧ ShortProp β x₀ := by
  obtain ⟨β, hβ1, hβ2, H⟩ := hD1 hS
  refine ⟨β, hβ1, hβ2, fun ε hε => ?_⟩
  obtain ⟨x₁, hx₁, hL, -⟩ := H (ε / 2) (by linarith)
  obtain ⟨x₁', hx₁', -, hSh⟩ := H 1 one_pos
  obtain ⟨x₀, hx₀, hLP⟩ := hlong β ε x₁ hβ1 (by linarith) hε hx₁ hL
  refine ⟨max x₀ x₁', le_trans hx₀ (le_max_left _ _),
    fun lo hi hlo h => hLP lo hi (le_trans (le_max_left _ _) hlo) h, ?_⟩
  exact hshort β x₁' hβ1 (by linarith) hx₁' hSh (max x₀ x₁') (le_max_right _ _)
    (le_trans hx₀ (le_max_left _ _))

/-- Membership in the short-source class `k` (`T_k ≤ Z`, primes `≤ min(2T_k, Z)`, `a ∈ J(T_k)`). -/
def inClass (Z x₁ x₂ : ℝ) (k : ℕ) (D : Finset ℕ) : Prop :=
  Tk Z k ≤ Z ∧ (∀ p ∈ D, (p : ℝ) ≤ min (2 * Tk Z k) Z) ∧ atomPos D ∈ Icc (x₁ - lam (Tk Z k)) x₂

/-- `T^{β−1} · 12/T · 10 = 120 T^{β−2}`. -/
theorem G_mul {T β : ℝ} (hT : 0 < T) :
    10 * T ^ (β - 1) / log T * (12 / T) = 120 * T ^ (β - 2) / log T := by
  have h : T ^ (β - 2) = T ^ (β - 1) / T := by
    rw [show β - 2 = (β - 1) - 1 by ring, Real.rpow_sub_one hT.ne']
  rw [h]
  field_simp
  norm_num

/-- **`S_D` from the mid-level statements** (all proved or open leaves). -/
theorem t_D_of_mid (hD1 : S_D1) (hlong : D_long) (hshort : D_short) (hred : D_red)
    (hlev : D_level) (hsrc : D_src) (hwin : D_window) (hlarge : D_large) : S_D := by
  intro hS ε hε
  obtain ⟨β, hβ1, hβ2, HP⟩ := primes_of hD1 hlong hshort hS
  obtain ⟨x₀, hx₀, hLP, hSP⟩ := HP ε hε
  obtain ⟨Z₀, hZ₀, HZ⟩ := hlarge β hβ1 hβ2 ε hε x₀
  refine ⟨Z₀⁻¹, inv_pos.mpr (by linarith), fun u hu huD y x₁ x₂ Φ Dm hx₁ hx₂ hℓ1 hℓ2 hDm hDs => ?_⟩
  have hZ : Z₀ ≤ u⁻¹ := by
    have := (lt_inv_comm₀ hu (by linarith)).mp huD
    linarith
  obtain ⟨hBx₀, h2B, hsum⟩ := HZ u⁻¹ hZ
  have hZ1 : 1 < u⁻¹ := by linarith
  have hlogZ : 0 < log u⁻¹ := Real.log_pos hZ1
  have hB3 : 3 ≤ Bp u⁻¹ := le_trans hx₀ hBx₀
  have hx₁₂ : x₁ ≤ x₂ := by have : 0 < u / 100 := by positivity
                            linarith
  set Z := u⁻¹ with hZdef
  set N := ⌊Z⌋₊ + 1 with hN
  set P := (primesUpTo Z).powerset with hP
  set I := Icc x₁ x₂ with hI
  set G : ℕ → ℝ := fun k => 10 * Tk Z k ^ (β - 1) / log (Tk Z k) with hG
  have hTk3 : ∀ k, 3 ≤ Tk Z k := fun k => le_trans hB3 (Bp_le_Tk Z (by linarith) k)
  have hG0 : ∀ k, 0 ≤ G k := fun k => by
    have h1 : 0 < log (Tk Z k) := Real.log_pos (by linarith [hTk3 k])
    have h2 : 0 ≤ Tk Z k ^ (β - 1) := Real.rpow_nonneg (by linarith [hTk3 k]) _
    positivity
  -- Step 1: reduction to sources
  have h1 := hred Φ Z I hZ1.le
  -- Step 2: one source
  have hper : ∀ D ∈ P, hitSum Z I D ≤
      (1 + ε) * (∫ t in srcRange (Bp Z) Z I D, 1 / ((t - 1) * log t)) +
        ∑ k ∈ Finset.range N, (if inClass Z x₁ x₂ k D then G k else 0) := by
    intro D hD
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, (if inClass Z x₁ x₂ k D then G k else 0) :=
      Finset.sum_nonneg fun k _ => by split_ifs; exacts [hG0 k, le_rfl]
    rcases hsrc β ε x₀ hβ1 (by linarith) hε hx₀ hLP hSP Z x₁ x₂ D hBx₀ h2B hD with
      h | ⟨k, hk, hC1, hC2, hC3, hle⟩
    · linarith
    · have hsingle := Finset.single_le_sum (f := fun k' => if inClass Z x₁ x₂ k' D then G k' else 0)
        (fun k' _ => by split_ifs; exacts [hG0 k', le_rfl]) hk
      have hin : inClass Z x₁ x₂ k D := ⟨hC1, hC2, hC3⟩
      simp only [hin, if_true] at hsingle
      have hint0 := setIntegral_f_nonneg (A := srcRange (Bp Z) Z I D)
        (fun t ht => lt_trans (by linarith) ht.1)
      have : 0 ≤ (1 + ε) * ∫ t in srcRange (Bp Z) Z I D, 1 / ((t - 1) * log t) :=
        mul_nonneg (by linarith) hint0
      linarith
  -- Step 3: sum over sources
  have hswap : ∑ k ∈ Finset.range N, G k * ∑ D ∈ P,
        (if inClass Z x₁ x₂ k D then mertensM Z / phiD D else 0) =
      ∑ D ∈ P, mertensM Z / phiD D *
        ∑ k ∈ Finset.range N, (if inClass Z x₁ x₂ k D then G k else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have h2 : (∑ D ∈ P, if ∃ t ∈ srcRange (Bp Z) Z I D, Φ ≤ phiD D * (t - 1) then
        mertensM Z / phiD D * hitSum Z I D else 0) ≤
      (1 + ε) * potP Φ Z (Bp Z) Z I + ∑ k ∈ Finset.range N, G k * ∑ D ∈ P,
        (if inClass Z x₁ x₂ k D then mertensM Z / phiD D else 0) := by
    rw [hswap]
    unfold potP
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D hD => ?_
    have hw := weight_nonneg (Z := Z) hD
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, (if inClass Z x₁ x₂ k D then G k else 0) :=
      Finset.sum_nonneg fun k _ => by split_ifs; exacts [hG0 k, le_rfl]
    split_ifs with hS
    · have := mul_le_mul_of_nonneg_left (hper D hD) hw
      nlinarith
    · simp only [mul_zero, zero_add]
      exact mul_nonneg hw hnn
  -- Step 4: one class
  have h3 : ∀ k ∈ Finset.range N, G k * (∑ D ∈ P,
      (if inClass Z x₁ x₂ k D then mertensM Z / phiD D else 0)) ≤
        Dm * (120 * Tk Z k ^ (β - 2) / log (Tk Z k)) := by
    intro k _
    have hT0 : 0 < Tk Z k := by linarith [hTk3 k]
    have hlT : 0 < log (Tk Z k) := Real.log_pos (by linarith [hTk3 k])
    have hR0 : 0 ≤ 120 * Tk Z k ^ (β - 2) / log (Tk Z k) := by
      have : 0 ≤ Tk Z k ^ (β - 2) := Real.rpow_nonneg hT0.le _
      positivity
    by_cases hkZ : Tk Z k ≤ Z
    · set z := min (2 * Tk Z k) Z with hz
      have hz1 : 1 ≤ z := le_min (by linarith [hTk3 k]) (by linarith)
      have hzZ : z ≤ Z := min_le_right _ _
      have hle2 := hlev z Z (Icc (x₁ - lam (Tk Z k)) x₂) hz1 hzZ
      have hv1 : u ≤ z⁻¹ := by
        have := inv_anti₀ (by linarith) hzZ
        rwa [hZdef, inv_inv] at this
      have hv2 : z⁻¹ ≤ 1 / (2 * Bp u⁻¹) := by
        rw [one_div]
        exact inv_anti₀ (by linarith) (le_min (by linarith [Bp_le_Tk Z (by linarith) k]) h2B)
      have hle3 := hwin u y x₁ x₂ (Tk Z k) Dm hu hx₁ hx₁₂ hx₂ hℓ2 (hTk3 k) hkZ hDm
        (hDs z⁻¹ hv1 hv2)
      calc G k * (∑ D ∈ P, (if inClass Z x₁ x₂ k D then mertensM Z / phiD D else 0))
          ≤ G k * (Dm * (12 / Tk Z k)) :=
            mul_le_mul_of_nonneg_left (le_trans ?_ (hle2.trans hle3)) (hG0 k)
        _ = Dm * (10 * Tk Z k ^ (β - 1) / log (Tk Z k) * (12 / Tk Z k)) := by
            simp only [hG]; ring
        _ = Dm * (120 * Tk Z k ^ (β - 2) / log (Tk Z k)) := by rw [G_mul hT0]
      refine Finset.sum_le_sum fun D hD => ?_
      by_cases hc : inClass Z x₁ x₂ k D
      · rw [if_pos hc]
        split_ifs with h
        · exact le_rfl
        · exact absurd ⟨hc.2.1, hc.2.2⟩ h
      · rw [if_neg hc]
        split_ifs
        · exact weight_nonneg hD
        · exact le_rfl
    · have : ∑ D ∈ P, (if inClass Z x₁ x₂ k D then mertensM Z / phiD D else 0) = 0 :=
        Finset.sum_eq_zero fun D _ => if_neg fun h => hkZ h.1
      rw [this, mul_zero]
      exact mul_nonneg hDm hR0
  -- Step 5: the total
  have h4 : ∑ k ∈ Finset.range N, G k * (∑ D ∈ P,
      (if inClass Z x₁ x₂ k D then mertensM Z / phiD D else 0)) ≤
        Dm * (ε / (100 * Z * log Z)) := by
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hDm
  have h5 : Dm * (ε / (100 * Z * log Z)) ≤ ε * Dm * (x₂ - x₁) / log Z := by
    have hZu : Z * u = 1 := by rw [hZdef]; field_simp
    have hZ0 : 0 < Z := by linarith
    have key : ε / (100 * Z * log Z) ≤ ε * (x₂ - x₁) / log Z := by
      rw [div_le_div_iff₀ (by positivity) hlogZ]
      have h7 : 1 ≤ 100 * Z * (x₂ - x₁) := by nlinarith
      have h6 : ε * log Z * 1 ≤ ε * log Z * (100 * Z * (x₂ - x₁)) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
      nlinarith [h6]
    calc Dm * (ε / (100 * Z * log Z)) ≤ Dm * (ε * (x₂ - x₁) / log Z) :=
          mul_le_mul_of_nonneg_left key hDm
      _ = ε * Dm * (x₂ - x₁) / log Z := by ring
  linarith

/-- **`S_D` from `S_D1` and the open leaves** (the deliverable): `D_red`, `D_level`, `D_long`,
`D_short`, `D_eBound`, `D_large`; the other statements are proved above (`lam_proof`, `lam2_proof`,
`T1_of`, `dyadic_proof`, `window_of`, `src_of`, `primes_of`). -/
theorem t_D_of_lemmas (hD1 : S_D1) (hred : D_red) (hlev : D_level) (hlong : D_long)
    (hshort : D_short) (heB : D_eBound) (hlarge : D_large) : S_D :=
  t_D_of_mid hD1 hlong hshort hred hlev
    (src_of lam2_proof (T1_of lam_proof lam2_proof) dyadic_proof heB) (window_of lam2_proof) hlarge

/-- **The plug-in for the task files** `TASK_D_1` (`d_red`, `d_level`), `TASK_D_2` (`d_long`,
`d_short`), `TASK_D_3` (`d_eBound`, `d_large`):
`t_D hD1 = t_D_of_tasks hD1 d_red d_level d_long d_short d_eBound d_large`. -/
theorem t_D_of_tasks (hD1 : S_D1) (d_red : D_red) (d_level : D_level) (d_long : D_long)
    (d_short : D_short) (d_eBound : D_eBound) (d_large : D_large) : S_D :=
  t_D_of_lemmas hD1 d_red d_level d_long d_short d_eBound d_large

end E50.CoreD

/-! ## Claim D, level-2 task 1 (proved separately, verified) -/
section ClaimDTask1
/- ## TASK D_1: `D_red`, `D_level` (finite sums over sets of primes; no analysis)

`open scoped Classical` is in force (all `if`s and `filter`s use classical decidability).
Useful facts from the preamble: `mem_primesUpTo (hz : 0 ≤ z) : p ∈ primesUpTo z ↔ p.Prime ∧ (p:ℝ) ≤ z`,
`one_le_phiD`, `mertensM_nonneg`, `hit_identity` (Lemma 2 for one prime), `lam_nonneg`;
`primesUpTo z = Nat.primesBelow (⌊z⌋₊ + 1)`, `Nat.prime_of_mem_primesBelow`.

### `D_red` (statement in words)
For `Z ≥ 1`: `denseMass Φ Z B ≤ Σ_{D′ ⊆ 𝒫_Z} [D′ ∈ 𝒮] (M(Z)/φ(D′)) · hitSum Z B D′`, where `𝒮` is
"`∃ t ∈ srcRange (Bp Z) Z B D′, Φ ≤ φ(D′)(t − 1)`" and `hitSum Z B D′ = Σ 1/(p − 1)` over the primes
`p ≤ Z` with `(p : ℝ) ∈ srcRange (Bp Z) Z B D′`.
Paper proof.  A dense atom `D` (`a_D ∈ B`, some `q ∈ D` with `B′ < q`, `Φ ≤ φ(D)`) is nonempty; put
`m := D.sup id` (its largest prime, `m ∈ D`, `B′ < q ≤ m`) and `D′ := D.erase m`.  Then
`φ(D) = φ(D′)(m − 1)` and `a_D = a_{D′} + λ(m)` (`Finset.prod_erase_mul`, `Finset.sum_erase_add`),
so `m ∈ srcRange (Bp Z) Z B D′` (`B′ < m`, `m ≤ Z`, every `q ∈ D′` is `< m`, `a_{D′} + λ(m) ∈ B`), `D′ ∈ 𝒮`
with witness `t = m`, and `M/φ(D) = (M/φ(D′)) · 1/(m − 1)`.  The map `D ↦ ⟨D.erase m, m⟩` is injective
on dense atoms (`Finset.insert_erase`).  All terms on the right are `≥ 0`.
Suggested route.  (1) RHS `= Σ_{x ∈ P.sigma H} (if 𝒮 x.1 then M/φ(x.1) * (1/(x.2 − 1)) else 0)`, with
`P = (primesUpTo Z).powerset`, `H D′ = (primesUpTo Z).filter (· ∈ srcRange …)` (`Finset.sum_sigma`,
`Finset.mul_sum`, `ite_mul`/`mul_ite` or `split_ifs`).  (2) LHS `= Σ_{D ∈ P.filter dense} M/φ(D)`
(`Finset.sum_filter`).  (3) `Finset.sum_image` (injectivity) or `Finset.sum_nbij'` to rewrite (2) as a
sum over the image of `D ↦ ⟨D.erase (D.sup id), D.sup id⟩`, which is `⊆ P.sigma H`, then
`Finset.sum_le_sum_of_subset_of_nonneg`.  Alternative: Lemma 2 per prime (`hit_identity`) and
`Finset.sum_comm'`.  About 100–150 lines.

### `D_level` (statement in words)
For `1 ≤ z ≤ Z` and any `J`: `Σ_{D ⊆ 𝒫_Z, all p ∈ D ≤ z, a_D ∈ J} M(Z)/φ(D) ≤ ν_z(J)`.
Paper proof.  `𝒫_z ⊆ 𝒫_Z` (`Nat.floor_le_floor`), so `M(Z) = M(z) · ∏_{𝒫_Z \ 𝒫_z}(1 − 1/p) ≤ M(z)`
(`Finset.prod_sdiff`, `Finset.prod_le_one`, factors in `[1/2, 1]`).  A set `D ⊆ 𝒫_Z` of primes `≤ z`
is a subset of `𝒫_z` (`mem_primesUpTo`), so the left side is a sum over `(primesUpTo z).powerset`
(`Finset.sum_subset` with `Finset.powerset_mono`: the terms with `D ⊄ 𝒫_z` vanish) of
`[a_D ∈ J] M(Z)/φ(D) ≤ [a_D ∈ J] M(z)/φ(D)` (`one_le_phiD`).  About 50–80 lines.
-/

lemma tD1_primesUpTo_mono {z Z : ℝ} (h : z ≤ Z) : primesUpTo z ⊆ primesUpTo Z := by
  intro p hp
  unfold primesUpTo at *
  rw [Nat.mem_primesBelow] at *
  exact ⟨lt_of_lt_of_le hp.1 (Nat.succ_le_succ (Nat.floor_le_floor h)), hp.2⟩

lemma tD1_mertens_le {z Z : ℝ} (h : z ≤ Z) : mertensM Z ≤ mertensM z := by
  unfold mertensM
  rw [← Finset.prod_sdiff (tD1_primesUpTo_mono h)]
  have h1 : ∏ p ∈ primesUpTo Z \ primesUpTo z, (1 - 1 / (p : ℝ)) ≤ 1 := by
    refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
    · have := one_le_of_mem_primesUpTo (Finset.mem_sdiff.mp hp).1
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · have := one_le_of_mem_primesUpTo (Finset.mem_sdiff.mp hp).1
      have : 0 < 1 / (p : ℝ) := by positivity
      linarith
  have h2 : 0 ≤ ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ)) := mertensM_nonneg z
  nlinarith

theorem d_level : D_level := by
  intro z Z J hz hzZ
  have hZ : 0 ≤ Z := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hM := tD1_mertens_le hzZ
  rw [← Finset.sum_subset (Finset.powerset_mono.mpr (tD1_primesUpTo_mono hzZ))]
  · unfold nu
    refine Finset.sum_le_sum fun D hD => ?_
    have h1 : 1 ≤ phiD D :=
      one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
    have h0 : 0 ≤ mertensM z / phiD D := div_nonneg (mertensM_nonneg z) (by linarith)
    split_ifs with h3 h4 h4
    · exact div_le_div_of_nonneg_right hM (by linarith)
    · exact absurd h3.2 h4
    · exact h0
    · exact le_refl 0
  · intro D hD hnot
    rw [if_neg]
    rintro ⟨h, -⟩
    apply hnot
    rw [Finset.mem_powerset] at *
    intro p hp
    exact (mem_primesUpTo hz0).mpr ⟨(mem_primesUpTo hZ).mp (hD hp) |>.1, h p hp⟩

lemma tD1_mem_sup {Z : ℝ} (hZ : 1 ≤ Z) {D : Finset ℕ} (hD : D ∈ (primesUpTo Z).powerset)
    (hne : D.Nonempty) :
    D.sup id ∈ D ∧ (D.sup id).Prime ∧ ((D.sup id : ℕ) : ℝ) ≤ Z := by
  obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup D hne id
  have hmD : D.sup id ∈ D := by rw [hmeq]; exact hm
  have := (mem_primesUpTo (by linarith)).mp (Finset.mem_powerset.mp hD hmD)
  exact ⟨hmD, this.1, this.2⟩

theorem d_red : D_red := by
  intro Φ Z B hZ
  have hZ0 : 0 ≤ Z := by linarith
  set P := (primesUpTo Z).powerset with hP
  let S : Finset ℕ → Prop := fun D => ∃ t ∈ srcRange (Bp Z) Z B D, Φ ≤ phiD D * (t - 1)
  let H : Finset ℕ → Finset ℕ := fun D =>
    (primesUpTo Z).filter (fun p : ℕ => (p : ℝ) ∈ srcRange (Bp Z) Z B D)
  let G : (Σ _ : Finset ℕ, ℕ) → ℝ := fun x =>
    if S x.1 then mertensM Z / phiD x.1 * (1 / ((x.2 : ℝ) - 1)) else 0
  have hphi : ∀ D ∈ P, 1 ≤ phiD D := fun D hD =>
    one_le_phiD D (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_powerset.mp hD hp))
  have hGnn : ∀ x ∈ P.sigma H, 0 ≤ G x := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    have h1 := hphi _ hx.1
    have h2 : (2 : ℝ) ≤ x.2 := by
      have := one_le_of_mem_primesUpTo (Finset.mem_filter.mp hx.2).1
      exact this
    simp only [G]
    split_ifs
    · have := mertensM_nonneg Z
      have : 0 < (x.2 : ℝ) - 1 := by linarith
      positivity
    · exact le_refl 0
  have hR : ∑ D ∈ P, (if S D then mertensM Z / phiD D * hitSum Z B D else 0)
      = ∑ x ∈ P.sigma H, G x := by
    rw [show ∑ x ∈ P.sigma H, G x = ∑ D ∈ P, ∑ p ∈ H D, G ⟨D, p⟩ from
      (Finset.sum_sigma' P H (fun D p => G ⟨D, p⟩)).symm]
    refine Finset.sum_congr rfl fun D _ => ?_
    simp only [G, hitSum, H]
    split_ifs
    · rw [Finset.mul_sum]
    · simp
  rw [hR]
  unfold denseMass
  rw [← Finset.sum_filter]
  let i : Finset ℕ → (Σ _ : Finset ℕ, ℕ) := fun D => ⟨D.erase (D.sup id), D.sup id⟩
  have hdense : ∀ D ∈ P.filter (fun D => atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D),
      D.Nonempty := by
    intro D hD
    obtain ⟨q, hq, -⟩ := (Finset.mem_filter.mp hD).2.2.1
    exact ⟨q, hq⟩
  have key : ∀ D ∈ P.filter (fun D => atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D),
      i D ∈ P.sigma H ∧ G (i D) = mertensM Z / phiD D := by
    intro D hD
    obtain ⟨hDP, hB, ⟨q, hq, hqB⟩, hΦ⟩ := Finset.mem_filter.mp hD
    obtain ⟨hmD, hmp, hmZ⟩ := tD1_mem_sup hZ hDP (hdense D hD)
    set m := D.sup id with hm
    have hqm : q ≤ m := Finset.le_sup (f := id) hq
    have hqmR : (q : ℝ) ≤ m := by exact_mod_cast hqm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hmp.two_le
    have hphiD : phiD D = phiD (D.erase m) * ((m : ℝ) - 1) := by
      unfold phiD; rw [Finset.prod_erase_mul _ _ hmD]
    have haD : atomPos D = atomPos (D.erase m) + lam m := by
      unfold atomPos; rw [Finset.sum_erase_add _ _ hmD]
    have hsub : D.erase m ⊆ primesUpTo Z := (Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hDP)
    have hsrc : (m : ℝ) ∈ srcRange (Bp Z) Z B (D.erase m) := by
      refine ⟨by linarith, hmZ, fun p hp => ?_, by rw [← haD]; exact hB⟩
      have hpm : p ≤ m := Finset.le_sup (f := id) (Finset.mem_of_mem_erase hp)
      have hne : p ≠ m := Finset.ne_of_mem_erase hp
      exact_mod_cast lt_of_le_of_ne hpm hne
    have hS : S (D.erase m) := ⟨m, hsrc, by rw [← hphiD]; exact hΦ⟩
    have hmP : m ∈ primesUpTo Z := (mem_primesUpTo hZ0).mpr ⟨hmp, hmZ⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_sigma]
      exact ⟨Finset.mem_powerset.mpr hsub, Finset.mem_filter.mpr ⟨hmP, hsrc⟩⟩
    · have h1 := hphi _ (Finset.mem_powerset.mpr hsub)
      have : 0 < (m : ℝ) - 1 := by linarith
      simp only [G, i]
      rw [← hm, if_pos hS, hphiD]
      field_simp
  have hinj : Set.InjOn i ↑(P.filter (fun D => atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D)) := by
    intro D hD E hE hDE
    have hD' := hdense D hD
    have hE' := hdense E hE
    simp only [i] at hDE
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hDE
    have h2' := eq_of_heq h2
    rw [h2'] at h1
    have a1 := Finset.insert_erase (tD1_mem_sup hZ (Finset.mem_filter.mp hD).1 hD').1
    have a2 := Finset.insert_erase (tD1_mem_sup hZ (Finset.mem_filter.mp hE).1 hE').1
    rw [← a1, ← a2, h2', h1]
  calc ∑ D ∈ P.filter (fun D => atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D),
        mertensM Z / phiD D
      = ∑ D ∈ P.filter (fun D => atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D),
        G (i D) := Finset.sum_congr rfl fun D hD => (key D hD).2.symm
    _ = ∑ x ∈ (P.filter (fun D => atomPos D ∈ B ∧ (∃ p ∈ D, Bp Z < (p : ℝ)) ∧ Φ ≤ phiD D)).image i, G x :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ P.sigma H, G x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => hGnn x hx)
        intro x hx
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hx
        exact (key D hD).1
end ClaimDTask1

/-! ## Claim D, level-2 task 2 (proved separately, verified) -/
section ClaimDTask2
/- ## TASK D_2: `D_long`, `D_short` (primes in intervals with a closed lower end, from `S_D1`)

`primeRecip lo hi = Σ_{p prime, ⌈lo⌉₊ ≤ p ≤ ⌊hi⌋₊} 1/(p − 1)`;  `D1long β ε x₁`, `D1short β ε x₁` are
the two clauses of `S_D1` (sums over `Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊`, open at `lo`).  `f t = 1/((t − 1) log t)`.
Common step (both lemmas): `Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ ⊆ insert ⌈lo⌉₊ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊)`
(`n ≥ ⌈lo⌉₊ ≥ ⌊lo⌋₊`, `Nat.floor_le_ceil`; if `n ≠ ⌈lo⌉₊` then `n > ⌊lo⌋₊`), and for `lo > 1` every
`p ≥ ⌈lo⌉₊` has `1/(p − 1) ≤ 1/(lo − 1)` (`Nat.le_ceil`).  Prove this once as a `tD2_` helper.

### `D_short` (statement in words)
Given `D1short β 1 x₁` (at most `(1+1) lo^β/log lo` primes in `(lo, lo + lo^β]` for `lo ≥ x₁`):
for `lo ≥ x₀ ≥ max(x₁, 3)` and `hi ≤ lo + lo^β`, `primeRecip lo hi ≤ (1 + 2lo^β/log lo)/(lo − 1)`.
Proof.  Each term is `≤ 1/(lo − 1)`, so `primeRecip ≤ card · 1/(lo − 1)` (`Finset.sum_le_card_nsmul`
or `Finset.sum_le_sum` + `Finset.sum_const`); the filtered `Icc ⌈lo⌉₊ ⌊hi⌋₊` is inside
`insert ⌈lo⌉₊ (filtered Ioc ⌊lo⌋₊ ⌊lo + lo^β⌋₊)` (`Nat.floor_le_floor`), whose card is
`≤ 1 + card(…)` (`Finset.card_insert_le`, `Finset.card_le_card`, `Finset.filter_subset_filter`).
About 50–80 lines.

### `D_long` (statement in words)
Given `D1long β (ε/2) x₁` (`1/2 ≤ β < 1`, `ε > 0`, `x₁ ≥ 2`): there is `x₀ ≥ 3` such that for
`lo ≥ x₀`, `hi − lo ≥ lo^β`: `primeRecip lo hi ≤ (1 + ε) ∫_{lo}^{hi} f`.
Proof.  `primeRecip lo hi ≤ 1/(lo − 1) + Σ_{Ioc ⌊lo⌋ ⌊hi⌋} ≤ 1/(lo − 1) + (1 + ε/2) ∫_{lo}^{hi} f`
(common step, `Finset.sum_insert_le`-type bound or `Finset.sum_le_sum_of_subset_of_nonneg` and
`Finset.sum_insert`).  It remains `1/(lo − 1) ≤ (ε/2) ∫_{lo}^{hi} f` for large `lo`:
* `f` is antitone on `(1, ∞)` (`(t − 1) log t` increasing and positive);
* `∫_{lo}^{hi} f ≥ ∫_{lo}^{lo + lo^β} f ≥ lo^β · f(lo + lo^β) ≥ lo^β · f(2lo) ≥ lo^β/(2lo · log(2lo))`
  (`intervalIntegral.integral_mono_interval` or `intervalIntegral.integral_interval_sub_left` with
  `f ≥ 0`; `intervalIntegral.integral_mono_on` against the constant `f(lo + lo^β)`,
  `intervalIntegral.integral_const`; `lo^β ≤ lo` from `Real.rpow_le_rpow_of_exponent_le`, `lo ≥ 1`);
  integrability: `ContinuousOn.intervalIntegrable` (`Real.continuousOn_log`);
* so it suffices that `4 lo log(2lo) ≤ ε lo^β (lo − 1)`, which follows from `lo − 1 ≥ lo/2`,
  `lo^β ≥ lo^{1/2}` and `8 log(2lo) ≤ ε lo^{1/2}`, true for `lo ≥ x₀` with e.g.
  `x₀ = max(x₁, 3, (64/ε)^4 + 2)`: `log(2lo) ≤ 4 (2lo)^{1/4} ≤ 8 lo^{1/4}` (`Real.log_le_rpow_div` with
  exponent `1/4`; `2^{1/4} ≤ 2`) and `lo^{1/4} ≥ 64/ε`.
About 120–180 lines.
-/

theorem tD2_common (lo hi : ℝ) (hlo : 1 < lo) :
    primeRecip lo hi ≤ 1 / (lo - 1) +
      ∑ p ∈ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) := by
  unfold primeRecip
  have hc : lo ≤ (⌈lo⌉₊ : ℝ) := Nat.le_ceil lo
  have hsub : (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime ⊆
      insert ⌈lo⌉₊ ((Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc] at hp ⊢
    by_cases h : p = ⌈lo⌉₊
    · exact Or.inl h
    · right
      refine ⟨⟨?_, hp.1.2⟩, hp.2⟩
      have := Nat.floor_le_ceil lo
      omega
  have hnn : ∀ p ∈ insert ⌈lo⌉₊ ((Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime),
      0 ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    rw [Finset.mem_insert] at hp
    apply div_nonneg zero_le_one
    rcases hp with rfl | hp
    · linarith
    · have := (Finset.mem_filter.1 hp).2.two_le
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      linarith
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p hp _ => hnn p hp)
  refine h1.trans ?_
  by_cases hm : ⌈lo⌉₊ ∈ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime
  · rw [Finset.insert_eq_of_mem hm]
    have : (0 : ℝ) ≤ 1 / (lo - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  · rw [Finset.sum_insert hm]
    have : (1 : ℝ) / ((⌈lo⌉₊ : ℝ) - 1) ≤ 1 / (lo - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

theorem tD2_key (ε lo β : ℝ) (hε : 0 < ε) (hb : 1 / 2 ≤ β) (hlo : 3 ≤ lo)
    (hx : (40 / ε) ^ 4 ≤ lo) :
    4 * lo * log (2 * lo) ≤ ε * lo ^ β * (lo - 1) := by
  have hlo1 : (1 : ℝ) ≤ lo := by linarith
  have hlo0 : 0 < lo := by linarith
  set q : ℝ := lo ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hlo0 _
  have hq4 : q ^ 4 = lo := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hlo0.le]; norm_num
  have hqa : 40 / ε ≤ q := by
    by_contra h
    push_neg at h
    have := pow_lt_pow_left₀ h hq0.le (by norm_num : (4:ℕ) ≠ 0)
    rw [hq4] at this; linarith
  have hqq : lo ^ (1 / 2 : ℝ) = q * q := by
    rw [hq, ← Real.rpow_add hlo0]; norm_num
  have hhalf : lo ^ (1 / 2 : ℝ) ≤ lo ^ β :=
    Real.rpow_le_rpow_of_exponent_le hlo1 hb
  have hlog1 : log lo ≤ 4 * q := by
    have := Real.log_le_rpow_div hlo0.le (by norm_num : (0:ℝ) < 1 / 4) 
    rw [hq]; linarith [this, show lo ^ (1/4:ℝ) / (1/4) = 4 * lo ^ (1/4:ℝ) by ring]
  have hlog2 : log (2 * lo) ≤ 5 * q := by
    rw [Real.log_mul (by norm_num) hlo0.ne']
    have h2 : log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hq1 : 1 ≤ q := by
      have := Real.one_le_rpow hlo1 (by norm_num : (0:ℝ) ≤ 1 / 4); rw [hq]; exact this
    linarith
  have hq2 : 40 ≤ ε * q := by
    have := mul_le_mul_of_nonneg_left hqa hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hlog0 : 0 ≤ log (2 * lo) := Real.log_nonneg (by linarith)
  calc 4 * lo * log (2 * lo) ≤ 4 * lo * (5 * q) := by gcongr
    _ = 20 * lo * q := by ring
    _ ≤ (ε * (q * q)) * (lo / 2) := by
        have : 40 * q ≤ ε * q * q := by nlinarith
        nlinarith
    _ ≤ ε * lo ^ β * (lo - 1) := by
        rw [← hqq]
        have h3 : lo / 2 ≤ lo - 1 := by linarith
        have h4 : 0 ≤ ε * lo ^ (1/2:ℝ) := by positivity
        calc ε * lo ^ (1/2:ℝ) * (lo / 2) ≤ ε * lo ^ β * (lo / 2) := by gcongr
          _ ≤ ε * lo ^ β * (lo - 1) := by gcongr

theorem tD2_integral (lo hi β : ℝ) (hlo : 3 ≤ lo) (hb : 1 / 2 ≤ β) (hβ : β < 1)
    (hh : lo ^ β ≤ hi - lo) :
    lo ^ β * (1 / (2 * lo * log (2 * lo))) ≤ ∫ t in lo..hi, 1 / ((t - 1) * log t) := by
  have hlo0 : 0 < lo := by linarith
  have hp : 0 < lo ^ β := Real.rpow_pos_of_pos hlo0 _
  have hle : lo ^ β ≤ lo := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ lo) hβ.le
    simpa using this
  set m := lo + lo ^ β with hm
  have hmh : m ≤ hi := by linarith
  have hcont : ContinuousOn (fun t : ℝ => 1 / ((t - 1) * log t)) (Set.Ici lo) := by
    apply ContinuousOn.div continuousOn_const
    · exact ((continuousOn_id.sub continuousOn_const).mul
        (Real.continuousOn_log.mono (fun t ht => by
          simp only [Set.mem_Ici] at ht; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; intro h; linarith)))
    · intro t ht
      simp only [Set.mem_Ici] at ht
      have : 0 < log t := Real.log_pos (by linarith)
      exact mul_ne_zero (by linarith) this.ne'
  have hint : ∀ a b, lo ≤ a → lo ≤ b →
      IntervalIntegrable (fun t : ℝ => 1 / ((t - 1) * log t)) MeasureTheory.volume a b := by
    intro a b ha hb'
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro t ht
    rw [Set.uIcc_eq_union] at ht
    simp only [Set.mem_Ici]
    rcases ht with ht | ht
    · exact ha.trans ht.1
    · exact hb'.trans ht.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint lo m le_rfl (by linarith))
    (hint m hi (by linarith) (by linarith))
  have h2 : 0 ≤ ∫ t in m..hi, 1 / ((t - 1) * log t) := by
    apply intervalIntegral.integral_nonneg hmh
    intro t ht
    have : 0 < log t := Real.log_pos (by linarith [ht.1])
    have : 0 < t - 1 := by linarith [ht.1]
    positivity
  have h1 : lo ^ β * (1 / (2 * lo * log (2 * lo))) ≤ ∫ t in lo..m, 1 / ((t - 1) * log t) := by
    have := intervalIntegral.integral_mono_on (a := lo) (b := m) (by linarith)
      (intervalIntegrable_const (c := 1 / (2 * lo * log (2 * lo))))
      (hint lo m le_rfl (by linarith)) (f := fun _ => 1 / (2 * lo * log (2 * lo)))
      (g := fun t : ℝ => 1 / ((t - 1) * log t)) (by
        intro t ht
        have ht1 := ht.1; have ht2 := ht.2
        have hl : 0 < log t := Real.log_pos (by linarith)
        have hl2 : log t ≤ log (2 * lo) := Real.log_le_log (by linarith) (by linarith)
        have : 0 < t - 1 := by linarith
        apply one_div_le_one_div_of_le (by positivity)
        have : (t - 1) ≤ 2 * lo := by linarith
        exact mul_le_mul this hl2 hl.le (by linarith))
    rw [intervalIntegral.integral_const] at this
    simp only [smul_eq_mul] at this
    have e : m - lo = lo ^ β := by rw [hm]; ring
    rw [e] at this; exact this
  linarith

theorem tD2_long_bound (lo hi β ε : ℝ) (hε : 0 < ε) (hb : 1 / 2 ≤ β) (hβ : β < 1)
    (hlo : 3 ≤ lo) (hx : (40 / ε) ^ 4 ≤ lo) (hh : lo ^ β ≤ hi - lo) :
    1 / (lo - 1) ≤ (ε / 2) * ∫ t in lo..hi, 1 / ((t - 1) * log t) := by
  have hI := tD2_integral lo hi β hlo hb hβ hh
  have hk := tD2_key ε lo β hε hb hlo hx
  have hlo0 : 0 < lo := by linarith
  have hl : 0 < log (2 * lo) := Real.log_pos (by linarith)
  have hp : 0 < lo ^ β := Real.rpow_pos_of_pos hlo0 _
  have hlo1 : 0 < lo - 1 := by linarith
  have : 1 / (lo - 1) ≤ (ε / 2) * (lo ^ β * (1 / (2 * lo * log (2 * lo)))) := by
    rw [div_le_iff₀ hlo1]
    have e : (ε / 2) * (lo ^ β * (1 / (2 * lo * log (2 * lo)))) * (lo - 1)
        = ε * lo ^ β * (lo - 1) / (4 * lo * log (2 * lo)) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  exact this.trans (by gcongr)

theorem d_long : D_long := by
  intro β ε x₁ hb hβ hε hx₁ hD
  refine ⟨max (max x₁ 3) ((40 / ε) ^ 4), le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro lo hi hlo hh
  have h1 : x₁ ≤ lo := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hlo
  have h3 : 3 ≤ lo := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hlo
  have h40 : (40 / ε) ^ 4 ≤ lo := (le_max_right _ _).trans hlo
  have hc := tD2_common lo hi (by linarith)
  have hS := hD lo hi h1 hh
  have hL := tD2_long_bound lo hi β ε hε hb hβ h3 h40 hh
  nlinarith

theorem d_short : D_short := by
  intro β x₁ hb hβ hx₁ hD x₀ hx h3 lo hi hlo hhi
  have hlo1 : 1 < lo := by linarith
  have hlogp : 0 < log lo := Real.log_pos hlo1
  have hlo' : (0 : ℝ) < lo - 1 := by linarith
  have hlop : 0 < lo ^ β := Real.rpow_pos_of_pos (by linarith) _
  have hc : lo ≤ (⌈lo⌉₊ : ℝ) := Nat.le_ceil lo
  set s := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime with hs
  have hsub : s ⊆ insert ⌈lo⌉₊
      ((Finset.Ioc ⌊lo⌋₊ ⌊lo + lo ^ β⌋₊).filter Nat.Prime) := by
    intro p hp
    simp only [hs, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc] at hp ⊢
    by_cases h : p = ⌈lo⌉₊
    · exact Or.inl h
    · right
      have := Nat.floor_le_ceil lo
      have h2 : ⌊hi⌋₊ ≤ ⌊lo + lo ^ β⌋₊ := Nat.floor_le_floor hhi
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hcard : (s.card : ℝ) ≤ 1 + 2 * lo ^ β / log lo := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 := hD lo (by linarith)
    have : (s.card : ℝ) ≤ 1 + (((Finset.Ioc ⌊lo⌋₊ ⌊lo + lo ^ β⌋₊).filter Nat.Prime).card : ℝ) := by
      have := h1; rw [add_comm]; exact_mod_cast h1
    have e : (1 + 1) * lo ^ β / log lo = 2 * lo ^ β / log lo := by norm_num
    linarith
  unfold primeRecip
  have hterm : ∀ p ∈ s, (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / (lo - 1) := by
    intro p hp
    have : ⌈lo⌉₊ ≤ p := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1
    have : (⌈lo⌉₊ : ℝ) ≤ p := by exact_mod_cast this
    exact one_div_le_one_div_of_le hlo' (by linarith)
  have := Finset.sum_le_card_nsmul s _ _ hterm
  refine this.trans ?_
  rw [nsmul_eq_mul, div_eq_mul_one_div (1 + 2 * lo ^ β / log lo)]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)
end ClaimDTask2

/-! ## Claim D, level-2 task 3 (proved separately, verified) -/
section ClaimDTask3
/- ## TASK D_3: `D_eBound`, `D_large` (real powers and logarithms; one limit)

`Bp Z = Z ^ (0.7 : ℝ)`, `Tk Z k = Bp Z * 2 ^ k` (`k : ℕ`, `2 ^ k : ℝ` a monoid power), `x ^ (s : ℝ)` is
`Real.rpow`.

### `D_eBound` (statement in words)
For `1/2 ≤ β ≤ 1`, `3 ≤ T ≤ lo < 2T`: `(1 + 2lo^β/log lo)/(lo − 1) ≤ 10 T^{β−1}/log T`.
Proof.  `0 < log T ≤ log lo` (`Real.log_le_log`); `lo^β ≤ (2T)^β = 2^β T^β ≤ 2 T^β`
(`Real.rpow_le_rpow`, `Real.mul_rpow`, `Real.rpow_le_rpow_of_exponent_le` for `2^β ≤ 2^1`);
`log T ≤ 2 T^{1/2} ≤ 2 T^β` (`Real.log_le_rpow_div` with exponent `1/2`;
`Real.rpow_le_rpow_of_exponent_le`, `T ≥ 1`), so `1 ≤ 2T^β/log T` and the numerator is
`≤ 6T^β/log T`; `lo − 1 ≥ T − 1 ≥ 2T/3`.  Hence the left side is `≤ 9 T^β/(T log T) =
9 T^{β−1}/log T` (`Real.rpow_sub_one`: `T^{β−1} = T^β/T`).  Clear denominators with `div_le_div_iff₀`.
About 50–80 lines.

### `D_large` (statement in words)
For `1/2 ≤ β < 4/7`, `ε > 0`, any `x₀`, there is `Z₀ > 1` such that for `Z ≥ Z₀`: `x₀ ≤ B′`, `2B′ ≤ Z`
and `Σ_{k < ⌊Z⌋₊+1} 120 T_k^{β−2}/log T_k ≤ ε/(100 Z log Z)` (`B′ = Z^{0.7}`, `T_k = B′2^k`).
Proof.  Let `c := 0.4 − 0.7β > 0`, `r := 2^{β−2} ≤ 1/2`.
1. `T_k^{β−2} = B′^{β−2} · r^k` (`Real.mul_rpow`; `(2^k)^{β−2} = (2^{β−2})^k` by `← Real.rpow_natCast`,
   `← Real.rpow_mul`, `mul_comm`, `Real.rpow_mul`); `log T_k ≥ log B′ = 0.7 log Z > 0`
   (`Real.log_le_log`, `Real.log_rpow`).
2. `Σ_{k<n} r^k ≤ 1/(1 − r) ≤ 2` (`geom_sum_Ico_le_of_lt_one` with `Finset.range_eq_Ico`, or
   `geom_sum_eq`).  So the sum is `≤ 240 B′^{β−2}/(0.7 log Z)`.
3. `Z · B′^{β−2} = Z^{1 + 0.7(β−2)} = Z^{−c}` (`Real.rpow_mul`, `Real.rpow_add`, `Real.rpow_one`), so the
   claim follows from `Z^{−c} ≤ 0.7 ε/24000`.
4. Eventually (`Filter.eventually_atTop`): `Z^{−c} ≤ 0.7ε/24000` (`tendsto_rpow_neg_atTop`,
   `Filter.Tendsto.eventually_le_const`/`Filter.Tendsto.eventually` with `Iic`), `x₀ ≤ Z^{0.7}`
   (`tendsto_rpow_atTop`, `Filter.tendsto_atTop.mp`), `2 ≤ Z^{0.3}` (same; then
   `2 Z^{0.7} ≤ Z^{0.3} Z^{0.7} = Z`, `Real.rpow_add`).  Take `Z₀` = max of the three thresholds and 2.
About 120–180 lines.
-/

lemma tD3_term (β Z : ℝ) (hβ : β ≤ 1) (hZ : 1 < Z) (k : ℕ) :
    120 * Tk Z k ^ (β - 2) / log (Tk Z k) ≤
      (120 * Bp Z ^ (β - 2) / (0.7 * log Z)) * (2 ^ (β - 2)) ^ k := by
  have hZ0 : 0 < Z := by linarith
  have hB1 : 1 < Bp Z := Real.one_lt_rpow hZ (by norm_num)
  have hB0 : 0 < Bp Z := by linarith
  have h2k : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hTk : Tk Z k = Bp Z * 2 ^ k := rfl
  have hlogB : log (Bp Z) = 0.7 * log Z := by
    unfold Bp; rw [Real.log_rpow hZ0]
  have hLZ : 0 < log Z := Real.log_pos hZ
  have hlogT : 0.7 * log Z ≤ log (Tk Z k) := by
    rw [← hlogB]
    apply Real.log_le_log hB0
    rw [hTk]; nlinarith
  have hpow : Tk Z k ^ (β - 2) = Bp Z ^ (β - 2) * (2 ^ (β - 2)) ^ k := by
    rw [hTk, Real.mul_rpow hB0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (k:ℝ), mul_comm]
  rw [hpow]
  have hBp : 0 < Bp Z ^ (β - 2) := Real.rpow_pos_of_pos hB0 _
  have hr : 0 < (2:ℝ) ^ (β - 2) := by positivity
  have hrk : 0 < ((2:ℝ) ^ (β - 2)) ^ k := by positivity
  calc 120 * (Bp Z ^ (β - 2) * (2 ^ (β - 2)) ^ k) / log (Tk Z k)
      = (120 * Bp Z ^ (β - 2) * (2 ^ (β - 2)) ^ k) / log (Tk Z k) := by ring
    _ ≤ (120 * Bp Z ^ (β - 2) * (2 ^ (β - 2)) ^ k) / (0.7 * log Z) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hlogT
    _ = _ := by ring

lemma tD3_sum (β Z : ℝ) (hβ : β ≤ 1) (hZ : 1 < Z) (n : ℕ) :
    ∑ k ∈ Finset.range n, 120 * Tk Z k ^ (β - 2) / log (Tk Z k) ≤
      240 * Bp Z ^ (β - 2) / (0.7 * log Z) := by
  have hZ0 : 0 < Z := by linarith
  have hB0 : 0 < Bp Z := Real.rpow_pos_of_pos hZ0 _
  have hLZ : 0 < log Z := Real.log_pos hZ
  have hr0 : (0:ℝ) ≤ 2 ^ (β - 2) := by positivity
  have hr1 : (2:ℝ) ^ (β - 2) ≤ 1 / 2 := by
    have : (2:ℝ) ^ (β - 2) ≤ 2 ^ (-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at this; linarith
  calc ∑ k ∈ Finset.range n, 120 * Tk Z k ^ (β - 2) / log (Tk Z k)
      ≤ ∑ k ∈ Finset.range n, (120 * Bp Z ^ (β - 2) / (0.7 * log Z)) * (2 ^ (β - 2)) ^ k :=
        Finset.sum_le_sum (fun k _ => tD3_term β Z hβ hZ k)
    _ = (120 * Bp Z ^ (β - 2) / (0.7 * log Z)) * ∑ k ∈ Finset.range n, (2 ^ (β - 2)) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (120 * Bp Z ^ (β - 2) / (0.7 * log Z)) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := geom_sum_Ico_le_of_lt_one (x := (2:ℝ) ^ (β - 2)) (m := 0) (n := n) hr0
          (by linarith)
        rw [← Finset.range_eq_Ico] at this
        have h12 : 1 / (1 - (2:ℝ) ^ (β - 2)) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have h13 : (2 ^ (β - 2) : ℝ) ^ 0 / (1 - 2 ^ (β - 2)) ≤ 2 := by simpa using h12
        linarith
    _ = _ := by ring

theorem d_eBound : D_eBound := by
  intro β T lo hβ1 hβ2 hT hTlo hlo
  have hT0 : (0:ℝ) < T := by linarith
  have hL : 0 < log T := Real.log_pos (by linarith)
  have hLlo : log T ≤ log lo := Real.log_le_log hT0 hTlo
  have hlo0 : (0:ℝ) < lo := by linarith
  have hTb : 0 < T ^ β := Real.rpow_pos_of_pos hT0 β
  have h1 : lo ^ β ≤ 2 * T ^ β := by
    calc lo ^ β ≤ (2 * T) ^ β := Real.rpow_le_rpow hlo0.le hlo.le (by linarith)
      _ = 2 ^ β * T ^ β := Real.mul_rpow (by norm_num) hT0.le
      _ ≤ 2 * T ^ β := by
        have : (2:ℝ) ^ β ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ2
        rw [Real.rpow_one] at this
        nlinarith
  have h2 : log T ≤ 2 * T ^ β := by
    have := Real.log_le_rpow_div hT0.le (show (0:ℝ) < 1/2 by norm_num)
    have h3 : T ^ ((1:ℝ)/2) ≤ T ^ β := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
    have : log T ≤ T ^ ((1:ℝ)/2) / (1/2) := this
    rw [div_div_eq_mul_div, div_one] at this
    nlinarith
  have h4 : 2 * lo ^ β / log lo ≤ 4 * T ^ β / log T := by
    have : 2 * lo ^ β / log lo ≤ 2 * lo ^ β / log T :=
      div_le_div_of_nonneg_left (by positivity) hL hLlo
    refine this.trans ?_
    apply div_le_div_of_nonneg_right _ hL.le
    linarith
  have h5 : 1 ≤ 2 * T ^ β / log T := by rw [le_div_iff₀ hL]; linarith
  have h6 : 1 + 2 * lo ^ β / log lo ≤ 6 * T ^ β / log T := by
    have : 6 * T ^ β / log T = 2 * T ^ β / log T + 4 * T ^ β / log T := by ring
    linarith
  have h7 : T ^ (β - 1) = T ^ β / T := Real.rpow_sub_one hT0.ne' β
  rw [h7]
  have hlo1 : 0 < lo - 1 := by linarith
  rw [div_le_iff₀ hlo1]
  have h8 : 10 * (T ^ β / T) / log T * (lo - 1) ≥ 10 * (T ^ β / T) / log T * (2 * T / 3) := by
    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h9 : 10 * (T ^ β / T) / log T * (2 * T / 3) = 20/3 * T ^ β / log T := by
    field_simp
    norm_num
  have h10 : 6 * T ^ β / log T ≤ 20/3 * T ^ β / log T := by
    apply div_le_div_of_nonneg_right _ hL.le
    nlinarith
  linarith


theorem d_large : D_large := by
  intro β hβ1 hβ2 ε hε x₀
  have hc : (0:ℝ) < 0.4 - 0.7 * β := by linarith
  have e1 : ∀ᶠ Z : ℝ in Filter.atTop, Z ^ (-(0.4 - 0.7 * β)) < 0.7 * ε / 24000 :=
    (tendsto_order.1 (tendsto_rpow_neg_atTop hc)).2 _ (by positivity)
  have e2 : ∀ᶠ Z : ℝ in Filter.atTop, x₀ ≤ Z ^ (0.7:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.7)).eventually_ge_atTop x₀
  have e3 : ∀ᶠ Z : ℝ in Filter.atTop, 2 ≤ Z ^ (0.3:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.3)).eventually_ge_atTop 2
  have e4 : ∀ᶠ Z : ℝ in Filter.atTop, 1 < Z := Filter.eventually_gt_atTop 1
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp (e1.and (e2.and (e3.and e4)))
  obtain ⟨h1, h2, h3, h4⟩ := hZ₀ (max Z₀ 2) (le_max_left _ _)
  refine ⟨max Z₀ 2, by
    have := le_max_right Z₀ 2
    linarith, ?_⟩
  intro Z hZ
  obtain ⟨h1, h2, h3, hZ1⟩ := hZ₀ Z ((le_max_left _ _).trans hZ)
  have hZ0 : 0 < Z := by linarith
  have hLZ : 0 < log Z := Real.log_pos hZ1
  have hBp : Bp Z = Z ^ (0.7:ℝ) := rfl
  refine ⟨by rw [hBp]; exact h2, ?_, ?_⟩
  · rw [hBp]
    have : Z ^ (0.3:ℝ) * Z ^ (0.7:ℝ) = Z := by
      rw [← Real.rpow_add hZ0]; norm_num
    have hp : 0 < Z ^ (0.7:ℝ) := Real.rpow_pos_of_pos hZ0 _
    nlinarith
  · refine (tD3_sum β Z (by linarith) hZ1 _).trans ?_
    have hq : Z * Bp Z ^ (β - 2) = Z ^ (-(0.4 - 0.7 * β)) := by
      rw [hBp, ← Real.rpow_mul hZ0.le]
      have : Z ^ (-(0.4 - 0.7 * β)) = Z ^ (1:ℝ) * Z ^ (0.7 * (β - 2)) := by
        rw [← Real.rpow_add hZ0]; congr 1; ring
      rw [this, Real.rpow_one]
    have hq0 : 0 < Bp Z ^ (β - 2) := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hZ0 _) _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : Z * Bp Z ^ (β - 2) ≤ 0.7 * ε / 24000 := by rw [hq]; exact h1.le
    nlinarith [mul_pos hLZ hε]
end ClaimDTask3

open E50 E50.Core

theorem t_D (hD1 : S_D1) : S_D :=
  E50.CoreD.t_D_of_tasks hD1 d_red d_level d_long d_short d_eBound d_large
end CoreTask_D

/-- **Theorem R1 for the real primes** (`CoreR1'`): from the short-interval prime bound, the
transfer bounds at `y` and the super-light bound at `y`, the eligible hits deliver an excess. -/
theorem E50.Core.coreR1'_proved : E50.Core.CoreR1' :=
  E50.Core.coreR1'_of_open_tasks t_dom t_split t_PM t_P t_D1 t_D t_R t_7a t_7b t_9a

/-- Step `Erdos50.erdos_50.R3.H4.R2.H3`: the core estimate (Theorem R1 for the real primes). The reduction
states the regularity premise in its centered-trace form; its lemma `trace_equivalent` turns that into the
window form in which `E50.Core.coreR1'_proved` takes it. -/
theorem OMA.solution : OMA.R_Erdos50_erdos_50_R3_H4_R2.H3 := by
  intro short y L yp lp trace
  exact E50.Core.coreR1'_proved short y L yp lp
    ((OMA.R_Erdos50_erdos_50_R3_H4_R2.trace_equivalent y L).mpr trace)
