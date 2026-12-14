import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H2.R2 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R5.H2
-- Credit: @chunter18

/-!
# Window smoothing from "no bumps"

The step `R1.H3.R5.H2` (window smoothing: `A(N) ≈ avg_{p ∈ (H₁, H₂]} A(⌊N/p⌋)`) is the only hypothesis of
the merged `R1.H3.R5` that is not published machinery. Here it is reduced to the single-scale
"no bumps" hypothesis, plus the two machinery hypotheses that are its siblings in `R1.H3.R5`.

The three hypotheses are those of `R1.H3.R1.H1.R2`:
* `H1` (no bumps): if `limsup |A(N)| ≤ β`, then eventually `|S(N) - S(M)| ≤ β (N - M) + ε N` for
  all `M ≤ N`; no long interval carries more correlation than the initial segments.
* `H2` (Cesàro entropy decrement, prime by prime; word for word `R1.H3.R5.H3`). It follows from
  Tao–Teräväinen, *The structure of correlations of multiplicative functions at almost all
  scales* (ANT 13 (2019)), Propositions 2.1–2.2, by compactness (desk note #940721).
* `H3` (single vs double prime-average comparison; word for word `R1.H3.R5.H4`).

`vanish` is the argument of `R1.H3.R1.H1.R2`: with `β = limsup |A|`, a near-maximal scale `N`,
"no bumps" gives `σ A(M) ≥ 7β/8` at every scale `M ∈ [N/K, N]`. The entropy decrement and the
comparison alone give `|avg_p A(N/p) + avg_p avg_q A(N/pq)| ≤ 7β/20` there, so `β = 0`.
`main` then deduces the step.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R2

open Filter Topology

/-- No bumps: if `limsup |A(N)| ≤ β`, then eventually every interval `(M, N]` has
`|S(N) - S(M)| ≤ β (N - M) + ε N`. -/
def H1 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ β : ℝ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        |(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ)| ≤ β + ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ N →
        |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ) -
          ∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)| ≤ β * ((N : ℝ) - M) + ε * N

/-- Entropy decrement for Cesàro averages (Tao–Teräväinen), before any change of scale. -/
def H2 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∀ a : ℕ, 1 ≤ a → ∃ L : ℕ, ∀ H₁ : ℕ, L ≤ H₁ → ∃ L' : ℕ, ∀ H₂ : ℕ, L' ≤ H₂ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
          |(∑ n ∈ Finset.Icc 1 N, ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
              (ArithmeticFunction.liouville n : ℝ) *
                ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)) / (N : ℝ)| / p ≤
          ε * ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ)

/-- Comparison of single and double prime averages (Tao–Teräväinen 2018, (11)), for Cesàro
correlations. -/
def H3 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ L₁ : ℕ, ∀ H₁ : ℕ, L₁ ≤ H₁ → ∃ L₂ : ℕ, ∀ H₂ : ℕ, L₂ ≤ H₂ →
      ∃ L₃ : ℕ, ∀ H₃ : ℕ, L₃ ≤ H₃ → ∃ L₄ : ℕ, ∀ H₄ : ℕ, L₄ ≤ H₄ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime,
            ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / (N : ℝ)) / p) /
            (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ)) -
          (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
            ((∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime,
              ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
                ∏ i : Fin k, (ArithmeticFunction.liouville (n + q * p * g i) : ℝ)) / (N : ℝ)) / p) /
              (∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))) / q) /
            (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (q : ℝ))| ≤ ε

/-- Finitely many eventual thresholds can be taken uniform. -/
lemma finset_uniform {α : Type*} (S : Finset α) (Q : α → ℕ → Prop)
    (h : ∀ a ∈ S, ∃ L : ℕ, ∀ H : ℕ, L ≤ H → Q a H) :
    ∃ L : ℕ, ∀ a ∈ S, ∀ H : ℕ, L ≤ H → Q a H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨L1, h1⟩ := h a (Finset.mem_insert_self a S)
    obtain ⟨L2, h2⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨max L1 L2, fun b hb H hH => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact h1 H (le_trans (le_max_left _ _) hH)
    · exact h2 b hb H (le_trans (le_max_right _ _) hH)

/-- Weighted averages split over sums. -/
lemma wavg_add (S : Finset ℕ) (F G : ℕ → ℝ) (W : ℝ) :
    (∑ p ∈ S, (F p + G p) / p) / W = (∑ p ∈ S, F p / p) / W + (∑ p ∈ S, G p / p) / W := by
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => add_div _ _ _)

/-- The weighted average of a constant. -/
lemma wavg_const (S : Finset ℕ) (c : ℝ) (hW : (∑ p ∈ S, 1 / (p : ℝ)) ≠ 0) :
    (∑ p ∈ S, c / p) / (∑ p ∈ S, 1 / (p : ℝ)) = c := by
  have : ∑ p ∈ S, c / (p : ℝ) = c * ∑ p ∈ S, 1 / (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [this, mul_div_assoc, div_self hW, mul_one]

/-- `|avg F| ≤ avg |F|`. -/
lemma abs_wavg_le (S : Finset ℕ) (F : ℕ → ℝ) :
    |(∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ))| ≤
      (∑ p ∈ S, |F p| / p) / (∑ p ∈ S, 1 / (p : ℝ)) := by
  have hW : 0 ≤ ∑ p ∈ S, 1 / (p : ℝ) := Finset.sum_nonneg (fun p _ => by positivity)
  rw [abs_div, abs_of_nonneg hW]
  apply div_le_div_of_nonneg_right _ hW
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun p _ => by rw [abs_div, Nat.abs_cast])

/-- A pointwise bound passes to the weighted average. -/
lemma wavg_le (S : Finset ℕ) (F : ℕ → ℝ) (c : ℝ) (hW : 0 < ∑ p ∈ S, 1 / (p : ℝ))
    (hF : ∀ p ∈ S, F p ≤ c) :
    (∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ)) ≤ c := by
  rw [div_le_iff₀ hW, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right (hF p hp) h1
  calc F p / p = F p * (1 / p) := by ring
    _ ≤ c * (1 / p) := this

/-- A prime window `(H, 2H]` is nonempty (Bertrand). -/
lemma primes_nonempty {H H' : ℕ} (hH : 1 ≤ H) (hH' : 2 * H ≤ H') :
    ((Finset.Ioc H H').filter Nat.Prime).Nonempty := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul H (by omega)
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_trans hle hH'⟩, hp⟩⟩

lemma wsum_pos {H H' : ℕ} (hH : 1 ≤ H) (hH' : 2 * H ≤ H') :
    0 < ∑ p ∈ (Finset.Ioc H H').filter Nat.Prime, 1 / (p : ℝ) := by
  apply Finset.sum_pos _ (primes_nonempty hH hH')
  intro p hp
  have := (Finset.mem_filter.mp hp).2.pos
  positivity

/-- `λ(p m) = -λ(m)` for a prime `p`. -/
lemma liouville_prime_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (ArithmeticFunction.liouville (p * m) : ℝ) = -(ArithmeticFunction.liouville m : ℝ) := by
  rw [ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]
  push_cast
  ring

/-- `|λ(n)| ≤ 1`. -/
lemma abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ArithmeticFunction.liouville_apply hn.ne']
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Each term of a correlation sum has absolute value at most `1`. -/
lemma abs_term_le_one {k : ℕ} (s : Fin k → ℕ) (n : ℕ) :
    |(ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + s i) : ℝ)| ≤ 1 := by
  rw [abs_mul, Finset.abs_prod]
  have h1 := abs_liouville_le_one n
  have h2 : ∏ i : Fin k, |(ArithmeticFunction.liouville (n + s i) : ℝ)| ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => abs_liouville_le_one _)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
    _ = 1 := one_mul 1

/-- Partial sums of a sequence bounded by `1` grow by at most `1` per step. -/
lemma abs_sum_Icc_sub_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (N d : ℕ) :
    |∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n| ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
    calc |∑ n ∈ Finset.Icc 1 (N + d), f n + f (N + d + 1) - ∑ n ∈ Finset.Icc 1 N, f n|
        = |(∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n) + f (N + d + 1)| := by
          ring_nf
      _ ≤ |∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n| + |f (N + d + 1)| :=
          abs_add_le _ _
      _ ≤ d + 1 := add_le_add ih (hf _)
      _ = ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Lipschitz bound for Cesàro averages of a sequence bounded by `1`. -/
lemma abs_avg_sub_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) {N N' : ℕ} (hNN : N ≤ N') (hN : 0 < N) :
    |(∑ n ∈ Finset.Icc 1 N', f n) / (N' : ℝ) - (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ)| ≤
      2 * ((N' : ℝ) - N) / N' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN'r : (0 : ℝ) < ((N + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + d by omega)
  set S := ∑ n ∈ Finset.Icc 1 N, f n with hS
  set S' := ∑ n ∈ Finset.Icc 1 (N + d), f n with hS'
  have hdiff : |S' - S| ≤ d := abs_sum_Icc_sub_le f hf N d
  have hSN : |S| ≤ N := by
    have := abs_sum_Icc_sub_le f hf 0 N
    simpa using this
  have hcast : ((N + d : ℕ) : ℝ) = (N : ℝ) + d := by push_cast; ring
  rw [div_sub_div _ _ hN'r.ne' hNr.ne', abs_div, abs_of_pos (mul_pos hN'r hNr),
    div_le_div_iff₀ (mul_pos hN'r hNr) hN'r, hcast]
  have key : S' * N - ((N : ℝ) + d) * S = (S' - S) * N - d * S := by ring
  rw [key]
  have h1 : |(S' - S) * N| ≤ d * N := by
    rw [abs_mul, abs_of_pos hNr]
    exact mul_le_mul_of_nonneg_right hdiff hNr.le
  have h2 : |(d : ℝ) * S| ≤ d * N := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    exact mul_le_mul_of_nonneg_left hSN (Nat.cast_nonneg d)
  have h3 := abs_sub _ _ |>.trans (add_le_add h1 h2)
  have hpos : (0 : ℝ) ≤ (N : ℝ) + d := by positivity
  calc |(S' - S) * N - d * S| * ((N : ℝ) + d) ≤ (d * N + d * N) * ((N : ℝ) + d) :=
        mul_le_mul_of_nonneg_right h3 hpos
    _ = 2 * ((N : ℝ) + d - N) * (((N : ℝ) + d) * N) := by ring

/-- The exact dilation identity for an odd number of points. -/
lemma dilation_identity {k : ℕ} (hk : Even k) (s : Fin k → ℕ) {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * s i) : ℝ) =
      -∑ m ∈ Finset.Icc 1 M,
        (ArithmeticFunction.liouville m : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (m + s i) : ℝ) := by
  have hset : (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n) =
      (Finset.Icc 1 M).map ⟨(p * ·), mul_right_injective₀ hp.ne_zero⟩ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at h1
        · exact hm
      · exact Nat.le_of_mul_le_mul_left h2 hp.pos
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by omega)),
        Nat.mul_le_mul_left p h2⟩, dvd_mul_right p m⟩
  rw [hset, Finset.sum_map, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Function.Embedding.coeFn_mk]
  have hprod : ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * s i) : ℝ) =
      ∏ i : Fin k, (ArithmeticFunction.liouville (m + s i) : ℝ) := by
    simp_rw [← mul_add, liouville_prime_mul hp]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hk.neg_one_pow, one_mul]
  rw [hprod, liouville_prime_mul hp]
  ring



/-- Partial sums of a sequence bounded by `1` are at most `M` in absolute value. -/
lemma abs_sum_Icc_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (M : ℕ) :
    |∑ n ∈ Finset.Icc 1 M, f n| ≤ M := by
  have h := abs_sum_Icc_sub_le f hf 0 M
  simpa using h


/-- The two orders of a weighted double average agree. -/
lemma wavg_swap (P Q : Finset ℕ) (f : ℕ → ℕ → ℝ) (WP WQ : ℝ) :
    (∑ q ∈ Q, ((∑ p ∈ P, f q p / p) / WP) / q) / WQ =
      (∑ p ∈ P, ((∑ q ∈ Q, f q p / q) / WQ) / p) / WP := by
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- A pointwise bound on `|F|` bounds the absolute value of the weighted average. -/
lemma abs_wavg_le_of (S : Finset ℕ) (F : ℕ → ℝ) (c : ℝ) (hW : 0 < ∑ p ∈ S, 1 / (p : ℝ))
    (hF : ∀ p ∈ S, |F p| ≤ c) :
    |(∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ))| ≤ c :=
  (abs_wavg_le S F).trans (wavg_le S (fun p => |F p|) c hW hF)

lemma wavg_ge (S : Finset ℕ) (F : ℕ → ℝ) (c : ℝ) (hW : 0 < ∑ p ∈ S, 1 / (p : ℝ))
    (hF : ∀ p ∈ S, c ≤ F p) :
    c ≤ (∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ)) := by
  rw [le_div_iff₀ hW, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right (hF p hp) h1
  calc c * (1 / (p : ℝ)) ≤ F p * (1 / p) := this
    _ = F p / p := by ring

lemma wavg_smul (S : Finset ℕ) (F : ℕ → ℝ) (σ W : ℝ) :
    σ * ((∑ p ∈ S, F p / p) / W) = (∑ p ∈ S, (σ * F p) / p) / W := by
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

lemma le_two_mul_div {p N : ℕ} (hp : 0 < p) (hpN : p ≤ N) : N ≤ 2 * p * (N / p) := by
  have h1 := Nat.lt_div_mul_add (a := N) hp
  have h2 : 0 < N / p := Nat.div_pos hpN hp
  nlinarith

set_option maxHeartbeats 4000000 in
/-- No bumps, the entropy decrement and the comparison force every odd-order Cesàro correlation
to vanish (the argument of `R1.H3.R1.H1.R2`). -/
theorem vanish : H1 → H2 → H3 → ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g →
    (∀ i, 0 < g i) → Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
  intro hnb hent hcomp k hke g hg hpos
  set S : ℕ → ℕ → ℝ := fun c M => ∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ) with hS
  set A : ℕ → ℕ → ℝ := fun c N => (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ) with hA
  set T : ℕ → ℕ → ℕ → ℝ := fun a p N => (∑ n ∈ Finset.Icc 1 N,
      ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) * (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)) / (N : ℝ) with hT
  have hAS : ∀ c N, A c N = S c N / N := fun _ _ => rfl
  have hSbd : ∀ c M, |S c M| ≤ M := fun c M =>
    abs_sum_Icc_le _ (fun n => abs_term_le_one (fun i => c * g i) n) M
  -- step 1: the exact identity
  have hid : ∀ a p N : ℕ, p.Prime →
      T a p N + A a N + A (a * p) N = (S a N - p * S a (N / p)) / N := by
    intro a p N hp
    have hfilt : (Finset.Icc 1 N).filter (fun n => p ∣ n) =
        (Finset.Icc 1 (p * (N / p))).filter (fun n => p ∣ n) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩
        refine ⟨⟨h1, Nat.mul_le_mul_left p ?_⟩, dvd_mul_right p t⟩
        exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact h2)
      · rintro ⟨⟨h1, h2⟩, hd⟩
        exact ⟨⟨h1, le_trans h2 (Nat.mul_div_le N p)⟩, hd⟩
    have hfsum : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ) = -S a (N / p) := by
      rw [hfilt]
      calc ∑ n ∈ (Finset.Icc 1 (p * (N / p))).filter (fun n => p ∣ n),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ)
          = ∑ n ∈ (Finset.Icc 1 (p * (N / p))).filter (fun n => p ∣ n),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * (a * g i)) : ℝ) := by
            apply Finset.sum_congr rfl
            intro n _
            congr 1
            apply Finset.prod_congr rfl
            intro i _
            rw [show a * p * g i = p * (a * g i) by ring]
        _ = -∑ m ∈ Finset.Icc 1 (N / p), (ArithmeticFunction.liouville m : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (m + a * g i) : ℝ) :=
            dilation_identity hke (fun i => a * g i) hp (N / p)
        _ = -S a (N / p) := rfl
    have hsum : ∑ n ∈ Finset.Icc 1 N, ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ) =
        (p : ℝ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * p * g i) : ℝ) - S (a * p) N := by
      rw [Finset.sum_filter, Finset.mul_sum]
      simp only [hS]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> ring
    simp only [hT, hA]
    rw [hsum, hfsum]
    simp only [hS]
    ring
  -- step 1': with scale invariance, `T_p(a, N) + A_a(N) + A_{ap}(N) → 0`
  -- step 1: `T_p(a, N) + A_a(⌊N/p⌋) + A_{ap}(N) → 0`, with no hypothesis
  have hpt : ∀ a : ℕ, 1 ≤ a → ∀ p : ℕ, p.Prime →
      Tendsto (fun N : ℕ => T a p N + A a (N / p) + A (a * p) N) atTop (𝓝 0) := by
    intro a _ p hp
    have h3 : Tendsto (fun N : ℕ => A a (N / p) - p * S a (N / p) / N) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ))
      filter_upwards [eventually_ge_atTop p] with N hN
      have hMpos : 0 < N / p := Nat.div_pos hN hp.pos
      have hMr : (0 : ℝ) < ((N / p : ℕ) : ℝ) := by exact_mod_cast hMpos
      have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hp.pos hN)
      have hle : (p : ℝ) * ((N / p : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N p
      have hlt : (N : ℝ) < p * ((N / p : ℕ) : ℝ) + p := by
        have := Nat.lt_div_mul_add (a := N) hp.pos
        have h' : N < p * (N / p) + p := by linarith [mul_comm (N / p) p]
        exact_mod_cast h'
      rw [Real.norm_eq_abs, hAS]
      have key : S a (N / p) / ((N / p : ℕ) : ℝ) - p * S a (N / p) / N =
          S a (N / p) * (1 / ((N / p : ℕ) : ℝ) - p / N) := by ring
      rw [key, abs_mul]
      have hnn : 0 ≤ 1 / ((N / p : ℕ) : ℝ) - p / N := by
        rw [sub_nonneg, div_le_div_iff₀ hNr hMr]
        linarith
      rw [abs_of_nonneg hnn]
      calc |S a (N / p)| * (1 / ((N / p : ℕ) : ℝ) - p / N)
          ≤ ((N / p : ℕ) : ℝ) * (1 / ((N / p : ℕ) : ℝ) - p / N) :=
            mul_le_mul_of_nonneg_right (hSbd a (N / p)) hnn
        _ = (N - p * ((N / p : ℕ) : ℝ)) / N := by field_simp
        _ ≤ p / N := by
            apply div_le_div_of_nonneg_right _ hNr.le
            linarith
    refine h3.congr (fun N => ?_)
    have := hid a p N hp
    rw [hAS a N] at this
    linear_combination -this
  -- the target, in terms of `A 1`
  have hA1 : ∀ M : ℕ, (∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (M : ℝ) = A 1 M := by
    intro M
    simp only [hA, one_mul]
  have hS1 : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ) = S 1 M := by
    intro M
    simp only [hS, one_mul]
  simp_rw [hA1]
  -- `β = limsup |A(N)|`
  have hAb : ∀ N, |A 1 N| ≤ 1 := by
    intro N
    rw [hAS]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      rw [abs_div, abs_of_pos hNr, div_le_one hNr]
      exact hSbd 1 N
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N => |A 1 N|) :=
    isBoundedUnder_of ⟨1, hAb⟩
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun N => |A 1 N|) :=
    isCoboundedUnder_le_of_le atTop (fun N => abs_nonneg _)
  set β := Filter.limsup (fun N => |A 1 N|) atTop with hβ
  by_contra hnot
  have hβ0 : 0 < β := by
    rw [Metric.tendsto_atTop] at hnot
    push_neg at hnot
    obtain ⟨ε₀, hε₀, hfr⟩ := hnot
    have hfreq : ∃ᶠ N in atTop, ε₀ ≤ |A 1 N| := by
      rw [Filter.frequently_atTop]
      intro N₀
      obtain ⟨N, hN, hd⟩ := hfr N₀
      rw [Real.dist_eq, sub_zero] at hd
      exact ⟨N, hN, hd⟩
    exact lt_of_lt_of_le hε₀ (le_limsup_of_frequently_le hfreq hbdd)
  -- step 2: windows `P₁ = (H₁, H₂]`, `P₂ = (H₃, H₄]`, with `η = β/20`
  set η : ℝ := β / 20 with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨L₁, hL₁⟩ := hcomp k hke g hg hpos η hη0
  obtain ⟨La, hLa⟩ := hent k hke g hg hpos η hη0 1 le_rfl
  set H₁ := max (max L₁ La) 1 with hH₁
  have hH₁1 : 1 ≤ H₁ := le_max_right _ _
  obtain ⟨L₂, hL₂⟩ := hL₁ H₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨La', hLa'⟩ := hLa H₁ (le_trans (le_max_right _ _) (le_max_left _ _))
  set H₂ := max (max L₂ La') (2 * H₁) with hH₂
  have hH₂H₁ : 2 * H₁ ≤ H₂ := le_max_right _ _
  obtain ⟨L₃, hL₃⟩ := hL₂ H₂ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Na, hNa⟩ := hLa' H₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  set P₁ := (Finset.Ioc H₁ H₂).filter Nat.Prime with hP₁
  obtain ⟨LP, hLP⟩ := finset_uniform P₁ (fun q H₃ => ∃ L' : ℕ, ∀ H₄ : ℕ, L' ≤ H₄ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, |T q p N| / p ≤
          η * ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))
    (fun q hq => hent k hke g hg hpos η hη0 q (Finset.mem_filter.mp hq).2.one_lt.le)
  set H₃ := max (max L₃ La) (max LP (2 * H₂)) with hH₃
  have hH₃1 : 1 ≤ H₃ := by
    have : 1 ≤ 2 * H₂ := by omega
    exact le_trans this (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨L₄, hL₄⟩ := hL₃ H₃ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Lb', hLb'⟩ := hLa H₃ (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨LP', hLP'⟩ := finset_uniform P₁ (fun q H₄ => ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, |T q p N| / p ≤
          η * ∑ p ∈ (Finset.Ioc H₃ H₄).filter Nat.Prime, 1 / (p : ℝ))
    (fun q hq => hLP q hq H₃ (le_trans (le_max_left _ _) (le_max_right _ _)))
  set H₄ := max (max L₄ Lb') (max LP' (2 * H₃)) with hH₄
  have hH₄H₃ : 2 * H₃ ≤ H₄ := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨Nc, hNc⟩ := hL₄ H₄ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Nb, hNb⟩ := hLb' H₄ (le_trans (le_max_right _ _) (le_max_left _ _))
  set P₂ := (Finset.Ioc H₃ H₄).filter Nat.Prime with hP₂
  obtain ⟨NP, hNP⟩ := finset_uniform P₁ (fun q N =>
        ∑ p ∈ P₂, |T q p N| / p ≤ η * ∑ p ∈ P₂, 1 / (p : ℝ))
    (fun q hq => hLP' q hq H₄ (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hW₁ : 0 < ∑ p ∈ P₁, 1 / (p : ℝ) := wsum_pos hH₁1 hH₂H₁
  have hW₂ : 0 < ∑ p ∈ P₂, 1 / (p : ℝ) := wsum_pos hH₃1 hH₄H₃
  set W₁ := ∑ p ∈ P₁, 1 / (p : ℝ) with hW₁def
  set W₂ := ∑ p ∈ P₂, 1 / (p : ℝ) with hW₂def
  -- pointwise bounds for the finitely many `(a, p)` involved
  have hev1 : ∀ᶠ N in atTop, ∀ p ∈ P₂, |T 1 p N + A 1 (N / p) + A (1 * p) N| < η := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have := Metric.tendsto_nhds.mp (hpt 1 le_rfl p (Finset.mem_filter.mp hp).2) η hη0
    filter_upwards [this] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    exact hN
  have hev2 : ∀ᶠ N in atTop, ∀ qp ∈ P₁ ×ˢ P₂,
      |T qp.1 qp.2 N + A qp.1 (N / qp.2) + A (qp.1 * qp.2) N| < η := by
    rw [Filter.eventually_all_finset]
    intro qp hqp
    have hq := (Finset.mem_filter.mp (Finset.mem_product.mp hqp).1).2
    have hp := (Finset.mem_filter.mp (Finset.mem_product.mp hqp).2).2
    have := Metric.tendsto_nhds.mp (hpt qp.1 hq.one_lt.le qp.2 hp) η hη0
    filter_upwards [this] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    exact hN
  have hev3 : ∀ᶠ M in atTop, ∀ q ∈ P₁, |T 1 q M + A 1 (M / q) + A (1 * q) M| < η := by
    rw [Filter.eventually_all_finset]
    intro q hq
    have := Metric.tendsto_nhds.mp (hpt 1 le_rfl q (Finset.mem_filter.mp hq).2) η hη0
    filter_upwards [this] with M hM
    rw [Real.dist_eq, sub_zero] at hM
    exact hM
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp (hev1.and hev2)
  obtain ⟨Me, hMe⟩ := eventually_atTop.mp hev3
  set M₀ := max (max Me Na) H₂ with hM₀
  -- the constant: every scale used lies in `[N/K, N]`
  set K : ℕ := 4 * H₂ * H₄ with hK
  have hK0 : 0 < K := by positivity
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  set δ : ℝ := β / (16 * K) with hδ
  have hδ0 : 0 < δ := by positivity
  -- no bumps at level `β`
  have hnb' := hnb k hke g hg hpos β (fun ε hε => by
    filter_upwards [eventually_lt_of_limsup_lt (show β < β + ε by linarith) hbdd] with N hN
    rw [hA1]
    exact hN.le)
  have hHB : ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ N → |S 1 N - S 1 M| ≤ β * ((N : ℝ) - M) + δ * N := by
    have := hnb' δ hδ0
    simp only [hS1] at this
    exact this
  -- a near-maximal scale beyond all thresholds
  obtain ⟨N, hbig, hN, hHBN⟩ := ((frequently_lt_of_lt_limsup hcob
      (show β - δ < β by linarith)).and_eventually ((eventually_ge_atTop
      (max (max (max Nb Nc) (max NP Ne)) (max ((M₀ + 1) * H₄) 1))).and hHB)).exists
  have hNb' : Nb ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hNc' : Nc ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hNP' : NP ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN
  have hNe' : Ne ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN
  have hNM : (M₀ + 1) * H₄ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNp : ∀ p ∈ P₂, M₀ ≤ N / p := by
    intro p hp
    have hpH : p ≤ H₄ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    rw [Nat.le_div_iff_mul_le hp0]
    calc M₀ * p ≤ M₀ * H₄ := Nat.mul_le_mul_left _ hpH
      _ ≤ (M₀ + 1) * H₄ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ N := hNM
  obtain ⟨hp1, hp2⟩ := hNe N hNe'
  have hp3 : ∀ p ∈ P₂, ∀ q ∈ P₁, |T 1 q (N / p) + A 1 (N / p / q) + A (1 * q) (N / p)| < η :=
    fun p hp => hMe (N / p) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hNp p hp))
  -- entropy, comparison and window bounds at the relevant scales
  have eE1P2 : ∑ p ∈ P₂, |T 1 p N| / p ≤ η * W₂ := hNb N hNb'
  have eEqP2 : ∀ q ∈ P₁, ∑ p ∈ P₂, |T q p N| / p ≤ η * W₂ := fun q hq => hNP q hq N hNP'
  have eE1P1 : ∀ p ∈ P₂, ∑ q ∈ P₁, |T 1 q (N / p)| / q ≤ η * W₁ :=
    fun p hp => hNa (N / p) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hNp p hp))
  have eC : |(∑ p ∈ P₂, A p N / p) / W₂ -
      (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂) / q) / W₁| ≤ η := hNc N hNc'
  -- step 3: the local relation `|avg_p A_{qp}(M) + avg_p A_q(⌊M/p⌋)| ≤ 2η`
  have hlocal : ∀ (P : Finset ℕ) (q M : ℕ), 0 < ∑ p ∈ P, 1 / (p : ℝ) →
      ∑ p ∈ P, |T q p M| / p ≤ η * ∑ p ∈ P, 1 / (p : ℝ) →
      (∀ p ∈ P, |T q p M + A q (M / p) + A (q * p) M| < η) →
      |(∑ p ∈ P, A (q * p) M / p) / (∑ p ∈ P, 1 / (p : ℝ)) +
        (∑ p ∈ P, A q (M / p) / p) / (∑ p ∈ P, 1 / (p : ℝ))| ≤ 2 * η := by
    intro P q M hW hTb hptw
    set W := ∑ p ∈ P, 1 / (p : ℝ) with hWdef
    have hsplit : (∑ p ∈ P, A (q * p) M / p) / W + (∑ p ∈ P, A q (M / p) / p) / W =
        (∑ p ∈ P, (A (q * p) M + A q (M / p)) / p) / W := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hsplit]
    have hbd : ∀ p ∈ P, |A (q * p) M + A q (M / p)| ≤ |T q p M| + η := by
      intro p hp
      have h' : A (q * p) M + A q (M / p) = (T q p M + A q (M / p) + A (q * p) M) - T q p M := by
        ring
      rw [h']
      have := hptw p hp
      have := abs_sub (T q p M + A q (M / p) + A (q * p) M) (T q p M)
      linarith
    have hTavg : (∑ p ∈ P, |T q p M| / p) / W ≤ η := by
      rw [div_le_iff₀ hW]
      exact hTb
    calc |(∑ p ∈ P, (A (q * p) M + A q (M / p)) / p) / W|
        ≤ (∑ p ∈ P, |A (q * p) M + A q (M / p)| / p) / W :=
          abs_wavg_le P (fun p => A (q * p) M + A q (M / p))
      _ ≤ (∑ p ∈ P, (|T q p M| + η) / p) / W := by
          apply div_le_div_of_nonneg_right _ hW.le
          apply Finset.sum_le_sum
          intro p hp
          exact div_le_div_of_nonneg_right (hbd p hp) (Nat.cast_nonneg p)
      _ = (∑ p ∈ P, |T q p M| / p) / W + η := by
          have : ∑ p ∈ P, (|T q p M| + η) / p = ∑ p ∈ P, |T q p M| / p + η * W := by
            rw [hWdef, Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro p _
            ring
          rw [this, add_div, mul_div_assoc, div_self hW.ne', mul_one]
      _ ≤ η + η := by linarith
      _ = 2 * η := by ring
  have h1p : ∀ p M, A (1 * p) M = A p M := fun p M => by rw [one_mul]
  -- the averaged quantities
  set X₂ := (∑ p ∈ P₂, A p N / p) / W₂ with hX₂
  set G := (∑ p ∈ P₂, A 1 (N / p) / p) / W₂ with hG
  set Y := (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂) / q) / W₁ with hY
  set Z := (∑ q ∈ P₁, ((∑ p ∈ P₂, A q (N / p) / p) / W₂) / q) / W₁ with hZ
  set Zs := (∑ p ∈ P₂, ((∑ q ∈ P₁, A q (N / p) / q) / W₁) / p) / W₂ with hZs
  set V := (∑ p ∈ P₂, ((∑ q ∈ P₁, A 1 (N / p / q) / q) / W₁) / p) / W₂ with hV
  -- (9): `|X₂ + G| ≤ 2η`
  have r9 : |X₂ + G| ≤ 2 * η := by
    have := hlocal P₂ 1 N hW₂ eE1P2 hp1
    simpa only [h1p] using this
  -- (10): `|Y + Z| ≤ 2η`
  have r10 : |Y + Z| ≤ 2 * η := by
    have hq : ∀ q ∈ P₁, |(∑ p ∈ P₂, A (q * p) N / p) / W₂ + (∑ p ∈ P₂, A q (N / p) / p) / W₂| ≤
        2 * η := fun q hq => hlocal P₂ q N hW₂ (eEqP2 q hq)
          (fun p hp => hp2 (q, p) (Finset.mem_product.mpr ⟨hq, hp⟩))
    have hsplit : Y + Z = (∑ q ∈ P₁, ((∑ p ∈ P₂, A (q * p) N / p) / W₂ +
        (∑ p ∈ P₂, A q (N / p) / p) / W₂) / q) / W₁ := by
      rw [hY, hZ, ← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hsplit]
    exact abs_wavg_le_of P₁ _ (2 * η) hW₁ hq
  -- (8): `|Zs + V| ≤ 2η`, from the entropy relation on `P₁` at the scales `⌊N/p⌋`
  have r8 : |Zs + V| ≤ 2 * η := by
    have hp : ∀ p ∈ P₂, |(∑ q ∈ P₁, A q (N / p) / q) / W₁ + (∑ q ∈ P₁, A 1 (N / p / q) / q) / W₁| ≤
        2 * η := by
      intro p hp
      have := hlocal P₁ 1 (N / p) hW₁ (eE1P1 p hp) (hp3 p hp)
      simpa only [h1p] using this
    have hsplit : Zs + V = (∑ p ∈ P₂, ((∑ q ∈ P₁, A q (N / p) / q) / W₁ +
        (∑ q ∈ P₁, A 1 (N / p / q) / q) / W₁) / p) / W₂ := by
      rw [hZs, hV, ← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [hsplit]
    exact abs_wavg_le_of P₂ _ (2 * η) hW₂ hp
  have hZZ : Z = Zs := wavg_swap P₂ P₁ (fun q p => A q (N / p)) W₂ W₁
  -- the sign relation without smoothing: `|G + V| ≤ 7η`
  have hGV : |G + V| ≤ 7 * η := by
    have hcomb : G + V = (Zs + V) - (Y + Z) + (Y - X₂) + (X₂ + G) := by
      rw [hZZ]
      ring
    rw [hcomb]
    have t1 := abs_add_le ((Zs + V) - (Y + Z) + (Y - X₂)) (X₂ + G)
    have t2 := abs_add_le ((Zs + V) - (Y + Z)) (Y - X₂)
    have t3 := abs_sub (Zs + V) (Y + Z)
    have t5 : |Y - X₂| = |X₂ - Y| := abs_sub_comm _ _
    linarith
  -- the scales: `N/K ≤ M ≤ N` for `M = ⌊N/p⌋` and `M = ⌊⌊N/p⌋/q⌋`
  have hsc1 : ∀ p ∈ P₂, N / p ≤ N ∧ N ≤ K * (N / p) := by
    intro p hp
    have hpH : p ≤ H₄ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hpN : p ≤ N := by
      have : H₄ ≤ (M₀ + 1) * H₄ := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine ⟨Nat.div_le_self _ _, ?_⟩
    have h1 := le_two_mul_div hp0 hpN
    have h2' : 2 * p ≤ K := by
      have : 1 ≤ H₂ := by omega
      calc 2 * p ≤ 4 * 1 * H₄ := by omega
        _ ≤ 4 * H₂ * H₄ := by
          apply Nat.mul_le_mul_right
          omega
    calc N ≤ 2 * p * (N / p) := h1
      _ ≤ K * (N / p) := Nat.mul_le_mul_right _ h2'
  have hsc2 : ∀ p ∈ P₂, ∀ q ∈ P₁, N / p / q ≤ N ∧ N ≤ K * (N / p / q) := by
    intro p hp q hq
    have hpH : p ≤ H₄ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hqH : q ≤ H₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    have hq0 : 0 < q := (Finset.mem_filter.mp hq).2.pos
    have hpN : p ≤ N := by
      have : H₄ ≤ (M₀ + 1) * H₄ := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hqN : q ≤ N / p := by
      have := hNp p hp
      have : H₂ ≤ M₀ := le_max_right _ _
      omega
    refine ⟨le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _), ?_⟩
    have h1 := le_two_mul_div hp0 hpN
    have h3 := le_two_mul_div hq0 hqN
    calc N ≤ 2 * p * (N / p) := h1
      _ ≤ 2 * p * (2 * q * (N / p / q)) := Nat.mul_le_mul_left _ h3
      _ = 4 * q * p * (N / p / q) := by ring
      _ ≤ 4 * H₂ * H₄ * (N / p / q) := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hqH) hpH
  -- the contradiction from a near-maximal scale
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have key : ∀ σ : ℝ, |σ| = 1 → β - δ < σ * A 1 N → False := by
    intro σ hσ hbig'
    have hbigS : (β - δ) * N < σ * S 1 N := by
      rw [hAS, ← mul_div_assoc, lt_div_iff₀ hNpos] at hbig'
      exact hbig'
    -- near-maximal at every scale in `[N/K, N]`
    have hlow : ∀ M : ℕ, M ≤ N → N ≤ K * M → 7 / 8 * β ≤ σ * A 1 M := by
      intro M hMN hKM
      have hM0 : 0 < M := by
        rcases Nat.eq_zero_or_pos M with rfl | h
        · simp at hKM; omega
        · exact h
      have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
      have hKMr : (N : ℝ) ≤ K * M := by exact_mod_cast hKM
      have hb := hHBN M hMN
      have hdiff : σ * S 1 N - σ * S 1 M ≤ |S 1 N - S 1 M| := by
        have : σ * S 1 N - σ * S 1 M = σ * (S 1 N - S 1 M) := by ring
        rw [this]
        calc σ * (S 1 N - S 1 M) ≤ |σ * (S 1 N - S 1 M)| := le_abs_self _
          _ = |S 1 N - S 1 M| := by rw [abs_mul, hσ, one_mul]
      have e1 : δ * N ≤ β * M / 16 := by
        rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul_of_nonneg_left hKMr hβ0.le
        nlinarith
      have hS' : 7 / 8 * β * (M : ℝ) ≤ σ * S 1 M := by nlinarith
      rw [hAS, ← mul_div_assoc, le_div_iff₀ hMr]
      linarith
    have hG : 7 / 8 * β ≤ σ * G := by
      rw [hG, wavg_smul]
      exact wavg_ge P₂ _ _ hW₂ (fun p hp => hlow _ (hsc1 p hp).1 (hsc1 p hp).2)
    have hV : 7 / 8 * β ≤ σ * V := by
      rw [hV, wavg_smul]
      apply wavg_ge P₂ _ _ hW₂
      intro p hp
      rw [wavg_smul]
      exact wavg_ge P₁ _ _ hW₁ (fun q hq => hlow _ (hsc2 p hp q hq).1 (hsc2 p hp q hq).2)
    have : σ * (G + V) ≤ |G + V| := by
      calc σ * (G + V) ≤ |σ * (G + V)| := le_abs_self _
        _ = |G + V| := by rw [abs_mul, hσ, one_mul]
    rw [hη] at hGV
    linarith
  have hbig2 : β - δ < |A 1 N| := hbig
  rcases le_or_gt 0 (A 1 N) with hnn | hneg
  · exact key 1 (by norm_num) (by rw [abs_of_nonneg hnn] at hbig2; linarith)
  · exact key (-1) (by norm_num) (by rw [abs_of_neg hneg] at hbig2; linarith)


theorem main : H1 → H2 → H3 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5.H2 := by
  intro hnb hent hcomp k hke g hg hpos ε hε
  have hv := vanish hnb hent hcomp k hke g hg hpos
  refine ⟨0, fun H₁ _ => ⟨0, fun H₂ _ => ?_⟩⟩
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hv (ε / 2) (by positivity)
  refine ⟨(M₀ + 1) * (H₂ + 1), fun N hN => ?_⟩
  set A : ℕ → ℝ := fun M => (∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (M : ℝ) with hA
  have hAN : |A N| ≤ ε / 2 := by
    have h1 : M₀ ≤ (M₀ + 1) * (H₂ + 1) := by nlinarith
    have := hM₀ N (le_trans h1 hN)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have hAp : ∀ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, |A (N / p)| ≤ ε / 2 := by
    intro p hp
    have hpH : p ≤ H₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hle : M₀ ≤ N / p := by
      rw [Nat.le_div_iff_mul_le hp0]
      calc M₀ * p ≤ M₀ * (H₂ + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (M₀ + 1) * (H₂ + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ N := hN
    have := hM₀ (N / p) hle
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have hW : (0 : ℝ) ≤ ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ) :=
    Finset.sum_nonneg (fun p _ => by positivity)
  have havg : |(∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, A (N / p) / p) /
      (∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ))| ≤ ε / 2 := by
    rcases hW.eq_or_lt with h0 | hpos'
    · rw [← h0, div_zero, abs_zero]; positivity
    · exact abs_wavg_le_of _ _ _ hpos' hAp
  show |A N - (∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, A (N / p) / p) /
      (∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ))| ≤ ε
  calc _ ≤ |A N| + |(∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, A (N / p) / p) /
        (∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ))| := abs_sub _ _
    _ ≤ ε := by linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R2
