import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H2.R2 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H2
-- Credit: @chunter18

/-!
# Even-order Cesàro Chowla from "no bumps" and dilation-averaged vanishing

The step (Cesàro Chowla for `λ(n) ∏_{i<k} λ(n + g i)` with `k ≥ 3` odd, an even number of points) is
reduced to three statements, each a consequence of the step itself:

* `H1` (no bumps): if `limsup |A(N)| ≤ β`, then eventually `|S(N) - S(M)| ≤ β (N - M) + ε N` for
  all `M ≤ N`; no long interval carries more correlation than the initial segments. This is the
  even-order analogue of `H1` in `R1.H3.R1.H1.R2`.
* `H2` (Cesàro entropy decrement, prime by prime, before any change of scale): the even-order
  analogue of `R1.H3.R4.H3` (Tao–Teräväinen, ANT 13 (2019), Propositions 2.1–2.2 give it at almost
  all scales).
* `H3` (dilation-averaged vanishing): the logarithmic prime average over `p ∈ (H₁, H₂]` of the
  correlations with dilated shifts `p g` is eventually small. It is an averaged statement over a
  family of shift patterns, in the spirit of averaged Chowla, and needs no fixed shift to cancel.

For an even number of points the dilation identity has sign `+1`:
`λ(p m) ∏ λ(p m + p g_i) = λ(m) ∏ λ(m + g_i)`. Hence the entropy decrement says
`A_g(N/p) ≈ A_{pg}(N)` on average over `p`, so `avg_p A_g(N/p)` is small by `H3`. With
`β = limsup |A_g|` and a near-maximal scale `N`, "no bumps" gives `σ A_g(M) ≥ 7β/8` at every scale
`M ∈ [N/K, N]`, so `avg_p A_g(N/p) ≥ 7β/8` in absolute value. Hence `β = 0`. Unlike the odd case,
no comparison of single and double prime averages is needed.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H2_R2

open Filter Topology

/-- No bumps (even order): if `limsup |A(N)| ≤ β`, then eventually every interval `(M, N]` has
`|S(N) - S(M)| ≤ β (N - M) + ε N`. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ β : ℝ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        |(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ)| ≤ β + ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ N →
        |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ) -
          ∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)| ≤ β * ((N : ℝ) - M) + ε * N

/-- Entropy decrement for even-order Cesàro correlations, prime by prime, before any change of
scale. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ H₁ : ℕ, L ≤ H₁ → ∃ L' : ℕ, ∀ H₂ : ℕ, L' ≤ H₂ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
          |(∑ n ∈ Finset.Icc 1 N, ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
              (ArithmeticFunction.liouville n : ℝ) *
                ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / (N : ℝ)| / p ≤
          ε * ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ)

/-- Dilation-averaged vanishing: the logarithmic prime average of the correlations with shifts
`p g` is eventually small. -/
def H3 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ H₁ : ℕ, L ≤ H₁ → ∃ L' : ℕ, ∀ H₂ : ℕ, L' ≤ H₂ →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
          ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / (N : ℝ)) / p| ≤
          ε * ∑ p ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (p : ℝ)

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


/-- The exact dilation identity for an even number of points (sign `+1`). -/
lemma dilation_identity_even {k : ℕ} (hk : Odd k) (s : Fin k → ℕ) {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * s i) : ℝ) =
      ∑ m ∈ Finset.Icc 1 M,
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
  rw [hset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Function.Embedding.coeFn_mk]
  have hprod : ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * s i) : ℝ) =
      -∏ i : Fin k, (ArithmeticFunction.liouville (m + s i) : ℝ) := by
    simp_rw [← mul_add, liouville_prime_mul hp]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hk.neg_one_pow]
    ring
  rw [hprod, liouville_prime_mul hp]
  ring

set_option maxHeartbeats 4000000 in
/-- No bumps, the entropy decrement and dilation-averaged vanishing force every even-order Cesàro
correlation to vanish. -/
theorem vanish : H1 → H2 → H3 → ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g →
    (∀ i, 0 < g i) → Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
  intro hnb hent hdil k hk3 hko g hg hpos
  set S : ℕ → ℝ := fun M => ∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ) with hS
  set A : ℕ → ℝ := fun N => S N / N with hA
  set Sp : ℕ → ℕ → ℝ := fun p M => ∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ) with hSp
  set Ap : ℕ → ℕ → ℝ := fun p N => Sp p N / N with hAp
  set T : ℕ → ℕ → ℝ := fun p N => (∑ n ∈ Finset.Icc 1 N,
      ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) * (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / (N : ℝ) with hT
  have hSbd : ∀ M, |S M| ≤ M := fun M =>
    abs_sum_Icc_le _ (fun n => abs_term_le_one g n) M
  -- step 1: the exact identity `T_p(N) + A_{pg}(N) = p S_g(⌊N/p⌋) / N`
  have hid : ∀ p N : ℕ, p.Prime → T p N + Ap p N = p * S (N / p) / N := by
    intro p N hp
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
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ) = S (N / p) := by
      rw [hfilt]
      exact dilation_identity_even hko g hp (N / p)
    have hsum : ∑ n ∈ Finset.Icc 1 N, ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) *
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ) =
        (p : ℝ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ) - Sp p N := by
      rw [Finset.sum_filter, Finset.mul_sum]
      simp only [hSp]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> ring
    simp only [hT, hAp]
    rw [hsum, hfsum]
    ring
  -- step 1': `T_p(N) + A_{pg}(N) - A_g(⌊N/p⌋) → 0`, with no hypothesis
  have hpt : ∀ p : ℕ, p.Prime →
      Tendsto (fun N : ℕ => T p N + Ap p N - A (N / p)) atTop (𝓝 0) := by
    intro p hp
    have h3 : Tendsto (fun N : ℕ => A (N / p) - p * S (N / p) / N) atTop (𝓝 0) := by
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
      rw [Real.norm_eq_abs]
      have key : A (N / p) - p * S (N / p) / N =
          S (N / p) * (1 / ((N / p : ℕ) : ℝ) - p / N) := by
        simp only [hA]
        ring
      rw [key, abs_mul]
      have hnn : 0 ≤ 1 / ((N / p : ℕ) : ℝ) - p / N := by
        rw [sub_nonneg, div_le_div_iff₀ hNr hMr]
        linarith
      rw [abs_of_nonneg hnn]
      calc |S (N / p)| * (1 / ((N / p : ℕ) : ℝ) - p / N)
          ≤ ((N / p : ℕ) : ℝ) * (1 / ((N / p : ℕ) : ℝ) - p / N) :=
            mul_le_mul_of_nonneg_right (hSbd (N / p)) hnn
        _ = (N - p * ((N / p : ℕ) : ℝ)) / N := by field_simp
        _ ≤ p / N := by
            apply div_le_div_of_nonneg_right _ hNr.le
            linarith
    have h3' := h3.neg
    rw [neg_zero] at h3'
    refine h3'.congr (fun N => ?_)
    have := hid p N hp
    linear_combination -this
  -- `β = limsup |A(N)|`
  have hAb : ∀ N, |A N| ≤ 1 := by
    intro N
    simp only [hA]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      rw [abs_div, abs_of_pos hNr, div_le_one hNr]
      exact hSbd N
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N => |A N|) :=
    isBoundedUnder_of ⟨1, hAb⟩
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun N => |A N|) :=
    isCoboundedUnder_le_of_le atTop (fun N => abs_nonneg _)
  set β := Filter.limsup (fun N => |A N|) atTop with hβ
  by_contra hnot
  have hβ0 : 0 < β := by
    rw [Metric.tendsto_atTop] at hnot
    push_neg at hnot
    obtain ⟨ε₀, hε₀, hfr⟩ := hnot
    have hfreq : ∃ᶠ N in atTop, ε₀ ≤ |A N| := by
      rw [Filter.frequently_atTop]
      intro N₀
      obtain ⟨N, hN, hd⟩ := hfr N₀
      rw [Real.dist_eq, sub_zero] at hd
      exact ⟨N, hN, hd⟩
    exact lt_of_lt_of_le hε₀ (le_limsup_of_frequently_le hfreq hbdd)
  -- step 2: one window `P = (H₁, H₂]`, with `η = β/20`
  set η : ℝ := β / 20 with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨La, hLa⟩ := hent k hk3 hko g hg hpos η hη0
  obtain ⟨Ld, hLd⟩ := hdil k hk3 hko g hg hpos η hη0
  set H₁ := max (max La Ld) 1 with hH₁
  have hH₁1 : 1 ≤ H₁ := le_max_right _ _
  obtain ⟨La', hLa'⟩ := hLa H₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Ld', hLd'⟩ := hLd H₁ (le_trans (le_max_right _ _) (le_max_left _ _))
  set H₂ := max (max La' Ld') (2 * H₁) with hH₂
  have hH₂H₁ : 2 * H₁ ≤ H₂ := le_max_right _ _
  obtain ⟨Na, hNa⟩ := hLa' H₂ (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨Nd, hNd⟩ := hLd' H₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  set P := (Finset.Ioc H₁ H₂).filter Nat.Prime with hP
  have hW : 0 < ∑ p ∈ P, 1 / (p : ℝ) := wsum_pos hH₁1 hH₂H₁
  set W := ∑ p ∈ P, 1 / (p : ℝ) with hWdef
  have hev : ∀ᶠ N in atTop, ∀ p ∈ P, |T p N + Ap p N - A (N / p)| < η := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have := Metric.tendsto_nhds.mp (hpt p (Finset.mem_filter.mp hp).2) η hη0
    filter_upwards [this] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    exact hN
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp hev
  -- every scale used lies in `[N/K, N]`
  set K : ℕ := 2 * H₂ with hK
  have hK0 : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  set δ : ℝ := β / (16 * K) with hδ
  have hδ0 : 0 < δ := by positivity
  -- no bumps at level `β`
  have hnb' := hnb k hk3 hko g hg hpos β (fun ε hε => by
    filter_upwards [eventually_lt_of_limsup_lt (show β < β + ε by linarith) hbdd] with N hN
    exact hN.le)
  have hHB : ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, M ≤ N → |S N - S M| ≤ β * ((N : ℝ) - M) + δ * N :=
    hnb' δ hδ0
  -- a near-maximal scale beyond all thresholds
  obtain ⟨N, hbig, hN, hHBN⟩ := ((frequently_lt_of_lt_limsup hcob
      (show β - δ < β by linarith)).and_eventually ((eventually_ge_atTop
      (max (max Na Nd) (max Ne H₂))).and hHB)).exists
  have hNa' : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNd' : Nd ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNe' : Ne ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNH : H₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := by omega
  -- the three bounds at scale `N`
  have eE : ∑ p ∈ P, |T p N| / p ≤ η * W := hNa N hNa'
  have eD : |∑ p ∈ P, Ap p N / p| ≤ η * W := hNd N hNd'
  have eP := hNe N hNe'
  set G := (∑ p ∈ P, A (N / p) / p) / W with hG
  have hGb : |G| ≤ 3 * η := by
    have hsplit : G = (∑ p ∈ P, (A (N / p) - T p N - Ap p N) / p) / W +
        (∑ p ∈ P, T p N / p) / W + (∑ p ∈ P, Ap p N / p) / W := by
      rw [hG, ← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    have b1 : |(∑ p ∈ P, (A (N / p) - T p N - Ap p N) / p) / W| ≤ η := by
      apply abs_wavg_le_of P _ η hW
      intro p hp
      have := eP p hp
      rw [show A (N / p) - T p N - Ap p N = -(T p N + Ap p N - A (N / p)) by ring, abs_neg]
      exact this.le
    have b2 : |(∑ p ∈ P, T p N / p) / W| ≤ η := by
      refine (abs_wavg_le P _).trans ?_
      rw [div_le_iff₀ hW]
      exact eE
    have b3 : |(∑ p ∈ P, Ap p N / p) / W| ≤ η := by
      rw [abs_div, abs_of_pos hW, div_le_iff₀ hW]
      exact eD
    rw [hsplit]
    have t1 := abs_add_le ((∑ p ∈ P, (A (N / p) - T p N - Ap p N) / p) / W +
      (∑ p ∈ P, T p N / p) / W) ((∑ p ∈ P, Ap p N / p) / W)
    have t2 := abs_add_le ((∑ p ∈ P, (A (N / p) - T p N - Ap p N) / p) / W)
      ((∑ p ∈ P, T p N / p) / W)
    linarith
  -- the scales `⌊N/p⌋` lie in `[N/K, N]`
  have hsc : ∀ p ∈ P, N / p ≤ N ∧ N ≤ K * (N / p) := by
    intro p hp
    have hpH : p ≤ H₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hpN : p ≤ N := le_trans hpH hNH
    refine ⟨Nat.div_le_self _ _, ?_⟩
    have h1 := le_two_mul_div hp0 hpN
    calc N ≤ 2 * p * (N / p) := h1
      _ ≤ K * (N / p) := Nat.mul_le_mul_right _ (by omega)
  -- the contradiction from a near-maximal scale
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have key : ∀ σ : ℝ, |σ| = 1 → β - δ < σ * A N → False := by
    intro σ hσ hbig'
    have hbigS : (β - δ) * N < σ * S N := by
      have : σ * A N = σ * S N / N := by simp only [hA]; ring
      rw [this, lt_div_iff₀ hNpos] at hbig'
      exact hbig'
    have hlow : ∀ M : ℕ, M ≤ N → N ≤ K * M → 7 / 8 * β ≤ σ * A M := by
      intro M hMN hKM
      have hM0 : 0 < M := by
        rcases Nat.eq_zero_or_pos M with rfl | h
        · simp at hKM; omega
        · exact h
      have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
      have hKMr : (N : ℝ) ≤ K * M := by exact_mod_cast hKM
      have hb := hHBN M hMN
      have hdiff : σ * S N - σ * S M ≤ |S N - S M| := by
        have : σ * S N - σ * S M = σ * (S N - S M) := by ring
        rw [this]
        calc σ * (S N - S M) ≤ |σ * (S N - S M)| := le_abs_self _
          _ = |S N - S M| := by rw [abs_mul, hσ, one_mul]
      have e1 : δ * N ≤ β * M / 16 := by
        rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have := mul_le_mul_of_nonneg_left hKMr hβ0.le
        nlinarith
      have hS' : 7 / 8 * β * (M : ℝ) ≤ σ * S M := by nlinarith
      have : σ * A M = σ * S M / M := by simp only [hA]; ring
      rw [this, le_div_iff₀ hMr]
      linarith
    have hGl : 7 / 8 * β ≤ σ * G := by
      rw [hG, wavg_smul]
      exact wavg_ge P _ _ hW (fun p hp => hlow _ (hsc p hp).1 (hsc p hp).2)
    have : σ * G ≤ |G| := by
      calc σ * G ≤ |σ * G| := le_abs_self _
        _ = |G| := by rw [abs_mul, hσ, one_mul]
    rw [hη] at hGb
    linarith
  have hbig2 : β - δ < |A N| := hbig
  rcases le_or_gt 0 (A N) with hnn | hneg
  · exact key 1 (by norm_num) (by rw [abs_of_nonneg hnn] at hbig2; linarith)
  · exact key (-1) (by norm_num) (by rw [abs_of_neg hneg] at hbig2; linarith)

theorem main : H1 → H2 → H3 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1.H2 := by
  intro h1 h2 h3 k hk3 hko g hg hpos
  exact vanish h1 h2 h3 k hk3 hko g hg hpos

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H2_R2
