import FormalConjectures.ErdosProblems.«687»
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction Erdos687.erdos_687.variants.iwaniec.R1 of Erdős Problem 687 — iwaniec
-- Credit: @ItsNotTheGabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Shifted-sieve and Mertens reduction of Iwaniec's bound `Y(x) ≪ x²`

Following Iwaniec's 1978 paper *On the problem of Jacobsthal* (Demonstratio Math. 11, 225–231),
we reduce `Erdos687.erdos_687.variants.iwaniec` to two classical, independent theorems:

1. `H1`: **Iwaniec's shifted-sieve gap bound for primorials**: there exists `C > 0` such that
   for all sufficiently large `x`, every shift `M : ℕ`, and every interval length
   `y ≥ C * π(x)² * log(π(x)) / ∏_{p ≤ x} (1 - 1 / p)`, the interval `[M + 1, M + y]` contains
   an integer not divisible by any prime `p ≤ x`.
2. `H2`: **Mertens' third theorem lower bound**: there exists `c₀ > 0` such that
   `c₀ / log x ≤ ∏_{p ≤ x} (1 - 1 / p)` for all `x ≥ 2`.

Inside this reduction we prove unconditionally:
- `exists_shift_of_isCoveredByResidues`: Chinese Remainder Theorem reduction turning any
  residue covering of `[1, y]` by primes `p ≤ x` into a shifted interval `[M + 1, M + y]`
  containing no `x`-rough integer.
- `Y_lt_of_forall_shift_exists_rough`: upper bound `Erdos687.Y x < B` from uniform existence
  of `x`-rough integers in all shifted intervals of length `B`.
- `primeCounting_le_eight_mul_div_log`: explicit Chebyshev bound `π(x) ≤ 8 * x / log x` for
  all `x ≥ 2`, deduced from `Chebyshev.pi_le_log4_mul_div`.
- `main`: assembling `H1`, `H2`, Chebyshev's bound, and CRT into
  `(fun x : ℕ ↦ (Erdos687.Y x : ℝ)) =O[Filter.atTop] (fun x : ℕ ↦ (x : ℝ) ^ 2)`.
-/

namespace OMA.R_Erdos687_erdos_687_variants_iwaniec_R1

open Filter Finset Real

/-- Iwaniec's shifted-sieve gap bound for primorials ([Iw78]):
there exists `C > 0` such that for all sufficiently large `x : ℕ`, every shift `M : ℕ`, and
every `y : ℕ` with `C * (π(x) ^ 2 * log (π(x))) / ∏_{p ≤ x} (1 - 1 / p) ≤ y`,
the interval `[M + 1, M + y]` contains an integer not divisible by any prime `p ≤ x`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop, ∀ M y : ℕ,
    C * ((Nat.primeCounting x : ℝ) ^ 2 * Real.log (Nat.primeCounting x : ℝ)) /
      (∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) ≤ (y : ℝ) →
    ∃ n ∈ Finset.Icc (M + 1) (M + y), ∀ p ≤ x, p.Prime → ¬ (p ∣ n)

/-- Mertens' third theorem lower bound (Mertens 1874):
there exists `c₀ > 0` such that `c₀ / log x ≤ ∏_{p ≤ x} (1 - 1 / p)` for all `x ≥ 2`. -/
def H2 : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : ℕ, 2 ≤ x →
    c₀ / Real.log (x : ℝ) ≤
      ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)

lemma eulerProd_pos (x : ℕ) :
    0 < ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  linarith

lemma exists_shift_of_isCoveredByResidues {x y : ℕ} (h : Green46.IsCoveredByResidues x y) :
    ∃ M : ℕ, ∀ n ∈ Finset.Icc (M + 1) (M + y), ∃ p ≤ x, p.Prime ∧ p ∣ n := by
  obtain ⟨a, ha⟩ := h
  let t := (Finset.range (x + 1)).filter Nat.Prime
  have hs : ∀ p ∈ t, (fun p : ℕ ↦ p) p ≠ 0 :=
    fun p hp ↦ (Finset.mem_filter.mp hp).2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ ↦ p) :=
    fun p hp q hq hpq ↦
      (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).2 hpq
  let k := Nat.chineseRemainderOfFinset (fun p ↦ p - a p % p) (fun p ↦ p) t hs pp
  refine ⟨(k : ℕ), fun n hn ↦ ?_⟩
  obtain ⟨hn1, hny⟩ := Finset.mem_Icc.mp hn
  let m : ℕ := n - (k : ℕ)
  have hm_mem : m ∈ Finset.Icc 1 y := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨p, hpx, hp, hpm⟩ := ha m hm_mem
  have hpt : p ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpx), hp⟩
  have hkp : (k : ℕ) ≡ p - a p % p [MOD p] := k.2 p hpt
  have hnm : (k : ℕ) + m = n := by omega
  have hsum : n ≡ (p - a p % p) + a p [MOD p] := by
    rw [← hnm]
    exact hkp.add hpm
  have hrem_le : a p % p ≤ p := (Nat.mod_lt (a p) hp.pos).le
  have hdiv_eq : (p - a p % p) + a p = p * (1 + a p / p) := by
    have hdm := Nat.div_add_mod (a p) p
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hzero : (p - a p % p) + a p ≡ 0 [MOD p] := by
    rw [hdiv_eq]
    exact Nat.modEq_zero_iff_dvd.mpr ⟨1 + a p / p, rfl⟩
  have hdvd : p ∣ n := Nat.modEq_zero_iff_dvd.mp (hsum.trans hzero)
  exact ⟨p, hpx, hp, hdvd⟩

lemma Y_lt_of_forall_shift_exists_rough {x B : ℕ} (hB : 0 < B)
    (h : ∀ M : ℕ, ∃ n ∈ Finset.Icc (M + 1) (M + B), ∀ p ≤ x, p.Prime → ¬ (p ∣ n)) :
    Erdos687.Y x < B := by
  have hnotB : ¬ Green46.IsCoveredByResidues x B := by
    intro hcov
    obtain ⟨M, hM⟩ := exists_shift_of_isCoveredByResidues hcov
    obtain ⟨n, hn, hrough⟩ := h M
    obtain ⟨p, hpx, hp, hpn⟩ := hM n hn
    exact hrough p hpx hp hpn
  have hle : ∀ y ∈ {y : ℕ | Green46.IsCoveredByResidues x y}, y ≤ B - 1 := by
    intro y hy
    by_contra hgt
    have hBy : B ≤ y := by omega
    apply hnotB
    obtain ⟨a, ha⟩ := hy
    refine ⟨a, fun m hm ↦ ha m ?_⟩
    obtain ⟨hm1, hmB⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨hm1, hmB.trans hBy⟩
  have h0 : (0 : ℕ) ∈ {y : ℕ | Green46.IsCoveredByResidues x y} := by
    refine ⟨fun _ ↦ 0, fun m hm ↦ ?_⟩
    simp at hm
  have hsup : Erdos687.Y x ≤ B - 1 := csSup_le ⟨0, h0⟩ hle
  omega

lemma primeCounting_le_self (x : ℕ) : Nat.primeCounting x ≤ x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE x ⊆ (Finset.range (x + 1)).erase 0 := by
    intro p hp
    rw [Finset.mem_erase, Finset.mem_range]
    have hp' := Nat.mem_primesLE.mp hp
    exact ⟨hp'.2.ne_zero, Nat.lt_succ_of_le hp'.1⟩
  calc
    (Nat.primesLE x).card ≤ ((Finset.range (x + 1)).erase 0).card :=
      Finset.card_le_card hsub
    _ = x := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.succ_pos x)), Finset.card_range]
      omega

lemma one_le_primeCounting {x : ℕ} (hx : 2 ≤ x) : 1 ≤ Nat.primeCounting x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact Finset.card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨hx, Nat.prime_two⟩⟩

lemma primeCounting_le_eight_mul_div_log {x : ℕ} (hx : 2 ≤ x) :
    (Nat.primeCounting x : ℝ) ≤ 8 * (x : ℝ) / Real.log (x : ℝ) := by
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by positivity
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  rw [Nat.floor_natCast] at hpi
  have hlog_sqrt : Real.log √(x : ℝ) = Real.log (x : ℝ) / 2 := Real.log_sqrt hx0
  have hterm1 : Real.log 4 * (x : ℝ) / Real.log √(x : ℝ) ≤ 6 * (x : ℝ) / Real.log (x : ℝ) := by
    rw [hlog_sqrt]
    have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hrewrite : Real.log 4 * (x : ℝ) / (Real.log (x : ℝ) / 2) =
        (2 * Real.log 4) * (x : ℝ) / Real.log (x : ℝ) := by
      field_simp
    rw [hrewrite]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hx0) hlogx_pos.le
  have hterm2 : √(x : ℝ) ≤ 2 * (x : ℝ) / Real.log (x : ℝ) := by
    rw [le_div_iff₀ hlogx_pos]
    have hsqrt_pos : 0 < √(x : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log √(x : ℝ) ≤ √(x : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hlogx_eq : Real.log (x : ℝ) = 2 * Real.log √(x : ℝ) := by linarith
    calc
      √(x : ℝ) * Real.log (x : ℝ) = 2 * (√(x : ℝ) * Real.log √(x : ℝ)) := by
        rw [hlogx_eq]; ring
      _ ≤ 2 * (√(x : ℝ) * √(x : ℝ)) := by
        gcongr
      _ = 2 * (x : ℝ) := by
        rw [Real.mul_self_sqrt hx0]
  have hsum : 6 * (x : ℝ) / Real.log (x : ℝ) + 2 * (x : ℝ) / Real.log (x : ℝ) =
      8 * (x : ℝ) / Real.log (x : ℝ) := by ring
  linarith

theorem main : H1 → H2 → type_of% @Erdos687.erdos_687.variants.iwaniec := by
  rintro ⟨C, hC, hIw⟩ ⟨c₀, hc₀, hMert⟩
  let K : ℝ := 64 * C / c₀ + 1
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [hIw, eventually_ge_atTop 2] with x hIw_x hx2
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by positivity
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hpi_ge1 : (1 : ℝ) ≤ (Nat.primeCounting x : ℝ) := by
    exact_mod_cast one_le_primeCounting hx2
  have hpi_le_x : (Nat.primeCounting x : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast primeCounting_le_self x
  have hpi_pos : (0 : ℝ) < (Nat.primeCounting x : ℝ) := by linarith
  have hlog_pi_nonneg : 0 ≤ Real.log (Nat.primeCounting x : ℝ) := Real.log_nonneg hpi_ge1
  have hlog_pi_le : Real.log (Nat.primeCounting x : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log hpi_pos hpi_le_x
  have hpi_ub : (Nat.primeCounting x : ℝ) ≤ 8 * (x : ℝ) / Real.log (x : ℝ) :=
    primeCounting_le_eight_mul_div_log hx2
  have hV_pos : 0 < ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    eulerProd_pos x
  have hV_lb : c₀ / Real.log (x : ℝ) ≤
      ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    hMert x hx2
  have hnum_le :
      (Nat.primeCounting x : ℝ) ^ 2 * Real.log (Nat.primeCounting x : ℝ) ≤
        64 * (x : ℝ) ^ 2 / Real.log (x : ℝ) := by
    have hsq : (Nat.primeCounting x : ℝ) ^ 2 ≤ (8 * (x : ℝ) / Real.log (x : ℝ)) ^ 2 := by
      gcongr
    calc
      (Nat.primeCounting x : ℝ) ^ 2 * Real.log (Nat.primeCounting x : ℝ)
          ≤ (8 * (x : ℝ) / Real.log (x : ℝ)) ^ 2 * Real.log (x : ℝ) := by
            gcongr
      _ = 64 * (x : ℝ) ^ 2 / Real.log (x : ℝ) := by
            field_simp
            ring
  have hratio_le :
      C * ((Nat.primeCounting x : ℝ) ^ 2 * Real.log (Nat.primeCounting x : ℝ)) /
        (∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) ≤
          (64 * C / c₀) * (x : ℝ) ^ 2 := by
    have hnum_nn : 0 ≤ C * ((Nat.primeCounting x : ℝ) ^ 2 * Real.log (Nat.primeCounting x : ℝ)) := by
      positivity
    have hden_pos : 0 < c₀ / Real.log (x : ℝ) := div_pos hc₀ hlogx_pos
    calc
      C * ((Nat.primeCounting x : ℝ) ^ 2 * Real.log (Nat.primeCounting x : ℝ)) /
          (∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))
          ≤ C * (64 * (x : ℝ) ^ 2 / Real.log (x : ℝ)) / (c₀ / Real.log (x : ℝ)) := by
            gcongr
      _ = (64 * C / c₀) * (x : ℝ) ^ 2 := by
            field_simp
  let B : ℕ := ⌈(64 * C / c₀) * (x : ℝ) ^ 2⌉₊ + 1
  have hB_pos : 0 < B := Nat.succ_pos _
  have hB_ge :
      C * ((Nat.primeCounting x : ℝ) ^ 2 * Real.log (Nat.primeCounting x : ℝ)) /
        (∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)) ≤ (B : ℝ) := by
    have hceil : (64 * C / c₀) * (x : ℝ) ^ 2 ≤ (⌈(64 * C / c₀) * (x : ℝ) ^ 2⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hsucc : (⌈(64 * C / c₀) * (x : ℝ) ^ 2⌉₊ : ℝ) ≤ (B : ℝ) := by
      dsimp [B]
      push_cast
      linarith
    exact hratio_le.trans (hceil.trans hsucc)
  have hY_lt : Erdos687.Y x < B :=
    Y_lt_of_forall_shift_exists_rough hB_pos (fun M ↦ hIw_x M B hB_ge)
  have hY_le_ceil : (Erdos687.Y x : ℝ) ≤ (⌈(64 * C / c₀) * (x : ℝ) ^ 2⌉₊ : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ hY_lt
  have hceil_lt : (⌈(64 * C / c₀) * (x : ℝ) ^ 2⌉₊ : ℝ) < (64 * C / c₀) * (x : ℝ) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hx2_ge1 : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
  have hY_bound : (Erdos687.Y x : ℝ) ≤ K * (x : ℝ) ^ 2 := by
    dsimp [K]
    nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact hY_bound

end OMA.R_Erdos687_erdos_687_variants_iwaniec_R1



/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction Erdos687.erdos_687.variants.iwaniec.R1.H1.R1 of step Erdos687.erdos_687.variants.iwaniec.R1.H1
-- Credit: @JamesSlash

/-!
# Iwaniec's shifted-sieve gap bound from the strong prime number theorem

* `H1`: the prime number theorem with the de la Vallée Poussin error term, in the form
  `StrongPNT` of the PrimeNumberTheoremAnd project: `ψ(x) - x = O(x exp(-c √(log x)))`.
* `H2`: Iwaniec's theorem ([I78, Corollary], H. Iwaniec, *On the problem of Jacobsthal*,
  Demonstratio Math. 11 (1978)) conditional on the strong prime number theorem: if `m` consecutive
  integers are each divisible by one of `r ≥ 2` given primes, then `m ≤ C (r log r)²`.
  The Lean development jasondavies/iwaniec-linear-sieve derives it from `StrongPNT` through
  Iwaniec's linear sieve [I71].
* `main`: take the `r = π(x) ≥ 2` primes `p ≤ x`. By the elementary half of Mertens' third
  theorem, `∏_{p ≤ x} (1 - 1/p) ≤ 1 / log (x + 1) ≤ 1 / log r` (the helper lemmas for it are
  copied from the merged proof of Erdos360.erdos_360.R1.H2, PR #2521). Hence an interval of length
  `y ≥ C r² log r / ∏ (1 - 1/p)` has `y ≥ C (r log r)²`, which is too long to be covered by `H2`.
-/

namespace OMA.R_Erdos687_erdos_687_variants_iwaniec_R1_H1_R1

open Finset

/-- The strong prime number theorem (`StrongPNT` in PrimeNumberTheoremAnd). -/
def H1 : Prop :=
  ∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
    (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))

/-- Iwaniec's bound for Jacobsthal's problem, assuming the strong prime number theorem. -/
def H2 : Prop :=
  (∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
    (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) →
  ∃ C : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ≤ S.card →
    ∀ (x : ℤ) (m : ℕ), (∀ k < m, ∃ p ∈ S, (p : ℤ) ∣ x + k) →
      (m : ℝ) ≤ C * ((S.card : ℝ) * Real.log S.card) ^ 2

lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ a ∈ Finset.range M, r ^ a ≤ (1 - r)⁻¹ := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have hsum : (1 - r) * ∑ a ∈ Finset.range M, r ^ a = 1 - r ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [← one_div, le_div_iff₀ h1, mul_comm, hsum]
  linarith [pow_nonneg hr0 M]

lemma sum_mult_smooth_le (f : ℕ → ℝ) (hf0 : ∀ a, 0 ≤ f a) (hf1 : f 1 = 1)
    (hfmul : ∀ a b, f (a * b) = f a * f b) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (hfQ : ∀ p ∈ Q, f p < 1) (M : ℕ) :
    ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ Q), f k ≤
      ∏ p ∈ Q, (1 - f p)⁻¹ := by
  classical
  induction Q using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.subset_empty, Nat.primeFactors_eq_empty]
    have hsub : (Finset.Icc 1 M).filter (fun k => k = 0 ∨ k = 1) ⊆ {1} := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hk ⊢
      omega
    calc
      ∑ k ∈ (Finset.Icc 1 M).filter (fun k => k = 0 ∨ k = 1), f k
          ≤ ∑ k ∈ ({1} : Finset ℕ), f k := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf0 _
      _ = 1 := by simp [hf1]
  | insert p Q hpQ ih =>
    have hp : p.Prime := hQ p (Finset.mem_insert_self p Q)
    have hfp1 : f p < 1 := hfQ p (Finset.mem_insert_self p Q)
    have hQ' : ∀ q ∈ Q, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hfQ' : ∀ q ∈ Q, f q < 1 := fun q hq => hfQ q (Finset.mem_insert_of_mem hq)
    let S₁ := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ insert p Q)
    let S₀ := (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ Q)
    let g : ℕ → ℕ × ℕ := fun k => (k.factorization p, k / p ^ (k.factorization p))
    have hginj : Set.InjOn g S₁ := by
      intro k₁ _ k₂ _ h
      calc
        k₁ = p ^ (k₁.factorization p) * (k₁ / p ^ (k₁.factorization p)) :=
          (Nat.mul_div_cancel' (Nat.ordProj_dvd k₁ p)).symm
        _ = p ^ (g k₁).1 * (g k₁).2 := rfl
        _ = p ^ (g k₂).1 * (g k₂).2 := by rw [h]
        _ = k₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd k₂ p)
    have hgmem : ∀ k ∈ S₁, g k ∈ Finset.range (M + 1) ×ˢ S₀ := by
      intro k hk
      simp only [S₁, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkM⟩, hkp⟩ := hk
      have hk0 : k ≠ 0 := by omega
      have hpow_dvd : p ^ (k.factorization p) ∣ k := Nat.ordProj_dvd k p
      have hpow_le : p ^ (k.factorization p) ≤ k := Nat.ordProj_le p hk0
      have ha_lt : k.factorization p < M + 1 := by
        have h2a : 2 ^ (k.factorization p) ≤ p ^ (k.factorization p) :=
          Nat.pow_le_pow_left hp.two_le _
        have hlt : k.factorization p < 2 ^ (k.factorization p) := Nat.lt_two_pow_self
        omega
      have hm1 : 1 ≤ k / p ^ (k.factorization p) := Nat.div_pos hpow_le (pow_pos hp.pos _)
      have hmM : k / p ^ (k.factorization p) ≤ M := (Nat.div_le_self k _).trans hkM
      have hm_not_dvd : ¬ p ∣ k / p ^ (k.factorization p) := by
        have hm0 : k / p ^ (k.factorization p) ≠ 0 := by omega
        rw [hp.dvd_iff_one_le_factorization hm0, Nat.factorization_div hpow_dvd]
        simp [hp.factorization]
      have hmQ : (k / p ^ (k.factorization p)).primeFactors ⊆ Q := by
        intro q hq
        have hq_mem : q ∈ k.primeFactors := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpow_dvd) hk0 hq
        have hqp : q ≠ p := by
          intro hqe
          subst hqe
          exact hm_not_dvd (Nat.dvd_of_mem_primeFactors hq)
        exact (Finset.mem_insert.mp (hkp hq_mem)).resolve_left hqp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha_lt,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmM⟩, hmQ⟩⟩
    have hf_pow : ∀ a : ℕ, f (p ^ a) = (f p) ^ a := by
      intro a
      induction a with
      | zero => simp [hf1]
      | succ a iha => rw [pow_succ, hfmul, iha, pow_succ]
    have hf_g : ∀ k : ℕ, f k = (f p) ^ (g k).1 * f (g k).2 := by
      intro k
      calc
        f k = f (p ^ (k.factorization p) * (k / p ^ (k.factorization p))) := by
            rw [Nat.mul_div_cancel' (Nat.ordProj_dvd k p)]
        _ = f (p ^ (k.factorization p)) * f (k / p ^ (k.factorization p)) := hfmul _ _
        _ = (f p) ^ (g k).1 * f (g k).2 := by rw [hf_pow]
    have hsum_le : ∑ k ∈ S₁, f k ≤
        ∑ x ∈ Finset.range (M + 1) ×ˢ S₀, (f p) ^ x.1 * f x.2 := by
      calc
        ∑ k ∈ S₁, f k = ∑ k ∈ S₁, (f p) ^ (g k).1 * f (g k).2 :=
          Finset.sum_congr rfl fun k _ => hf_g k
        _ = ∑ x ∈ S₁.image g, (f p) ^ x.1 * f x.2 :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => (f p) ^ x.1 * f x.2) hginj).symm
        _ ≤ ∑ x ∈ Finset.range (M + 1) ×ˢ S₀, (f p) ^ x.1 * f x.2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
            exact hgmem k hk
          · intro x _ _
            exact mul_nonneg (pow_nonneg (hf0 p) _) (hf0 _)
    have hprod_sum : ∑ x ∈ Finset.range (M + 1) ×ˢ S₀, (f p) ^ x.1 * f x.2 =
        (∑ a ∈ Finset.range (M + 1), (f p) ^ a) * ∑ m ∈ S₀, f m := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only
      rw [← Finset.mul_sum]
    have hgeom : ∑ a ∈ Finset.range (M + 1), (f p) ^ a ≤ (1 - f p)⁻¹ :=
      geom_sum_le_inv_one_sub (hf0 p) hfp1 (M + 1)
    have hih : ∑ m ∈ S₀, f m ≤ ∏ q ∈ Q, (1 - f q)⁻¹ := ih hQ' hfQ'
    have hS0_nonneg : 0 ≤ ∑ m ∈ S₀, f m := Finset.sum_nonneg fun _ _ => hf0 _
    have hinv_nonneg : 0 ≤ (1 - f p)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hfp1).le
    rw [Finset.prod_insert hpQ]
    calc
      ∑ k ∈ S₁, f k ≤ (∑ a ∈ Finset.range (M + 1), (f p) ^ a) * ∑ m ∈ S₀, f m :=
        hsum_le.trans_eq hprod_sum
      _ ≤ (1 - f p)⁻¹ * ∏ q ∈ Q, (1 - f q)⁻¹ :=
        mul_le_mul hgeom hih hS0_nonneg hinv_nonneg

lemma log_add_one_le_sum_inv (w : ℕ) :
    Real.log (w + 1 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 w, (m : ℝ)⁻¹ := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le w))]
    have hw0 : (0 : ℝ) < (w + 1 : ℕ) := by positivity
    have hw1 : (0 : ℝ) < (w + 2 : ℕ) := by positivity
    have hlog : Real.log ((w + 1 + 1 : ℕ) : ℝ) - Real.log ((w + 1 : ℕ) : ℝ) ≤
        ((w + 1 : ℕ) : ℝ)⁻¹ := by
      have hdiv : (0 : ℝ) < ((w + 1 + 1 : ℕ) : ℝ) / ((w + 1 : ℕ) : ℝ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hdiv
      rw [Real.log_div hw1.ne' hw0.ne'] at h1
      have h2 : ((w + 1 + 1 : ℕ) : ℝ) / ((w + 1 : ℕ) : ℝ) - 1 = ((w + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp
        ring
      linarith
    push_cast at hlog ih ⊢
    linarith


lemma prod_one_sub_inv_primesLE_le (w : ℕ) (hw : 1 ≤ w) :
    ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) ≤ (Real.log (w + 1 : ℝ))⁻¹ := by
  have hlog_pos : 0 < Real.log (w + 1 : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < w + 1)
  have hsub : Finset.Icc 1 w ⊆ (Finset.Icc 1 w).filter (fun k => k.primeFactors ⊆ Nat.primesLE w) := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨hk, fun p hp => ?_⟩
    have hkm := (Finset.mem_Icc.mp hk).2
    have hpk : p ≤ k := Nat.le_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨hpk.trans hkm, Nat.prime_of_mem_primeFactors hp⟩
  have hsum : ∑ m ∈ Finset.Icc 1 w, (m : ℝ)⁻¹ ≤ ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹)⁻¹ := by
    calc
      ∑ m ∈ Finset.Icc 1 w, (m : ℝ)⁻¹
          ≤ ∑ m ∈ (Finset.Icc 1 w).filter (fun k => k.primeFactors ⊆ Nat.primesLE w), (m : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹)⁻¹ := by
        apply sum_mult_smooth_le (fun k => (k : ℝ)⁻¹) (fun _ => by positivity) (by simp)
          (fun a b => by push_cast; ring) (Nat.primesLE w)
          (fun p hp => Nat.prime_of_mem_primesLE hp)
          (fun p hp => by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
            have : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
            linarith) w
  have hprod_inv : Real.log (w + 1 : ℝ) ≤ (∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹))⁻¹ := by
    calc
      Real.log (w + 1 : ℝ) ≤ ∑ m ∈ Finset.Icc 1 w, (m : ℝ)⁻¹ := log_add_one_le_sum_inv w
      _ ≤ ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹)⁻¹ := hsum
      _ = (∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹))⁻¹ := by rw [Finset.prod_inv_distrib]
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  exact (le_inv_comm₀ hlog_pos hprod_pos).mp hprod_inv

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_iwaniec_R1.H1 := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2 h1
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with x hx M y hy
  by_contra hno
  push_neg at hno
  set S := (Finset.range (x + 1)).filter Nat.Prime with hSdef
  have hSP : S = Nat.primesLE x := (Nat.primesLE_eq_filter_range x).symm
  have hScard : S.card = Nat.primeCounting x := by
    rw [hSP, Nat.primesLE_card_eq_primeCounting]
  have h2S : 2 ≤ S.card := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [hSdef, Finset.mem_filter, Finset.mem_range]
      rcases hp with rfl | rfl
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨by omega, Nat.prime_three⟩
    have := Finset.card_le_card hsub
    simpa using this
  have hcov : ∀ k < y, ∃ p ∈ S, (p : ℤ) ∣ ((M + 1 : ℕ) : ℤ) + k := by
    intro k hk
    obtain ⟨p, hpx, hp, hpd⟩ := hno (M + 1 + k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    refine ⟨p, ?_, ?_⟩
    · rw [hSdef, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp⟩
    · have hd : ((p : ℕ) : ℤ) ∣ ((M + 1 + k : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpd
      push_cast at hd ⊢
      exact hd
  have hm := hC S (fun p hp => (Finset.mem_filter.mp hp).2) h2S ((M + 1 : ℕ) : ℤ) y hcov
  -- Mertens: the Euler product is at most `1 / log (x + 1)`
  have hV := prod_one_sub_inv_primesLE_le x (by omega)
  rw [← hSP] at hV
  have hVpos : 0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := OMA.R_Erdos687_erdos_687_variants_iwaniec_R1.eulerProd_pos x
  set V := ∏ p ∈ S, (1 - (p : ℝ)⁻¹) with hVdef
  set r : ℝ := (S.card : ℝ) with hrdef
  have hr2 : (2 : ℝ) ≤ r := by rw [hrdef]; exact_mod_cast h2S
  have hrx : r ≤ (x : ℝ) := by
    rw [hrdef, hScard]
    exact_mod_cast OMA.R_Erdos687_erdos_687_variants_iwaniec_R1.primeCounting_le_self x
  have hL : 0 < Real.log r := Real.log_pos (by linarith)
  have hLx : Real.log r ≤ Real.log ((x : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have hlogx1 : 0 < Real.log ((x : ℝ) + 1) := Real.log_pos (by
    have : (3 : ℝ) ≤ x := by exact_mod_cast hx
    linarith)
  -- `1 / V ≥ log (x + 1) ≥ log r`
  have hinvV : Real.log r ≤ V⁻¹ := by
    have : Real.log ((x : ℝ) + 1) ≤ V⁻¹ := by
      have h := (le_inv_comm₀ hVpos hlogx1).mp (by simpa using hV)
      exact h
    linarith
  have hy' : (|C| + 1) * (r ^ 2 * Real.log r) / V ≤ (y : ℝ) := by
    rw [hrdef, hScard] at *
    simpa [hScard] using hy
  have hbig : (|C| + 1) * (r * Real.log r) ^ 2 ≤ (y : ℝ) := by
    have hpos : 0 ≤ (|C| + 1) * (r ^ 2 * Real.log r) := by positivity
    calc (|C| + 1) * (r * Real.log r) ^ 2 = (|C| + 1) * (r ^ 2 * Real.log r) * Real.log r := by ring
      _ ≤ (|C| + 1) * (r ^ 2 * Real.log r) * V⁻¹ := mul_le_mul_of_nonneg_left hinvV hpos
      _ = (|C| + 1) * (r ^ 2 * Real.log r) / V := by rw [div_eq_mul_inv]
      _ ≤ y := hy'
  have hrl : 0 < (r * Real.log r) ^ 2 := by positivity
  have hCabs : C * (r * Real.log r) ^ 2 ≤ |C| * (r * Real.log r) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hrl.le
  have hm' : (y : ℝ) ≤ C * (r * Real.log r) ^ 2 := by simpa [hrdef] using hm
  nlinarith

end OMA.R_Erdos687_erdos_687_variants_iwaniec_R1_H1_R1


noncomputable section
lemma Ŕ : type_of% @norm_pos_iff := @norm_pos_iff
lemma ŕ : type_of% @mul_le_mul := @mul_le_mul
lemma Ŗ : type_of% @mul_assoc := @mul_assoc
lemma ŗ : type_of% @lt_trans := @lt_trans
lemma Ř : type_of% @one_mul := @one_mul
lemma ř : type_of% @sub_ne_zero := @sub_ne_zero
lemma Ś : type_of% @Metric.mem_closedBall := @Metric.mem_closedBall
lemma ś : type_of% @norm_mul := @norm_mul
lemma Ŝ : type_of% @le_trans := @le_trans
lemma ŝ : type_of% @Complex.mem_reProdIm := @Complex.mem_reProdIm
lemma Ş : type_of% @one_ne_zero := @one_ne_zero
lemma ş : type_of% @mul_ne_zero := @mul_ne_zero
lemma Š : type_of% @Finset.prod_ne_zero_iff := @Finset.prod_ne_zero_iff
lemma š : type_of% @add_assoc := @add_assoc
lemma Ţ : type_of% @abs_le := @abs_le
lemma ţ : type_of% @norm_div := @norm_div
lemma Ť : type_of% @mul_comm := @mul_comm
lemma ť : type_of% @lt_of_lt_of_le := @lt_of_lt_of_le
lemma Ŧ : type_of% @sub_zero := @sub_zero
lemma ŧ : type_of% @norm_nonneg := @norm_nonneg
lemma Ũ : type_of% @Nat.cast_ne_zero := @Nat.cast_ne_zero
lemma ũ : type_of% @mul_one := @mul_one
lemma Ū : type_of% @div_pos := @div_pos
lemma ū : type_of% @sub_eq_zero := @sub_eq_zero
lemma Ŭ : type_of% @pow_ne_zero := @pow_ne_zero
lemma ŭ : type_of% @le_max_left := @le_max_left
lemma Ů : type_of% @le_max_right := @le_max_right
lemma ů : type_of% @le_of_lt := @le_of_lt
lemma Ű : type_of% @zero_lt_one := @zero_lt_one
lemma 𝓇 : type_of% @norm_ne_zero_iff := @norm_ne_zero_iff
abbrev ŏ := Real.log
abbrev œ : type_of% @AnalyticOnNhd := @AnalyticOnNhd
abbrev Œ : type_of% @deriv := @deriv
abbrev ő : type_of% @Metric.closedBall := @Metric.closedBall
abbrev Ő : type_of% @analyticOrderNatAt := @analyticOrderNatAt
abbrev Ŏ := riemannZeta
abbrev Ὧ := Finset.range
abbrev ὰ : type_of% @IntervalIntegrable := @IntervalIntegrable
abbrev ά : type_of% @DifferentiableAt := @DifferentiableAt
abbrev ὲ : type_of% @HasDerivAt := @HasDerivAt
abbrev έ : type_of% @starRingEnd := @starRingEnd
abbrev ὴ := LSeries.term
abbrev ή := Real.arctan
abbrev ὶ := Chebyshev.psi
abbrev ί := Complex.re
abbrev ὸ : type_of% @Filter.Tendsto := @Filter.Tendsto
abbrev ὺ : type_of% @AnalyticAt := @AnalyticAt
abbrev ὼ : type_of% @IsPreconnected := @IsPreconnected
abbrev ώ := Complex.im
abbrev ᾀ := ENNReal.ofReal
abbrev ᾃ : type_of% @Set.EqOn := @Set.EqOn
abbrev Ὡ := Real.exp
abbrev Ὣ := ArithmeticFunction.vonMangoldt
abbrev Ὤ := Real.sqrt
abbrev Ὦ : type_of% @Metric.ball := @Metric.ball
lemma 𝓩 : type_of% @mul_le_mul_of_nonneg_left := @mul_le_mul_of_nonneg_left
lemma 𝓪 : type_of% @riemannZeta_ne_zero_of_one_lt_re := @riemannZeta_ne_zero_of_one_lt_re
lemma 𝓫 : type_of% @ArithmeticFunction.vonMangoldt_nonneg := @ArithmeticFunction.vonMangoldt_nonneg
lemma 𝓬 : type_of% @mul_le_mul_of_nonneg_right := @mul_le_mul_of_nonneg_right
lemma 𝓭 : type_of% @Complex.norm_real := @Complex.norm_real
lemma 𝓮 : type_of% @differentiableAt_const := @differentiableAt_const
lemma 𝓯 : type_of% @Real.rpow_nonneg := @Real.rpow_nonneg
lemma 𝓰 : type_of% @Real.log_pos := @Real.log_pos
lemma 𝓱 : type_of% @Real.log_le_log := @Real.log_le_log
lemma 𝓲 : type_of% @Complex.abs_im_le_norm := @Complex.abs_im_le_norm
lemma 𝓳 : type_of% @Complex.norm_cpow_eq_rpow_re_of_pos := @Complex.norm_cpow_eq_rpow_re_of_pos
lemma 𝓴 : type_of% @abs_of_pos := @abs_of_pos
lemma 𝓵 : type_of% @div_eq_mul_inv := @div_eq_mul_inv
lemma 𝓶 : type_of% @Complex.ne_zero_of_re_pos := @Complex.ne_zero_of_re_pos
lemma 𝓷 : type_of% @Real.log_nonneg := @Real.log_nonneg
lemma 𝓸 : type_of% @Metric.ball_subset_closedBall := @Metric.ball_subset_closedBall
lemma 𝓹 : type_of% @Metric.closedBall_subset_closedBall := @Metric.closedBall_subset_closedBall
lemma 𝓺 : type_of% @mul_nonneg := @mul_nonneg
lemma 𝓻 : type_of% @Real.norm_eq_abs := @Real.norm_eq_abs
lemma 𝓼 : type_of% @ArithmeticFunction.LSeriesSummable_vonMangoldt := @ArithmeticFunction.LSeriesSummable_vonMangoldt
lemma 𝓽 : type_of% @Or.inl := @Or.inl
lemma 𝓾 : type_of% @riemannZeta_ne_zero_of_one_le_re := @riemannZeta_ne_zero_of_one_le_re
lemma 𝓿 : type_of% @div_le_div_of_nonneg_left := @div_le_div_of_nonneg_left
lemma 𝔀 : type_of% @analyticAt_const := @analyticAt_const
lemma 𝔁 : type_of% @sq_nonneg := @sq_nonneg
lemma 𝔂 : type_of% @differentiableAt_riemannZeta := @differentiableAt_riemannZeta
lemma 𝔃 : type_of% @DifferentiableAt.const_cpow := @DifferentiableAt.const_cpow
lemma 𝔄 : type_of% @intervalIntegral.norm_integral_le_of_norm_le_const := @intervalIntegral.norm_integral_le_of_norm_le_const
lemma 𝔅 : type_of% @sub_eq_add_neg := @sub_eq_add_neg
lemma 𝔇 : type_of% @div_nonneg := @div_nonneg
lemma 𝔈 : type_of% @congr_arg := @congr_arg
lemma 𝔉 : type_of% @one_div := @one_div
lemma 𝔊 : type_of% @Complex.norm_natCast_cpow_of_re_ne_zero := @Complex.norm_natCast_cpow_of_re_ne_zero
lemma 𝔍 : type_of% @continuous_const := @continuous_const
lemma 𝔎 : type_of% @self_mem_nhdsWithin := @self_mem_nhdsWithin
lemma 𝔏 : type_of% @intervalIntegral.integral_congr := @intervalIntegral.integral_congr
lemma 𝔐 : type_of% @nhdsWithin_le_nhds := @nhdsWithin_le_nhds
lemma 𝔑 : type_of% @Set.Finite.mem_toFinset := @Set.Finite.mem_toFinset
lemma 𝔒 : type_of% @norm_add_le_of_le := @norm_add_le_of_le
lemma 𝔓 : type_of% @measurableSet_Ioi := @measurableSet_Ioi
lemma 𝔔 : type_of% @Real.sqrt_eq_rpow := @Real.sqrt_eq_rpow
lemma 𝔖 : type_of% @Real.rpow_le_rpow_of_exponent_le := @Real.rpow_le_rpow_of_exponent_le
lemma 𝔗 : type_of% @ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div := @ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
lemma 𝔘 : type_of% @hasDerivAt_id := @hasDerivAt_id
lemma 𝔙 : type_of% @Complex.continuous_re := @Complex.continuous_re
lemma 𝔚 : type_of% @Filter.eventually_gt_atTop := @Filter.eventually_gt_atTop
lemma 𝔛 : type_of% @intervalIntegral.integral_add := @intervalIntegral.integral_add
lemma 𝔜 : type_of% @Real.exp_nonneg := @Real.exp_nonneg
lemma 𝔞 : type_of% @Nat.cast_nonneg := @Nat.cast_nonneg
lemma 𝔟 : type_of% @Pi.sub_apply := @Pi.sub_apply
lemma 𝔠 : type_of% @Real.norm_of_nonneg := @Real.norm_of_nonneg
lemma 𝔡 : type_of% @zero_le_one := @zero_le_one
lemma 𝔢 : type_of% @norm_neg := @norm_neg
lemma 𝔣 : type_of% @Real.rpow_two := @Real.rpow_two
lemma 𝔤 : type_of% @Real.rpow_add := @Real.rpow_add
lemma 𝔥 : type_of% @Finset.sum_congr := @Finset.sum_congr
lemma 𝔦 : type_of% @mem_closedBall_iff_norm := @mem_closedBall_iff_norm
lemma 𝔧 : type_of% @neg_div := @neg_div
lemma 𝔨 : type_of% @div_mul_cancel₀ := @div_mul_cancel₀
lemma 𝔩 : type_of% @convex_halfSpace_re_gt := @convex_halfSpace_re_gt
lemma 𝔪 : type_of% @abs_mul := @abs_mul
lemma 𝔬 : type_of% @norm_add_le := @norm_add_le
lemma 𝔭 : type_of% @inv_anti₀ := @inv_anti₀
lemma 𝔮 : type_of% @div_le_iff₀ := @div_le_iff₀
lemma 𝔯 : type_of% @Or.inr := @Or.inr
lemma 𝔰 : type_of% @Continuous.const_cpow := @Continuous.const_cpow
lemma 𝔱 : type_of% @Finset.mul_sum := @Finset.mul_sum
lemma 𝔲 : type_of% @tendsto_nhds_unique := @tendsto_nhds_unique
lemma 𝔳 : type_of% @differentiableAt_id := @differentiableAt_id
lemma 𝔴 : type_of% @analyticOnNhd_const := @analyticOnNhd_const
lemma 𝔵 : type_of% @abs_of_nonneg := @abs_of_nonneg
lemma 𝔶 : type_of% @Real.rpow_neg := @Real.rpow_neg
lemma 𝔷 : type_of% @tendsto_const_nhds := @tendsto_const_nhds
lemma 𝔸 : type_of% @one_add_one_eq_two := @one_add_one_eq_two
lemma 𝔹 : type_of% @intervalIntegral.integral_const_mul := @intervalIntegral.integral_const_mul
lemma 𝔻 : type_of% @continuousAt_const := @continuousAt_const
lemma 𝔼 : type_of% @Complex.re_le_norm := @Complex.re_le_norm
lemma Q₀ : type_of% @isOpen_lt := @isOpen_lt
lemma 𝔾 : type_of% @Finset.sum_nonneg := @Finset.sum_nonneg
lemma 𝕀 : type_of% @pow_le_pow_left₀ := @pow_le_pow_left₀
lemma 𝕁 : type_of% @le_rfl := @le_rfl
lemma 𝕂 : type_of% @intervalIntegral.integral_of_le := @intervalIntegral.integral_of_le
lemma 𝕃 : type_of% @Set.mapsTo_image := @Set.mapsTo_image
lemma 𝕄 : type_of% @DifferentiableAt.fun_finsetProd := @DifferentiableAt.fun_finsetProd
lemma 𝕆 : type_of% @riemannZeta_eulerProduct_tprod := @riemannZeta_eulerProduct_tprod
lemma 𝕊 : type_of% @Complex.cpow_eq_zero_iff := @Complex.cpow_eq_zero_iff
lemma 𝕋 : type_of% @eq_or_ne := @eq_or_ne
lemma 𝕌 : type_of% @Set.mem_ofPred_eq := @Set.mem_ofPred_eq
lemma 𝕍 : type_of% @subset_rfl := @subset_rfl
lemma 𝕎 : type_of% @abs_nonneg := @abs_nonneg
lemma 𝕏 : type_of% @Finset.sum_range_add_sum_Ico := @Finset.sum_range_add_sum_Ico

section
lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (ű : ά ℂ e z) :
    ά ℝ (λ x : ℝ ↦ e x) z :=
  ű.hasDerivAt.comp_ofReal.differentiableAt
end
section
open Complex Set Topology
open scoped Interval
variable {z w : ℂ} {c : ℝ}
def À (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]
lemma left_not_mem_uIoo {a b : ℝ} : a ∉ uIoo a b :=
  λ ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
lemma right_not_mem_uIoo {a b : ℝ} : b ∉ uIoo a b :=
  λ ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
lemma ne_left_of_mem_uIoo {a b c : ℝ} (ű : c ∈ uIoo a b) : c ≠ a :=
  λ h ↦ left_not_mem_uIoo (h ▸ ű)
lemma ne_right_of_mem_uIoo {a b c : ℝ} (ű : c ∈ uIoo a b) : c ≠ b :=
  λ h ↦ right_not_mem_uIoo (h ▸ ű)
lemma Á (z w : ℂ) : À z w ⊆ Rectangle z w := by
  intro x ű
  obtain ⟨⟨h | h⟩ | h⟩ | h := ű
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩
lemma Â {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (À z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [À, mem_union, not_or]
  exact ⟨⟨⟨λ ű ↦ h.2.2.1 ű.2, λ ű ↦ h.1 ű.1⟩, λ ű ↦ h.2.2.2 ű.2⟩,
    λ ű ↦ h.2.1 ű.1⟩
lemma Ã {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (uIoo z.re w.re) ×ℂ (uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, interior_reProdIm, uIoo, uIcc,
    interior_Icc]
lemma Ä (z w : ℂ) :
    MapsTo (λ (y : ℝ) ↦ ↑z.re + ↑y * I) [[z.im, w.im]] (À z w) :=
  (𝕃 _ _).mono 𝕍 λ _ ↦
    by simp_all [verticalSegment_eq, À]
lemma Å (z w : ℂ) :
    MapsTo (λ (y : ℝ) ↦ ↑w.re + ↑y * I) [[z.im, w.im]] (À z w) :=
  (𝕃 _ _).mono 𝕍 λ _ ↦
    by simp_all [verticalSegment_eq, À]
lemma Æ (z w : ℂ) :
    MapsTo (λ (x : ℝ) ↦ ↑x + z.im * I) [[z.re, w.re]] (À z w) :=
  (𝕃 _ _).mono 𝕍 λ _ ↦
    by simp_all [horizontalSegment_eq, À]
lemma Ç (z w : ℂ) :
    MapsTo (λ (x : ℝ) ↦ ↑x + w.im * I) [[z.re, w.re]] (À z w) :=
  (𝕃 _ _).mono 𝕍 λ _ ↦
    by simp_all [horizontalSegment_eq, À]
lemma È {z w p : ℂ}
    (Ų : Rectangle z w ∈ 𝓝 p) :
    p ∉ À z w := by
  refine disjoint_right.mp (Â ?_) rfl
  have ű := Ã.mp Ų
  exact ⟨ne_left_of_mem_uIoo ű.1, ne_right_of_mem_uIoo ű.1,
    ne_left_of_mem_uIoo ű.2, ne_right_of_mem_uIoo ű.2⟩
end
section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x Ŷ ŵ y Ŵ ų σ : ℝ}
def É (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
def Ê (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
def Ë (f : ℂ → E) (z w : ℂ) : E :=
    É f z.re w.re z.im - É f z.re w.re w.im +
    Ê f w.re z.im w.im - Ê f z.re z.im w.im
abbrev Ì (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • Ë f z w
abbrev Í (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
lemma Î [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (ų : s ∈ nhds c)
    (Ų : Í f (s \ {c}))
    (Ŵ : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      Í g s ∧ ᾃ f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove ų Ų Ŵ,
    λ z ű ↦ if h : z = c then (ű.2 h).elim
      else by simp [h]⟩
lemma Í.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : Í f U)
    (hU : Rectangle z w ⊆ U) :
    Ë f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
lemma Ï (h : ᾃ f g (À z w)) :
    Ë f z w = Ë g z w := by
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine 𝔏 λ _ _ ↦ h ?_
  · exact 𝓽 <| 𝓽 <| 𝓽 ⟨by simpa, by simp⟩
  · exact 𝓽 <| 𝔯 ⟨by simpa, by simp⟩
  · exact 𝔯 ⟨by simp, by simpa⟩
  · exact 𝓽 <| 𝓽 <| 𝔯 ⟨by simp, by simpa⟩
lemma Ð (h : ᾃ f g (À z w)) :
    Ì f z w = Ì g z w := by
  rw [Ì, Ï h]
def Ñ (f : ℂ → E) (z w : ℂ) : Prop :=
    ὰ (λ x ↦ f (x + z.im * I)) volume z.re w.re ∧
    ὰ (λ x ↦ f (x + w.im * I)) volume z.re w.re ∧
    ὰ (λ y ↦ f (w.re + y * I)) volume z.im w.im ∧
    ὰ (λ y ↦ f (z.re + y * I)) volume z.im w.im
lemma Ñ.add {f g : ℂ → E}
    (hf : Ñ f z w) (hg : Ñ g z w) :
    Ë (f + g) z w = Ë f z w + Ë g z w := by
  dsimp [Ë, É, Ê]
  have h₁ := 𝔛 hf.1 hg.1
  have h₂ := 𝔛 hf.2.1 hg.2.1
  have h₃ := 𝔛 hf.2.2.1 hg.2.2.1
  have h₄ := 𝔛 hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  all_goals (simp; abel)
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectangleBorder_integrable (ű : ContinuousOn f (À z w)) :
    Ñ f z w :=
  ⟨(ű.comp (by fun_prop) (Æ z w)).intervalIntegrable,
    (ű.comp (by fun_prop) (Ç z w)).intervalIntegrable,
    (ű.comp (by fun_prop) (Å z w)).intervalIntegrable,
    (ű.comp (by fun_prop) (Ä z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectangleBorderIntegrable (ű : ContinuousOn f (Rectangle z w)) :
    Ñ f z w :=
  ContinuousOn.rectangleBorder_integrable (ű.mono (Á z w))
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectangleBorderNoPIntegrable
    (Ų : ContinuousOn f (Rectangle z w \ {p})) (ű : p ∉ À z w) :
    Ñ f z w := by
  refine ContinuousOn.rectangleBorder_integrable (Ų.mono (subset_sdiff.mpr ?_))
  exact ⟨Á z w, disjoint_singleton_right.mpr ű⟩
lemma Í.rectangleBorderIntegrable'
    (Ų : Í f (Rectangle z w \ {p})) (ű : Rectangle z w ∈ nhds p) :
    Ñ f z w :=
  Ų.continuousOn.rectangleBorderNoPIntegrable (È ű)
lemma Í.rectangleBorderIntegrable (ű : Í f (Rectangle z w)) :
    Ñ f z w := ű.continuousOn.rectangleBorderIntegrable
lemma Ë.translate (f : ℂ → E) (z w p : ℂ) :
    Ë (λ s ↦ f (s - p)) z w = Ë f (z - p) (w - p) := by
  simp_rw [Ë, É, Ê, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]
lemma Ë.translate' (f : ℂ → E) (z w p : ℂ) :
    Ì (λ s ↦ f (s - p)) z w = Ì f (z - p) (w - p) := by
  simp_rw [Ì, Ë.translate]
lemma inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [inv_def, 𝓵]
  congr <;> simp [conj_ofReal, normSq] <;> ring
lemma Ò (ű : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  grind [𝔁 x, sq_pos_iff.mpr ű]
lemma Ó (ű : y ≠ 0) :
    Continuous λ x ↦ x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add 𝔍) (λ _ ↦ Ò ű)
lemma Ô (Ų : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    ŏ (x₂ ^ 2 + y ^ 2) / 2 - ŏ (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := ŏ (x ^ 2 + y ^ 2) / 2
  have ŵ {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have ű {x} : ὲ f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (ŵ.log (Ò Ų)).div_const 2 using 1
    field_simp
  have Ŵ : Œ f = λ x ↦ x / (x ^ 2 + y ^ 2) := funext (λ _ ↦ ű.deriv)
  have ų : Continuous (Œ f) := by simpa only [Ŵ] using Ó Ų
  simp_rw [← ű.deriv]
  exact integral_deriv_eq_sub (λ _ _ ↦ ű.differentiableAt) (ų.intervalIntegrable _ _)
lemma Õ (ű : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = ή (x₂ / y) - ή (x₁ / y) := by
  nth_rewrite 1 [← 𝔨 x₁ ű, ← 𝔨 x₂ ű]
  simp_rw [← mul_integral_comp_mul_right, ← 𝔹,
    ← integral_one_div_one_add_sq]
  exact 𝔏 λ x _ ↦ by
    field_simp
    ring
lemma Ö (ű : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (ŏ (x₂ ^ 2 + y ^ 2) / 2 - ŏ (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (ή (x₂ / y) - ή (x₁ / y)) := by
  have Ŵ {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring
    simp_rw [inv_re_add_im]
    ring
  have ų : ὰ (λ x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact 𝔍.mul (continuous_ofReal.comp (Ó ű))
  have Ų : ὰ (λ x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine 𝔍.div (by fun_prop) (λ x ↦ ?_)
    norm_cast
    exact Ò ű
  simp_rw [𝔏 (λ _ _ ↦ Ŵ), integral_sub ų Ų, mul_div_assoc]
  norm_cast
  simp_rw [𝔹, integral_ofReal,
    Ô ű, Õ ű]
lemma Ø (ű : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (ŏ (y₂ ^ 2 + (-x) ^ 2) / 2 - ŏ (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (ή (y₂ / -x) - ή (y₁ / -x)) := by
  have ų {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have ŵ : x + y * I ≠ 0 := by
      contrapose! ű
      simpa using 𝔈 re ű
    have Ŵ : y + I * ↑(-x) ≠ 0 := by
      contrapose! ű
      simpa using 𝔈 im ű
    field_simp [*]
    push_cast
    ring
    simp
  have Ų : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [ų, Ö Ų]
lemma Ù {z w c : ℂ}
    (Ų : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (ű : 0 < w.im) :
    Ë (λ s ↦ c / s) z w = 2 * I * π * c := by
  simp [Ë, É, Ê]
  rw [Ø Ų.ne, Ø h3.ne.symm]
  rw [Ö h2.ne, Ö ű.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos Ų <| inv_pos.mpr ű
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg Ų <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr ű
  ring
  simp only [𝔉, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring
  simp
  ring
lemma Ú
    (Ų : z.re ≤ w.re) (ų : z.im ≤ w.im)
    (ű : Rectangle z w ∈ 𝓝 p) :
    Ì (λ s ↦ c / (s - p)) z w = c := by
  simp [Ã, uIoo_of_le Ų, uIoo_of_le ų, ŝ] at ű
  rw [Ë.translate', Ì]
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [Ù]
  all_goals simp [*]
lemma Û {f g : ℂ → ℂ} {z w p A : ℂ}
    (ų : z.re ≤ w.re) (Ŵ : z.im ≤ w.im)
    (ű : Rectangle z w ∈ 𝓝 p) (ŵ : Í g (Rectangle z w))
    (Ų : ᾃ (f - λ s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    Ì f z w = A := by
  have principalPart' : ᾃ f (g + (λ s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    λ s Ŷ ↦ by rw [Pi.add_apply, ← Ų Ŷ, 𝔟, sub_add_cancel]
  have : ᾃ f (g + (λ s ↦ A / (s - p))) (À z w) :=
    principalPart'.mono <| subset_sdiff.mpr
      ⟨Á z w,
        disjoint_singleton_right.mpr
          (È ű)⟩
  rw [Ð this]
  have Ź :=
    ŵ.rectangleBorderIntegrable
  have Ÿ : Í (λ s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact λ x ź ↦ by
          rw [ř]
          exact ź
    · rintro s ⟨_, Ŷ⟩
      exact Ŷ
  have ŷ :=
    Í.rectangleBorderIntegrable' Ÿ ű
  rw [Ì, Ñ.add Ź ŷ, smul_add]
  rw [ŵ.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact Ú ų Ŵ ű
lemma Ü {f : ℂ → ℂ} {p : ℂ}
    (ű : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp [isBigO_iff, one_mem, CStarRing.norm_of_mem_unitary] at ű
  obtain ⟨c, Ŷ⟩ := ű
  dsimp [Filter.Eventually, nhdsWithin] at Ŷ
  rw [mem_inf_principal'] at Ŷ
  obtain ⟨U, Ź, ⟨Ų, ŵ⟩⟩ := mem_nhds_iff.mp Ŷ
  use U
  constructor
  · exact IsOpen.mem_nhds Ų ŵ
  · refine bddAbove_def.mpr ?_
    use c
    intro y Ÿ
    simp at Ÿ
    obtain ⟨x, ⟨Ŵ, ų⟩, ŷ⟩ := Ÿ
    rw [← ŷ]
    simpa [ų] using Ź Ŵ
lemma Ý {z w p : ℂ} {f : ℂ → ℂ}
    (ŵ : ContinuousOn f (Rectangle z w \ {p}))
    (ų : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, ű, ŷ⟩ := Ü ų
  rw [mem_nhds_iff] at ű
  obtain ⟨W, Ŵ, Ŷ, Ų⟩ := ű
  set U := Rectangle z w
  have : U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp
    constructor
    · intro ⟨xu, x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨Ź, Ÿ⟩ | ⟨⟨Ź, Ÿ⟩, h3⟩
      · refine ⟨Ź, ?_⟩
        intro h
        rw [← h] at Ų
        exact Ÿ Ų
      · tauto
  rw [this, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ Ŷ
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply ŵ.norm.mono
      apply sdiff_subset_sdiff_right
      simpa
  · exact ŷ.mono
      (image_mono <| sdiff_subset_sdiff_left <| subset_trans inter_subset_right Ŵ)
lemma Þ {f : ℂ → ℂ} {z w p A : ℂ}
    (Ų : z.re ≤ w.re) (ų : z.im ≤ w.im)
    (ű : Rectangle z w ∈ 𝓝 p) (ŷ : Í f (Rectangle z w \ {p}))
    (ŵ : (f - (λ s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    Ì f z w = A := by
  set g := f - (λ s ↦ A / (s - p))
  have Ŵ : Í g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub ŷ
    intro s Ź
    have : s - p ≠ 0 := ř.mpr Ź.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := Ý Ŵ.continuousOn ŵ
  obtain ⟨h, ⟨Ŷ, Ÿ⟩⟩ := Î ű Ŵ this
  exact Û Ų ų ű Ŷ Ÿ
end
section
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
def ß (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
lemma à : AEStronglyMeasurable ß := by
  unfold ß
  fun_prop
lemma á {x : ℝ} (ű : 0 ≤ x) : |ß x| ≤ 1 / 2 := by
  unfold ß
  refine Ţ.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le ű]
  · grind [Nat.lt_succ_floor x]
lemma â (c : 𝕜) (ų : a ≤ b) (Ų : ὰ (Œ f) volume a b)
    (ű : ∀ t ∈ Set.Icc a b, ά ℝ f t) :
    ∫ t in a..b, (t + c) * Œ f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le ų] at ű
  have : ∀ t ∈ [[a, b]], ὲ (λ (t : ℝ) ↦ t + c) 1 t := by
    intro t Ŵ
    simp
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace ű := λ t Ŵ ↦ (ű t Ŵ).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this ű (by simp) Ų]
  simp
lemma ã (ha : 0 ≤ a) (Ų : a ≤ b) (ű : ContinuousOn (Œ f) [[a, b]]) :
    ὰ (λ t ↦ Œ f t * ß t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ ű
  rw [intervalIntegrable_iff']
  apply Measure.integrableOn_of_bounded (by simp) (by have := à; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x ų
  rw [Set.uIcc_of_le Ų, Set.mem_Icc] at ų
  norm_cast
  exact á (by grind)
lemma ä (ha : 0 ≤ a) (ų : a ≤ b)
    (Ų : ∀ t ∈ Set.Icc a b, ά ℝ f t) (ű : ContinuousOn (Œ f) [[a, b]]) :
    ∫ t in a..b, Œ f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, Œ f t * ß t := by
  calc
  _ = ∫ t in a..b, (Œ f t * (t + 1 / 2) -Œ f t * ß t) := by
    congr
    ext
    simp [ß]
    push_cast
    ring
  _ = (∫ t in a..b, Œ f t * (t + 1 / 2)) - ∫ t in a..b, Œ f t * ß t := intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (ã ha ų ű)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [Ť]
    rw [â _ ų ű.intervalIntegrable Ų]
lemma å (ha : 0 ≤ a) (ų : a ≤ b)
    (ű : ∀ t ∈ Set.Icc a b, ά ℝ f t)
    (Ų : ContinuousOn (Œ f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * ß a - f b * ß b + (∫ t in a..b, f t) + ∫ t in a..b, Œ f t * ß t  := by
  have := sum_mul_eq_sub_sub_integral_mul (λ _ ↦ 1) ha ų ű (Set.uIcc_of_le ų ▸ Ų).integrableOn_Icc
  simp at this
  rw [this, ← 𝕂 ų]
  rw [ä ha ų ű Ų]
  unfold ß
  push_cast
  ring
end
end
section
open Complex Topology Filter Interval Set Asymptotics
lemma æ (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [𝓵, cpow_neg]
lemma ç {s : ℂ} (s_ne_one : s ≠ 1) :
  ὺ ℂ Ŏ s := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz using 𝔂 hz
lemma è {s : ℂ} (ű : s ≠ 1) :
    ά ℂ (Œ Ŏ) s := by
  exact (ç ű).deriv.differentiableAt
lemma é {f g : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (Ų : Í g U) (ű : U ∈ 𝓝 p) {A : ℂ}
    (ų : (f - (λ s ↦ A * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    (f * g - (λ s ↦ A * g p * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have ŵ : (f * g - λ s ↦ A * g p * (s - p)⁻¹) =
      (f - λ s ↦ A * (s - p)⁻¹) * g + λ s ↦ A * slope g p s := by
    ext s; simp [slope_def_field]; ring
  rw [ŵ]
  have ŷ : g =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    ((Ų.continuousOn.continuousWithinAt (mem_of_mem_nhds ű)).continuousAt
      ű).norm.isBoundedUnder_le.isBigO_one ℂ |>.mono inf_le_left
  have Ŷ : slope g p =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    ((hasDerivAt_iff_tendsto_slope.mp (Ų.differentiableAt ű).hasDerivAt).norm.isBoundedUnder_le).isBigO_one ℂ
  have Ŵ : ((f - λ s ↦ A * (s - p)⁻¹) * g) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    rw [← ũ (1 : ℂ → ℂ)]; exact ų.mul ŷ
  exact Ŵ.add (Ŷ.const_mul_left A)
def ê (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Ὧ (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
lemma ë (N : ℕ) (s : ℂ) : (ê) N s =
    (∑ n ∈ Ὧ (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [ê, æ]; ring
lemma differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (ű : 0 < x) :
    ά ℝ (λ (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := λ z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [ű])
lemma one_div_cpow_eq {s : ℂ} {x : ℝ} (ű : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast ű, neg_add_cancel, cpow_zero]
lemma ì {φ : ℝ → ℂ} {a b : ℝ} (Ŵ : 0 ≤ a) (ű : a < b)
    (ų : ∀ x ∈ [[a, b]], ὲ φ (Œ φ x) x)
    (Ų : ContinuousOn (Œ φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * Œ φ x := by
  rw [uIcc_of_le ű.le] at ų
  convert å Ŵ ű.le (λ t Ŷ ↦ (ų t Ŷ).differentiableAt) Ų using 1
  unfold ß
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * Œ φ x = -∫ (t : ℝ) in a..b, Œ φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring!
  rw [← intervalIntegral.integral_neg]
  refine 𝔏 λ x ŵ ↦ ?_
  rw [uIcc_of_le ű.le, mem_Icc] at ŵ
  rw [← Int.natCast_floor_eq_floor (by grind)]
  norm_cast
  push_cast
  ring
lemma í {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (ű : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at ű
  grind [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]
lemma î {a b : ℕ} {s : ℂ} (ű : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine 𝔏 λ x Ų ↦ one_div_cpow_eq ?_
    exact (í ha Ų).ne'
  · norm_cast; ring
  · right; refine ⟨(by grind), ?_⟩
    exact λ Ų ↦ (lt_self_iff_false 0).mp <| í ha Ų
lemma ï {s : ℂ} {x : ℝ} (ű : 0 < x) :
    ὲ (λ (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (Œ (λ (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (differentiableAt_cpow_const_of_ne s ű) (by simp [cpow_eq_zero_iff, ű.ne'])
lemma ð {s : ℂ} (Ų : s ≠ 0) {x : ℝ} (Ŷ : 0 < x) :
    Œ (λ (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (λ (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have ű : r + 1 ≠ 0 := λ ŷ ↦ by simp [neg_ne_zero.mpr Ų, r] at ŷ
  have Ŵ : r ≠ -1 := λ ŷ ↦ (ŷ ▸ ű) <| by grind
  have ų := hasDerivAt_ofReal_cpow_const' Ŷ.ne' Ŵ
  have := ų.deriv ▸ deriv_const_mul (-s) (ų).differentiableAt
  convert! this using 2
  · ext y
    by_cases ŵ : (y : ℂ) = 0
    · simp [ŵ, Ų, zero_cpow, ű]
    · have : (y : ℂ) ^ s ≠ 0 := λ Ÿ ↦ ŵ ((𝕊 _ _).mp Ÿ).1
      simp [cpow_neg, r]
      field_simp
  · simp [r]
    ring
lemma ñ {s : ℂ} (ű : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (Œ (λ (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (λ (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    λ x Ų ↦ ð ű <| í ha Ų
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact λ x Ų ↦ ofReal_mem_slitPlane.mpr <| í ha Ų
lemma ò {a b : ℕ} {s : ℂ} (Ŵ : s ≠ 1) (ű : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := λ (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := λ (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have ŵ : ∀ x ∈ [[(a : ℝ), b]], 0 < x := λ x ŷ ↦ í ha ŷ
  have Ŷ : ∀ x ∈ [[(a : ℝ), b]], ὲ φ (Œ φ x) x :=
    λ x ŷ ↦ ï (ŵ x ŷ)
  have ų : ∀ x ∈ [[(a : ℝ), b]], Œ φ x = φ' x := fun x ŷ ↦ ð ű (ŵ x ŷ)
  have Ų := ñ ű ha
  convert ì (by grind) (by exact_mod_cast ha.2) Ŷ Ų using 1
  · congr <;> simp [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← 𝔹]
    simp_rw [mul_div, ← mul_div, φ, î Ŵ ha]
    conv => rhs; rw [𝔅]
    congr; any_goals norm_cast; simp only [𝔉, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, 𝔏]
    simp only [φ, 𝔉] at ų
    intro x ŷ; simp_rw [ų x ŷ, φ']; ring
lemma ó (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  Ţ.mpr ⟨(by grind [Int.lt_floor_add_one x]), (by grind [Int.floor_le x])⟩
open MeasureTheory in
lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma ô {N : ℕ} {f : ℕ → ℂ} (Ų : Summable f) :
    ὸ (λ (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat Ų (m := ∑' (n : ℕ), f n) |>.mp Ų.hasSum
  have ű := 𝔷 (α := ℕ) (x := ∑ i ∈ Ὧ N, f i) (f := atTop)
  have := Tendsto.sub this ű
  rw [← Ų.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [mem_atTop (N + 1)]
  intro M ų
  rw [Finset.sum_Ico_eq_sub]
  grind
lemma cpow_tendsto {s : ℂ} (Ų : 1 < s.re) :
    Tendsto (λ (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have ű : (1 - s).re ≠ 0 := by simp; grind
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [𝔊 _ (ű)]
  rw [(by simp : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [Ų]
lemma cpow_inv_tendsto {s : ℂ} (ű : 0 < s.re) :
    Tendsto (λ (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, 𝔊 _ <| ne_of_gt ű]
  apply Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop ű).comp tendsto_natCast_atTop_atTop
lemma õ : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ó
lemma ö {N : ℕ} {s : ℂ} (ű : 1 < s.re) :
    ὸ (λ k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := λ (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have Ų := summable_one_div_nat_cpow.mpr ű
  simp_rw [Finset.Ioc_eq_Ico]
  convert ô (f := λ n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp [f]
  · rwa [summable_nat_add_iff (k := 1)]
lemma ø {N : ℕ} (Ų : 0 < N) {s : ℂ} (ű : 0 < s.re) :
    MeasureTheory.IntegrableOn (λ (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, ų⟩ := õ
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert ų; simp only [← 𝓭]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [ű])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact λ _ _ ↦ trivial) Int.measurable_floor
lemma ù {N : ℕ} (Ŵ : 0 < N) {s : ℂ} (ű : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have Ų : s ≠ 0 := λ ŵ ↦ by grind [zero_re ▸ ŵ ▸ ű]
  have ų : s ≠ 1 := λ ŵ ↦ (lt_self_iff_false _).mp <| one_re ▸ ŵ ▸ ű
  apply 𝔲 (X := ℂ) (Y := ℕ) (l := atTop)
    (f := λ k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Tendsto.congr'
      (f₁ := λ (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply eventually_atTop.mpr
      use N + 1
      intro k Ŷ
      exact ò (a := N) (b := k) ų Ų ⟨Ŵ, Ŷ⟩
    · exact ö ű
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto ű |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, Ř, 𝔉, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by grind)
    · simp_rw [mul_comm_div, Ř, 𝔉, cpow_neg]; exact 𝔷
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (λ (n : ℕ) ↦ (n : ℝ)))
        (ø Ŵ <| by grind) tendsto_natCast_atTop_atTop
open MeasureTheory in
lemma ú : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact Q₀ (g := λ (z : ℂ) ↦ z.re) (by continuity) (by continuity)
open MeasureTheory in
lemma û {r : ℝ} (Ŵ : r < 0) {N : ℕ} (ű : 0 < N) :
    IntegrableOn (λ (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖ŏ x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := λ x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x ŵ; left; contrapose! ű with h; exact_mod_cast h ▸ mem_Ici.mp ŵ
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x ŵ; simp; contrapose! ű with h; exact_mod_cast h ▸ mem_Ici.mp ŵ
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by grind) |>.isBigO
    rw [isBigO_iff_eventually, eventually_atTop] at this
    obtain ⟨C, ź⟩ := this
    have Ź := ź C (by simp)
    rw [isBigO_atTop_iff_eventually_exists]
    have := eventually_atTop.mp Ź
    obtain ⟨x₀, ŷ ⟩ := this
    filter_upwards [Ź, mem_atTop x₀, mem_atTop 1]
    intro x ŵ Ÿ Ŷ
    use C
    intro y Ż
    simp
    simp at ŵ
    have Ų : 0 < y := by grind
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← 𝔤 Ų]; ring
    rw [this, 𝔪]
    have ų : y ≥ x₀ := by grind
    have := ŷ y ų
    simp at this
    rw [← Ŗ, Ť C, Ŗ]
    exact 𝓩 (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [ű]) |>.mpr
      (by linarith [Ŵ])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
open MeasureTheory in
lemma ü {N : ℕ} (ų : 0 < N) {s : ℂ} (Ų : 0 < s.re) :
    IntegrableOn (λ (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-ŏ x)) (Ioi N)
    volume := by
  simp_rw [Ŗ]
  obtain ⟨c, Ŵ⟩ := õ
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← 𝔅]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ 𝔍.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp; grind [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp; grind [mem_Ioi.mp hx]
    · simp
      have := û (r := -s.re) (by grind) ų
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp
      left
      have ű : 0 < x := by grind [mem_Ioi.mp hx]
      simp [𝓳 ű, Real.abs_rpow_of_nonneg ű.le,
        abs_eq_self.mpr ű.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (λ _ _ ↦ trivial) Int.measurable_floor
  · apply ae_of_all
    convert Ŵ with _ x; simp only [← 𝓭]; simp
open MeasureTheory in
lemma ý {N : ℕ} (ŵ : 0 < N) {s : ℂ} (ž : s ∈ {s | 0 < s.re}) :
  ὲ (λ z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- ŏ x)) s := by
  simp at ž
  set f : ℝ → ℂ := λ x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := λ s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := λ s x ↦ (x : ℂ) ^ (- s - 1) * (- ŏ x) * f x
  set ε := s.re / 2
  have Ż : 0 < ε := by aesop
  set bound : ℝ → ℝ := λ x ↦ |x ^ (- s.re / 2 - 1)| * |ŏ x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have Ÿ : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, λ ⦃a⦄ a ↦ a, Q₀ 𝔍 𝔙, ž⟩
    filter_upwards [this] with z ż
    convert! ø ŵ ż |>.aestronglyMeasurable using 1
    simp [F, f]; ext x; ring
  have ź : Integrable (F s) μ := by
    convert! ø ŵ ž |>.integrable using 1
    simp [F, f]; ext x; ring
  have Ŷ : AEStronglyMeasurable (F' s) μ := by
    convert! ü ŵ ž |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring
  have ų : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      λ x ſ ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp ſ
  have ű : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have Ŵ :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Ὦ s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict ű] with x ſ
    intro z ż
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(ŏ x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, 𝔉, neg_mul, 𝔢, ś, norm_real, 𝓻,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(ŏ x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(ŏ x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp [𝓳 (by linarith)]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [Ť, ← Ŗ]
      apply 𝓬 ?_ <| 𝕎 _
      simp [ε, dist_eq] at ż
      apply Ŝ (b := 1 * |x ^ (-z.re - 1)|)
      · apply 𝓬 (Ŝ (ó _) (by grind)) <| 𝕎 _
      · simp_rw [Ř, Real.abs_rpow_of_nonneg (by grind : 0 ≤ x)]
        apply 𝔖 <| le_abs.mpr (by left; exact ſ.le)
        have := Ţ.mp <| Ŝ (abs_re_le_norm (z-s)) ż.le
        simp [neg_le_sub_iff_le_add] at this
        grind [this.1]
  have ŷ : ∀ᵐ x ∂μ, ∀ z ∈ Ὦ s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset ų
    exact Ŵ
  have Ų : Integrable bound μ := by
    simp [bound]
    convert! û (r := -s.re / 2) (by grind) ŵ using 0
  have Ź : ∀ᵐ x ∂μ, ∀ z ∈ Ὦ s ε, ὲ (λ w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset ų
    filter_upwards [Ŵ, self_mem_ae_restrict ű] with x _ Ž
    intro z ż
    convert! HasDerivAt.mul_const (c := λ (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -ŏ x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := λ w ↦ -w-1) (h' := -1) (h₂ := λ w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * ŏ x) (x := z) ?_ ?_ using 0
    · simp; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := λ w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp [mul_eq_mul_left_iff, cpow_eq_zero_iff]
        left
        rw [ofReal_log]
        grind
      · right
        intro h
        simp [ε, dist_eq, neg_eq_iff_eq_neg.mp <| ū.mp h] at ż
        have := (Ţ.mp <| Ŝ (abs_re_le_norm (-1-s)) ż.le).1
        simp [neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        grind
    · apply 𝔘 _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Ὦ s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s Ż)
    Ÿ ź Ŷ ŷ Ų Ź).2 using 3
  · ext a; simp [F, f]; ring
  · simp [F', f]; ring
def þ (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Ὧ (N + 1), -1 / (n : ℂ) ^ s * ŏ n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + ŏ N * N ^ (1 - s) / (1 - s)) +
    ŏ N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- ŏ x))
lemma ÿ {N : ℕ} (ű : 0 < N) (s : ℂ) :
    ὲ (λ x ↦ -(N : ℂ) ^ (-x) / 2) (-((- ŏ N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [Ť]
lemma Ā (N : ℕ) {z : ℂ} (ű : z ≠ 0) :
    ὲ (λ z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (ŏ N * N ^ z / z)) z := by
  simp_rw [𝓵]
  convert! HasDerivAt.mul (c := λ z ↦ - (N : ℂ) ^ z) (d := λ z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * ŏ N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp
    ring
  · simp
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (𝔘 z)
      (by simp [ű]) using 1
    simp
  · exact hasDerivAt_inv ű
lemma ā {N : ℕ} (ų : 0 < N) {s : ℂ} (Ų : 0 < s.re) (ű : s ≠ 1) :
    ὲ ((ê) N) (þ N s) s := by
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := λ z ↦ -(N : ℂ) ^ z / z) (h := λ z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - ŏ (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring
    · exact Ā N (by rw [ř]; exact ű.symm)
    · convert! hasDerivAt_const s _ |>.sub (𝔘 _) using 1; simp
  · convert! ÿ ų s using 1; simp
  · simp_rw [æ, neg_add, ← 𝔅]
    convert! 𝔘 s |>.mul <| ý ų Ų using 1
lemma Ă {N : ℕ} (ű : 0 < N) :
    Í ((ê) N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  λ _ ⟨hs₁, hs₂⟩ ↦ (ā ű hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma ă :
    Í (Ŏ) {s : ℂ | s ≠ 1} := by
  intro z ű
  simp at ű
  exact (𝔂 ű).differentiableWithinAt
lemma Ą {N : ℕ} (Ŵ : 0 < N) {s : ℂ} (Ų : 0 < s.re) (ű : s ≠ 1) :
    (ê) N s = Ŏ s := by
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have ź : œ ℂ Ŏ U :=
    (ă.analyticOnNhd isOpen_ne).mono λ _ h ↦ h.1
  have Ź : œ ℂ (ê N) U := (Ă Ŵ).analyticOnNhd ú
  have Α (p : ℂ → Prop) (h : Convex ℝ {z | p z}) : ὼ {z | p z} := h.isPreconnected
  have ſ : ὼ ({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) :=
    (𝔩 1).isPreconnected.union (2 + I) (by simp) (by simp)
      ((𝔩 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have ž : ὼ (({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) ∪ {z : ℂ | 0 < z.re ∧ z.im < 0}) :=
    ſ.union (2 - I) (𝓽 (by simp)) (by simp)
      ((𝔩 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have Ž : ὼ ((({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) ∪ {z : ℂ | 0 < z.re ∧ z.im < 0}) ∪ {z : ℂ | 0 < z.re ∧ z.re < 1}) :=
    ž.union (1 / 2 + I) (𝓽 (𝔯 (by simp))) (by norm_num)
      ((𝔩 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have Ÿ : U = ((({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) ∪ {z : ℂ | 0 < z.re ∧ z.im < 0}) ∪ {z : ℂ | 0 < z.re ∧ z.re < 1}) := by
    ext z; simp [U, mem_union, Complex.ext_iff]
    constructor
    · rintro ⟨hne, hre⟩
      rcases lt_trichotomy z.re 1 with h | h | h
      · exact 𝔯 ⟨hre, h⟩
      · rcases lt_or_gt_of_ne (hne h) with ŷ | ŷ
        · exact 𝓽 (𝔯 ⟨hre, ŷ⟩)
        · exact 𝓽 (𝓽 (𝔯 ⟨hre, ŷ⟩))
      · exact 𝓽 (𝓽 (𝓽 h))
    · rintro (((h | ⟨hre, ŷ⟩) | ⟨hre, ŷ⟩) | ⟨hre, hlt⟩)
      · exact ⟨λ h' ↦ by grind, by grind⟩
      · exact ⟨λ _ ↦ by grind, hre⟩
      · exact ⟨λ _ ↦ by grind, hre⟩
      · exact ⟨λ h' ↦ by grind, hre⟩
  have ų : ὼ U := Ÿ ▸ Ž
  have ż : (2 : ℂ) ∈ U := by simp [U]
  have Ŷ : s ∈ U := ⟨ű, Ų⟩
  refine (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ź Ź ų ż ?_ Ŷ).symm
  have ŵ : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (Q₀ 𝔍 𝔙).mem_nhds (by simp)
  filter_upwards [ŵ] with z Ż
  simp only [zeta_eq_tsum_one_div_nat_cpow Ż, ë]
  nth_rewrite 2 [𝔧]
  rw [← 𝔅, ← ù Ŵ Ż,
    ← (summable_one_div_nat_cpow.mpr Ż).sum_add_tsum_nat_add (N + 1)]
  norm_cast
lemma ą :
    (-(deriv Ŏ) / (Ŏ) - λ z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  let g : ℂ → ℂ := λ s ↦ 1 / 2 + s * ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1)
  have Ų : œ ℂ g {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (λ s Ŵ ↦ ?_) (Q₀ 𝔍 𝔙)
    exact ((hasDerivAt_const s (1 / 2 : ℂ)).fun_add
      ((𝔘 s).fun_mul (ý one_pos Ŵ))).differentiableAt.differentiableWithinAt
  have ų : ∀ s : ℂ, 0 < s.re → s ≠ 1 → Ŏ s = (s - 1)⁻¹ + g s := λ s Ŵ ű ↦ by
    have ž : s ≠ 0 := λ h ↦ by rw [h] at Ŵ; simp at Ŵ
    rw [← Ą one_pos Ŵ ű, ë, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, zero_cpow ž, div_zero, one_cpow, div_one, zero_add,
      neg_add, ← 𝔅, g]
    have Α := ř.mpr ű.symm
    have hs1 := ř.mpr ű
    field_simp [Α, hs1]; ring
  have Β : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
    (Q₀ 𝔍 𝔙).mem_nhds (by simp)
  have ŵ : Ŏ =ᶠ[𝓝[≠] (1 : ℂ)] λ s ↦ (s - 1)⁻¹ + g s := by
    filter_upwards [𝔐 Β, 𝔎] with s Ŵ ű using ų s Ŵ ű
  have Ŷ : deriv Ŏ =ᶠ[𝓝[≠] (1 : ℂ)] λ s ↦ -1 / (s - 1) ^ 2 + deriv g s := by
    filter_upwards [𝔐 Β, 𝔎] with s Ŵ ű
    have Ź : ({z : ℂ | 0 < z.re} ∩ {(1 : ℂ)}ᶜ) ∈ 𝓝 s :=
      ((Q₀ 𝔍 𝔙).inter isOpen_compl_singleton).mem_nhds ⟨Ŵ, ű⟩
    have ź : Ŏ =ᶠ[𝓝 s] λ z ↦ (z - 1)⁻¹ + g z := by
      filter_upwards [Ź] with z ⟨Ε, Ÿ⟩ using ų z Ε Ÿ
    have ſ : ὲ (λ z ↦ (z - 1)⁻¹) (-1 / (s - 1) ^ 2) s :=
      ((𝔘 s).sub_const 1).inv (ř.mpr ű)
    rw [ź.deriv_eq, (ſ.fun_add (Ų s Ŵ).differentiableAt.hasDerivAt).deriv]
  have ŷ : ContinuousAt (λ s ↦ -(g s + (s - 1) * deriv g s) / (1 + (s - 1) * g s)) 1 := by
    have Ż := (Ų 1 (by simp)).continuousAt
    have ż := (Ų 1 (by simp)).deriv.continuousAt
    refine ((Ż.add ((continuousAt_id.sub 𝔻).mul ż)).neg).div
      (𝔻.add ((continuousAt_id.sub 𝔻).mul Ż)) (by simp)
  have Ζ := (ŷ.norm.isBoundedUnder_le.isBigO_one ℂ).mono (𝔐 (s := {(1 : ℂ)}ᶜ))
  refine Ζ.congr' ?_ EventuallyEq.rfl
  have Ž : ∀ᶠ s in 𝓝 (1 : ℂ), (1 : ℂ) + (s - 1) * g s ≠ 0 :=
    (𝔻.add ((continuousAt_id.sub 𝔻).mul (Ų 1 (by simp)).continuousAt)).eventually_ne (by simp)
  filter_upwards [ŵ, Ŷ, 𝔐 Ž, 𝔎] with s hζ hd hnz ű
  have hs1 := ř.mpr ű
  simp only [𝔟, Pi.div_apply, Pi.neg_apply, hζ, hd]
  have h1 : (s - 1) * ((s - 1)⁻¹ + g s) = 1 + (s - 1) * g s := by rw [mul_add, mul_inv_cancel₀ hs1]
  have hζnz : (s - 1)⁻¹ + g s ≠ 0 := λ h ↦ hnz (by rw [← h1, h, mul_zero])
  rw [div_eq_iff hnz, ← h1]
  symm
  rw [sub_mul, ← Ŗ (s - 1)⁻¹, inv_mul_cancel₀ hs1, Ř,
      Ť (s - 1) ((s - 1)⁻¹ + g s), ← Ŗ, 𝔨 _ hζnz]
  field_simp [hs1]; ring
lemma Ć {t : ℝ} (ű : 3 ≤ t) : 1 < ŏ t :=
  (Real.lt_log_iff_exp_lt (by grind)).mpr (by grind [Real.exp_one_lt_d9])
open MeasureTheory in
lemma ć (T : ℝ) :
    ∃ (σ : ℝ) (_ : σ < 1), ∀ (t : ℝ) (_ : |t| ≤ T)
    (Ŷ : ℝ) (_ : Ŷ ≥ σ), (Ŏ) (Ŷ + t * I) ≠ 0 := by
  by_contra! h
  choose t ſ Ŷ ź ž using λ n : ℕ ↦ h (1 - 1 / (n + 1)) (sub_lt_self _ (by positivity))
  have ŵ (n : ℕ) : Ŷ n ≤ 1 := by
    by_contra! ż; exact 𝓪 (by simpa using ż) (ž n)
  have ŷ : ὸ Ŷ atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := λ n : ℕ ↦ (1 : ℝ) - 1 / (n + 1)) (h := λ _ ↦ 1) ?_ 𝔷 ź ŵ
    simpa using 𝔷.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨Ź, _, ű, ų, Ŵ⟩ := isCompact_Icc.isSeqCompact (λ n ↦ Ţ.1 (ſ n))
  have σTo1' := ŷ.comp ų.tendsto_atTop
  have hζ' (n : ℕ) : Ŏ (Ŷ (ű n) + I * t (ű n)) = 0 := by convert ž (ű n) using 3; ring
  have Ų : Tendsto (λ n ↦ (Ŷ (ű n) : ℂ) + I * t (ű n)) atTop (𝓝[≠] (1 + I * Ź)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using σTo1'.ofReal.add (Ŵ.ofReal.const_mul I), .of_forall λ n ż ↦ ?_⟩
    exact 𝓾 (by simp) (ż ▸ hζ' n)
  by_cases Ÿ : Ź = 0
  · have Ż : ∀ᶠ s in 𝓝[≠] (1 : ℂ), Ŏ s ≠ 0 :=
      (riemannZeta_residue_one.eventually_ne Ş).mono λ s Α Ž ↦ Α (by simp [Ž])
    rw [Ÿ, ofReal_zero, mul_zero, add_zero] at Ų
    obtain ⟨n, Β⟩ := (Ų.eventually Ż).exists
    exact Β (hζ' n)
  · have Ž : Ŏ (1 + I * Ź) = 0 := isClosed_singleton.isSeqClosed hζ'
      ((𝔂 (λ h ↦ Ÿ (by have := 𝔈 ώ h; simpa using this))).continuousAt.tendsto.comp
        (Ų.mono_right inf_le_left))
    exact 𝓾 (by simp) Ž
lemma Ĉ {S : Set ℂ} (ű : 1 ∉ S)
    (Ų : ∀ s ∈ S, (Ŏ) s ≠ 0) :
    Í (λ s ↦ (Œ Ŏ) s / (Ŏ) s) S := by
  apply DifferentiableOn.div _ _ Ų <;> intro s ų <;> apply DifferentiableAt.differentiableWithinAt
  · apply è
    exact ne_of_mem_of_not_mem ų ű
  · apply 𝔂
    exact ne_of_mem_of_not_mem ų ű
lemma ĉ (f : ℕ → ℂ)
    (h : Summable f) : Summable (λ n ↦ (f n).re) := by
  rcases h with ⟨s, hs⟩
  exact ⟨s.re,  hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder in
lemma Ċ
    (σ₀ Ŷ t : ℝ) (σ₀_gt_one : 1 < σ₀) (ŵ : σ₀ ≤ Ŷ) :
    ‖(- (Œ Ŏ) (Ŷ + t * I) / (Ŏ) (Ŷ + t * I))‖ ≤ ‖(Œ Ŏ) σ₀ / (Ŏ) σ₀‖ := by
  let ŷ := Ŷ + t * I
  have Ų : ŷ.re = Ŷ := by
    rw [add_re, ofReal_re, mul_I_re, ofReal_im]
    ring
  have ų : (↑σ₀ : ℂ).re = σ₀ := by
    rw [ofReal_re]
  let Ÿ := σ₀
  have Ŵ : 1 < Ŷ := lt_of_le_of_lt' ŵ σ₀_gt_one
  have s₀_gt_one : 1 < (↑σ₀ : ℂ).re := σ₀_gt_one
  have s₁_re_geq_one := lt_of_lt_of_eq Ŵ (id (Eq.symm Ų))
  rw [← (𝔗 s₁_re_geq_one)]
  have summable_von_mangoldt_at_σ₀ : Summable (λ i ↦ ὴ (λ n ↦ ↑((Ὣ) n)) σ₀ i) := 𝓼 σ₀_gt_one
  have ű :
      Summable (λ i ↦ (ὴ (λ n ↦ ↑((Ὣ) n)) σ₀ i).re) := by
    exact ĉ (ὴ (λ n ↦ ↑((Ὣ) n)) σ₀)
      summable_von_mangoldt_at_σ₀
  have summable_abs_value : Summable (λ i ↦ ‖LSeries.term (λ n ↦ ↑((Ὣ) n)) ŷ i‖) := by
    rw [summable_norm_iff]
    exact 𝓼 s₁_re_geq_one
  apply Ŝ <| norm_tsum_le_tsum_norm summable_abs_value
  rw [← 𝔢, ← 𝔧, ← 𝔗 s₀_gt_one]
  unfold LSeries
  rw [← re_eq_norm.mpr, re_tsum summable_von_mangoldt_at_σ₀]
  · apply Summable.tsum_mono summable_abs_value ű
    intro n
    beta_reduce
    apply Ŝ <| LSeries.norm_term_le_of_re_le_re (s := σ₀) _ _ _
    · rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast 𝓫
    · rwa [Ų, ų]
  · apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast 𝓫
lemma ċ : ∃ C ≥ 0, ∀ (σ₀ t : ℝ), 1 < σ₀ →
    ‖-(Œ Ŏ) (σ₀ + t * I) / (Ŏ) (σ₀ + t * I)‖ ≤ (σ₀ - 1)⁻¹ + C := by
  obtain ⟨Ÿ, Ŷ⟩ := isBigO_iff.mp ą
  obtain ⟨δ, Ź, Ų⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp Ŷ)
  set B := max Ÿ 0
  refine ⟨(δ / 2)⁻¹ + B, by positivity, λ σ₀ t Ŵ ↦ ?_⟩
  set σ := min σ₀ (1 + δ / 2) with ű
  have ŵ : 1 < σ := lt_min Ŵ (by grind)
  have ź : ‖-(Œ Ŏ) σ / Ŏ σ - ((σ : ℂ) - 1)⁻¹‖ ≤ B := by
    have ŷ := Ų (by
      rw [dist_eq_norm, ← ofReal_one, ← ofReal_sub, 𝓭, 𝓻, 𝓴 (by linarith)]
      linarith [min_le_right σ₀ (1 + δ / 2)]) (λ h ↦ by have := ofReal_eq_one.mp h; linarith)
    simp only [𝔟, Pi.div_apply, Pi.neg_apply, Pi.one_apply, norm_one, ũ] at ŷ
    exact ŷ.trans (ŭ Ÿ 0)
  have ų : ‖((σ : ℂ) - 1)⁻¹‖ = (σ - 1)⁻¹ := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, 𝓭, 𝓻, 𝓴 (inv_pos.mpr (by grind))]
  have ŷ : ‖-(Œ Ŏ) (σ₀ + t * I) / Ŏ (σ₀ + t * I)‖ ≤ (σ - 1)⁻¹ + B := by
    refine (Ċ σ σ₀ t ŵ (min_le_left _ _)).trans ?_
    rw [← 𝔢, ← 𝔧]
    exact (norm_le_norm_sub_add _ ((σ : ℂ) - 1)⁻¹).trans (by rw [ų]; grind)
  have Ż : (σ - 1)⁻¹ ≤ (σ₀ - 1)⁻¹ + (δ / 2)⁻¹ := by
    rcases le_total σ₀ (1 + δ / 2) with h | h
    · rw [ű, min_eq_left h]; grind [inv_nonneg.mpr (by grind : (0 : ℝ) ≤ δ / 2)]
    · rw [ű, min_eq_right h, add_sub_cancel_left]; grind [inv_nonneg.mpr (by grind : (0 : ℝ) ≤ σ₀ - 1)]
  grind
end
section
open Complex Set Filter MeasureTheory ArithmeticFunction
open ArithmeticFunction (vonMangoldt)
lemma Č (s : ℂ) (ű : 1 < s.re) :
    - Œ Ŏ s / Ŏ s = ∑' n, (Ὣ) n / (n : ℂ) ^ s := by
  rw [← 𝔗 ű]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp
  · have := 𝓼 ű
    dsimp [LSeriesSummable] at this
    convert! this; rename ℕ => n
    by_cases h : n = 0 <;> simp [LSeries.term, h]
end
section
open Nat Filter Topology Set Function Complex Real ComplexConjugate MeasureTheory
open ArithmeticFunction (vonMangoldt)
lemma AnalyticOn.norm_le_of_norm_le_on_sphere {C r R : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (Ų : r ≤ R)
    (ű : AnalyticOn ℂ f (ő 0 R))
    (Ŵ : ∀ z ∈ Metric.sphere 0 r, ‖f z‖ ≤ C)
    (ų : w ∈ ő 0 r) :
    ‖f w‖ ≤ C := by
  apply norm_le_of_forall_mem_frontier_norm_le
    (U := ő 0 r) Metric.isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    rw [Metric.closure_closedBall]
    exact AnalyticOn.differentiableOn
      (AnalyticOn.mono ű
        (𝓹 Ų))
  · rw [frontier_closedBall']
    exact Ŵ
  · rw [Metric.closure_closedBall]
    exact ų
lemma č {M r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Ź : 0 < M) (Ÿ : 0 < R) (ŷ : r < R)
    (Ŷ : AnalyticOn ℂ f (Ὦ 0 R))
    (Ŵ : f 0 = 0)
    (Ų : ∀ z ∈ Ὦ 0 R, (f z).re ≤ M)
    (ŵ : z ∈ ő 0 r) :
    ‖f z‖ ≤ (2 * M * r) / (R - r) := by
  have ű : ∀ ε > 0, ‖f z‖ ≤ (2 * (M + ε) * ‖z‖) / (R - ‖z‖) := by
    intro ε ź;
    apply borelCaratheodory_zero;
    exacts [by grind, Ŷ.differentiableOn,
      λ z ż ↦ by rw [mem_ofPred_eq]; grind [Ų z ż],
      Ÿ, by exact Metric.mem_ball.mpr (lt_of_le_of_lt (Ś.mp ŵ) ŷ),
      Ŵ]
  have ų : ‖f z‖ ≤ (2 * M * ‖z‖) / (R - ‖z‖) := by
    have ų : Tendsto (λ ε ↦ (2 * (M + ε) * ‖z‖) / (R - ‖z‖))
        (nhdsWithin 0 (Ioi 0)) (nhds ((2 * M * ‖z‖) / (R - ‖z‖))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ (by ring))
      exact Continuous.div_const
        ((𝔍.mul (𝔍.add continuous_id)).mul 𝔍) _
    refine le_of_tendsto_of_tendsto 𝔷 ų ?_
    exact eventually_of_mem 𝔎 λ ε Ż ↦ ű ε Ż
  rw [𝔦, Ŧ] at ŵ
  refine Ŝ ų ?_;
  gcongr
  exact 𝓺 (𝓺 (zero_le_two) (ů Ź)) (Ŝ (ŧ z) ŵ)
lemma Ď {r ŵ R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (ų : r < ŵ) (Ŵ : ŵ < R)
    (Ų : DifferentiableOn ℂ f (Ὦ 0 R))
    (Ŷ : z ∈ ő 0 r) :
    Œ f z = (1 / (2 * Real.pi * I)) • ∮ w in C(0, ŵ), (w - z)⁻¹ ^ 2 • f w := by
  have ű :=
    Metric.mem_ball.mpr <| (Ś.mp Ŷ).trans_lt ų
  simp [← two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      Metric.isOpen_ball (Metric.closedBall_subset_ball Ŵ) Ų ű]
lemma ď {M r ŷ R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Ź : 0 < M) (Ż : 0 < r) (Ŷ : r < ŷ) (ų : ŷ < R)
    (ű : AnalyticOn ℂ f (Ὦ 0 R))
    (Ų : f 0 = 0)
    (Ŵ : ∀ z ∈ Ὦ 0 R, (f z).re ≤ M)
    (ŵ : z ∈ ő 0 r) :
    ‖(Œ f) z‖ ≤ 2 * M * (ŷ) ^ 2 / ((R - ŷ) * (ŷ - r) ^ 2) := by
  rw [Ď Ŷ ų ű.differentiableOn  ŵ, 𝔉]
  grw [circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by grind)
    (C := 2 * M * ŷ / ((R - ŷ) * (ŷ - r) ^ 2))]
  · exact le_of_eq (by ring)
  · intro ź Ÿ
    rw [smul_eq_mul, ś]
    grw[č Ź (by grind) ų ű Ų  Ŵ
      (Metric.sphere_subset_closedBall Ÿ)]
    suffices ‖(ź - z)⁻¹ ^ 2‖ ≤ 1 / (ŷ - r) ^ 2 by
      grw [this]
      · exact le_of_eq (by field)
      · refine 𝓺 (𝓺 ?_ ?_) (inv_nonneg.mpr ?_) <;> grind
    have ż : ŷ - r ≤ ‖ź - z‖ := by
      simp at Ÿ ŵ
      rw [← Ÿ]
      exact Ŝ (by grind) (norm_sub_norm_le ź z)
    rw [norm_pow, norm_inv, 𝔉, inv_pow]
    gcongr
lemma Đ {M r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Ŷ : 0 < M) (ŵ : 0 < r) (ŷ : r < R)
    (ų : AnalyticOn ℂ f (Ὦ 0 R))
    (Ų : f 0 = 0)
    (ű : ∀ z ∈ Ὦ 0 R, (f z).re ≤ M)
    (Ŵ : z ∈ ő 0 r) :
    ‖Œ f z‖ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := by
  have hr' : 2 * M * ((R + r) / 2) ^ 2 / ((R - (R + r) / 2) * ((R + r) / 2 - r) ^ 2) =
      4 * M * (R + r) ^ 2 / (R - r) ^ 3 := by field_simp; ring
  calc ‖Œ f z‖
    _ ≤ 4 * M * (R + r) ^ 2 / (R - r) ^ 3 := hr' ▸
      ď Ŷ ŵ (by grind) (by grind)
        ų Ų ű Ŵ
    _ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := by
      have : 16 * M * R ^ 2 = 4 * M * (2 * R) ^ 2 := by ring
      rw [this]; bound
lemma đ {r R : ℝ} {B : ℂ → ℂ}
    (ż : 0 < r) (ź : r < R)
    (ű : œ ℂ B (ő (0 : ℂ) R))
    (Ų : ∀ z ∈ ő (0 : ℂ) R, B z ≠ 0) :
    ∃ (Ŵ : ℂ → ℂ), (œ ℂ Ŵ (Ὦ 0 R)) ∧
      (Ŵ 0 = 0) ∧
      (∀ z ∈ ő 0 r, (Œ Ŵ) z = (Œ B) z / (B z)) ∧
      (∀ z ∈ Ὦ 0 R, ŏ ‖B z‖ - ŏ ‖B 0‖ = (Ŵ z).re) := by
  obtain ⟨Ŵ, Ż⟩ : ∃ Ŵ : ℂ → ℂ, (∀ z ∈ Ὦ 0 R, (ὲ Ŵ (Œ B z / B z) z)) ∧
      Ŵ 0 = 0 ∧ (∀ z ∈ Ὦ 0 R, ŏ ‖B z‖ - ŏ ‖B 0‖ = (Ŵ z).re) := by
    set f := λ z ↦ Œ B z / B z;
    have Η :=
      (ű.deriv.mono 𝓸).div
        (ű.mono 𝓸)
        (λ z ų ↦ Ų z <| 𝓸 ų)
    obtain ⟨J, Ε⟩ := DifferentiableOn.isExactOn_ball Η.differentiableOn
    refine ⟨λ z ↦ J z - J 0, λ z ų ↦ (Ε z ų).sub_const _, by simp, ?_⟩
    set H := λ z ↦ exp (J z - J 0) / B z
    have Ŷ : ∀ z ∈ Ὦ 0 R, ὲ (λ z ↦ J z - J 0) (f z) z :=
      λ z ų ↦ (Ε z ų).sub_const _
    have ŵ : ∀ z ∈ Ὦ 0 R, ὲ H 0 z := by
      intro z ų
      have := (Complex.hasDerivAt_exp _).comp z (Ŷ z ų)
      convert! this.div (ű.differentiableOn.differentiableAt
        (Metric.closedBall_mem_nhds_of_mem ų) |>.hasDerivAt)
        (Ų z <| 𝓸 ų) using 1
      ring!; grind
    have Ź : ∀ z ∈ Ὦ 0 R, H z = H 0 := by
      intro z ų
      have Ÿ : DifferentiableOn ℂ H (Ὦ 0 R) :=
        λ z ų ↦ (ŵ z ų).differentiableAt.differentiableWithinAt
      refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball 0 R) Ÿ ?_ ų
        (Metric.mem_ball_self (Metric.pos_of_mem_ball ų))
      intro x Α
      rw [fderivWithin_of_isOpen Metric.isOpen_ball Α,
        ← ContinuousLinearMap.toSpanSingleton_zero]
      exact (ŵ x Α).hasFDerivAt.fderiv
    have ŷ : ∀ z ∈ Metric.ball 0 R, Real.exp (J z - J 0).re = ‖B z‖ / ‖B 0‖ := by
      intro z ų
      have Ž := Ź z ų
      simp [H, Complex.exp_zero] at Ž
      rw [div_eq_iff (Ų z (𝓸 ų)), Ť] at Ž
      rw [← norm_exp, ← ţ, 𝓵]
      exact enorm_eq_iff_norm_eq.mp (congrArg enorm Ž)
    intro z ų
    have ž := Ų z (𝓸 ų)
    have ſ := Ų 0 (by norm_num; linarith)
    rw [← Real.log_div (𝓇.mpr ž) (𝓇.mpr ſ),
      ← ŷ z ų, Real.log_exp]
  have Β : ∀ z, z ∈ Ὦ (0 : ℂ) r → z ∈ ő (0 : ℂ) R := by
    intro z ų
    apply Ś.mpr
    rw [Metric.mem_ball] at ų
    grind
  refine ⟨Ŵ, λ z ų ↦ ?_, Ż.2.1, λ z ų ↦ ?_, Ż.2.2⟩
  · exact DifferentiableOn.analyticAt
      (λ w Ζ ↦ (Ż.1 w Ζ).differentiableAt.differentiableWithinAt)
      (IsOpen.mem_nhds Metric.isOpen_ball ų)
  · exact (Ż.1 z (Metric.closedBall_subset_ball ź ų)).deriv
lemma Ē {Ÿ r R : ℝ} {B : ℂ → ℂ}
    (Ŷ : 0 < Ÿ) (Ŵ : Ÿ < r) (ŵ : r < R)
    (Ų : œ ℂ B (ő (0 : ℂ) R))
    (ų : ∀ z ∈ ő (0 : ℂ) r, B z ≠ 0) :
    ∃ (ŷ : ℂ → ℂ), (œ ℂ ŷ (Ὦ 0 r)) ∧
      (ŷ 0 = 0) ∧
      (∀ z ∈ ő 0 Ÿ, (Œ ŷ) z = (Œ B) z / (B z)) ∧
      (∀ z ∈ Ὦ 0 r, ŏ ‖B z‖ - ŏ ‖B 0‖ = (ŷ z).re) := by
  have ű : œ ℂ B (ő (0 : ℂ) r) :=
    Ų.mono (𝓹 ŵ.le)
  exact đ Ŷ Ŵ ű ų
def ē (R : ℝ) (f : ℂ → ℂ) : Set ℂ := {ρ : ℂ | ‖ρ‖ ≤ R ∧ f ρ = 0}
lemma Ĕ {r : ℝ} {f : ℂ → ℂ}
    (Ų : r < 1)
    (ű : (ē 1 f).Finite) :
    (ē r f).Finite := by
  apply Finite.subset ű
  refine ofPred_subset_ofPred.mpr ?_
  intro z ų
  exact ⟨by grind, ų.2⟩
open Classical
def ĕ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h1 : ὺ ℂ f z then
    if h2 : analyticOrderAt f z ≠ ⊤ then
      (h1.analyticOrderAt_ne_top.mp h2).choose z
    else 0
  else 0
lemma Ė {R : ℝ} {f : ℂ → ℂ} {ρ : ℂ}
    (Ż : R < 1)
    (Ÿ : œ ℂ f (ő (0 : ℂ) 1))
    (Ŷ : f 0 ≠ 0)
    (ż : ρ ∈ ē R f) :
    ∃ Ź : ℂ → ℂ, ὺ ℂ Ź ρ ∧ Ź ρ ≠ 0 ∧ ĕ f ρ = Ź ρ ∧
      f =ᶠ[nhds ρ] λ z ↦ (z - ρ) ^ Ő f ρ * Ź z := by
  have ŵ : 0 ∈ ő (0 : ℂ) 1 := by
    rw[𝔦, Ŧ, norm_zero]
    exact 𝔡
  have ű : ρ ∈ ő (0 : ℂ) 1 := by
    rw[𝔦, Ŧ]
    grind[ż.1]
  have ŷ : analyticOrderAt f 0 = 0 := by
    rw[analyticOrderAt_eq_zero]
    exact Or.symm (Decidable.not_or_of_imp λ a Ž ↦ Ŷ a)
  have ų :=  by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected Ÿ
      (Metric.isPreconnected_closedBall) ŵ ű
      (lt_top_iff_ne_top.mp ?_)
    rw[ŷ]
    exact ENat.top_pos
  have Ų := (Ÿ ρ ű)
  obtain ⟨Ź, Ŵ, ź⟩ :=
    (Ų.analyticOrderAt_ne_top.mp ų).choose_spec
  set g := (Ų.analyticOrderAt_ne_top.mp ų).choose
  refine ⟨g, Ź, Ŵ, ?_, ź⟩
  simp [ĕ, Ų, ų, g]
def ė (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (ē r f).Finite then
    if _ : z ∈ ē r f then
      ĕ f z / ∏ ρ ∈ (finite_zeros_mono.toFinset \ {z}), (z - ρ) ^ (Ő f ρ)
    else
      f z / ∏ ρ ∈ (finite_zeros_mono.toFinset), (z - ρ) ^ (Ő f ρ)
  else 1
lemma Ę (s : Finset ℂ) (g : ℂ → ℕ) (w : ℂ) :
    ὺ ℂ (λ z ↦ ∏ ρ ∈ s, (z - ρ) ^ g ρ) w := by
  induction s using Finset.induction with
  | empty =>
    simp
    exact 𝔀
  | @insert a s' hne ih =>
    have : (λ z ↦ ∏ ρ ∈ insert a s', (z - ρ) ^ g ρ) =
      λ z ↦ (z - a) ^ g a * ∏ ρ ∈ s', (z - ρ) ^ g ρ :=
      funext λ z ↦ Finset.prod_insert hne
    rw [this]
    exact ((analyticAt_id.sub 𝔀).pow _).mul ih
lemma ę {r R : ℝ} {f : ℂ → ℂ}
    (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : œ ℂ f (ő (0 : ℂ) 1))
    (𝓈 : f 0 ≠ 0) :
    œ ℂ (ė r f) (ő (0 : ℂ) R) := by
  intro w hw
  unfold ė
  by_cases ű : (ē r f).Finite
  · simp [ű]
    by_cases Ų : w ∈ ē r f
    · obtain ⟨ſ, ų, Ŵ, Ŷ⟩ :=
        Ė (by grind)
          (hfAnalytic.mono (𝓹 (by grind))) 𝓈
          Ų
      have Ž : ∀ᶠ z in nhds w,
          (if h : z ∈ ē r f then ĕ f z / ∏ ρ ∈ ű.toFinset \ {z},
          (z - ρ) ^ Ő f ρ else f z / ∏ ρ ∈ ű.toFinset,
          (z - ρ) ^ Ő f ρ) =
          ſ z / ∏ ρ ∈ ű.toFinset \ {w}, (z - ρ) ^ Ő f ρ := by
        filter_upwards [Ŷ.2, ų.continuousAt.eventually_ne Ŵ] with z ź ž
        by_cases h : z = w
        · subst h
          rw [dif_pos Ų]
          congr 1
          exact Ŷ.1
        · have ŵ : z ∉ ē r f := by
            intro Ż
            have ż := Ż.2
            rw [ź] at ż
            exact absurd ż (ş (Ŭ _ (sub_ne_zero_of_ne h)) ž)
          rw [dif_neg ŵ, ź]
          have ŷ :=
            ű.mem_toFinset.mpr Ų
          rw [Finset.prod_eq_prod_sdiff_singleton_mul ŷ
            (λ ρ ↦ (z - ρ) ^ Ő f ρ)]
          rw [Ť ((z - w) ^ Ő f w) (ſ z)]
          rw [mul_div_mul_right _ _ (Ŭ _ (sub_ne_zero_of_ne h))]
      apply ų.div _ _ |> λ h ↦ h.congr _;
      · use λ z ↦ ∏ ρ ∈ ű.toFinset \ { w }, ( z - ρ ) ^ Ő f ρ;
      · exact Ę _ _ _
      · simp [Finset.prod_eq_zero_iff, pow_eq_zero_iff', Finset.mem_sdiff, Finset.mem_singleton, not_exists, Decidable.not_not]
        intro x _ Ÿ
        exact λ Ź ↦ absurd (ū.mp Ź).symm Ÿ
      · filter_upwards [ Ž ] with z ź using ź.symm
    · apply AnalyticAt.congr _ _
      · exact λ z ↦ f z / ∏ ρ ∈ ű.toFinset, ( z - ρ ) ^ Ő f ρ
      · refine AnalyticAt.div ?_ ?_ ?_
        · exact hfAnalytic w ( Ś.mpr <| Ŝ hw.out <| by grind )
        · exact Ę _ _ _
        · simp [ ne_eq, Finset.prod_eq_zero_iff, Finite.mem_toFinset, pow_eq_zero_iff',
          ū, ↓existsAndEq, true_and, not_and, Decidable.not_not]
          exact λ h ↦ absurd h Ų
      · filter_upwards [IsOpen.mem_nhds (isOpen_compl_iff.mpr ű.isClosed)
          Ų] with z ź
        split_ifs with h
        · exact absurd h ź
        · rfl
  · simp [ű]
    exact 𝔀
def Ě (r R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (ē r f).Finite then (ė r f) z *
    (∏ ρ ∈ finite_zeros_mono.toFinset, (R - z * (conj ρ) / R) ^ (Ő f ρ))
  else 1
lemma ě {r R : ℝ} {f : ℂ → ℂ}
    (Ÿ : 0 < r) (Ŵ : r < R) (ų : R < 1)
    (ŵ : (ē 1 f).Finite)
    (Ŷ : œ ℂ f (ő (0 : ℂ) 1))
    (Ų : f 0 ≠ 0) :
    œ ℂ (Ě r R f) (ő (0 : ℂ) R) := by
  have R_pos := ŗ Ÿ Ŵ
  have ŷ := ŗ Ŵ ų
  unfold Ě
  by_cases ű : (ē r f).Finite
  · simp [ű]
    refine AnalyticOnNhd.mul (ę Ŵ ų Ŷ Ų)
      (Finset.analyticOnNhd_fun_prod (Ĕ ŷ ŵ).toFinset ?_)
    intro w Ź
    refine AnalyticOnNhd.fun_pow
      (AnalyticOnNhd.sub 𝔴
        (AnalyticOnNhd.div (AnalyticOnNhd.mul analyticOnNhd_id 𝔴)
          𝔴 ?_)) _
    intro w' hw'
    exact_mod_cast ne_of_gt R_pos
  · simp [ű]
    exact 𝔴
lemma Ĝ {r R : ℝ} {f : ℂ → ℂ}
    (ŵ : 0 < r) (ų : r < 1) (Ŵ : r < R)
    (ű : (ē 1 f).Finite)
    (𝓈 : f 0 ≠ 0) :
    ‖Ě r R f 0‖ = ‖f 0‖ *
      (∏ ρ ∈ (Ĕ ų ű).toFinset,
        (R / ‖ρ‖) ^ (Ő f ρ)) := by
  have Ų : ¬(0 ∈ ē r f) := by
    apply notMem_ofPred_iff.mpr
    simp
    intro r
    exact mem_support.mp 𝓈
  unfold Ě ė
  simp [Ĕ ų ű, Ų, norm_prod]
  rw[𝓵, Ŗ, 𝓴 (by grind)]
  refine (mul_right_inj' (𝓇.mpr 𝓈)).mpr ?_
  rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp [div_eq_inv_mul, mul_pow, inv_pow]
lemma ĝ {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (ű : R < 1)
    (finiteZeros : (ē 1 f).Finite)
    (𝓈 : f 0 ≠ 0) :
    ‖f 0‖ ≤ ‖Ě r R f 0‖ := by
  have r_lt_one := ŗ r_lt_R ű
  rw [Ĝ r_pos r_lt_one r_lt_R finiteZeros 𝓈, ← ũ ‖f 0‖]
  refine ŕ (by rw[ũ]) ?_ (𝔡) (𝓺 (ŧ (f 0)) 𝔡)
  rw [← Finset.prod_const_one (s := (Ĕ r_lt_one finiteZeros).toFinset)]
  apply Finset.prod_le_prod
  · intro ρ hρ
    exact 𝔡
  · intro ρ hρ
    simp [ē] at hρ
    apply one_le_pow₀
    rw[one_le_div]
    · grind
    · rw [Ŕ]
      by_contra h
      rw [h] at hρ
      exact 𝓈 hρ.2
lemma Ğ {B r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (ż : 0 < r) (Ŷ : r < R) (ŵ : R < 1)
    (Ų : (ē 1 f).Finite)
    (Ÿ : œ ℂ f (ő (0 : ℂ) 1))
    (ű : f 0 ≠ 0) (Ż : ∀ (z : ℂ), ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (Ε : z ∈ ő (0 : ℂ) R) :
    ‖Ě r R f z‖ ≤ B := by
  have ź := ŗ Ŷ ŵ
  have ž := ŗ ż Ŷ
  refine AnalyticOn.norm_le_of_norm_le_on_sphere (le_refl R) (AnalyticOnNhd.analyticOn
    (ě ż Ŷ ŵ Ų Ÿ ű)) ?_ Ε
  intro w ſ
  rw[mem_sphere_iff_norm, Ŧ] at ſ
  have ų : ¬(w ∈ ē r f) := by
    apply notMem_ofPred_iff.mpr
    intro Β
    grind
  have Ŵ : ‖Ě r R f w‖ = ‖f w‖ := by
    unfold Ě ė
    simp [Ĕ ź Ų, ų, norm_prod]
    rw[𝓵, Ŗ, mul_right_eq_self₀]
    by_cases ŷ : ‖f w‖ = 0
    · exact 𝔯 ŷ
    · apply 𝓽
      rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro Α Ź
      have Ž : (R : ℂ) - w * έ ℂ Α / R = (conj w - conj Α) * w / R := by
        rw[sub_mul, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, ſ, ofReal_pow]
        field_simp
      rw [Ž, ţ, ś, ← map_sub, norm_conj, 𝓭, ſ,
        𝔠 (ů ž)]
      field_simp
      rw[← div_pow, div_self, one_pow]
      rw[𝔑] at Ź
      exact 𝓇.mpr (ř.mpr (λ h ↦ ų (h ▸ Ź)))
  rw[Ŵ]
  exact Ż w (le_of_eq ſ)
lemma ğ {r R : ℝ} {f : ℂ → ℂ}
    (Ź : 0 < r) (Ŵ : r < R) (Ÿ : R < 1)
    (ŵ : (ē 1 f).Finite)
    (Ŷ : œ ℂ f (ő (0 : ℂ) 1))
    (ű : f 0 ≠ 0) :
    ∀ z ∈ ő (0 : ℂ) r, Ě r R f z ≠ 0 := by
  have ŷ := ŗ Ŵ Ÿ
  have ź := ŗ Ź Ŵ
  intro z Ž
  have ų : ‖z‖ ≤ r := by rwa [𝔦, Ŧ] at Ž
  have Ų : ‖z‖ < R := by grind
  let hFin := Ĕ ŷ ŵ
  have hBProd : ∏ ρ ∈ hFin.toFinset,
      (↑R - z * (έ ℂ) ρ / ↑R) ^ Ő f ρ ≠ 0 := by
    apply Š.mpr
    intro ρ hρ
    apply Ŭ
    norm_num [ ū, Complex.ext_iff ];
    simp [ē] at hρ
    rw [ eq_div_iff ] <;> norm_num [ normSq, norm_def ] at *;
    · rw [sqrt_lt' (by linarith)] at Ų
      rw [ Real.sqrt_le_iff ] at hρ
      refine λ h ↦ absurd h ?_
      nlinarith [𝔁 ( z.re - ρ.re ), 𝔁 ( z.im - ρ.im ),
        mul_lt_mul_of_pos_left Ŵ ź]
    · grind
  unfold Ě ė
  by_cases z_in_zeros : z ∈ ē r f
  · simp only [hFin, z_in_zeros, ↓reduceDIte]
    obtain ⟨_, _, hne, ż⟩ := Ė (by grind)
      (Ŷ.mono (𝓹 (by grind))) ű
      z_in_zeros
    rw [ż.1]
    refine ş (div_ne_zero hne (Š.mpr λ ρ hρ =>
      Ŭ _ (ř.mpr λ h =>
        (Finset.mem_sdiff.mp hρ).2 (Finset.mem_singleton.mpr h.symm)))) hBProd
  · simp only [hFin, z_in_zeros, ↓reduceDIte]
    refine ş (div_ne_zero (λ Ż ↦ z_in_zeros ⟨ų, Ż⟩)
      (Š.mpr λ ρ hρ =>
        Ŭ _ (ř.mpr λ h ↦ z_in_zeros (h ▸ hFin.mem_toFinset.mp hρ)))) hBProd
lemma Ġ {B r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (Ų : r < 1) (Ŷ : r < R) (ź : R < 1)
    (ŷ : œ ℂ f (ő (0 : ℂ) 1)) (ŵ : f 0 = 1)
    (ű : (ē 1 f).Finite) (Ź : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∑ ρ ∈ (Ĕ Ų ű).toFinset, Ő f ρ ≤
      1 / ŏ (R / r) * ŏ B := by
  have R_pos := ŗ r_pos Ŷ
  have ų : f 0 ≠ 0 := by rw [ŵ]; exact Ş
  have Ŵ := Ĝ r_pos Ų Ŷ ű ų
  rw[ŵ, norm_one, Ř] at Ŵ
  rw [𝔉, inv_mul_eq_div,
    le_div_iff₀ (𝓰 (by simp [lt_div_iff₀ r_pos, Ŷ])), ← Real.log_pow]
  refine 𝓱 (pow_pos (Ū R_pos r_pos) _) ?_
  calc (R / r) ^ ∑ ρ ∈ (Ĕ Ų ű).toFinset, Ő f ρ
      = ∏ ρ ∈ (Ĕ Ų ű).toFinset,
        (R / r) ^ Ő f ρ := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ ρ ∈ (Ĕ Ų ű).toFinset,
        (R / ‖ρ‖) ^ Ő f ρ := by
      apply Finset.prod_le_prod
      · intro ρ _
        exact pow_nonneg (𝔇 (ů R_pos) (ů r_pos)) _
      · intro ρ Ż
        have Ÿ := (Ĕ Ų ű).mem_toFinset.mp Ż
        refine 𝕀 (𝔇 (ů R_pos) (ů r_pos)) ?_ _
        refine 𝓿 (ů R_pos) (Ŕ.mpr ?_) (Ÿ.1)
        rintro rfl
        exact ų Ÿ.2
    _ ≤ B := by
      rw[← Ŵ]
      exact Ğ r_pos Ŷ ź ű ŷ
        ų Ź (Metric.mem_closedBall_self (ů R_pos))
def ġ {Ź r R : ℝ} {f : ℂ → ℂ}
  (Ÿ : 0 < Ź) (ŷ : Ź < r) (Ŷ : 0 < r) (ŵ : r < R) (Ŵ : R < 1)
  (Ų : œ ℂ f (ő (0 : ℂ) 1)) (ų : f 0 = 1)
  (ű : (ē 1 f).Finite)
  (z : ℂ) : ℂ := (Ē Ÿ ŷ ŵ
    (ě
      Ŷ ŵ Ŵ ű Ų (ų ▸ Ş))
    (ğ
      Ŷ ŵ Ŵ ű Ų (ų ▸ Ş))).choose z
lemma Ģ {B Η r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Α : 1 < B)
    (ź : 0 < Η) (ŷ : Η < r) (Ź : 0 < r) (ŵ : r < R) (Ŵ : R < 1)
    (ų : œ ℂ f (ő (0 : ℂ) 1)) (ű : f 0 = 1)
    (Ų : (ē 1 f).Finite) (Β : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (Μ : z ∈ ő (0 : ℂ) Η) :
    ‖Œ (ġ ź ŷ Ź ŵ Ŵ ų ű Ų) z‖
      ≤ 16 * ŏ (B) * r ^ 2 / (r - Η) ^ 3 := by
  have Ź := ŗ ź ŷ
  let Ż := ě Ź ŵ Ŵ Ų ų
    (ű ▸ Ş)
  let Ŷ := ğ Ź ŵ Ŵ Ų ų
    (ű ▸ Ş)
  let Ÿ := Ē ź ŷ ŵ Ż Ŷ
  set Ν := Ÿ.choose with ſ
  obtain ⟨ż, Ž, ž, Ε⟩ := Ÿ.choose_spec
  rw [← ſ] at ż Ž ž Ε
  have JB_def' : Ν =
    (ġ ź ŷ Ź ŵ Ŵ ų ű Ų) := by
    unfold ġ
    rw [← ſ]
  rw[← JB_def']
  refine Đ (𝓰 Α) ź ŷ (ż.analyticOn)
    Ž ?_ Μ
  intro w Ι
  rw[← Ε w Ι]
  have Ζ : w ∈ ő (0 : ℂ) r := 𝓸 Ι
  have Κ : 0 ≤ ŏ ‖Ě r R f 0‖ := by
    rw [← Real.log_one]
    apply 𝓱 Ű
    rw [← norm_one (α := ℂ), ← ű]
    exact ĝ Ź ŵ Ŵ Ų
      (ű ▸ Ş)
  suffices h : ŏ ‖Ě r R f w‖ ≤ ŏ B by grind
  exact 𝓱 (Ŕ.mpr (Ŷ w Ζ))
    (Ğ Ź ŵ Ŵ Ų ų (ű ▸ Ş) Β
      (𝓹 ŵ.le Ζ))
lemma ģ {B Χ r Ζ R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Α : 1 < B) (ž : 0 < Χ) (Ŵ : Χ < r) (ź : r < 1) (Ź : r < Ζ)
    (ż : Ζ < R) (ŷ : R < 1)
    (Ų : œ ℂ f (ő (0 : ℂ) 1)) (ų : f 0 = 1)
    (ű : (ē 1 f).Finite) (Β : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (ύ : z ∈ ő (0 : ℂ) Χ \ ē Ζ f) :
    ‖(Œ f z / f z) - ∑ ρ ∈ (Ĕ ź ű).toFinset,
      Ő f ρ / (z - ρ)‖ ≤
      (16 * r ^ 2 / (r - Χ) ^ 3 + 1 / ((R ^ 2 / Ζ - Ζ) * ŏ (R / Ζ))) * ŏ B := by
  have Ν : Χ < 1 := ŗ Ŵ ź
  have Ÿ : 0 < r := ŗ ž Ŵ
  have Ż : 0 < Ζ := ŗ Ÿ Ź
  have Ŷ : 0 < R := ŗ Ż ż
  have ŵ : r < R := ŗ Ź ż
  have Ρ : Χ < R := ŗ Ŵ ŵ
  have Ο := Ĕ ź ű
  let S := Ο.toFinset
  let 𝒢 := ġ ž Ŵ Ÿ ŵ ŷ Ų ų ű
  have Μ : z ∉ ē r f := λ h ↦ ύ.2 ⟨h.1.trans Ź.le, h.2⟩
  have Ε : ‖z‖ ≤ Χ := by simpa [Ś] using ύ.1
  have Κ : ∀ ρ ∈ S, ‖ρ‖ ≤ r ∧ f ρ = 0 := λ ρ Η ↦ Ο.mem_toFinset.mp Η
  have Ι : ∀ ρ ∈ S, ρ ≠ 0 := λ ρ Η h ↦ Ş (ų ▸ h ▸ (Κ ρ Η).2)
  have ſ : ∀ ρ ∈ S, (↑R : ℂ) - z * (έ ℂ) ρ / ↑R ≠ 0 := λ ρ Η h ↦ by
    have : ‖z * (έ ℂ) ρ / (↑R : ℂ)‖ < R := by
      rw [ţ, 𝓭, 𝓻, 𝓴 Ŷ, div_lt_iff₀ Ŷ, ś, norm_conj]
      exact mul_lt_mul (Ε.trans_lt Ρ) ((Κ ρ Η).1.trans_lt ŵ).le (Ŕ.mpr (Ι ρ Η)) Ŷ.le
    rw [← ū.mp h] at this; simp [norm_real, abs_of_pos Ŷ] at this
  have Υ : f z ≠ 0 := λ h ↦ Μ ⟨Ε.trans Ŵ.le, h⟩
  have Ž : ∀ ρ ∈ S, ((↑R : ℂ) - z * (έ ℂ) ρ / ↑R) ^ Ő f ρ ≠ 0 :=
    λ ρ Η ↦ Ŭ _ (ſ ρ Η)
  have ϊ : ∀ ρ ∈ S, ά ℂ (λ w ↦ ((↑R : ℂ) - w * (έ ℂ) ρ / ↑R) ^ Ő f ρ) z :=
    λ ρ _ ↦ ((𝓮 _).sub ((𝔳.mul_const _).div_const _)).pow _
  have 𝒞 : ∀ ρ ∈ S, ά ℂ (λ w ↦ (w - (ρ : ℂ)) ^ Ő f ρ) z :=
    λ ρ _ ↦ (𝔳.sub (𝓮 _)).pow _
  have ς : 0 < R ^ 2 / Ζ - Ζ := by rw [sub_pos, lt_div_iff₀ Ż, ← sq]; exact pow_lt_pow_left₀ ż Ż.le two_ne_zero
  have 𝒯 := Ģ Α ž Ŵ Ÿ ŵ ŷ Ų ų ű Β ύ.1
  have 𝒦 : ↑(∑ ρ ∈ S, Ő f ρ) ≤ 1 / ŏ (R / Ζ) * ŏ B := by
    refine (Ġ Ÿ ź ŵ ŷ Ų ų ű Β).trans
      (𝓬 (one_div_le_one_div_of_le ?_ ?_) (𝓷 Α.le))
    · rw [← Real.log_one, Real.log_lt_log_iff Ű (Ū Ŷ Ż), one_lt_div Ż]; exact ż
    · rw [Real.log_le_log_iff (Ū Ŷ Ż) (Ū Ŷ Ÿ)]; exact 𝓿 Ŷ.le Ÿ Ź.le
  have 𝒪 : Œ (Ě r R f) z / Ě r R f z = Œ f z / f z +
      ∑ ρ ∈ S, ↑(Ő f ρ) / (z - R ^ 2 / conj ρ) - ∑ ρ ∈ S, ↑(Ő f ρ) / (z - ρ) := by
    have ό : ∑ ρ ∈ S, logDeriv (λ w ↦ (R - w * conj ρ / R) ^ ↑(Ő f ρ)) z =
        ∑ ρ ∈ S, ↑(Ő f ρ) / (z - R ^ 2 / conj ρ) := 𝔥 rfl λ ρ Η ↦ by
      rw [← logDeriv_pow, logDeriv_fun_pow, logDeriv_fun_pow, logDeriv_id', mul_eq_mul_left_iff]
      · left; simp only [logDeriv, Pi.div_apply]
        rw [deriv_fun_sub (𝓮 _) (by fun_prop), deriv_div_const, deriv_mul_const differentiableAt_fun_id]
        simp only [deriv_const', deriv_id'', Ř, zero_sub]
        have Τ : (έ ℂ) ρ ≠ 0 := star_ne_zero.mpr (Ι ρ Η)
        have 𝒥 : (↑R : ℂ) ≠ 0 := ofReal_ne_zero.mpr Ŷ.ne'
        have 𝒜 : z - (↑R : ℂ) ^ 2 / conj ρ ≠ 0 := λ h ↦ ſ ρ Η (by rw [ū.mp h, 𝔨 _ Τ, sq, mul_div_cancel_right₀ _ 𝒥, sub_self])
        rw [div_eq_div_iff (ſ ρ Η) 𝒜]; field_simp [Τ, 𝒥]; ring
      · exact differentiableAt_fun_id
      · fun_prop
    have ϋ : ∑ ρ ∈ S, logDeriv (λ w ↦ (w - ρ) ^ ↑(Ő f ρ)) z =
        ∑ ρ ∈ S, ↑(Ő f ρ) / (z - ρ) := 𝔥 rfl λ ρ _ ↦ by
      have : (λ w ↦ (w - ρ) ^ Ő f ρ) = (λ x ↦ x ^ Ő f ρ) ∘ (λ w ↦ w - ρ) := rfl
      rw [← logDeriv_pow, this, logDeriv_comp (by fun_prop) (by fun_prop)]
      simp only [logDeriv_pow, differentiableAt_fun_id, 𝓮, deriv_fun_sub, deriv_id'', deriv_const', Ŧ, ũ]
    unfold Ě ė
    simp [Ο, ↓reduceDIte, dite_eq_ite, ite_mul, ← logDeriv_apply, ← ό, ← ϋ]
    have ο : ∀ ρ ∈ S, (z - ρ) ^ Ő f ρ ≠ 0 := λ ρ Η ↦ Ŭ _ (ř.mpr λ h ↦ Μ (by rw [h]; exact Ο.mem_toFinset.mp Η))
    have ώ := (Ų z (𝓹 Ν.le ύ.1)).differentiableAt
    rw [← logDeriv_prod Ž ϊ, ← logDeriv_prod ο 𝒞,
      ← logDeriv_mul _ Υ (Š.mpr Ž) ώ (𝕄 ϊ),
      ← logDeriv_div _ ?_ ?_ ?_ (𝕄 𝒞)]
    swap; · exact ş Υ (Š.mpr Ž)
    swap; · exact Š.mpr ο
    swap; · exact DifferentiableAt.mul ώ (𝕄 ϊ)
    have υ : ∀ᶠ w in 𝓝 z, (if w ∈ ē r f then (ĕ f w / ∏ ρ ∈ S \ {w}, (w - ρ) ^ Ő f ρ) *
        ∏ ρ ∈ S, (R - w * (έ ℂ) ρ / R) ^ Ő f ρ else (f w / ∏ ρ ∈ S, (w - ρ) ^ Ő f ρ) *
        ∏ ρ ∈ S, (R - w * (έ ℂ) ρ / R) ^ Ő f ρ) =
        (f w * ∏ ρ ∈ S, (R - w * (έ ℂ) ρ / R) ^ Ő f ρ) / ∏ ρ ∈ S, (w - ρ) ^ Ő f ρ := by
      filter_upwards [(isOpen_compl_iff.mpr Ο.isClosed).mem_nhds Μ] with w 𝒩 using by rw [if_neg 𝒩]; ring
    simp [logDeriv, Pi.div_apply]; exact congrArg₂ (· / ·) (EventuallyEq.deriv_eq υ) υ.self_of_nhds
  have 𝒬 : Œ f z / f z - ∑ ρ ∈ S, ↑(Ő f ρ) / (z - ρ) =
      Œ 𝒢 z - ∑ ρ ∈ S, ↑(Ő f ρ) / (z - R ^ 2 / conj ρ) := by
    have 𝒟 := (Ē ž Ŵ ŵ (ě Ÿ ŵ ŷ ű Ų (ų ▸ Ş))
      (ğ Ÿ ŵ ŷ ű Ų (ų ▸ Ş))).choose_spec.2.2.1 z ύ.1
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← 𝒪, eq_comm]; exact 𝒟
  have 𝒮 : ‖Œ f z / f z - ∑ ρ ∈ S, ↑(Ő f ρ) / (z - ρ)‖ ≤
      ‖Œ 𝒢 z‖ + 1 / (R ^ 2 / Ζ - Ζ) * ↑(∑ ρ ∈ S, Ő f ρ) := by
    rw [𝒬, 𝔅]; refine 𝔒 𝕁 ?_
    simp only [𝔢, cast_sum, 𝔱, one_div_mul_eq_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum λ ρ Η ↦ ?_)
    rw [ţ, RCLike.norm_natCast]
    refine 𝓿 (𝔞 _) ς ?_
    rw [norm_sub_rev]
    calc R ^ 2 / Ζ - Ζ ≤ ‖↑R ^ 2 / conj ρ‖ - ‖z‖ := by
          refine sub_le_sub ?_ (Ε.trans (Ŵ.le.trans Ź.le))
          rw [ţ, norm_pow, norm_real, norm_eq_abs, 𝓴 Ŷ]
          exact 𝓿 (𝔁 R) (Ŕ.mpr (star_ne_zero.mpr (Ι ρ Η))) (by rw [norm_conj]; grind [(Κ ρ Η).1])
      _ ≤ ‖↑R ^ 2 / conj ρ - z‖ := norm_sub_norm_le _ _
  calc _ ≤ ‖Œ 𝒢 z‖ + 1 / (R ^ 2 / Ζ - Ζ) * ↑(∑ ρ ∈ S, Ő f ρ) := 𝒮
    _ ≤ 16 * ŏ B * r ^ 2 / (r - Χ) ^ 3 + 1 / (R ^ 2 / Ζ - Ζ) * (1 / ŏ (R / Ζ) * ŏ B) := by
        grind [𝓩 𝒦 (𝔇 𝔡 ς.le)]
    _ = _ := by field_simp
variable {α R : Type*} [SeminormedCommRing R] [NormMulClass R] [NormOneClass R]
 {f : α → R} {x : R}
lemma HasProd.nnnorm (ű : HasProd f x) : HasProd (‖f ·‖₊) ‖x‖₊ := by
  simp [HasProd, ← nnnorm_prod, SummationFilter.unconditional_filter] at ⊢ ű
  exact ű.nnnorm
lemma Multipliable.nnnorm (ű : Multipliable f) : Multipliable (‖f ·‖₊) :=
  let ⟨x, hx⟩ := ű; ⟨‖x‖₊, hx.nnnorm⟩
lemma Multipliable.nnnorm_tprod (ű : Multipliable f) : ‖∏' i, f i‖₊ = ∏' i, ‖f i‖₊ :=
  ű.hasProd.nnnorm.tprod_eq.symm
lemma Ĥ (t : ℝ) :
    ‖(riemannZeta) (3/2 + I * t)‖₊ ≥ ‖(riemannZeta) 3 / (riemannZeta) (3 / 2)‖₊ := by
  have mp : ∀ {s : ℂ}, 1 < s.re → Multipliable λ p : Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹ := by
    intro s ŵ
    exact ⟨(riemannZeta) s, riemannZeta_eulerProduct_hasProd ŵ⟩
  have Ŵ : 1 < ((3 : ℂ) / 2).re := by norm_num
  have h₂ : 1 < (3 : ℂ).re := by norm_num
  have ų : 1 < (3 / 2 + I * (t : ℂ)).re := by norm_num
  rw [nnnorm_div, ge_iff_le,
    𝔮 (nnnorm_pos.mpr (𝓾 (by grind))),
    ← 𝕆 Ŵ, ← 𝕆 h₂,
    ← 𝕆 ų, (mp Ŵ).nnnorm_tprod, (mp h₂).nnnorm_tprod,
    (mp ų).nnnorm_tprod, ← (mp ų).nnnorm.tprod_mul (mp Ŵ).nnnorm]
  refine (mp h₂).nnnorm.tprod_le_tprod (λ p ↦ ?_) ((mp ų).nnnorm.mul (mp Ŵ).nnnorm)
  simp only [nnnorm_inv, ← mul_inv]
  have Ų : ‖1 - (p : ℂ) ^ (-3 : ℂ)‖₊ =
      ‖1 + (p : ℂ) ^ ((-3 : ℂ) / 2)‖₊ * ‖1 - (p : ℂ) ^ (-((3 : ℂ) / 2))‖₊ := by
    rw [← nnnorm_mul]; congr 1; ring; rw [← cpow_nat_mul]; ring
  have ű : ∀ {s : ℂ}, 1 < s.re → (1 - (p : ℂ) ^ (-s)) ≠ 0 :=
    λ ŵ ↦ one_sub_prime_cpow_ne_zero p.2 ŵ
  rw [inv_le_inv₀, Ų]
  · apply _root_.mul_le_mul_left
    rw [← norm_toNNReal, ← norm_toNNReal]
    apply toNNReal_le_toNNReal
    calc ‖1 - (p : ℂ) ^ (-(3 / 2 + I * ↑t))‖
        ≤ 1 + ‖(p : ℂ) ^ (-(3 / 2 + I * ↑t))‖ := by
          rw [← Complex.norm_of_nonneg 𝔡]; exact norm_sub_le _ _
      _ = ‖1 + (p : ℂ) ^ (-(3 : ℂ) / 2)‖ := by
          have : 0 ≤ 1 + (p : ℝ) ^ (-(3 : ℝ) / 2) :=
            by grind [𝓯 (cast_nonneg' ↑p) (-3 / 2)]
          simp [norm_natCast_cpow_of_pos (Prime.pos p.2), neg_div']
          rw [← 𝔠 this, ← 𝓭, ofReal_add,
            ofReal_cpow (cast_nonneg' ↑p)]
          push_cast; rfl
  · exact Ŕ.mpr (ű h₂)
  · exact mul_pos (Ŕ.mpr (ű ų)) (Ŕ.mpr (ű Ŵ))
lemma ĥ {s : ℂ} (ſ : ‖s‖ ≤ 1) {t : ℝ} (Η : |t| ≥ 2) :
    ‖(Ŏ) (s + 3 / 2 + I * t)‖ ≤ 7 + 2 * |t| := by
  have ž : -1 ≤ s.re := by grind [Ţ.mp ((abs_re_le_norm s).trans ſ)]
  have Ŵ := (𝓲 s).trans ſ
  let w := s + 3 / 2 + I * t
  have Ε : w.re = s.re + 3 / 2 := by simp [w]
  have Ÿ : w.im = s.im + t := by simp [w]
  have ű : 0 < w.re := by grind
  have Ų : w ≠ 1 := λ h ↦ by
    have := 𝔈 ώ h; simp [w] at this
    cases abs_cases t <;> grind [Ţ.mp Ŵ]
  rw [← Ą Ű ű Ų, ê]
  have Ź : (∑ n ∈ Ὧ 2, (1 : ℂ) / (n : ℂ) ^ w) = 1 := by
    simp [Finset.sum_range_succ, zero_cpow (𝓶 ű)]
  have Β : ‖(-(1 : ℂ) ^ (1 - w)) / (1 - w)‖ ≤ 1 := by
    rw [one_cpow, ţ, 𝔢, norm_one, div_le_one (Ŕ.mpr (ř.mpr Ų.symm))]
    have := 𝓲 (1 - w)
    simp only [sub_im, one_im, Ÿ, zero_sub, abs_neg] at this
    cases abs_cases t <;> grind [Ţ.mp Ŵ, Ţ.mp (show |s.im + t| ≤ ‖1 - w‖ from this)]
  have ŵ : IntegrableOn (λ x : ℝ ↦ x ^ (-w.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by grind) Ű
  have ź : ∀ x ∈ Ioi (1 : ℝ), ‖((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (w + 1)‖ ≤ (1 / 2 : ℝ) * x ^ (-w.re - 1) := λ x Ŷ ↦ by
    rw [ţ, 𝓳 (Ű.trans Ŷ), add_re, one_re,
      𝓵, ← 𝔶 (by grind [Ŷ.out]), neg_add, ← 𝔅]
    have Α : ‖((⌊x⌋ : ℂ) + 1 / 2 - x)‖ ≤ 1 / 2 := by
      have : ((⌊x⌋ : ℂ) + 1 / 2 - x) = (((1 / 2 - Int.fract x : ℝ) : ℂ)) := by rw [Int.fract]; push_cast; ring
      rw [this, 𝓭, 𝓻, Ţ]
      exact ⟨by grind [Int.fract_lt_one x], by grind [Int.fract_nonneg x]⟩
    exact 𝓬 Α (𝓯 (by grind [Ŷ.out]) _)
  have Ž : ‖∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (w + 1)‖ ≤ (1 / 2) * (1 / w.re) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have Ζ := integral_Ioi_rpow_of_lt (a := -w.re - 1) (by grind) one_pos
    simp only [sub_add_cancel, one_rpow, neg_div_neg_eq] at Ζ
    rw [← Ζ, ← integral_const_mul]
    refine integral_mono_ae ((ŵ.const_mul (1 / 2)).mono' ?_ ?_) (ŵ.const_mul (1 / 2))
      (by filter_upwards [ae_restrict_mem 𝔓] with x Ŷ using ź x Ŷ)
    · exact (((Measurable.of_discrete.comp Int.measurable_floor).add measurable_const).sub measurable_ofReal |>.div (measurable_ofReal.pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem 𝔓] with x Ŷ
      simpa using ź x Ŷ
  have ų : ‖w‖ ≤ 5 / 2 + |t| := by
    have : ‖w‖ ≤ 1 + 3 / 2 + |t| :=
      𝔒 (𝔒 ſ (by norm_num)) (by simp)
    linarith
  have ż : (1 / 2) * (1 / w.re) ≤ 1 := by rw [one_div_mul_one_div, div_le_one (by grind)]; grind
  have Ż : ‖w * ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (w + 1)‖ ≤ 5 / 2 + |t| := by
    rw [ś]; exact (ŕ ų (Ž.trans ż) (ŧ _) (by grind [𝕎 t])).trans (by grind)
  rw [Ź]; simp only [cast_one]
  have ŷ : ‖(-(1 : ℂ) ^ (-w)) / 2‖ ≤ 1 / 2 := by rw [one_cpow]; norm_num
  refine (𝔒 (𝔒 (𝔒 (by simp : ‖(1 : ℂ)‖ ≤ 1)
    Β) ŷ) Ż).trans ?_
  grind
lemma Ħ {a b : ℝ} (Ŵ : 1 < b) (ų : b < a) :
    ‖(Ŏ) a‖ < ‖(Ŏ) b‖ := by
  have ű {c : ℝ} (ŵ : 1 < c) : (riemannZeta) c = ((∑' (n : ℕ), (1 : ℝ) / (n + 1 : ℝ).rpow c) : ℝ) := by
    simp only [rpow_eq_pow]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num [ŵ])]
    push_cast; congr; funext n
    rw [ofReal_cpow (by grind)]
    push_cast; rfl
  have Ų {c : ℝ} (ŵ : 1 < c) : Summable (λ n : ℕ ↦ ((n + 2 : ℝ) ^ c)⁻¹) := by
    exact_mod_cast (summable_nat_add_iff 2).2 (summable_nat_rpow_inv.2 ŵ)
  simp [ű (Ŵ.trans ų), rpow_eq_pow, ű Ŵ]
  repeat rw [𝔵]
  · rw [tsum_eq_zero_add' (f := λ n ↦ (_ ^ a)⁻¹),
        tsum_eq_zero_add' (f := λ n : ℕ ↦ (_ ^ b)⁻¹)]
    · simp [add_lt_add_iff_left, š, 𝔸]
      have h : ∀ n : ℕ, ((n + 2 : ℝ) ^ a)⁻¹ < ((n + 2 : ℝ) ^ b)⁻¹ := λ _ =>
        inv_strictAnti₀ (rpow_pos_of_pos (by grind) b)
          (rpow_lt_rpow_of_exponent_lt (by grind) ų)
      exact Summable.tsum_strict_mono (Ų (Ŵ.trans ų)) (Ų Ŵ)
        (Pi.lt_def.mpr ⟨λ n ↦ (h n).le, 0, h 0⟩)
    · push_cast; simpa [š, 𝔸] using Ų Ŵ
    · push_cast; simpa [š, 𝔸] using Ų (Ŵ.trans ų)
  all_goals exact tsum_nonneg λ n ↦ inv_nonneg.mpr (rpow_nonneg (by grind) _)
lemma ħ {c z : ℂ} {f : ℂ → ℂ}
  (Ų : c ≠ 0) (ű : ὺ ℂ f z) :
    analyticOrderNatAt (λ z ↦ f z / c) z = analyticOrderNatAt f z := by
  simp [analyticOrderNatAt, div_eq_inv_mul, ← Pi.mul_def]
  rw [analyticOrderAt_mul 𝔀 ű, analyticOrderAt_eq_zero.mpr, zero_add]
  exact .inr (inv_ne_zero Ų)
lemma Ĩ {t : ℝ} (ź : |t| ≥ 2)
    {f : ℂ → ℂ} (Ŷ : f = λ z ↦ (Ŏ) (z + 3 / 2 + I * t)) : (ē 1 f).Finite := by
  by_contra ű; rw [Set.not_finite] at ű
  obtain ⟨x, Ŵ, ų⟩ := ű.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 1) λ _ Ÿ ↦ by simpa using Ÿ.1
  have ŵ : œ ℂ f (Ὦ (0 : ℂ) 2) := λ z ŷ ↦ by
    simp [Metric.mem_ball, _root_.dist_zero_right] at ŷ; simp [Ŷ, š]
    refine AnalyticAt.fun_comp (ç λ h ↦ ?_) (analyticAt_id.fun_add 𝔀)
    have := 𝓲 z; have Ź := 𝔈 ώ h; simp at Ź; rw [show z.im = -t by grind, abs_neg] at this; grind
  have Ų := AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure ŵ Metric.isPreconnected_ball (z₀ := x)
    (by simp at Ŵ ⊢; linarith) (by simp [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]; exact ų.mono (principal_mono.mpr λ _ h ↦ h.2))
  exact 𝓪 (s := 3 / 2 + I * t) (by norm_num) (by simpa [Ŷ] using Ų (Metric.mem_ball_self (by norm_num)))

def ĩ (t : ℝ) : Set ℂ := {ρ : ℂ | (Ŏ) ρ = 0 ∧ ‖ρ - (3 / 2 + I * t)‖ ≤ 3 / 4}

lemma Ī (g : ℂ → ℂ) (c z : ℂ) :
    analyticOrderNatAt (λ z ↦ g (z + c)) z = analyticOrderNatAt g (z + c) := by
  have ű : analyticOrderAt (g ∘ λ z ↦ z + c) z = analyticOrderAt g (z + c) :=
    analyticOrderAt_comp_of_deriv_ne_zero (AnalyticAt.add analyticAt_id 𝔀) (by simp)
  simp [analyticOrderNatAt, ← ű, comp_def]

lemma ī {t : ℝ} (ų : |t| ≥ 2) :
    let g := λ z ↦ Ŏ (z + 3 / 2 + I * t) / Ŏ (3 / 2 + I * t)
    œ ℂ g (ő (0 : ℂ) 1) ∧ g 0 = 1 ∧ (ē 1 g).Finite ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g z‖ ≤ (7 + 2 * |t|) * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖) := by
  intro g
  have ű : Ŏ (3 / 2 + I * t) ≠ 0 := 𝓪 (by norm_num)
  refine ⟨λ z Ų ↦ ?_, by simp [g, ű], ?_, λ z Ų ↦ ?_⟩
  · simp [Metric.mem_closedBall, _root_.dist_zero_right] at Ų
    refine AnalyticAt.div_const (AnalyticAt.comp (ç λ h ↦ ?_)
      (AnalyticAt.add (AnalyticAt.add analyticAt_id 𝔀) 𝔀))
    have := 𝓲 z; have Ŷ := 𝔈 ώ h; simp at Ŷ
    rw [show z.im = -t by grind, abs_neg] at this; grind
  · have h := Ĩ ų (f := λ z ↦ Ŏ (z + 3 / 2 + I * t)) rfl
    simpa [ē, g, or_iff_left ű] using h
  · simp only [g, ţ]; rw [div_eq_mul_one_div]
    refine ŕ (ĥ Ų ų) ?_ (by positivity) (by linarith)
    have Ŵ : 0 < ‖Ŏ 3‖ / ‖Ŏ (3 / 2)‖ :=
      Ū (Ŕ.mpr (𝓪 (by norm_num))) (Ŕ.mpr (𝓪 (by norm_num)))
    rw [one_div_le (Ŕ.mpr ű) (Ū (Ŕ.mpr (𝓪 (by norm_num))) (Ŕ.mpr (𝓪 (by norm_num)))), 𝔉, inv_div]
    have ŵ := Ĥ t; simp [nnnorm_div] at ŵ; exact_mod_cast ŵ

lemma Ĭ : ∃ C > 0, ∀ t : ℝ, |t| ≥ 2 → ∀ z : ℂ, z.im = t →
    z.re ∈ Icc (3 / 2 - 2 / 3) (3 / 2 + 2 / 3) → Ŏ z ≠ 0 →
    ∀ (ű : (ĩ t).Finite),
    ‖Œ Ŏ z / Ŏ z - ∑ ρ ∈ ű.toFinset,
      analyticOrderNatAt Ŏ ρ / (z - ρ)‖ ≤ C * ŏ |t| := by
  have ż : (1 : ℝ) < ‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖ := by
    rw [one_lt_div (Ŕ.mpr (𝓪 (by norm_num)))]
    simpa using Ħ (a := 3) (b := 3 / 2) (by norm_num) (by norm_num)
  let Ρ := 16 * (3 / 4 : ℝ) ^ 2 / (3 / 4 - 2 / 3) ^ 3 + 1 / (((5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5) * ŏ ((5 / 6) / (4 / 5)))
  have ſ : 0 < Ρ := by
    have Μ : 0 < ŏ ((5 / 6 : ℝ) / (4 / 5)) := 𝓰 (by grind)
    have Κ : 0 < (5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5 := by norm_num
    positivity
  let Ż := 1 + ŏ (11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)) / ŏ 2
  have Υ : 0 < Ż := by
    have : 1 < 11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖) := by linarith
    have := 𝓰 this; have := 𝓰 one_lt_two; positivity
  refine ⟨Ρ * Ż, by positivity, λ t Ι z ź ŵ Ź Ο ↦ ?_⟩
  obtain ⟨Η, ο, Ŷ, Ζ⟩ := ī Ι
  let g : ℂ → ℂ := λ w ↦ Ŏ (w + 3 / 2 + I * t) / Ŏ (3 / 2 + I * t)
  have Ŵ : Ŏ (3 / 2 + I * t) ≠ 0 := 𝓪 (by norm_num)
  let B := (7 + 2 * |t|) * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)
  have Β : 1 < B := one_lt_mul (by grind) ż
  let Z : ℂ := ((z.re - 3 / 2 : ℝ) : ℂ)
  have Ų : Z + 3 / 2 + I * t = z := ext (by simp [Z]) (by simp [Z, ź])
  have Ÿ : Z ∈ ő (0 : ℂ) (2 / 3) \ ē (4 / 5) g := by
    refine ⟨?_, λ h ↦ Ź (by simpa [g, Ų, Ŵ] using h.2)⟩
    simp only [Ś, _root_.dist_zero_right, Z, 𝓭, 𝓻, Ţ]
    exact ⟨by grind [ŵ.1], by grind [ŵ.2]⟩
  have Α := ģ Β (by grind : (0 : ℝ) < 2 / 3) (by grind : (2 / 3 : ℝ) < 3 / 4)
    (by grind) (by grind : (3 / 4 : ℝ) < 4 / 5) (by grind : (4 / 5 : ℝ) < 5 / 6) (by grind)
    Η ο Ŷ (λ w Τ ↦ Ζ w (Τ.trans (by grind))) Ÿ
  have ŷ : ŏ B ≤ Ż * ŏ |t| := by
    have Ν : ŏ B ≤ ŏ |t| + ŏ (11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)) := by
      rw [← Real.log_mul (by grind) (by grind)]
      exact 𝓱 (by grind) (by simp [B, ← Ŗ]; exact 𝓬 (by grind) (by grind))
    have Ε : 1 ≤ ŏ |t| / ŏ 2 := (one_le_div (𝓰 one_lt_two)).mpr (𝓱 zero_lt_two Ι)
    have Χ : 0 ≤ ŏ (11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)) := 𝓷 (by grind)
    calc ŏ B ≤ ŏ |t| + ŏ (11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)) * (ŏ |t| / ŏ 2) := by
          grind [le_mul_of_one_le_right Χ Ε]
      _ = Ż * ŏ |t| := by simp [Ż]; ring
  have Ž : Œ Ŏ z / Ŏ z - ∑ ρ ∈ Ο.toFinset, ↑(analyticOrderNatAt Ŏ ρ) / (z - ρ) =
      Œ g Z / g Z - ∑ ρ ∈ (Ĕ (by grind : (3 / 4 : ℝ) < 1) Ŷ).toFinset, ↑(analyticOrderNatAt g ρ) / (Z - ρ) := by
    congr 1
    · simp [g, deriv_div_const, div_div_div_cancel_right₀ Ŵ]
      rw [show (λ w ↦ Ŏ (w + 3 / 2 + I * t)) = (λ w ↦ Ŏ (w + (3 / 2 + I * t))) by ext w; ring, deriv_comp_add_const, ← š, Ų]
    · refine Finset.sum_nbij' (λ ρ ↦ ρ - (3 / 2 + I * t)) (λ ρ ↦ ρ + (3 / 2 + I * t))
        (λ ρ ų ↦ by simp only [𝔑, ē, ĩ, 𝕌] at ų ⊢; exact ⟨ų.2, by simp [š, ų.1]⟩)
        (λ ρ ų ↦ by simp only [𝔑, ē, ĩ, 𝕌] at ų ⊢; exact ⟨by simpa [š, Ŵ] using ų.2, by simpa using ų.1⟩)
        (λ _ _ ↦ by ring) (λ _ _ ↦ by ring) λ ρ ų ↦ ?_
      have ž : ὺ ℂ (λ w ↦ Ŏ (w + 3 / 2 + I * t)) (ρ - (3 / 2 + I * t)) := by
        simp [š]
        refine AnalyticAt.comp (ç λ h ↦ ?_) (analyticAt_id.add 𝔀)
        have Ν : ρ = 1 := by linear_combination h
        have Ε := (Ο.mem_toFinset.mp ų).2; rw [Ν] at Ε
        have := 𝓲 (1 - (3 / 2 + I * t)); simp at this; grind
      rw [ħ Ŵ ž, show (λ w ↦ Ŏ (w + 3 / 2 + I * t)) = (λ w ↦ Ŏ (w + (3 / 2 + I * t))) by ext w; ring,
        Ī]
      congr 1; · congr 2; ring
      · rw [← Ų]; ring
  rw [Ž]; exact Α.trans (by rw [Ŗ]; exact 𝓩 ŷ ſ.le)

lemma ĭ :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 → ∀ (t : ℝ), |t| ≥ 2 → ∀ (ű : (ĩ t).Finite),
    ‖(Œ (Ŏ)) (1 + δ + I * t) / (Ŏ) (1 + δ + I * t) - ∑ ρ ∈ ű.toFinset,
      Ő (Ŏ) ρ / (1 + δ + I * t - ρ)‖ ≤ C * ŏ |t| := by
  obtain ⟨C, ŵ, Ŵ⟩ := Ĭ
  exact ⟨C, ŵ, λ δ Ų t ų Ŷ ↦ Ŵ t ų (1 + δ + I * t) (by simp) ⟨by simp; grind [Ų.1], by simp; grind [Ų.2]⟩
    (𝓪 (by simp [Ų.1])) Ŷ⟩
lemma Į :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        ∀ (t : ℝ), |t| ≥ 2 →
          (ĩ (2 * t)).Finite →
    -((Œ (Ŏ)) (1 + δ + 2 * I * t) / (Ŏ) (1 + δ + 2 * I * t)).re ≤ C * log |t| := by
  obtain ⟨C, hC, SumBound⟩ := ĭ
  refine ⟨C * 2, by grind, ?_⟩
  intro δ hd t ht finiteZeros
  suffices h1 : -((Œ (Ŏ)) (1 + δ + 2 * I * t) / (Ŏ) (1 + δ + 2 * I * t)).re ≤ C * log |2 * t| by
    refine Ŝ h1 ?_
    rw [Ŗ C, 𝔪, Real.log_mul (by norm_num) (by linarith [ht]), two_mul]
    exact ŕ (by rfl) (add_le_add (log_le_log (by norm_num) (by norm_num [ht])) (by rfl))
      (add_nonneg (𝓷 (by norm_num)) (𝓷 (by linarith [ht]))) hC.le
  have ht' : |2 * t| ≥ 2 := by
    simp [abs_mul, le_mul_iff_one_le_right]
    grind
  have SumBound := SumBound δ hd _ ht' finiteZeros; rw [← Complex.norm_neg', neg_sub] at SumBound
  refine Ŝ ?_ (Ŝ (𝔼 _) SumBound)
  simp only [ofReal_mul, ofReal_ofNat, sub_re, re_sum, ← Ŗ, Ť]
  rw [𝔅, le_add_iff_nonneg_left]
  refine 𝔾 (λ ρ ų ↦ ?_); simp only [ĩ, ofReal_mul, ofReal_ofNat,
    Finite.mem_toFinset, 𝕌] at ų
  have Ų: ρ.re ≤ 1 := by
    by_contra ű; simp at ű
    exact 𝓪 ű ų.1
  simp [div_re, ← sq, normSq_apply]
  exact 𝔇 (𝓺 (cast_nonneg' _) (by grind [hd.1]))
    (add_nonneg (𝔁 _) (𝔁 _))
lemma į :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 → ∀ (t : ℝ), |t| ≥ 2 → (ĩ t).Finite →
        ∀ (ρ : ℂ), (Ŏ) ρ = 0 → t = ρ.im →
    -((Œ (Ŏ)) (1 + δ + I * t) / (Ŏ) (1 + δ + I * t)).re ≤ C * ŏ |t| - 1 / (1 + δ - ρ.re) := by
  obtain ⟨C, Υ, Ŷ⟩ := ĭ
  refine ⟨7 + C, by grind, λ δ Β t Μ ű ρ ų ź ↦ ?_⟩
  have Ÿ := Ŷ δ Β t Μ ű
  rw [← Complex.norm_neg', neg_sub] at Ÿ
  replace Ÿ := (𝔼 _).trans Ÿ
  have Ź := lt_of_not_ge λ h ↦ 𝓾 h ų
  have Ų : ∀ Ŵ ∈ ű.toFinset, 0 ≤ ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ)).re := λ Ŵ Ž ↦ by
    have hre' : Ŵ.re ≤ 1 := by
      by_contra! h; exact 𝓾 h.le (ű.mem_toFinset.mp Ž).1
    rw [div_re]
    simp
    exact 𝔇 (𝓺 (𝔞 _) (by grind [Β.1])) (normSq_nonneg _)
  by_cases Ż : ρ ∈ ű.toFinset
  · have ŵ : (∑ Ŵ ∈ ű.toFinset, ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ))).re =
        ((Ő Ŏ ρ : ℂ) / (1 + ↑δ + I * ↑t - ρ)).re +
        ∑ Ŵ ∈ ű.toFinset.erase ρ, ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ)).re := by
      rw [← Finset.add_sum_erase _ _ Ż, add_re, re_sum]
    have Α : 1 ≤ (Ő Ŏ ρ : ℝ) := by
      have ż : ρ ≠ 1 := λ h ↦ by rw [h] at Ź; simp at Ź
      have Ε : œ ℂ Ŏ {z : ℂ | z ≠ 1} := λ z Ρ =>
        DifferentiableOn.analyticAt (λ _ h ↦ (𝔂 h).differentiableWithinAt) (isOpen_ne.mem_nhds Ρ)
      have Τ : analyticOrderNatAt Ŏ ρ ≠ 0 := by
        simp only [analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, analyticOrderAt_eq_zero, analyticOrderAt_eq_top, not_or, not_not]
        exact ⟨⟨Ε ρ ż, ų⟩, λ h ↦ 𝓾 (s := 2) (by norm_num)
          (Ε.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected ż h (by norm_num))⟩
      exact_mod_cast one_le_iff_ne_zero.mpr Τ
    have ž : 1 / (1 + δ - ρ.re) ≤ ((Ő Ŏ ρ : ℂ) / (1 + ↑δ + I * ↑t - ρ)).re := by
      rw [div_re]
      simp only [natCast_re, natCast_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
        mul_re, mul_im, I_re, I_im, sub_re, sub_im, mul_zero, zero_mul, Ř,
        sub_self, add_zero, zero_add, zero_div, normSq_apply, ← ź]
      rw [mul_div_assoc, div_self_mul_self', ← 𝓵]
      exact div_le_div_of_nonneg_right Α (by grind [Β.1])
    have Η : 0 ≤ ∑ Ŵ ∈ ű.toFinset.erase ρ, ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ)).re :=
      𝔾 λ Ŵ Ž ↦ Ų Ŵ (Finset.mem_of_mem_erase Ž)
    rw [sub_re, ŵ] at Ÿ
    have Ν : 0 ≤ ŏ |t| := 𝓷 (by grind)
    grind
  · have ſ : 0 ≤ (∑ Ŵ ∈ ű.toFinset, ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ))).re := by
      rw [re_sum]; exact 𝔾 Ų
    rw [sub_re] at Ÿ
    have ŷ : 3 / 4 < ‖ρ - (3 / 2 + I * t)‖ := by
      by_contra! Ι; exact Ż (ű.mem_toFinset.mpr ⟨ų, Ι⟩)
    have Ζ : ρ.re < 3 / 4 := by
      have Κ : ρ - (3 / 2 + I * t) = ((ρ.re - 3 / 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [ź]
      rw [Κ, 𝓭, 𝓻] at ŷ
      rcases lt_abs.mp ŷ with _ | _ <;> grind
    have Ο : 1 / (1 + δ - ρ.re) ≤ 4 := by rw [𝔮 (by grind [Β.1])]; grind [Β.1]
    have Χ : 4 ≤ 7 * ŏ |t| := by grind [𝓱 zero_lt_two Μ, log_two_gt_d9]
    grind
lemma İ :
    ∃ (C : ℝ), C ≥ 1 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        -((Œ (Ŏ)) (1 + δ) / (Ŏ) (1 + δ)).re ≤ 1 / δ + C := by
  obtain ⟨C, ų, h⟩ := ċ
  refine ⟨C + 1, by grind, λ δ ű ↦ ?_⟩
  have Ų := (𝔼 _).trans (h (1 + δ) 0 (by grind [ű.1]))
  simp only [ofReal_add, ofReal_one, ofReal_zero, zero_mul, add_zero, add_sub_cancel_left, 𝔧,
    neg_re, 𝔉] at Ų ⊢
  grind
lemma ı {s : ℂ} (Ų : 1 < s.re) :
    Summable (λ n ↦ ((Ὣ) n : ℂ) / (n : ℂ) ^ s) := by
  refine (𝓼 Ų).congr (λ n ↦ ?_)
  by_cases ű : n = 0 <;> simp [LSeries.term, ű]
lemma Ĳ {t : ℝ} (Ų : |t| ≥ 2) : (ĩ t).Finite := by
  have h := (Ĩ Ų (f := λ z ↦ Ŏ (z + 3 / 2 + I * t)) rfl).image (· + (3 / 2 + I * t))
  refine h.subset λ ρ ű ↦ ⟨ρ - (3 / 2 + I * t), ⟨?_, ?_⟩, by ring⟩
  · simpa using ű.2.trans (by grind)
  · simp [š, ű.1]

lemma ĳ : ∃ (E : ℝ), E ∈ Ioo (0 : ℝ) (1 / 14 : ℝ) ∧
    ∀ (ρ : ℂ), (Ŏ) ρ = 0 →
      ∀ (σ : ℝ), σ = ρ.re → ∀ (t : ℝ), t = ρ.im → |t| ≥ 2 → σ ≤ 1 - E / log |t| := by
  obtain ⟨A, Τ, Ų⟩ := İ
  obtain ⟨B, Ι, Ŷ⟩ := į
  obtain ⟨C, Η, ŵ⟩ := Į
  let D := 5 * A + 4 * B + C
  have Υ : 1 ≤ D := by linarith
  refine ⟨(14 * D)⁻¹, ⟨by positivity, by rw [𝔉, inv_lt_inv₀ (by linarith) (by norm_num)]; linarith⟩,
    λ ρ ų σ Ž t Β Α ↦ ?_⟩
  have Ε : 0.6 < ŏ |t| := by grind [𝓱 zero_lt_two Α, log_two_gt_d9]
  let δ : ℝ := 1 / (2 * D * ŏ |t|)
  have Ź : δ ∈ Ioo 0 1 := ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩
  have ź (k : ℝ) : Summable (λ n ↦ (Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + k * I * t)) :=
    ı (by simp [Ź.1])
  have ű (k : ℝ) (n : ℕ) : (Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + k * I * t) =
      (Ὣ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - δ) * (n : ℂ) ^ (-k * I * t) := by
    rcases 𝕋 n 0 with rfl | ż
    · simp
    · rw [𝓵, ← cpow_neg, show -(1 + (δ : ℂ) + k * I * t) = (-(1 : ℂ) - δ) + (-k * I * t) by ring,
        cpow_add _ _ (Ũ.mpr ż), ← Ŗ]
  have ŷ (n : ℕ) : 3 * ((Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + (0 : ℝ) * I * t)) +
      4 * ((Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + (1 : ℝ) * I * t)) +
      (Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + (2 : ℝ) * I * t) =
      (Ὣ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - δ) * (3 + 4 * (n : ℂ) ^ (-I * t) + (n : ℂ) ^ (-2 * I * t)) := by
    rw [ű 0 n, ű 1 n, ű 2 n]; simp; ring
  have Ŵ := (((ź 0).mul_left 3).add ((ź 1).mul_left 4)).add (ź 2) |>.congr ŷ
  have Ÿ : 3 * (-(Œ Ŏ) (1 + δ) / Ŏ (1 + δ)) +
      4 * (-(Œ Ŏ) (1 + δ + I * t) / Ŏ (1 + δ + I * t)) +
      (-(Œ Ŏ) (1 + δ + 2 * I * t) / Ŏ (1 + δ + 2 * I * t)) =
      ∑' n : ℕ, (Ὣ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - δ) * (3 + 4 * (n : ℂ) ^ (-I * t) + (n : ℂ) ^ (-2 * I * t)) := by
    rw [Č (1 + δ) (by simp [Ź.1]), Č (1 + δ + I * t) (by simp [Ź.1]),
      Č (1 + δ + 2 * I * t) (by simp [Ź.1]), ← tsum_mul_left, ← tsum_mul_left]
    have ż := ((ź 0).mul_left 3).tsum_add ((ź 1).mul_left 4)
    have ſ := (((ź 0).mul_left 3).add ((ź 1).mul_left 4)).tsum_add (ź 2)
    simp [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, ofReal_ofNat] at ż ſ
    rw [← ż, ← ſ]; exact tsum_congr λ n ↦ by simpa using ŷ n
  have Κ : 0 ≤ 3 * -((Œ Ŏ) (1 + δ) / Ŏ (1 + δ)).re +
      4 * -((Œ Ŏ) (1 + δ + I * t) / Ŏ (1 + δ + I * t)).re +
      -((Œ Ŏ) (1 + δ + 2 * I * t) / Ŏ (1 + δ + 2 * I * t)).re := by
    have ſ := 𝔈 re Ÿ
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, Ŧ, 𝔧, neg_re] at ſ
    rw [ſ, re_tsum Ŵ]
    refine tsum_nonneg λ n ↦ ?_
    rcases 𝕋 n 0 with rfl | ż
    · simp
    · repeat rw [cpow_def_of_ne_zero (Ũ.mpr ż)]
      rw [← natCast_log]
      have Ż : (((Ὣ n : ℂ) * cexp (↑(ŏ n) * (-1 - ↑δ)) *
          (3 + 4 * cexp (↑(ŏ n) * (-I * ↑t)) + cexp (↑(ŏ n) * (-2 * I * ↑t)))).re) =
          2 * Ὣ n * Ὡ (ŏ n * (-1 - δ)) * (1 + Real.cos (ŏ n * t)) ^ 2 := by
        simp only [add_re, mul_re, ofReal_re, ofReal_im, exp_re, exp_im, sub_re, sub_im, neg_re, neg_im,
          one_re, one_im, re_ofNat, im_ofNat, I_re, I_im, mul_zero, zero_mul, ũ, Ř,
          sub_self, Ŧ, add_zero, zero_add, neg_zero, Real.cos_zero, Real.sin_zero, Real.exp_zero,
          Real.cos_neg, Real.sin_neg, mul_im, add_im, neg_mul, mul_neg]
        rw [show ŏ n * (2 * t) = 2 * (ŏ n * t) by ring, Real.cos_two_mul]; ring
      rw [Ż]
      exact 𝓺 (𝓺 (𝓺 (by grind) 𝓫) (𝔜 _)) (𝔁 _)
  have Ν := Ų δ Ź
  have Ζ := Ŷ δ Ź t Α (Ĳ Α) ρ ų Β
  have Μ := ŵ δ Ź t Α (Ĳ (by rw [𝔪, abs_ofNat]; grind))
  rw [← Ž] at Ζ
  have ž : 0 < 1 + δ - σ := by
    have : σ ≤ 1 := by by_contra! h; exact 𝓪 (Ž ▸ h) ų
    grind [Ź.1]
  have Ρ : 4 / (1 + δ - σ) ≤ 3 / δ + D * ŏ |t| := by
    have : 3 * A ≤ 5 * A * ŏ |t| := by nlinarith
    have : D * ŏ |t| = 5 * A * ŏ |t| + 4 * B * ŏ |t| + C * ŏ |t| := by simp [D]; ring
    linarith [show 3 * (1 / δ) = 3 / δ by ring, show 4 * (1 / (1 + δ - σ)) = 4 / (1 + δ - σ) by ring]
  rw [𝔮 ž, show 3 / δ = 6 * D * ŏ |t| by simp only [δ]; field_simp; ring] at Ρ
  have Ο : 7 * D * ŏ |t| * δ = 7 / 2 := by simp only [δ]; field_simp
  rw [le_sub_comm, 𝔮 (by grind), inv_le_iff_one_le_mul₀ (by grind)]
  nlinarith [show 7 * D * ŏ |t| * (1 + δ - σ) = 7 * D * ŏ |t| * (1 - σ) + 7 * D * ŏ |t| * δ by ring]
def E : ℝ := ĳ.choose
lemma Ĵ : E ∈ Ioo (0 : ℝ) (1 / 14 : ℝ) := ĳ.choose_spec.1
lemma ĵ : ∀ (ρ : ℂ), (Ŏ) ρ = 0 →
    ∀ (σ : ℝ), σ = ρ.re →
      ∀ (t : ℝ), t = ρ.im → |t| ≥ 2 →
        σ ≤ 1 - E / log |t| := ĳ.choose_spec.2
def Ķ (t : ℝ) : ℝ := E / log |t|
lemma ķ : ∀ (t : ℝ),
    |t| ≥ 2 →
      Ķ t < (1 : ℝ) / 9 := by
  intro t ű
  rw [Ķ, div_lt_div_iff₀ (𝓰 (by grind)) (ofNat_pos'), Ř]
  exact ť (by grind [Ĵ.2, log_two_gt_d9]) (𝓱 zero_lt_two ű)
lemma ĸ :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (t : ℝ), |t| ≥ 2 → ∀ (z : ℂ), (ų : t = z.im) → (Ų : z.re ∈ Icc (1 - Ķ t / 3) (3 / 2)) →
        ∀ (ű : (ĩ t).Finite),
    ‖(Œ (Ŏ)) (z) / (Ŏ) (z) - ∑ ρ ∈ ű.toFinset,
      Ő (Ŏ) ρ / (z - ρ)‖ ≤ C * ŏ |t| := by
  obtain ⟨C, Ÿ, ŷ⟩ := Ĭ
  refine ⟨C, Ÿ, λ t ŵ z ų Ų Ź ↦ ŷ t ŵ z ų.symm ⟨by grind [Ų.1, ķ t ŵ], by grind [Ų.2]⟩ (λ Ŵ ↦ ?_) Ź⟩
  have Ŷ : 1 - E / ŏ |t| < 1 - Ķ t / 3 := by
    simp only [Ķ, sub_lt_sub_iff_left]; exact div_lt_self (Ū Ĵ.1 (𝓰 (by grind))) one_lt_ofNat
  grind [Ų.1, ĵ z Ŵ z.re rfl t ų ŵ]
lemma Ĺ (t : ℝ) (Ÿ : |t| ≥ 3)
    (z : ℂ) (Ŷ : z.re ∈ Icc (1 - Ķ t / 3) (3 / 2))
    (ρ : ℂ) (ŷ : ρ ∈ ĩ t) :
    ‖z - ρ‖ ≥ Ķ t / 6 := by
  simp [ĩ] at ŷ
  have := abs_sub_abs_le_abs_sub t ρ.im; rw [abs_sub_comm] at this
  have Ŵ :=  by
    have h := 𝓲 (ρ - (3 / 2 + I * t))
    simp at h
    exact h.trans ŷ.2
  have ű : ŏ |ρ.im| ≤ 2 * ŏ |t| := by
    have Ų : ŏ (2 * |t|) ≤ 2 * ŏ |t| := by
      rw [← log_rpow (by grind)]
      have := 𝓬 Ÿ (𝕎 t); rw [← sq, ← 𝔣] at this
      exact 𝓱 (by grind) (by grind)
    refine Ŝ (𝓱 (by grind) ?_) Ų
    grind [abs_sub_abs_le_abs_sub ρ.im t]
  have ų : Ķ t ≤ 2 * (Ķ ρ.im) := by
    simp only [Ķ, mul_div, Ť]
    rw [div_le_div_iff₀ (𝓰 (by grind)) (𝓰 (by grind)), Ŗ]
    nlinarith [Ĵ.1, Ĵ.2]
  have ŵ := ĵ ρ ŷ.1 ρ.re rfl ρ.im rfl (by grind); rw [← Ķ] at ŵ
  calc Ķ t / 6 ≤ (1 - Ķ t / 3) - (1 - Ķ ρ.im) := by linarith
    _ ≤ z.re - ρ.re := by linarith [Ŷ.1, ŵ]
    _ = (z - ρ).re := by rw [sub_re]
    _ ≤ ‖z - ρ‖ := 𝔼 _
lemma ĺ : ∃ (F : ℝ) (_ : F = E / 3)
    (C : ℝ) (_ : 0 < C),
      ∀ (t : ℝ), 3 ≤ |t| → ∀ (σ : ℝ), σ ∈ Icc (1 - F / ŏ |t|) (3 / 2) →
        ‖(Œ (Ŏ)) (σ + t * I) / (Ŏ) (σ + t * I)‖ ≤ C * (ŏ |t|) ^ 2 := by
  obtain ⟨C, Ź, Ÿ⟩ := ĸ
  let d : ℝ := 5 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)
  have Ε : (1 : ℝ) < ‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖ := by
    rw [one_lt_div (Ŕ.mpr (𝓪 (by norm_num)))]
    simpa using Ħ (a := 3) (b := 3 / 2) (by norm_num) (by norm_num)
  have ŷ : 1 < d := by simp [d]; grind
  let D : ℝ := (1 + ŏ d / ŏ 3) / ŏ (10 / 9)
  have Μ : 0 < D := Ū (add_pos Ű (Ū (𝓰 ŷ) (𝓰 (by norm_num)))) (𝓰 (by norm_num))
  refine ⟨E / 3, rfl, 6 * D / E + C, by have := Ĵ.1; positivity, λ t ź σ Β ↦ ?_⟩
  obtain ⟨Α, Κ, ų, ſ⟩ := ī (by linarith : |t| ≥ 2)
  let g : ℂ → ℂ := λ z ↦ Ŏ (z + 3 / 2 + I * t) / Ŏ (3 / 2 + I * t)
  have Ŷ : Ŏ (3 / 2 + I * t) ≠ 0 := 𝓪 (by norm_num)
  have ű := Ĳ (by linarith : |t| ≥ 2)
  have ž := Ġ (by grind : (0 : ℝ) < 3 / 4) (by grind) (by grind : (3 / 4 : ℝ) < 5 / 6) (by grind)
    Α Κ ų (B := d * |t|) λ w Ζ ↦ (ſ w (Ζ.trans (by grind))).trans (by
      rw [show d * |t| = (5 * |t|) * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖) by simp [d]; ring]; exact 𝓬 (by grind) (by grind))
  have Ŵ : ∑ ρ ∈ ű.toFinset, (analyticOrderNatAt Ŏ ρ : ℝ) ≤ ŏ |t| * D := by
    rw [Finset.sum_nbij' (t := (Ĕ (by grind : (3 / 4 : ℝ) < 1) ų).toFinset)
      (g := λ ρ ↦ (analyticOrderNatAt g ρ : ℝ)) (λ ρ ↦ ρ - (3 / 2 + I * t)) (λ ρ ↦ ρ + (3 / 2 + I * t))
      (λ ρ Ų ↦ by simp only [𝔑, ē, ĩ, 𝕌] at Ų ⊢; exact ⟨Ų.2, by simp [š, Ų.1]⟩)
      (λ ρ Ų ↦ by simp only [𝔑, ē, ĩ, 𝕌] at Ų ⊢; exact ⟨by simpa [š, Ŷ] using Ų.2, by simpa using Ų.1⟩)
      (λ _ _ ↦ by ring) (λ _ _ ↦ by ring) λ ρ Ų ↦ by
        have Ž : ὺ ℂ (λ w ↦ Ŏ (w + 3 / 2 + I * t)) (ρ - (3 / 2 + I * t)) := by
          simp [š]; refine AnalyticAt.comp (ç λ h ↦ ?_) (analyticAt_id.add 𝔀)
          have Ι : ρ = 1 := by linear_combination h
          have Η := (ű.mem_toFinset.mp Ų).2; rw [Ι] at Η
          have := 𝓲 (1 - (3 / 2 + I * t)); simp at this; grind
        rw [Nat.cast_inj, ħ Ŷ Ž,
          show (λ w ↦ Ŏ (w + 3 / 2 + I * t)) = (λ w ↦ Ŏ (w + (3 / 2 + I * t))) by ext w; ring,
          Ī]; congr 1; ring]
    rw [← cast_sum]
    refine ž.trans ?_
    dsimp only [ŏ]; rw [show (5 / 6 : ℝ) / (3 / 4) = 10 / 9 by grind, Real.log_mul (by grind) (by grind), one_div_mul_eq_div]
    have Ż : ŏ d ≤ ŏ d / ŏ 3 * ŏ |t| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (𝓰 (by grind))]
      exact 𝓩 (𝓱 (by grind) ź) (𝓷 ŷ.le)
    calc (ŏ d + ŏ |t|) / ŏ (10 / 9)
        ≤ (ŏ d / ŏ 3 * ŏ |t| + ŏ |t|) / ŏ (10 / 9) :=
          div_le_div_of_nonneg_right (by grind) (𝓰 (by grind)).le
      _ = ŏ |t| * D := by simp [D]; ring
  let z : ℂ := σ + t * I
  have ŵ : z.re ∈ Icc (1 - Ķ t / 3) (3 / 2) := by simpa [z, Ķ, div_right_comm] using Β
  have ż : 1 ≤ ŏ |t| := (Ć ź).le
  calc ‖Œ Ŏ z / Ŏ z‖
      ≤ ‖Œ Ŏ z / Ŏ z - ∑ ρ ∈ ű.toFinset, ↑(analyticOrderNatAt Ŏ ρ) / (z - ρ)‖ +
        ‖∑ ρ ∈ ű.toFinset, ↑(analyticOrderNatAt Ŏ ρ) / (z - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ C * ŏ |t| + ∑ ρ ∈ ű.toFinset, (analyticOrderNatAt Ŏ ρ : ℝ) / ‖z - ρ‖ :=
        add_le_add (Ÿ t (by grind) z (by simp [z]) ŵ ű) ((norm_sum_le _ _).trans (by simp))
    _ ≤ C * ŏ |t| + (6 / Ķ t) * ∑ ρ ∈ ű.toFinset, (analyticOrderNatAt Ŏ ρ : ℝ) := by
        rw [add_le_add_iff_left, 𝔱]
        exact Finset.sum_le_sum λ ρ Ų ↦ by
          rw [Ť, mul_div, ← div_div_eq_mul_div]
          exact 𝓿 (𝔞 _) (by simp only [Ķ]; exact _root_.div_pos (_root_.div_pos Ĵ.1 (𝓰 (by grind : (1 : ℝ) < |t|))) (by grind))
            (Ĺ t ź z ŵ ρ (ű.mem_toFinset.mp Ų))
    _ ≤ C * ŏ |t| + 6 * D / E * ŏ |t| ^ 2 := by
        have := 𝓩 Ŵ (show 0 ≤ 6 / Ķ t by simp only [Ķ]; exact 𝔇 (by grind) (𝔇 Ĵ.1.le (𝓷 (by grind : (1 : ℝ) ≤ |t|))))
        rw [show 6 / Ķ t * (ŏ |t| * D) = 6 * D / E * ŏ |t| ^ 2 by simp only [Ķ]; field_simp [Ĵ.1.ne']] at this
        grind
    _ ≤ (6 * D / E + C) * ŏ |t| ^ 2 := by nlinarith [𝓩 (show ŏ |t| ≤ ŏ |t| ^ 2 by nlinarith) Ź.le]
def F : ℝ := ĺ.choose
lemma Ļ : F = E / 3 := ĺ.choose_spec.1
lemma ļ : F ∈ Ioo (0 : ℝ) (1 / 42 : ℝ) := by
  simp [Ļ, Ĵ.1, div_pos_iff_of_pos_left]
  grind [Ĵ.2]
lemma Ľ : ∃ (C : ℝ) (_ : 0 < C),
    ∀ (t : ℝ), 3 ≤ |t| →
      ∀ (σ : ℝ), σ ∈ Icc (1 - F / ŏ |t|) (3 / 2) →
          ‖(Œ (Ŏ)) (σ + t * I) / (Ŏ) (σ + t * I)‖ ≤ C * (ŏ |t|) ^ 2 :=
            ĺ.choose_spec.2
lemma ľ :
    ∃ C, ∀ (s : ℂ), 3/2 ≤ s.re → ‖Œ Ŏ s / Ŏ s‖ ≤ C := by
  obtain ⟨C, _, h⟩ := ċ
  refine ⟨2 + C, λ s Ų ↦ ?_⟩
  have ű := h s.re s.im (by grind)
  rw [re_add_im, 𝔧, 𝔢] at ű
  have ų : (s.re - 1)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by grind) two_pos]; grind
  grind
lemma Ŀ : ∃ (C : ℝ) (_ : 0 < C),
    ∀ (σ t : ℝ), 3 < |t| → σ ∈ Ici (1 - F / ŏ |t|) →
      ‖(Œ (Ŏ)) (σ + t * I) / (Ŏ) (σ + t * I)‖ ≤ C * ŏ |t| ^ (2 : ℝ) := by
  obtain ⟨Ŷ, Ų⟩ := Ľ
  obtain ⟨ŵ, ű⟩ := ľ
  have ų := (ŧ _).trans (ű 2 (by norm_num))
  use max Ŷ ŵ, lt_max_of_lt_left Ų.1
  intro σ t Ÿ ŷ
  by_cases Ŵ : σ ≤ 3 / 2
  · apply (Ų.2 t (by grind) σ ⟨ŷ, Ŵ⟩).trans
    gcongr
    · exact ŭ _ _
    · simp
  · refine (ű _ ?_).trans ?_
    · norm_num; linarith
    · nth_rewrite 1 [← ũ ŵ, ← ũ 1, ← sq]
      refine ŕ (Ů _ _) ?_ (𝔁 _) ?_
      · rw [one_pow, rpow_ofNat, one_le_sq_iff_one_le_abs, 𝓴 (𝓰 (by grind)), le_log_iff_exp_le (by grind)]
        grind [exp_one_lt_d9]
      · grind [Ů Ŷ ŵ]
end

section
open Complex Real Filter Topology Set Function MeasureTheory Nat ArithmeticFunction
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev

lemma ŀ {x u v : ℝ} (ű : 0 ≤ x) (ų : 0 ≤ u) (Ų : 0 ≤ v)
    (ŵ : x ≤ u ^ 2) (Ŵ : x ≤ v ^ 2) : x ≤ u * v :=
  le_of_sq_le_sq (by have := ŕ ŵ Ŵ ű (𝔁 u); grind) (𝓺 ų Ų)

lemma Ł {a : ℝ} (ha : 0 < a) : Integrable (λ t ↦ (a ^ 2 + t ^ 2)⁻¹) := by
  have ű : (λ t ↦ (a ^ 2 + t ^ 2)⁻¹) = λ t ↦ a ^ (-2 : ℤ) * (1 + (t / a) ^ 2)⁻¹ := by
    ext t; rw [zpow_neg, zpow_two, div_pow]; field_simp
  rw [ű]; exact (integrable_inv_one_add_sq.comp_div ha.ne').const_mul _

lemma ł {a : ℝ} (ha : 0 < a) : ∫ t : ℝ, (a ^ 2 + t ^ 2)⁻¹ = π / a := by
  have ű : (λ t ↦ (a ^ 2 + t ^ 2)⁻¹) = λ t ↦ a ^ (-2 : ℤ) * (1 + (t / a) ^ 2)⁻¹ := by
    ext t; rw [zpow_neg, zpow_two, div_pow]; field_simp
  rw [ű, integral_const_mul, Measure.integral_comp_div (λ u ↦ (1 + u ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, smul_eq_mul, 𝓴 ha, zpow_neg, zpow_two]
  field_simp

lemma Ń {σ a t : ℝ} (ha : 0 ≤ a) (Ų : a ≤ |σ|) (ű : a ≤ |σ + 1|) :
    a ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ := by
  have Ŵ : a ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + t * I‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_add_mul_I]
    have := 𝕀 ha Ų 2; rw [sq_abs] at this; grind
  have ų : a ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + t * I + 1‖ ^ 2 := by
    rw [show (σ : ℂ) + t * I + 1 = ((σ + 1 : ℝ) : ℂ) + t * I by push_cast; ring,
      ← normSq_eq_norm_sq, normSq_add_mul_I]
    have := 𝕀 ha ű 2; rw [sq_abs] at this; linarith
  exact ŀ (by positivity) (ŧ _) (ŧ _) Ŵ ų

lemma ń {y σ : ℝ} (ű : 0 < y) (ų : σ ≠ 0) (Ų : σ ≠ -1) :
    Integrable (λ t : ℝ ↦ (y : ℂ) ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))) := by
  let a := min |σ| |σ + 1|
  have ha : 0 < a := lt_min (abs_pos.mpr ų) (abs_pos.mpr λ h ↦ Ų (by grind))
  refine ((Ł ha).const_mul (y ^ σ)).mono' ?_ (.of_forall λ t ↦ ?_)
  · refine (Continuous.div (𝔰 (by fun_prop) (𝓽 (by exact_mod_cast ű.ne')))
      (by fun_prop) λ t ↦ ş (λ h ↦ ų (by simpa using 𝔈 ί h))
      (λ h ↦ Ų (by have := 𝔈 ί h; simp at this; grind))).aestronglyMeasurable
  · rw [ţ, ś, 𝓳 ű, show ((σ : ℂ) + t * I).re = σ by simp, 𝓵]
    exact 𝓩 (𝔭 (by positivity) (Ń ha.le (min_le_left _ _) (min_le_right _ _))) (𝓯 ű.le _)

lemma Ņ {y σ a : ℝ} (ŵ : 0 < y) (ha : 0 < a) (Ŵ : a ≤ |σ|) (ű : a ≤ |σ + 1|) (ų : y ^ σ ≤ 1) :
    ‖(1 / (2 * π * I)) * (I * ∫ t : ℝ, (y : ℂ) ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1)))‖ ≤ 1 / (2 * a) := by
  rw [ś, ś, norm_I, Ř, 𝔉, norm_inv, ś, ś,
    Complex.norm_ofNat, 𝓭, 𝓻, 𝔵 pi_nonneg, norm_I, ũ]
  have Ų : ‖∫ t : ℝ, (y : ℂ) ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))‖ ≤ π / a := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← ł ha]
    refine integral_mono (ń ŵ (abs_pos.mp (ť ha Ŵ))
      (λ h ↦ by rw [h] at ű; norm_num at ű; linarith)).norm (Ł ha) λ t ↦ ?_
    rw [ţ, ś, 𝓳 ŵ, show ((σ : ℂ) + t * I).re = σ by simp]
    exact (div_le_div₀ 𝔡 ų (by positivity) (Ń ha.le Ŵ ű)).trans_eq (𝔉 _)
  calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (π / a) := 𝓩 Ų (by positivity)
    _ = 1 / (2 * a) := by field_simp

lemma ņ {a b T : ℝ} {s : ℂ} (ű : a ≤ b) (Ŷ : 0 ≤ T) :
    s ∈ Rectangle (a - T * I) (b + T * I) ↔ s.re ∈ Icc a b ∧ s.im ∈ Icc (-T) T := by
  have ŵ : ((a : ℂ) - T * I).re = a := by simp
  have Ŵ : ((b : ℂ) + T * I).re = b := by simp
  have ų : ((a : ℂ) - T * I).im = -T := by simp
  have Ų : ((b : ℂ) + T * I).im = T := by simp
  rw [Rectangle, ŝ, ŵ, Ŵ, ų, Ų, uIcc_of_le ű, uIcc_of_le (by grind : -T ≤ T)]

lemma Ň {a b T : ℝ} {p : ℂ} (ű : a ≤ b) (Ŷ : 0 ≤ T) :
    Rectangle (a - T * I) (b + T * I) ∈ 𝓝 p ↔ p.re ∈ Ioo a b ∧ p.im ∈ Ioo (-T) T := by
  have ŵ : ((a : ℂ) - T * I).re = a := by simp
  have Ŵ : ((b : ℂ) + T * I).re = b := by simp
  have ų : ((a : ℂ) - T * I).im = -T := by simp
  have Ų : ((b : ℂ) + T * I).im = T := by simp
  rw [Ã, ŝ, ŵ, Ŵ, ų, Ų, uIoo_of_le ű, uIoo_of_le (by grind : -T ≤ T)]

lemma ň {y a b : ℝ} (ŵ : 0 < y) (ż : a < b)
    (ž : a ≠ 0) (Ž : a ≠ -1) (Ż : b ≠ 0) (ź : b ≠ -1) (A : ℂ)
    (Ŷ : ∀ T : ℝ, 1 ≤ T → Ì (λ s ↦ (y : ℂ) ^ s / (s * (s + 1))) (a - T * I) (b + T * I) = A) :
    (1 / (2 * π * I)) * (I * ∫ t : ℝ, (y : ℂ) ^ (b + t * I) / ((b + t * I) * (b + t * I + 1))) -
    (1 / (2 * π * I)) * (I * ∫ t : ℝ, (y : ℂ) ^ (a + t * I) / ((a + t * I) * (a + t * I + 1))) = A := by
  let g : ℂ → ℂ := λ s ↦ (y : ℂ) ^ s / (s * (s + 1))
  have Ε : ∀ ű : ℝ, |ű| = 1 → ὸ (λ T ↦ É g a b (ű * T)) atTop (𝓝 0) := λ ű ų ↦ by
    refine squeeze_zero_norm' (a := λ T : ℝ ↦ max (y ^ a) (y ^ b) / T ^ 2 * |b - a|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      refine 𝔄 λ σ hσ ↦ ?_
      rw [uIoc_of_le ż.le] at hσ
      rw [show ‖g (σ + ↑(ű * T) * I)‖ = y ^ σ / (‖(σ : ℂ) + ↑(ű * T) * I‖ * ‖(σ : ℂ) + ↑(ű * T) * I + 1‖) by
        simp [g, 𝓳 ŵ]]
      have Ų : y ^ σ ≤ max (y ^ a) (y ^ b) := by
        rcases le_total 1 y with Β | Β
        · exact (𝔖 Β hσ.2).trans (Ů _ _)
        · exact (rpow_le_rpow_of_exponent_ge ŵ Β hσ.1.le).trans (ŭ _ _)
      have Η : T ≤ ‖(σ : ℂ) + ↑(ű * T) * I‖ := by
        simpa [𝔪, ų, 𝓴 (by grind : 0 < T)] using 𝓲 ((σ : ℂ) + ↑(ű * T) * I)
      have Ζ : T ≤ ‖(σ : ℂ) + ↑(ű * T) * I + 1‖ := by
        simpa [𝔪, ų, 𝓴 (by linarith : 0 < T)] using 𝓲 ((σ : ℂ) + ↑(ű * T) * I + 1)
      exact div_le_div₀ (Ŝ (𝓯 ŵ.le _) Ų) Ų (by positivity) (by nlinarith)
    · simpa [𝓵] using ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (max (y ^ a) (y ^ b))).mul_const |b - a|
  have ſ := (intervalIntegral_tendsto_integral (ń ŵ Ż ź) tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have Α := (intervalIntegral_tendsto_integral (ń ŵ ž Ž) tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have Ŵ : ὸ (λ T : ℝ ↦ Ì g (a - T * I) (b + T * I)) atTop
      (𝓝 ((1 / (2 * π * I)) * (((0 - 0) + I * ∫ t : ℝ, g (b + t * I)) - I * ∫ t : ℝ, g (a + t * I)))) := by
    refine (((((Ε (-1) (by grind)).sub (Ε 1 (by grind))).add ſ).sub Α).const_mul (1 / (2 * π * I))).congr λ T ↦ ?_
    have ha' : ((a : ℂ) - T * I).re = a := by simp
    have hb' : ((b : ℂ) + T * I).re = b := by simp
    have Ÿ : ((a : ℂ) - T * I).im = -T := by simp
    have ŷ : ((b : ℂ) + T * I).im = T := by simp
    simp [g, Ì, Ë, Ê, ha', hb', Ÿ, ŷ, one_mul]
  have Ź := 𝔲 Ŵ (𝔷.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT using (Ŷ T hT).symm))
  linear_combination Ź

lemma ŉ {c y : ℝ} (Ŷ : 0 < c) (ų : 0 < y) :
    (1 / (2 * π * I)) * (I * ∫ t : ℝ, (y : ℂ) ^ (c + t * I) / ((c + t * I) * (c + t * I + 1))) =
      ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
  let g : ℂ → ℂ := λ s ↦ (y : ℂ) ^ s / (s * (s + 1))
  let L : ℂ := (1 / (2 * π * I)) * (I * ∫ t : ℝ, g (c + t * I))
  have ű : ∀ s : ℂ, s ≠ 0 → s ≠ -1 → ά ℂ g s := λ s Ÿ h1 =>
    (𝔃 𝔳 (𝓽 (by exact_mod_cast ų.ne'))).div
      (𝔳.mul (𝔳.add (𝓮 1)))
      (ş Ÿ λ h ↦ h1 (eq_neg_of_add_eq_zero_left h))
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [max_eq_right (by rw [sub_nonpos, one_le_div ų]; exact hy1), ofReal_zero]
    have hshift : ∀ R : ℝ, c < R → L = (1 / (2 * π * I)) * (I * ∫ t : ℝ, g (R + t * I)) := λ R hR ↦ by
      have Ÿ := ň ų hR Ŷ.ne' (by grind) (by grind) (by grind) 0 λ T _ ↦ by
        rw [Ì, smul_eq_mul, Í.vanishesOnRectangle (U := {s : ℂ | 0 < s.re})]
        · ring
        · exact λ s hs ↦ (ű s (𝓶 hs) λ h ↦ by rw [h] at hs; simp at hs; grind).differentiableWithinAt
        · intro s hs; simp [Rectangle, mem_reProdIm, sub_re, add_re, ofReal_re, mul_re, I_re, I_im,
            ofReal_im, mul_zero, mul_one, sub_self, sub_zero, add_zero, uIcc_of_le hR.le, mem_Icc] at hs
          exact ť Ŷ hs.1.1
      linear_combination -Ÿ
    have Ų : ὸ (λ R : ℝ ↦ (1 / (2 * π * I)) * (I * ∫ t : ℝ, g (R + t * I))) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := λ R : ℝ ↦ 1 / (2 * R))
        (by filter_upwards [𝔚 (max c 1)] with R hR
            have Ż := lt_of_le_of_lt (Ů _ _) hR
            exact Ņ ų (by grind) (by rw [𝓴 (by grind)]) (by rw [𝓴 (by grind)]; grind)
              (rpow_le_one ų.le hy1 (by grind)))
        (by simpa using (tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)).congr λ R ↦ by field_simp)
    exact 𝔲 (𝔷.congr' (by filter_upwards [𝔚 c] with R hR using hshift R hR)) Ų
  · rw [max_eq_left (by rw [sub_nonneg, div_le_one ų]; exact hy1.le)]
    have hres0 : ∀ T : ℝ, 1 ≤ T → Ì g ((-1 / 2 : ℝ) - T * I) (c + T * I) = 1 := λ T ź ↦ by
      have hp : Rectangle ((-1 / 2 : ℝ) - T * I) (c + T * I) ∈ 𝓝 (0 : ℂ) := by
        rw [Ň (by grind) (by grind)]; exact ⟨⟨by simp; grind, by simp [Ŷ]⟩, ⟨by simp; grind, by simp; grind⟩⟩
      have hholo : Í g (Rectangle ((-1 / 2 : ℝ) - T * I) (c + T * I) \ {0}) := λ s hs =>
        (ű s hs.2 λ h ↦ by have h1 := ((ņ (by grind) (by grind)).mp hs.1).1; rw [h] at h1; simp at h1; grind).differentiableWithinAt
      have hpole : (g - λ s ↦ (1 : ℂ) * (s - 0)⁻¹) =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) := by
        have ŷ : ά ℂ (λ s ↦ (y : ℂ) ^ s / (s + 1)) 0 :=
          (𝔃 𝔳 (𝓽 (by exact_mod_cast ų.ne'))).div
            (𝔳.add (𝓮 1)) (by grind)
        refine ((hasDerivAt_iff_tendsto_slope.mp ŷ.hasDerivAt).norm.isBoundedUnder_le.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl
        have hne1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s + 1 ≠ 0 := 𝔐 ((continuousAt_id.add 𝔻).eventually_ne (by norm_num))
        filter_upwards [𝔎, hne1] with s hs0 hs1
        simp only [g, slope_def_field, 𝔟, Ŧ, zero_add, cpow_zero, div_one, Ř]
        field_simp [hs0, hs1]
      simpa using Þ (by simp; grind) (by simp; grind) hp hholo hpole
    have hshift0 := ň ų (by grind : (-1 / 2 : ℝ) < c) (by grind) (by grind) Ŷ.ne' (by grind) 1 hres0
    have hres1 : ∀ R : ℝ, 2 < R → ∀ T : ℝ, 1 ≤ T →
        Ì g ((-R : ℝ) - T * I) ((-1 / 2 : ℝ) + T * I) = -(1 / (y : ℂ)) := λ R hR T ź ↦ by
      have hp : Rectangle ((-R : ℝ) - T * I) ((-1 / 2 : ℝ) + T * I) ∈ 𝓝 (-1 : ℂ) := by
        rw [Ň (by grind) (by grind)]; exact ⟨⟨by simp; grind, by simp; grind⟩, ⟨by simp; grind, by simp; grind⟩⟩
      have hholo : Í g (Rectangle ((-R : ℝ) - T * I) ((-1 / 2 : ℝ) + T * I) \ {-1}) := λ s hs =>
        (ű s (λ h ↦ by have h1 := ((ņ (by grind) (by grind)).mp hs.1).1; rw [h] at h1; simp at h1; grind) hs.2).differentiableWithinAt
      have hpole : (g - λ s ↦ (-(1 / (y : ℂ))) * (s - (-1 : ℂ))⁻¹) =O[𝓝[≠] (-1 : ℂ)] (1 : ℂ → ℂ) := by
        have ŷ : ά ℂ (λ s ↦ (y : ℂ) ^ s / s) (-1) :=
          (𝔃 𝔳 (𝓽 (by exact_mod_cast ų.ne'))).div 𝔳 (by grind)
        refine ((hasDerivAt_iff_tendsto_slope.mp ŷ.hasDerivAt).norm.isBoundedUnder_le.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl
        have ŵ : ∀ᶠ s in 𝓝[≠] (-1 : ℂ), s ≠ 0 := 𝔐 (continuousAt_id.eventually_ne (by grind))
        filter_upwards [𝔎, ŵ] with s hs hs0
        have hs1 := λ h ↦ hs (eq_neg_of_add_eq_zero_left h)
        simp only [g, slope_def_field, 𝔟, sub_neg_eq_add, cpow_neg_one]
        field_simp [hs0, hs1]
      simpa using Þ (by simp; grind) (by simp; grind) hp hholo hpole
    have Ŵ : ∀ R : ℝ, 2 < R → L - ((1 - 1 / y : ℝ) : ℂ) = (1 / (2 * π * I)) * (I * ∫ t : ℝ, g ((-R : ℝ) + t * I)) := λ R hR ↦ by
      have h1 := ň ų (by grind : (-R : ℝ) < -1 / 2) (by grind) (by grind) (by grind) (by grind) (-(1 / (y : ℂ))) (hres1 R hR)
      simp only [L, g] at hshift0 h1 ⊢; push_cast at hshift0 h1 ⊢; linear_combination hshift0 + h1
    have Ų : ὸ (λ R ↦ (1 / (2 * π * I)) * (I * ∫ t : ℝ, g ((-R : ℝ) + t * I))) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := λ R ↦ 1 / (2 * (R - 1)))
        (by filter_upwards [𝔚 (2 : ℝ)] with R hR
            refine Ņ ų (by grind) (by rw [abs_of_neg (by grind : (-R : ℝ) < 0)]; grind)
              (by rw [abs_of_neg (by grind : (-R : ℝ) + 1 < 0)]; grind) ?_
            rw [𝔶 ų.le]; exact inv_le_one_of_one_le₀ (one_le_rpow hy1.le (by grind)))
        (by have Ź := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).const_mul (1 / 2 : ℝ)
            rw [mul_zero] at Ź; exact Ź.congr λ R ↦ by simp [sub_eq_add_neg, Ť])
    exact ū.mp (𝔲 (𝔷.congr' (by filter_upwards [𝔚 (2 : ℝ)] with R hR using Ŵ R hR)) Ų)

def Ŋ (x : ℝ) : ℝ := ∑ n ∈ Ὧ (⌊x⌋₊ + 1), Ὣ n * (x - n)

lemma ŋ {x : ℝ} (ſ : 3 < x) :
    let c : ℝ := 1 + (ŏ x)⁻¹
    (Ŋ x : ℂ) = (1 / (2 * π * I)) * (I * ∫ t : ℝ,
      -(Œ Ŏ (c + t * I) / Ŏ (c + t * I)) * (x : ℂ) ^ (c + t * I + 1) /
        ((c + t * I) * (c + t * I + 1))) := by
  intro c
  have Ž : 1 < ŏ x := Ć ſ.le
  have Ÿ : 1 < c := by simp [c, lt_add_iff_pos_right, inv_pos]; grind
  have ű : 0 < c := by grind
  have ų : ∀ t : ℝ, -(Œ Ŏ (c + t * I) / Ŏ (c + t * I)) * (x : ℂ) ^ (c + t * I + 1) /
      ((c + t * I) * (c + t * I + 1)) =
      ∑' n : ℕ, (Ὣ n : ℂ) / (n : ℂ) ^ (c + t * I) * ((x : ℂ) ^ (c + t * I + 1) / ((c + t * I) * (c + t * I + 1))) := λ t ↦ by
    rw [← 𝔧, Č (c + t * I) (by simp [Ÿ]), mul_div_assoc, ← tsum_mul_right]
  simp_rw [ų]
  rw [integral_tsum]
  · have Ŵ : ∀ n : ℕ, (1 / (2 * π * I)) * (I * ∫ t : ℝ, (Ὣ n : ℂ) / (n : ℂ) ^ (c + t * I) *
        ((x : ℂ) ^ (c + t * I + 1) / ((c + t * I) * (c + t * I + 1)))) =
        ((Ὣ n * max (x - n) 0 : ℝ) : ℂ) := λ n ↦ by
      rcases 𝕋 n 0 with rfl | Ų
      · simp
      have Ż : (0 : ℝ) < n := cast_pos.mpr (pos_of_ne_zero Ų)
      have Ŷ : ∀ t : ℝ, (Ὣ n : ℂ) / (n : ℂ) ^ (c + t * I) *
          ((x : ℂ) ^ (c + t * I + 1) / ((c + t * I) * (c + t * I + 1))) =
          ((Ὣ n : ℂ) * x) * (((x / n : ℝ) : ℂ) ^ (c + t * I) / ((c + t * I) * (c + t * I + 1))) := λ t ↦ by
        have ž : ((x / n : ℝ) : ℂ) ^ (c + t * I) * (n : ℂ) ^ (c + t * I) = (x : ℂ) ^ (c + t * I) := by
          have := mul_cpow_ofReal_nonneg (a := x / n) (b := n) (r := c + t * I) (by positivity) (by positivity)
          push_cast at this ⊢; rw [← this, 𝔨 _ (Ũ.mpr Ų)]
        have ŷ : (x : ℂ) ^ (c + t * I + 1) = (x : ℂ) ^ (c + t * I) * x := by
          rw [cpow_add _ _ (by exact_mod_cast (by grind : x ≠ 0)), cpow_one]
        have Β : (n : ℂ) ^ (c + t * I) ≠ 0 := by rw [ne_eq, 𝕊]; exact λ h ↦ (Ũ.mpr Ų) h.1
        rw [ŷ, ← ž]; field_simp
      simp_rw [Ŷ, integral_const_mul]
      have ź := ŉ ű (Ū (by grind : 0 < x) Ż)
      rw [show (1 / (2 * π * I)) * (I * ((Ὣ n : ℂ) * x * ∫ t : ℝ, _)) =
          (Ὣ n : ℂ) * x * ((1 / (2 * π * I)) * (I * ∫ t : ℝ, _)) by ring, ź]
      push_cast; rw [Ŗ, ← ofReal_mul, mul_max_of_nonneg _ _ (by grind : 0 ≤ x), mul_zero,
        show x * (1 - 1 / (x / n)) = x - n by field_simp]
    rw [← tsum_mul_left, ← tsum_mul_left]; simp_rw [Ŵ]
    rw [tsum_eq_sum (s := Ὧ (⌊x⌋₊ + 1))]
    · rw [Ŋ, ofReal_sum]
      exact 𝔥 rfl λ n ż ↦ by
        rw [max_eq_left (sub_nonneg.mpr ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ż))).trans (Nat.floor_le (by grind))))]
    · intro n ż
      have Ε : x < n := (lt_floor_add_one x).trans_le (by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp ż))
      rw [max_eq_right (by grind), mul_zero, ofReal_zero]
  · intro n; rcases 𝕋 n 0 with rfl | Ų
    · simpa using aestronglyMeasurable_const
    refine ((𝔍.div (𝔰 (by fun_prop) (𝓽 (Ũ.mpr Ų)))
      λ t ↦ by rw [ne_eq, 𝕊]; exact λ h ↦ Ũ.mpr Ų h.1).mul
      ((𝔰 (by fun_prop) (𝓽 (by exact_mod_cast (by grind : x ≠ 0)))).div (by fun_prop)
        λ t ↦ ş (𝓶 (by simp; grind)) (𝓶 (by simp; grind)))).aestronglyMeasurable
  · rw [← lt_top_iff_ne_top]
    have Ź : ∀ n : ℕ, ∀ t : ℝ, ‖(Ὣ n : ℂ) / (n : ℂ) ^ (c + t * I) *
        ((x : ℂ) ^ (c + t * I + 1) / ((c + t * I) * (c + t * I + 1)))‖ₑ ≤
        ᾀ (Ὣ n / (n : ℝ) ^ c) * ᾀ (x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) := λ n t ↦ by
      rw [← ENNReal.ofReal_mul (𝔇 𝓫 (𝓯 (𝔞 _) _)), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases 𝕋 n 0 with rfl | Ų
      · simp
      rw [ś, ţ, ţ, ś, 𝓭, 𝔠 𝓫,
        𝔊 _ (by simp; grind),
        𝓳 (by grind : 0 < x),
        show ((c : ℂ) + t * I).re = c by simp, show ((c : ℂ) + t * I + 1).re = c + 1 by simp, 𝓵 (x ^ (c + 1))]
      have Α := Ń ű.le (by rw [𝓴 ű]) (by rw [𝓴 (by linarith)]; linarith) (t := t)
      exact 𝓩 (𝓩 (𝔭 (by positivity) Α) (𝓯 (by linarith) _))
        (𝔇 𝓫 (𝓯 (𝔞 _) _))
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum λ n ↦ lintegral_mono (Ź n)) ?_
    have ŵ : Measurable (λ t ↦ ᾀ (x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹)) :=
      ENNReal.measurable_ofReal.comp ((𝔍.mul ((𝔍.add (continuous_pow 2)).inv₀ λ t ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos ű) (𝔁 t)).ne')).measurable)
    simp_rw [lintegral_const_mul _ ŵ, ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ ?_
    · rw [lt_top_iff_ne_top, ← ENNReal.ofReal_tsum_of_nonneg (λ n ↦ 𝔇 𝓫 (𝓯 (𝔞 _) _))]
      · exact ENNReal.ofReal_ne_top
      · refine ((𝓼 (s := c) (by simp [Ÿ])).norm).congr λ n ↦ ?_
        rcases 𝕋 n 0 with rfl | Ų
        · simp [zero_rpow ű.ne']
        · rw [LSeries.term_of_ne_zero Ų, ţ, 𝓭, 𝔠 𝓫,
            𝔊 n (by simp [ű.ne']), ofReal_re]
    · rw [← ofReal_integral_eq_lintegral_ofReal ((Ł ű).const_mul _) (.of_forall λ t ↦ by positivity)]
      exact ENNReal.ofReal_lt_top

lemma Ō (σ t : ℝ) : |t| ^ 2 ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ := by
  have Ų : |t| ≤ ‖(σ : ℂ) + t * I‖ := by simpa using 𝓲 ((σ : ℂ) + t * I)
  have ű : |t| ≤ ‖(σ : ℂ) + t * I + 1‖ := by simpa using 𝓲 ((σ : ℂ) + t * I + 1)
  rw [sq]; exact ŕ Ų ű (𝕎 t) (ŧ _)

set_option maxHeartbeats 600000 in
lemma ō : ∃ c₀ > 0, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
    |Ŋ x - x ^ 2 / 2| ≤ C * x ^ 2 * Ὡ (-c₀ * (ŏ x) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨ό, hσ₂'lt, hnz_box⟩ := ć 3
  let σ₂ := max ό (1 / 2)
  have hσ₂_pos : 0 < σ₂ := ť (by norm_num) (Ů _ _)
  have hσ₂_lt : σ₂ < 1 := max_lt hσ₂'lt (by norm_num)
  have hnz_small : ∀ s : ℂ, σ₂ ≤ s.re → |s.im| ≤ 3 → Ŏ s ≠ 0 := λ s Ŵ Ŷ ↦ by
    have := hnz_box s.im Ŷ s.re ((ŭ _ _).trans Ŵ); rwa [re_add_im] at this
  obtain ⟨Cζ, 𝒱, hζ_unif⟩ := Ŀ
  obtain ⟨𝓂, 𝒽, Χ⟩ := ċ
  let K := 2 * (𝓂 + 1)
  have hcompact : IsCompact ((Icc σ₂ 1 ×ℂ {-3, 3}) ∪ ({σ₂} ×ℂ Icc (-3) 3)) :=
    (isCompact_Icc.reProdIm (isCompact_singleton.union isCompact_singleton)).union (isCompact_singleton.reProdIm isCompact_Icc)
  have hholo_comp : Í (λ s ↦ -(Œ Ŏ s / Ŏ s))
      ((Icc σ₂ 1 ×ℂ {-3, 3}) ∪ ({σ₂} ×ℂ Icc (-3) 3)) := by
    refine (Ĉ ?_ ?_).neg
    · rintro (⟨_, Ŷ⟩ | ⟨Ŵ, _⟩)
      · rcases Ŷ with h | h <;> norm_num at h
      · change (1 : ℂ).re = σ₂ at Ŵ; simp at Ŵ; linarith
    · rintro s (⟨Ŵ, Ŷ⟩ | ⟨Ŵ, Ŷ⟩)
      · refine hnz_small s Ŵ.1 ?_; rcases Ŷ with h | h <;> change s.im = _ at h <;> rw [h] <;> norm_num
      · change s.re = σ₂ at Ŵ; exact hnz_small s Ŵ.ge (Ţ.mpr Ŷ)
  obtain ⟨𝒲, ο⟩ := hcompact.exists_bound_of_continuousOn hholo_comp.continuousOn
  let B := max 𝒲 0 + 1
  have 𝒵 : 0 < B := by positivity
  let c₀ := Ὤ F / 2
  have hc₀ : 0 < c₀ := by have := ļ.1; positivity
  let C_tot := 2 * K * Ὡ 1 + 4 * Cζ * Ὡ 1 + 64 * Cζ + 2 * B + 6 * B / σ₂ ^ 2
  refine ⟨c₀, hc₀, C_tot, by positivity, ?_⟩
  let Tx : ℝ → ℝ := λ x ↦ Ὡ (Ὤ (F * ŏ x))
  have hTx_inf : ὸ Tx atTop atTop := tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp (tendsto_log_atTop.const_mul_atTop ļ.1))
  have hσ₂_ev : ∀ᶠ x : ℝ in atTop, σ₂ < 1 - F / ŏ (Tx x) := by
    have ht : ὸ (λ x ↦ 1 - F / ŏ (Tx x)) atTop (𝓝 (1 - F * 0)) :=
      tendsto_const_nhds.sub (Tendsto.const_mul F (tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp hTx_inf)))
    rw [mul_zero, Ŧ] at ht; exact (tendsto_order.mp ht).1 _ hσ₂_lt
  have hlog_ev : ∀ᶠ x : ℝ in atTop, ŏ x ≤ Ὡ (c₀ * Ὤ (ŏ x)) := by
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop ((4 / c₀) ^ 4 + 2)] with x ς
    have ϊ : 1 < ŏ x := by linarith [show (0 : ℝ) ≤ (4 / c₀) ^ 4 by positivity]
    have 𝒶 := log_le_rpow_div (by linarith : 0 ≤ ŏ x) (by norm_num : (0 : ℝ) < 1 / 4)
    have Κ : (ŏ x ^ (1 / 4 : ℝ)) ^ 4 = ŏ x := by rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
    have Ν : 4 / c₀ ≤ ŏ x ^ (1 / 4 : ℝ) := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (𝓯 (by linarith) _) (by rw [Κ]; linarith)
    have hsq : ŏ x ^ (1 / 4 : ℝ) * ŏ x ^ (1 / 4 : ℝ) = Real.sqrt (ŏ x) := by
      rw [← 𝔤 (by linarith), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, 𝔔]
    have Ź := 𝓩 (𝓬 Ν (𝓯 (by linarith : 0 ≤ ŏ x) (1 / 4))) hc₀.le
    rw [← Ŗ, mul_div_cancel₀ _ hc₀.ne', hsq] at Ź
    exact (Real.log_le_iff_le_exp (by linarith)).mp (by linarith)
  have hsq_ev : ∀ᶠ x : ℝ in atTop, ŏ (Tx x) ^ 2 ≤ Tx x := by
    filter_upwards [hTx_inf.eventually_ge_atTop (256 : ℝ)] with x 𝓅
    have ϋ := Real.log_le_rpow_div (by linarith : 0 ≤ Tx x) (by norm_num : (0 : ℝ) < 1 / 4)
    have 𝒷 : (Tx x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (Tx x) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, 𝔔]
    have 𝓀 : 16 ≤ Ὤ (Tx x) := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
    have 𝒶 := sq_sqrt (by linarith : 0 ≤ Tx x)
    have ϊ := 𝓷 (by linarith : 1 ≤ Tx x)
    nlinarith [𝔁 (ŏ (Tx x)), Real.sqrt_nonneg (Tx x)]
  have hσ₂_pow : ∀ᶠ x : ℝ in atTop, x ^ (σ₂ - 1) ≤ Ὡ (-c₀ * Ὤ (ŏ x)) := by
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop ((c₀ / (1 - σ₂)) ^ 2 + 1), 𝔚 (3 : ℝ)] with x ς 𝓀
    have ϊ := 𝓰 (by linarith : 1 < x)
    have ϋ : c₀ / (1 - σ₂) ≤ Ὤ (ŏ x) := by rw [le_sqrt (𝔇 hc₀.le (sub_nonneg.mpr hσ₂_lt.le)) ϊ.le]; linarith
    have 𝒷 := 𝓩 (𝓬 ϋ (sqrt_nonneg (ŏ x))) (sub_pos.mpr hσ₂_lt).le
    rw [← Ŗ, mul_div_cancel₀ _ (sub_pos.mpr hσ₂_lt).ne', mul_self_sqrt ϊ.le] at 𝒷
    rw [rpow_def_of_pos (by linarith)]; exact exp_le_exp.mpr (by linarith)
  filter_upwards [𝔚 (3 : ℝ), hTx_inf.eventually_gt_atTop 3, hσ₂_ev, hlog_ev, hsq_ev, hσ₂_pow] with
    x ς hT3 hσ₂lt hlog_b hsq_b hσ₂p
  let c := 1 + (ŏ x)⁻¹
  let T := Tx x
  let σ₁ := 1 - F / ŏ T
  have hlogx := Ć ς.le
  have Υ : 1 < c := by simp [c, lt_add_iff_pos_right, inv_pos]; linarith
  have 𝒻 : c < 2 := by linarith [inv_lt_one_of_one_lt₀ hlogx]
  have hlogT : ŏ T = Ὤ (F * ŏ x) := log_exp _
  have υ := Ć hT3.le
  have hσ₁lt : σ₁ < 1 := sub_lt_self _ (Ū ļ.1 (by linarith))
  have hσ₁pos : 0 < σ₁ := ŗ hσ₂_pos hσ₂lt
  let Φ : ℂ → ℂ := λ s ↦ -(Œ Ŏ s / Ŏ s) * (x : ℂ) ^ (s + 1) / (s * (s + 1))
  let Ex := Ὡ (-c₀ * Ὤ (ŏ x))
  have hΦn : ∀ σ t : ℝ, ‖Φ (σ + t * I)‖ =
      ‖Œ Ŏ (σ + t * I) / Ŏ (σ + t * I)‖ * x ^ (σ + 1) * (‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖)⁻¹ := λ σ t ↦ by
    simp [Φ, 𝓳 (by linarith : 0 < x), 𝓵]
  have hxc : x ^ (c + 1) = Ὡ 1 * x ^ 2 := by
    rw [show c + 1 = 2 + (ŏ x)⁻¹ by simp [c]; ring, 𝔤 (by linarith),
      𝔣, rpow_inv_log (by linarith) (by linarith), Ť]
  have hxσ₁ : x ^ (σ₁ + 1) = x ^ 2 * Ὡ (-Ὤ (F * ŏ x)) := by
    rw [show σ₁ + 1 = 2 + (-F / ŏ T) by simp [σ₁]; ring, 𝔤 (by linarith),
      𝔣, rpow_def_of_pos (by linarith)]
    congr 2; rw [hlogT]
    have hsq := sq_sqrt (𝓺 ļ.1.le (by linarith : 0 ≤ ŏ x))
    have Μ := Real.sqrt_pos.mpr (mul_pos ļ.1 (by linarith : 0 < ŏ x))
    rw [show ŏ x * (-F / Real.sqrt (F * ŏ x)) = -(F * ŏ x) / Real.sqrt (F * ŏ x) by ring, div_eq_iff Μ.ne']; linarith
  have hsqrt_split : Real.sqrt (F * ŏ x) = 2 * (c₀ * Real.sqrt (ŏ x)) := by rw [Real.sqrt_mul ļ.1.le]; simp [c₀]; ring
  have hexp_half : Real.exp (-Real.sqrt (F * ŏ x)) ≤ Ex := Real.exp_le_exp.mpr (by rw [hsqrt_split]; nlinarith [Real.sqrt_nonneg (ŏ x)])
  have hΦ_holo_large : Í Φ ((Icc σ₁ 2 ×ℂ Icc (-T) T) \ {1}) := by
    have ώ : Í (λ s ↦ -(Œ Ŏ s / Ŏ s)) ((Icc σ₁ 2 ×ℂ Icc (-T) T) \ {1}) := by
      refine (Ĉ (λ h ↦ h.2 rfl) λ s ű ↦ ?_).neg
      have Ž := (ŝ.mp ű.1).1; have Ι := (ŝ.mp ű.1).2
      by_cases ht : |s.im| ≤ 3
      · exact hnz_small s (hσ₂lt.le.trans Ž.1) ht
      · push Not at ht; intro 𝓁
        have 𝓃 := ĵ s 𝓁 s.re rfl s.im rfl (by linarith)
        have 𝓆 : F / ŏ T < E / ŏ |s.im| := by
          rw [Ļ, div_div]
          exact (div_lt_div_of_pos_left Ĵ.1 (by positivity) (by linarith)).trans_le
            (𝓿 Ĵ.1.le (𝓰 (by linarith)) (𝓱 (by linarith) (Ţ.mpr Ι)))
        linarith [Ž.1]
    refine (ώ.mul λ s _ ↦ (𝔃 (𝔳.add (𝓮 1))
      (𝓽 (by exact_mod_cast (by linarith : x ≠ 0)))).differentiableWithinAt).div
      (λ s _ ↦ (𝔳.mul (𝔳.add (𝓮 1))).differentiableWithinAt)
      λ s ű ↦ ş (𝓶 (ť hσ₁pos (ŝ.mp ű.1).1.1))
        (𝓶 (by have := (ŝ.mp ű.1).1.1; simp; linarith))
  have hΦ_holo_small : Í Φ (Rectangle (σ₂ - 3 * I) (σ₁ + 3 * I)) := by
    have Ų : Rectangle (σ₂ - 3 * I) (σ₁ + 3 * I) ⊆ (Icc σ₂ 2 ×ℂ Icc (-3) 3) \ {1} := λ s ű ↦ by
      have hs' : s ∈ Rectangle (σ₂ - (3 : ℝ) * I) (σ₁ + (3 : ℝ) * I) := by simpa using ű
      rw [ņ hσ₂lt.le (by norm_num)] at hs'; have ű := hs'
      exact ⟨⟨⟨ű.1.1, by linarith [ű.1.2]⟩, ű.2⟩, λ h ↦ by rw [h] at ű; simp at ű; linarith⟩
    have ώ : Í (λ s ↦ -(Œ Ŏ s / Ŏ s)) ((Icc σ₂ 2 ×ℂ Icc (-3) 3) \ {1}) :=
      (Ĉ (λ h ↦ h.2 rfl) λ s ű ↦ hnz_small s (ŝ.mp ű.1).1.1 (Ţ.mpr (ŝ.mp ű.1).2)).neg
    refine ((ώ.mono Ų).mul λ s _ ↦ (𝔃 (𝔳.add (𝓮 1))
      (𝓽 (by exact_mod_cast (by linarith : x ≠ 0)))).differentiableWithinAt).div
      (λ s _ ↦ (𝔳.mul (𝔳.add (𝓮 1))).differentiableWithinAt)
      λ s ű ↦ ş (𝓶 (ť hσ₂_pos (ŝ.mp (Ų ű).1).1.1))
        (𝓶 (by have := (ŝ.mp (Ų ű).1).1.1; simp; linarith))
  have hζ_c : ∀ t : ℝ, ‖Œ Ŏ (c + t * I) / Ŏ (c + t * I)‖ ≤ K * ŏ x := λ t ↦ by
    have ϋ := Χ c t Υ
    rw [𝔧, 𝔢, show (c - 1)⁻¹ = ŏ x by simp [c] ] at ϋ; nlinarith
  have hΦ_int : Integrable (λ t : ℝ ↦ Φ (c + t * I)) := by
    have Α : Continuous (λ t : ℝ ↦ Φ (c + t * I)) := by
      refine Continuous.div (Continuous.mul ?_ (𝔰 (by fun_prop) (𝓽 (by exact_mod_cast (by linarith : x ≠ 0)))))
        (by fun_prop) λ t ↦ ş (𝓶 (by simp; linarith)) (𝓶 (by simp; linarith))
      refine Continuous.neg (Continuous.div ?_ ?_ λ t ↦ 𝓪 (by simp; linarith))
      · exact continuous_iff_continuousAt.mpr λ t ↦ (è (λ h ↦ by have := 𝔈 ί h; simp at this; linarith)).continuousAt.comp (by fun_prop)
      · exact continuous_iff_continuousAt.mpr λ t ↦ (𝔂 (λ h ↦ by have := 𝔈 ί h; simp at this; linarith)).continuousAt.comp (by fun_prop)
    refine ((Ł (by linarith : 0 < c)).const_mul (K * ŏ x * x ^ (c + 1))).mono' Α.aestronglyMeasurable (.of_forall λ t ↦ ?_)
    rw [hΦn]
    have hp := Ń (by linarith : 0 ≤ c) (by rw [𝓴 (by linarith : 0 < c)]) (by rw [𝓴 (by linarith : 0 < c + 1)]; linarith) (t := t)
    exact ŕ (𝓬 (hζ_c t) (𝓯 (by linarith) _)) (𝔭 (by positivity) hp) (by positivity) (by positivity)
  have hsplit_c : ∫ t : ℝ, Φ (c + t * I) = (∫ t in Iic (-T), Φ (c + t * I)) + (∫ t in (-T)..T, Φ (c + t * I)) + (∫ t in Ioi T, Φ (c + t * I)) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := T),
      setIntegral_union (Iic_disjoint_Ioi 𝕁) 𝔓 hΦ_int.integrableOn hΦ_int.integrableOn,
      ← Iic_union_Ioc_eq_Iic (by linarith : -T ≤ T),
      setIntegral_union (Iic_disjoint_Ioc 𝕁) measurableSet_Ioc hΦ_int.integrableOn hΦ_int.integrableOn,
      𝕂 (by linarith)]
  have hrect1 : Ì Φ (σ₁ - T * I) (c + T * I) = (x : ℂ) ^ 2 / 2 := by
    have hp : Rectangle (σ₁ - T * I) (c + T * I) ∈ 𝓝 (1 : ℂ) := by
      rw [Ň (by linarith) (by linarith)]; exact ⟨⟨by simp [hσ₁lt], by simp [Υ]⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    have Ų : Rectangle (σ₁ - T * I) (c + T * I) ⊆ Icc σ₁ 2 ×ℂ Icc (-T) T := λ s ű ↦ by
      rw [ņ (by linarith) (by linarith)] at ű; exact ⟨⟨ű.1.1, by linarith [ű.1.2]⟩, ű.2⟩
    have 𝒸 : Í (λ s ↦ (x : ℂ) ^ (s + 1) / (s * (s + 1))) (Rectangle (σ₁ - T * I) (c + T * I)) :=
      λ s ű ↦ ((𝔃 (𝔳.add (𝓮 1)) (𝓽 (by exact_mod_cast (by linarith : x ≠ 0)))).div
        (𝔳.mul (𝔳.add (𝓮 1)))
        (ş (𝓶 (ť hσ₁pos (Ų ű).1.1))
          (𝓶 (by have := (Ų ű).1.1; simp; linarith)))).differentiableWithinAt
    have 𝒹 : ((λ s ↦ -(Œ Ŏ s / Ŏ s)) - λ s ↦ 1 * (s - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
      convert ą using 1; ext s; simp [𝔧]
    have ž : (Φ - λ s ↦ ((x : ℂ) ^ 2 / 2) * (s - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
      convert é 𝒸 hp 𝒹 using 1; ext s; simp only [Φ, 𝔟, Pi.mul_apply, 𝔸, cpow_two, Ř]; ring
    exact Þ (by simp; linarith) (by simp; linarith) hp (hΦ_holo_large.mono (sdiff_subset_sdiff_left Ų)) ž
  have hrect2 : Ë Φ (σ₂ - 3 * I) (σ₁ + 3 * I) = 0 := Í.vanishesOnRectangle hΦ_holo_small 𝕍
  have hcont_σ₁ : ContinuousOn (λ t : ℝ ↦ Φ (σ₁ + t * I)) (Icc (-T) T) :=
    hΦ_holo_large.continuousOn.comp (by fun_prop) λ t ht ↦ ⟨⟨by simp; linarith, by simp [ht]⟩, λ h ↦ by have := 𝔈 ί h; simp at this; linarith⟩
  have hsplit_σ₁ : ∫ t in (-T)..T, Φ (σ₁ + t * I) = (∫ t in (-T)..(-3), Φ (σ₁ + t * I)) + (∫ t in (-3)..3, Φ (σ₁ + t * I)) + (∫ t in (3 : ℝ)..T, Φ (σ₁ + t * I)) := by
    have Ÿ : ὰ (λ t ↦ Φ (σ₁ + t * I)) volume (-T) (-3) :=
      (hcont_σ₁.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc 𝕁 (by linarith))).intervalIntegrable
    have hi2 : ὰ (λ t ↦ Φ (σ₁ + t * I)) volume (-3) 3 :=
      (hcont_σ₁.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
    have 𝒮 : ὰ (λ t : ℝ ↦ Φ (σ₁ + t * I)) volume 3 T :=
      (hcont_σ₁.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) 𝕁)).intervalIntegrable
    rw [intervalIntegral.integral_add_adjacent_intervals Ÿ hi2, intervalIntegral.integral_add_adjacent_intervals (Ÿ.trans hi2) 𝒮]
  let i1 := ∫ t in Iic (-T), Φ (c + t * I)
  let i2 := ∫ t in Ioi T, Φ (c + t * I)
  let i3 := ∫ σ in σ₁..c, Φ (σ + (-T : ℝ) * I)
  let i4 := ∫ σ in σ₁..c, Φ (σ + T * I)
  let i5 := ∫ t in (-T)..(-3), Φ (σ₁ + t * I)
  let i6 := ∫ t in (3 : ℝ)..T, Φ (σ₁ + t * I)
  let i7 := ∫ σ in σ₂..σ₁, Φ (σ + (-3 : ℝ) * I)
  let i8 := ∫ σ in σ₂..σ₁, Φ (σ + (3 : ℝ) * I)
  let i9 := ∫ t in (-3)..3, Φ (σ₂ + t * I)
  have hpsi1 := ŋ ς
  change (Ŋ x : ℂ) = (1 / (2 * π * I)) * (I * ∫ t : ℝ, Φ (c + t * I)) at hpsi1
  have hre1 : ((σ₁ : ℂ) - T * I).re = σ₁ := by simp
  have hre2 : ((c : ℂ) + T * I).re = c := by simp
  have Τ : ((σ₁ : ℂ) - T * I).im = -T := by simp
  have Ρ : ((c : ℂ) + T * I).im = T := by simp
  have hre3 : ((σ₂ : ℂ) - 3 * I).re = σ₂ := by simp
  have hre4 : ((σ₁ : ℂ) + 3 * I).re = σ₁ := by simp
  have Ο : ((σ₂ : ℂ) - 3 * I).im = -3 := by simp
  have him4 : ((σ₁ : ℂ) + 3 * I).im = 3 := by simp
  simp only [Ì, Ë, É, Ê, hre1, hre2, Τ, Ρ, hre3, hre4, Ο, him4, smul_eq_mul] at hrect1 hrect2
  have hdiff_eq : ((Ŋ x - x ^ 2 / 2 : ℝ) : ℂ) = (1 / (2 * π * I)) * (I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6 - i7 + i8 + I * i9) := by
    dsimp only [i1, i2, i3, i4, i5, i6, i7, i8, i9]; push_cast at hrect1 hrect2 ⊢; rw [hpsi1, hsplit_c]
    linear_combination hrect1 + (1 / (2 * π * I)) * hrect2 + (1 / (2 * π * I)) * I * hsplit_σ₁
  have hnorm_c : ‖(1 : ℂ) / (2 * π * I)‖ ≤ 1 := by
    simp only [𝔉, norm_inv, ś, Complex.norm_ofNat, 𝓭, 𝓻, 𝔵 pi_nonneg, norm_I, ũ]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have htail : ∀ sgn : ℝ, |sgn| = 1 → ‖∫ t in Ioi T, Φ (c + ↑(sgn * t) * I)‖ ≤ K * Ὡ 1 * x ^ 2 * Ex := λ sgn ų ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    have Ÿ : IntegrableOn (λ t : ℝ ↦ ‖Φ (c + ↑(sgn * t) * I)‖) (Ioi T) := by
      rcases eq_or_eq_neg_of_abs_eq ų with rfl | rfl
      · simpa using hΦ_int.norm.integrableOn
      · simpa using hΦ_int.norm.comp_neg.integrableOn
    have hi2 : IntegrableOn (λ t : ℝ ↦ (K * ŏ x * (Ὡ 1 * x ^ 2)) * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _
    have 𝒞 : ∫ t in Ioi T, ‖Φ (c + ↑(sgn * t) * I)‖ ≤ ∫ t in Ioi T, (K * ŏ x * (Ὡ 1 * x ^ 2)) * t ^ (-2 : ℝ) :=
      integral_mono_ae Ÿ hi2 (by
        filter_upwards [ae_restrict_mem 𝔓] with t ht
        have ŵ : |sgn * t| = t := by rw [𝔪, ų, Ř, 𝓴 (ŗ (by linarith) ht)]
        rw [hΦn, hxc, show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [𝔶 (by linarith [ht.out]), 𝔣]]
        exact ŕ (𝓬 (hζ_c _) (by positivity))
          (𝔭 (sq_pos_of_pos (by linarith [ht.out])) (by simpa [ŵ] using Ō c (sgn * t))) (by positivity) (by positivity))
    have Ζ : ∫ t in Ioi T, t ^ (-2 : ℝ) = T⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]; norm_num; rw [Real.rpow_neg_one]
    have ź : ŏ x * T⁻¹ ≤ Ex := by
      rw [show T⁻¹ = Ὡ (-(2 * (c₀ * Ὤ (ŏ x)))) by simp [T, Tx, ← Real.exp_neg, hsqrt_split]]
      calc ŏ x * _ ≤ Ὡ (c₀ * Ὤ (ŏ x)) * Ὡ (-(2 * (c₀ * Ὤ (ŏ x)))) :=
            𝓬 hlog_b (𝔜 _)
        _ = Ex := by rw [← Real.exp_add]; congr 1; ring
    rw [integral_const_mul, Ζ] at 𝒞
    have Ź := 𝓩 ź (by positivity : 0 ≤ K * Ὡ 1 * x ^ 2)
    linarith [show K * ŏ x * (Ὡ 1 * x ^ 2) * T⁻¹ = K * Ὡ 1 * x ^ 2 * (ŏ x * T⁻¹) by ring]
  have 𝒯 : ‖i2‖ ≤ K * Ὡ 1 * x ^ 2 * Ex := by simpa [i2] using htail 1 (by norm_num)
  have 𝒰 : ‖i1‖ ≤ K * Ὡ 1 * x ^ 2 * Ex := by
    have hchg : i1 = ∫ t in Ioi T, Φ (c + ↑((-1 : ℝ) * t) * I) := by
      simpa [i1] using (integral_comp_neg_Ioi (c := T) (f := λ t ↦ Φ (c + t * I))).symm
    rw [hchg]; exact htail (-1) (by norm_num)
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 → ‖∫ σ in σ₁..c, Φ (σ + ↑(sgn * T) * I)‖ ≤ 2 * Cζ * Ὡ 1 * x ^ 2 * Ex := λ sgn ų ↦ by
    refine (𝔄 (C := Cζ * Ὡ 1 * x ^ 2 * T⁻¹) λ σ ż ↦ ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at ż; rw [hΦn]
      have ŷ : |sgn * T| = T := by rw [𝔪, ų, Ř, 𝓴 (by linarith)]
      have hζb : ‖Œ Ŏ (σ + ↑(sgn * T) * I) / Ŏ (σ + ↑(sgn * T) * I)‖ ≤ Cζ * ŏ T ^ 2 := by
        simpa [ŷ] using hζ_unif σ (sgn * T) (by linarith) (by rw [mem_Ici, ŷ]; exact ż.1.le)
      have hxle : x ^ (σ + 1) ≤ Ὡ 1 * x ^ 2 := by rw [← hxc]; exact 𝔖 (by linarith) (by linarith [ż.2])
      calc _ ≤ (Cζ * ŏ T ^ 2) * (Ὡ 1 * x ^ 2) * (T ^ 2)⁻¹ :=
            ŕ (ŕ hζb hxle (𝓯 (by linarith) _) (by positivity))
              (𝔭 (by positivity) (by simpa [ŷ] using Ō σ (sgn * T))) (by positivity) (by positivity)
        _ = Cζ * Ὡ 1 * x ^ 2 * (ŏ T ^ 2 * (T ^ 2)⁻¹) := by ring
        _ ≤ Cζ * Ὡ 1 * x ^ 2 * T⁻¹ := 𝓩 (by rw [← 𝓵, 𝔮 (by positivity)]; exact hsq_b.trans_eq (by rw [sq, ← Ŗ, inv_mul_cancel₀ (by linarith : T ≠ 0), Ř])) (by positivity)
    · rw [𝔵 (by linarith)]
      have Ε : T⁻¹ ≤ Ex := by rw [show T⁻¹ = Ὡ (-Ὤ (F * ŏ x)) by simp [T, Tx, ← Real.exp_neg]]; exact hexp_half
      have Ź := 𝓩 (ŕ Ε (show c - σ₁ ≤ 2 by linarith) (by linarith) (𝔜 _)) (by positivity : 0 ≤ Cζ * Ὡ 1 * x ^ 2)
      linarith [show Cζ * Ὡ 1 * x ^ 2 * T⁻¹ * (c - σ₁) = Cζ * Ὡ 1 * x ^ 2 * (T⁻¹ * (c - σ₁)) by ring,
        show Cζ * Ὡ 1 * x ^ 2 * (Ex * 2) = 2 * Cζ * Ὡ 1 * x ^ 2 * Ex by ring]
  have 𝒬 : ‖i3‖ ≤ 2 * Cζ * Ὡ 1 * x ^ 2 * Ex := by simpa [i3] using hhoriz (-1) (by norm_num)
  have 𝒪 : ‖i4‖ ≤ 2 * Cζ * Ὡ 1 * x ^ 2 * Ex := by simpa [i4] using hhoriz 1 (by norm_num)
  have hver : ∀ sgn : ℝ, |sgn| = 1 → ‖∫ t in (3 : ℝ)..T, Φ (σ₁ + ↑(sgn * t) * I)‖ ≤ 32 * Cζ * x ^ 2 * Ex := λ sgn ų ↦ by
    refine (intervalIntegral.norm_integral_le_integral_norm hT3.le).trans ?_
    rw [𝕂 hT3.le]
    have Ÿ : IntegrableOn (λ t ↦ ‖Φ (σ₁ + ↑(sgn * t) * I)‖) (Ioc 3 T) := by
      have hc' : ContinuousOn (λ t : ℝ ↦ ‖Φ (σ₁ + ↑(sgn * t) * I)‖) (Icc 3 T) := by
        rcases eq_or_eq_neg_of_abs_eq ų with rfl | rfl
        · simpa using (hcont_σ₁.mono (Icc_subset_Icc (by linarith) 𝕁)).norm
        · simpa using (hcont_σ₁.comp continuous_neg.continuousOn λ t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).norm
      exact hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (λ t ↦ (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * t ^ (-3 / 2 : ℝ)) (Ioi 3) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
    have Ż : ∫ t in Ioi (3 : ℝ), t ^ (-3 / 2 : ℝ) ≤ 2 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num), show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, 𝔶 (by norm_num),
        ← 𝔔, show -(Ὤ 3)⁻¹ / -(1 / 2) = 2 / Ὤ 3 by field_simp, 𝔮 (by positivity)]
      linarith [show (1 : ℝ) ≤ Ὤ 3 by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num]
    calc ∫ t in Ioc 3 T, ‖Φ (σ₁ + ↑(sgn * t) * I)‖
        ≤ ∫ t in Ioc 3 T, (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * t ^ (-3 / 2 : ℝ) := by
          rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine integral_mono_ae (Ÿ.mono_set Ioo_subset_Ioc_self) (hi2.mono_set Ioo_subset_Ioi_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ŵ : |sgn * t| = t := by rw [𝔪, ų, Ř, 𝓴 (by linarith [ht.1])]
          rw [hΦn, hxσ₁]
          have ύ : σ₁ ∈ Ici (1 - F / ŏ |sgn * t|) := by
            rw [mem_Ici, ŵ]; exact sub_le_sub_left (𝓿 ļ.1.le (𝓰 (by linarith [ht.1])) (𝓱 (by linarith [ht.1]) ht.2.le)) 1
          have hζb : ‖Œ Ŏ (σ₁ + ↑(sgn * t) * I) / Ŏ (σ₁ + ↑(sgn * t) * I)‖ ≤ Cζ * ŏ t ^ 2 := by
            simpa [ŵ] using hζ_unif σ₁ (sgn * t) (by linarith [ht.1]) ύ
          have ſ : ŏ t ^ 2 ≤ 16 * t ^ (1 / 2 : ℝ) := by
            have 𝒶 := log_le_rpow_div (by linarith [ht.1] : 0 ≤ t) (by norm_num : (0 : ℝ) < 1 / 4)
            have Η : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by rw [← rpow_natCast, ← rpow_mul (by linarith [ht.1])]; norm_num
            calc ŏ t ^ 2 ≤ (4 * t ^ (1 / 4 : ℝ)) ^ 2 := 𝕀 (𝓷 (by linarith [ht.1])) (by linarith) 2
              _ = 16 * t ^ (1 / 2 : ℝ) := by rw [mul_pow, Η]; ring
          have 𝒜 : 0 ≤ t := by linarith [ht.1]
          have Β : t ^ (1 / 2 : ℝ) * (t ^ 2)⁻¹ = t ^ (-3 / 2 : ℝ) := by
            rw [← 𝔣, ← 𝔶 𝒜, ← 𝔤 (by linarith [ht.1])]; norm_num
          calc _ ≤ (Cζ * (16 * t ^ (1 / 2 : ℝ))) * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x))) * (t ^ 2)⁻¹ :=
                ŕ (𝓬 (hζb.trans (𝓩 ſ 𝒱.le)) (by positivity))
                  (𝔭 (sq_pos_of_pos (by linarith [ht.1])) (by simpa [ŵ] using Ō σ₁ (sgn * t))) (by positivity) (by positivity)
            _ = (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * (t ^ (1 / 2 : ℝ) * (t ^ 2)⁻¹) := by ring
            _ = _ := by rw [Β]
      _ ≤ ∫ t in Ioi 3, (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * t ^ (-3 / 2 : ℝ) :=
          setIntegral_mono_set hi2 (by filter_upwards [ae_restrict_mem 𝔓] with t ht using 𝓺 (𝓺 (by positivity) (𝓺 (𝔁 x) (𝔜 _))) (𝓯 (by linarith [ht.out]) _)) (LE.le.eventuallyLE Ioc_subset_Ioi_self)
      _ = (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * ∫ t in Ioi 3, t ^ (-3 / 2 : ℝ) := integral_const_mul _ _
      _ ≤ (16 * Cζ * (x ^ 2 * Ex)) * 2 :=
          ŕ (𝓩 (𝓩 hexp_half (𝔁 _)) (by positivity))
            Ż (setIntegral_nonneg 𝔓 λ t ht ↦ 𝓯 (by linarith [ht.out]) _) (by positivity)
      _ = 32 * Cζ * x ^ 2 * Ex := by ring
  have 𝒦 : ‖i6‖ ≤ 32 * Cζ * x ^ 2 * Ex := by simpa [i6] using hver 1 (by norm_num)
  have 𝒩 : ‖i5‖ ≤ 32 * Cζ * x ^ 2 * Ex := by
    have hchg : i5 = ∫ t in (3 : ℝ)..T, Φ (σ₁ + ↑((-1 : ℝ) * t) * I) := by
      simpa [i5] using (intervalIntegral.integral_comp_neg (a := (3 : ℝ)) (b := T) (f := λ t ↦ Φ (σ₁ + t * I))).symm
    rw [hchg]; exact hver (-1) (by norm_num)
  have hmid_h : ∀ y0 : ℝ, y0 ∈ ({-3, 3} : Set ℝ) → ‖∫ σ in σ₂..σ₁, Φ (σ + (y0 : ℂ) * I)‖ ≤ B * x ^ 2 * Ex := λ y0 hy0 ↦ by
    refine (𝔄 (C := B * x ^ 2 * Ex) λ σ ż ↦ ?_).trans ?_
    · rw [uIoc_of_le hσ₂lt.le] at ż; rw [hΦn]
      have hζb : ‖Œ Ŏ (σ + (y0 : ℂ) * I) / Ŏ (σ + (y0 : ℂ) * I)‖ ≤ B := by
        have := ο (σ + (y0 : ℂ) * I) (𝓽 ⟨by simp; exact ⟨ż.1.le, ż.2.trans hσ₁lt.le⟩, by simpa using hy0⟩)
        rw [𝔢] at this; linarith [ŭ 𝒲 0]
      have hxle : x ^ (σ + 1) ≤ x ^ 2 * Ex :=
        ((𝔖 (by linarith) (by linarith [ż.2])).trans_eq hxσ₁).trans (𝓩 hexp_half (𝔁 _))
      have hp : 1 ≤ ‖(σ : ℂ) + (y0 : ℂ) * I‖ * ‖(σ : ℂ) + (y0 : ℂ) * I + 1‖ := by
        have 𝒿 : (1 : ℝ) ≤ |y0| ^ 2 := by rcases hy0 with rfl | rfl <;> norm_num
        exact 𝒿.trans (Ō σ y0)
      exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hp)).trans ((ŕ hζb hxle (𝓯 (by linarith) _) 𝒵.le).trans_eq (by ring))
    · rw [𝔵 (by linarith)]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  have 𝒥 : ‖i7‖ ≤ B * x ^ 2 * Ex := by simpa [i7] using hmid_h (-3) (𝓽 rfl)
  have 𝒢 : ‖i8‖ ≤ B * x ^ 2 * Ex := by simpa [i8] using hmid_h 3 (𝔯 rfl)
  have 𝒟 : ‖i9‖ ≤ 6 * B / σ₂ ^ 2 * x ^ 2 * Ex := by
    refine (𝔄 (C := B / σ₂ ^ 2 * x ^ 2 * Ex) λ t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le (by norm_num)] at ht; rw [hΦn]
      have hζb : ‖Œ Ŏ (σ₂ + t * I) / Ŏ (σ₂ + t * I)‖ ≤ B := by
        have := ο (σ₂ + t * I) (𝔯 ⟨by simp, by simp; exact ⟨ht.1.le, ht.2⟩⟩)
        rw [𝔢] at this; linarith [ŭ 𝒲 0]
      have hxle : x ^ (σ₂ + 1) ≤ x ^ 2 * Ex := by
        rw [show σ₂ + 1 = 2 + (σ₂ - 1) by ring, 𝔤 (by linarith), 𝔣]
        exact 𝓩 hσ₂p (𝔁 _)
      have hp : σ₂ ^ 2 ≤ ‖(σ₂ : ℂ) + t * I‖ * ‖(σ₂ : ℂ) + t * I + 1‖ :=
        Ŝ (by linarith [𝔁 t]) (Ń hσ₂_pos.le (by rw [𝓴 hσ₂_pos]) (by rw [𝓴 (by linarith)]; linarith) (t := t))
      calc _ ≤ B * (x ^ 2 * Ex) * (σ₂ ^ 2)⁻¹ := ŕ (ŕ hζb hxle (𝓯 (by linarith) _) 𝒵.le) (𝔭 (sq_pos_of_pos hσ₂_pos) hp) (by positivity) (by positivity)
        _ = B / σ₂ ^ 2 * x ^ 2 * Ex := by ring
    · rw [show |(3 : ℝ) - -3| = 6 by norm_num]; exact le_of_eq (by ring)
  rw [← 𝓻, ← 𝓭, hdiff_eq, ś, ← 𝔔]
  refine (mul_le_of_le_one_left (ŧ _) hnorm_c).trans ?_
  have 𝒾 : ∀ z : ℂ, ‖I * z‖ = ‖z‖ := λ z ↦ by rw [ś, norm_I, Ř]
  have 𝒳 : ‖I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6 - i7 + i8 + I * i9‖ ≤
      ‖i1‖ + ‖i2‖ + ‖i3‖ + ‖i4‖ + ‖i5‖ + ‖i6‖ + ‖i7‖ + ‖i8‖ + ‖i9‖ := by
    have := 𝔬 (I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6 - i7 + i8) (I * i9)
    have := 𝔬 (I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6 - i7) i8
    have := norm_sub_le (I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6) i7
    have := 𝔬 (I * i1 + I * i2 - i3 + i4 + I * i5) (I * i6)
    have := 𝔬 (I * i1 + I * i2 - i3 + i4) (I * i5)
    have := 𝔬 (I * i1 + I * i2 - i3) i4
    have := norm_sub_le (I * i1 + I * i2) i3
    have := 𝔬 (I * i1) (I * i2)
    simp only [𝒾] at *; linarith
  have 𝒴 : C_tot * x ^ 2 * Ex =
      K * Ὡ 1 * x ^ 2 * Ex + K * Ὡ 1 * x ^ 2 * Ex +
      2 * Cζ * Ὡ 1 * x ^ 2 * Ex + 2 * Cζ * Ὡ 1 * x ^ 2 * Ex +
      32 * Cζ * x ^ 2 * Ex + 32 * Cζ * x ^ 2 * Ex +
      B * x ^ 2 * Ex + B * x ^ 2 * Ex + 6 * B / σ₂ ^ 2 * x ^ 2 * Ex := by simp [C_tot]; ring
  linarith

theorem OMA_IWANIEC_H1.sol :
    ∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
      (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))) := by
  obtain ⟨Ι, ϊ, C, ϋ, Ŷ⟩ := ō
  obtain ⟨Ρ, Ζ⟩ := eventually_atTop.mp Ŷ
  let c := Ι / 4
  have Ο : 0 < c := by positivity
  refine ⟨c, Ο, Asymptotics.isBigO_iff.mpr ⟨1 / 2 + 8 * C, ?_⟩⟩
  have Η : ∀ᶠ x : ℝ in atTop, Ὡ (-c * Ὤ (ŏ x)) ≤ 1 / 2 := by
    have ο : ὸ (λ x ↦ Ὡ (-c * Ὤ (ŏ x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (by simpa [neg_mul] using tendsto_neg_atBot_iff.mpr ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop Ο))
    exact ((tendsto_order.mp ο).2 (1 / 2) (by norm_num)).mono λ _ h ↦ h.le
  filter_upwards [eventually_ge_atTop (max (2 * Ρ) 16), Η] with x Ν ŷ
  have Μ : 16 ≤ x := (Ů _ _).trans Ν
  have Κ : 2 * Ρ ≤ x := (ŭ _ _).trans Ν
  let h := x * Ὡ (-c * Ὤ (ŏ x))
  have Ŵ : 0 < h := mul_pos (by linarith) (Real.exp_pos _)
  have Ε : h ≤ x / 2 := by have := 𝓩 ŷ (by linarith : 0 ≤ x); linarith
  have Ų : Ὤ (ŏ x) / 2 ≤ Ὤ (ŏ (x - h)) := by
    have Α : ŏ 2 ≤ ŏ x / 2 := by
      have : ŏ 4 ≤ ŏ x := 𝓱 (by norm_num) (by linarith)
      dsimp only [ŏ] at this; rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at this; linarith
    have ſ : ŏ x / 2 ≤ ŏ (x - h) := by
      have := 𝓱 (by linarith : 0 < x / 2) (by linarith : x / 2 ≤ x - h)
      rw [Real.log_div (by linarith) (by norm_num)] at this; linarith
    rw [Real.le_sqrt (by positivity) (𝓷 (by linarith)), div_pow, Real.sq_sqrt (𝓷 (by linarith))]
    linarith [𝓷 (by linarith : (1 : ℝ) ≤ x)]
  have Ž : x ^ 2 * Real.exp (-2 * c * Real.sqrt (ŏ x)) = h ^ 2 := by
    simp only [h]; rw [show -2 * c * Real.sqrt (ŏ x) = (-c * Real.sqrt (ŏ x)) + (-c * Real.sqrt (ŏ x)) by ring, Real.exp_add]; ring
  have ų : ∀ y : ℝ, x - h ≤ y → y ≤ x + h → |Ŋ y - y ^ 2 / 2| ≤ 4 * C * h ^ 2 := λ y Ÿ ς ↦ by
    have Ź : Ὡ (-Ι * (ŏ y) ^ ((1 : ℝ) / 2)) ≤ Ὡ (-2 * c * Ὤ (ŏ x)) := by
      rw [← 𝔔]; apply Real.exp_le_exp.mpr
      have := Ų.trans (Real.sqrt_le_sqrt (𝓱 (by linarith) Ÿ))
      simp [c]; nlinarith
    have ź : y ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    calc |Ŋ y - y ^ 2 / 2| ≤ C * y ^ 2 * Ὡ (-Ι * (ŏ y) ^ ((1 : ℝ) / 2)) := Ζ y (by linarith)
      _ ≤ C * (4 * x ^ 2) * Ὡ (-2 * c * Ὤ (ŏ x)) :=
          ŕ (𝓩 ź ϋ.le) Ź (𝔜 _) (by positivity)
      _ = 4 * C * h ^ 2 := by linear_combination 4 * C * Ž
  have ű : ∀ y : ℝ, Chebyshev.psi y = ∑ n ∈ Finset.range (⌊y⌋₊ + 1), Ὣ n := λ y ↦ by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]
  have Ż : h * Chebyshev.psi x ≤ Ŋ (x + h) - Ŋ x := by
    have ŵ : ⌊x⌋₊ + 1 ≤ ⌊x + h⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1
    rw [Ŋ, Ŋ, ← 𝕏 _ ŵ, ű, 𝔱]
    have Η : ∑ n ∈ Ὧ (⌊x⌋₊ + 1), Ὣ n * (x + h - n) - ∑ n ∈ Ὧ (⌊x⌋₊ + 1), Ὣ n * (x - n) =
        ∑ n ∈ Ὧ (⌊x⌋₊ + 1), h * Ὣ n := by rw [← Finset.sum_sub_distrib]; exact 𝔥 rfl λ n _ ↦ by ring
    have ό : 0 ≤ ∑ n ∈ Finset.Ico (⌊x⌋₊ + 1) (⌊x + h⌋₊ + 1), Ὣ n * (x + h - n) :=
      𝔾 λ n ž ↦ 𝓺 𝓫 (sub_nonneg.mpr
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ž).2)).trans (Nat.floor_le (by linarith))))
    linarith
  have Β : Ŋ x - Ŋ (x - h) ≤ h * Chebyshev.psi x := by
    have ŵ : ⌊x - h⌋₊ + 1 ≤ ⌊x⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1
    rw [Ŋ, Ŋ, ← 𝕏 _ ŵ, ű, ← 𝕏 _ ŵ, mul_add, 𝔱, 𝔱]
    have Η : ∑ n ∈ Ὧ (⌊x - h⌋₊ + 1), Ὣ n * (x - n) - ∑ n ∈ Ὧ (⌊x - h⌋₊ + 1), Ὣ n * (x - h - n) =
        ∑ n ∈ Ὧ (⌊x - h⌋₊ + 1), h * Ὣ n := by rw [← Finset.sum_sub_distrib]; exact 𝔥 rfl λ n _ ↦ by ring
    have ό : ∑ n ∈ Finset.Ico (⌊x - h⌋₊ + 1) (⌊x⌋₊ + 1), Ὣ n * (x - n) ≤ ∑ n ∈ Finset.Ico (⌊x - h⌋₊ + 1) (⌊x⌋₊ + 1), h * Ὣ n :=
      Finset.sum_le_sum λ n ž ↦ by
        have υ : x - h < n := (Nat.lt_floor_add_one (x - h)).trans_le (by exact_mod_cast (Finset.mem_Ico.mp ž).1)
        rw [Ť h]; exact 𝓩 (by linarith) 𝓫
    linarith
  have Χ := Ţ.mp (ų x (by linarith) (by linarith))
  have Υ := Ţ.mp (ų (x + h) (by linarith) 𝕁)
  have Τ := Ţ.mp (ų (x - h) 𝕁 (by linarith))
  have ż : h * (ὶ x - x) ≤ h * ((1 / 2 + 8 * C) * h) := by nlinarith
  have Ÿ : -(h * ((1 / 2 + 8 * C) * h)) ≤ h * (ὶ x - x) := by nlinarith
  rw [𝔟, id_eq, 𝓻, 𝔠 (𝓺 (by linarith) (𝔜 _)), ← 𝔔]
  exact Ţ.mpr ⟨(mul_le_mul_iff_right₀ Ŵ).mp (by linarith), (mul_le_mul_iff_right₀ Ŵ).mp ż⟩
end


end

theorem Erdos687_erdos_687_variants_iwaniec_R1_H1_case1Proof : OMA.R_Erdos687_erdos_687_variants_iwaniec_R1_H1_R1.H1 :=
  OMA_IWANIEC_H1.sol


namespace Q
noncomputable section
section
open Finset hiding uIcc_of_le uIcc Icc Ico Ioc
open Real Set Filter Topology MeasureTheory intervalIntegral Asymptotics
lemma À{P:Prop}(h:P:=by grind):P:=h
lemma Á{P:Prop}(h:P:=by linarith):P:=h
lemma Â{P:Prop}(h:P:=by nlinarith):P:=h
lemma Ã{P:Prop}(h:P:=by positivity):P:=h
lemma Ä{P:Prop}(h:P:=by ring):P:=h
lemma Å{P:Prop}(h:P:=by field_simp;try ring):P:=h
lemma Æ{P:Prop}(h:P:=by omega):P:=h
lemma Ç{P:Prop}(h:P:=by norm_num):P:=h
lemma È{P:Prop}(h:P:=by simp):P:=h
lemma É{P:Prop}(h:P:=by push_cast;ring):P:=h
lemma Ê{P:Prop}(h:P:=by fun_prop):P:=h
lemma Ë{P:Prop}(h:P:=by gcongr):P:=h
lemma Ì{P:Prop}(h:P:=by decide):P:=h
lemma Í{P:Prop}(h:P:=by simp;grind):P:=h
lemma Î{P:Prop}(h:P:=by simp;ring):P:=h
lemma Ï{P:Prop}(h:P:=by push_cast;linarith):P:=h
lemma Ð{A B:Prop}(h:A)(p:A→B:=by intro a;exact_mod_cast a):B:=p h
lemma Ñ{A B:Prop}(h:A)(p:A→B:=by intro _;linarith):B:=p h
lemma Ò{A B C:Prop}(a:A)(b:B)(p:A→B→C:=by intro _ _;linarith):C:=p a b
lemma Ó{A B:Prop}(h:A)(p:A→B:=by intro _;nlinarith):B:=p h
lemma Õ{A B:Prop}(h:A)(p:A→B:=by intro _;push_cast;linarith):B:=p h
abbrev Ø:=@mul_le_mul_of_nonneg_left
abbrev Ú:=@mul_le_mul_of_nonneg_right
abbrev Û:=@le_trans
abbrev ß:=@div_le_div_of_nonneg_right
abbrev ä:=@continuous_sub_right
abbrev å:=@le_of_le_of_eq
abbrev æ:=@ContinuousOn.intervalIntegrable
abbrev è:=@continuous_const
abbrev é:=@log_le_sub_one_of_pos
abbrev ê:=@integral_congr
abbrev ë:=@mem_filter
abbrev ì:=@log_le_log
abbrev í:=@eventually_ge_atTop
abbrev î:=@continuousOn_const
abbrev ï:=@max_eq_left
abbrev ð:=@le_max_right
abbrev ò:=@Nat.primeFactors
abbrev ö:=@le_of_eq_of_le
abbrev ø:=@le_rfl
abbrev ü:=@div_le_iff₀
abbrev þ:=@mul_nonneg
abbrev ÿ:=@le_div_iff₀
abbrev Ā:=@uIcc_of_le
abbrev Ă:=@HasDerivAt.congr_deriv
abbrev ă:=@integral_mono_on
abbrev ą:=@hasDerivAt_id'
abbrev Ć:=@integral_eq_sub_of_hasDerivAt
abbrev ć:=@Continuous.continuousOn
abbrev ĉ:=@intervalIntegral.integral_const_mul
abbrev Ċ:=@Nat.prod_primeFactors_of_squarefree
abbrev Č:=@log_pos
abbrev Ď:=@exp_pos
abbrev ď:=@sum_congr
abbrev đ:=@sum_le_sum_of_subset_of_nonneg
abbrev Ē:=@div_nonneg
abbrev ē:=@le_max_left
abbrev Ĕ:=@continuousOn_id
abbrev Ė:=@log_nonneg
abbrev ę:=@max_eq_right
abbrev ě:=@le_total
abbrev Ĝ:=@Nat.cast_nonneg
abbrev Ģ:=@Nat.factorial
abbrev ģ:=@exp_le_exp
abbrev Ħ:=@exp_add
abbrev Ī:=@tendsto_log_atTop
abbrev ī:=@HasDerivAt.congr_of_eventuallyEq
abbrev Ĭ:=@sum_le_sum
abbrev İ:=@rpow_pos_of_pos
abbrev ķ:=@mul_le_mul
abbrev ĸ:=@div_eq_mul_inv
abbrev Ĺ:=@continuous_id
abbrev ĺ:=@Nat.cast_nonneg
abbrev ļ:=@Finset.powerset
abbrev Ľ:=@pow_le_pow_left₀
abbrev Ł:=@continuousAt_const
abbrev Ŋ:=@div_le_div_iff₀
abbrev Ŏ:=@div_mul_eq_mul_div
abbrev ŏ:=@summable_geometric_of_lt_one
abbrev œ:=@add_one_le_exp
abbrev ŕ:=@measurableSet_Ioi
abbrev ŗ:=@add_le_add
abbrev ř:=@integral_add_adjacent_intervals
abbrev ś:=@log_mul
abbrev Ŝ:=@eventually_atTop
abbrev ş:=@Continuous.continuousAt
abbrev Š:=@sum_filter
abbrev š:=@norm_of_nonneg
abbrev Ţ:=@one_div_le_one_div_of_le
abbrev ţ:=@sub_pos
abbrev Ť:=@log_div
abbrev ť:=@exp_log
abbrev Ŧ:=@Nat.not_even_iff_odd
abbrev Ũ:=@sum_filter_add_sum_filter_not
abbrev ũ:=@rpow_def_of_pos
abbrev Ů:=@mul_lt_mul_of_pos_right
abbrev ű:=@Nat.mem_primesBelow
abbrev ŵ:=@mul_lt_mul_of_pos_left
abbrev Ŷ:=@lt_of_lt_of_le
abbrev Ź:=@continuousOn_of_forall_continuousAt
abbrev Α:=@sub_nonneg
abbrev Δ:=@nonneg_of_mul_nonneg_left
abbrev Ε:=@div_le_div_of_nonneg_left
abbrev Ζ:=@mul_assoc
abbrev Η:=@exp_one_lt_d9
abbrev ζ:=@eventually_gt_atTop
abbrev η:=@Finset.mem_sdiff
abbrev ι:=@abs_nonneg
abbrev ς:=@integral_lt_integral_of_continuousOn_of_le_of_exists_lt
abbrev χ:=@mul_nonpos_of_nonneg_of_nonpos
abbrev ύ:=@abs_le
abbrev ώ:=@continuousAt_id
abbrev ϙ:=@Nat.Prime
abbrev ϝ:=@tendsto_of_tendsto_of_tendsto_of_le_of_le
abbrev Ϟ:=@min_eq_left
abbrev ϟ:=@Nat.le_ceil
abbrev Ϣ:=@rpow_le_rpow_of_exponent_le
abbrev ϣ:=@two_pos
abbrev Ϥ:=@one_pos
abbrev ϥ:=@div_pos
abbrev Ϩ:=@mul_comm
abbrev ϩ:=@integral_of_le
abbrev ϲ:=@log_two_lt_d9
abbrev ϳ:=@log_two_gt_d9
abbrev ϴ:=@div_le_one
abbrev Ϲ:=@pow_ne_zero
abbrev Ϻ:=@intervalIntegrable_const
abbrev ἁ:=@tendsto_const_nhds
abbrev ἂ:=@Bool.false_eq_true
abbrev Ἁ:=@min_le_right
abbrev Ἂ:=@Ioi_mem_nhds
abbrev ἒ:=@mul_div_assoc'
abbrev ἓ:=@hasDerivAt_log
abbrev ἔ:=@le_log_iff_exp_le
abbrev ἕ:=@sq_nonneg
abbrev Ἐ:=@sum_nonneg
abbrev Ἑ:=@le_or_gt
abbrev ἤ:=@intervalIntegral.integral_const
abbrev ἥ:=@inv_lt_one_of_one_lt₀
abbrev ἦ:=@continuousOn_log
abbrev ἧ:=@log_pow
abbrev Ἠ:=@div_le_self
abbrev Ἦ:=@Nat.lt_floor_add_one
abbrev ἴ:=@intervalIntegral.integral_neg
abbrev ἵ:=@sum_neg_distrib
abbrev ἶ:=@div_mul_cancel₀
abbrev ἷ:=@Nat.lt_succ_iff
abbrev Ἰ:=@Nat.even_or_odd
abbrev Ἴ:=@rpow_natCast
abbrev Ἵ:=@Nat.cast_one
abbrev Ἶ:=@neg_mul
abbrev ὇:=@sub_eq_add_neg
abbrev ὎:=@antitoneOn_of_deriv_nonpos
abbrev ὏:=@two_ne_zero
abbrev ὐ:=@sum_eq_zero
abbrev ὑ:=@div_lt_iff₀
abbrev ὓ:=@sub_zero
abbrev ὔ:=@Nat.floor_natCast
abbrev ὕ:=@mul_self_sqrt
abbrev ὖ:=@filter_subset
abbrev ὗ:=@mul_pos
abbrev Ὡ:=@Nat.ceil_natCast
abbrev Ὢ:=@max_le_max
abbrev Ὧ:=@rpow_le_rpow
abbrev ὰ:=@min_eq_right
abbrev ὴ:=@mul_le_of_le_one_right
abbrev ή:=@le_mul_of_one_le_right
abbrev ὶ:=@sum_sub_distrib
abbrev ί:=@sum_add_distrib
abbrev ὸ:=@div_div_cancel₀
abbrev ό:=@le_trans
abbrev ᾃ:=@setIntegral_congr_fun
abbrev ᾄ:=@inv_le_one_of_one_le₀
abbrev ᾅ:=@card_insert_of_notMem
abbrev ᾆ:=@Nat.primeFactors_prod
abbrev ᾇ:=@zero_le_one
abbrev ᾈ:=@mul_ne_zero
abbrev ᾉ:=@le_antisymm
abbrev ᾊ:=@Nat.cast_lt
abbrev ᾋ:=@inv_anti₀
abbrev ᾔ:=@sum_range_succ
abbrev ᾕ:=@Bool.not_false
abbrev ᾘ:=@tendsto_pow_mul_exp_neg_atTop_nhds_zero
abbrev ᾙ:=@integral_tsum_of_summable_integral_norm
abbrev ᾚ:=@Nat.primeFactors_one
abbrev ᾛ:=@Nat.mem_primeFactors
abbrev ᾜ:=@antitoneOn_of_hasDerivWithinAt_nonpos
abbrev ᾝ:=@mul_div_assoc
abbrev ᾞ:=@abs_of_nonneg
abbrev ᾟ:=@Bool.not_true
abbrev ᾠ:=@mem_ofPred_eq
abbrev ᾡ:=@tsum_congr
abbrev ᾢ:=@neg_nonpos
abbrev ᾣ:=@abs_of_pos
abbrev ᾤ:=@sum_div
abbrev ᾥ:=@one_mul
abbrev ᾬ:=@zero_div
abbrev ᾭ:=@not_lt
abbrev ᾮ:=@max_le
abbrev ᾯ:=@le_of_lt
abbrev ᾰ:=@ite_true
abbrev ᾱ:=@add_zero
abbrev ᾲ:=@tendsto_rpow_atTop
abbrev ᾳ:=@eventually_le_nhds
abbrev Ᾱ:=@interior_Ici
abbrev Ὰ:=@interior_Icc
abbrev Ά:=@filter_congr
abbrev ᾼ:=@Nat.floor_le
abbrev ᾿:=@Finset.Ico_add_one_add_one_eq_Ioc
abbrev ῀:=@pow_le_pow_right₀
abbrev ῅:=@intervalIntegral.integral_nonneg
abbrev ῆ:=@Nat.le_floor_iff
abbrev ῇ:=@sqrt_nonneg
end

section
open Real Finset
def Ý (z : ℝ) : Finset ℕ := Nat.primesBelow ⌈z⌉₊
def Ę (s : ℝ) : ℝ := 3 * log (3 / (s - 1)) + s - 4
def Ą (i : ℕ) : ℝ := if Even i then 2 else 3
def ĵ (h : ℝ → ℝ) (t : ℝ) : ℝ := h (t - 1) / max (t - 1) 1
def g : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, s => Ę (max 2 (min s 4))
  | n + 3, s => ∫ t in max s (Ą (n + 3))..((n : ℝ) + 5), ĵ (g (n + 2)) t
def Ĥ (s : ℝ) : ℝ := ∑' n : ℕ, g (2 * n + 2) s
def Ķ (s : ℝ) : ℝ := ∑' n : ℕ, g (2 * n + 3) s
def ὘ (k y₀ y : ℝ → ℝ) (s : ℝ) : ℝ :=
  y₀ (min s 3) + ∫ x in (3 : ℝ)..max s 3, k x * y (x - 1)
def Ὀ (k y₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => y₀
  | n + 1 => ὘ k y₀ (Ὀ k y₀ n)
def Ἃ (k y₀ : ℝ → ℝ) (s : ℝ) : ℝ := Ὀ k y₀ ⌈s⌉₊ s
def ϕ (x : ℝ) : ℝ := max x 3 / (max x 3 - 1) ^ 2
def Ϗ (s : ℝ) : ℝ := 1 / (max s 2 - 1) - log (max s 2 - 1)
def ñ : ℝ → ℝ := Ἃ (fun x => -ϕ x) (fun s => 2 + Ϗ s)
end
section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
def R (z : ℝ) : ℝ := ∏ p ∈ Ý z, (1 - (p : ℝ)⁻¹)
lemma ó {z : ℝ} {p : ℕ} : p ∈ Ý z ↔ p.Prime ∧ (p : ℝ) < z := by
  simp [Ý, ű, Nat.lt_ceil, and_comm]
lemma ᾽ (z : ℝ) : 0 ≤ R z :=
  prod_nonneg fun p hp ↦ Α.2 <| ᾄ <| by exact_mod_cast (ó.1 hp).1.one_lt.le
lemma ῰c (z : ℝ) : 0 < R z :=
  prod_pos fun p hp ↦ ţ.2 <| ἥ <| by exact_mod_cast (ó.1 hp).1.one_lt
variable {z : ℝ} {p d : ℕ}
lemma Ü (a : p ∈ Ý z) : p.Prime := (ó.1 a).1
lemma ė (a : p ∈ Ý z) : (p : ℝ) < z := (ó.1 a).2
lemma Ś (a : p ∈ Ý z) : Ý p ⊆ Ý z := fun _ hq ↦
  ó.2 ⟨(ó.1 hq).1, (ó.1 hq).2.trans (ė a)⟩
lemma υ : p ∉ Ý p := by simp [ó]
lemma Ἒ (a : p ∈ Ý z) : (Ý z).filter (· < p) = Ý p := by
  ext q; simp only [ë, ó, ᾊ]
  exact ⟨fun ⟨⟨h, _⟩, hq⟩ ↦ ⟨h, hq⟩, fun ⟨h, hq⟩ ↦ ⟨⟨h, (ᾊ.2 hq).trans (ė a)⟩, hq⟩⟩
lemma Ϡ {P : ℝ → Prop} (h : ∀ z, (∀ p ∈ Ý z, P p) → P z) (z : ℝ) : P z := by
  suffices ∀ n : ℕ, ∀ z : ℝ, ⌈z⌉₊ = n → P z from this _ z rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih => rintro z rfl; exact h z fun p hp ↦ ih p (by simpa using Nat.lt_of_mem_primesBelow hp) p È
lemma ῰h (z : ℝ) : R z = 1 - ∑ p ∈ Ý z, R p / p := by
  rw [R, prod_one_sub_ordered]; congr 1
  exact ď rfl fun p hp ↦ by rw [Ἒ hp, R, div_eq_inv_mul]
def Þ (lower : Bool) (y z : ℝ) : Finset ℕ :=
  (Ý z).filter fun p ↦ lower = true ∨ (p : ℝ) ^ 3 < y
def ç (lower : Bool) (y z : ℝ) : Finset ℕ :=
  insert 1 ((Þ lower y z).attach.biUnion fun p ↦ (ç (!lower) (y / p.1) p.1).image (p.1 * ·))
termination_by ⌈z⌉₊
decreasing_by rw [Ὡ]; exact Nat.lt_of_mem_primesBelow (ë.1 p.2).1
variable {lower : Bool} {y : ℝ}
lemma Ĳ : p ∈ Þ lower y z ↔ p ∈ Ý z ∧ (lower = true ∨ (p : ℝ) ^ 3 < y) := ë
@[simp] lemma Ų : Þ true y z = Ý z := by simp [Þ]
lemma à : Þ lower y z ⊆ Ý z := ὖ _ _
lemma Ἡ : d ∈ ç lower y z ↔
    d = 1 ∨ ∃ p ∈ Þ lower y z, ∃ e ∈ ç (!lower) (y / p) p, d = p * e := by
  rw [ç]; simp [eq_comm (a := d)]
lemma ῰d (j : d ∈ ç lower y z) : Squarefree d ∧ d.primeFactors ⊆ Ý z := by
  induction z using Ϡ generalizing lower y d with
  | h z ih =>
    rcases Ἡ.1 j with rfl | ⟨p, hp, e, he, rfl⟩
    · simp
    let b := à hp; let a := Ü b
    obtain ⟨c, f⟩ := ih p b he
    let g := fun h ↦ υ (f (ᾛ.2 ⟨a, h, c.ne_zero⟩))
    refine ⟨Nat.squarefree_mul_iff.2 ⟨(Nat.Prime.coprime_iff_not_dvd a).2 g, a.squarefree, c⟩, ?_⟩
    rw [Nat.primeFactors_mul a.ne_zero c.ne_zero, a.primeFactors]
    exact union_subset (singleton_subset_iff.2 b) (Û f (Ś b))
lemma ċ (a : d ∈ ç lower y z) : Squarefree d := (῰d a).1
lemma õ (a : d ∈ ç lower y z) : d.primeFactors ⊆ Ý z := (῰d a).2
lemma Ř (a : d ∈ ç lower y z) : 0 < d := Nat.pos_of_ne_zero (῰d a).1.ne_zero
lemma Ϫ (b : p.Prime) (a : d ∈ ç lower y p) : p.Coprime d :=
  (Nat.Prime.coprime_iff_not_dvd b).2 fun h ↦ lt_irrefl (p : ℝ) <|
    ė <| õ a <| ᾛ.2 ⟨b, h, (Ř a).ne'⟩
lemma ϐ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : Bool) (y z : ℝ) :
    ∑ d ∈ ç a y z, f d = f 1 + ∑ p ∈ Þ a y z, ∑ d ∈ ç (!a) (y / p) p, f (p * d) := by
  let g : 1 ∉ (Þ a y z).biUnion fun p ↦ (ç (!a) (y / p) p).image (p * ·) := by
    simp only [mem_biUnion, mem_image, not_exists, not_and]
    exact fun p hp _ _ h ↦ (Ü (à hp)).one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h)
  let b : (Þ a y z : Set ℕ).PairwiseDisjoint fun p ↦ (ç (!a) (y / p) p).image (p * ·) := fun p hp q hq hpq ↦ by
    rw [Function.onFun, disjoint_left]; simp only [mem_image, not_exists, not_and]; rintro _ ⟨d, hd, rfl⟩ e he hde
    let c : ∀ {p q d e : ℕ}, (ϙ p) → (ϙ q) → p ≠ q → e ∈ ç (!a) (y / q) q → q * e = p * d → (p : ℝ) < q := fun {p q d e} hp hq hpq he h ↦
      ((Nat.Prime.dvd_mul hp).1 (h ▸ dvd_mul_right p d)).elim (fun h' ↦ absurd ((Nat.prime_dvd_prime_iff_eq hp hq).1 h') hpq) fun h' ↦
        ė <| õ he <| ᾛ.2 ⟨hp, h', (Ř he).ne'⟩
    exact lt_asymm (c (Ü (à hp)) (Ü (à hq)) hpq he hde)
      (c (Ü (à hq)) (Ü (à hp)) hpq.symm hd hde.symm)
  rw [show ç a y z = insert 1 ((Þ a y z).biUnion fun p ↦ (ç (!a) (y / p) p).image (p * ·)) by rw [ç]; ext; simp,
    sum_insert g, sum_biUnion b]
  exact congrArg _ <| ď rfl fun p hp ↦ sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left (Ü (à hp)).pos h
lemma ĩ (a : p.Prime) (b : d ∈ ç lower y p) :
    #(p * d).primeFactors = #d.primeFactors + 1 := by
  rw [Nat.primeFactors_mul a.ne_zero (Ř b).ne', a.primeFactors, singleton_union, ᾅ]
  exact fun h ↦ ((Nat.Prime.coprime_iff_not_dvd a).1 (Ϫ a b)) (Nat.dvd_of_mem_primeFactors h)
lemma ἠ (a : Bool) (y z : ℝ) :
    #((ç a y z).filter fun d ↦ #d.primeFactors ≤ 0) = 1 := by
  rw [card_eq_one]; refine ⟨1, ?_⟩; ext d; simp
  exact ⟨fun ⟨hd, h⟩ ↦ h.resolve_left (Ř hd).ne', fun h ↦ ⟨h ▸ Ἡ.2 (Or.inl rfl), Or.inr h⟩⟩
lemma ϊ (n : ℕ) (a : Bool) (y z : ℝ) :
    #((ç a y z).filter fun d ↦ #d.primeFactors ≤ n + 1) =
      1 + ∑ p ∈ Þ a y z, #((ç (!a) (y / p) p).filter fun d ↦ #d.primeFactors ≤ n) := by
  simp only [card_filter]; rw [ϐ]; simp only [ᾚ, card_empty, zero_le, ᾰ]; congr 1
  exact ď rfl fun p hp ↦ ď rfl fun d hd ↦ by
    rw [ĩ (Ü (à hp)) hd]; simp
def Ğ (lower : Bool) (y z : ℝ) : ℝ := ∑ d ∈ ç lower y z, (μ d : ℝ) / d
def ū : Bool → ℕ → ℝ → ℝ → ℝ
  | _, 0, _, _ => 0
  | true, r + 1, y, z => ∑ p ∈ Ý z, ū false r (y / p) p / p
  | false, r + 1, y, z => ∑ p ∈ Þ false y z, ū true r (y / p) p / p +
      ∑ p ∈ (Ý z).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < y), R p / p
@[simp] lemma ῰e (a : Bool) (y z : ℝ) : ū a 0 y z = 0 := by cases a <;> rfl
lemma ŷ (r : ℕ) (y z : ℝ) : ū true (r + 1) y z = ∑ p ∈ Ý z, ū false r (y / p) p / p := rfl
lemma ů (r : ℕ) (y z : ℝ) :
    ū false (r + 1) y z = ∑ p ∈ Þ false y z, ū true r (y / p) p / p +
      ∑ p ∈ (Ý z).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < y), R p / p := rfl
lemma ῁ (a : Bool) (r : ℕ) (y z : ℝ) : 0 ≤ ū a r y z := by
  induction r generalizing a y z with
  | zero => simp
  | succ r ih =>
    cases a
    · exact add_nonneg (Ἐ fun _ _ ↦ Ē (ih _ _ _) (ĺ _)) (Ἐ fun _ _ ↦ Ē (᾽ _) (ĺ _))
    · exact Ἐ fun _ _ ↦ Ē (ih _ _ _) (ĺ _)
lemma ὤ {r : ℕ} (f : #(Ý z) < r) (y : ℝ) :
    ū true r y z = R z - Ğ true y z ∧ ū false r y z = Ğ false y z - R z := by
  let a : ∀ (l : Bool) (y z : ℝ), Ğ l y z = 1 - ∑ p ∈ Þ l y z, Ğ (!l) (y / p) p / p := fun l y z ↦ by
    rw [Ğ, ϐ, ὇, ← ἵ]; simp only [moebius_apply_one, Int.cast_one, Ἵ, div_one]; congr 1
    refine ď rfl fun p hp ↦ ?_; let c := Ü (à hp)
    rw [Ğ, ᾤ, ← ἵ]
    exact ď rfl fun d hd ↦ by rw [isMultiplicative_moebius.map_mul_of_coprime (Ϫ c hd), moebius_apply_prime c, neg_one_mul]; exact É
  induction r generalizing y z with
  | zero => simp at f
  | succ r ih =>
    let b := fun p (hp : p ∈ Ý z) y ↦ ih ((card_lt_card (ssubset_of_subset_of_ne (Ś hp) fun h ↦ υ (h ▸ hp))).trans_le (ἷ.1 f)) y
    refine ⟨?_, ?_⟩
    · rw [ŷ, a, ῰h z, Ų]; simp only [ᾟ, sub_sub_sub_cancel_left, ← ὶ]
      exact ď rfl fun p hp ↦ by rw [(b p hp _).2, sub_div]
    · have e : Þ false y z = (Ý z).filter fun p : ℕ ↦ (p : ℝ) ^ 3 < y := by simp [Þ]
      rw [ů, a, ῰h z, e, ← Ũ (Ý z) (fun p ↦ (p : ℝ) ^ 3 < y) (fun p ↦ R p / p)]
      simp only [ᾕ, ← e]
      rw [show ∑ p ∈ Þ false y z, ū true r (y / p) p / p = ∑ p ∈ Þ false y z, R p / p - ∑ p ∈ Þ false y z, Ğ true (y / p) p / p by
        rw [← ὶ]; exact ď rfl fun p hp ↦ by rw [(b p (à hp) _).1, sub_div]]; ring
lemma Ὣ {S : Finset ℕ} (l : ∀ q ∈ S, q.Prime) (a : #S = #(Ý z)) :
    ∃ e : ℕ → ℕ, Set.BijOn e (Ý z) S ∧ ∀ p ∈ Ý z, p ≤ e p := by
  classical
  set T := Ý z; let b := T.orderIsoOfFin rfl; let f := S.orderIsoOfFin a
  refine ⟨fun p ↦ if hp : p ∈ T then (f (b.symm ⟨p, hp⟩) : ℕ) else p,
    ⟨fun p hp ↦ by simp only [mem_coe] at hp ⊢; simp [hp],
     fun p hp q hq h ↦ by simp only [mem_coe] at hp hq; simp only [hp, hq, dite_true] at h; exact congrArg Subtype.val (b.symm.injective (f.injective (Subtype.ext h))),
     fun q hq ↦ by simp only [mem_coe] at hq; exact ⟨b (f.symm ⟨q, hq⟩), (b _).2, by simp⟩⟩, fun p hp ↦ ?_⟩
  simp only [hp, dite_true]; set i := b.symm ⟨p, hp⟩
  rw [show p = T.orderEmbOfFin rfl i by rw [← coe_orderIsoOfFin_apply]; simp [i, b], coe_orderIsoOfFin_apply]
  by_contra h; push Not at h
  have d : (Iic i).map (S.orderEmbOfFin a).toEmbedding ⊆ (Iio i).map (T.orderEmbOfFin rfl).toEmbedding := fun u hu ↦ by
    obtain ⟨j, m, rfl⟩ := mem_map.1 hu
    have c := lt_of_le_of_lt ((S.orderEmbOfFin a).monotone (mem_Iic.1 m)) h
    obtain ⟨k, g⟩ : S.orderEmbOfFin a j ∈ Set.range (T.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact ó.2 ⟨l _ (S.orderEmbOfFin_mem a j), (ᾊ.2 c).trans (ė (T.orderEmbOfFin_mem rfl i))⟩
    exact mem_map.2 ⟨k, mem_Iio.2 ((T.orderEmbOfFin rfl).lt_iff_lt.1 (g.symm ▸ c)), g⟩
  have := card_le_card d; simp at this
lemma ᾴ (y : ℝ) {S : Finset ℕ} (Ῐ : ∀ q ∈ S, q.Prime) (f : #S = #(Ý z)) (x : ℤ) (X : ℕ) :
    (X : ℝ) * (∏ q ∈ S, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z) - #(ç true y z) ≤
      #((range X).filter fun k : ℕ ↦ ∀ q ∈ S, ¬ (q : ℤ) ∣ x + k) := by
  obtain ⟨e, ῌ, Έ⟩ := Ὣ Ῐ f
  set T := Ý z
  set w : Finset ℕ → ℝ := fun A ↦ if ∏ p ∈ A, p ∈ ç true y z then (μ (∏ p ∈ A, p) : ℝ) else 0
  set n : Finset ℕ → ℕ := fun A ↦ ∏ p ∈ A, e p
  let N : ∀ p ∈ T, e p ∈ S := fun p hp ↦ ῌ.mapsTo hp
  let P : ∀ p ∈ T, (ϙ (e p)) := fun p hp ↦ Ῐ _ (N p hp)
  let b : ∀ G : ℕ → ℝ, ∑ d ∈ ç true y z, G d = ∑ A ∈ (ļ T), if ∏ p ∈ A, p ∈ ç true y z then G (∏ p ∈ A, p) else 0 := fun G ↦ by
    rw [← Š]
    exact sum_nbij' Nat.primeFactors (fun A ↦ ∏ p ∈ A, p)
      (fun d o ↦ ë.2 ⟨mem_powerset.2 (õ o), by rwa [Ċ (ċ o)]⟩)
      (fun _ hA ↦ (ë.1 hA).2) (fun d o ↦ Ċ (ċ o))
      (fun _ hA ↦ ᾆ fun p hp ↦ Ü (mem_powerset.1 (ë.1 hA).1 hp))
      fun d o ↦ by rw [Ċ (ċ o)]
  let ΐ : ∀ (y z : ℝ) (m : ℕ),
      (∑ d ∈ (ç true y z).filter (· ∣ m), μ d) ≤ (if ∀ p ∈ Ý z, ¬ p ∣ m then 1 else 0) ∧
      (if ∀ p ∈ Ý z, ¬ p ∣ m then 1 else 0) ≤ (∑ d ∈ (ç false y z).filter (· ∣ m), μ d) := fun y z m ↦ by
    set L : ℝ → ℤ := fun z ↦ if ∀ p ∈ Ý z, ¬ p ∣ m then 1 else 0
    let ῔ : ∀ z, L z = 1 - ∑ p ∈ (Ý z).filter (· ∣ m), L p := fun z ↦ by
      set F := (Ý z).filter (· ∣ m)
      rcases F.eq_empty_or_nonempty with Ὲ | Ὲ
      · rw [Ὲ, sum_empty, ὓ]; exact if_pos fun p hp D ↦ by have : p ∈ F := ë.2 ⟨hp, D⟩; simp [Ὲ] at this
      set ῕ := F.min' Ὲ; let s := F.min'_mem Ὲ
      let ῞ : ∑ p ∈ F, L p = ∑ p ∈ F, if p = ῕ then 1 else 0 := ď rfl fun p hp ↦ by
        simp [L]; congr 1; apply propext; refine ⟨fun h ↦ ᾉ (by by_contra hlt; exact h ῕ (ó.2 ⟨Ü (ë.1 s).1, by exact_mod_cast not_le.1 hlt⟩) (ë.1 s).2) (F.min'_le p hp), ?_⟩
        rintro rfl q j ῖ; exact absurd (F.min'_le q (ë.2 ⟨Ś (ë.1 hp).1 j, ῖ⟩)) (not_le.2 (Ð (ė j)))
      rw [῞, sum_ite_eq' F ῕, if_pos s]; exact if_neg fun h ↦ h ῕ (ë.1 s).1 (ë.1 s).2
    let ῍ : ∀ (l : Bool) (y z : ℝ), ∑ d ∈ (ç l y z).filter (· ∣ m), μ d =
        1 - ∑ p ∈ (Þ l y z).filter (· ∣ m), ∑ d ∈ (ç (!l) (y / p) p).filter (· ∣ m), μ d := fun l y z ↦ by
      rw [Š, ϐ, Š, ὇, ← ἵ]; simp only [one_dvd, ᾰ, moebius_apply_one]; congr 1
      refine ď rfl fun p hp ↦ ?_; let W := Ü (à hp)
      split_ifs with D
      · rw [Š, ← ἵ]
        refine ď rfl fun d o ↦ ?_
        rw [isMultiplicative_moebius.map_mul_of_coprime (Ϫ W o), moebius_apply_prime W, neg_one_mul]
        simp only [show (p * d ∣ m ↔ d ∣ m) from ⟨fun h ↦ (dvd_mul_left d p).trans h, fun h ↦ Nat.Coprime.mul_dvd_of_dvd_of_dvd (Ϫ W o) D h⟩]
        split_ifs <;> simp
      · exact ὐ fun d _ ↦ if_neg fun h ↦ D ((dvd_mul_right p d).trans h)
    change _ ≤ L z ∧ L z ≤ _
    induction z using Ϡ generalizing y with
    | h z ih =>
      exact ⟨by rw [῍, ῔, Ų]; exact sub_le_sub_left (Ĭ fun p hp ↦ (ih p (ë.1 hp).1 (y / p)).2) _,
        by rw [῍, ῔]; exact sub_le_sub_left (Û (Ĭ fun p hp ↦ (ih p (à (ë.1 hp).1) (y / p)).1)
          (đ (filter_subset_filter _ à) fun _ _ _ ↦ by dsimp [L]; split_ifs <;> omega)) _⟩
  let ῎ : ∀ {B : Finset ℕ}, B ⊆ T → (ļ B) = (ļ T).filter (· ⊆ B) := fun hB ↦ by
    ext A; simp only [mem_powerset, ë]; exact ⟨fun h ↦ ⟨Û h hB, h⟩, fun h ↦ h.2⟩
  let C : ∀ {B : Finset ℕ}, B ⊆ T → ∑ A ∈ (ļ B), w A ≤ if B = ∅ then 1 else 0 := fun {B} hB ↦ by
    let ῐ : ∀ p ∈ B, (ϙ p) := fun p hp ↦ Ü (hB hp)
    let Q : ∑ A ∈ (ļ B), w A = ((∑ d ∈ (ç true y z).filter (· ∣ ∏ p ∈ B, p), μ d : ℤ) : ℝ) := by
      rw [῎ hB, Š, Š, Int.cast_sum, b]
      refine ď rfl fun A hA ↦ ?_
      let ῑ : (∏ p ∈ A, p ∣ ∏ p ∈ B, p) ↔ A ⊆ B := ⟨fun h ↦ by
        have := Nat.primeFactors_mono h (prod_ne_zero_iff.2 fun p hp ↦ (ῐ p hp).ne_zero)
        rwa [ᾆ fun p hp ↦ Ü (mem_powerset.1 hA hp), ᾆ ῐ] at this, prod_dvd_prod_of_subset _ _ _⟩
      dsimp [w]; simp only [ῑ]; split_ifs <;> simp
    let ῒ : (∀ p ∈ Ý z, ¬ p ∣ ∏ q ∈ B, q) ↔ B = ∅ := ⟨fun h ↦ eq_empty_of_forall_notMem fun q j ↦ h q (hB j) (dvd_prod_of_mem _ j),
      fun h p hp Q ↦ by subst h; exact (Ü hp).one_lt.ne' (Nat.dvd_one.1 (by simpa using Q))⟩
    rw [Q]; let Ῑ := (ΐ y z (∏ p ∈ B, p)).1; simp [ῒ] at Ῑ; exact Ð (Ῑ)
  have hb : ∑ A ∈ (ļ T), w A * #((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) ≤ #((range X).filter fun k : ℕ ↦ ∀ q ∈ S, ¬ (q : ℤ) ∣ x + k) := by
    simp_rw [natCast_card_filter, mul_sum]; rw [sum_comm]; refine Ĭ fun k _ ↦ ?_
    set B := T.filter fun p ↦ (e p : ℤ) ∣ x + k
    let Q : ∀ A ∈ (ļ T), ((n A : ℤ) ∣ x + k ↔ A ⊆ B) := fun A hA ↦ by
      rw [mem_powerset] at hA
      refine ⟨fun h p hp ↦ ë.2 ⟨hA hp, (Int.natCast_dvd_natCast.2 (dvd_prod_of_mem _ hp)).trans h⟩, fun h ↦ ?_⟩
      simp [n, Nat.cast_prod]
      exact prod_dvd_of_coprime (fun p hp q j hpq ↦ Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (P p (hA hp)) (P q (hA j))).2 fun Y ↦ hpq (ῌ.injOn (hA hp) (hA j) Y))) fun p hp ↦ (ë.1 (h hp)).2
    let ῒ : B = ∅ ↔ ∀ q ∈ S, ¬ (q : ℤ) ∣ x + k := by
      rw [filter_eq_empty_iff]; exact ⟨fun h q j hqk ↦ let ⟨p, hp, hpe⟩ := ῌ.surjOn j; h hp (hpe ▸ hqk), fun h p hp ↦ h _ (N p hp)⟩
    simp only [← ῒ]; refine Û (le_of_eq ?_) (C (ὖ _ _))
    rw [῎ (ὖ _ _), Š]; exact ď rfl fun A hA ↦ by simp only [Q A hA]; split_ifs <;> simp
  have Ί : ∀ A ∈ (ļ T), w A * X / n A - |w A| ≤ w A * #((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) := fun A hA ↦ by
    let o := prod_pos fun p hp ↦ (P p (mem_powerset.1 hA hp)).pos
    have f : #((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) = #((Ico x (x + X)).filter ((n A : ℤ) ∣ ·)) :=
      card_nbij' (fun k ↦ x + k) (fun t ↦ (t - x).toNat)
        (fun k hk ↦ by simp only [coe_filter, mem_range, ᾠ, mem_Ico] at hk ⊢; exact ⟨⟨by omega, by omega⟩, hk.2⟩)
        (fun t ht ↦ by simp only [coe_filter, mem_range, ᾠ, mem_Ico] at ht ⊢; exact ⟨by omega, by rw [Int.toNat_of_nonneg Æ]; simpa using ht.2⟩)
        (fun _ _ ↦ by simp) fun t ht ↦ by simp at ht; simp; omega
    let H := Int.Ico_filter_dvd_card x (x + X) (r := n A) (Ð (o))
    set u : ℚ := x / (n A : ℤ); set v : ℚ := (x + X : ℤ) / (n A : ℤ)
    rw [ï (Α.2 (Int.ceil_mono (show u ≤ v by rw [show v = u + X / n A by dsimp [u, v]; push_cast; ring]; linarith [show (0 : ℚ) ≤ X / n A by positivity])))] at H
    let j : |((⌈v⌉ - ⌈u⌉ : ℤ) : ℚ) - X / n A| ≤ 1 := by
      rw [ύ]; push_cast; have : v = u + X / n A := by dsimp [u, v]; exact É
      constructor <;> linarith [Int.le_ceil v, Int.ceil_lt_add_one v, Int.le_ceil u, Int.ceil_lt_add_one u]
    have Z : |(#((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) : ℝ) - X / n A| ≤ 1 := by
      rw [f, show (#((Ico x (x + X)).filter ((n A : ℤ) ∣ ·)) : ℝ) = ((⌈v⌉ - ⌈u⌉ : ℤ) : ℝ) by exact_mod_cast H]
      let Ὴ := (Rat.cast_le (K := ℝ)).2 j; push_cast at Ὴ ⊢; exact Ὴ
    have Y : |w A * (#((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) - X / n A)| ≤ |w A| := by rw [abs_mul]; exact ὴ (ι _) Z
    rw [ᾝ]; grind [neg_abs_le (w A * (#((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) - X / n A)), mul_sub (w A) (#((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) : ℝ) (X / n A)]
  let a : ∀ (U : Finset ℕ) (w : Finset ℕ → ℝ) (g : ℕ → ℝ), (∀ p ∈ U, 1 < g p) →
      ∑ A ∈ (ļ U), w A / ∏ p ∈ A, g p = (∏ p ∈ U, (1 - (g p)⁻¹)) * ∑ B ∈ (ļ U), (∑ A ∈ (ļ B), w A) / ∏ p ∈ B, (g p - 1) := by
    let c : ∀ {p : ℕ} {V : Finset ℕ}, p ∉ V → ∀ F : Finset ℕ → ℝ, ∑ A ∈ (insert p V).powerset, F A = ∑ A ∈ V.powerset, F A + ∑ A ∈ V.powerset, F (insert p A) := fun {p V} hpV F ↦ by
      rw [powerset_insert, sum_union (disjoint_left.2 fun A hA hB ↦ let ⟨B, _, h⟩ := mem_image.1 hB; hpV (mem_powerset.1 hA (h ▸ mem_insert_self p B))),
        sum_image fun A hA B hB h ↦ by have := congrArg (·.erase p) h; rwa [erase_insert fun Y ↦ hpV (mem_powerset.1 hA Y), erase_insert fun Y ↦ hpV (mem_powerset.1 hB Y)] at this]
    intro U; induction U using Finset.induction_on with
    | empty => intros; simp
    | insert p U hp ih =>
      intro w g J; let ῝ := J p (mem_insert_self p U); let ῏ := fun q j ↦ J q (mem_insert_of_mem j)
      rw [c hp, prod_insert hp, c hp]
      let Q : ∑ A ∈ (ļ U), w (insert p A) / ∏ q ∈ insert p A, g q = (∑ A ∈ (ļ U), w (insert p A) / ∏ q ∈ A, g q) / g p := by
        rw [ᾤ]; exact ď rfl fun A hA ↦ by rw [prod_insert fun h ↦ hp (mem_powerset.1 hA h), div_div, Ϩ]
      let ῒ : ∑ B ∈ (ļ U), (∑ A ∈ (ļ (insert p B)), w A) / ∏ q ∈ insert p B, (g q - 1) =
          ((∑ B ∈ (ļ U), (∑ A ∈ (ļ B), w A) / ∏ q ∈ B, (g q - 1)) + ∑ B ∈ (ļ U), (∑ A ∈ (ļ B), w (insert p A)) / ∏ q ∈ B, (g q - 1)) / (g p - 1) := by
        rw [← ί, ᾤ]; refine ď rfl fun B hB ↦ ?_
        let Ή : p ∉ B := fun h ↦ hp (mem_powerset.1 hB h)
        rw [c Ή, prod_insert Ή, Ϩ (g p - 1), ← div_div, add_div]
      rw [Q, ῒ, ih w g ῏, ih (fun A ↦ w (insert p A)) g ῏]
      have : g p ≠ 0 :=À
      have : g p - 1 ≠ 0 :=À
      exact Å
  let o : (X : ℝ) * (∏ q ∈ S, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z) ≤ ∑ A ∈ (ļ T), w A * X / n A := by
    let J : ∀ p ∈ T, (1 : ℝ) < p := fun p hp ↦Ð ((Ü hp).one_lt)
    let ῗ : ∀ p ∈ T, (1 : ℝ) < e p := fun p hp ↦ (J p hp).trans_le (Ð (Έ p hp))
    let E : ∀ {h : ℕ → ℝ}, (∀ p ∈ T, 1 < h p) → 0 < ∏ p ∈ T, (1 - (h p)⁻¹) := fun hh ↦ prod_pos fun p hp ↦ ţ.2 (ἥ (hh p hp))
    let M : (∏ p ∈ T, (1 - (e p : ℝ)⁻¹)) * (Ğ true y z / R z) ≤ ∑ A ∈ (ļ T), w A / ∏ p ∈ A, (e p : ℝ) := by
      rw [show Ğ true y z = ∑ A ∈ (ļ T), w A / ∏ p ∈ A, (p : ℝ) by
          rw [Ğ, b]; exact ď rfl fun A _ ↦ by dsimp [w]; split_ifs <;> simp,
        a T w _ J, a T w _ ῗ, R, mul_div_cancel_left₀ _ (E J).ne']
      refine Ø (Ĭ fun B hB ↦ ?_) (E ῗ).le
      rw [mem_powerset] at hB; rcases B.eq_empty_or_nonempty with rfl | hBne
      · simp
      rw [ĸ, ĸ]
      exact mul_le_mul_of_nonpos_left (ᾋ (prod_pos fun p hp ↦ ţ.2 (J p (hB hp)))
        (prod_le_prod (fun p hp ↦ (ţ.2 (J p (hB hp))).le) fun p hp ↦ sub_le_sub_right (by exact_mod_cast Έ p (hB hp)) 1)) (by simpa [hBne.ne_empty] using C hB)
    simp_rw [mul_div_right_comm _ (X : ℝ), ← sum_mul, Ϩ _ (X : ℝ)]
    rw [Ζ, (prod_nbij e N ῌ.injOn ῌ.surjOn fun _ _ ↦ rfl).symm]; exact Ø (by simpa [n] using M) (ĺ X)
  let ῜ : ∑ A ∈ (ļ T), |w A| ≤ #(ç true y z) := by
    rw [show ∑ A ∈ (ļ T), |w A| = ∑ d ∈ ç true y z, |(μ d : ℝ)| by rw [b]; exact ď rfl fun A _ ↦ by dsimp [w]; split_ifs <;> simp,
      card_eq_sum_ones, Nat.cast_sum, Ἵ]
    exact Ĭ fun _ _ ↦Ð (abs_moebius_le_one)
  have Ὶ : ∑ A ∈ (ļ T), w A * X / n A - ∑ A ∈ (ļ T), |w A| ≤ ∑ A ∈ (ļ T), w A * #((range X).filter fun k : ℕ ↦ (n A : ℤ) ∣ x + k) := by
    rw [← ὶ]; exact Ĭ Ί
  grind
lemma ὒ {S : Finset ℕ} (d : ∀ q ∈ S, q.Prime) (a : #S = #(Ý z)) :
    R z ≤ ∏ q ∈ S, (1 - (q : ℝ)⁻¹) := by
  obtain ⟨e, b, c⟩ := Ὣ d a
  rw [← prod_nbij e (fun p hp ↦ b.mapsTo hp) b.injOn b.surjOn fun _ _ ↦ rfl, R]
  exact prod_le_prod (fun p hp ↦ Α.2 (ᾄ (by exact_mod_cast (Ü hp).one_lt.le)))
    fun p hp ↦ sub_le_sub_left (ᾋ (by exact_mod_cast (Ü hp).pos) (Ð (c p hp))) 1
end
section
open Real Set MeasureTheory intervalIntegral Filter Topology
lemma ᾌ {s : ℝ} (a : s ∈ Icc (2 : ℝ) 4) : g 2 s = 3 * log (3 / (s - 1)) + s - 4 := by
  change Ę (max 2 (min s 4)) = _; rw [Ϟ a.2, ę a.1]; rfl
lemma ź {s : ℝ} (a : 4 ≤ s) : g 2 s = 0 := by
  change Ę (max 2 (min s 4)) = 0; rw [ὰ a, ę Ç]; norm_num [Ę]
lemma ᾍ {u v : ℝ} (hu : 2 ≤ u) (h : u ≤ v) (hv : v ≤ 4) :
    (v - u) * (4 - v) / (v - 1) ≤ Ę u - Ę v ∧ (u < v → 0 < Ę u - Ę v) := by
  let b : 0 < u - 1 :=À
  let a : 0 < v - 1 :=À
  let c : Ę u - Ę v = 3 * (-log ((u - 1) / (v - 1))) - (v - u) := by
    simp [Ę]; rw [Ť À b.ne', Ť À a.ne', Ť b.ne' a.ne']; ring
  let f : 1 - (u - 1) / (v - 1) = (v - u) / (v - 1) :=À
  refine ⟨?_, fun huv' ↦ ?_⟩
  · let g : (v - u) / (v - 1) ≤ -log ((u - 1) / (v - 1)) := by
      rw [← f]; linarith [é (ϥ b a), log_inv ((u - 1) / (v - 1)), show ((u - 1) / (v - 1))⁻¹ = (v - 1) / (u - 1) from inv_div _ _]
    rw [c, show (v - u) * (4 - v) / (v - 1) = 3 * ((v - u) / (v - 1)) - (v - u) by grind]; grind
  · let e : 1 - (u - 1) / (v - 1) < -log ((u - 1) / (v - 1)) := by
      let d : (u - 1) / (v - 1) ≠ 1 :=À
      exact Ñ (log_lt_sub_one_of_pos (ϥ b a) d)
    have : v - u ≤ 3 * ((v - u) / (v - 1)) := by rw [ἒ, ÿ a]; exact Â
    rw [c]; grind
lemma ų (i : ℕ) {s : ℝ} (a : s ≤ Ą i) : g i s = g i (Ą i) := by
  match i with
  | 0 | 1 => rfl
  | 2 =>
    let b : Ą 2 = 2 := by simp [Ą]
    rw [b] at a ⊢; change Ę (max 2 (min s 4)) = Ę (max 2 (min 2 4))
    rw [Ϟ (Û a À), ï a]; grind
  | n + 3 => change ∫ t in max s (Ą (n + 3)).._, _ = ∫ t in max (Ą (n + 3)) (Ą (n + 3)).._, _; rw [ę a, max_self]
lemma Ŭ : ∀ i, Continuous (g i)
  | 0 | 1 => è
  | 2 => by
    let hco : ContinuousOn Ę (Icc 2 4) :=
      ((î.mul ((î.div (Ĕ.sub î) fun x hx ↦ by simp; grind).log
        fun x hx ↦ div_ne_zero À Í)).add Ĕ).sub î
    exact hco.comp_continuous (è.max (Ĺ.min è)) fun s ↦ ⟨ē _ _, ᾮ À (Ἁ _ _)⟩
  | n + 3 => by
    let a : Continuous (ĵ (g (n + 2))) := ((Ŭ (n + 2)).comp (ä 1)).div
      ((ä 1).max è) fun _ ↦ (Ŷ Ϥ (ð _ _)).ne'
    let b : Continuous fun u ↦ ∫ t in u..((n : ℝ) + 5), ĵ (g (n + 2)) t := by
      rw [        funext fun u ↦ integral_symm _ _]
      exact (continuous_primitive (fun _ _ ↦ a.intervalIntegrable _ _) _).neg
    exact b.comp (Ĺ.max è)
lemma Θ : ∀ (i : ℕ) {s : ℝ}, (i : ℝ) + 2 ≤ s → g i s = 0
  | 0, _, _ | 1, _, _ => rfl
  | 2, _, hs => ź (by norm_num at hs ⊢; linarith)
  | n + 3, s, hs => by
    push_cast at hs
    let hc := (by unfold Ą; split_ifs <;> norm_num : Ą (n + 3) ≤ 3).trans (Ñ (n.cast_nonneg (α := ℝ)))
    change ∫ t in max s (Ą (n + 3))..((n : ℝ) + 5), ĵ (g (n + 2)) t = 0
    rw [ï hc, ê (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
    intro t a; rw [uIcc_of_ge À] at a
    simp only [ĵ]; rw [Θ (n + 2) (Õ (a.1)), ᾬ]
lemma Ι : ∀ (i : ℕ) (s : ℝ), 0 ≤ g i s
  | 0, _ | 1, _ => ø
  | 2, s => by
    have := (ᾍ (ē 2 (min s 4)) (ᾮ À (Ἁ s 4)) ø).1
    rw [show Ę 4 = 0 by norm_num [Ę]] at this; simpa [g] using this
  | n + 3, s => by
    rcases Ἑ ((n : ℝ) + 5) s with a | a
    · rw [Θ (n + 3) À]
    · exact integral_nonneg (ᾮ a.le (Ò (show Ą (n + 3) ≤ 3 by unfold Ą; split_ifs <;> norm_num) (n.cast_nonneg (α := ℝ))))
        fun _ _ ↦ Ē (Ι (n + 2) _) (ό ᾇ (ð _ _))
lemma Ἧ : ∀ i, Antitone (g i)
  | 0 | 1 => antitone_const
  | 2 => fun u v huv ↦ by
    let h := (ᾍ (ē 2 (min u 4)) (Ὢ ø (min_le_min huv ø)) (ᾮ À (Ἁ v 4))).1
    let d : 0 ≤ max 2 (min v 4) - max 2 (min u 4) := Α.2 (Ὢ ø (min_le_min huv ø))
    let b : 0 ≤ 4 - max 2 (min v 4) := Α.2 (ᾮ À (Ἁ v 4))
    let c : 0 ≤ max 2 (min v 4) - 1 :=À
    change Ę _ ≤ Ę _; exact Ñ (Ē (þ d b) c)
  | n + 3 => fun u v huv ↦ by
    let a : Continuous (ĵ (g (n + 2))) := ((Ŭ (n + 2)).comp (ä 1)).div
      ((ä 1).max è) fun _ ↦ (Ŷ Ϥ (ð _ _)).ne'
    change ∫ t in max v (Ą (n + 3)).._, _ ≤ ∫ t in max u (Ą (n + 3)).._, _
    rw [← ř (a.intervalIntegrable (max u (Ą (n + 3))) (max v (Ą (n + 3)))) (a.intervalIntegrable _ _)]
    have : 0 ≤ ∫ t in max u (Ą (n + 3))..max v (Ą (n + 3)), ĵ (g (n + 2)) t :=
      integral_nonneg (Ὢ huv ø) fun _ _ ↦ Ē (Ι (n + 2) _) (ό ᾇ (ð _ _))
    grind
lemma ō {h : ℝ → ℝ} {s b : ℝ} (a : s ≤ b)
    (c : IntegrableOn h (Ioc s b)) (e : ∀ t, b ≤ t → h t = 0) :
    IntegrableOn h (Ioi s) ∧ ∫ t in Ioi s, h t = ∫ t in s..b, h t := by
  let d : IntegrableOn h (Ioi s) := by
    rw [← Ioc_union_Ioi_eq_Ioi a]
    exact c.union (integrableOn_zero.congr_fun (fun t ht ↦ (e t (ᾯ ht)).symm) ŕ)
  refine ⟨d, ?_⟩
  have := integral_Ioi_sub_Ioi d a
  rwa [setIntegral_eq_zero_of_forall_eq_zero (t := Ioi b) (fun t ht ↦ e t (ᾯ ht)), ὓ] at this
lemma Ἓ (n : ℕ) {s : ℝ} (f : Ą (n + 3) ≤ s) :
    IntegrableOn (fun t ↦ g (n + 2) (t - 1) / (t - 1)) (Ioi s) ∧ g (n + 3) s = ∫ t in Ioi s, g (n + 2) (t - 1) / (t - 1) := by
  let h2 : 2 ≤ Ą (n + 3) := by unfold Ą; split_ifs <;> grind
  let e : ∀ t, (n : ℝ) + 5 ≤ t → g (n + 2) (t - 1) / (t - 1) = 0 := fun t ht ↦ by
    rw [Θ (n + 2) À, ᾬ]
  rcases Ἑ s ((n : ℝ) + 5) with a | a
  · let c : ContinuousOn (fun t ↦ g (n + 2) (t - 1) / (t - 1)) (Icc s ((n : ℝ) + 5)) :=
      (ć ((Ŭ (n + 2)).comp (ä 1))).div (ć (ä 1)) fun t ht ↦À
    obtain ⟨d, b⟩ := ō a (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self) e
    refine ⟨d, ?_⟩; rw [b]; change ∫ t in max s (Ą (n + 3)).._, _ = _; rw [ï f]
    exact ê fun t ht ↦ by rw [Ā a] at ht; rw [ĵ, ï À]
  · obtain ⟨d, b⟩ := ō ø È fun t ht ↦ e t Á
    exact ⟨d, by rw [b, integral_same, Θ (n + 3) À]⟩
lemma ľ : 1 < log 3 :=Ñ (log_three_gt_d9)
lemma ἰ (n : ℕ) {s : ℝ} (c : s ∈ Icc (2 : ℝ) 4) :
    g (2 * n + 4) s = g (2 * n + 4) 4 + g (2 * n + 3) 3 * log (3 / (s - 1)) := by
  let f : Ą (2 * n + 1 + 3) = 2 := by simp [Ą, show Even (2 * n + 1 + 3) from ⟨n + 2, by ring⟩]
  let b : Ą (2 * n + 3) = 3 := by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]
  let d : Continuous (ĵ (g (2 * n + 1 + 2))) := ((Ŭ _).comp (ä 1)).div
    ((ä 1).max è) fun _ ↦ (Ŷ Ϥ (ð _ _)).ne'
  let a : g (2 * n + 4) s - g (2 * n + 4) 4 = ∫ t in s..4, ĵ (g (2 * n + 1 + 2)) t := by
    rw [show 2 * n + 4 = 2 * n + 1 + 3 by ring]
    change (∫ t in max s (Ą (2 * n + 1 + 3)).._, _) - (∫ t in max 4 (Ą (2 * n + 1 + 3)).._, _) = _
    rw [f, ï c.1, ï À,
      ← ř (d.intervalIntegrable s 4) (d.intervalIntegrable 4 _)]; ring
  let e : ∫ t in s..4, ĵ (g (2 * n + 1 + 2)) t = ∫ t in s..4, g (2 * n + 3) 3 * (1 / (t - 1)) :=
    ê fun t ht ↦ by
      rw [Ā c.2] at ht
      rw [ĵ, ï À, show 2 * n + 1 + 2 = 2 * n + 3 by ring,
        ų _ (by rw [b]; grind), b, mul_one_div]
  rw [e, ĉ, integral_comp_sub_right (fun x ↦ 1 / x),
    integral_one_div_of_pos À À] at a
  norm_num at a; exact Á
def Ő : ℝ := 81
def Ŀ : ℝ := (1 + 3 * log 3) / 6
lemma ἢ : 0 ≤ Ő ∧ 0 < Ŀ ∧ Ŀ < 1 ∧
    (∀ n s, 2 ≤ s → g (2 * n + 2) s ≤ Ő * Ŀ ^ n * s * exp (-s)) ∧
    (∀ n s, 1 ≤ s → g (2 * n + 3) s ≤ Ő * (exp 1 / 3) * Ŀ ^ n * s * exp (-s)) := by
  let r : 0 ≤ Ő := by norm_num [Ő]
  let w : 0 < Ŀ := by rw [Ŀ]; exact Ñ (ľ)
  let L : Ŀ < 1 := by rw [Ŀ]; exact Ñ (log_three_lt_d9)
  let b : ∀ {n : ℕ} {C s : ℝ}, 0 ≤ C → Ą (n + 3) ≤ s → (∀ u, s - 1 ≤ u → g (n + 2) u ≤ C * u * exp (-u)) → g (n + 3) s ≤ C * exp (1 - s) := fun {n C s} A c hb ↦ by
    rcases Ἑ s ((n : ℝ) + 5) with o | o
    · let h2 : 2 ≤ s := Û (by unfold Ą; split_ifs <;> grind : 2 ≤ Ą (n + 3)) c
      let G : g (n + 3) s = ∫ t in s..((n : ℝ) + 5), g (n + 2) (t - 1) / (t - 1) := by
        change ∫ t in max s (Ą (n + 3)).._, _ = _; rw [ï c]
        exact ê fun t ht ↦ by rw [Ā o] at ht; rw [ĵ, ï À]
      let v : IntervalIntegrable (fun t ↦ g (n + 2) (t - 1) / (t - 1)) volume s ((n : ℝ) + 5) :=
        (æ ((ć ((Ŭ _).comp (ä 1))).div (ć (ä 1)) fun t ht ↦ by rw [Ā o] at ht; grind))
      let l : Continuous fun t ↦ C * exp (1 - t) := è.mul (continuous_exp.comp (è.sub Ĺ))
      rw [G]
      refine (ă o v (l.intervalIntegrable _ _) fun t ht ↦ by
        rw [ü À]; have := hb (t - 1) À; rw [show exp (-(t - 1)) = exp (1 - t) by ring_nf] at this; grind).trans ?_
      rw [Ć (f := fun t ↦ -(C * exp (1 - t))) (fun t _ ↦ ((((ą t).const_sub 1).exp.const_mul C).neg).congr_deriv Ä) (l.intervalIntegrable _ _)]
      exact Ñ (þ A (Ď (1 - ((n : ℝ) + 5))).le)
    · rw [Θ (n + 3) Ï]; exact Ã
  let q : ∀ n, (∀ s, 2 ≤ s → g (2 * n + 2) s ≤ Ő * Ŀ ^ n * s * exp (-s)) →
      ∀ s, 1 ≤ s → g (2 * n + 3) s ≤ Ő * (exp 1 / 3) * Ŀ ^ n * s * exp (-s) := fun n H s c ↦ by
    let A : 0 ≤ Ő * Ŀ ^ n := þ r (pow_nonneg w.le _)
    let j : Ą (2 * n + 3) = 3 := by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]
    let M : ∀ t, 3 ≤ t → g (2 * n + 3) t ≤ Ő * Ŀ ^ n * exp (1 - t) := fun t ht ↦ b A (by rw [j]; exact ht) fun u hu ↦ H u À
    let D : ∀ t, 3 ≤ t → Ő * Ŀ ^ n * exp (1 - t) ≤ Ő * (exp 1 / 3) * Ŀ ^ n * t * exp (-t) := fun t ht ↦ by
      rw [show exp (1 - t) = exp 1 * exp (-t) by rw [← Ħ, ← ὇]]
      exact Ó (þ (þ (þ A (Ď (-t)).le) (Ď 1).le) (Α.2 ht))
    rcases ě 3 s with m | m
    · exact Û (M s m) (D s m)
    · rw [show g (2 * n + 3) s = g (2 * n + 3) 3 by have := ų (2 * n + 3) (s := s) (by rw [j]; exact m); rwa [j] at this]
      let R : 3 * exp (-3) ≤ s * exp (-s) := by
        have : 3 ≤ s * exp (3 - s) :=Ó (œ (3 - s))
        rw [show exp (-s) = exp (3 - s) * exp (-3) by rw [← Ħ]; congr 1; ring]; exact Ó (Ď (-3 : ℝ))
      exact Û (M 3 ø) <| Û (D 3 ø) (Ñ (Ø R (Ã: 0 ≤ Ő * (exp 1 / 3) * Ŀ ^ n)))
  let k : ∀ {s : ℝ}, s ∈ Icc (2 : ℝ) 4 → s⁻¹ * exp (s - 3) * (1 + 3 * log (3 / (s - 1))) ≤ (1 + 3 * log 3) / (2 * exp 1) := by
    set ψ : ℝ → ℝ := fun s ↦ s⁻¹ * exp (s - 3) * (1 + 3 * log (3 / (s - 1)))
    let hψd : ∀ {x : ℝ}, 1 < x → HasDerivAt ψ (exp (x - 3) * ((x - 1) * (1 + 3 * log (3 / (x - 1))) - 3 * x / (x - 1)) / x ^ 2) x := fun {x} hx ↦
      ((((ą x).inv À).mul ((ą x).sub_const 3).exp).mul
        ((((hasDerivAt_const x (3 : ℝ)).div ((ą x).sub_const 1) À).log (div_ne_zero À À)).const_mul 3 |>.const_add 1)).congr_deriv Í
    let z : AntitoneOn ψ (Icc 2 4) := ᾜ (convex_Icc 2 4)
      (fun x hx ↦ (hψd À).continuousAt.continuousWithinAt) (fun x hx ↦ (hψd (by rw [Ὰ] at hx; grind)).hasDerivWithinAt) fun x hx ↦ by
        rw [Ὰ] at hx; set y := x - 1; let p : 0 < y :=À
        let S : 1 + 3 * log (3 / y) ≤ -3 / 4 + 6 / y := by
          let T := é (Ã:0 < 2 / y); rw [Ť À p.ne'] at T; rw [Ť À p.ne']
          linarith [log_three_lt_d9, ϳ, show 6 / y = 3 * (2 / y) by ring]
        let Q : y * (1 + 3 * log (3 / y)) ≤ 3 * (y + 1) / y := by
          let F := Ø S p.le; rw [mul_add y (-3 / 4), show y * (6 / y) = 6 by field_simp] at F
          rw [ÿ p]; exact Ó (ἕ (y - 2))
        exact div_nonpos_of_nonpos_of_nonneg (χ (Ď _).le (sub_nonpos.2 À)) Ã
    intro s c
    exact å (z ⟨ø, by grind⟩ c c.1) (by dsimp [ψ]; rw [show exp ((2 : ℝ) - 3) = (exp 1)⁻¹ by rw [← exp_neg]; norm_num]; norm_num; field_simp)
  let e : ∀ n s, 2 ≤ s → g (2 * n + 2) s ≤ Ő * Ŀ ^ n * s * exp (-s) := by
    intro n; induction n with
    | zero =>
      intro s c; simp [Ő]
      rcases ě s 4 with a | a
      · let P : g 2 s ≤ 2 := Û (Ἧ 2 c) (by rw [ᾌ ⟨ø, by norm_num⟩]; norm_num [Ę]; linarith [log_three_lt_d9])
        let J : exp 4 ≤ 81 := by
          have := Ľ (Ď 1).le (Ñ (Η): exp 1 ≤ 3) 4
          rw [← exp_nat_mul] at this; norm_num at this; exact this
        let F : 1 ≤ 81 * exp (-s) := by
          rw [exp_neg, ← ĸ, one_le_div (Ď s)]; exact Û (ģ.2 a) J
        exact Ó (Ď (-s))
      · rw [ź a]; exact Ã
    | succ n ih =>
      intro s c; rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring]
      let H := q n ih; let A : 0 ≤ Ő * (exp 1 / 3) * Ŀ ^ n :=Ã
      let N : ∀ t, 2 ≤ t → g (2 * n + 4) t ≤ Ő * (exp 1 / 3) * Ŀ ^ n * exp (1 - t) := fun t ht ↦ by
        rw [show 2 * n + 4 = 2 * n + 1 + 3 by ring]
        exact b A (by simp [Ą, show Even (2 * n + 1 + 3) from ⟨n + 2, by ring⟩]; exact ht) fun u hu ↦ by rw [show 2 * n + 1 + 2 = 2 * n + 3 by ring]; exact H u À
      rcases ě 4 s with a | a
      · refine Û (N s c) ?_; rw [show exp (1 - s) = exp 1 * exp (-s) by rw [← Ħ]; ring_nf, pow_succ]
        let F : exp 1 ^ 2 / 3 ≤ Ŀ * s := by rw [Ŀ]; nlinarith [Η, Ď 1, ľ]
        exact Ó (Ø F (þ (þ r (pow_nonneg w.le n)) (Ď (-s)).le))
      · rw [ἰ n ⟨c, a⟩]
        let K := N 4 À; rw [show (1 : ℝ) - 4 = -3 by grind] at K
        let B : 0 ≤ log (3 / (s - 1)) := Ė ((ÿ À).2 À)
        let E : g (2 * n + 4) 4 + g (2 * n + 3) 3 * log (3 / (s - 1)) ≤ Ő * (exp 1 / 3) * Ŀ ^ n * ((s⁻¹ * exp (s - 3) * (1 + 3 * log (3 / (s - 1)))) * s * exp (-s)) := by
          rw [show (s⁻¹ * exp (s - 3) * (1 + 3 * log (3 / (s - 1)))) * s * exp (-s) = exp (-3) * (1 + 3 * log (3 / (s - 1))) by
            rw [← show exp (s - 3) * exp (-s) = exp (-3) by rw [← Ħ]; ring_nf]; field_simp]
          exact Ó (Ú (H 3 Ç) B)
        exact å (Û E <| le_of_eq_of_le Ä <| Ø (Ú (k ⟨c, a⟩) (Ã: 0 ≤ s * exp (-s))) A) (by rw [pow_succ, Ŀ]; field_simp; ring)
  exact ⟨r, w, L, e, fun n ↦ q n (e n)⟩
lemma ἱ (i : ℕ) (s : ℝ) : g i s ≤ g i (Ą i) := by
  rcases ě (Ą i) s with h | h
  · exact Ἧ i h
  · rw [ų i h]
lemma ł (s : ℝ) : Summable fun n ↦ g (2 * n + 2) s := by
  obtain ⟨_, b, a, c, _⟩ := ἢ
  exact Summable.of_nonneg_of_le (fun _ ↦ Ι _ _) (fun n ↦ Û (ἱ (2 * n + 2) s) <| by
    rw [show Ą (2 * n + 2) = 2 by simp [Ą, show Even (2 * n + 2) from ⟨n + 1, by ring⟩]]; exact å (c n 2 ø) Ä) ((ŏ b.le a).mul_left (Ő * 2 * exp (-2)))
lemma ν (s : ℝ) : Summable fun n ↦ g (2 * n + 3) s := by
  obtain ⟨_, b, a, _, c⟩ := ἢ
  exact Summable.of_nonneg_of_le (fun _ ↦ Ι _ _) (fun n ↦ Û (ἱ (2 * n + 3) s) <| by
    rw [show Ą (2 * n + 3) = 3 by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]]; exact å (c n 3 Ç) Ä) ((ŏ b.le a).mul_left (Ő * (exp 1 / 3) * 3 * exp (-3)))
lemma ϫ : Continuous Ĥ := by
  obtain ⟨_, b, a, c, _⟩ := ἢ
  exact continuous_tsum (fun _ ↦ Ŭ _) ((ŏ b.le a).mul_left (Ő * 2 * exp (-2))) fun n s ↦ by
    rw [š (Ι _ _)]; exact Û (ἱ (2 * n + 2) s) <| by
      rw [show Ą (2 * n + 2) = 2 by simp [Ą, show Even (2 * n + 2) from ⟨n + 1, by ring⟩]]; exact å (c n 2 ø) Ä
lemma Ϭ : Continuous Ķ := by
  obtain ⟨_, b, a, _, c⟩ := ἢ
  exact continuous_tsum (fun _ ↦ Ŭ _) ((ŏ b.le a).mul_left (Ő * (exp 1 / 3) * 3 * exp (-3))) fun n s ↦ by
    rw [š (Ι _ _)]; exact Û (ἱ (2 * n + 3) s) <| by
      rw [show Ą (2 * n + 3) = 3 by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]]; exact å (c n 3 Ç) Ä
lemma ϵ (s : ℝ) : 0 ≤ Ĥ s := tsum_nonneg fun _ ↦ Ι _ _
lemma Κ (s : ℝ) : 0 ≤ Ķ s := tsum_nonneg fun _ ↦ Ι _ _
lemma Ὑ (s : ℝ) : 0 < Ĥ s := by
  let a : ∀ (i : ℕ), 2 ≤ i → ∀ {s : ℝ}, s < i + 2 → 0 < g i s := by
    intro i; induction i with
    | zero => intro h; omega
    | succ k ih =>
      rcases k with _ | _ | n
      · intro h; omega
      · intro _ s b; norm_num at b
        let h := (ᾍ (ē 2 (min s 4)) (ᾮ À (Ἁ s 4)) ø).2 (max_lt À ((min_le_left s 4).trans_lt b))
        rwa [show Ę 4 = 0 by norm_num [Ę], ὓ] at h
      · intro _ s b; push_cast at b
        let c : Continuous (ĵ (g (n + 2))) := ((Ŭ _).comp (ä 1)).div ((ä 1).max è) fun _ ↦ (Ŷ Ϥ (ð _ _)).ne'
        refine intervalIntegral_pos_of_pos_on (c.intervalIntegrable _ _) (fun t ht ↦ ?_) (max_lt Á (Ò (show Ą (n + 3) ≤ 3 by unfold Ą; split_ifs <;> norm_num) (n.cast_nonneg (α := ℝ))))
        let h3 : 2 ≤ t := by linarith [ht.1, ð s (Ą (n + 3)), show 2 ≤ Ą (n + 3) by unfold Ą; split_ifs <;> norm_num]
        rw [ĵ, ï À]; exact ϥ (ih Æ À) À
  set n := ⌈s⌉₊
  exact (a (2 * n + 2) Æ (by push_cast; linarith [ϟ s, (ĺ n : (0 : ℝ) ≤ n)])).trans_le ((ł s).le_tsum n fun _ _ ↦ Ι _ _)
lemma ἃ : Antitone Ĥ := fun _ _ h ↦ Summable.tsum_le_tsum (fun _ ↦ Ἧ _ h) (ł _) (ł _)
lemma Ἷ : Antitone Ķ := fun _ _ h ↦ Summable.tsum_le_tsum (fun _ ↦ Ἧ _ h) (ν _) (ν _)
lemma ὺ {s : ℝ} (b : s ≤ 2) : Ĥ s = Ĥ 2 := ᾡ fun n ↦ by
  let a : Ą (2 * n + 2) = 2 := by simp [Ą, show Even (2 * n + 2) from ⟨n + 1, by ring⟩]
  rw [ų _ (a ▸ b), a]
lemma Ἔ {s : ℝ} (b : s ≤ 3) : Ķ s = Ķ 3 := ᾡ fun n ↦ by
  let a : Ą (2 * n + 3) = 3 := by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]
  rw [ų _ (a ▸ b), a]
lemma Ὁ : (∀ t, 2 ≤ t → Ĥ t ≤ Ő * (1 - Ŀ)⁻¹ * t * exp (-t)) ∧
    (∀ t, 1 ≤ t → Ķ t ≤ Ő * (exp 1 / 3) * (1 - Ŀ)⁻¹ * t * exp (-t)) := by
  obtain ⟨_, a, b, c, d⟩ := ἢ
  exact ⟨fun t ht ↦ å (Summable.tsum_le_tsum (fun n ↦ å (c n t ht) Ä) (ł _) ((ŏ a.le b).mul_left (Ő * t * exp (-t)))) (by rw [tsum_mul_left, tsum_geometric_of_lt_one a.le b]; ring),
    fun t ht ↦ å (Summable.tsum_le_tsum (fun n ↦ å (d n t ht) Ä) (ν _) ((ŏ a.le b).mul_left (Ő * (exp 1 / 3) * t * exp (-t)))) (by rw [tsum_mul_left, tsum_geometric_of_lt_one a.le b]; ring)⟩
lemma Ŵ {s : ℝ} (hs : 2 ≤ s) : IntegrableOn (fun t ↦ Ķ (t - 1) / (t - 1)) (Ioi s) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi s Ϥ).const_mul (Ő * (exp 1 / 3) * (1 - Ŀ)⁻¹ * exp 1))
    (((ć (Ϭ.comp (ä 1))).div (ć (ä 1)) fun t ht ↦ by linarith [ht.out]).aestronglyMeasurable ŕ) ?_
  filter_upwards [ae_restrict_mem ŕ] with t ht
  rw [š (Ē (Κ _) (Ñ (ht.out))), ü (Ñ (ht.out))]
  have a := Ὁ.2 (t - 1) (Ñ (ht.out))
  rw [show exp (-(t - 1)) = exp 1 * exp (-t) by rw [← Ħ]; congr 1; ring] at a; simp only [neg_one_mul]; exact Á
lemma ϑ {s : ℝ} (hs : 3 ≤ s) : IntegrableOn (fun t ↦ Ĥ (t - 1) / (t - 1)) (Ioi s) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi s Ϥ).const_mul (Ő * (1 - Ŀ)⁻¹ * exp 1))
    (((ć (ϫ.comp (ä 1))).div (ć (ä 1)) fun t ht ↦ by linarith [ht.out]).aestronglyMeasurable ŕ) ?_
  filter_upwards [ae_restrict_mem ŕ] with t ht
  rw [š (Ē (ϵ _) (Ñ (ht.out))), ü (Ñ (ht.out))]
  have a := Ὁ.1 (t - 1) (Ñ (ht.out))
  rw [show exp (-(t - 1)) = exp 1 * exp (-t) by rw [← Ħ]; congr 1; ring] at a; simp only [neg_one_mul]; exact Á
lemma Ἕ {s : ℝ} (d : 2 ≤ s) : Ĥ s = (∫ t in Ioi s, Ķ (t - 1) / (t - 1)) + g 2 s := by
  let b : ∀ n : ℕ, IntegrableOn (fun t ↦ g (2 * n + 3) (t - 1) / (t - 1)) (Ioi s) ∧
      g (2 * (n + 1) + 2) s = ∫ t in Ioi s, g (2 * n + 3) (t - 1) / (t - 1) := fun n ↦ by
    have := Ἓ (2 * n + 1) (s := s) (by simp [Ą, show Even (2 * n + 1 + 3) from ⟨n + 2, by ring⟩]; exact d)
    rwa [show 2 * n + 1 + 3 = 2 * (n + 1) + 2 by ring, show 2 * n + 1 + 2 = 2 * n + 3 by ring] at this
  let a :=
    ((summable_nat_add_iff (f := fun n ↦ g (2 * n + 2) s) 1).mpr (ł s)).congr fun n ↦ (b n).2
  let e : ∑' n, ∫ t in Ioi s, g (2 * n + 3) (t - 1) / (t - 1) = ∫ t in Ioi s, Ķ (t - 1) / (t - 1) := by
    rw [ᾙ (fun n ↦ (b n).1) (a.congr fun n ↦ ᾃ ŕ fun t ht ↦
      (š (Ē (Ι _ _) À)).symm)]
    congr 1; funext t; exact tsum_div_const
  let c := (ł s).tsum_eq_zero_add
  rw [ᾡ fun n ↦ (b n).2, e] at c; rw [Ĥ, c, add_comm]
lemma ἞ {s : ℝ} (b : 3 ≤ s) : Ķ s = ∫ t in Ioi s, Ĥ (t - 1) / (t - 1) := by
  let a : ∀ n : ℕ, IntegrableOn (fun t ↦ g (2 * n + 2) (t - 1) / (t - 1)) (Ioi s) ∧
      g (2 * n + 3) s = ∫ t in Ioi s, g (2 * n + 2) (t - 1) / (t - 1) := fun n ↦
    Ἓ (2 * n) (by simp [Ą, Ŧ.2 (show Odd (2 * n + 3) from ⟨n + 1, by ring⟩)]; exact b)
  rw [Ķ, ᾡ fun n ↦ (a n).2, ᾙ (fun n ↦ (a n).1)
    (((ν s).congr fun n ↦ (a n).2).congr fun n ↦ ᾃ ŕ fun t ht ↦
      (š (Ē (Ι _ _) À)).symm)]
  congr 1; funext t; exact tsum_div_const
lemma Ψ {s : ℝ} (b : s ∈ Icc (2 : ℝ) 4) : Ĥ s = Ĥ 4 + (Ķ 3 + 3) * log (3 / (s - 1)) + s - 4 := by
  let a := (ł s).tsum_eq_zero_add; let c := (ł 4).tsum_eq_zero_add
  let e : ∀ n : ℕ, g (2 * (n + 1) + 2) s = g (2 * (n + 1) + 2) 4 + g (2 * n + 3) 3 * log (3 / (s - 1)) := fun n ↦ by
    rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring]; exact ἰ n b
  rw [ᾡ e, Summable.tsum_add ((summable_nat_add_iff (f := fun n ↦ g (2 * n + 2) 4) 1).mpr (ł 4))
    ((ν 3).mul_right _), tsum_mul_right] at a
  rw [Ĥ, Ĥ, a, c, Ķ]; simp; rw [ᾌ b, ź ø]; ring
def ĥ (s : ℝ) : ℝ := Ĥ s + Ķ s + max (3 - s) 0
lemma Β {s : ℝ} (a : s ≤ 3) : ĥ s = 3 + Ķ 3 - s + Ĥ s := by
  rw [ĥ, ï À, Ἔ a]; ring
lemma ŀ : Continuous ĥ :=
  (ϫ.add Ϭ).add ((è.sub Ĺ).max è)
lemma ἄ : Antitone ĥ := fun u v h ↦ by
  rw [ĥ, ĥ]; linarith [ἃ h, Ἷ h, Ὢ (Á:3 - v ≤ 3 - u) (le_refl (0 : ℝ))]
def ŧ (s : ℝ) : ℝ := (s - 1) * ĥ s - ∫ x in (s - 1)..s, ĥ x
lemma ὚ {b : ℝ} (w : 3 ≤ b) : ŧ b = ŧ 3 := by
  let f : ∀ s, ŧ s = (s - 1) * ĥ s - ((∫ x in (0 : ℝ)..s, ĥ x) - ∫ x in (0 : ℝ)..(s - 1), ĥ x) := fun s ↦ by
    rw [ŧ, integral_interval_sub_left (ŀ.intervalIntegrable _ _) (ŀ.intervalIntegrable _ _)]
  let d : Continuous ŧ := by
    let o : Continuous fun u ↦ ∫ x in (0 : ℝ)..u, ĥ x := continuous_primitive (fun _ _ ↦ ŀ.intervalIntegrable _ _) 0
    rw [funext f]; exact ((Ĺ.sub è).mul ŀ).sub (o.sub (o.comp (Ĺ.sub è)))
  let g : ∀ {k : ℝ → ℝ} {a s : ℝ}, IntegrableOn k (Ioi a) → ContinuousOn k (Ioi a) → a < s → HasDerivAt (fun u ↦ ∫ t in Ioi u, k t) (-k s) s :=
    fun {k a s} hint hc has ↦
      ((integral_hasDerivAt_right ((intervalIntegrable_iff_integrableOn_Ioc_of_le has.le).2 (hint.mono_set Ioc_subset_Ioi_self))
        (hc.stronglyMeasurableAtFilter isOpen_Ioi s has) (hc.continuousAt (Ἂ has))).const_sub (∫ t in Ioi a, k t)).congr_of_eventuallyEq <| by
          filter_upwards [Ἂ has] with u hu; exact Ñ (integral_Ioi_sub_Ioi hint (ᾯ hu))
  let j : ∀ {s : ℝ}, 3 < s → s ≠ 4 → HasDerivAt ŧ 0 s := fun {s} hs3 hs4 ↦ by
    let r : s - 1 ≠ 0 :=À
    let q : HasDerivAt Ķ (-(Ĥ (s - 1) / (s - 1))) s :=
      (g (ϑ ø) (((ć (ϫ.comp (ä 1))).div (ć (ä 1))
        fun t (ht : 1 < t) ↦ by grind).mono (Ioi_subset_Ioi (À: (1 : ℝ) ≤ 3))) hs3).congr_of_eventuallyEq <| by
          filter_upwards [Ἂ hs3] with u hu; exact ἞ (ᾯ hu)
    let p : ∀ {u : ℝ}, 3 ≤ u → ĥ u = Ĥ u + Ķ u := fun hu ↦ by rw [ĥ, ę À, ᾱ]
    let e : ĥ =ᶠ[𝓝 s] fun u ↦ Ĥ u + Ķ u := by filter_upwards [Ἂ hs3] with u hu; exact p (ᾯ hu)
    let v : HasDerivAt ĥ (-(ĥ (s - 1) / (s - 1))) s := by
      rcases lt_or_gt_of_ne hs4 with n | n
      · let m : HasDerivAt Ĥ (1 - (Ķ 3 + 3) / (s - 1)) s :=
          (((((((ą s).sub_const 1).log r).const_sub (log 3)).const_mul (Ķ 3 + 3)).const_add (Ĥ 4)).add
            (ą s) |>.sub_const 4 |>.congr_deriv À).congr_of_eventuallyEq <| by
              filter_upwards [Ioo_mem_nhds (À: (2 : ℝ) < s) n] with u hu
              simp; rw [Ψ ⟨hu.1.le, hu.2.le⟩, Ť À À]
        refine Ă (ī (m.add q) e) ?_; rw [Β À]; grind
      · let m : HasDerivAt Ĥ (-(Ķ (s - 1) / (s - 1))) s :=
          (g (Ŵ ø) (((ć (Ϭ.comp (ä 1))).div (ć (ä 1))
            fun t (ht : 1 < t) ↦ by grind).mono (Ioi_subset_Ioi (À: (1 : ℝ) ≤ 2))) À).congr_of_eventuallyEq <| by
              filter_upwards [Ἂ n] with u hu; rw [Ἕ À, ź hu.out.le, ᾱ]
        refine Ă (ī (m.add q) e) ?_; rw [p À]; grind
    let o : ∀ u, HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, ĥ x) (ĥ u) u := fun u ↦ (ŀ.integral_hasStrictDerivAt 0 u).hasDerivAt
    rw [funext f]; refine ((((ą s).sub_const 1).mul v).sub ((o s).sub (HasDerivAt.comp_sub_const s 1 (o (s - 1))))).congr_deriv ?_
    have : s - 1 ≠ 0 :=À
    grind
  let l : ∀ {a c : ℝ}, a ≤ c → (∀ x ∈ Ioo a c, HasDerivAt ŧ 0 x) → ŧ c = ŧ a := fun {a c} hac hd ↦ by
    rcases eq_or_lt_of_le hac with rfl | h
    · rfl
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope ŧ (fun _ ↦ (0 : ℝ)) h (ć d) hd
      rw [eq_div_iff (À: c - a ≠ 0), zero_mul] at hξ; grind
  rcases ě b 4 with n | n
  · exact l w fun x hx ↦ j hx.1 À
  · rw [l n fun x hx ↦ j À À, l À fun x hx ↦ j hx.1 À]
lemma Ὓ : ŧ 3 = 0 := by
  obtain ⟨h, j, k, he, ho⟩ := ἢ
  set C := Ő * (1 - Ŀ)⁻¹ + Ő * (exp 1 / 3) * (1 - Ŀ)⁻¹
  let d : Tendsto ŧ atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (ᾘ 2).const_mul (C * exp 1))
    filter_upwards [í (4 : ℝ)] with b hb
    rw [norm_eq_abs]
    let a : ∀ x, 0 ≤ ĥ x := fun x ↦ by rw [ĥ]; linarith [ϵ x, Κ x, ð (3 - x) 0]
    let e : ĥ (b - 1) ≤ C * (b - 1) * exp (-(b - 1)) := by
      rw [ĥ, ę Á, ᾱ]
      let hf := Ὁ.1 (b - 1) Á; let hF := Ὁ.2 (b - 1) Á
      dsimp [C]; exact Á
    let l : 0 ≤ ∫ x in (b - 1)..b, ĥ x := integral_nonneg Á fun x _ ↦ a x
    let g : ∫ x in (b - 1)..b, ĥ x ≤ ĥ (b - 1) := by
      simpa using ă (μ := volume) (Á: b - 1 ≤ b) (ŀ.intervalIntegrable _ _) (Ϻ (c := ĥ (b - 1))) fun x hx ↦ ἄ hx.1
    let hQ : |ŧ b| ≤ b * ĥ (b - 1) := by rw [ŧ, ύ]; constructor <;> nlinarith [ἄ (Á:b - 1 ≤ b), a b]
    rw [show exp (-(b - 1)) = exp 1 * exp (-b) by rw [← Ħ]; ring_nf] at e
    let f : 0 ≤ C := by have : 0 ≤ (1 - Ŀ)⁻¹ := inv_nonneg.2 Á; exact Ã
    nlinarith [Ø e (Á: (0 : ℝ) ≤ b), þ (þ (þ f (Ď 1).le) (Ď (-b)).le) (Á: (0 : ℝ) ≤ b)]
  exact tendsto_nhds_unique (ἁ.congr' (by filter_upwards [í (3 : ℝ)] with b hb; exact (὚ hb).symm)) d
lemma ὀ : Ĥ 4 + (Ķ 3 + 3) * log 3 = 4 := by
  set K := Ķ 3 + 3; set c := Ķ 3 - 1 + Ĥ 4
  let d : ∫ x in (2 : ℝ)..3, ĥ x = c + K * (2 * (log 3 - log 2) - log 3 + 1) := by
    let a : ∫ x in (2 : ℝ)..3, ĥ x = ∫ x in (2 : ℝ)..3, (c + K * (log 3 - log (x - 1))) :=
      ê fun x b ↦ by
        rw [Ā À] at b
        rw [Β b.2, Ψ ⟨b.1, by grind⟩, Ť À À]; ring
    rw [a, Ć (f := fun x ↦ c * x + K * ((x - 1) * (log 3 - log (x - 1)) + x))]
    · norm_num; ring
    · intro x b; rw [Ā À] at b
      let e : x - 1 ≠ 0 :=À
      exact (((ą x).const_mul c).add (((((ą x).sub_const 1).mul
        ((((ą x).sub_const 1).log e).const_sub (log 3))).add (ą x)).const_mul K)).congr_deriv À
    · exact (î.add (î.mul (î.sub
        ((ć (ä 1)).log fun x b ↦ by rw [Ā À] at b; grind)))).intervalIntegrable
  let h := Ὓ
  rw [ŧ, show (3 : ℝ) - 1 = 2 by grind, d, show ĥ 3 = Ĥ 3 + Ķ 3 by rw [ĥ]; grind,
    Ψ ⟨by grind, by grind⟩, show (3 : ℝ) / (3 - 1) = 3 / 2 by grind, Ť À À] at h
  dsimp [K, c] at h; grind
lemma ϶ {s : ℝ} (a : s ∈ Icc (2 : ℝ) 4) : Ĥ s = s - (Ķ 3 + 3) * log (s - 1) := by
  rw [Ψ a, Ť Ç (Ñ (a.1))]; exact Ñ (ὀ)
lemma ῰a : Ĥ 2 = 2 := by rw [϶ ⟨ø, by norm_num⟩]; exact Ç
lemma Ὂ : ∀ s ∈ Icc (2 : ℝ) 4, 1 - Ĥ s / s ≥ 3 * Real.log (s - 1) / s := fun s hs ↦ by
  let a : 0 < s :=À
  rw [ge_iff_le, ϶ hs, ü a, sub_mul, ἶ _ a.ne']
  nlinarith [Ė (show 1 ≤ s - 1 by linarith [hs.1]), Κ 3]
end
section
open Real Set Filter Topology MeasureTheory
lemma ᾖ {k y₀ : ℝ → ℝ} (z : Continuous k) (w : Continuous y₀) :
    Continuous (Ἃ k y₀) ∧
    (∀ {s}, s ≤ 3 → Ἃ k y₀ s = y₀ s) ∧
    (∀ {s}, 3 ≤ s → Ἃ k y₀ s = y₀ 3 + ∫ x in (3 : ℝ)..s, k x * Ἃ k y₀ (x - 1)) ∧
    (∀ {s}, 3 < s → HasDerivAt (Ἃ k y₀) (k s * Ἃ k y₀ (s - 1)) s) ∧
    (∀ {s}, 3 ≤ s → HasDerivWithinAt (Ἃ k y₀) (k s * Ἃ k y₀ (s - 1)) (Ici s) s) := by
  let r : ∀ {y : ℝ → ℝ} {s : ℝ}, s ≤ 3 → ὘ k y₀ y s = y₀ s := fun c ↦ by simp [὘, Ϟ c, ę c]
  let o : ∀ {y : ℝ → ℝ} {s : ℝ}, 3 ≤ s → ὘ k y₀ y s = y₀ 3 + ∫ x in (3 : ℝ)..s, k x * y (x - 1) := fun c ↦ by
    simp [὘, ὰ c, ï c]
  let l : ∀ {y y' : ℝ → ℝ} {m : ℝ}, (∀ x ≤ m, y x = y' x) → ∀ {s}, s ≤ m + 1 → ὘ k y₀ y s = ὘ k y₀ y' s := fun {y y' m} h {s} c ↦ by
    rcases ě s 3 with v | v
    · rw [r v, r v]
    · rw [o v, o v]; congr 1; exact ê fun x hx ↦ by rw [Ā v] at hx; rw [h (x - 1) À]
  let u : ∀ (n : ℕ) {s : ℝ}, s ≤ n + 3 → Ὀ k y₀ (n + 1) s = Ὀ k y₀ n s := by
    intro n; induction n with
    | zero => intro s c; simp at c; exact r c
    | succ n ih => intro s c; exact l (m := n + 3) (fun _ hx ↦ ih hx) (by push_cast at c; grind)
  let g : ∀ {m n : ℕ}, m ≤ n → ∀ {s : ℝ}, s ≤ m + 3 → Ὀ k y₀ n s = Ὀ k y₀ m s := fun {m n} hmn {s} c ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc, u _ À, ih]
  let f : ∀ {n : ℕ} {s : ℝ}, s ≤ n + 3 → Ἃ k y₀ s = Ὀ k y₀ n s := fun {n s} c ↦ by
    unfold Ἃ; rcases ě n ⌈s⌉₊ with h | h
    · exact g h c
    · exact (g h (Ñ (ϟ s))).symm
  let d : ∀ s, Ἃ k y₀ s = ὘ k y₀ (Ἃ k y₀) s := fun s ↦ by
    rw [f (n := ⌈s⌉₊ + 1) (Õ (ϟ s))]
    exact l (m := ⌈s⌉₊ + 3) (fun _ hx ↦ (f hx).symm) (Ñ (ϟ s))
  let e : ∀ n, Continuous (Ὀ k y₀ n) := by
    intro n; induction n with
    | zero => exact w
    | succ n ih =>
      let A : Continuous fun b ↦ ∫ x in (3 : ℝ)..b, k x * Ὀ k y₀ n (x - 1) :=
        intervalIntegral.continuous_primitive (fun a b ↦ (z.mul (ih.comp (ä 1))).intervalIntegrable a b) 3
      exact (w.comp (Ĺ.min è)).add (A.comp (Ĺ.max è))
  let q : Continuous (Ἃ k y₀) := continuous_iff_continuousAt.2 fun s ↦
    ((ş (e ⌈s⌉₊))).congr <| by
      filter_upwards [Iio_mem_nhds (show s < ⌈s⌉₊ + 3 by linarith [ϟ s])] with x hx; exact (f hx.le).symm
  let p : ∀ s, HasDerivAt (fun t ↦ y₀ 3 + ∫ x in (3 : ℝ)..t, k x * Ἃ k y₀ (x - 1)) (k s * Ἃ k y₀ (s - 1)) s := fun s ↦
    (((z.mul (q.comp (ä 1))).integral_hasStrictDerivAt 3 s).hasDerivAt).const_add _
  exact ⟨q, fun c ↦ by rw [d, r c], fun c ↦ by rw [d, o c],
    fun c ↦ ī (p _) (by filter_upwards [Ἂ c] with x hx; rw [d, o hx.out.le]),
    fun c ↦ (p _).hasDerivWithinAt.congr (fun _ hx ↦ by rw [d, o (Û c hx)]) (by rw [d, o c])⟩
lemma ő {f : ℝ → ℝ} {a₀ a : ℝ} (p : ContinuousOn f (Ici a))
    (b : ∀ x ∈ Icc a₀ a, 0 ≤ f x) (ha : 0 < f a)
    (n : ∀ s > a, (∀ x ∈ Icc a₀ s, 0 ≤ f x) → (∀ x ∈ Ico a s, 0 < f x) → 0 < f s) :
    ∀ s, a ≤ s → 0 < f s := by
  by_contra hcon; push Not at hcon
  set B := Ici a ∩ f ⁻¹' Iic 0
  let k : BddBelow B := ⟨a, fun _ hx ↦ hx.1⟩
  set t := sInf B
  let j : t ∈ B := (p.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).csInf_mem (let ⟨s, hs, hfs⟩ := hcon; ⟨s, hs, hfs⟩) k
  let o := j.2
  let e : a < t := lt_of_le_of_ne j.1 fun h ↦ by rw [← h] at o; grind
  let d : ∀ x ∈ Ico a t, 0 < f x := fun x hx ↦ by by_contra hx'; push Not at hx'; exact absurd hx.2 (ᾭ.2 (csInf_le k ⟨hx.1, hx'⟩))
  let m : ∀ x ∈ Icc a t, 0 ≤ f x := by
    let l := closure_Ico e.ne
    have := le_on_closure (f := fun _ ↦ (0 : ℝ)) (g := f) (fun x hx ↦ (d x hx).le) î (by rw [l]; exact p.mono Icc_subset_Ici_self)
    rwa [l] at this
  let q : ∀ x ∈ Icc a₀ t, 0 ≤ f x := fun x hx ↦ by
    rcases ě x a with c | c
    · exact b x ⟨hx.1, c⟩
    · exact m x ⟨c, hx.2⟩
  grind
def ϒ : ℝ → ℝ := Ἃ ϕ Ϗ
lemma Ϸ : Continuous ϕ ∧ Continuous Ϗ := by
  refine ⟨(Ĺ.max è).div (((Ĺ.max è).sub è).pow 2)
    fun x ↦ Ϲ 2 À, ?_⟩
  have b : Continuous fun s : ℝ ↦ max s 2 - 1 := (Ĺ.max è).sub è
  have a : ∀ s : ℝ, max s 2 - 1 ≠ 0 := fun s ↦À
  exact (è.div b a).sub (b.log a)
lemma Ĵ : Continuous ϒ ∧ (∀ {s}, s ≤ 3 → ϒ s = Ϗ s) ∧
    (∀ {s}, 3 < s → HasDerivAt ϒ (s / (s - 1) ^ 2 * ϒ (s - 1)) s) ∧
    (∀ {s}, 3 ≤ s → HasDerivWithinAt ϒ (s / (s - 1) ^ 2 * ϒ (s - 1)) (Ici s) s) := by
  obtain ⟨c, b, _, d, a⟩ := ᾖ Ϸ.1 Ϸ.2
  exact ⟨c, fun hs ↦ b hs, fun hs ↦ by simpa [ϒ, ϕ, ï hs.le] using d hs,
    fun hs ↦ by simpa [ϒ, ϕ, ï hs] using a hs⟩
lemma Ŕ : Continuous ñ ∧ (∀ {s}, s ≤ 3 → ñ s = 2 + Ϗ s) ∧
    (∀ {s}, 3 ≤ s → ñ s = ñ 3 - ∫ x in (3 : ℝ)..s, x / (x - 1) ^ 2 * ñ (x - 1)) ∧
    (∀ {s}, 3 < s → HasDerivAt ñ (-(s / (s - 1) ^ 2 * ñ (s - 1))) s) ∧
    (∀ {s}, 3 ≤ s → HasDerivWithinAt ñ (-(s / (s - 1) ^ 2 * ñ (s - 1))) (Ici s) s) := by
  obtain ⟨d, a, b, e, c⟩ := ᾖ (k := fun x ↦ -ϕ x) (y₀ := fun s ↦ 2 + Ϗ s)
    Ϸ.1.neg (è.add Ϸ.2)
  refine ⟨d, fun hs ↦ a hs, fun {s} hs ↦ ?_,
    fun hs ↦ by simpa [ñ, ϕ, ï hs.le, Ἶ] using e hs,
    fun hs ↦ by simpa [ñ, ϕ, ï hs, Ἶ] using c hs⟩
  rw [ñ, b hs, ← a ø, ← ñ, ὇, ← ἴ]; congr 1
  exact intervalIntegral.integral_congr fun x hx ↦ by rw [uIcc_of_le hs] at hx; simp [ϕ, max_eq_left hx.1, ñ, neg_mul]
lemma û : Continuous ñ := Ŕ.1
lemma Ÿ {s : ℝ} (a : s ≤ 2) : ñ s = 3 := by
  rw [Ŕ.2.1 Á]; simp [Ϗ, ę a]; exact Ç
lemma ύ {s : ℝ} (b : 2 ≤ s) (a : s ≤ 3) : ñ s = 2 + 1 / (s - 1) - log (s - 1) := by
  rw [Ŕ.2.1 a]; simp [Ϗ, ï b]; ring
lemma ᾎ : ñ 2 = 3 := Ÿ ø
lemma ἲ : ñ 3 = 5 / 2 - log 2 := by rw [ύ À ø]; grind
lemma ϖ {s : ℝ} (a : 3 < s) : HasDerivAt ñ (-(s / (s - 1) ^ 2 * ñ (s - 1))) s := Ŕ.2.2.2.1 a
lemma Ż {F : ℝ → ℝ} (a : Continuous F) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in (t - 1)..t, F x) (F t - F (t - 1)) t := by
  rw [    funext fun t ↦ (intervalIntegral.integral_interval_sub_left (a.intervalIntegrable _ _) (a.intervalIntegrable _ _)).symm]
  exact ((a.integral_hasStrictDerivAt 0 t).hasDerivAt).sub (HasDerivAt.comp_sub_const t 1 (a.integral_hasStrictDerivAt 0 (t - 1)).hasDerivAt)
lemma ἳ {g : ℝ → ℝ} {a : ℝ} (f : ContinuousOn g (Ici a)) (e : ∀ x, a < x → HasDerivAt g 0 x) {s : ℝ} (d : a ≤ s) : g s = g a := by
  rcases d.eq_or_lt with rfl | d
  · rfl
  · obtain ⟨c, _, b⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) d (f.mono Icc_subset_Ici_self) fun x hx ↦ e x hx.1
    rw [eq_div_iff (À: s - a ≠ 0), zero_mul] at b; grind
lemma ı {s : ℝ} (v : 3 ≤ s) :
    ((s - 1) ^ 2 - 1 / 2) * ñ s / s = ∫ x in (s - 1)..s, (1 - 1 / (2 * x ^ 2)) * ñ x := by
  set d : ℝ → ℝ := fun x ↦ (1 - 1 / (2 * max x 1 ^ 2)) * ñ x
  let e : Continuous d := (è.sub (è.div (è.mul ((Ĺ.max è).pow 2))
    fun x ↦ ᾈ ὏ (Ϲ 2 (Ŷ Ϥ (ð _ _)).ne'))).mul û
  set g : ℝ → ℝ := fun t ↦ ((t - 1) ^ 2 - 1 / 2) * ñ t / t - ∫ x in (t - 1)..t, d x
  let n : ContinuousOn g (Ici 3) :=
    (((ć (((Ĺ.sub è).pow 2).sub è)).mul (ć û)).div
      Ĕ fun x c ↦ by simp; grind).sub fun t _ ↦ (Ż e t).continuousAt.continuousWithinAt
  let o : ∀ t, 3 < t → HasDerivAt g 0 t := fun t ht ↦ by
    let q : t ≠ 0 :=À
    let r : t - 1 ≠ 0 :=À
    let p : HasDerivAt (fun x ↦ (x - 1) ^ 2 - 1 / 2) (2 * (t - 1)) t := ((((ą t).sub_const 1).pow 2).sub_const (1 / 2)).congr_deriv Ä
    refine Ă (((p.mul (ϖ ht)).div (ą t) q).sub (Ż e t)) ?_
    simp [d, ï (À: (1 : ℝ) ≤ t), ï (À: (1 : ℝ) ≤ t - 1), Pi.mul_apply]; grind
  let z : g 3 = 0 := by
    let b : ∫ x in (2 : ℝ)..3, d x = ∫ x in (2 : ℝ)..3, (1 - 1 / (2 * x ^ 2)) * (2 + (1 / (x - 1) - log (x - 1))) :=
      ê fun x c ↦ by
        rw [Ā À] at c
        simp only [d, ï (À: (1 : ℝ) ≤ x), ύ c.1 c.2]; ring
    let j : ∫ x in (2 : ℝ)..3, d x = 7 / 2 * (5 / 2 - log 2) / 3 := by
      rw [b, Ć
        (f := fun x ↦ ((x - 1) ^ 2 - 1 / 2) * (2 + (1 / (x - 1) - log (x - 1))) / x + x + 1 / (2 * (x - 1)))]
      · norm_num; ring
      · intro x c; rw [Ā À] at c
        let a : x - 1 ≠ 0 :=À
        let h : x ≠ 0 :=À
        let l := (ą x).sub_const 1
        let u : HasDerivAt (fun x ↦ 2 + (1 / (x - 1) - log (x - 1))) (-(x / (x - 1) ^ 2)) x := by
          have := ((l.inv a).sub (l.log a)).const_add 2
          convert this using 1 <;> (try with_reducible_and_instances rfl)
          · ext y; simp
          · grind
        let p : HasDerivAt (fun x ↦ (x - 1) ^ 2 - 1 / 2) (2 * (x - 1)) x := ((l.pow 2).sub_const (1 / 2)).congr_deriv Ä
        let w : HasDerivAt (fun x ↦ 2 * (x - 1)) 2 x := (l.const_mul 2).congr_deriv Ä
        refine ((((p.mul u).div (ą x) h).add (ą x)).add
          ((hasDerivAt_const x (1 : ℝ)).div w (ᾈ ὏ a))).congr_deriv ?_
        exact Í
      · refine ContinuousOn.intervalIntegrable ?_; rw [Ā À]
        intro x c; let a : x - 1 ≠ 0 :=À
        let h : 2 * x ^ 2 ≠ 0 := ᾈ ὏ (Ϲ 2 À)
        exact ((Ł.sub (Ł.div (Ł.mul (ώ.pow 2)) h)).mul
          (Ł.add ((Ł.div (ώ.sub Ł) a).sub ((ώ.sub Ł).log a)))).continuousWithinAt
    simp [g]; norm_num; rw [j, ἲ]; ring
  let m := (ἳ n o v).trans z
  let k : ∫ x in (s - 1)..s, d x = ∫ x in (s - 1)..s, (1 - 1 / (2 * x ^ 2)) * ñ x :=
    ê fun x c ↦ by rw [Ā À] at c; simp [d, ï (À: (1 : ℝ) ≤ x)]
  simp only [g, k] at m; grind
lemma ᾦ {s : ℝ} (hs : s ≤ 3) : -(1 / 2) ≤ Ϗ s ∧ Ϗ s ≤ 1 := by
  unfold Ϗ; set y := max s 2 - 1
  let a : 1 ≤ y :=À
  let b : y ≤ 2 :=À
  let h1 := (ϴ À).2 a
  let h2 := Ţ À b
  constructor <;> linarith [Ė a, é (Á:0 < y)]
lemma Τ {x : ℝ} (hx : 1 ≤ x) : 0 < 1 - 1 / (2 * x ^ 2) ∧ 1 - 1 / (2 * x ^ 2) ≤ 1 := by
  have : 1 / (2 * x ^ 2) ≤ 1 / 2 := Ţ Ç Â
  have : 0 < 1 / (2 * x ^ 2) :=Ã
  constructor <;> grind
lemma Į {g : ℝ → ℝ} (c : Continuous g) {a b : ℝ} (d : 0 < a) :
    ContinuousOn (fun x ↦ (1 - 1 / (2 * x ^ 2)) * g x) (Icc a b) :=
  (î.sub (î.div (î.mul (Ĕ.pow 2))
    fun x hx ↦ by have : 0 < x := Ŷ d hx.1; simp; grind)).mul (ć c)
lemma Œ (s : ℝ) : 0 < ñ s := by
  let b : ∀ {t}, t ≤ 3 → 0 < ñ t := fun d ↦ by rw [Ŕ.2.1 d]; exact Ñ ((ᾦ d).1)
  rcases ě s 3 with e | e
  · exact b e
  refine ő (f := ñ) (a₀ := 3) (a := 3) (ć û) (fun _ hx ↦ (b hx.2).le) (b ø) ?_ s e
  intro t d _ c
  let g : 0 < ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * ñ x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((Į û À).intervalIntegrable_of_Icc À)
      (fun x hx ↦ ὗ (Τ À).1 (by
        rcases ě x 3 with h | h
        · exact b h
        · exact c x ⟨h, hx.2⟩)) À
  rw [← ı d.le] at g
  by_contra h; push Not at h
  exact Ñ (div_nonpos_of_nonpos_of_nonneg (χ (Â: 0 ≤ (t - 1) ^ 2 - 1 / 2) h) (Á: 0 ≤ t))
lemma Ἱ {f : ℝ → ℝ} {a : ℝ} (e : AntitoneOn f (Iic a)) (d : AntitoneOn f (Ici a)) : Antitone f := fun s t hst ↦ by
  rcases ě t a with b | b
  · exact e (Û hst b) b hst
  rcases ě a s with c | c
  · exact d c b hst
  exact Û (d (le_refl a) b b) (e c (le_refl a) c)
lemma ŝ : Antitone ñ := by
  refine Ἱ (a := 3) (fun s hs t ht hst ↦ ?_) fun s hs t ht hst ↦ ?_
  · rw [Ŕ.2.1 hs, Ŕ.2.1 ht]; unfold Ϗ
    let h1 : 1 ≤ max s 2 - 1 :=À
    let h2 : max s 2 ≤ max t 2 := Ὢ hst ø
    grind [ì À (À:max s 2 - 1 ≤ max t 2 - 1),
      Ţ À (À:max s 2 - 1 ≤ max t 2 - 1)]
  · let c : ∀ a b, 2 ≤ a → 2 ≤ b → IntervalIntegrable (fun x ↦ x / (x - 1) ^ 2 * ñ (x - 1)) volume a b := fun a b ha hb ↦
      (((Ĕ.div ((Ĕ.sub î).pow 2) fun x (hx : 2 ≤ x) ↦ by simp; grind).mul
        (ć (û.comp (ä 1)))).mono fun x hx ↦ by
          rcases ě a b with h | h
          · rw [Ā h] at hx; exact Û ha hx.1
          · rw [uIcc_of_ge h] at hx; exact Û hb hx.1).intervalIntegrable
    rw [Ŕ.2.2.1 hs, Ŕ.2.2.1 ht, ← ř (c 3 s À À) (c s t À À)]
    have : 0 ≤ ∫ x in s..t, x / (x - 1) ^ 2 * ñ (x - 1) :=
      ῅ hst fun x hx ↦ þ (Ē À (ἕ _)) (Œ _).le
    grind
lemma ϸ (s : ℝ) : ñ s ≤ 3 := by
  rcases ě s 2 with h | h
  · rw [Ÿ h]
  · exact å (ŝ h) ᾎ
lemma ὜ {s : ℝ} (c : 3 ≤ s) : ñ s ≤ s / ((s - 1) ^ 2 - 1 / 2) * ñ (s - 1) := by
  let b : 0 < (s - 1) ^ 2 - 1 / 2 :=Â
  let a : ∫ x in (s - 1)..s, (1 - 1 / (2 * x ^ 2)) * ñ x ≤ ∫ _ in (s - 1)..s, ñ (s - 1) :=
    ă À ((Į û À).intervalIntegrable_of_Icc À)
      Ϻ fun x hx ↦ Û (Ú (Τ À).2 (Œ x).le) <| by
        rw [ᾥ]; exact ŝ hx.1
  rw [ἤ, ← ı c] at a; simp at a
  rw [Ŏ, ÿ b]; rw [ü À] at a; grind
lemma ὼ (s : ℝ) : |ϒ s| ≤ ñ s / 3 := by
  have j : ∀ {t}, t ≤ 3 → |ϒ t| ≤ ñ t / 3 := fun k ↦ by
    rw [Ĵ.2.1 k, Ŕ.2.1 k, ύ]; obtain ⟨N, M⟩ := ᾦ k; constructor <;> grind
  rcases ě s 3 with J | J
  · exact j J
  have n : ∀ {t}, 3 ≤ t → ϒ t = -t * ∫ x in (t - 1)..t, ϒ x / x ^ 2 := fun {t} k ↦ by
    set h : ℝ → ℝ := fun x ↦ ϒ x / max x 1 ^ 2
    have l : Continuous h := Ĵ.1.div ((Ĺ.max è).pow 2) fun x ↦ Ϲ 2 (Ŷ Ϥ (ð _ _)).ne'
    set g : ℝ → ℝ := fun u ↦ ϒ u / u + ∫ x in (u - 1)..u, h x
    have F : ContinuousOn g (Ici 3) :=
      (Ĵ.1.continuousOn.div Ĕ fun x b ↦ by simp; grind).add fun u _ ↦ (Ż l u).continuousAt.continuousWithinAt
    have H : ∀ u, 3 < u → HasDerivAt g 0 u := fun u hu ↦ by
      refine Ă (((Ĵ.2.2.1 hu).div (ą u) À).add (Ż l u)) ?_
      simp [h, ï (Á: (1 : ℝ) ≤ u), ï (Á: (1 : ℝ) ≤ u - 1)]; exact Å
    have C : g 3 = 0 := by
      have d : ∫ x in (2 : ℝ)..3, h x = ∫ x in (2 : ℝ)..3, (1 / (x - 1) - log (x - 1)) / x ^ 2 :=
        ê fun x b ↦ by
          rw [Ā À] at b
          simp [h, ï (À: (1 : ℝ) ≤ x), Ĵ.2.1 b.2, Ϗ, ï b.1]
      have m : ∫ x in (2 : ℝ)..3, h x = (1 + log 2) / 3 - 1 / 2 := by
        rw [d, Ć (f := fun x ↦ (1 + log (x - 1)) / x)]
        · exact Ç
        · intro x b; rw [Ā À] at b
          have e : x - 1 ≠ 0 :=À
          refine (((((ą x).sub_const 1).log e).const_add 1).div (ą x) À).congr_deriv ?_
          exact Í
        · refine ContinuousOn.intervalIntegrable ?_; rw [Ā À]
          intro x b; have e : x - 1 ≠ 0 :=À
          exact (((Ł.div (ώ.sub Ł) e).sub
            ((ώ.sub Ł).log e)).div (ώ.pow 2) Í).continuousWithinAt
      have o : ϒ 3 = 1 / 2 - log 2 := by rw [Ĵ.2.1 ø]; simp [Ϗ]; grind
      simp [g]; norm_num; rw [m, o]; ring
    have q := (ἳ F H k).trans C
    have z : ∫ x in (t - 1)..t, h x = ∫ x in (t - 1)..t, ϒ x / x ^ 2 :=
      ê fun x b ↦ by rw [Ā À] at b; simp [h, ï (À: (1 : ℝ) ≤ x)]
    simp [g, z] at q; field_simp at q; grind
  refine ᾯ <| ţ.1 <| ő (f := fun u ↦ ñ u / 3 - |ϒ u|) (a₀ := 2) (a := 3)
    (ć ((û.div_const 3).sub Ĵ.1.abs)) (fun _ b ↦ Α.2 (j b.2)) ?_ ?_ s J
  · have o : ϒ 3 = 1 / 2 - log 2 := by rw [Ĵ.2.1 ø]; simp [Ϗ]; grind
    rw [ἲ, o, abs_of_neg (Ñ (ϳ))]; exact Ñ (ϲ)
  intro t k A _
  have c : 0 < t :=À
  have D : 0 < (t - 1) ^ 2 - 1 / 2 :=Â
  have v : ∀ x ∈ Icc (t - 1) t, x ^ 2 ≠ 0 := fun x b ↦ Ϲ 2 À
  have L := (Ĵ.1.continuousOn.div (Ĕ.pow 2) v).abs
  have w := (ć (û.div_const 3)).div (Ĕ.pow 2) v
  have p : ContinuousOn (fun x ↦ 1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * ((1 - 1 / (2 * x ^ 2)) * ñ x)) (Icc (t - 1) t) :=
    î.mul (Į û À)
  have N : |ϒ t| ≤ t * ∫ x in (t - 1)..t, |ϒ x / x ^ 2| := by
    rw [n k.le, abs_mul, abs_neg, ᾣ c]
    exact Ø (intervalIntegral.abs_integral_le_integral_abs À) c.le
  have M : ∫ x in (t - 1)..t, |ϒ x / x ^ 2| ≤ ∫ x in (t - 1)..t, ñ x / 3 / x ^ 2 :=
    ă À (L.intervalIntegrable_of_Icc À) (w.intervalIntegrable_of_Icc À) fun x b ↦ by
      have y : 0 < x ^ 2 := pow_pos À 2
      rw [abs_div, ᾣ y]; exact ß (by linarith [A x ⟨by linarith [b.1], b.2⟩]) y.le
  have B : ∀ x, t - 1 < x → 0 < 1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * ((1 - 1 / (2 * x ^ 2)) * ñ x) - ñ x / 3 / x ^ 2 := fun x b ↦ by
    have E : 0 < x :=À
    have K : 1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * ((1 - 1 / (2 * x ^ 2)) * ñ x) - ñ x / 3 / x ^ 2 =
        ñ x * (x ^ 2 - 1 / 2 - ((t - 1) ^ 2 - 1 / 2)) / (3 * ((t - 1) ^ 2 - 1 / 2) * x ^ 2) := by
      generalize (t - 1) ^ 2 - 1 / 2 = r at D ⊢
      have := D.ne'; have := E.ne'; exact Å
    rw [K]; have : 0 < x ^ 2 - 1 / 2 - ((t - 1) ^ 2 - 1 / 2) :=Â
    have := Œ x; exact Ã
  have C : ∫ x in (t - 1)..t, ñ x / 3 / x ^ 2 < ∫ x in (t - 1)..t, 1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * ((1 - 1 / (2 * x ^ 2)) * ñ x) :=
    ς À w p
      (fun x b ↦ (ţ.1 (B x b.1)).le) ⟨t, ⟨by grind, ø⟩, ţ.1 (B t À)⟩
  rw [ĉ, ← ı k.le] at C
  have P : t * (1 / (3 * ((t - 1) ^ 2 - 1 / 2)) * (((t - 1) ^ 2 - 1 / 2) * ñ t / t)) = ñ t / 3 := by
    generalize (t - 1) ^ 2 - 1 / 2 = r at D ⊢; have := D.ne'; have := c.ne'; exact Å
  have G := ŵ C c; rw [P] at G
  exact Ñ (Ø M c.le)
def Ϯ (s : ℝ) : ℝ := (ñ s + ϒ s) / 2
def ϯ (s : ℝ) : ℝ := (ñ s - ϒ s) / 2
def Ō (r : ℕ) (s : ℝ) : ℝ := if Even r then Ϯ s else ϯ s
lemma ŭ {r : ℕ} (a : Even r) : Ō r = Ϯ := by ext s; simp [Ō, a]
lemma ż {r : ℕ} (a : Odd r) : Ō r = ϯ := by ext s; simp [Ō, Ŧ.2 a]
lemma ἅ : Continuous Ϯ := (û.add Ĵ.1).div_const 2
lemma ἆ : Continuous ϯ := (û.sub Ĵ.1).div_const 2
lemma ᾏ (r : ℕ) : Continuous (Ō r) := by
  rcases Ἰ r with a | a
  · rw [ŭ a]; exact ἅ
  · rw [ż a]; exact ἆ
lemma ϋ {s : ℝ} (a : s ≤ 3) : ϯ s = 1 := by simp only [ϯ, Ŕ.2.1 a, Ĵ.2.1 a]; ring
lemma ᾐ (s : ℝ) : ñ s / 3 ≤ Ϯ s ∧ Ϯ s ≤ 2 * ñ s / 3 := by
  have := ύ.1 (ὼ s); unfold Ϯ; constructor <;> grind
lemma ᾑ (s : ℝ) : ñ s / 3 ≤ ϯ s ∧ ϯ s ≤ 2 * ñ s / 3 := by
  have := ύ.1 (ὼ s); unfold ϯ; constructor <;> grind
lemma ὣ (r : ℕ) (s : ℝ) : ñ s / 3 ≤ Ō r s ∧ Ō r s ≤ 2 * ñ s / 3 := by
  unfold Ō; split_ifs
  · exact ᾐ s
  · exact ᾑ s
lemma Μ (r : ℕ) (s : ℝ) : 0 < Ō r s := Ŷ (Ñ (Œ s)) (ὣ r s).1
lemma ᾒ (s : ℝ) : 0 < Ϯ s := by simpa [ŭ (⟨0, rfl⟩ : Even 0)] using Μ 0 s
lemma ᾓ (s : ℝ) : 0 < ϯ s := by simpa [ż odd_one] using Μ 1 s
lemma ϗ {s : ℝ} (a : 3 < s) : HasDerivAt ϯ (-(s / (s - 1) ^ 2 * Ϯ (s - 1))) s :=
  (((ϖ a).sub (Ĵ.2.2.1 a)).div_const 2).congr_deriv (by simp [Ϯ]; ring)
lemma Ϙ {s : ℝ} (e : 2 < s) : HasDerivAt Ϯ (-(s / (s - 1) ^ 2 * ϯ (s - 1))) s := by
  let a : ∀ x, 2 < x → x ≤ 4 → HasDerivAt (fun x ↦ 1 + (1 / (x - 1) - log (x - 1))) (-(x / (x - 1) ^ 2 * ϯ (x - 1))) x := fun x hx hx4 ↦ by
    rw [ϋ À, mul_one]
    let f := (ą x).sub_const 1
    let d : x - 1 ≠ 0 :=À
    have := ((f.inv d).sub (f.log d)).const_add 1
    convert this using 1 <;> (try with_reducible_and_instances rfl)
    · ext y; simp
    · grind
  let b : ∀ x, 2 ≤ x → x ≤ 3 → Ϯ x = 1 + (1 / (x - 1) - log (x - 1)) := fun x hx hx3 ↦ by
    simp [Ϯ, ύ hx hx3, Ĵ.2.1 hx3, Ϗ, ï hx]; ring
  rcases lt_trichotomy s 3 with c | rfl | c
  · exact ī (a s e À) (by filter_upwards [Ioo_mem_nhds e c] with x hx; exact b x hx.1.le hx.2.le)
  · let g : HasDerivWithinAt Ϯ (-(3 / (3 - 1) ^ 2 * ϯ (3 - 1))) (Iic 3) 3 :=
      (a 3 À À).hasDerivWithinAt.congr_of_eventuallyEq
        (by filter_upwards [inter_mem_nhdsWithin (Iic 3) (Ἂ (show (2 : ℝ) < 3 by grind)), self_mem_nhdsWithin] with x hx _; exact b x hx.2.out.le hx.1)
        (b 3 À ø)
    let h : HasDerivWithinAt Ϯ (-(3 / (3 - 1) ^ 2 * ϯ (3 - 1))) (Ici 3) 3 :=
      (((Ŕ.2.2.2.2 ø).add (Ĵ.2.2.2 ø)).div_const 2).congr_deriv (by simp [ϯ]; ring)
    have := g.union h; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · exact Ă (((ϖ c).add (Ĵ.2.2.1 c)).div_const 2) (by simp [ϯ]; ring)
lemma ϻ (r : ℕ) {t : ℝ} (b : (5 + (-1) ^ r) / 2 < t) :
    HasDerivAt (Ō (r + 1)) (-(Ō r (t - 1) * t / (t - 1) ^ 2)) t := by
  rcases Ἰ r with a | a
  · rw [ż a.add_one, ŭ a]; rw [a.neg_one_pow] at b; exact Ă (ϗ À) Ä
  · rw [ŭ a.add_one, ż a]; rw [a.neg_one_pow] at b; exact Ă (Ϙ À) Ä
lemma ᾧ : Antitone ϯ :=
  Ἱ (a := 3) (fun _ hs _ ht _ ↦ by rw [ϋ hs, ϋ ht])
    (὎ (convex_Ici 3) (ć ἆ)
      (fun x hx ↦ by rw [Ᾱ] at hx; exact (ϗ hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [Ᾱ] at hx; rw [(ϗ hx).deriv]
        exact ᾢ.2 (þ (Ē À (ἕ _)) (ᾒ _).le))
lemma ᾨ : Antitone Ϯ :=
  Ἱ (a := 2) (fun _ hs _ ht _ ↦ by
      let b : ∀ {u}, u ≤ 2 → Ϯ u = 2 := fun hu ↦ by simp [Ϯ, Ÿ hu, Ĵ.2.1 Á, Ϗ, ę hu]; exact Ç
      rw [b hs, b ht])
    (὎ (convex_Ici 2) (ć ἅ)
      (fun x hx ↦ by rw [Ᾱ] at hx; exact (Ϙ hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [Ᾱ] at hx; rw [(Ϙ hx).deriv]
        exact ᾢ.2 (þ (Ē À (ἕ _)) (ᾓ _).le))
lemma Ἢ : Tendsto ñ atTop (𝓝 0) := by
  let d : ∀ s, ñ s ≤ 3 * exp 5 * exp (-s) := fun s ↦ by
    let a : ∀ u, u ≤ 5 → ñ u ≤ 3 * exp 5 * exp (-u) := fun u b ↦ by
      have : 1 ≤ exp 5 * exp (-u) := by rw [← Ħ]; exact one_le_exp À
      exact Ó (ϸ u)
    let c : ∀ n : ℕ, ∀ u : ℝ, u ≤ n → ñ u ≤ 3 * exp 5 * exp (-u) := by
      intro n; induction n with
      | zero => intro u b; exact a u (by simp at b; grind)
      | succ n ih =>
        intro u b; rcases ě u 5 with e | e
        · exact a u e
        let g : 0 < (u - 1) ^ 2 - 1 / 2 :=Â
        let f : u / ((u - 1) ^ 2 - 1 / 2) ≤ exp (-1) := by
          rw [ü g, exp_neg, ← div_eq_inv_mul, ÿ (Ď 1)]; exact Ó (Η)
        exact Û (὜ À) <|
          (ķ f (ih (u - 1) (by push_cast at b; grind)) (Œ _).le (Ď _).le).trans_eq <| by
            rw [show -u = -1 + -(u - 1) by ring, Ħ]; ring
    exact c ⌈s⌉₊ s (ϟ s)
  exact ϝ ἁ (by simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (3 * exp 5)) (fun s ↦ (Œ s).le) d
lemma ὥ : Tendsto Ϯ atTop (𝓝 0) :=
  ϝ ἁ (by simpa using (Ἢ.const_mul 2).div_const 3) (fun s ↦ (ᾒ s).le) fun s ↦ (ᾐ s).2
lemma ὦ : Tendsto ϯ atTop (𝓝 0) :=
  ϝ ἁ (by simpa using (Ἢ.const_mul 2).div_const 3) (fun s ↦ (ᾓ s).le) fun s ↦ (ᾑ s).2
end
section
open Real Set Filter Topology MeasureTheory
lemma ὁ {s : ℝ} (v : 3 ≤ s) : ñ (s - 1) < 4 * s ^ 2 * ñ s := by
  let c : ∀ u, 3 ≤ u → ñ (u - 1 / 2) ≤ 2 * (u - 1) ^ 2 / u * ñ u := fun u hu ↦ by
    let f : 0 < u :=À
    let l := Į û (a := u - 1) (b := u) À
    let k : ∀ a b, u - 1 ≤ a → a ≤ b → b ≤ u → IntervalIntegrable (fun x ↦ (1 - 1 / (2 * x ^ 2)) * ñ x) volume a b :=
      fun a b ha hab hb ↦ (l.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
    let d := ř
      (k (u - 1) (u - 1 / 2) ø À À) (k (u - 1 / 2) u À À ø)
    let p : 0 ≤ ∫ x in (u - 1 / 2)..u, (1 - 1 / (2 * x ^ 2)) * ñ x :=
      ῅ À fun x hx ↦ (ὗ (Τ À).1 (Œ x)).le
    let t : (1 / 2) * ((1 - 1 / (2 * (u - 1) ^ 2)) * ñ (u - 1 / 2)) ≤
        ∫ x in (u - 1)..(u - 1 / 2), (1 - 1 / (2 * x ^ 2)) * ñ x := by
      have := ă (À: u - 1 ≤ u - 1 / 2) Ϻ
        (k _ _ ø À À) fun x hx ↦
          ķ (by linarith [Ţ (Â: 0 < 2 * (u - 1) ^ 2) (Ó (hx.1): 2 * (u - 1) ^ 2 ≤ 2 * x ^ 2)] : 1 - 1 / (2 * (u - 1) ^ 2) ≤ 1 - 1 / (2 * x ^ 2))
            (ŝ hx.2) (Œ _).le (Τ À).1.le
      rw [ἤ, smul_eq_mul] at this; grind
    let m := ı hu; rw [← d] at m
    let j : ((u - 1) ^ 2 - 1 / 2) * ñ (u - 1 / 2) / (2 * (u - 1) ^ 2) ≤ ((u - 1) ^ 2 - 1 / 2) * ñ u / u := by
      let r : u - 1 ≠ 0 :=À
      let e1 : (1 / 2) * ((1 - 1 / (2 * (u - 1) ^ 2)) * ñ (u - 1 / 2)) =
          ((u - 1) ^ 2 - 1 / 2) * ñ (u - 1 / 2) / (2 * (u - 1) ^ 2) :=Å
      grind
    rw [Ŋ Â f] at j
    rw [Ŏ, ÿ f]
    have : 0 < (u - 1) ^ 2 - 1 / 2 :=Â
    exact Â
  let e : 0 < s :=À
  let q := c s v; let g := Œ s
  rcases ě s (7 / 2) with h | h
  · let t := ϸ (s - 1); let p := ŝ (À: s - 1 / 2 ≤ 3); rw [ἲ] at p
    let n : 2 * (s - 1) ^ 2 / s ≤ s ^ 2 := (ü e).2 Â
    have := Ú n g.le; exact Ó (ϲ)
  · let o := c (s - 1 / 2) À; rw [show s - 1 / 2 - 1 / 2 = s - 1 by ring] at o
    let n : 2 * (s - 1 / 2 - 1) ^ 2 / (s - 1 / 2) < 2 * s := (ὑ À).2 À
    let w : 2 * (s - 1) ^ 2 / s < 2 * s := (ὑ e).2 À
    exact (Û o (Ø q (Ē Ã À))).trans_lt <|
      (mul_lt_mul' n.le (Ů w g) Ã À).trans_eq Ä
lemma ϓ (a : ℝ) {l : ℝ} (hl : l ≠ 0) :
    ∫ x in a..(a + 1), exp (-(l * (x - a))) = (1 - exp (-l)) / l := by
  rw [Ć (f := fun x ↦ -exp (-(l * (x - a))) / l)
    (fun x _ ↦ (((((ą x).sub_const a).const_mul l).neg).exp.neg.div_const l).congr_deriv (by simp; field_simp))
    ((Ê: Continuous fun x ↦ exp (-(l * (x - a)))).intervalIntegrable _ _)]
  exact Î
lemma Ϛ (r : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    Ō (r + 1) t * (t - 1) ^ 2 * log t / (Ō r (t - 1) * t) < 4 := by
  have hl4 : log 4 < 1.3863 := by rw [show (4 : ℝ) = 2 ^ 2 by grind, ἧ]; push_cast; exact Ñ (ϲ)
  have hlogM := fun u hu ↦ by
    refine ţ.1 <| ő (f := fun x ↦ 2 * (x / (x - 1) ^ 2) * ñ (x - 1) - log x * ñ x)
      (a₀ := 2) (a := 2)
      (((î.mul (Ĕ.div ((Ĕ.sub î).pow 2) fun x hx ↦
          Ϲ 2 Í)).mul
        (ć (û.comp (ä 1)))).sub
        ((ἦ.mono fun x hx ↦ by simp; grind).mul (ć û)))
      (fun x hx ↦ by obtain rfl : x = 2 := ᾉ hx.2 hx.1; rw [show (2 : ℝ) - 1 = 1 by grind, Ÿ À, ᾎ]; linarith [ϲ])
      (by rw [show (2 : ℝ) - 1 = 1 by grind, Ÿ À, ᾎ]; linarith [ϲ]) ?_ u hu
    intro x hx _ hpos; show 0 < _; rw [ţ]
    have hx0 : 0 < x :=À
    have hB := Œ (x - 1); have hlog0 : 0 ≤ log x := Ė À
    rcases ě x 3 with h3 | h3
    · rw [Ÿ (À:x - 1 ≤ 2)]
      have hl := (ì hx0 (À: x ≤ 4)).trans_lt hl4
      have hk : 3 / 4 ≤ x / (x - 1) ^ 2 := (ÿ Â).2 Â
      have := ϸ x; exact Â
    rcases ě x 4 with h4 | h4
    · have hl := (ì hx0 h4).trans_lt hl4; have hR := ὜ h3
      have hy : 4 ≤ (x - 1) ^ 2 :=Â
      have hr : 0 < (x - 1) ^ 2 - 1 / 2 :=À
      have key : log x * (x / ((x - 1) ^ 2 - 1 / 2)) < 2 * (x / (x - 1) ^ 2) := by
        rw [ἒ, ἒ, div_lt_div_iff₀ hr À]
        exact Ó (ŵ (Â: 1 < (2 - log x) * (x - 1) ^ 2) hx0)
      exact (Ø hR hlog0).trans_lt ((Ä: _ = log x * (x / ((x - 1) ^ 2 - 1 / 2)) * ñ (x - 1)).trans_lt (Ů key hB))
    set L₁ := log (x - 1) with hL₁; set l := L₁ / 2 with hl
    have hL₁1 : 1 < L₁ := by rw [hL₁, lt_log_iff_exp_lt À]; exact Ñ (Η)
    have hl0 : 0 < l :=À
    have hanti : AntitoneOn (fun z ↦ ñ z * exp (l * z)) (Icc (x - 1) x) := by
      have hd : ∀ z, 3 < z → HasDerivAt (fun z ↦ ñ z * exp (l * z))
          (-(z / (z - 1) ^ 2 * ñ (z - 1)) * exp (l * z) + ñ z * (exp (l * z) * l)) z :=
        fun z hz ↦ (ϖ hz).mul (((hasDerivAt_id z).const_mul l).exp.congr_deriv È)
      refine ὎ (convex_Icc _ _)
        (ć (û.mul (è.mul Ĺ).rexp))
        (fun z hz ↦ (hd z (by rw [Ὰ] at hz; grind)).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
      rw [Ὰ] at hz; rw [(hd z À).deriv]
      have hfz := hpos z ⟨by grind, hz.2⟩
      have hlz := ì À hz.1.le
      have hMz := Œ z
      have : l * ñ z < z / (z - 1) ^ 2 * ñ (z - 1) :=Â
      exact Ó (Ď (l * z))
    have hint : ((x - 1) ^ 2 - 1 / 2) * ñ x / x ≤ ñ (x - 1) * ((1 - exp (-l)) / l) := by
      rw [ı h3, ← ϓ (x - 1) hl0.ne', sub_add_cancel, ← ĉ]
      refine ă À
        ((Į û À).intervalIntegrable_of_Icc À)
        ((Ê: Continuous fun z ↦ ñ (x - 1) * exp (-(l * (z - (x - 1))))).intervalIntegrable _ _) fun z hz ↦ ?_
      have h := hanti ⟨ø, by grind⟩ hz hz.1; simp at h
      have hw := Τ (x := z) À; have hMz := Œ z
      rw [show ñ (x - 1) * exp (-(l * (z - (x - 1)))) = ñ (x - 1) * exp (l * (x - 1)) / exp (l * z) by
        rw [ĸ, ← exp_neg, Ζ, ← Ħ]; ring_nf, ÿ (Ď _)]
      exact Û (Ú (Ú hw.2 hMz.le) (Ď _).le) (by rwa [ᾥ])
    set q := exp l with hq
    have hq2 : q ^ 2 = x - 1 := by rw [hq, sq, ← Ħ, show l + l = L₁ by rw [hl]; ring, hL₁, ť À]
    have hq1 := one_lt_exp_iff.2 hl0
    have hq0 : 0 < q :=À
    have hLt : log x ≤ L₁ + 1 / q ^ 2 := by
      have := é (ϥ hx0 (À: (0 : ℝ) < x - 1))
      rw [Ť hx0.ne' À] at this
      have hne : x - 1 ≠ 0 :=À
      have e : x / (x - 1) - 1 = 1 / (x - 1) :=À
      rw [hq2]; grind
    have hr : 0 < (x - 1) ^ 2 - 1 / 2 :=Â
    have hMt : ñ x ≤ x / ((x - 1) ^ 2 - 1 / 2) * (ñ (x - 1) * ((1 - q⁻¹) / l)) := by
      rw [exp_neg] at hint; rw [Ŏ, ÿ hr]; rw [ü hx0] at hint; grind
    have key : log x * (x / ((x - 1) ^ 2 - 1 / 2) * ((1 - q⁻¹) / l)) < 2 * (x / (x - 1) ^ 2) := by
      have hy : (x - 1) ^ 2 = q ^ 4 :=À
      have hq4 : 0 < q ^ 4 - 1 / 2 :=À
      rw [show log x * (x / ((x - 1) ^ 2 - 1 / 2) * ((1 - q⁻¹) / l)) = x * (2 * (log x * (q - 1)) / (L₁ * q * (q ^ 4 - 1 / 2))) by
            rw [hy, hl]; field_simp,
          show 2 * (x / (x - 1) ^ 2) = x * (2 / q ^ 4) by rw [hy]; ring]
      refine ŵ ((div_lt_div_iff₀ Ã Ã).2 ?_) hx0
      have h1 := mul_le_mul_of_nonneg_right hLt (show 0 ≤ (q - 1) * q ^ 4 by have : 0 ≤ q - 1 := by grind
                                                                             positivity)
      have h2 : (L₁ + 1 / q ^ 2) * ((q - 1) * q ^ 4) = L₁ * (q - 1) * q ^ 4 + (q - 1) * q ^ 2 :=Å
      have hA : 0 < q ^ 4 - q / 2 :=Ó (Ů (one_lt_pow₀ hq1 (Ì: 3 ≠ 0)) hq0)
      have hB' : 0 < q ^ 2 * q * (q - 1) + q * (q - 1 / 2) := by
        have : 0 < q - 1 :=À
        have : 0 < q - 1 / 2 :=À
        exact Ã
      exact Ó (Ů hL₁1 hA)
    exact (Ø hMt hlog0).trans_lt ((Ä: _ = log x * (x / ((x - 1) ^ 2 - 1 / 2) * ((1 - q⁻¹) / l)) * ñ (x - 1)).trans_lt (Ů key hB))
  have h := hlogM t ht
  have ht0 : 0 < t :=À
  have hy : 0 < (t - 1) ^ 2 :=Â
  have hG := ὣ (r + 1) t; have hG' := ὣ r (t - 1)
  rw [ὑ (ὗ (Μ r _) ht0)]
  have h1 := Ú (Ú hG.2 hy.le) (Ė (À: (1 : ℝ) ≤ t))
  have ht1 : t - 1 ≠ 0 :=À
  have h2 := Ů h hy
  rw [show 2 * (t / (t - 1) ^ 2) * ñ (t - 1) * (t - 1) ^ 2 = 2 * t * ñ (t - 1) by field_simp] at h2
  exact Â
lemma ῂ : ∃ c : ℝ, ∀ (r : ℕ) (s : ℝ), 3 ≤ s →
    exp (-(s * log s) - s * log (log s) - c * s) ≤ Ō r s := by
  let F : ℝ → ℝ := fun s ↦ exp (-(s * log s + s * log (log s) + 2 * s))
  have k : ∀ x : ℝ, 3 ≤ x → 1 ≤ log x := fun x hx ↦ (ἔ À).2 (Ñ (Η))
  have J : ContinuousOn F (Ici 3) := by
    have n : ContinuousOn log (Ici 3) := ἦ.mono fun x hx ↦Í
    exact ((((Ĕ.mul n).add (Ĕ.mul (n.log fun x hx ↦ (Č À).ne'))).add
      (î.mul Ĕ)).neg).rexp
  have S : ∀ x, 3 ≤ x → F x ≤ 1 := fun x hx ↦ exp_le_one_iff.2 (ᾢ.2 (by
    have := Ė (k x hx)
    have := Ė (À: 1 ≤ x)
    have : 0 ≤ x :=À
    positivity))
  set κ := ñ 4 / 2
  have Έ := Œ 4
  have hκ0 : 0 < κ :=À
  have b : ∀ x ∈ Icc (3 : ℝ) 4, 0 < ñ x - κ * F x := fun x hx ↦ by
    have := S x hx.1; have := ŝ hx.2; dsimp [κ]; exact Â
  have hM : ∀ s, 3 ≤ s → κ * F s < ñ s := fun s hs ↦ by
    rcases ě s 4 with P | P
    · exact ţ.1 (b s ⟨hs, P⟩)
    refine ţ.1 <| ő (f := fun u ↦ ñ u - κ * F u) (a₀ := 3) (a := 4)
      ((ć û).sub (î.mul (J.mono fun x hx ↦ by simp at hx ⊢; grind)))
      (fun x hx ↦ (b x hx).le) (b 4 ⟨by grind, ø⟩) ?_ s P
    intro t ht N A; show 0 < _
    have j : ∀ x ∈ Ioo (t - 1) t, 0 < ñ x - κ * F x := fun x hx ↦ by
      rcases ě x 4 with h | h
      · exact b x ⟨by grind, h⟩
      · exact A x ⟨h, hx.2⟩
    have m : 0 < t :=À
    have W : 0 < (t - 1) ^ 2 - 1 / 2 :=Â
    have H : ContinuousOn (fun x ↦ (1 - 1 / (2 * x ^ 2)) * F x) (Icc (t - 1) t) :=
      (î.sub (î.div (î.mul (Ĕ.pow 2)) fun x hx ↦
        ᾈ ὏ (Ϲ 2 Í))).mul (J.mono fun x hx ↦ by simp; grind)
    have y : ContinuousOn (fun x ↦ (1 - 1 / (2 * x ^ 2)) * (κ * F x)) (Icc (t - 1) t) :=
      ((î (c := κ)).mul H).congr fun x _ ↦Î
    have G : ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * (κ * F x) < ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * ñ x := by
      refine ς À
        y (Į û À)
        (fun x hx ↦ ?_) ⟨t - 1 / 2, ⟨by grind, by grind⟩,
          ŵ (ţ.1 (j _ ⟨by grind, by grind⟩)) (Τ À).1⟩
      have Y := (Τ (x := x) À).1
      rcases hx.2.lt_or_eq with h | rfl
      · exact Ø (ţ.1 (j x ⟨hx.1, h⟩)).le Y.le
      · exact Ø (Α.1 (N x ⟨by grind, ø⟩)) Y.le
    rw [← ı À, ê
      (g := fun x ↦ κ * ((1 - 1 / (2 * x ^ 2)) * F x)) (fun x _ ↦ by simp; ring),
      ĉ] at G
    have C : F t ≤ t / ((t - 1) ^ 2 - 1 / 2) * ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * F x := by
      set L := log (t - 1) with ῌ; set l := L + log L + 3 with ῎; set o := 1 - 1 / (2 * (t - 1) ^ 2) with Ὲ
      have w := k (t - 1) À
      have E : 0 < l :=Ñ (Ė w)
      have M : o * (F t * exp l) * ((1 - exp (-l)) / l) ≤ ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * F x := by
        have d := ϓ (t - 1) E.ne'; rw [sub_add_cancel] at d
        rw [← d, ← ĉ]
        refine ă À
          ((Ê: Continuous fun x ↦ o * (F t * exp l) * exp (-(l * (x - (t - 1))))).intervalIntegrable _ _)
          (H.intervalIntegrable_of_Icc À) fun x hx ↦ ?_
        rw [Ζ]
        refine ķ (by linarith [Ţ (Â: 0 < 2 * (t - 1) ^ 2) (Ó (hx.1): 2 * (t - 1) ^ 2 ≤ 2 * x ^ 2)])
          ?_ (by dsimp [F]; positivity) (Τ À).1.le
        show F t * exp l * exp (-(l * (x - (t - 1)))) ≤ F x
        dsimp [F]; rw [← Ħ, ← Ħ, ģ]
        have p : 0 < x :=À
        have Ή : (t - x) * (1 + log x) ≤ t * log t - x * log x := by
          have := é (ϥ p m); rw [Ť p.ne' m.ne'] at this
          have : t * (x / t - 1) = x - t :=À
          exact Â
        have Q : L ≤ log x := ì À hx.1
        have ῍ : log L ≤ log (log x) := ì À Q
        have P : log (log x) ≤ log (log t) := ì À (ì p hx.2)
        have D : 0 ≤ t - x :=À
        grind [Ø Q D, Ø ῍ D,
          Ø P m.le, Ė w]
      have B : 1 ≤ o * (exp l * ((1 - exp (-l)) / l)) * (t / ((t - 1) ^ 2 - 1 / 2)) := by
        have U : exp l = (t - 1) * L * exp 3 := by rw [῎, Ħ, Ħ, ῌ, ť À, ť À]
        have T : 20 ≤ exp 3 := by
          have := Ľ À exp_one_gt_d9.le 3
          rw [← exp_nat_mul] at this; norm_num at this; exact Á
        have R := é (À: 0 < L)
        have q : l * (t - 1) ^ 2 ≤ t * (exp l - 1) := by
          rw [U]
          have Z : 20 * ((t - 1) * L) ≤ (t - 1) * L * exp 3 :=Ó (Ø T (Â: 0 ≤ (t - 1) * L))
          exact Ó (Ø w (Â: (0 : ℝ) ≤ (t - 1) ^ 2))
        have Ὴ : t - 1 ≠ 0 :=À
        have V : o / ((t - 1) ^ 2 - 1 / 2) = 1 / (t - 1) ^ 2 :=À
        have X : exp l * (1 - exp (-l)) = exp l - 1 := by rw [mul_sub, mul_one, ← Ħ]; simp
        have z : o * (exp l * ((1 - exp (-l)) / l)) * (t / ((t - 1) ^ 2 - 1 / 2)) = t * (exp l - 1) / (l * (t - 1) ^ 2) := by
          rw [← X, show o * (exp l * ((1 - exp (-l)) / l)) * (t / ((t - 1) ^ 2 - 1 / 2)) =
            o / ((t - 1) ^ 2 - 1 / 2) * (t * (exp l * (1 - exp (-l))) / l) by ring, V]; exact Å
        rw [z, ÿ (ὗ E À), ᾥ]; exact q
      exact Û (ή (Ď _).le B) <|
        (Ä: _ = t / ((t - 1) ^ 2 - 1 / 2) * (o * (F t * exp l) * ((1 - exp (-l)) / l))).trans_le
          (Ø M (Ē m.le W.le))
    have Ή : κ * F t ≤ t / ((t - 1) ^ 2 - 1 / 2) * (κ * ∫ x in (t - 1)..t, (1 - 1 / (2 * x ^ 2)) * F x) :=
      (Ø C À).trans_eq Ä
    have Q := ŵ G (ϥ m W)
    have e : t / ((t - 1) ^ 2 - 1 / 2) * (((t - 1) ^ 2 - 1 / 2) * ñ t / t) = ñ t := by
      generalize (t - 1) ^ 2 - 1 / 2 = v at W ⊢; exact Å
    rw [e] at Q; grind
  set K := |log (κ / 3)| / 3
  refine ⟨2 + K, fun r s hs ↦ ?_⟩
  have d : exp (-(K * s)) ≤ κ / 3 :=
    (ģ.2 (by dsimp [K]; have : 0 ≤ |log (κ / 3)| := ι _; nlinarith [neg_le_abs (log (κ / 3))])).trans_eq (ť Ã)
  exact ö (by rw [← Ħ]; ring_nf : _ = exp (-(K * s)) * F s) <|
    (Û (Ú d (Ď _).le) À).trans (ὣ r s).1
end
section
open Real Set Filter Topology MeasureTheory
def Ű (y : ℝ) : ℝ := log y / log (log (3 * y)) ^ (11 / 5 : ℝ)
def č (s y : ℝ) : ℝ := (1 + s ^ 2 * log s ^ 5 / log y ^ 2) ^ (5 * s)
def Ļ : Bool → ℝ → ℝ | true, s => Ĥ s | false, s => Ķ s + max (3 - s) 0
def á : Bool → ℝ → ℝ | true => Ϯ | false => ϯ
def Ϧ : Bool → ℝ | true => 2 | false => 1
def ὂ : Bool → ℝ | true => 2 | false => 3
@[simp] lemma Ἀ (s : ℝ) : Ļ true s = Ĥ s := rfl
@[simp] lemma ῰s : á true = Ϯ := rfl
@[simp] lemma ῰p : á false = ϯ := rfl
lemma ἖ : ∀ (b : Bool) (s : ℝ), 0 ≤ Ļ b s
  | true, s => ϵ s
  | false, s => add_nonneg (Κ s) (ð _ _)
lemma ώ : ∀ b, Antitone (Ļ b)
  | true => ἃ
  | false => fun _ _ h => ŗ (Ἷ h) (Ὢ À ø)
lemma ϭ {s : ℝ} (k : 2 ≤ s) :
    IntegrableOn (fun t => max (3 - (t - 1)) 0 / (t - 1)) (Ioi s) ∧
      g 2 s = ∫ t in Ioi s, max (3 - (t - 1)) 0 / (t - 1) := by
  let h : ∀ t : ℝ, 4 ≤ t → max (3 - (t - 1)) 0 / (t - 1) = 0 := fun t ht ↦ by rw [ę À, ᾬ]
  rcases Ἑ s 4 with a | a
  · let c : EqOn (fun t ↦ max (3 - (t - 1)) 0 / (t - 1)) (fun t ↦ 3 / (t - 1) - 1) (Icc s 4) := fun t ht ↦ by
      have : 0 < t - 1 :=À
      simp [ï (À: 0 ≤ 3 - (t - 1))]; exact Å
    let b : ContinuousOn (fun t ↦ 3 / (t - 1) - 1) (Icc s 4) :=
      (î.div (Ĕ.sub î) fun t ht ↦ by simp; grind).sub î
    obtain ⟨e, d⟩ := ō a (((b.congr c).integrableOn_Icc).mono_set Ioc_subset_Icc_self) h
    refine ⟨e, ?_⟩
    rw [d, ê (c.mono (Ā a).subset),
      Ć (f := fun t ↦ 3 * log (t - 1) - t) (fun t ht ↦ by
        rw [Ā a] at ht
        let j : t - 1 ≠ 0 :=À
        exact (((((ą t).sub_const 1).log j).const_mul 3).sub (ą t)).congr_deriv Å)
      (b.mono (Ā a).subset |>.intervalIntegrable), ᾌ ⟨k, a⟩, Ť À À]
    norm_num; ring
  · obtain ⟨e, d⟩ := ō ø È fun t ht ↦ h t Á
    exact ⟨e, by rw [d, intervalIntegral.integral_same, ź a.le]⟩
lemma ϱ {s : ℝ} (a : 2 ≤ s) :
    IntegrableOn (fun t => Ļ false (t - 1) / (t - 1)) (Ioi s) := by
  simp [Ļ, add_div]; exact (Ŵ a).add (ϭ a).1
lemma ἡ {s : ℝ} (a : 2 ≤ s) :
    Ĥ s = ∫ t in Ioi s, Ļ false (t - 1) / (t - 1) := by
  simp [Ļ, add_div]
  rw [integral_add (Ŵ a) (ϭ a).1, ← (ϭ a).2, Ἕ a]
lemma Ἣ (s : ℝ) :
    Ļ false s = max (3 - s) 0 + ∫ t in Ioi (max s 3), Ĥ (t - 1) / (t - 1) := by
  let a : Ķ s = Ķ (max s 3) := by
    rcases ě s 3 with h | h
    · rw [ę h, Ἔ h]
    · rw [ï h]
  rw [Ļ, a, ἞ (ð _ _), add_comm]
lemma ὃ (b : Bool) : 2 ≤ ὂ b := by cases b <;> grind [ὂ]
lemma Ὤ (r : ℕ) : Ō (r + 2) = Ō r := by
  rcases Ἰ r with a | a
  · rw [ŭ a, ŭ (a.add Ì)]
  · rw [ż a, ż (a.add_even Ì)]
lemma ĕ : ∀ (b : Bool) (s : ℝ), 0 < á b s | true, s => ᾒ s | false, s => ᾓ s
lemma ἇ : ∀ b, Antitone (á b) | true => ᾨ | false => ᾧ
lemma Ἄ : ∀ (b : Bool) (s : ℝ), ñ s / 3 ≤ á b s ∧ á b s ≤ 2 * ñ s / 3
  | true, s => ᾐ s | false, s => ᾑ s
lemma Ἤ (b : Bool) (s : ℝ) : á b s ≤ 2 :=Ò ((Ἄ b s).2) (ϸ s)
lemma ń {s : ℝ} (a : s ≤ 3) : á false s = 1 := ϋ a
lemma Ὃ (b : Bool) {s t : ℝ} (k : ὂ b ≤ s) (h : s ≤ t) :
    ∫ u in s..t, á (!b) (u - 1) * u / (u - 1) ^ 2 = á b s - á b t := by
  let j : ∀ a, ὂ b ≤ a → IntegrableOn (fun u ↦ á (!b) (u - 1) * u / (u - 1) ^ 2) (Ioi a) ∧
      á b a = ∫ u in Ioi a, á (!b) (u - 1) * u / (u - 1) ^ 2 := fun a ha ↦ by
    let h2 := ὃ b
    let d : ContinuousWithinAt (fun u ↦ -á b u) (Ici a) a := by
      cases b
      · exact ἆ.neg.continuousWithinAt
      · exact ἅ.neg.continuousWithinAt
    let c : ∀ u ∈ Ioi a, HasDerivAt (fun u ↦ -á b u) (á (!b) (u - 1) * u / (u - 1) ^ 2) u := fun u hu ↦ by
      let g := ha.trans_lt hu
      cases b
      · exact (ϗ g).neg.congr_deriv Î
      · exact (Ϙ g).neg.congr_deriv Î
    let e : ∀ u ∈ Ioi a, 0 ≤ á (!b) (u - 1) * u / (u - 1) ^ 2 := fun u hu ↦ by
      have := ĕ (!b) (u - 1)
      have : 0 < u :=À
      exact Ã
    let f : Tendsto (fun u ↦ -á b u) atTop (𝓝 0) := by
      cases b
      · simpa [á] using ὦ.neg
      · simpa [á] using ὥ.neg
    exact ⟨integrableOn_Ioi_deriv_of_nonneg d c e f, by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg d c e f]; ring⟩
  obtain ⟨m, l⟩ := j s k
  rw [l, (j t (Û k h)).2, intervalIntegral.integral_Ioi_sub_Ioi m h]
lemma Ὕ : 3 / 2 < ñ 3 := by rw [ἲ]; exact Ñ (ϲ)
lemma ἟ (b g : Bool) {s : ℝ} (hs : 1 ≤ s) :
    Ļ b (s - 1) ≤ 48 * s ^ 2 * á g s := by
  let hK : Ķ 3 + 3 < 4 := by
    have := ὀ; have := Ὑ 4; have := ľ
    have : 0 < Ķ 3 + 3 :=Ñ (Κ 3)
    exact Â
  let hG := (Ἄ g s).1
  let hM : Ļ b (s - 1) ≤ ĥ (s - 1) := by
    cases b <;> simp [Ļ, ĥ] <;> linarith [Κ (s - 1), ϵ (s - 1), ð (3 - (s - 1)) 0]
  rcases ě 3 s with l | l
  · let c : ∀ x ∈ Icc (2 : ℝ) 3, ĥ x < 4 * ñ x := fun x hx ↦ by
      rw [Β hx.2, ϶ ⟨hx.1, by grind⟩, ύ hx.1 hx.2]
      let w : 0 < x - 1 :=À
      let r := Ė (Ñ (hx.1))
      have v : log (x - 1) < 1 := (log_lt_iff_lt_exp w).2 (Ò (hx.2) (exp_one_gt_d9))
      have : 0 < 1 / (x - 1) :=Ã
      exact Â
    have j : ∀ t, 2 ≤ t → ĥ t < 4 * ñ t := fun t ht ↦ by
      rcases ě t 3 with d | d
      · exact c t ⟨ht, d⟩
      refine ţ.1 <| ő (f := fun u ↦ 4 * ñ u - ĥ u) (a₀ := 2) (a := 3)
        (ć ((û.const_smul (4 : ℝ)).sub ŀ))
        (fun x hx ↦ (ţ.2 (c x hx)).le) (ţ.2 (c 3 ⟨by grind, ø⟩)) (fun u hu3 hnn _ ↦ ?_) t d
      let k : 0 < u :=À
      let m : 0 < u - 1 :=À
      let e : ∫ x in (u - 1)..u, ĥ x ≤ ∫ x in (u - 1)..u, 4 * ñ x :=
        ă À (ŀ.intervalIntegrable _ _)
          ((û.intervalIntegrable _ _).const_mul _) fun x hx ↦ by linarith [hnn x ⟨by linarith [hx.1], hx.2⟩]
      let q := ὚ hu3.le; rw [Ὓ, ŧ] at q
      rw [ĉ] at e
      let p : 0 < 1 - 1 / (2 * (u - 1) ^ 2) := by
        have : 1 / (2 * (u - 1) ^ 2) < 1 := (div_lt_one Â).2 Â; grind
      let h : (1 - 1 / (2 * (u - 1) ^ 2)) * ∫ x in (u - 1)..u, ñ x ≤ ((u - 1) ^ 2 - 1 / 2) * ñ u / u := by
        rw [← ĉ, ı hu3.le]
        exact ă À (û.intervalIntegrable _ _ |>.const_mul _)
          ((Į û À).intervalIntegrable_of_Icc À) fun x hx ↦
            Ú (by linarith [Ţ (Â: 0 < 2 * (u - 1) ^ 2) (Ó (hx.1): 2 * (u - 1) ^ 2 ≤ 2 * x ^ 2)]) (Œ x).le
      let hB : ∫ x in (u - 1)..u, ñ x ≤ (u - 1) ^ 2 * ñ u / u :=
        le_of_mul_le_mul_left (å h (show _ = (1 - 1 / (2 * (u - 1) ^ 2)) * ((u - 1) ^ 2 * ñ u / u) by
          have : u - 1 ≠ 0 :=À
          field_simp)) p
      let n := Œ u
      have o : (u - 1) * u⁻¹ < 1 := by rw [← ĸ, div_lt_one k]; grind
      have : 4 * ((u - 1) ^ 2 * ñ u / u) < (u - 1) * (4 * ñ u) := by
        rw [ĸ]; exact Ó (ὗ m n)
      exact Â
    have := j (s - 1) À; have := ὁ l; exact Â
  · let y := ἄ (À: (0 : ℝ) ≤ s - 1)
    rw [Β (s := 0) À, ὺ À, ῰a] at y
    have := ŝ l; have := Ὕ
    have : 1 ≤ s ^ 2 :=Â
    have : 24 ≤ 48 * s ^ 2 * á g s :=Â
    grind
end
section
open Real Set Filter Topology MeasureTheory
lemma Υ (L : ℝ) {t : ℝ} (a : 1 ≤ t) : 0 ≤ t ^ 2 * log t ^ 5 / L ^ 2 := by
  have := Ė a; exact Ã
def ὄ (L a t : ℝ) : ℝ := (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - a))
def ὾ (L a t : ℝ) : ℝ :=
  5 * log (1 + t ^ 2 * log t ^ 5 / L ^ 2) +
    5 * (t - a) * ((2 * t * log t ^ 5 + 5 * t * log t ^ 4) / L ^ 2) / (1 + t ^ 2 * log t ^ 5 / L ^ 2)
lemma ἗ (L a : ℝ) {t : ℝ} (e : 1 ≤ t) :
    HasDerivAt (ὄ L a) (ὄ L a t * ὾ L a t) t := by
  let b : 0 < t :=À
  let c : 0 < 1 + t ^ 2 * log t ^ 5 / L ^ 2 :=Ñ (Υ L e)
  let d : HasDerivAt (fun t ↦ t ^ 2 * log t ^ 5 / L ^ 2) ((2 * t * log t ^ 5 + 5 * t * log t ^ 4) / L ^ 2) t := by
    let h := ((hasDerivAt_pow 2 t).mul ((ἓ b.ne').pow 5)).div_const (L ^ 2)
    simp only [Pi.pow_apply, Pi.mul_apply] at h; exact Ă h À
  refine ((d.const_add 1).rpow (((ą t).sub_const a).const_mul 5) c).congr_deriv ?_
  dsimp [ὄ, ὾]; rw [rpow_sub_one c.ne']; grind
lemma ι {L a t b : ℝ} (ha : 0 ≤ a) (v : a ≤ 1) (l : exp 32 ≤ t) (h : t ≤ b)
    (hb : b ^ 2 * log b ^ 4 ≤ L ^ 2 / 160) :
    1 ≤ t ∧ 32 ≤ log t ∧ 0 ≤ ὾ L a t ∧ 4 * ὾ L a t ≤ log t - 1 ∧
      4 * ὾ L a t * (1 + 5 * (t ^ 2 * log t ^ 5 / L ^ 2)) ≤ 5 * (t ^ 2 * log t ^ 5 / L ^ 2) * log t := by
  let f : 1 ≤ t := ό (Ñ (œ (32 : ℝ))) l
  set u := log t
  let o : 32 ≤ u := (ἔ À).2 l
  let x : u ≤ log b := ì À h
  let h4 : t ^ 2 * u ^ 4 ≤ b ^ 2 * log b ^ 4 := by
    have : 0 ≤ u :=À
    gcongr
  let m : 0 < t ^ 2 * u ^ 4 := by
    have : 0 < u :=À
    have : 0 < t :=À
    exact Ã
  let w : 0 < L ^ 2 :=À
  set W := t ^ 2 * u ^ 4 / L ^ 2 with q
  let e : 0 ≤ W :=Ã
  let d : W ≤ 1 / 160 := by rw [ü w]; grind
  let k : t ^ 2 * u ^ 5 / L ^ 2 = W * u :=À
  let c : 0 ≤ (2 * t * u ^ 5 + 5 * t * u ^ 4) / L ^ 2 :=Ã
  let p : 0 ≤ W * u := þ e À
  let h1 : 0 ≤ log (1 + W * u) := Ė À
  let h2 : log (1 + W * u) ≤ W * u :=Ñ (é (À: 0 < 1 + W * u))
  let s : (t - a) * ((2 * t * u ^ 5 + 5 * t * u ^ 4) / L ^ 2) / (1 + W * u) ≤ W * (2 * u + 5) :=
    (Û (Ἠ (þ À c) À)
      (Ú (À: t - a ≤ t) c)).trans_eq (by rw [q]; ring)
  set E := ὾ L a t
  let j : 0 ≤ E := by
    have : 0 ≤ (t - a) * ((2 * t * u ^ 5 + 5 * t * u ^ 4) / L ^ 2) / (1 + W * u) :=
      Ē (þ À c) À
    change 0 ≤ 5 * log (1 + t ^ 2 * u ^ 5 / L ^ 2) + 5 * (t - a) * _ / (1 + t ^ 2 * u ^ 5 / L ^ 2)
    rw [k, Ζ 5, ᾝ]; grind
  let g : 4 * E ≤ W * (60 * u + 100) := by
    change 4 * (5 * log (1 + t ^ 2 * u ^ 5 / L ^ 2) + 5 * (t - a) * _ / (1 + t ^ 2 * u ^ 5 / L ^ 2)) ≤ _
    rw [k, Ζ 5 (t - a), ᾝ]; grind
  let n := Ø (Ú d (À: 0 ≤ u)) e
  let r := Ú d (À: 0 ≤ 60 * u + 100)
  refine ⟨f, o, j, by grind, ?_⟩
  rw [k]
  exact Û (Ú g À) Â
lemma Ņ {s : ℝ} (a : 1 ≤ s) (y : ℝ) : 0 < č s y :=
  İ (Ñ (Υ (log y) a)) _
lemma Ω {t : ℝ} (ht : exp 32 ≤ t) : 4 < t := by
  exact Ñ (œ (32 : ℝ))
lemma ῰k (r : ℕ) {y s b : ℝ} (v : exp 32 ≤ s) (n : s ≤ b)
    (J : b ^ 2 * log b ^ 4 ≤ log y ^ 2 / 160) :
    ∫ t in s..b, (1 + t ^ 2 * log t ^ 5 / log y ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) * t /
      (t - 1) ^ 2 < č s y * Ō (r + 1) s := by
  set L := log y
  let A := Ω v
  let h5 : (5 + (-1 : ℝ) ^ r) / 2 ≤ 3 := by
    rcases Ἰ r with w | w <;> rw [w.neg_one_pow] <;> grind
  set τ : ℝ → ℝ := fun t ↦ č t y * Ō (r + 1) t
  let hδg : ∀ t, č t y = ὄ L 0 t := fun t ↦ by dsimp [č, ὄ, L]; rw [ὓ]
  let hτd : ∀ t, 3 < t → HasDerivAt τ (ὄ L 0 t * ὾ L 0 t * Ō (r + 1) t +
      ὄ L 0 t * -(Ō r (t - 1) * t / (t - 1) ^ 2)) t := fun t e ↦ by
    let h := (἗ L 0 (À: 1 ≤ t)).mul (ϻ r À)
    rwa [show ὄ L 0 * Ō (r + 1) = τ from funext fun u ↦ by dsimp [τ, Pi.mul_apply]; rw [hδg]] at h
  let p : ContinuousOn (fun t ↦ ὄ L 1 t * Ō r (t - 1) * t / (t - 1) ^ 2) (Icc s b) :=
    Ź fun t e ↦
      ((((἗ L 1 À).continuousAt.mul
        ((ş (ᾏ r)).comp (ş (ä 1)))).mul
        ώ).div ((ş (ä 1)).pow 2) (Ϲ 2 À))
  let H := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun t ↦ -τ t) n
    (Ź fun t e ↦ (hτd t À).continuousAt.neg)
    (fun t e ↦ (hτd t À).neg.hasDerivWithinAt) p.integrableOn_Icc ?_
  · let hτb : 0 < τ b := ὗ (Ņ À y) (Μ _ _)
    simpa [τ, ὄ] using (À: (∫ t in s..b, ὄ L 1 t * Ō r (t - 1) * t / (t - 1) ^ 2) < τ s)
  intro t e
  obtain ⟨m, D, o, -, l⟩ := ι ø ᾇ (Û v e.1.le) e.2.le J
  set x := t ^ 2 * log t ^ 5 / L ^ 2; set E := ὾ L 0 t
  set K := Ō r (t - 1) * t / (t - 1) ^ 2 with q; set G := Ō (r + 1) t
  let z := Υ L m
  let k : 0 < K := ϥ (ὗ (Μ r _) À) (sq_pos_of_pos À)
  let C : G * log t < 4 * K := by
    let h := Ϛ r (À: 2 ≤ t)
    rw [ὑ (ὗ (Μ r _) À)] at h
    rw [q, ἒ, lt_div_iff₀ (Ó (e.1))]; grind
  let f : 0 < 1 + 5 * x :=À
  let F : E * G * (1 + 5 * x) ≤ 5 * x * K := by
    apply le_of_mul_le_mul_left (a := log t) _ À
    let h1 := Ú (Ø C.le o) f.le
    let h2 := Ú l k.le; grind
  let c : K / (1 + x) ^ 5 ≤ K - E * G :=
    (Ε k.le f (one_add_mul_le_pow À 5)).trans ((ü f).2 À)
  let B : 0 < (1 + x) ^ (5 * t) := İ À _
  let j : ὄ L 1 t = (1 + x) ^ (5 * t) / (1 + x) ^ 5 := by
    dsimp [ὄ]; rw [show 5 * (t - 1) = 5 * t - 5 by ring, rpow_sub À]; norm_cast
  show ὄ L 1 t * Ō r (t - 1) * t / (t - 1) ^ 2 ≤ -(ὄ L 0 t * E * G + ὄ L 0 t * -K)
  rw [j]; change _ ≤ -((1 + x) ^ (5 * (t - 0)) * E * G + (1 + x) ^ (5 * (t - 0)) * -K)
  simp only [ὓ]
  exact ö (show _ = (1 + x) ^ (5 * t) * (K / (1 + x) ^ 5) by rw [q]; ring) <|
    (Ø c B.le).trans_eq Ä
lemma Χ : AntitoneOn (fun t : ℝ => t ^ 2 / (t - 1) ^ 2) (Ioi 1) := by
  intro u hu v hv c
  let b : 0 < u - 1 :=À
  let a : 0 < v - 1 :=À
  let h : v / (v - 1) ≤ u / (u - 1) := (Ŋ a b).2 À
  simpa [← div_pow] using Ľ (Ē À a.le) h 2
lemma ϛ {f g : ℝ → ℝ} {S : Set ℝ} (c : AntitoneOn f S)
    (d : AntitoneOn g S) (a : ∀ t ∈ S, 0 ≤ f t) (b : ∀ t ∈ S, 0 ≤ g t) :
    AntitoneOn (fun t => f t * g t) S := fun u hu v hv huv =>
  ķ (c hu hv huv) (d hu hv huv) (b v hv) (a u hu)
lemma Ὄ (r : ℕ) {L s b : ℝ} (l : exp 32 ≤ s)
    (p : b ^ 2 * log b ^ 4 ≤ L ^ 2 / 160) :
    AntitoneOn (fun t => (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) *
      (t ^ 2 / (t - 1) ^ 2)) (Icc s b) := by
  let j : ∀ t ∈ Icc s b, 4 < t := fun t ht ↦ Ω (Û l ht.1)
  let h5 : (5 + (-1 : ℝ) ^ (r + 1)) / 2 ≤ 3 := by
    rcases Ἰ (r + 1) with k | k <;> rw [k.neg_one_pow] <;> grind
  let g : ∀ t ∈ Icc s b, HasDerivAt (fun t ↦ ὄ L 1 t * Ō r (t - 1))
      (ὄ L 1 t * (὾ L 1 t * Ō r (t - 1) - Ō (r + 1) (t - 2) * (t - 1) / (t - 2) ^ 2)) t := fun t ht ↦ by
    let n := ἗ L 1 (À: 1 ≤ t)
    let f := ϻ (r + 1) (t := t - 1) À
    rw [Ὤ, show t - 1 - 1 = t - 2 by ring] at f
    exact Ă (n.mul (f.comp_sub_const t 1)) Ä
  let hψ : AntitoneOn (fun t ↦ ὄ L 1 t * Ō r (t - 1)) (Icc s b) :=
    ᾜ (convex_Icc s b)
      (Ź fun t ht ↦ (g t ht).continuousAt)
      (fun t ht ↦ (g t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ by
        let a := interior_subset ht
        obtain ⟨d, -, -, hE, -⟩ := ι ᾇ ø (Û l a.1) a.2 p
        let m := j t a
        let o : log t - 1 ≤ log (t - 1) := by
          let c : 0 < t - 1 :=À
          let h := é (ϥ (À: (0 : ℝ) < t) c)
          rw [Ť À c.ne'] at h
          have : t / (t - 1) - 1 ≤ 1 := by rw [div_sub_one c.ne', ϴ c]; grind
          grind
        let hG : Ō r (t - 1) * log (t - 1) ≤ 4 * (Ō (r + 1) (t - 2) * (t - 1) / (t - 2) ^ 2) := by
          let h := Ϛ (r + 1) (t := t - 1) À
          rw [Ὤ, show t - 1 - 1 = t - 2 by ring, ὑ (ὗ (Μ _ _) À)] at h
          rw [ἒ, ÿ Â]; exact Á
        let e : 0 ≤ ὄ L 1 t := (İ (Ñ (Υ L d)) _).le
        exact χ e (sub_nonpos.2 (Ó (Μ r (t - 1))))
  exact ϛ hψ (Χ.mono fun t ht ↦ show (1 : ℝ) < t by grind)
    (fun t ht ↦ þ (İ (by linarith [Υ L (Ñ (j t ht): (1 : ℝ) ≤ t)]) _).le (Μ _ _).le)
    (fun t _ ↦ by positivity)
lemma Ĉ : Tendsto (fun y : ℝ => log (log (3 * y))) atTop atTop :=
  Ī.comp (Ī.comp (tendsto_id.const_mul_atTop À))
lemma ᾗ : Tendsto Ű atTop atTop := by
  let d : Tendsto (fun y ↦ log (3 * y)) atTop atTop :=
    Ī.comp (tendsto_id.const_mul_atTop À)
  let e := (isLittleO_log_rpow_rpow_atTop (11 / 5 : ℝ) (À: (0 : ℝ) < 1 / 2)).bound Ϥ
  let a : ∀ᶠ y in atTop, log (3 * y) ^ (1 / 2 : ℝ) / 2 ≤ Ű y := by
    filter_upwards [d.eventually e, d.eventually (í (exp 1)),
      d.eventually (í (2 * log 3)), ζ 1] with y h1 h2 h3 hy
    simp only [ᾥ] at h1 h2 h3
    let b : 0 < log (3 * y) :=Ñ (Ď 1)
    let hℓ : 1 ≤ log (log (3 * y)) := (ἔ b).2 h2
    rw [š (rpow_nonneg À _), š (rpow_nonneg b.le _)] at h1
    rw [Ű, show log y = log (3 * y) - log 3 by rw [ś À À]; ring,
      ÿ (İ À _)]
    let c : log (3 * y) ^ (1 / 2 : ℝ) * log (3 * y) ^ (1 / 2 : ℝ) = log (3 * y) := by
      rw [← rpow_add b]; exact Ç
    exact Û (Ø h1 Ã) <|
      (by rw [Ŏ, c] : _ = log (3 * y) / 2).trans_le À
  exact tendsto_atTop_mono' atTop a
    (((ᾲ (À: (0 : ℝ) < 1 / 2)).comp d).atTop_div_const ϣ)
lemma Ν : ∃ k : ℝ, ∀ y ≥ k, 1 < y ∧ exp 32 ≤ Ű y ∧
    Ű y ^ 2 * log (Ű y) ^ 4 ≤ log y ^ 2 / 160 ∧ 2 ≤ y ^ (1 / Ű y) := by
  let a : ∀ᶠ y in atTop, log (log (3 * y)) ^ (-(2 / 5 : ℝ)) ≤ 1 / 160 :=
    ((tendsto_rpow_neg_atTop (À: (0 : ℝ) < 2 / 5)).comp
      Ĉ).eventually (ᾳ À)
  obtain ⟨k, f⟩ := Ŝ.1 (a.and ((ᾗ.eventually
    (í (exp 32))).and ((Ĉ.eventually
      (í 1)).and (ζ 1))))
  refine ⟨k, fun y hy ↦ ?_⟩
  obtain ⟨o, m, p, n⟩ := f y hy
  set ℓ := log (log (3 * y)); set L := log y
  let b : 0 < L := Č n
  let hℓ0 : 0 < ℓ :=À
  let hξ1 : 1 ≤ Ű y := ό (Ñ (œ (32 : ℝ))) m
  let l : 1 ≤ ℓ ^ (11 / 5 : ℝ) := one_le_rpow p À
  refine ⟨n, m, ?_, ?_⟩
  · let d : L ≤ log (3 * y) := by rw [ś À À]; linarith [Ė (À: (1 : ℝ) ≤ 3)]
    let cξ : log (Ű y) ≤ ℓ := ì À (Û (Ἠ b.le l) d)
    let cξ0 : 0 ≤ log (Ű y) := Ė hξ1
    let g : Ű y ^ 2 / L ^ 2 = (ℓ ^ (22 / 5 : ℝ))⁻¹ := by
      let j : (ℓ ^ (11 / 5 : ℝ)) ^ 2 = ℓ ^ (22 / 5 : ℝ) := by rw [← Ἴ, ← rpow_mul hℓ0.le]; grind
      change (L / ℓ ^ (11 / 5 : ℝ)) ^ 2 / L ^ 2 = _; rw [div_pow, j]; field_simp [b.ne']
    let e : Ű y ^ 2 * log (Ű y) ^ 4 / L ^ 2 ≤ ℓ ^ (-(2 / 5 : ℝ)) := by
      calc _ = log (Ű y) ^ 4 * (Ű y ^ 2 / L ^ 2) := by ring
        _ ≤ ℓ ^ 4 * (ℓ ^ (22 / 5 : ℝ))⁻¹ := by rw [g]; gcongr
        _ = ℓ ^ (-(2 / 5 : ℝ)) := by rw [← Ἴ, ← rpow_neg hℓ0.le, ← rpow_add hℓ0]; grind
    have := Û e o
    rwa [ü Ã, Ŏ, ᾥ] at this
  · rw [ũ À, Ű, mul_one_div, ὸ b.ne']
    exact Û (Ñ (exp_one_gt_d9): (2 : ℝ) ≤ exp 1) (ģ.2 l)
end
section
open Real Filter Asymptotics Topology MeasureTheory Finset intervalIntegral
open scoped Chebyshev
def Ġ : Prop :=
  ∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
    (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))
def ΢κ : ℝ := by
  classical
  exact min (if h : Ġ then h.choose else 1) (1 / 2)
lemma ΢κ_pos : 0 < ΢κ := by
  classical
  unfold ΢κ; refine lt_min ?_ À
  split_ifs with h
  · exact h.choose_spec.1
  · exact Ϥ
def ù (x : ℝ) : ℝ := exp (-΢κ * √(log x))
lemma ġ (x : ℝ) : 0 < ù x := Ď _
lemma ὿ (x : ℝ) : 0 ≤ ù x := (ġ x).le
lemma ᾀ (x : ℝ) : ù x ≤ 1 :=
  exp_le_one_iff.2 (by rw [Ἶ]; exact ᾢ.2 (þ ΢κ_pos.le (ῇ _)))
lemma ž {x y : ℝ} (b : 0 < x) (a : x ≤ y) : ù y ≤ ù x :=
  ģ.2 (by rw [Ἶ, Ἶ, neg_le_neg_iff]; exact Ø (sqrt_le_sqrt (ì b a)) ΢κ_pos.le)
lemma Ἲ : Tendsto ù atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_sqrt_atTop.comp Ī).const_mul_atTop_of_neg (neg_lt_zero.2 ΢κ_pos))
lemma Ὅ {x : ℝ} (c : 2 ≤ x) : x⁻¹ ≤ ù x := by
  let a : 0 < x :=À
  let hL : 1 / 4 ≤ log x :=Ò (ϳ) (ì Ç c)
  let hs : 1 / 2 ≤ √(log x) := (le_sqrt À À).2 À
  rw [← ť (inv_pos.2 a), ù, log_inv]
  refine ģ.2 ?_
  let hκ : ΢κ ≤ 1 / 2 := by classical unfold ΢κ; exact Ἁ _ _
  let b : ΢κ * √(log x) ≤ √(log x) * √(log x) :=Ó (ῇ (log x))
  rw [ὕ À] at b; grind
lemma ᾁ (a : Ġ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 2, |Chebyshev.theta x - x| ≤ C * x * ù x := by
  classical
  let hκc : ΢κ ≤ a.choose := by unfold ΢κ; rw [dif_pos a]; exact min_le_left _ _
  let hκh : ΢κ ≤ 1 / 2 := by unfold ΢κ; exact Ἁ _ _
  obtain ⟨l, n⟩ := isBigO_iff.1 a.choose_spec.2
  obtain ⟨X, z⟩ := Ŝ.1 n
  set C := max l 0; set f := max (max X 1) 2
  refine ⟨max (C + 24) (ù f)⁻¹, Û (Û (ð l 0) (À: C ≤ C + 24)) (ē _ _), fun x hx ↦ ?_⟩
  let b : 0 < x :=À
  let hE := ġ x
  rcases Ἑ f x with e | e
  · let g : 1 ≤ x := by grind
    let h := z x (Û (ē X 1) (Û (ē _ 2) e))
    simp only [Pi.sub_apply, id, norm_eq_abs, norm_mul, ᾣ b, abs_exp] at h
    let j : exp (-a.choose * log x ^ ((1 : ℝ) / 2)) ≤ ù x := by
      rw [ù, ← sqrt_eq_rpow]
      exact ģ.2 (by rw [Ἶ, Ἶ, neg_le_neg_iff]; exact Ú hκc (ῇ _))
    let s : |Chebyshev.psi x - x| ≤ C * x * ù x :=
      (Û h (Ú (ē l 0) Ã)).trans <|
        (Ø (Ø j b.le) (ð l 0)).trans_eq Ä
    let v : √x * log x ≤ 12 * x * ù x := by
      set L := log x with d
      let y := Ė g
      let q : √x = exp (L / 2) := (sqrt_eq_iff_mul_self_eq b.le (Ď _).le).2 (by rw [← Ħ, add_halves, d, ť b])
      let p : x = exp (L / 2) * exp (L / 2) :=À
      let w : L ≤ 4 * exp (L / 4) :=Ñ (œ (L / 4))
      let t : ΢κ * √L ≤ L / 4 + 1 / 4 := by nlinarith [ῇ L, ὕ y, ἕ (√L - 1)]
      let k : exp (΢κ * √L) ≤ 3 * exp (L / 4) :=
        (ģ.2 t).trans <| ö (Ħ _ _) <|
          (Ø (Û (ģ.2 (Ç: (1 / 4 : ℝ) ≤ 1)) (Ñ (Η))) (Ď _).le).trans_eq (Ϩ _ _)
      let r : L * exp (΢κ * √L) ≤ 12 * exp (L / 2) :=
        (ķ w k (Ď _).le À).trans_eq (by rw [show 4 * exp (L / 4) * (3 * exp (L / 4)) = 12 * (exp (L / 4) * exp (L / 4)) by ring, ← Ħ]; ring_nf)
      let o : ù x * exp (΢κ * √L) = 1 := by rw [ù, ← Ħ, ← d]; simp
      exact (show √x * L = √x * ù x * (L * exp (΢κ * √L)) by
        rw [show √x * ù x * (L * exp (΢κ * √L)) = √x * L * (ù x * exp (΢κ * √L)) by ring, o, mul_one]).trans_le <|
        (Ø r Ã).trans_eq (by rw [q, p]; ring)
    let t := Chebyshev.psi_sub_theta_le (x := x) g
    let k := Chebyshev.theta_le_psi x
    let u : |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
      rw [ύ]; constructor <;> grind
    exact Û (Û u (À: _ ≤ (C + 24) * x * ù x)) (by gcongr; exact ē _ _)
  · let m : log 4 < 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ἧ]; push_cast; linarith [ϲ]
    let k : |Chebyshev.theta x - x| ≤ x := ύ.2 ⟨by linarith [Chebyshev.theta_nonneg x], by nlinarith [Chebyshev.theta_le_log4_mul_x b.le]⟩
    let r := ž b e.le
    exact Û (å k (by have := (ġ f).ne'; field_simp : x = (ù f)⁻¹ * x * ù f)) <|
      (Ø r (by have := ġ f; positivity)).trans (by gcongr; exact ð _ _)
lemma ο {T g : ℝ → ℝ} {a : ℝ}
    (h : ∀ x y, a ≤ x → x ≤ y → |T y - T x| ≤ g x) (f : Tendsto g atTop (𝓝 0)) :
    ∃ c, ∀ x ≥ a, |T x - c| ≤ g x := by
  set u : ℕ → ℝ := fun n ↦ T (a + n)
  let k : CauchySeq u := Metric.cauchySeq_iff'.2 fun ε hε ↦ by
    obtain ⟨X, j⟩ := Ŝ.1 (f.eventually (eventually_lt_nhds hε))
    obtain ⟨N, e⟩ := exists_nat_ge (X - a)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    let b : (N : ℝ) ≤ n :=Ð (hn)
    exact (h _ _ È À).trans_lt (j _ À)
  obtain ⟨c, d⟩ := cauchySeq_tendsto_of_complete k
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [abs_sub_comm]
  refine le_of_tendsto (d.sub_const _).abs ?_
  obtain ⟨N, e⟩ := exists_nat_ge (x - a)
  filter_upwards [í N] with n hn
  let b : (N : ℝ) ≤ n :=Ð (hn)
  exact h x (a + n) hx À
def S (x : ℝ) : ℝ := ∑ p ∈ Ý (⌊x⌋₊ + 1), (p : ℝ)⁻¹
lemma ἣ (x : ℝ) : S x = ∑ k ∈ range (⌊x⌋₊ + 1), if k.Prime then (k : ℝ)⁻¹ else 0 := by
  rw [S, Ý, show ⌈(⌊x⌋₊ : ℝ) + 1⌉₊ = ⌊x⌋₊ + 1 by exact_mod_cast Ὡ _, Nat.primesBelow, Š]
lemma ᾩ (B : Ġ) : ∃ c₅ C : ℝ, ∀ x ≥ 2, |S x - log (log x) - c₅| ≤ C * ù x := by
  obtain ⟨C, J, P⟩ := ᾁ B
  let hκ := ΢κ_pos
  let n : ∀ t : ℝ, 2 ≤ t → 1 / 2 ≤ log t := fun t b ↦Ò (ϳ) (ì Ç b)
  let W : ∀ x y, 2 ≤ x → x ≤ y → |(S y - log (log y)) - (S x - log (log x))| ≤ (4 * C + 12 * C / ΢κ) * ù x := fun x y hx hxy ↦ by
    let j : ∀ t ∈ Set.Icc x y, 1 < t := fun t b ↦À
    let e : ∀ t ∈ Set.Icc x y, HasDerivAt (fun t ↦ (t * log t)⁻¹) (-((log t + 1) / (t * log t) ^ 2)) t := fun t b ↦ by
      let m := j t b
      let u : t ≠ 0 :=À
      exact Ă (((hasDerivAt_id t).mul (ἓ u)).inv (ᾈ u (Č m).ne')) (by simp [u]; ring)
    let s : ContinuousOn (fun t ↦ (log t + 1) / (t * log t) ^ 2) (Set.Icc x y) := by
      let v : ContinuousOn log (Set.Icc x y) := ἦ.mono fun t b ↦Í
      exact ContinuousOn.div Ê Ê fun t b ↦ by
        have := Č (j t b)
        have : 0 < t :=À
        exact Ã
    let d := sum_mul_eq_sub_sub_integral_mul (fun k ↦ if (ϙ k) then log k else 0) (f := fun t ↦ (t * log t)⁻¹)
      À hxy (fun t b ↦ (e t b).differentiableAt)
      (s.neg.integrableOn_Icc.congr_fun (fun t b ↦ ((e t b).deriv).symm) measurableSet_Icc)
    let L : S y - S x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, ((k : ℝ) * log k)⁻¹ * (if (ϙ k) then log k else 0) := by
      rw [ἣ, ἣ, ← sum_Ico_eq_sub _ Ë, ᾿]
      refine ď rfl fun k _ ↦ ?_
      split_ifs with Y
      · have : 0 < log k := Č (Ð (Y.one_lt)); exact Å
      · simp
    let F : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, (if (ϙ k) then log k else 0) = θ t := fun t ↦ by rw [Chebyshev.theta_eq_sum_Icc, Š]
    rw [← L] at d; simp only [F] at d
    rw [ᾃ measurableSet_Ioc (g := fun t ↦ -((log t + 1) / (t * log t) ^ 2) * θ t)
      (fun t b ↦ by rw [(e t (Set.Ioc_subset_Icc_self b)).deriv]), ← ϩ hxy] at d
    let l : ContinuousOn (fun t ↦ (log t + 1) / (t * log t) ^ 2) (Set.uIcc x y) := by rwa [Ā hxy]
    let G := (Chebyshev.theta_mono.intervalIntegrable (μ := volume)).continuousOn_mul l
    let z : IntervalIntegrable (fun t ↦ (log t + 1) / (t * log t) ^ 2 * t) volume x y :=
      (æ (Ĕ.mono (Set.subset_univ _))).continuousOn_mul l
    let p : ∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * (θ t - t) =
        (∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * θ t) - ∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * t := by
      rw [← integral_sub G z]; exact ê fun t _ ↦Ä
    let A : ∫ t in x..y, -((log t + 1) / (t * log t) ^ 2) * θ t = -∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * θ t := by
      rw [← ἴ]; exact ê fun t _ ↦Ä
    let w : ∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * t = (log (log y) - (log y)⁻¹) - (log (log x) - (log x)⁻¹) :=
      Ć (fun t b ↦ by
        let m := j t (by rwa [Ā hxy] at b)
        let u : t ≠ 0 :=À
        let R := (Č m).ne'
        exact Ă (((ἓ u).log R).sub ((ἓ u).inv R)) À) z
    let H : (y * log y)⁻¹ * y = (log y)⁻¹ := by
      have : y ≠ 0 :=À
      exact Å
    let E : (x * log x)⁻¹ * x = (log x)⁻¹ := by
      have : x ≠ 0 :=À
      exact Å
    let K : (S y - log (log y)) - (S x - log (log x)) =
        (y * log y)⁻¹ * (θ y - y) - (x * log x)⁻¹ * (θ x - x) + ∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * (θ t - t) := by
      rw [A] at d; rw [p, w]; linear_combination d - E + H
    rw [K]
    let Z : ∀ t, x ≤ t → |(t * log t)⁻¹ * (θ t - t)| ≤ 2 * C * ù x := fun t hxt ↦ by
      let b := Û hx hxt
      let M : 0 < t :=À
      let Ὲ := n t b; let N := ġ t
      rw [abs_mul, ᾣ (inv_pos.2 Ã)]
      exact Û (å (Ø (P t b) Ã) (Å: _ = C * ù t / log t)) <|
        ((ü À).2 (Ó (þ J N.le): C * ù t ≤ 2 * C * ù t * log t)).trans (by gcongr; exact ž À hxt)
    let q : ContinuousOn (fun t ↦ ù t * (-΢κ * (t⁻¹ / (2 * √(log t))))) (Set.uIcc x y) := by
      rw [Ā hxy]
      let v : ContinuousOn log (Set.Icc x y) := ἦ.mono fun t b ↦Í
      unfold ù
      exact ContinuousOn.mul Ê (ContinuousOn.mul Ê
        (ContinuousOn.div (continuousOn_inv₀.mono fun t b ↦ by simp; grind) Ê
          fun t b ↦ by have := sqrt_pos.2 (Č (j t b)); grind))
    let o := q.intervalIntegrable (μ := volume)
    let r : ∫ t in x..y, -(12 * C / ΢κ) * (ù t * (-΢κ * (t⁻¹ / (2 * √(log t))))) = 12 * C / ΢κ * (ù x - ù y) := by
      rw [ĉ, Ć (f := ù) (fun t b ↦ by
        let m := j t (by rwa [Ā hxy] at b)
        exact (((ἓ À).sqrt (Č m).ne').const_mul (-΢κ)).exp) o]; ring
    let Q : |∫ t in x..y, (log t + 1) / (t * log t) ^ 2 * (θ t - t)| ≤ 12 * C / ΢κ * ù x := by
      rw [← norm_eq_abs]
      refine (norm_integral_le_of_norm_le hxy (ae_of_all _ fun t b ↦ ?_) (o.const_mul (-(12 * C / ΢κ)))).trans ?_
      · rw [norm_eq_abs]
        let D : 2 ≤ t :=À
        let M : 0 < t :=À
        let Ὲ := n t D
        let hs : 1 / 2 ≤ √(log t) := (le_sqrt À À).2 À
        let X : 0 < √(log t) :=À
        let U := ὕ (À: 0 ≤ log t)
        let N := ġ t
        rw [abs_mul, ᾞ Ã]
        let Έ : (log t + 1) * √(log t) ≤ 6 * log t ^ 2 :=Â
        exact Û (å (Ø (P t D) Ã) (Å: _ = C * ù t * ((log t + 1) / (t * log t ^ 2)))) <|
          (Ø ((Ŋ Ã Ã).2
            (Â: (log t + 1) * (t * √(log t)) ≤ 6 * (t * log t ^ 2))) Ã).trans_eq Å
      · rw [r]
        have := ġ y
        have : 0 ≤ 12 * C / ΢κ :=Ã
        exact Â
    exact ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)).trans À
  obtain ⟨c, V⟩ := ο (T := fun x ↦ S x - log (log x))
    (g := fun x ↦ (4 * C + 12 * C / ΢κ) * ù x) (a := 2) W (by simpa using Ἲ.const_mul _)
  exact ⟨c, 4 * C + 12 * C / ΢κ, V⟩
lemma ὧ (p : ℕ) : 1 - (p : ℝ)⁻¹ ≤ 1 := by simp_all
def ϧ (z : ℝ) : ℝ := ∑ p ∈ Ý z, (p : ℝ)⁻¹
lemma ά {z : ℝ} (k : 0 < z) : 0 ≤ S z - ϧ z ∧ S z - ϧ z ≤ z⁻¹ := by
  let j : S z = ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (p : ℝ)⁻¹ := by
    rw [S, Ý, show ⌈(⌊z⌋₊ : ℝ) + 1⌉₊ = ⌊z⌋₊ + 1 by exact_mod_cast Ὡ _]
  let e : Ý z ⊆ Nat.primesBelow (⌊z⌋₊ + 1) := fun p hp ↦ by
    rw [Ý, ű] at hp; rw [ű]
    exact ⟨hp.1.trans_le (Nat.ceil_le_floor_add_one z), hp.2⟩
  rw [j, ϧ, ← sum_sdiff e, add_sub_cancel_right]
  refine ⟨Ἐ fun p _ ↦ by positivity, ?_⟩
  let c : ∀ p ∈ Nat.primesBelow (⌊z⌋₊ + 1) \ Ý z, (p : ℝ) = z ∧ p = ⌊z⌋₊ := fun p hp ↦ by
    rw [η, ű, Ý, ű] at hp
    let g := ἷ.1 hp.1.1
    let f := Nat.ceil_le.1 (by by_contra h; exact hp.2 ⟨Nat.lt_of_not_le h, hp.1.2⟩)
    exact ⟨ᾉ ((ῆ k.le).1 g) f, ᾉ g (Nat.floor_le_of_le f)⟩
  let d : (Nat.primesBelow (⌊z⌋₊ + 1) \ Ý z).card ≤ 1 :=
    card_le_one.2 fun a ha b hb ↦ (c a ha).2.trans (c b hb).2.symm
  rw [ď rfl fun p hp ↦ by rw [(c p hp).1], sum_const, nsmul_eq_mul]
  exact å (Ú (Ð (d)) Ã) (ᾥ _)
lemma ῰l (o : Ġ) : ∃ cR > 0, ∃ C, ∀ z ≥ 2, |R z * log z - cR| ≤ C * ù z := by
  obtain ⟨c₅, C, s⟩ := ᾩ o
  let F := Δ (Û (ι _) (s 2 ø)) (ġ 2)
  let c : ∀ {p : ℕ}, (ϙ p) → 0 < 1 - (p : ℝ)⁻¹ := fun hp ↦ ţ.2 (ἥ (Ð (hp.one_lt)))
  let b : ∀ {z w : ℝ}, z ≤ w → Ý z ⊆ Ý w := fun hzw p hp ↦ by
    rw [ó] at hp ⊢; exact ⟨hp.1, hp.2.trans_le hzw⟩
  let y : ∀ z w, 2 ≤ z → z ≤ w → |(log (R w) + log (log w)) - (log (R z) + log (log z))| ≤ (2 * C + 4) * ù z := fun z w hz hzw ↦ by
    let P := Û hz hzw
    set D := Ý w \ Ý z
    let K : log (R w) - log (R z) = ∑ p ∈ D, log (1 - (p : ℝ)⁻¹) := by
      let l : R w = R z * ∏ p ∈ D, (1 - (p : ℝ)⁻¹) := by rw [R, R, Ϩ, prod_sdiff (b hzw)]
      rw [l, ś (῰c z).ne' (prod_pos fun p hp ↦ c (ó.1 (η.1 hp).1).1).ne',
        log_prod fun p hp ↦ (c (ó.1 (η.1 hp).1).1).ne']; ring
    let G : ϧ w - ϧ z = ∑ p ∈ D, (p : ℝ)⁻¹ := by rw [ϧ, ϧ, ← sum_sdiff (b hzw)]; ring
    let u : |∑ p ∈ D, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)| ≤ 2 * z⁻¹ := by
      let f := Û hz (ϟ z)
      let e : D ⊆ Ico ⌈z⌉₊ ⌈w⌉₊ := fun p hp ↦ by
        rw [η, Ý, Ý, ű, ű] at hp
        exact Finset.mem_Ico.2 ⟨ᾭ.1 fun h ↦ hp.2 ⟨h, hp.1.2⟩, hp.1.1⟩
      let k : ∀ M, ⌈z⌉₊ ≤ M → ∑ n ∈ Ico ⌈z⌉₊ M, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) = ((⌈z⌉₊ : ℝ) - 1)⁻¹ - ((M : ℝ) - 1)⁻¹ := fun M hM ↦ by
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; grind
      let j : ∀ p : ℝ, 2 ≤ p → |log (1 - p⁻¹) + p⁻¹| ≤ (p - 1)⁻¹ - p⁻¹ := fun p hp ↦ by
        let v : 0 < 1 - p⁻¹ := ţ.2 (ἥ À)
        let E : log (1 - p⁻¹) ≤ -p⁻¹ :=Ñ (é v)
        let q := é (inv_pos.2 v); rw [log_inv] at q
        let Q : (1 - p⁻¹)⁻¹ - 1 = (p - 1)⁻¹ := by
          have : p - 1 ≠ 0 :=À
          grind
        rw [abs_of_nonpos À]; grind
      calc |∑ p ∈ D, (log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹)|
          ≤ ∑ p ∈ D, |log (1 - (p : ℝ)⁻¹) + (p : ℝ)⁻¹| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ D, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) := Ĭ fun p hp ↦ j p (Û f (by exact_mod_cast (Finset.mem_Ico.1 (e hp)).1))
        _ ≤ ∑ n ∈ Ico ⌈z⌉₊ ⌈w⌉₊, (((n : ℝ) - 1)⁻¹ - (n : ℝ)⁻¹) :=
            đ e fun n hn _ ↦ Α.2 (ᾋ (by have : (2 : ℝ) ≤ n := Û f (by exact_mod_cast (Finset.mem_Ico.1 hn).1); grind) À)
        _ = ((⌈z⌉₊ : ℝ) - 1)⁻¹ - ((⌈w⌉₊ : ℝ) - 1)⁻¹ := k ⌈w⌉₊ (Nat.ceil_mono hzw)
        _ ≤ (z - 1)⁻¹ := by
            have : (2 : ℝ) ≤ ⌈w⌉₊ := Û f (Ð (Nat.ceil_mono hzw))
            have : 0 ≤ ((⌈w⌉₊ : ℝ) - 1)⁻¹ := inv_nonneg.2 À
            exact Ñ (ᾋ (À: 0 < z - 1) (Ñ (ϟ z): z - 1 ≤ (⌈z⌉₊ : ℝ) - 1))
        _ ≤ 2 * z⁻¹ := by rw [← ĸ, inv_eq_one_div, Ŋ À À]; grind
    rw [ί, ← K, ← G] at u
    let h2 := ά (z := z) À; let h3 := ά (z := w) À
    let N := s z hz; let x := s w P; let hE := ž À hzw
    let B := Ὅ hz; let J : w⁻¹ ≤ z⁻¹ := ᾋ À hzw
    rw [ύ] at u N x ⊢; constructor <;> nlinarith
  obtain ⟨L, H⟩ := ο (T := fun z ↦ log (R z) + log (log z))
    (g := fun z ↦ (2 * C + 4) * ù z) (a := 2) y (by simpa using Ἲ.const_mul _)
  refine ⟨exp L, Ď L, exp L * ((2 * C + 4) * exp (2 * C + 4)), fun z hz ↦ ?_⟩
  let t : R z * log z = exp (log (R z) + log (log z)) := by rw [Ħ, ť (῰c z), ť (Č À)]
  let A := H z hz
  let r : |log (R z) + log (log z) - L| ≤ 2 * C + 4 :=Ó (ᾀ z)
  let m : ∀ d : ℝ, |exp d - 1| ≤ |d| * exp |d| := fun d ↦ by
    rcases ě 0 d with h | h
    · rw [ᾞ h, ᾞ (Ñ (œ d))]
      have : exp d * exp (-d) = 1 := by rw [← Ħ]; simp
      nlinarith [œ (-d), Ď d]
    · rw [abs_of_nonpos h, abs_of_nonpos (Ñ (exp_le_one_iff.2 h))]
      nlinarith [œ d, one_le_exp_iff.2 (À: 0 ≤ -d)]
  rw [t, show exp (log (R z) + log (log z)) - exp L = exp L * (exp (log (R z) + log (log z) - L) - 1) by rw [mul_sub, ← Ħ]; ring_nf,
    abs_mul, ᾣ (Ď L)]
  exact Û (Ø (m _) (Ď L).le) <|
    (Ø (ķ A (ģ.2 r) (Ď _).le (by have := ġ z; positivity)) (Ď L).le).trans_eq Ä
lemma ὅ (N : Ġ) : ∃ C, 0 ≤ C ∧ ∀ (b : ℝ → ℝ) (A B : ℝ), 2 ≤ B →
    B ≤ A → MonotoneOn b (Set.Icc B A) → (∀ x ∈ Set.Icc B A, 0 ≤ b x) →
    ∑ p ∈ (Ý A).filter (fun p : ℕ ↦ B ≤ p), b p / p ≤ (∫ x in B..A, b x / (x * log x)) + C * b A * ù B := by
  obtain ⟨Ή, C, Ὲ⟩ := ᾩ N
  let W := Δ (Û (ι _) (Ὲ 2 ø)) (ġ 2)
  refine ⟨3 + 2 * C, by grind, fun b A B hB hBA hb hb0 ↦ ?_⟩
  set n := ⌊A⌋₊ - ⌊B⌋₊ + 1; set a : ℕ → ℝ := fun j ↦ max B (min ((⌊B⌋₊ + j : ℕ) : ℝ) A); set F : ℝ → ℝ := fun x ↦ log (log x) + Ή
  let V : Monotone a := fun _ _ _ ↦ by dsimp [a]; gcongr
  let H : a 0 = B := ï (Û (min_le_left _ _) (by simpa using ᾼ (À: 0 ≤ B)))
  let G : a n = A := by
    have : ⌊B⌋₊ + n = ⌊A⌋₊ + 1 := by have := Nat.floor_le_floor (a := B) hBA; omega
    dsimp [a]; rw [this, ὰ (by push_cast; exact (Ἦ A).le), ę hBA]
  let Y : ∀ j, 2 ≤ a j := fun j ↦ Û hB (ē _ _)
  let d : ∀ j ≤ n, a j ∈ Set.Icc B A := fun j c ↦ ⟨H ▸ V (Nat.zero_le j), G ▸ V c⟩
  let l : ∀ j < n, Set.Icc (a j) (a (j + 1)) ⊆ Set.Icc B A := fun j c x hx ↦ ⟨(d j c.le).1.trans hx.1, hx.2.trans (d (j + 1) c).2⟩
  let o : ∀ j, a j ≤ a (j + 1) := fun j ↦ V (Nat.le_succ j)
  let hβ : ∀ j < n, b (a j) ≤ b (a (j + 1)) := fun j c ↦ hb (d j c.le) (d (j + 1) c) (o j)
  let M : ContinuousOn (fun x ↦ (x * log x)⁻¹) (Set.Icc B A) :=
    ContinuousOn.inv₀ (ContinuousOn.mul Ĕ (ἦ.mono fun x hx ↦ by simp; linarith [hx.1])) fun x hx ↦ by have : 0 < x := (Ñ (hx.1)); have := Č (Ñ (hx.1): 1 < x); exact Ã
  let q : ∀ j < n, IntervalIntegrable (fun x ↦ (x * log x)⁻¹) volume (a j) (a (j + 1)) := fun j c ↦
    (æ (M.mono (by rw [Ā (o j)]; exact l j c)))
  let w : ∀ j < n, IntervalIntegrable (fun x ↦ b x * (x * log x)⁻¹) volume (a j) (a (j + 1)) := fun j c ↦
    (hb.mono (by rw [Ā (o j)]; exact l j c)).intervalIntegrable.mul_continuousOn (M.mono (by rw [Ā (o j)]; exact l j c))
  let J : ∀ j < n, ∫ x in a j..a (j + 1), (x * log x)⁻¹ = F (a (j + 1)) - F (a j) := fun j c ↦ by
    rw [Ć (f := fun x ↦ log (log x)) (fun x hx ↦ by
      rw [Ā (o j)] at hx
      exact Ă ((ἓ (Ò (Y j) (hx.1))).log (Č (Ò (Y j) (hx.1))).ne') (by rw [mul_inv, ĸ])) (q j c)]
    dsimp [F]; ring
  let hδ : ∀ j < n, F (a (j + 1)) - F (a j) ≤ 2 * ù B := fun j c ↦ by
    rw [← J j c]
    let L : ∀ x ∈ Set.Icc (a j) (a (j + 1)), (x * log x)⁻¹ ≤ 2 * ù B := fun x hx ↦ by
      let K := (d j c.le).1.trans hx.1
      let hL : 1 / 2 ≤ log x :=Ò (ϳ) (ì Ç (Û hB K))
      rw [mul_inv]; exact å (ķ (Û (ᾋ Á K) (Ὅ hB)) ((inv_le_comm₀ Á Ç).2 Á) Ã (὿ _)) (Ϩ _ _)
    let ῌ : a (j + 1) - a j ≤ 1 := by dsimp [a]; push_cast; simp [max_def, min_def]; split_ifs <;> grind
    exact Û (ă (o j) (q j c) Ϻ L) <| by
      rw [ἤ, smul_eq_mul]; exact Ó (ġ B)
  let hε : ∀ j ≤ n, |S (a j) - F (a j)| ≤ C * ù B := fun j _ ↦ by
    dsimp [F]; rw [← sub_sub]; exact Û (Ὲ _ (Y j)) (Ø (ž À (ē _ _)) W)
  let v : ∑ j ∈ range n, b (a (j + 1)) * (S (a (j + 1)) - S (a j)) - ∫ x in B..A, b x * (x * log x)⁻¹ ≤ (2 + 2 * C) * b A * ù B := by
    let t : ∀ j < n, b (a j) * (F (a (j + 1)) - F (a j)) ≤ ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹ := fun j c ↦ by
      rw [← J j c, ← ĉ]
      exact ă (o j) ((q j c).const_mul _) (w j c) fun x hx ↦
        Ú (hb (d j c.le) (l j c hx) hx.1) (by have : 0 < x := (Ñ ((l j c hx).1)); have := Č (Ñ ((l j c hx).1): 1 < x); positivity)
    rw [← H, ← G, ← intervalIntegral.sum_integral_adjacent_intervals w,
      show ∑ j ∈ range n, b (a (j + 1)) * (S (a (j + 1)) - S (a j)) - ∑ j ∈ range n, ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹ =
        ∑ j ∈ range n, (b (a (j + 1)) * (F (a (j + 1)) - F (a j)) - ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹) +
        ∑ j ∈ range n, b (a (j + 1)) * ((S (a (j + 1)) - F (a (j + 1))) - (S (a j) - F (a j))) by rw [← ὶ, ← ί]; exact ď rfl fun _ _ ↦ by ring]
    let T : ∑ j ∈ range n, (b (a (j + 1)) * (F (a (j + 1)) - F (a j)) - ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹) ≤ 2 * ù B * b A := by
      let L : ∑ j ∈ range n, (b (a (j + 1)) * (F (a (j + 1)) - F (a j)) - ∫ x in a j..a (j + 1), b x * (x * log x)⁻¹) ≤ ∑ j ∈ range n, (b (a (j + 1)) - b (a j)) * (2 * ù B) :=
        Ĭ fun j c ↦ by let c := mem_range.1 c; linarith [t j c, Ø (hδ j c) (Α.2 (hβ j c))]
      rw [← sum_mul, sum_range_sub (fun j ↦ b (a j)), H, G] at L; nlinarith [hb0 B ⟨ø, hBA⟩, ġ B]
    let Z : ∑ j ∈ range n, b (a (j + 1)) * ((S (a (j + 1)) - F (a (j + 1))) - (S (a j) - F (a j))) ≤ 2 * (C * ù B) * b A := by
      set e : ℕ → ℝ := fun j ↦ S (a j) - F (a j)
      let D : ∀ m, ∑ j ∈ range m, b (a (j + 1)) * (e (j + 1) - e j) = b (a m) * e m - b (a 0) * e 0 - ∑ j ∈ range m, (b (a (j + 1)) - b (a j)) * e j := fun m ↦ by
        induction m with | zero => simp | succ m ih => rw [ᾔ, ᾔ, ih]; ring
      let L : -(∑ j ∈ range n, (b (a (j + 1)) - b (a j)) * e j) ≤ (b A - b B) * (C * ù B) := by
        rw [← ἵ]
        exact (Ĭ (g := fun j ↦ (b (a (j + 1)) - b (a j)) * (C * ù B)) fun j c ↦ by
          let c := mem_range.1 c; nlinarith [ύ.1 (hε j c.le), hβ j c]).trans_eq <| by
            rw [← sum_mul, sum_range_sub (fun j ↦ b (a j)), H, G]
      rw [D n, H, G]; nlinarith [ύ.1 (hε n ø), ύ.1 (hε 0 (Nat.zero_le _)), hb0 A ⟨hBA, ø⟩, hb0 B ⟨ø, hBA⟩]
    rw [H, G]; exact Á
  set P := {p ∈ Ioc ⌊B⌋₊ ⌊A⌋₊ | (ϙ p)}
  let U : ∀ p, p ∈ P ↔ (ϙ p) ∧ B < p ∧ (p : ℝ) ≤ A := fun p ↦ by
    simp [P, mem_filter, mem_Ioc, Nat.floor_lt (À: 0 ≤ B), Nat.le_floor_iff (À: 0 ≤ A)]; tauto
  let r : ∑ j ∈ range n, b (a (j + 1)) * (S (a (j + 1)) - S (a j)) = ∑ p ∈ P, b p / p := by
    let X : ∀ j, ⌊a j⌋₊ = min (⌊B⌋₊ + j) ⌊A⌋₊ := fun j ↦ by
      dsimp [a]; rcases Ἑ ((⌊B⌋₊ + j : ℕ) : ℝ) A with h | h
      · rw [Ϟ h, Ϟ (Nat.le_floor h)]
        rcases Ἑ B ((⌊B⌋₊ + j : ℕ) : ℝ) with Q | Q
        · rw [ę Q, ὔ]
        · rw [ï Q.le]; have := Nat.le_floor Q.le; omega
      · rw [ὰ h.le, ę hBA, ὰ ((ᾊ (α := ℝ)).1 ((ᾼ À).trans_lt h)).le]
    let R : ∀ j, S (a j) = S ((min (⌊B⌋₊ + j) ⌊A⌋₊ : ℕ) : ℝ) := fun j ↦ by rw [ἣ, ἣ, X j, ὔ]
    let u : ∀ k : ℕ, S ((k + 1 : ℕ) : ℝ) - S (k : ℝ) = if (ϙ (k + 1)) then ((k + 1 : ℕ) : ℝ)⁻¹ else 0 := fun k ↦ by
      rw [ἣ, ἣ, ὔ, ὔ, ᾔ]; ring
    rw [show n = (⌊A⌋₊ - ⌊B⌋₊) + 1 from rfl, ᾔ, R, R,
      show min (⌊B⌋₊ + (⌊A⌋₊ - ⌊B⌋₊ + 1)) ⌊A⌋₊ = ⌊A⌋₊ by omega, show min (⌊B⌋₊ + (⌊A⌋₊ - ⌊B⌋₊)) ⌊A⌋₊ = ⌊A⌋₊ by omega,
      sub_self, mul_zero, ᾱ, show P = {p ∈ Ioc ⌊B⌋₊ ⌊A⌋₊ | (ϙ p)} from rfl, Š, ← ᾿,
      sum_Ico_eq_sum_range, show ⌊A⌋₊ + 1 - (⌊B⌋₊ + 1) = ⌊A⌋₊ - ⌊B⌋₊ by omega]
    refine ď rfl fun j c ↦ ?_
    let c := mem_range.1 c
    let Έ : a (j + 1) = ((⌊B⌋₊ + (j + 1) : ℕ) : ℝ) := by
      dsimp [a]; rw [Ϟ ((ῆ À).1 Æ), ę (by have := Ἦ B; push_cast; linarith)]
    rw [R, R, Ϟ Æ, Ϟ Æ, Έ, show ⌊B⌋₊ + (j + 1) = ⌊B⌋₊ + j + 1 by ring, u, show ⌊B⌋₊ + 1 + j = ⌊B⌋₊ + j + 1 by ring]
    split_ifs <;> simp [ĸ]
  rw [r] at v; simp_rw [ĸ (b _)] at v ⊢
  set s := (Ý A).filter (fun p : ℕ ↦ B ≤ p)
  have L : ∑ p ∈ s \ P, b p * (p : ℝ)⁻¹ ≤ b B * B⁻¹ := by
    have z : ∀ p ∈ s \ P, (p : ℝ) = B := fun p hp ↦ by
      rw [η, ë, ó, U] at hp; exact ᾉ (ᾭ.1 fun h ↦ hp.2 ⟨hp.1.1.1, h, hp.1.1.2.le⟩) hp.1.2
    have E : ((s \ P).card : ℝ) ≤ 1 :=Ð ((card_le_one.2 fun x hx y hy ↦ by exact_mod_cast (z x hx).trans (z y hy).symm))
    rw [ď rfl fun p hp ↦ by rw [z p hp], sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (þ (hb0 B ⟨ø, hBA⟩) Ã) E
  have Ὴ : 0 ≤ ∑ p ∈ P \ s, b p * (p : ℝ)⁻¹ :=
    Ἐ fun p hp ↦ þ (hb0 p ⟨((U p).1 (η.1 hp).1).2.1.le, ((U p).1 (η.1 hp).1).2.2⟩) Ã
  let h3 : b B * B⁻¹ ≤ b A * ù B := ķ (hb ⟨ø, hBA⟩ ⟨hBA, ø⟩ hBA) (Ὅ hB) Ã (hb0 A ⟨hBA, ø⟩)
  exact Ñ (sum_sdiff_sub_sum_sdiff (s₁ := P) (s₂ := s) (f := fun p ↦ b p * (p : ℝ)⁻¹))
lemma ᾵ (c : Ġ) : ∃ C, ∀ r : ℕ, 2 ≤ r → (Nat.nth Nat.Prime (r - 1) : ℝ) ≤ C * r * log r := by
  obtain ⟨Cθ, -, hθ⟩ := ᾁ c
  obtain ⟨X, n⟩ := Ŝ.1
    ((by simpa using Ἲ.const_mul Cθ : Tendsto (fun x ↦ Cθ * ù x) atTop (𝓝 0)).eventually (eventually_lt_nhds one_half_pos))
  set K := max X 256
  let hK : 256 ≤ K := ð _ _
  refine ⟨K, fun r hr ↦ ?_⟩
  let d : (2 : ℝ) ≤ r :=Ð (hr)
  let f : 1 / 2 ≤ log r :=Ò (ϳ) (ì Ç d)
  set x := K * r * log r with l
  let k : K ≤ x := by rw [l, Ζ]; exact ή À Â
  let e : 0 < x :=À
  let hθx : x / 2 ≤ Chebyshev.theta x := by
    let m := hθ x À; rw [ύ] at m; exact Ó (n x (Û (ē _ _) k))
  let j : log K ≤ K / 8 := by
    let hs : 16 ≤ √K := (le_sqrt À À).2 À
    let m : log K = 2 * log √K := by rw [log_sqrt À]; ring
    nlinarith [é (sqrt_pos.2 (À: 0 < K)), sq_sqrt (À: 0 ≤ K)]
  let g : log x ≤ K / 8 + 2 * log r := by
    let b : 0 < log r :=À
    rw [l, ś À b.ne', ś À À]
    exact Ñ (é b)
  let hπ : (r : ℝ) ≤ Nat.primeCounting ⌊x⌋₊ := by
    let h2 : (r : ℝ) * (2 * log x) ≤ x := by rw [l]; exact Ó (show 2 * log x ≤ K * log r by nlinarith)
    nlinarith [Chebyshev.theta_le_pi_mul_log' x, Č (À: 1 < x)]
  let a : r - 1 < Nat.count Nat.Prime (⌊x⌋₊ + 1) := by
    have : r ≤ Nat.primeCounting ⌊x⌋₊ :=Ð (hπ)
    simp [Nat.primeCounting, Nat.primeCounting'] at this; omega
  exact Û (by exact_mod_cast ἷ.1 (Nat.nth_lt_of_lt_count a) : (Nat.nth Nat.Prime (r - 1) : ℝ) ≤ ⌊x⌋₊) (ᾼ e.le)
end
section
open Real Set Filter Topology MeasureTheory Finset
lemma Ň {y : ℝ} (a : 0 < y) (γ : ℝ) : log (y ^ (1 / γ)) = log y / γ := by
  rw [log_rpow a]; ring
lemma ό {y : ℝ} {p : ℕ} (b : 0 < y) (a : 1 < p) :
    log (y / p) = log p * (log y / log p - 1) := by
  rw [Ť b.ne' Ã, mul_sub, mul_div_cancel₀ _ (Č (Ð (a))).ne', mul_one]
lemma â {y u v : ℝ} (hy : 1 ≤ y) (hu : 0 < u) (a : u ≤ v) :
    y ^ (1 / v) ≤ y ^ (1 / u) :=Ë
lemma Ἅ (a : Bool) : á a = Ō ((if a then 1 else 0) + 1) := by
  cases a <;> [simp [ż odd_one]; simp [ŭ (⟨1, rfl⟩ : Even 2)]]
lemma ϔ {y s x : ℝ} (b : 1 < y) (c : 0 < s) (d : 0 ≤ x) :
    x < y ^ (1 / max s 3) ↔ x < y ^ (1 / s) ∧ x ^ 3 < y := by
  let a : x < y ^ (1 / (3 : ℝ)) ↔ x ^ 3 < y := by
    rw [one_div, lt_rpow_inv_iff_of_pos d À À]; norm_cast
  rcases ě s 3 with h | h
  · rw [ę h, a]
    exact ⟨fun h' ↦ ⟨(a.2 h').trans_le (â b.le c h), h'⟩, And.right⟩
  · rw [ï h]
    exact ⟨fun h' ↦ ⟨h', a.1 (h'.trans_le (â b.le À h))⟩, And.left⟩
lemma Ο {y α β u : ℝ} (j : 1 < y) (hα : 0 < α) (hαβ : α ≤ β)
    (d : u ∈ Icc (y ^ (1 / β)) (y ^ (1 / α))) : 0 < log u ∧ log y / log u ∈ Icc α β := by
  let b : 0 < y :=À
  let f := Č j; let c := İ b (1 / β)
  let e : log y / β ≤ log u := Ň b β ▸ ì c d.1
  let g : log u ≤ log y / α := Ň b α ▸ ì (c.trans_le d.1) d.2
  let a : 0 < log u := (ϥ f (hα.trans_le hαβ)).trans_le e
  exact ⟨a, (ÿ a).2 (Ñ ((ÿ hα).1 g)),
    (ü a).2 (Ñ ((ü (hα.trans_le hαβ)).1 e))⟩
lemma ὞ (hPNT : Ġ) : ∃ C, 0 ≤ C ∧ ∀ (F : ℝ → ℝ) (y α β : ℝ), 1 < y → 0 < α →
    α ≤ β → 2 ≤ y ^ (1 / β) → AntitoneOn F (Icc α β) → (∀ t ∈ Icc α β, 0 ≤ F t) →
    ∑ p ∈ (Ý (y ^ (1 / α))).filter (fun p : ℕ ↦ y ^ (1 / β) ≤ p), F (log y / log p) / p ≤
      (∫ t in α..β, F t / t) + C * F α * ù (y ^ (1 / β)) := by
  obtain ⟨C, hC0, hC⟩ := ὅ hPNT
  refine ⟨C, hC0, fun F y α β hy hα hαβ hB hF hF0 ↦ ?_⟩
  let hL := Č hy; let hy0 : 0 < y :=Á
  let hmono : MonotoneOn (fun u ↦ F (log y / log u)) (Icc (y ^ (1 / β)) (y ^ (1 / α))) := fun u hu v hv huv ↦
    let ⟨hlu, hmu⟩ := Ο hy hα hαβ hu
    hF (Ο hy hα hαβ hv).2 hmu (Ε hL.le hlu (ì (Ñ (hu.1)) huv))
  let h := hC (fun u ↦ F (log y / log u)) (y ^ (1 / α)) (y ^ (1 / β)) hB
    (â hy.le hα hαβ) hmono (fun u hu ↦ hF0 _ (Ο hy hα hαβ hu).2)
  let hint : ∫ u in y ^ (1 / β)..y ^ (1 / α), F (log y / log u) / (u * log u) = ∫ t in α..β, F t / t := by
    let f : ℝ → ℝ := fun t ↦ exp (log y * t⁻¹)
    let f' : ℝ → ℝ := fun t ↦ exp (log y * t⁻¹) * (log y * -(t ^ 2)⁻¹)
    let hd : ∀ x, 0 < x → HasDerivAt f (f' x) x := fun x hx ↦ ((hasDerivAt_inv hx.ne').const_mul _).exp
    let hc := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := α) (b := β) (f := f) (f' := f')
      (g := fun u ↦ F (log y / log u) / (u * log u))
      (Ź fun x hx ↦ (hd x (by rw [Ā hαβ] at hx; linarith [hx.1])).continuousAt)
      (fun x hx ↦ hd x (by rw [Ϟ hαβ] at hx; linarith [hx.1]))
      (fun x _ ↦ by dsimp [f']; rw [mul_neg]; exact χ (Ď _).le (ᾢ.2 Ã))
    let hfA : ∀ γ, f γ = y ^ (1 / γ) := fun γ ↦ by dsimp [f]; rw [ũ hy0, one_div]
    rw [hfA, hfA, intervalIntegral.integral_symm (y ^ (1 / β)) (y ^ (1 / α))] at hc
    let hg : ∫ x in α..β, ((fun u ↦ F (log y / log u) / (u * log u)) ∘ f) x * f' x = ∫ x in α..β, -(F x / x) :=
      ê fun x _ ↦ by
        simp [Function.comp, f, f', log_exp]
        rw [show log y / (log y * x⁻¹) = x by field_simp]; have := Ď (log y * x⁻¹); exact Å
    rw [hg, ἴ, neg_inj] at hc; exact hc.symm
  rwa [hint, Ň hy0 α, ὸ hL.ne'] at h
lemma ῰m (c : Ġ) : ∃ C, 0 ≤ C ∧ ∀ (M : ℝ → ℝ) (y α β : ℝ), 1 < y → 2 ≤ α → α ≤ β →
    2 ≤ y ^ (1 / β) → AntitoneOn M (Icc (α - 1) (β - 1)) → (∀ t ∈ Icc (α - 1) (β - 1), 0 ≤ M t) →
    ∑ p ∈ (Ý (y ^ (1 / α))).filter (fun p : ℕ => y ^ (1 / β) ≤ p),
        M (log y / log p - 1) / (p * log (y / p)) ≤
      (∫ t in α..β, M (t - 1) / (t - 1)) / log y + C * M (α - 1) * ù (y ^ (1 / β)) / log y := by
  obtain ⟨C, l, n⟩ := ὞ c
  refine ⟨2 * C, by grind, fun M y α β hy hα hαβ hB hM hM0 ↦ ?_⟩
  let f := Č hy; let e : 0 < y :=À
  set F : ℝ → ℝ := fun t ↦ M (t - 1) * (t / (t - 1)) / log y
  let k : AntitoneOn F (Icc α β) := fun u hu v hv huv ↦ ß
    (ķ (hM ⟨by grind, by grind⟩ ⟨by grind, by grind⟩ À)
      ((Ŋ À À).2 À)
      (Ē À À) (hM0 _ ⟨by grind, by grind⟩)) f.le
  let m : ∀ t ∈ Icc α β, 0 ≤ F t := fun t j ↦
    Ē (þ (hM0 _ ⟨by grind, by grind⟩) (Ē À À)) f.le
  let h := n F y α β hy À hαβ hB k m
  have d : ∑ p ∈ (Ý (y ^ (1 / α))).filter (fun p : ℕ ↦ y ^ (1 / β) ≤ p), F (log y / log p) / p =
      ∑ p ∈ (Ý (y ^ (1 / α))).filter (fun p : ℕ ↦ y ^ (1 / β) ≤ p), M (log y / log p - 1) / (p * log (y / p)) :=
    ď rfl fun p hp ↦ by
      rw [ë, ó] at hp
      let a := hp.1.1.one_lt; let g := Č (Ð (a): (1 : ℝ) < p)
      let j : α ≤ log y / log p := (ÿ g).2 (Ñ ((ÿ (Á: 0 < α)).1 (Ň e α ▸ ì Ã hp.1.2.le)))
      rw [ό e a]; dsimp [F]; have : (p : ℝ) ≠ 0 :=À
      have : log y / log p - 1 ≠ 0 :=À
      exact Å
  let b : ∫ t in α..β, F t / t = (∫ t in α..β, M (t - 1) / (t - 1)) / log y := by
    rw [← intervalIntegral.integral_div]; refine ê fun t j ↦ ?_
    rw [Ā hαβ] at j; have : 0 < t :=À
    have : t - 1 ≠ 0 :=À
    dsimp [F]; exact Å
  let kα : F α ≤ 2 * M (α - 1) / log y := ß
    (Ø ((ü À).2 À) (hM0 (α - 1) ⟨ø, by grind⟩) |>.trans_eq (Ϩ _ _)) f.le
  rw [d, b] at h; have := ġ (y ^ (1 / β))
  exact Û h <| ŗ ø <| å (Ú (Ø kα l) this.le) Ä
lemma ὆ (a : Bool) {y : ℝ} {p : ℕ} (hy : 1 < y) (j : 1 < p) (ht : 2 ≤ log y / log p) :
    č (log y / log p - 1) (y / p) * á (!a) (log y / log p - 1) / (p * log (y / p) ^ 2) ≤
      (1 + (log y / log p) ^ 2 * log (log y / log p) ^ 5 / log y ^ 2) ^ (5 * (log y / log p - 1)) *
        á (!a) (log y / log p - 1) * ((log y / log p) ^ 2 / (log y / log p - 1) ^ 2) / log y ^ 2 / p := by
  let h : 0 < y :=À
  let m := Č (Ð (j): (1 : ℝ) < p)
  let e := ό h j
  set t := log y / log p
  let c : 0 < t - 1 :=À
  let d : log y = log p * t :=À
  let f : (t - 1) ^ 2 * log (t - 1) ^ 5 / log (y / p) ^ 2 = t ^ 2 * log (t - 1) ^ 5 / log y ^ 2 := by
    rw [e, d]; have : t - 1 ≠ 0 := c.ne'; exact Å
  let k := Ė (À: 1 ≤ t - 1); let n := ì c (À: t - 1 ≤ t)
  let g : t ^ 2 * log (t - 1) ^ 5 / log y ^ 2 ≤ t ^ 2 * log t ^ 5 / log y ^ 2 :=Ë
  let b : á (!a) (t - 1) / (p * log (y / p) ^ 2) = á (!a) (t - 1) * (t ^ 2 / (t - 1) ^ 2) / log y ^ 2 / p := by
    rw [e, d]
    have : (0 : ℝ) < p :=Ã
    have : t - 1 ≠ 0 := c.ne'
    exact Å
  rw [č, f, ᾝ, b]
  have := (ĕ (!a) (t - 1)).le
  have : 0 ≤ t ^ 2 * log (t - 1) ^ 5 / log y ^ 2 :=Ã
  let l : (1 + t ^ 2 * log (t - 1) ^ 5 / log y ^ 2) ^ (5 * (t - 1)) ≤ (1 + t ^ 2 * log t ^ 5 / log y ^ 2) ^ (5 * (t - 1)) :=Ë
  exact å (Ú l Ã) Ä
lemma ῰n (S : Ġ) : ∃ C Ὲ : ℝ, 0 ≤ C ∧ ∀ (d : Bool) (y s : ℝ), Ὲ ≤ y → Ϧ d ≤ s →
    ∑ p ∈ (Þ d y (y ^ (1 / s))).filter (fun p : ℕ => y ^ (1 / Ű y) ≤ p),
        č (log y / log p - 1) (y / p) * á (!d) (log y / log p - 1) /
          (p * log (y / p) ^ 2) ≤
      č (max s (exp 32)) y * á d s / log y ^ 2 *
        (1 + C * Ű y ^ 2 * ù (y ^ (1 / Ű y))) := by
  obtain ⟨C, Y, Ή⟩ := ὞ S
  obtain ⟨Ὲ, X⟩ := Ν
  refine ⟨64 * C, Ὲ, by positivity, fun d y s hy hs ↦ ?_⟩
  obtain ⟨g, G, ῌ, W⟩ := X y hy
  set b := Ű y; set f := exp 32; set L := log y; set r := if d then 1 else 0
  let hL := Č g; let k : 0 < L ^ 2 :=Ã
  let n := Ω (le_refl f); let Q := ġ (y ^ (1 / b))
  let R : á (!d) = Ō r := by cases d <;> [simp [r, ŭ (⟨0, rfl⟩ : Even 0)]; simp [r, ż odd_one]]
  let D : á d = Ō (r + 1) := Ἅ d
  set e := if d then s else max s 3
  let l : ὂ d ≤ e := by cases d <;> [exact ð _ _; exact hs]
  let U : 2 ≤ e := Û (ὃ d) l
  have z : (Þ d y (y ^ (1 / s))).filter (fun p : ℕ ↦ y ^ (1 / b) ≤ p) =
      (Ý (y ^ (1 / e))).filter (fun p : ℕ ↦ y ^ (1 / b) ≤ p) := by
    cases d
    · change (1 : ℝ) ≤ s at hs; ext p; simp only [e, ë, Ĳ, ó, ἂ, false_or, ite_false]
      rw [ϔ g Á (ĺ p)]; tauto
    · simp [e]
  let P : á d e = á d s := by
    cases d
    · rcases ě s 3 with h | h <;> [simp [e, ę h, ń ø, ń h]; simp [e, ï h]]
    · rfl
  let x : max e f = max s f := by
    cases d
    · change max (max s 3) f = max s f; rw [max_assoc, ę (a := 3) (Ñ (n))]
    · rfl
  rw [z, ← P, ← x]
  set T : ℝ → ℝ → Finset ℕ := fun a c ↦ (Ý (y ^ (1 / a))).filter (fun p ↦ y ^ (1 / c) ≤ p)
  let m : ∀ {t : ℝ}, 2 ≤ t → á (!d) (t - 1) * (t ^ 2 / (t - 1) ^ 2) ≤ 32 * t ^ 2 * á d t := fun {t} j ↦ by
    let ῒ : t ^ 2 / (t - 1) ^ 2 ≤ 4 := (ü Â).2 Â
    let ῍ : á (!d) (t - 1) ≤ 8 * t ^ 2 * á d t := by
      let hG := (Ἄ d t).1
      rcases ě 3 t with H | H
      · nlinarith [(Ἄ (!d) (t - 1)).2, ὁ H]
      · nlinarith [Ἤ (!d) (t - 1), ŝ H, Ὕ]
    exact å (ķ ῍ ῒ Ã (by have := ĕ d t; positivity)) Ä
  let w : ∀ {t a : ℝ}, 1 ≤ t → t ≤ a → (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) ≤ č a y := fun {t a} j hta ↦ by
    have := Ė j; have := ì Á hta; have := Υ L j
    let o : t ^ 2 * log t ^ 5 / L ^ 2 ≤ a ^ 2 * log a ^ 5 / L ^ 2 :=Ë
    exact Û (Ὧ Á Á Á) (Ϣ Á Á)
  let E : ∀ {a : ℝ}, f ≤ a → a ≤ b →
      ∑ p ∈ T a b, č (L / log p - 1) (y / p) * á (!d) (L / log p - 1) / (p * log (y / p) ^ 2) ≤
        č a y * á d a / L ^ 2 * (1 + 32 * C * b ^ 2 * ù (y ^ (1 / b))) := fun {a} ha hab ↦ by
    set Φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) * (t ^ 2 / (t - 1) ^ 2) / L ^ 2
    let hΦ0 : ∀ t ∈ Icc a b, 0 ≤ Φ t := fun t j ↦ Ē (þ (þ
      (İ (by linarith [Υ L (Ñ (j.1): (1 : ℝ) ≤ t)]) _).le (Μ r _).le) Ã) k.le
    let K := Ή Φ y a b g Á hab W (fun u hu v hv huv ↦ ß (Ὄ r ha ῌ hu hv huv) k.le) hΦ0
    let o : ∑ p ∈ T a b, č (L / log p - 1) (y / p) * á (!d) (L / log p - 1) / (p * log (y / p) ^ 2) ≤ ∑ p ∈ T a b, Φ (L / log p) / p :=
      Ĭ fun p hp ↦ by
        rw [ë, ó] at hp
        let j := (Ο g Á hab ⟨hp.2, hp.1.2.le⟩).2
        exact å (὆ d g hp.1.1.one_lt (Ñ (j.1))) (by dsimp [Φ]; rw [R])
    let B : ∫ t in a..b, Φ t / t = (∫ t in a..b, (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) * t / (t - 1) ^ 2) / L ^ 2 := by
      rw [← intervalIntegral.integral_div]; refine ê fun t j ↦ ?_
      rw [Ā hab] at j; have : t ≠ 0 :=À
      have : t - 1 ≠ 0 :=À
      dsimp [Φ]; exact Å
    let hΦa : Φ a ≤ č a y * (32 * a ^ 2 * á d a) / L ^ 2 := by
      let q := m (Á: 2 ≤ a); rw [R] at q
      dsimp [Φ]; rw [Ζ _ (Ō r (a - 1))]
      exact ß (ķ (w Á ø) q (þ (Μ r _).le Ã) (Ņ Á y).le) k.le
    let ΐ : (∫ t in a..b, (1 + t ^ 2 * log t ^ 5 / L ^ 2) ^ (5 * (t - 1)) * Ō r (t - 1) * t / (t - 1) ^ 2) / L ^ 2 ≤ č a y * á d a / L ^ 2 :=
      ß (D.symm ▸ (῰k r ha hab ῌ).le) k.le
    let hδ := Ņ (Á: (1 : ℝ) ≤ a) y; let ῔ := ĕ d a
    let he : C * Φ a * ù (y ^ (1 / b)) ≤ č a y * á d a / L ^ 2 * (32 * C * b ^ 2 * ù (y ^ (1 / b))) :=
      (Ú (Ø hΦa Y) Q.le).trans <|
        (show _ = C * č a y * á d a * ù (y ^ (1 / b)) * 32 * a ^ 2 / L ^ 2 by ring).trans_le <|
        (ß (Ø (Ľ Á hab 2) Ã) k.le).trans_eq Ä
    rw [B] at K; exact Á
  rcases lt_or_ge b e with Z | hsb
  · have : T e b = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
      rw [ë, ó] at hp; linarith [hp.1.2, hp.2, â g.le Á Z.le]
    rw [show (Ý (y ^ (1 / e))).filter (fun p : ℕ ↦ y ^ (1 / b) ≤ p) = T e b from rfl, this, sum_empty]
    have := Ņ (Ñ (ē e f): (1 : ℝ) ≤ max e f) y; have := ĕ d e; exact Ã
  rcases ě f e with A | hs's₀
  · rw [ï A]
    refine Û (E A hsb) ?_
    have := Ņ (Á: (1 : ℝ) ≤ e) y; have := ĕ d e; gcongr; exact Á
  · rw [ę hs's₀, ← Ũ (T e b) (fun p ↦ y ^ (1 / f) ≤ p)]
    let J := â g.le (Ñ (n)) G
    let N := â g.le Á hs's₀
    have Ὴ : (T e b).filter (fun p : ℕ ↦ y ^ (1 / f) ≤ p) = T e f := by
      ext p; simp only [T, ë, ó]; exact ⟨fun ⟨⟨o, _⟩, q⟩ ↦ ⟨o, q⟩, fun ⟨o, q⟩ ↦ ⟨⟨o, Û J q⟩, q⟩⟩
    have Έ : (T e b).filter (fun p : ℕ ↦ ¬ y ^ (1 / f) ≤ p) = T f b := by
      ext p; simp only [T, ë, ó, not_le]; exact ⟨fun ⟨⟨⟨o, _⟩, q⟩, H⟩ ↦ ⟨⟨o, H⟩, q⟩, fun ⟨⟨o, H⟩, q⟩ ↦ ⟨⟨⟨o, H.trans_le N⟩, q⟩, H⟩⟩
    rw [Ὴ, Έ]
    let ῑ : ∑ p ∈ T e f, č (L / log p - 1) (y / p) * á (!d) (L / log p - 1) / (p * log (y / p) ^ 2) ≤
        č f y / L ^ 2 * (á d e - á d f + 32 * C * e ^ 2 * á d e * ù (y ^ (1 / f))) := by
      set F : ℝ → ℝ := fun t ↦ á (!d) (t - 1) * (t ^ 2 / (t - 1) ^ 2)
      let V : ∀ t ∈ Icc e f, 0 ≤ F t := fun t _ ↦ þ (ĕ _ _).le Ã
      let K := Ή F y e f g Á hs's₀ (Û W J)
        (ϛ (fun u _ v _ huv ↦ ἇ _ Á)
          (Χ.mono fun t j ↦ show (1 : ℝ) < t by linarith [j.1]) (fun _ _ ↦ (ĕ _ _).le) fun _ _ ↦ by positivity) V
      let o : ∑ p ∈ T e f, č (L / log p - 1) (y / p) * á (!d) (L / log p - 1) / (p * log (y / p) ^ 2) ≤ č f y / L ^ 2 * ∑ p ∈ T e f, F (L / log p) / p := by
        rw [mul_sum]; refine Ĭ fun p hp ↦ ?_
        rw [ë, ó] at hp
        let j := (Ο g Á hs's₀ ⟨hp.2, hp.1.2.le⟩).2
        let hg := w (Ñ (j.1): (1 : ℝ) ≤ L / log p) j.2
        let ῎ := V _ j; have : (0 : ℝ) < p :=Ð (hp.1.1.pos)
        exact Û (὆ d g hp.1.1.one_lt (Ñ (j.1))) <|
          (by dsimp [F]; ring : _ = (1 + (L / log p) ^ 2 * log (L / log p) ^ 5 / L ^ 2) ^ (5 * (L / log p - 1)) * F (L / log p) / L ^ 2 / p).trans_le <|
          (Ë: _ ≤ č f y * F (L / log p) / L ^ 2 / p).trans_eq Ä
      let B : ∫ t in e..f, F t / t = á d e - á d f := by
        rw [← Ὃ d l hs's₀]; refine ê fun t j ↦ ?_
        rw [Ā hs's₀] at j; have : t ≠ 0 :=À
        have : t - 1 ≠ 0 :=Ñ (j.1)
        dsimp [F]; exact Å
      let ῏ := m U; have := ġ (y ^ (1 / f))
      have : C * F e * ù (y ^ (1 / f)) ≤ C * (32 * e ^ 2 * á d e) * ù (y ^ (1 / f)) :=Ë
      rw [B] at K
      exact Û o (Ø Á (Ē (Ņ (Ñ (n)) y).le k.le))
    let ῐ := E ø G
    let M : e ^ 2 * ù (y ^ (1 / f)) ≤ b ^ 2 * ù (y ^ (1 / b)) :=
      ķ (Ľ Á hsb 2) (ž (Ñ (W)) J) (ġ _).le (ἕ b)
    let o := Ø M (þ (Ã: 0 ≤ 32 * C) (ĕ d e).le)
    let q := Ø (ἇ d hs's₀) (þ (Ã: 0 ≤ 32 * C) (þ (ἕ b) Q.le))
    let hδ := Ē (Ņ (Ñ (n): (1 : ℝ) ≤ f) y).le k.le
    exact Û (ŗ ῑ ῐ) <| (Ä: _ = č f y / L ^ 2 * (á d e - á d f +
      32 * C * e ^ 2 * á d e * ù (y ^ (1 / f)) + á d f * (1 + 32 * C * b ^ 2 * ù (y ^ (1 / b))))).trans_le <|
      (Ø (Á: _ ≤ á d e * (1 + 64 * C * b ^ 2 * ù (y ^ (1 / b)))) hδ).trans_eq Ä
end
section
open Finset Real
lemma Ὥ (T : Finset ℕ) (c : ∀ n ∈ T, 2 ≤ n) : (#T + 1).factorial ≤ ∏ n ∈ T, n := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    let b := fun h ↦ lt_irrefl a (hlt a h)
    rw [ᾅ b, prod_insert b, Nat.factorial_succ]
    let d := card_le_card (fun n hn ↦ mem_Ico.2 ⟨c n (mem_insert_of_mem hn), hlt n hn⟩)
    let h2 := c a (mem_insert_self a T)
    simp at d
    exact Nat.mul_le_mul Æ (ih fun n hn ↦ c n (mem_insert_of_mem hn))
lemma Ἆ : ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ r : ℕ,
    2 * log y / log (log y) < r + 2 → 2 ≤ r ∧ y ≤ (r + 1).factorial := by
  refine ⟨exp (exp 49), fun y hy r hr ↦ ?_⟩
  let f := (Ď _).trans_le hy
  set L := log y; set ℓ := log L
  let b := (ἔ f).2 hy
  let a := (Ď _).trans_le b
  let hℓ49 : 49 ≤ ℓ := (ἔ a).2 b
  let g : 64 ≤ L := by have := quadratic_le_exp_of_nonneg (À: (0 : ℝ) ≤ 49); grind
  let c : ∀ {x : ℝ}, 0 ≤ x → log x ≤ 2 * √x := fun hx ↦ by
    have := log_le_rpow_div hx (À: (0 : ℝ) < 1 / 2); rw [← sqrt_eq_rpow] at this; grind
  let hℓL : 4 * ℓ ≤ L := by
    have := c a.le
    have : 8 ≤ √L :=À
    exact Ó (ὕ a.le)
  let pℓ : 3 * log ℓ + 3 ≤ ℓ := by
    have := c (À: (0 : ℝ) ≤ ℓ)
    have : 7 ≤ √ℓ := by rw [show (7 : ℝ) = √(7 ^ 2) from (sqrt_sq À).symm]; exact sqrt_le_sqrt À
    exact Ó (ὕ (Á: (0 : ℝ) ≤ ℓ))
  let q : 4 ≤ L / ℓ := (ÿ À).2 À
  let tℓ : 2 * L / ℓ = 2 * (L / ℓ) :=Ä
  refine ⟨by exact_mod_cast (À: (2 : ℝ) ≤ r), ?_⟩
  set m := 3 * L / (2 * ℓ); set n := r + 1
  let d : 0 < m :=Ã
  let o : m ≤ n := by
    have : m = 3 / 2 * (L / ℓ) :=À
    push_cast [n]; grind
  let j : ℓ - log ℓ ≤ log m := by
    rw [show m = 3 * L / (2 * ℓ) from rfl, Ť À À,
      ś À a.ne', ś À À]
    have := ì (À: (0 : ℝ) < 2) (À: (2 : ℝ) ≤ 3); grind
  let s : L ≤ m * (log m - 1) :=
    (show L = m * (2 * ℓ / 3) by dsimp [m]; field_simp).trans_le (Ø À d.le)
  let l : m * (log m - 1) ≤ n * (log n - 1) := by have := ì d o; exact Â
  let k : (0 : ℝ) < (Ģ n) :=Ð (n.factorial_pos)
  let e := ì Ã ((ü k).1 (pow_div_factorial_le_exp (n : ℝ) Ã n))
  rw [ἧ, ś (Ď _).ne' k.ne', log_exp] at e
  have : L ≤ log (Ģ n) :=À
  rwa [← ģ, ť f, ť k] at this
lemma Ἇ {a : Bool} {y z : ℝ} {d : ℕ} (m : d ∈ ç a y z)
    (hω : (if a then 2 else 1) ≤ #d.primeFactors) : (d : ℝ) < y := by
  induction z using Ϡ generalizing a y d with
  | h z ih =>
    rcases Ἡ.1 m with rfl | ⟨p, hp, e, he, rfl⟩
    · cases a <;> simp at hω
    let g := à hp; let b := Ü g
    let c : (0 : ℝ) < p :=Ð (b.pos)
    rw [ĩ b he] at hω
    let f : (if (!a) then 2 else 1) ≤ #e.primeFactors → ((p * e : ℕ) : ℝ) < y := fun h ↦ by
      have := ih p g he h; push_cast; rwa [lt_div_iff₀' c] at this
    cases a
    · let j : (p : ℝ) ^ 3 < y := (Ĳ.1 hp).2.resolve_left È
      by_cases h2 : 2 ≤ #e.primeFactors
      · exact f (by simpa using h2)
      let k : e ≤ p ^ #e.primeFactors := by
        conv_lhs => rw [← Ċ (ċ he)]
        exact prod_le_pow_card _ _ _ fun q hq ↦
          (ᾊ.1 (ė (õ he hq))).le
      let l : p * e ≤ p ^ 3 :=
        (Nat.mul_le_mul_left p k).trans <| (Ä: p * p ^ #e.primeFactors = p ^ (#e.primeFactors + 1)).trans_le <|
          Nat.pow_le_pow_right b.pos Æ
      exact lt_of_le_of_lt (Ð (l)) j
    · exact f (by simp at hω ⊢; omega)
lemma Ὠ : ∃ t : ℝ, ∀ y ≥ t, ∀ (c : Bool) (r : ℕ) (z : ℝ),
    2 * log y / log (log y) < r + 2 → ū c (r + 1) y z = ū c r y z := by
  obtain ⟨t, s⟩ := Ἆ
  refine ⟨t, fun y hy c r z hr ↦ ?_⟩
  obtain ⟨A, v⟩ := s y hy r hr
  have d : ∀ T ⊆ Ý z, #T = r → y ≤ ∏ p ∈ T, (p : ℝ) := fun T hT hc ↦
    v.trans <| by rw [← hc]; simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).2 (Ὥ T fun n hn ↦ (Ü (hT hn)).two_le)
  have e : ∀ {l : Bool} {a b : ℕ} {y z : ℝ}, (∀ p ∈ Þ l y z, ū (!l) a (y / p) p = ū (!l) b (y / p) p) →
      ū l (a + 1) y z = ū l (b + 1) y z := fun {l a b y z} h ↦ by
    cases l <;> simp at h
    · rw [ů, ů]; congr 1; exact ď rfl fun p hp ↦ by rw [h p hp]
    · rw [ŷ, ŷ]; exact ď rfl fun p hp ↦ by rw [h p (by simpa using hp)]
  have g : ∀ {k : ℕ} {y z : ℝ} {p : ℕ}, (∀ T ⊆ Ý z, #T = k + 1 → y ≤ ∏ q ∈ T, (q : ℝ)) →
      p ∈ Ý z → ∀ T ⊆ Ý p, #T = k → y / p ≤ ∏ q ∈ T, (q : ℝ) := fun {k y z p} h hp T hT hc ↦ by
    have m := fun h ↦ υ (hT h)
    have := h (insert p T) (insert_subset hp (Û hT (Ś hp))) (by rw [ᾅ m, hc])
    rw [prod_insert m] at this; exact (div_le_iff₀' (by exact_mod_cast (Ü hp).pos)).2 this
  clear hy hr v; revert d
  induction r, A using Nat.le_induction generalizing c y z with
  | base =>
    intro d; refine e fun p hp ↦ ?_
    have j := à hp; have f : (0 : ℝ) < p :=Ð ((Ü j).pos)
    have w : ∀ q ∈ Ý p, y / p ≤ q := fun q hq ↦ by simpa using g d j {q} (singleton_subset_iff.2 hq) (card_singleton q)
    cases c
    · have x : (p : ℝ) ^ 3 < y := (Ĳ.1 hp).2.resolve_left È
      simp only [ᾕ, ŷ]
      refine ď rfl fun q hq ↦ absurd (w q hq) ?_
      rw [not_le, lt_div_iff₀' f]
      have o : (1 : ℝ) ≤ p :=Ð ((Ü j).one_lt.le)
      nlinarith [ŵ (ė hq) f, ῀ o (Ç: 2 ≤ 3)]
    · simp only [ᾟ, ů]; congr 1
      refine ď rfl fun q hq ↦ absurd (w q (à hq)) ?_
      have B : (q : ℝ) ^ 3 < y / p := (Ĳ.1 hq).2.resolve_left È
      have u : (1 : ℝ) ≤ q :=Ð ((Ü (Ĳ.1 hq).1).one_lt.le)
      exact Ñ (le_self_pow₀ u (Ç: 3 ≠ 0))
  | succ r _ ih => intro d; exact e fun p hp ↦ ih (y / p) (!c) p (g d (à hp))
lemma ϡ : ∃ e : ℝ, ∀ y ≥ e, ∀ (a : Bool) (r : ℕ) (z : ℝ),
    2 * log y / log (log y) < r + 2 →
      #((ç a y z).filter fun d ↦ #d.primeFactors ≤ r + 1) =
        #((ç a y z).filter fun d ↦ #d.primeFactors ≤ r) := by
  obtain ⟨e, c⟩ := Ἆ
  refine ⟨e, fun y hy a r z hr ↦ ?_⟩
  obtain ⟨h2, f⟩ := c y hy r hr
  congr 1; refine Ά fun d hd ↦ ⟨fun h ↦ ?_, fun h ↦ Û h (Nat.le_succ r)⟩
  by_contra hlt
  let g : (r + 1).factorial ≤ (#d.primeFactors + 1).factorial := Nat.factorial_le Æ
  let b := Ὥ (ò d) fun n hn ↦ (Ü (õ hd hn)).two_le
  rw [Ċ (ċ hd)] at b
  linarith [Ἇ hd (by split_ifs <;> omega), Û f ((Nat.cast_le (α := ℝ)).2 (Û g b))]
lemma Ž (z : ℝ) : 0 ≤ ϧ z := Ἐ fun _ _ ↦Ã
lemma ᾂ (n : ℕ) (z : ℝ) :
    ∑ p ∈ Ý z, ϧ p ^ n / n.factorial / p ≤ ϧ z ^ (n + 1) / (n + 1).factorial := by
  let e : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ (n + 1) + (n + 1) * a ^ n * b ≤ (a + b) ^ (n + 1) := fun {a b} ha hb ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      have : 0 ≤ (k + 1 : ℝ) * a ^ k * b * b :=Ã
      exact (by push_cast; rw [pow_succ a (k + 1), pow_succ a k]; grind : _ ≤ (a + b) * (a ^ (k + 1) + (k + 1) * a ^ k * b)).trans <|
        (Ø ih Á).trans_eq Ä
  let d : ∀ s : Finset ℕ, ∑ p ∈ s, (∑ q ∈ s.filter (· < p), (q : ℝ)⁻¹) ^ n * (p : ℝ)⁻¹ ≤
      (∑ q ∈ s, (q : ℝ)⁻¹) ^ (n + 1) / (n + 1) := fun s ↦ by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s hlt ih =>
      let c := fun h ↦ lt_irrefl a (hlt a h)
      let g : (insert a s).filter (· < a) = s := by ext q; simp; exact ⟨fun ⟨h, hqa⟩ ↦ h.resolve_left hqa.ne, fun hq ↦ ⟨Or.inr hq, hlt q hq⟩⟩
      let f : ∑ p ∈ s, (∑ q ∈ (insert a s).filter (· < p), (q : ℝ)⁻¹) ^ n * (p : ℝ)⁻¹ =
          ∑ p ∈ s, (∑ q ∈ s.filter (· < p), (q : ℝ)⁻¹) ^ n * (p : ℝ)⁻¹ :=
        ď rfl fun p hp ↦ by rw [filter_insert, if_neg (ᾭ.2 (hlt p hp).le)]
      rw [sum_insert c, sum_insert c, g, f]
      let l : 0 ≤ ∑ q ∈ s, (q : ℝ)⁻¹ := Ἐ fun _ _ ↦Ã
      let j : (0 : ℝ) < n + 1 :=Ã
      refine (add_le_add_right ih _).trans ?_
      rw [add_comm ((a : ℝ)⁻¹), ÿ j, add_mul, ἶ _ j.ne']
      exact Ó (e l (Ã: (0 : ℝ) ≤ (a : ℝ)⁻¹))
  let m : ∑ p ∈ Ý z, ϧ p ^ n / p ≤ ϧ z ^ (n + 1) / (n + 1) :=
    (ď rfl fun p hp ↦ by rw [Ἒ hp, ϧ, ĸ]).trans_le (d (Ý z))
  exact (by rw [ᾤ]; exact ď rfl fun _ _ ↦ by ring : _ = (∑ p ∈ Ý z, ϧ p ^ n / p) / n.factorial).trans_le <|
    (ß m Ã).trans_eq (by rw [Nat.factorial_succ]; push_cast; rw [div_div, Ϩ])
lemma ἐ (a : Bool) (r : ℕ) (y z : ℝ) :
    ū a r y z ≤ ∑ l ∈ range r, if y < z ^ (l + 3) then ϧ z ^ (l + 1) / (Ģ (l + 1)) else 0 := by
  induction r generalizing a y z with
  | zero => simp
  | succ r ih =>
    have e : ∑ p ∈ Þ a y z, ū (!a) r (y / p) p / p ≤
        ∑ l ∈ range r, if y < z ^ (l + 1 + 3) then ϧ z ^ (l + 1 + 1) / (Ģ (l + 1 + 1)) else 0 := by
      refine (Û (đ à fun p _ _ ↦ Ē (῁ _ _ _ _) (Ĝ p))
        (Ĭ fun p _ ↦ ß (ih _ _ _) (Ĝ p))).trans ?_
      simp_rw [ᾤ]; rw [sum_comm]; refine Ĭ fun l _ ↦ ?_
      split_ifs with c
      · refine Û (Ĭ fun p _ ↦ ß ?_ (Ĝ p)) (ᾂ (l + 1) z)
        have := Ž p; split_ifs <;> [exact ø; positivity]
      · refine (ὐ fun p hp ↦ ?_).le
        rw [if_neg, ᾬ]; intro h; have b : (0 : ℝ) < p :=Ð ((Ü hp).pos)
        rw [ὑ b, ← pow_succ] at h; exact c (h.trans (pow_lt_pow_left₀ (ė hp) b.le Æ))
    have f : ∑ p ∈ (Ý z).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < y), R p / p ≤
        if y < z ^ (0 + 3) then ϧ z ^ (0 + 1) / (Ģ (0 + 1)) else 0 := by
      split_ifs with c
      · simp; refine Û (Ĭ fun p _ ↦ ?_) (đ (ὖ _ _) fun _ _ _ ↦ by positivity)
        let d : R p ≤ 1 := prod_le_one (fun q hq ↦ Α.2 <| ᾄ <| by exact_mod_cast (ó.1 hq).1.one_lt.le) fun q _ ↦ ὧ q
        rw [ĸ]; exact mul_le_of_le_one_left Ã d
      · refine (ὐ fun p hp ↦ ?_).le; rw [ë] at hp
        exact absurd ((ᾭ.1 hp.2).trans_lt (pow_lt_pow_left₀ (ė hp.1) (Ĝ p) À)) c
    rw [sum_range_succ']
    cases a
    · rw [ů]; exact ŗ e f
    · rw [ŷ, ← Ų, ← ᾱ (∑ p ∈ _, _ / _)]
      refine ŗ e ?_; have := Ž z; split_ifs <;> positivity
lemma Ϝ {X u : ℝ} (q : 0 ≤ X) (d : 0 < u) (h : 2 * exp 1 * X ≤ u)
    (s : Finset ℕ) (r : ∀ l ∈ s, u < l) :
    ∑ l ∈ s, X ^ l / (Ģ l) ≤ 2 * (exp 1 * X / u) ^ u := by
  set k := ⌊u⌋₊ + 1 with n
  let c : u < k := by rw [n]; push_cast; exact Ἦ u
  let b : ∀ l ∈ s, k ≤ l := fun l hl ↦ by rw [n, Nat.add_one_le_iff, Nat.floor_lt d.le]; exact r l hl
  let t : 2 * X ≤ k + 1 :=Ó (one_le_exp ᾇ)
  let m : (0 : ℝ) < (Ģ k) :=Ð (k.factorial_pos)
  let a : ∀ j, X ^ (k + j) / (Ģ (k + j)) ≤ X ^ k / (Ģ k) * (1 / 2) ^ j := fun j ↦ by
    let o : ((Ģ k) : ℝ) * ((k : ℝ) + 1) ^ j ≤ (Ģ (k + j)) :=Ð (Nat.factorial_mul_pow_le_factorial)
    exact Û (Ε (pow_nonneg q (k + j)) Ã o) <|
      (by rw [pow_add, div_pow]; field_simp : _ = X ^ k / (Ģ k) * (X / (k + 1)) ^ j).trans_le <|
        Ø (Ľ Ã ((ü Ã).2 Á) j) Ã
  let p : X ^ k / (Ģ k) ≤ (exp 1 * X / k) ^ k := by
    let g : (0 : ℝ) < k :=À
    let e := (ü m).1 (pow_div_factorial_le_exp _ g.le k)
    rw [div_pow, mul_pow, ← exp_nat_mul, mul_one, Ŋ m Ã]
    exact å (Ø e Ã) Ä
  set N := s.sup id + 1
  calc ∑ l ∈ s, X ^ l / (Ģ l)
      ≤ ∑ l ∈ s, X ^ k / (Ģ k) * (1 / 2) ^ (l - k) := Ĭ fun l hl ↦ by
        have := a (l - k); rwa [Nat.add_sub_cancel' (b l hl)] at this
    _ ≤ ∑ l ∈ Ico k N, X ^ k / (Ģ k) * (1 / 2) ^ (l - k) :=
        đ (fun l hl ↦ mem_Ico.2 ⟨b l hl, Nat.lt_succ_of_le (le_sup (f := id) hl)⟩)
          fun _ _ _ ↦Ã
    _ = X ^ k / (Ģ k) * ∑ j ∈ range (N - k), (1 / 2 : ℝ) ^ j := by rw [← mul_sum, sum_Ico_eq_sum_range]; simp
    _ ≤ X ^ k / (Ģ k) * 2 := by gcongr; exact sum_geometric_two_le _
    _ ≤ (exp 1 * X / k) ^ k * 2 :=Ë
    _ ≤ (exp 1 * X / u) ^ (k : ℝ) * 2 := by rw [Ἴ]; gcongr
    _ ≤ (exp 1 * X / u) ^ u * 2 := Ú
        (rpow_le_rpow_of_exponent_ge' Ã ((ϴ d).2 (Ó (Ď 1))) d.le c.le) Ç
    _ = 2 * (exp 1 * X / u) ^ u := Ϩ _ _
lemma ἀ {X u : ℝ} (b : 0 < X) (a : 0 < u) :
    (exp 1 * X / u) ^ u = exp (-(u * log u) + u * log X + u) := by
  rw [ũ Ã, Ť Ã a.ne', ś (Ď 1).ne' b.ne', log_exp]; ring_nf
lemma ὲ (a : Bool) (r : ℕ) {y s X : ℝ} (n : 1 < y) (hs : 2 < s)
    (k : ϧ (y ^ s⁻¹) ≤ X) (h : 2 * exp 1 * X ≤ s - 2) :
    ū a r y (y ^ s⁻¹) ≤ 2 * (exp 1 * X / (s - 2)) ^ (s - 2) := by
  have c : 0 < s :=À
  have j := one_lt_rpow n (inv_pos.2 c)
  have d : (y ^ s⁻¹) ^ (s - 2 + 2) ≤ y := by rw [sub_add_cancel, ← rpow_mul À, inv_mul_cancel₀ c.ne', rpow_one]
  refine Û (ἐ a r y _) ?_
  rw [← Š, show ∑ l ∈ (range r).filter (fun l ↦ y < (y ^ s⁻¹) ^ (l + 3)), ϧ (y ^ s⁻¹) ^ (l + 1) / (Ģ (l + 1)) =
      ∑ l ∈ ((range r).filter (fun l ↦ y < (y ^ s⁻¹) ^ (l + 3))).image (· + 1), ϧ (y ^ s⁻¹) ^ l / (Ģ l) from
    (sum_image (f := fun l ↦ ϧ (y ^ s⁻¹) ^ l / (Ģ l)) (g := (· + 1)) fun _ _ _ _ h ↦ Nat.succ.inj h).symm]
  refine Û (Ĭ fun l _ ↦ by have := Ž (y ^ s⁻¹); gcongr)
    (Ϝ (Û (Ž _) k) À h _ fun l hl ↦ ?_)
  obtain ⟨m, e, rfl⟩ := mem_image.1 hl; have b := (ë.1 e).2; rw [← Ἴ] at b
  have := (rpow_lt_rpow_left_iff j).1 (d.trans_lt b); push_cast at this; grind
lemma Ὗ (a : Ġ) : ∃ C : ℝ, ∀ z ≥ 2, ϧ z ≤ log (log z) + C := by
  obtain ⟨b, C, c⟩ := ᾩ a
  refine ⟨b + |C|, fun z hz ↦ ?_⟩
  let h1 := (ά (Á: (0 : ℝ) < z)).1
  let h2 := (ύ.1 (c z hz)).2
  let h3 := Û (Ú (le_abs_self C) (὿ z)) <|
    (Ø (ᾀ z) (ι C)).trans_eq (mul_one _)
  exact Á
lemma ὠ {a : Bool} {y z X u : ℝ} {k : ℕ} (n : 0 ≤ y)
    (o : (if a then 2 else 1) ≤ k) (m : 0 < u) (j : u < k) (q : ϧ z ≤ X)
    (h : 2 * exp 1 * X ≤ u) :
    (#((ç a y z).filter fun d ↦ k ≤ #d.primeFactors) : ℝ) ≤
      2 * y * (exp 1 * X / u) ^ u := by
  let g : ∀ (a : Bool) (y z : ℝ) (l : ℕ),
      ∑ d ∈ (ç a y z).filter (fun d ↦ #d.primeFactors = l), (d : ℝ)⁻¹ ≤ ϧ z ^ l / l.factorial := by
    intro a y z l
    induction l generalizing a y z with
    | zero =>
      rw [Š, ϐ]
      simp only [ᾚ, card_empty, ᾰ, Ἵ, inv_one, pow_zero, Nat.factorial_zero, div_one]
      refine (add_eq_left.2 (ὐ fun p hp ↦ ὐ fun e he ↦ ?_)).le
      rw [ĩ (Ü (à hp)) he, if_neg (Nat.succ_ne_zero _)]
    | succ l ih =>
      rw [Š, ϐ]
      simp only [ᾚ, card_empty, Ἵ, inv_one]
      rw [if_neg (Nat.succ_ne_zero l).symm, zero_add]
      calc _ = ∑ p ∈ Þ a y z, (∑ e ∈ (ç (!a) (y / p) p).filter
              (fun e ↦ #e.primeFactors = l), (e : ℝ)⁻¹) / p := ď rfl fun p hp ↦ by
            rw [Š, ᾤ]
            refine ď rfl fun e he ↦ ?_
            rw [ĩ (Ü (à hp)) he]
            simp only [add_left_inj]; split_ifs
            · push_cast; rw [mul_inv, ĸ, Ϩ]
            · simp
        _ ≤ ∑ p ∈ Þ a y z, ϧ p ^ l / (Ģ l) / p := by gcongr with p; exact ih _ _ _
        _ ≤ ∑ p ∈ Ý z, ϧ p ^ l / (Ģ l) / p :=
            đ à fun p _ _ ↦ by have := Ž p; exact Ã
        _ ≤ _ := ᾂ l z
  set D := (ç a y z).filter fun d ↦ k ≤ #d.primeFactors
  let f :=
    calc (#D : ℝ) = ∑ d ∈ D, (1 : ℝ) := by simp
      _ ≤ ∑ d ∈ D, y * (d : ℝ)⁻¹ := Ĭ fun d b ↦ by
          obtain ⟨b, c⟩ := ë.1 b
          rw [← ĸ, ÿ (Ð (Ř b)), ᾥ]
          exact (Ἇ b (Û o c)).le
      _ = y * ∑ l ∈ Icc k #(Ý z), ∑ d ∈ D.filter (fun d ↦ #d.primeFactors = l), (d : ℝ)⁻¹ := by
          rw [← mul_sum, sum_fiberwise_of_maps_to]
          intro d b; obtain ⟨b, c⟩ := ë.1 b
          exact mem_Icc.2 ⟨c, card_le_card (õ b)⟩
      _ ≤ y * ∑ l ∈ Icc k #(Ý z), ϧ z ^ l / (Ģ l) := by
          gcongr with l
          exact Û (đ (filter_subset_filter _ (ὖ _ _)) fun _ _ _ ↦ by grind)
            (g a y z l)
  refine f.trans ?_; rw [Ζ, mul_left_comm]
  exact Ø (Û (Ĭ fun l _ ↦ by have := Ž z; gcongr)
    (Ϝ ((Ž z).trans q) m h _ fun l hl ↦ j.trans_le (by exact_mod_cast (mem_Icc.1 hl).1))) n
end
section
open Real Set Filter Topology MeasureTheory Finset
lemma ᾶ {a b : ℝ} (c : a ≤ b) :
    ∑ p ∈ (Ý b).filter (fun p : ℕ => a ≤ p), R p / p = R a - R b := by
  let h := Ũ (Ý b) (fun p ↦ a ≤ (p : ℝ)) (fun p ↦ R p / p)
  have d : (Ý b).filter (fun p : ℕ ↦ ¬ a ≤ (p : ℝ)) = Ý a := by
    ext p; simp only [ë, ó, not_le]; exact ⟨fun ⟨⟨hp, _⟩, h⟩ ↦ ⟨hp, h⟩, fun ⟨hp, h⟩ ↦ ⟨⟨hp, h.trans_le c⟩, h⟩⟩
  rw [d] at h; have := ῰h a; have := ῰h b; grind
def ᾪ (lower : Bool) (y z : ℝ) : ℝ :=
  if lower then 0 else ∑ p ∈ (Ý z).filter (fun p : ℕ ↦ ¬ (p : ℝ) ^ 3 < y), R p / p
lemma ῰b (a : Bool) (y z : ℝ) : 0 ≤ ᾪ a y z := by
  unfold ᾪ; split_ifs; · exact ø
  · exact Ἐ fun p _ ↦ Ē (᾽ _) (Ĝ p)
lemma Ὦ (a : Bool) (r : ℕ) (y z : ℝ) :
    ū a (r + 1) y z = ∑ p ∈ Þ a y z, ū (!a) r (y / p) p / p + ᾪ a y z := by
  cases a <;> [exact ů r y z; simp [ŷ, ᾪ, Ų]]
end
section
open Real Set Filter Topology MeasureTheory Finset
lemma Ń (a : Bool) : 1 ≤ Ϧ a := by cases a <;> grind [Ϧ]
lemma ſ {s : ℝ} (a : 1 ≤ s) (y : ℝ) : 1 ≤ č s y :=
  one_le_rpow (Ñ (Υ (log y) a)) À
lemma ᾷ {s a : ℝ} (b : 1 ≤ s) (c : 1 ≤ a) (y : ℝ) :
    č (max s a) y ≤ č a y * č s y := by
  rcases ě s a with h | h
  · rw [ę h]; exact ή (Ñ (ſ c y)) (ſ b y)
  · rw [ï h]; exact le_mul_of_one_le_left (Ñ (ſ b y)) (ſ c y)
lemma ὡ {y : ℝ} {p : ℕ} (c : 1 < p) (b : (p : ℝ) < y) :
    (y / p) ^ (1 / (log y / log p - 1)) = p := by
  let a : (0 : ℝ) < p :=Ã
  let d := ţ.2 <| (one_lt_div (Č (Ð (c)))).2 (log_lt_log a b)
  rw [ũ (ϥ (a.trans b) a), ό (a.trans b) c, mul_one_div,
    mul_div_cancel_right₀ _ d.ne', ť a]
lemma Ş {a : Bool} {y s : ℝ} {p : ℕ} (d : 1 < y) (c : 1 ≤ s)
    (b : p ∈ Þ a y (y ^ (1 / s))) : (p : ℝ) < y :=
  (ė (à b)).trans_le <|
    (â d.le Ϥ c).trans_eq È
lemma ὢ {a : Bool} {y s : ℝ} {p : ℕ} (hy : 1 < y) (e : Ϧ a ≤ s)
    (d : p ∈ Þ a y (y ^ (1 / s))) : Ϧ (!a) ≤ log y / log p - 1 := by
  let b := Ü (à d)
  let c := Č (Ð (b.one_lt): (1 : ℝ) < p)
  cases a
  · let h := log_lt_log (by have := b.pos; positivity) ((Ĳ.1 d).2.resolve_left È)
    rw [ἧ] at h; have : 3 < log y / log p := (lt_div_iff₀ c).2 (by push_cast at h; grind)
    simp [Bool.not_false, Ϧ]; grind
  · change (2 : ℝ) ≤ s at e
    let h := log_lt_log (by have := b.pos; positivity) (ė (à d))
    rw [Ň À, lt_div_iff₀ À] at h
    have : s < log y / log p := (lt_div_iff₀ c).2 À
    simp [Bool.not_true, Ϧ]; grind
lemma ň {y : ℝ} (hy : 1 < y) : 0 < log (log (3 * y)) :=
  Č <| (lt_log_iff_exp_lt Á).2 (Ñ (Η))
lemma ῃ {y : ℝ} {p : ℕ} (j : 1 < y) (e : 1 < p) (b : (p : ℝ) < y)
    (l : y ^ (1 / Ű y) ≤ p) : log y / log p - 1 ≤ Ű (y / p) := by
  let a : (0 : ℝ) < p :=Ã
  let hℓ := ň j
  let c := (one_lt_div a).2 b
  let hℓ' := ň c
  let g : 0 < log (3 * (y / p)) := Č À
  let f : log (log (3 * (y / p))) ^ (11 / 5 : ℝ) ≤ log (log (3 * y)) ^ (11 / 5 : ℝ) :=
    Ὧ hℓ'.le (ì g (ì À
      (Ø (Ἠ À (Ð (e.le))) À))) À
  let d : log (log (3 * y)) ^ (11 / 5 : ℝ) ≤ log p := by
    have := ì (İ À _) l
    rwa [Ň À, Ű, ὸ (Č j).ne'] at this
  let k : 0 < log y / log p - 1 := ţ.2 <| (one_lt_div (Č (Ð (e)))).2 (log_lt_log a b)
  rw [Ű, ό À e, ÿ (İ hℓ' _)]
  exact å (Ø (Û f d) k.le) (Ϩ _ _)
lemma ῄ {y Y : ℝ} (e : 1 < y) (b : y ≤ Y) : Ű y ≤ log Y / log (log 3) ^ (11 / 5 : ℝ) := by
  let d := ľ; let a := Č d
  let c : log (log 3) ^ (11 / 5 : ℝ) ≤ log (log (3 * y)) ^ (11 / 5 : ℝ) :=
    Ὧ a.le (ì À (ì À À)) À
  exact Û (Ε (Č e).le (İ a _) c)
    (ß (ì À b) (İ a _).le)
lemma Ἥ : ∀ᶠ y : ℝ in atTop, 1 ≤ log (log y) :=
  (Ī.comp Ī).eventually (í 1)
lemma ϰ (K : ℝ) : ∀ᶠ y : ℝ in atTop,
    K * Ű y ^ 2 * log y ^ 3 * ù (y ^ (1 / Ű y)) ≤ 1 := by
  let b : Tendsto (fun ℓ ↦ 5 * ℓ - ΢κ * ℓ ^ (11 / 10 : ℝ)) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
    filter_upwards [(ᾲ (À: (0 : ℝ) < 1 / 10)).eventually (í (6 / ΢κ)),
      ζ (0 : ℝ)] with ℓ h hℓ
    rw [show ℓ ^ (11 / 10 : ℝ) = ℓ * ℓ ^ (1 / 10 : ℝ) by rw [show (11 / 10 : ℝ) = 1 + 1 / 10 by grind, rpow_add hℓ, rpow_one]]
    exact Ó ((ü ΢κ_pos).1 h)
  have j : Tendsto (fun y : ℝ ↦ log y ^ 5 * ù (y ^ (1 / Ű y))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ἁ
      (tendsto_exp_atBot.comp (b.comp Ĉ)) ?_ ?_
    · filter_upwards [ζ (1 : ℝ)] with y hy
      have := Č hy; have := ġ (y ^ (1 / Ű y)); exact Ã
    · filter_upwards [ζ (1 : ℝ)] with y hy
      let a := Č hy; let hℓ := ň hy
      let e : log y ≤ exp (log (log (3 * y))) := by
        rw [ť (Ò (ľ) (ì Ç (Á: (3 : ℝ) ≤ 3 * y))), ś Ç Á]
        exact Ñ (ľ)
      let f : ù (y ^ (1 / Ű y)) = exp (-΢κ * log (log (3 * y)) ^ (11 / 10 : ℝ)) := by
        rw [ù, Ň À, Ű, ὸ a.ne', sqrt_eq_rpow, ← rpow_mul hℓ.le]; grind
      simp only [Function.comp]
      rw [f, ὇, Ħ, ← Ἶ]
      exact Ú (å (Ľ a.le e 5) (by rw [← exp_nat_mul]; grind)) (Ď _).le
  filter_upwards [j.eventually (ᾳ (Ã: (0 : ℝ) < 1 / (|K| + 1))),
    ζ (1 : ℝ), Ĉ.eventually (í (1 : ℝ))] with y h1 hy hℓ
  let a := Č hy; let hξ0 : 0 ≤ Ű y := Ē a.le (rpow_nonneg (ň hy).le _)
  let hξL : Ű y ≤ log y := Ἠ a.le (one_le_rpow hℓ À)
  let c := ġ (y ^ (1 / Ű y))
  let d : Ű y ^ 2 * log y ^ 3 ≤ log y ^ 5 := by
    calc Ű y ^ 2 * log y ^ 3 ≤ log y ^ 2 * log y ^ 3 := by gcongr
      _ = log y ^ 5 :=Ä
  let g :=
    (Ø h1 (ι K)).trans (ö (mul_one_div _ _) ((ϴ À).2 À))
  exact (show K * Ű y ^ 2 * log y ^ 3 * ù (y ^ (1 / Ű y)) ≤ |K| * (Ű y ^ 2 * log y ^ 3) * ù (y ^ (1 / Ű y)) by
    rw [Ζ K]; exact Ú (Ú (le_abs_self K) Ã) c.le).trans <|
    (Ú (Ø d (ι K)) c.le).trans (by rw [Ζ]; exact g)
lemma Ἳ (C : ℝ) (hC : 0 ≤ C) : ∀ᶠ y : ℝ in atTop,
    č (exp 32) y * (1 + C * Ű y ^ 2 * ù (y ^ (1 / Ű y))) ≤
      1 + log (log y) ^ 2 / (12 * log y ^ 2) := by
  set A := 5 * exp 32 * (exp 32 ^ 2 * 32 ^ 5) with l
  let c := tendsto_pow_atTop (α := ℝ) ὏
  filter_upwards [ϰ (2 * C), Ī.eventually (í (1 : ℝ)),
    (c.comp Ī).eventually (í (A + 1)),
    (c.comp (Ī.comp Ī)).eventually (í (12 * (2 * A + 1)))]
    with y hPNT hL1 hL2 hΛ
  simp at hL2 hΛ
  set L := log y; set b := C * Ű y ^ 2 * ù (y ^ (1 / Ű y))
  let hL : 0 < L :=À
  let e : 0 ≤ b := by have := ġ (y ^ (1 / Ű y)); exact Ã
  let k : b * L ^ 2 ≤ 1 / 2 :=
    (Ø (῀ hL1 (À: 2 ≤ 3)) e).trans
      (by linarith [hPNT, show 2 * (b * L ^ 3) = 2 * C * Ű y ^ 2 * log y ^ 3 * ù (y ^ (1 / Ű y)) by dsimp [b, L]; ring])
  let hδ : č (exp 32) y ≤ exp (A / L ^ 2) := by
    rw [č, log_exp, ũ Ã, ģ]
    let a : log (1 + exp 32 ^ 2 * 32 ^ 5 / L ^ 2) ≤ exp 32 ^ 2 * 32 ^ 5 / L ^ 2 := by
      exact Ñ (é (Ã:0 < 1 + exp 32 ^ 2 * 32 ^ 5 / L ^ 2))
    exact å (Ú a Ã) (by rw [l]; ring)
  set v := A / L ^ 2 + b
  let f : 0 ≤ v :=Ã
  let j : v * L ^ 2 ≤ A + 1 / 2 := ö (show v * L ^ 2 = A + b * L ^ 2 by dsimp [v]; field_simp) À
  let g : v ≤ 1 := le_of_mul_le_mul_right (Á: v * L ^ 2 ≤ 1 * L ^ 2) Ã
  let d : exp v ≤ 1 + 2 * v := by
    have := (ύ.1 (abs_exp_sub_one_sub_id_le (by rw [ᾞ f]; exact g))).2; exact Â
  let m : 2 * v ≤ log (log y) ^ 2 / (12 * L ^ 2) := (ÿ Ã).2 Â
  exact Û (ķ hδ (by simpa [add_comm] using œ b) À (Ď _).le) <|
    (Ħ _ _).symm ▸ d.trans À
lemma ἑ : ∃ R : ℝ, ∀ y ≥ R,
    let L := log y; let m := log (log (3 * y)); let ξ := Ű y; let a := log m
    3 ≤ y ∧ 1 < y ∧ 100 ≤ m ∧ 100 ≤ a ∧ 100 ≤ m ^ (1 / 5 : ℝ) ∧
    log L ≤ m ∧ m - 1 ≤ log L ∧ 24 * m ≤ ξ ∧ 16 * m ^ 2 ≤ L ∧
    log ξ ≤ m ∧ 2 ≤ y ^ (1 / ξ) ∧
    ∀ (lower : Bool) (s : ℝ), Ϧ lower ≤ s → s ≤ ξ →
      exp (-(ξ * log ξ) + 3 / 2 * ξ * a) ≤ č s y * á lower s := by
  obtain ⟨C, N⟩ := ῂ; obtain ⟨Έ, T⟩ := Ν
  set q := max C 0; set c := max 100 (max (2 * (q + 5 * log 128)) q)
  let W : ∀ (l : Bool) (t : ℝ), 3 ≤ t → exp (-(t * log t) - t * log (log t) - q * t) ≤ á l t := fun l t ht ↦ by
    rw [Ἅ]; exact Û (ģ.2 (Ó (ē C 0))) (N _ t ht)
  let G : ∀ᶠ x : ℝ in atTop, (c + 10) + 8 * log x ≤ x := by
    filter_upwards [isLittleO_log_id_atTop.bound (Ç: (0 : ℝ) < 1 / 16), í (2 * (c + 10)), í (1 : ℝ)] with x Z h1 Y
    rw [š (Ė Y), id, š Á] at Z; exact Á
  obtain ⟨R, K⟩ := Ŝ.1 <| (í (3 : ℝ)).and <| (í Έ).and <|
    (Ĉ.eventually (í c)).and <| ((Ī.comp Ĉ).eventually (í c)).and <|
    (((ᾲ (Ç: (0 : ℝ) < 1 / 5)).comp Ĉ).eventually (í c)).and <| Ĉ.eventually G
  refine ⟨R, fun y hy ↦ ?_⟩
  obtain ⟨F, z, E, e, hμU, H⟩ := K y hy; simp only [Function.comp] at e hμU
  obtain ⟨n, -, -, M⟩ := T y z
  set L := log y; set m := log (log (3 * y)); set ξ := Ű y; set a := log m
  let d := Č n; let f := ň n; let hξ0 : 0 < ξ := ϥ d (İ f _)
  let b : 100 ≤ c := ē _ _; let X : 0 ≤ q := ð _ _
  let o : log (3 * y) = log 3 + L := ś Ç Á
  let hℓ1 : log L ≤ m := ì d (by rw [o]; linarith [ľ])
  let hℓ2 : m - 1 ≤ log L := by
    have := ì (by rw [o]; linarith [ľ]) (show log (3 * y) ≤ exp 1 * L by rw [o]; nlinarith [ì Ç F, œ (1 : ℝ)])
    rw [ś (Ď 1).ne' d.ne', log_exp] at this; exact Á
  let vξ : log ξ = log L - 11 / 5 * a := by rw [show ξ = L / m ^ (11 / 5 : ℝ) from rfl, Ť d.ne' (İ f _).ne', log_rpow f]
  let J : 24 * m ≤ ξ := (log_le_log_iff Ã hξ0).1 (by rw [ś Ç f.ne']; linarith [é (Ç: (0 : ℝ) < 24)])
  let P : 16 * m ^ 2 ≤ L := (log_le_log_iff Ã d).1 (by rw [ś Ç Ã, ἧ]; push_cast; linarith [é (Ç: (0 : ℝ) < 16)])
  let Ὲ : m / 2 ≤ log (ξ / 2) := by rw [Ť hξ0.ne' ϣ.ne']; exact Ñ (é ϣ)
  let h9 : 4 * a + c ≤ log ξ :=À
  let u : log ξ ≤ m :=À
  refine ⟨F, n, Û b E, Û b e, Û b hμU, hℓ1, hℓ2, J, P, u, M, fun lower s hs hsξ ↦ ?_⟩
  let A := Û (Ń lower) hs
  let r : ∀ t, 3 ≤ t → t ≤ ξ → log (log t) ≤ a := fun t ht htξ ↦ ì (Č Á) (Û (ì Á htξ) u)
  let Y := Û (Û (ē _ _) (ð _ _)) e
  let V : q ≤ c := Û (ð _ _) (ð _ _)
  rcases Ἑ s (ξ / 2) with k | k
  · set p := max s 3; let j : 3 ≤ p := ð s 3; let B : p ≤ ξ / 2 := ᾮ k Á
    have : p * log p ≤ ξ / 2 * log ξ := ķ B (ì Á Á) (Ė Á) Á
    have := r p j Á
    exact Û (ģ.2 Â) <| Û (W lower p j) <|
      (ἇ lower (ē _ _)).trans <| le_mul_of_one_le_left (ĕ lower s).le (ſ A y)
  · let D : 3 ≤ s := by linarith
    let hδ : exp (s * (3 * a - 5 * log 128)) ≤ č s y := by
      set w := ξ ^ 2 * m ^ 5 / (128 * L ^ 2)
      let g : 0 < w :=Ã
      let Z : w ≤ s ^ 2 * log s ^ 5 / L ^ 2 := by
        have := Û Ὲ (ì Á k.le)
        exact ö (Ä: w = (ξ / 2) ^ 2 * (m / 2) ^ 5 / L ^ 2) Ë
      let Q : 5 * log w = 3 * a - 5 * log 128 := by
        rw [Ť Ã Ã, ś Ã Ã, ś Ç Ã, ἧ, ἧ, ἧ, vξ]; exact É
      exact ö (show exp (s * (3 * a - 5 * log 128)) = w ^ (5 * s) by rw [ũ g, ← Q]; congr 1; ring) <| Ὧ g.le Á Á
    let S : exp (-(s * log s) - s * a - q * s) ≤ á lower s := Û (ģ.2 (Ó (r s D hsξ))) (W lower s D)
    have := ì Á hsξ; have := Ė (Ç: (1 : ℝ) ≤ 128)
    exact Û (ģ.2 Â) <| (Ħ _ _).symm ▸ ķ hδ S (Ď _).le (Ņ A y).le
lemma ῰f (d : Ġ) : ∃ C, 0 ≤ C ∧ ∀ (a : Bool) (y s : ℝ), 1 < y → Ϧ a ≤ s →
    s ≤ Ű y → 3 ≤ Ű y → 2 ≤ y ^ (1 / Ű y) →
    ∑ p ∈ (Þ a y (y ^ (1 / s))).filter (fun p : ℕ ↦ y ^ (1 / Ű y) ≤ p),
        Ļ (!a) (log y / log p - 1) / (p * log (y / p)) ≤
      (Ļ a s - (if a then 0 else max (3 - s) 0)) / log y +
        C * s ^ 2 * á a s * ù (y ^ (1 / Ű y)) / log y := by
  obtain ⟨C, c, m⟩ := ῰m d
  refine ⟨432 * C, by grind, fun a y s hy hs hsξ hξ3 hw2 ↦ ?_⟩
  let g := Č hy; let j := Û (Ń a) hs; let e := ġ (y ^ (1 / Ű y))
  cases a
  · simp only [ᾕ, Ἀ, ἂ, ite_false]
    have f : (Þ false y (y ^ (1 / s))).filter (fun p : ℕ ↦ y ^ (1 / Ű y) ≤ p) =
        (Ý (y ^ (1 / max s 3))).filter (fun p : ℕ ↦ y ^ (1 / Ű y) ≤ p) := by
      ext p; simp only [ë, Ĳ, ó, ἂ, false_or]
      rw [ϔ hy À (ĺ p)]; tauto
    rw [f]
    let hα : max s 3 ≤ Ű y := ᾮ hsξ hξ3
    refine (m Ĥ y (max s 3) (Ű y) hy À hα hw2
      (ἃ.antitoneOn _) (fun t _ ↦ (Ὑ t).le)).trans (ŗ ?_ ?_)
    · let b : ∫ t in max s 3..Ű y, Ĥ (t - 1) / (t - 1) ≤ ∫ t in Ioi (max s 3), Ĥ (t - 1) / (t - 1) := by
        rw [ϩ hα]
        exact setIntegral_mono_set (ϑ (ð s 3))
          (ae_restrict_of_forall_mem ŕ fun t ht ↦ Ē (Ὑ _).le (Ò (ht.out) (ð s 3))) Ioc_subset_Ioi_self.eventuallyLE
      exact ß (Ñ (Ἣ s)) g.le
    · let l := ἟ true false (À: 1 ≤ max s 3)
      let o : á false (max s 3) = á false s := by
        rcases ě s 3 with h | h
        · rw [ę h, ń ø, ń h]
        · rw [ï h]
      rw [Ἀ, o] at l
      let n : max s 3 ^ 2 ≤ 9 * s ^ 2 := by rcases ě s 3 with h | h <;> [rw [ę h]; rw [ï h]] <;> nlinarith
      let k := ĕ false s
      exact ß (å (Ú (Ø (Â: Ĥ (max s 3 - 1) ≤ 432 * s ^ 2 * á false s) c) e.le) Ä) g.le
  · simp only [ᾟ, Ų, ᾰ, ὓ]
    refine Û (m (Ļ false) y s (Ű y) hy hs hsξ hw2 ((ώ false).antitoneOn _) (fun t _ ↦ ἖ false t)) (ŗ ?_ ?_)
    · let b : ∫ t in s..Ű y, Ļ false (t - 1) / (t - 1) ≤ ∫ t in Ioi s, Ļ false (t - 1) / (t - 1) := by
        rw [ϩ hsξ]
        exact setIntegral_mono_set (ϱ hs)
          (ae_restrict_of_forall_mem ŕ fun t ht ↦ Ē (἖ _ _) À) Ioc_subset_Ioi_self.eventuallyLE
      rw [Ἀ, ἡ hs]; exact ß b g.le
    · let l := ἟ false true j; let k := ĕ true s
      exact ß (å (Ú (Ø (Â: Ļ false (s - 1) ≤ 432 * s ^ 2 * á true s) c) e.le) Ä) g.le
lemma ῰g {c b : ℝ} (t : ∀ z ≥ 2, |R z * log z - c| ≤ b * ù z) {a : Bool} {y s : ℝ}
    (j : 1 < y) (r : Ϧ a ≤ s) (rξ : s ≤ Ű y) (hξ3 : 3 ≤ Ű y) (k : 2 ≤ y ^ (1 / Ű y)) :
    ᾪ a y (y ^ (1 / s)) ≤ (if a then 0 else c * max (3 - s) 0 / log y) +
      6 * b * s ^ 2 * á a s * ù (y ^ (1 / Ű y)) / log y := by
  let e := Δ (Û (ι _) (t 2 ø)) (ġ 2)
  let n := Č j; let v := Û (Ń a) r; let l := ġ (y ^ (1 / Ű y))
  let m : 0 ≤ 6 * b * s ^ 2 * á a s * ù (y ^ (1 / Ű y)) / log y := by
    have := ĕ a s; exact Ã
  cases a
  · simp only [ἂ, ite_false]
    let f : ∀ p : ℕ, ¬ (p : ℝ) ^ 3 < y ↔ y ^ (1 / 3 : ℝ) ≤ p := fun p ↦ by
      rw [ᾭ, one_div, rpow_inv_le_iff_of_pos À (Ĝ p) À]; norm_cast
    rcases ě 3 s with o | o
    · have : ᾪ false y (y ^ (1 / s)) = 0 := by
        rw [ᾪ, ite_eq_right_iff.2 È]
        refine ὐ fun p hp ↦ ?_
        rw [ë, ó] at hp
        exact absurd ((f p).1 hp.2) (not_le.2 (hp.1.2.trans_le (â j.le À o)))
      rw [this, ę À]; simpa using m
    · rw [ᾪ, ite_eq_right_iff.2 È, Ά fun p _ ↦ f p,
        ᾶ (â j.le À o), ï À, ń o]
      let d := â j.le À hξ3
      let g := â j.le À rξ
      let w := (ύ.1 (t _ (Û k d))).2; let A := (ύ.1 (t _ (Û k g))).1
      rw [Ň À] at w A
      let e1 := ž À d; let e2 := ž À g
      let x : R (y ^ (1 / 3 : ℝ)) ≤ 3 * (c + b * ù (y ^ (1 / Ű y))) / log y := (ÿ n).2 Â
      let B : s * (c - b * ù (y ^ (1 / Ű y))) / log y ≤ R (y ^ (1 / s)) := (ü n).2 <| by
        let q : c - b * ù (y ^ (1 / Ű y)) ≤ R (y ^ (1 / s)) * (log y / s) :=Â
        have := Ø q (À: (0 : ℝ) ≤ s)
        rwa [show s * (R (y ^ (1 / s)) * (log y / s)) = R (y ^ (1 / s)) * log y by field_simp] at this
      let u : 3 * (c + b * ù (y ^ (1 / Ű y))) / log y - s * (c - b * ù (y ^ (1 / Ű y))) / log y ≤
          c * (3 - s) / log y + 6 * b * ù (y ^ (1 / Ű y)) / log y := by
        rw [← sub_div, ← add_div]; refine ß ?_ n.le
        exact Ó (þ (þ e l.le) (Á: (0 : ℝ) ≤ 3 - s))
      have : 6 * b * ù (y ^ (1 / Ű y)) ≤ 6 * b * s ^ 2 * 1 * ù (y ^ (1 / Ű y)) := by
        nlinarith [show (1 : ℝ) ≤ s ^ 2 by nlinarith, þ e l.le]
      exact Û (À: R (y ^ (1 / 3 : ℝ)) - R (y ^ (1 / s)) ≤ _) (ŗ ø (ß this n.le))
  · simp only [ᾪ, ᾰ, zero_add]; exact m
lemma ᾫ (A : Ġ)
    (Φ : ℕ → Bool → ℝ → ℝ → ℝ) (M : Bool → ℝ → ℝ → ℝ)
    (R : ∀ l y s, 1 < y → 0 ≤ M l y s)
    (k : ∃ c, ∀ y ≥ c, ∀ (l : Bool) (r : ℕ) (s : ℝ), 1 < y → Ϧ l ≤ s → s ≤ Ű y →
      2 * log y / log (log y) < (r : ℝ) + 2 → Φ (r + 1) l y s = Φ r l y s)
    (n : ∀ Y > 1, ∃ B ≥ 0, ∀ (r : ℕ) (l : Bool) (y s : ℝ), 1 < y → y ≤ Y → Ϧ l ≤ s → s ≤ Ű y → Φ r l y s ≤ B)
    (u : ∃ c, ∀ y ≥ c, ∀ (l : Bool) (s : ℝ), Ϧ l ≤ s → s ≤ Ű y → Φ 0 l y s ≤ č s y * á l s / log y ^ 4)
    (v : ∃ c o, 0 ≤ o ∧ ∀ y ≥ c, ∀ (r : ℕ) (l : Bool) (s : ℝ), Ϧ l ≤ s → s ≤ Ű y →
      ∃ T ⊆ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ y ^ (1 / Ű y) ≤ p),
        Φ (r + 1) l y s ≤ M l y s + č s y * á l s / log y ^ 4 +
          o * s ^ 2 * á l s * ù (y ^ (1 / Ű y)) / log y +
          ∑ p ∈ T, (Φ r (!l) (y / p) (log y / log p - 1) - M (!l) (y / p) (log y / log p - 1)) / p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (l : Bool) (y s : ℝ), 1 < y → Ϧ l ≤ s → s ≤ Ű y →
      Φ r l y s ≤ M l y s + K * č s y * á l s / log y ^ 2 := by
  obtain ⟨῜, ῠ⟩ := k; obtain ⟨ῤ, Ὶ⟩ := u; obtain ⟨Ί, o, ῕, ῏⟩ := v
  obtain ⟨ῑ, ῥ, x, ῌ⟩ := ῰n A; obtain ⟨῞, Ῠ⟩ := Ν
  obtain ⟨Έ, ῐ⟩ := Ŝ.1 ((Ἥ.and (Ἳ ῑ x)).and (ϰ o))
  set c := max (max (max ῥ ῜) (max ῞ (max ῤ Ί))) (max Έ 3)
  let ῔ : 1 < c := Ŷ Ç (ό (ð Έ 3) (ð _ _))
  obtain ⟨B, ῖ, ΰ⟩ := n c ῔
  set Ξ := log c / log (log 3) ^ (11 / 5 : ℝ)
  set K := max 24 (6 * B * log c ^ 2 / ñ Ξ)
  let H : 24 ≤ K := ē _ _
  let U : 1 ≤ K :=Á
  let f : ∀ {y a : ℝ}, c < y → a ≤ c → a ≤ y := fun hy ha ↦ Û ha hy.le
  suffices ∀ (r : ℕ) (l : Bool) (y s : ℝ), 1 < y → Ϧ l ≤ s → s ≤ Ű y →
      Φ r l y s ≤ M l y s + K * (((r : ℝ) + 1) / (r + 2)) * č s y * á l s / log y ^ 2 by
    refine ⟨K, U, fun r l y s hy hs hsξ ↦ Û (this r l y s hy hs hsξ) ?_⟩
    let m : ((r : ℝ) + 1) / (r + 2) ≤ 1 := (ϴ Ã).2 Á
    have := (Ņ (Û (Ń l) hs) y).le; have := (ĕ l s).le; have := Č hy
    gcongr; exact (ὴ Á m)
  let Q : ∀ (r : ℕ) (l : Bool) (y s : ℝ), 1 < y → y ≤ c → Ϧ l ≤ s → s ≤ Ű y →
      Φ r l y s ≤ M l y s + K * (((r : ℝ) + 1) / (r + 2)) * č s y * á l s / log y ^ 2 := by
    intro r l y s hy b hs hsξ
    let Ὴ := Č hy; let d := Û (Ń l) hs; let ῗΞ := Œ Ξ
    let ῡ : ñ Ξ / 3 ≤ á l s := Û (ß (ŝ (Û hsξ (ῄ hy b))) Ç) (Ἄ l s).1
    let hφ : (1 : ℝ) / 2 ≤ ((r : ℝ) + 1) / (r + 2) := (Ŋ ϣ Ã).2 Á
    let m : B ≤ K * ((1 / 2) * (ñ Ξ / 3)) / log c ^ 2 := by
      let Z : 6 * B * log c ^ 2 ≤ K * ñ Ξ := (ü ῗΞ).1 (ð _ _)
      rw [ÿ (by have := Č ῔; positivity)]; exact Á
    let q : K * ((1 / 2) * (ñ Ξ / 3)) ≤ K * (((r : ℝ) + 1) / (r + 2)) * č s y * á l s := by
      let hδ := ſ d y; have := ĕ l s
      exact (Ø (ķ hφ (Â: ñ Ξ / 3 ≤ č s y * á l s) Ã Ã)
        Á).trans_eq Ä
    let ῎ : log y ^ 2 ≤ log c ^ 2 := Ľ Ὴ.le (ì Á b) 2
    linarith [ΰ r l y s hy b hs hsξ, R l y s hy, Û m (div_le_div₀ (ό Ã q) q Ã ῎)]
  intro r; induction r with
  | zero =>
    intro l y s hy hs hsξ
    rcases Ἑ y c with b | b
    · exact Q 0 l y s hy b hs hsξ
    let Ὲ := f b (ό (ð Έ 3) (ð _ _))
    let ῝ : 1 ≤ log y :=Ò (ì Ç Ὲ) (ľ)
    let g : 0 ≤ č s y * á l s / log y ^ 2 := by have := Ņ (Û (Ń l) hs) y; have := ĕ l s; exact Ã
    let m : č s y * á l s / log y ^ 4 ≤ K * (((0 : ℕ) + 1 : ℝ) / ((0 : ℕ) + 2)) * č s y * á l s / log y ^ 2 := by
      let Ή : (1 : ℝ) ≤ log y ^ 2 :=Â
      exact ö (Ä: _ = (č s y * á l s / log y ^ 2) / log y ^ 2) <|
        (Ἠ g Ή).trans <| å (Â: _ ≤ K * (1 / 2) * (č s y * á l s / log y ^ 2)) É
    linarith [Ὶ y (f b (by simp [c])) l s hs hsξ, R l y s hy]
  | succ r IH =>
    intro l y s hy hs hsξ
    rcases Ἑ y c with b | b
    · exact Q (r + 1) l y s hy b hs hsξ
    let Ὴ := Č hy; let d := Û (Ń l) hs
    by_cases hdeep : 2 * log y / log (log y) < (r : ℝ) + 2
    · rw [ῠ y (f b (by simp [c])) l r s hy hs hsξ hdeep]
      let hφ : ((r : ℝ) + 1) / (r + 2) ≤ (((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2) := by
        push_cast; rw [Ŋ Ã Ã]; exact Â
      have := (Ņ d y).le; have := (ĕ l s).le
      exact Û (IH l y s hy hs hsξ) Ë
    · obtain ⟨⟨hΛ, hδ⟩, Z⟩ := ῐ y (f b (by simp [c]))
      obtain ⟨T, P, J⟩ := ῏ y (f b (by simp [c])) r l s hs hsξ
      set L := log y; set ξ := Ű y; set w := y ^ (1 / ξ); set Λ := log (log y); set G := á l s
      set D := č s y * G / L ^ 2; set ε := Λ ^ 2 / (12 * L ^ 2); set φ : ℝ := ((r : ℝ) + 1) / (r + 2)
      let g : 0 ≤ D := by have := Ņ d y; have := ĕ l s; exact Ã
      let hφ1 : φ ≤ 1 := (ϴ Ã).2 Á
      let ῦ : o * s ^ 2 * G * ù w / L ≤ D / L ^ 2 := by
        let hξ0 : 0 < ξ :=Ò (d) (hsξ)
        let N : s ^ 2 ≤ ξ ^ 2 :=Ë
        let ῢ := ġ w; let ῡ := ĕ l s; let hδs := ſ d y
        rw [show D / L ^ 2 = č s y * G / L ^ 4 by dsimp [D]; ring, Ŋ Ὴ Ã]
        calc o * s ^ 2 * G * ù w * L ^ 4 = G * (o * s ^ 2 * L ^ 3 * ù w) * L := by ring
          _ ≤ G * (o * ξ ^ 2 * L ^ 3 * ù w) * L :=Ë
          _ ≤ G * 1 * L :=Ë
          _ ≤ č s y * G * L := by simpa [Ζ] using Ú hδs Ã
      let Ῐ : ∑ p ∈ T, (Φ r (!l) (y / p) (L / log p - 1) - M (!l) (y / p) (L / log p - 1)) / p ≤ K * φ * D * (1 + ε) := by
        set S : ℕ → ℝ := fun p ↦ č (L / log p - 1) (y / p) * á (!l) (L / log p - 1) / (p * log (y / p) ^ 2)
        let m : ∑ p ∈ T, (Φ r (!l) (y / p) (L / log p - 1) - M (!l) (y / p) (L / log p - 1)) / p ≤
            K * φ * ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p), S p := by
          rw [mul_sum]
          refine Û (Ĭ fun p hp ↦ ?_) (đ P fun p hp _ ↦ ?_)
          · obtain ⟨t, ῍⟩ := ë.1 (P hp)
            let C := Ş hy d t
            let V := (Ü (à t)).one_lt
            let ΐ := IH (!l) (y / p) (L / log p - 1) ((one_lt_div Ã).2 C) (ὢ hy hs t) (ῃ hy V C ῍)
            exact å (ß (sub_le_iff_le_add'.2 ΐ) (Ĝ p)) (by dsimp [S, φ]; field_simp)
          · let ῒ := ὢ hy hs (ë.1 hp).1
            have := Ņ (Û (Ń _) ῒ) (y / p); have := ĕ (!l) (L / log p - 1)
            dsimp [S, φ]; exact Ã
        let F := ῌ l y s (f b (by simp [c])) hs
        let E := ᾷ d (one_le_exp (Ç: (0 : ℝ) ≤ 32)) y
        let ῧ : 0 ≤ 1 + ῑ * ξ ^ 2 * ù w := by have := ġ w; exact Ã
        have Ῑ : ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p), S p ≤ D * (1 + ε) :=
          F.trans <| Û (Ú (ß (Ú E (ĕ l s).le) Ã) ῧ) <|
            (by dsimp [D]; ring : _ = D * (č (exp 32) y * (1 + ῑ * ξ ^ 2 * ù w))).trans_le <| Ø hδ g
        exact Û m <| å (Ø Ῑ Ã) Ä
      let z : 2 * ε ≤ (((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2) - φ := by
        let ῟ : ((r : ℝ) + 2) * Λ ≤ 2 * L := (ÿ Á).1 (ᾭ.1 hdeep)
        let N : ((r : ℝ) + 2) * (r + 3) * Λ ^ 2 ≤ 6 * L ^ 2 := by
          let m : ((r : ℝ) + 2) ^ 2 * Λ ^ 2 ≤ 4 * L ^ 2 := by
            have := Ľ Ã ῟ 2; ring_nf at this ⊢; exact Á
          exact Â
        let e : (((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2) - φ = 1 / ((r + 2) * (r + 3)) := by dsimp [φ]; push_cast; exact Å
        rw [e, ÿ Ã, show 2 * ε * ((r + 2) * (r + 3)) = ((r + 2) * (r + 3) * Λ ^ 2) / (6 * L ^ 2) by dsimp [ε]; field_simp; ring]
        exact (ϴ Ã).2 N
      let W : 2 * (D / L ^ 2) ≤ K * ε * D := by
        let hεL : 1 / (12 * L ^ 2) ≤ ε := ß Â Ã
        have : 2 / L ^ 2 ≤ K * ε := ö (show 2 / L ^ 2 = 24 * (1 / (12 * L ^ 2)) by ring) (ķ H hεL Ã Á)
        exact ö (show 2 * (D / L ^ 2) = 2 / L ^ 2 * D by ring) (Ú this g)
      let j : 2 * (D / L ^ 2) + K * φ * D * (1 + ε) ≤ K * ((((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2)) * D := by
        let hε0 : 0 ≤ ε :=Ã
        let hφ1 : φ ≤ 1 := div_le_one_of_le₀ Á Ã
        let m : ε + φ * (1 + ε) ≤ (((r + 1 : ℕ) : ℝ) + 1) / (((r + 1 : ℕ) : ℝ) + 2) := by nlinarith only [z, hφ1, hε0]
        exact Û (ŗ W ø) <| ö (show K * ε * D + K * φ * D * (1 + ε) = K * (ε + φ * (1 + ε)) * D by ring) <|
          Ú (Ø m Á) g
      let X : č s y * G / L ^ 4 = D / L ^ 2 := by dsimp [D]; ring
      exact Û (Û J (ŗ (ŗ (ŗ ø (X ▸ ø)) ῦ) Ῐ)) <|
        (show M l y s + D / L ^ 2 + D / L ^ 2 + K * φ * D * (1 + ε) = M l y s + (2 * (D / L ^ 2) + K * φ * D * (1 + ε)) by ring).trans_le <|
          (ŗ ø j).trans_eq (by dsimp [D]; ring)
lemma ῰j (e : Ġ) {d B : ℝ} (E : 0 < d) (῍ : ∀ z ≥ 2, |R z * log z - d| ≤ B * ù z) :
    ∃ c₇ : ℝ, 0 ≤ c₇ ∧ ∀ (r : ℕ) (b : Bool) (y s : ℝ), 1 < y → Ϧ b ≤ s →
      s ≤ Ű y → ū b r y (y ^ (1 / s)) ≤ d * (Ļ b s / log y + c₇ * č s y * á b s / log y ^ 2) := by
  let ῐ := Δ (Û (ι _) (῍ 2 ø)) (ġ 2)
  obtain ⟨Ὲ, Ή, n⟩ := ῰f e; obtain ⟨Ὶ, Q⟩ := Ὠ
  obtain ⟨X, Z⟩ := Ν; obtain ⟨W, x⟩ := ἑ
  obtain ⟨῔, M⟩ := Ὗ e
  obtain ⟨Ῐ, H⟩ := Ŝ.1 (Ĉ.eventually (í ῔))
  obtain ⟨K, ῎, ῏⟩ := ᾫ e (fun r l y s ↦ ū l r y (y ^ (1 / s))) (fun l y s ↦ d * Ļ l s / log y)
    (fun l y s hy ↦ by have := ἖ l s; have := Č hy; positivity)
    ⟨Ὶ, fun y hy l r s _ _ _ hd ↦ Q y hy l r (y ^ (1 / s)) hd⟩
    (fun Y _ ↦ ⟨exp (ϧ Y), (Ď _).le, fun r l y s hy hyY hs _ ↦ by
      let f : ū l r y (y ^ (1 / s)) ≤ exp (ϧ (y ^ (1 / s))) := Û (ἐ _ _ _ _) <|
        (Ĭ fun k _ ↦ by have := Ž (y ^ (1 / s)); split_ifs <;> [exact ø; positivity]).trans <|
          (by rw [sum_range_succ']; linarith : _ ≤ ∑ k ∈ range (r + 1), ϧ (y ^ (1 / s)) ^ k / (Ģ k)).trans
            (Real.sum_le_exp_of_nonneg (Ž _) (r + 1))
      let ῕ : y ^ (1 / s) ≤ Y := Û (å (â hy.le Ϥ (Û (Ń l) hs)) È) hyY
      exact Û f <| ģ.2 <| đ (fun p hp ↦ by rw [ó] at hp ⊢; exact ⟨hp.1, hp.2.trans_le ῕⟩) fun _ _ _ ↦ by positivity⟩)
    ⟨2, fun y hy l s hs _ ↦ by rw [῰e]; have := Ņ (Û (Ń l) hs) y; have := ĕ l s; have := Č (Á: (1 : ℝ) < y); positivity⟩
    ⟨max (max X W) Ῐ, d * Ὲ + 6 * B, by positivity, fun y hy r l s hs hsξ ↦ by
      obtain ⟨-, hξ32, -, g⟩ := Z y (Û (ē X W) (Û (ē _ _) hy))
      obtain ⟨ῗ, c, j, A, -, hℓ1, -, D, -, ῒ, -, ῑ⟩ := x y (Û (ð X W) (Û (ē _ _) hy))
      let Ὴ := H y (Û (ð _ _) hy)
      set L := log y; set ξ := Ű y; set w := y ^ (1 / ξ); set m := log (log (3 * y)); set a := log m
      let hL := Č c; let N := Û (Ń l) hs; let hξ3 : 3 ≤ ξ :=À
      set S := (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p)
      refine ⟨S, Finset.Subset.rfl, ?_⟩
      let ΐ : ū l (r + 1) y w ≤ č s y * á l s / L ^ 4 := by
        let U : w ≤ y := å (â c.le Ϥ Á) È
        let Έ : ϧ w ≤ 2 * m :=Ò (M w g) (ì (Č Á) (ì Á U))
        let Ί : 2 * exp 1 * (2 * m) ≤ ξ - 2 := by nlinarith only [Η, D, j]
        let V : ū l (r + 1) y w ≤ 2 * (exp 1 * (2 * m) / (ξ - 2)) ^ (ξ - 2) := by
          let f := ὲ l (r + 1) c Á (by rwa [← one_div]) Ί; rwa [← one_div] at f
        have P : 2 * (exp 1 * (2 * m) / (ξ - 2)) ^ (ξ - 2) * L ^ 4 ≤ exp (-(ξ * log ξ) + 3 / 2 * ξ * a) := by
          let T : L ^ 4 = exp (4 * log L) := by rw [show (4 : ℝ) * log L = log (L ^ 4) by rw [ἧ]; simp, ť Ã]
          rw [ἀ Ã Á, T]
          refine (show 2 * exp (-((ξ - 2) * log (ξ - 2)) + (ξ - 2) * log (2 * m) + (ξ - 2)) * exp (4 * log L) =
            exp (log 2 + (-((ξ - 2) * log (ξ - 2)) + (ξ - 2) * log (2 * m) + (ξ - 2)) + 4 * log L) by simp [Ħ, ť ϣ]).trans_le (ģ.2 ?_)
          let t : ξ * log ξ - (ξ - 2) * log (ξ - 2) ≤ 2 * log ξ + 2 := by
            have := é (ϥ (Á: 0 < ξ) (Á: 0 < ξ - 2))
            rw [Ť Á Á] at this
            let f := Ø this (Á: 0 ≤ ξ - 2)
            have : ξ - 2 ≠ 0 :=À
            rw [show (ξ - 2) * (ξ / (ξ - 2) - 1) = 2 by field_simp; ring] at f; exact Á
          let Ῑ : log 2 ≤ 1 :=Ñ (é ϣ)
          let G : log (2 * m) ≤ 1 + a := by rw [ś ϣ.ne' Á]; exact Á
          let f : (ξ - 2) * log (2 * m) ≤ ξ + ξ * a :=
            (Û (Ú (Á: ξ - 2 ≤ ξ) (Ė Á)) (Ø G Á)).trans_eq Ä
          let u : 3 * ξ ≤ 1 / 2 * ξ * a :=Â
          exact Á
        rw [ÿ Ã]
        exact Û (Ú V Ã) (Û P (ῑ l s hs hsξ))
      let v := â c.le Á hsξ
      have q : (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ ¬ w ≤ p) = Þ l y w := by
        ext p; simp only [ë, Ĳ, ó, not_le]
        exact ⟨fun ⟨⟨⟨f, _⟩, u⟩, h3⟩ ↦ ⟨⟨f, h3⟩, u⟩, fun ⟨⟨f, h3⟩, u⟩ ↦ ⟨⟨⟨f, h3.trans_le v⟩, u⟩, h3⟩⟩
      let ῖ : ū l (r + 1) y (y ^ (1 / s)) ≤ ū l (r + 1) y w + ∑ p ∈ S, ū (!l) r (y / p) p / p + ᾪ l y (y ^ (1 / s)) := by
        rw [Ὦ, Ὦ l r y w, ← Ũ (Þ l y (y ^ (1 / s))) (fun p ↦ w ≤ p), q]
        linarith only [῰b l y w]
      let ῌ : ∑ p ∈ S, ū (!l) r (y / p) p / p =
          d * (∑ p ∈ S, Ļ (!l) (L / log p - 1) / (p * log (y / p))) +
          ∑ p ∈ S, (ū (!l) r (y / p) ((y / p) ^ (1 / (L / log p - 1))) - d * Ļ (!l) (L / log p - 1) / log (y / p)) / p := by
        rw [mul_sum, ← ί]; refine ď rfl fun p hp ↦ ?_
        let o := (ë.1 hp).1
        let J := (Ü (à o)).one_lt
        let C := Ş c N o
        rw [ὡ J C]; exact Å
      have F : d * (∑ p ∈ S, Ļ (!l) (L / log p - 1) / (p * log (y / p))) + ᾪ l y (y ^ (1 / s)) ≤
          d * Ļ l s / L + (d * Ὲ + 6 * B) * s ^ 2 * á l s * ù w / L := by
        refine å (ŗ (Ø (n l y s c hs hsξ hξ3 g) E.le) (῰g ῍ c hs hsξ hξ3 g)) ?_
        cases l <;> simp only [ἂ, ite_false, ᾰ, ὓ] <;> ring
      linarith⟩
  exact ⟨K / d, by positivity, fun r l y s hy hs hsξ ↦ å (῏ r l y s hy hs hsξ) Å⟩
end
section
open Real Filter Topology Finset
lemma έ (S : Ġ) : ∃ y₀ : ℝ, ∀ y ≥ y₀, ∀ (c : Bool) (s : ℝ),
    Ϧ c ≤ s → s ≤ Ű y → 1 + (#(ç c y (y ^ (1 / (Ű y - 1)))) : ℝ) ≤
      č s y * á c s * y / log y ^ 4 := by
  obtain ⟨Ῑ, ῔⟩ := ἑ; obtain ⟨῜, V⟩ := Ὗ S
  obtain ⟨ῡ, ῎⟩ := Ŝ.1 (Ĉ.eventually (í ῜))
  refine ⟨max Ῑ ῡ, fun y hy c s hs hsξ ↦ ?_⟩
  obtain ⟨῝, x, e, C, hμ100, hℓ1, -, J, ῍, Y, Ὴ, Ὶ⟩ := ῔ y ((ē _ _).trans hy)
  let ῗ := ῎ y ((ð _ _).trans hy)
  set L := log y; set m := log (log (3 * y)); set ξ := Ű y; set a := log m; set w := y ^ (1 / (ξ - 1))
  let o := Č x; let k := ň x; let hξ0 : 0 < ξ := ϥ o (İ k _)
  let ῠ : 2 ≤ w := Ὴ.trans (â x.le Á Á)
  let P : ϧ w ≤ 2 * m := by
    let ῒ : w ≤ y := (Ϣ x.le ((ϴ Á).2 Á)).trans_eq (rpow_one y)
    linarith [V w ῠ, ì (Č Á) (ì Á ῒ)]
  let ῖ : (#(ç c y w) : ℝ) ≤ exp (L + 2 * ξ - L / m) + 2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ) := by
    set u := ξ * (1 - 2 / m); set K := ⌊u⌋₊
    let hv : 1 / 2 ≤ 1 - 2 / m :=Ñ ((ü k).2 (Á: (2 : ℝ) ≤ 1 / 2 * m))
    let ῏ : ξ / 2 ≤ u :=Â
    let Xξ : u ≤ ξ := ὴ hξ0.le (sub_le_self _ Ã)
    let z : 0 < u :=Á
    let H := ᾼ z.le; let ῕ := Ἦ u
    rw [← card_filter_add_card_filter_not (fun d ↦ #d.primeFactors ≤ K)]; push_cast; gcongr
    · set D := (ç c y w).filter fun d ↦ #d.primeFactors ≤ K
      let hπ : (#(Ý w) : ℝ) ≤ 2 * w := by
        let ῐ : #(Ý w) ≤ ⌈w⌉₊ := (card_filter_le (range ⌈w⌉₊) Nat.Prime).trans (card_range _).le
        exact Ñ ((Nat.cast_le.2 ῐ).trans (Nat.ceil_lt_add_one (Á: 0 ≤ w)).le)
      let Z : (#D : ℝ) ≤ (K + 1) * (2 * w) ^ K := by
        rw [card_eq_sum_card_fiberwise (f := fun d ↦ #d.primeFactors) (t := range (K + 1)) (fun d hd ↦ by simp only [coe_filter, ᾠ, D] at hd; simpa [ἷ] using hd.2)]
        push_cast; refine (Ĭ (g := fun _ ↦ (2 * w) ^ K) fun l hl ↦ ?_).trans È
        let A : #(D.filter fun d ↦ #d.primeFactors = l) ≤ #((Ý w).powersetCard l) :=
          card_le_card_of_injOn Nat.primeFactors
            (fun d hd ↦ mem_powersetCard.2 ⟨õ (ë.1 (ë.1 hd).1).1, (ë.1 hd).2⟩)
            fun a ha b hb h ↦ by rw [← Ċ (ċ (ë.1 (ë.1 ha).1).1), ← Ċ (ċ (ë.1 (ë.1 hb).1).1), h]
        rw [card_powersetCard] at A
        exact (Nat.cast_le.2 (A.trans (Nat.choose_le_pow _ l))).trans <| by
          push_cast; exact (Ľ (ĺ _) hπ l).trans (῀ Á (ἷ.1 (mem_range.1 hl)))
      let U : (2 : ℝ) ^ u ≤ exp ξ := by rw [ũ ϣ, ģ]; nlinarith only [é ϣ, z, Xξ]
      let W : w ^ u ≤ exp (L - L / m) := by
        let N : u / (ξ - 1) ≤ 1 - 1 / m := by
          rw [ü Á]
          let ῐ : 1 ≤ ξ / m := (ÿ k).2 Á
          let ΐ : 0 ≤ 1 / m :=Ã
          linarith only [ῐ, ΐ, show u = ξ - 2 * (ξ / m) by simp only [u]; ring, show (1 - 1 / m) * (ξ - 1) = ξ - ξ / m - 1 + 1 / m by ring]
        rw [show w = y ^ (1 / (ξ - 1)) from rfl, ← rpow_mul Á, ũ Á, ģ]
        exact (show log y * (1 / (ξ - 1) * u) = L * (u / (ξ - 1)) by ring).trans_le <| (Ø N o.le).trans_eq Ä
      let Ή : (2 * w) ^ K ≤ exp ξ * exp (L - L / m) := by
        rw [← Ἴ]; exact (Ϣ Á H).trans <|
          (mul_rpow ϣ.le (Á: 0 ≤ w)).symm ▸ ķ U W Ã (Ď _).le
      exact Z.trans <| (ķ (by linarith only [H, Xξ, œ ξ] : (K : ℝ) + 1 ≤ exp ξ) Ή Ã (Ď _).le).trans_eq (by rw [← Ħ, ← Ħ]; congr 1; ring)
    · rw [Ά (p := fun d : ℕ ↦ ¬ #d.primeFactors ≤ K) (q := fun d : ℕ ↦ K + 1 ≤ #d.primeFactors) fun _ _ ↦ by omega]
      let Ῐ : 1 ≤ K := (Nat.one_le_floor_iff u).2 Á
      refine (ὠ Á (by split_ifs <;> omega) z (Ð (῕)) P (by nlinarith only [Η, ῏, J, k])).trans ?_
      rw [ἀ Ã z, show y = exp L from (ť Á).symm, Ζ, ← Ħ]
      refine Ø (ģ.2 ?_) Ç
      let v : 0 < 1 - 2 / m :=Á
      let ῌ : -1 ≤ (1 - 2 / m) * log (1 - 2 / m) := by simpa [mul_neg, mul_inv_cancel₀ v.ne'] using Ø (neg_inv_le_log v.le) v.le
      let B : 2 / m * log ξ ≤ 2 := by rw [Ŏ, ü k]; exact Á
      let G : ξ * log ξ - 3 * ξ ≤ u * log u := by
        rw [show u * log u = ξ * (1 - 2 / m) * (log ξ + log (1 - 2 / m)) by simp only [u, ś hξ0.ne' v.ne']]
        nlinarith only [B, ῌ, hξ0, show ξ * (1 - 2 / m) * (log ξ + log (1 - 2 / m)) = ξ * log ξ - ξ * (2 / m * log ξ) + ξ * ((1 - 2 / m) * log (1 - 2 / m)) by ring]
      let Ὲ : log (2 * m) ≤ 1 + a := by rw [ś ϣ.ne' k.ne']; exact Ñ (é ϣ)
      let ῞ : 0 ≤ log (2 * m) := Ė Á
      nlinarith only [G, Ὲ, ῞, Xξ, hξ0]
  let Έ : 4 * (ξ * m ^ 2) ≤ L := by
    let hξm : ξ = L / (m ^ 2 * m ^ (1 / 5 : ℝ)) := by
      dsimp only [ξ, Ű, L]; rw [show log (log (3 * y)) = m from rfl, ← Ἴ, ← rpow_add k]; norm_num; rfl
    rw [hξm, Ŏ, ἒ, ü Ã]; nlinarith only [hμ100, þ o.le (ἕ m)]
  let E : L ^ 4 = exp (4 * log L) := by rw [show (4 : ℝ) * log L = log (L ^ 4) by rw [ἧ]; norm_num, ť Ã]
  set T := L - ξ * log ξ + 3 / 2 * ξ * a with j
  let M : ξ * log ξ + 2 * ξ ≤ L / (2 * m) := (ÿ Ã).2 <| by
    let ΐξ : ξ * log ξ + 2 * ξ ≤ 2 * (ξ * m) := by nlinarith only [Ø Y hξ0.le, hξ0, e]
    nlinarith only [ΐξ, e, Έ]
  let Q : 9 + 4 * m ≤ L / (2 * m) := (ÿ Ã).2 (by nlinarith only [῍, e])
  let n : L / m = 2 * (L / (2 * m)) :=Å
  let R : L / m ≤ L := Ἠ o.le Á
  let ῑ : log 2 ≤ 1 :=Ñ (é ϣ)
  let F : log 3 ≤ 2 :=Ñ (é (Ç: (0 : ℝ) < 3))
  let hξa : 0 ≤ 3 / 2 * ξ * a :=Ã
  let ῟ : L ^ 4 ≤ exp (T - log 3) := by rw [E, ģ]; linarith only [j, M, Q, n, R, hℓ1, F, hξ0, hξa]
  let Ί : L ^ 4 * exp (L + 2 * ξ - L / m) ≤ exp (T - log 3) := by rw [E, ← Ħ, ģ]; linarith only [j, M, Q, n, hℓ1, F, hξa]
  let ῢ : L ^ 4 * (2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ)) ≤ exp (T - log 3) := by
    rw [E, mul_left_comm, ← Ħ, ← ť ϣ, ← Ħ, ģ]
    have : 6 * ξ ≤ 1 / 2 * ξ * a := by nlinarith only [C, hξ0]
    linarith only [j, this, J, hℓ1, F, ῑ, e]
  let r : L ^ 4 * (1 + exp (L + 2 * ξ - L / m) + 2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ)) ≤ y * exp (-(ξ * log ξ) + 3 / 2 * ξ * a) := by
    rw [show y * exp (-(ξ * log ξ) + 3 / 2 * ξ * a) = 3 * exp (T - log 3) by
      rw [exp_sub, ť Ç, j, show y = exp L from (ť Á).symm, ← Ħ]; field_simp; congr 1; ring]
    linarith only [῟, Ί, ῢ, show L ^ 4 * (1 + exp (L + 2 * ξ - L / m) + 2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ)) =
      L ^ 4 + L ^ 4 * exp (L + 2 * ξ - L / m) + L ^ 4 * (2 * exp (L - ξ * log ξ + ξ * a + 5 * ξ)) by ring]
  rw [ÿ Ã, Ϩ]
  exact (Ø Á Ã).trans <| r.trans <| (Ø (Ὶ c s hs hsξ) Á).trans_eq Ä
lemma Ᾰ (n : Ġ) : ∃ c₇ : ℝ, 1 ≤ c₇ ∧ ∀ (r : ℕ) (c : Bool) (y s : ℝ),
    1 < y → Ϧ c ≤ s → s ≤ Ű y →
    (#{d ∈ ç c y (y ^ (1 / s)) | #d.primeFactors ≤ r} : ℝ) ≤
      c₇ * č s y * á c s * y / log y ^ 2 := by
  obtain ⟨t, e⟩ := έ n
  obtain ⟨E, k⟩ := ϡ
  obtain ⟨v, z⟩ := Ν
  obtain ⟨K, x, D⟩ := ᾫ n
    (fun r l y s ↦ (#{d ∈ ç l y (y ^ (1 / s)) | #d.primeFactors ≤ r} : ℝ) / y) (fun _ _ _ ↦ 0)
    (fun _ _ _ _ ↦ ø)
    ⟨E, fun y hy l r s _ _ _ hd ↦ by rw [k y hy l r (y ^ (1 / s)) hd]⟩
    (fun Y _ ↦ ⟨(2 : ℝ) ^ #(Ý Y), by positivity, fun r l y s hy hyY hs _ ↦ Û (Ἠ (ĺ _) hy.le) <| by
      let F : y ^ (1 / s) ≤ Y := Û (å (â hy.le Ϥ (Û (Ń l) hs)) È) hyY
      let m : #(ç l y (y ^ (1 / s))) ≤ #(ļ (Ý Y)) :=
        card_le_card_of_injOn Nat.primeFactors
          (fun d hd ↦ mem_powerset.2 fun p hp ↦ by have := ó.1 (õ hd hp); exact ó.2 ⟨this.1, this.2.trans_le F⟩)
          fun a ha b hb h ↦ by rw [← Ċ (ċ ha), ← Ċ (ċ hb), h]
      rw [card_powerset] at m
      exact_mod_cast (card_filter_le _ _).trans m⟩)
    ⟨max t 3, fun y hy l s hs hsξ ↦ by
      let o : (1 : ℝ) < y :=Ñ (ð t 3)
      rw [ἠ, Ἵ, ü Á]
      linarith [e y (Û (ē _ _) hy) l s hs hsξ, ĺ (α := ℝ) #(ç l y (y ^ (1 / (Ű y - 1)))),
        show č s y * á l s / log y ^ 4 * y = č s y * á l s * y / log y ^ 4 by ring]⟩
    ⟨max (max t v) 3, 0, ø, fun y hy r l s hs hsξ ↦ by
      let o : (1 : ℝ) < y :=Ñ (ð (max t v) 3)
      obtain ⟨-, hξ32, -, -⟩ := z y (Û (ð t v) (Û (ē _ _) hy))
      let hξ1 : 1 < Ű y :=Ñ (Ω hξ32)
      set w := y ^ (1 / (Ű y - 1))
      refine ⟨(Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p), fun p hp ↦ ?_, ?_⟩
      · obtain ⟨g, C⟩ := ë.1 hp
        exact ë.2 ⟨g, Û (â o.le Á Á) C⟩
      · let j : (#{d ∈ ç l y (y ^ (1 / s)) | #d.primeFactors ≤ r + 1} : ℝ) ≤
            #(ç l y w) + ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p),
              (#{d ∈ ç (!l) (y / p) p | #d.primeFactors ≤ r} : ℝ) := by
          rw [ϊ, ← Ũ (Þ l y (y ^ (1 / s))) (fun p ↦ (p : ℝ) < w)]
          push_cast
          have u : (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ (p : ℝ) < w) ⊆ Þ l y w := fun p hp ↦ by
            rw [ë, Ĳ, ó] at hp; rw [Ĳ, ó]; exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
          have h1 : (1 : ℝ) + ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ (p : ℝ) < w),
              (#((ç (!l) (y / p) p).filter fun d ↦ #d.primeFactors ≤ r) : ℝ) ≤ #(ç l y w) := by
            refine Û (ŗ ø (đ u fun _ _ _ ↦ ĺ _)) ?_
            rw [show (1 : ℝ) + ∑ p ∈ Þ l y w, _ = (#((ç l y w).filter fun d ↦ #d.primeFactors ≤ r + 1) : ℝ) by
              rw [ϊ, Nat.cast_add, Ἵ, Nat.cast_sum]]
            exact Ð (card_filter_le _ _)
          rw [Ά (p := fun p : ℕ ↦ ¬ (p : ℝ) < w) (q := fun p : ℕ ↦ w ≤ p) fun _ _ ↦ ᾭ]; exact Á
        let G : (#(ç l y w) : ℝ) / y ≤ č s y * á l s / log y ^ 4 := by
          rw [ü Á]
          linarith [e y (Û (ē t v) (Û (ē _ _) hy)) l s hs hsξ,
            show č s y * á l s / log y ^ 4 * y = č s y * á l s * y / log y ^ 4 by ring]
        have f : (∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p),
              (#{d ∈ ç (!l) (y / p) p | #d.primeFactors ≤ r} : ℝ)) / y =
            ∑ p ∈ (Þ l y (y ^ (1 / s))).filter (fun p : ℕ ↦ w ≤ p),
              (#{d ∈ ç (!l) (y / p) ((y / p) ^ (1 / (log y / log p - 1))) | #d.primeFactors ≤ r} : ℝ) / (y / p) / p := by
          rw [ᾤ]; refine ď rfl fun p hp ↦ ?_
          let g := (ë.1 hp).1
          let B := (Ü (à g)).one_lt
          let A := Ş o (Û (Ń l) hs) g
          rw [ὡ B A, div_div, ἶ _ Ã]
        simp only [zero_add, zero_mul, ᾬ, ᾱ, ὓ]
        exact Û (ß j Á) <| by rw [add_div, f]; linarith⟩
  refine ⟨K, x, fun r l y s hy hs hsξ ↦ ?_⟩
  let h := D r l y s hy hs hsξ; rw [zero_add, ü Á] at h
  exact h.trans_eq Ä
end
section
open Real Filter Finset
set_option maxHeartbeats 400000 in
lemma ῰r (c : Ġ) :
    ∃ C : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, (ϙ p)) → 2 ≤ S.card →
      ∀ (x : ℤ) (m : ℕ), (∀ k < m, ∃ p ∈ S, (p : ℤ) ∣ x + k) →
        (m : ℝ) ≤ C * ((S.card : ℝ) * log S.card) ^ 2 := by
  obtain ⟨a, t, b, ῔⟩ := ῰l c
  have ῠ := Δ ((ι _).trans (῔ 2 ø)) (ġ 2)
  obtain ⟨ῖ, hc₄, h4⟩ := ῰j c t ῔
  obtain ⟨΅, hc₅, h5⟩ := Ᾰ c
  obtain ⟨Z, ῗ⟩ := ᾵ c
  set D := (1 + 9 * log 3 ^ 5) ^ (15 : ℝ) with hD; set B := 2 * ῖ * D with hB; set A := B + 5 with ῦ; set ῕ := exp A with J
  have hD0 : 0 ≤ D :=Ã
  have M : 0 ≤ B :=Ã
  have ῐ : 0 < ῕ := Ď A
  clear_value D B A ῕
  have Ὶ : Tendsto (fun z ↦ b * (ù z * log z)) atTop (nhds (b * 0)) := by
    refine Tendsto.const_mul b <| Tendsto.congr' ?_ <| by
      simpa [ᾬ] using ((ᾘ 2).comp ((tendsto_sqrt_atTop.comp Ī).const_mul_atTop ΢κ_pos)).div_const (΢κ ^ 2)
    filter_upwards [í (1 : ℝ)] with z ῢ
    simp only [ù]; rw [mul_pow, sq_sqrt (Ė ῢ), Ἶ]; field_simp [΢κ_pos.ne']
  obtain ⟨ῑ, Ῡ⟩ := Ŝ.1 <| (Ī.eventually_ge_atTop (2 * A)).and <| (í (2 : ℝ)).and <|
    (Ὶ.eventually (ᾳ (Á: b * 0 < a / 2))).and <| (ᾗ.comp ((tendsto_pow_atTop ὏).const_mul_atTop ῐ)).eventually_ge_atTop 3
  have G : ∀ n : ℕ, #(Ý ((Nat.nth Nat.Prime n : ℝ) + 1)) = n + 1 := fun n ↦ by
    rw [Ý, show (Nat.nth Nat.Prime n : ℝ) + 1 = ((Nat.nth Nat.Prime n + 1 : ℕ) : ℝ) by push_cast; ring, Ὡ,
      Nat.primesBelow_card_eq_primeCounting', Nat.primeCounting', Nat.count_succ_eq_succ_count (Nat.prime_nth_prime n), Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  set K := 2 * ΅ * D * ῕; set v : ℕ := ⌈ῑ⌉₊ + 2; set E : ℝ := v * (log v / log 2 + 1)
  refine ⟨2 * K / a * (|Z| * E + 1) ^ 2, fun S hS hr x m hm ↦ ?_⟩
  set r := #S; set N := v * r
  have Ί : r ≤ N := Nat.le_mul_of_pos_left r Æ
  have Έ : 2 ≤ N := Û hr Ί
  obtain ⟨T, Ὲ, hT⟩ := exists_subset_card_eq (Û (Nat.sub_le_sub_right (show N ≤ #(Ý ((Nat.nth Nat.Prime N : ℝ) + 1)) by rw [G]; omega) #S) (le_card_sdiff S _))
  set ῒ := S ∪ T
  have ΐ : ∀ p ∈ ῒ, (ϙ p) := fun p hp ↦ (mem_union.1 hp).elim (hS p) fun h ↦ Ü (sdiff_subset (Ὲ h))
  have j : #ῒ = N := by rw [card_union_of_disjoint (disjoint_of_subset_right Ὲ disjoint_sdiff), hT]; omega
  set p := Nat.nth Nat.Prime (N - 1); set z : ℝ := p + 1
  have f : #(Ý z) = N :=À
  have ῢ : ῑ ≤ z := by
    have := Nat.add_two_le_nth_prime (N - 1); have : v ≤ N := Nat.le_mul_of_pos_right _ Æ
    have : (⌈ῑ⌉₊ : ℝ) + 1 ≤ p :=Ð ((Æ: ⌈ῑ⌉₊ + 1 ≤ p))
    exact Ñ (ϟ ῑ)
  obtain ⟨Ῑ, Q, H, hxi⟩ := Ῡ z ῢ
  set ℓ := log z with hℓe; set y := ῕ * z ^ 2 with U; set s := log y / ℓ with ΰ
  have ῭ : 3 ≤ Ű y :=À
  have Ῠ : 0 < A :=À
  have hℓ0 : 0 < ℓ :=À
  have hL : log y = A + 2 * ℓ := by rw [U, ś ῐ.ne' Ã, ἧ, J, log_exp]; exact É
  have hL0 : 0 < log y :=À
  have hsℓ : s * ℓ = log y := ἶ _ hℓ0.ne'
  have o : 2 ≤ s := (ÿ hℓ0).2 Á
  have L : s ≤ 5 / 2 := (ü hℓ0).2 Á
  have ῏ : y ^ (1 / s) = z := by rw [ũ Ã, show log y * (1 / s) = ℓ by rw [ΰ]; field_simp, ť Á]
  have Ὴ : 1 < y := by rw [U]; exact Ó (J ▸ one_le_exp Ῠ.le)
  have hδ : č s y ≤ D := by
    rw [č, hD]
    have hls := Ė (Á: (1 : ℝ) ≤ s); have hl3 := Ė (Ç: (1 : ℝ) ≤ 3)
    have W : s ^ 2 * log s ^ 5 / log y ^ 2 ≤ 9 * log 3 ^ 5 := by
      have : log s ≤ log 3 := ì Á Á
      have h9 : s ^ 2 * log s ^ 5 ≤ 9 * log 3 ^ 5 := ķ (by nlinarith only [o, L]) Ë Ã Ç
      have : (1 : ℝ) ≤ log y ^ 2 := by nlinarith only [hL, ῦ, M, hℓ0]
      rw [ü Ã]; nlinarith only [h9, this, show 0 ≤ log 3 ^ 5 by positivity]
    exact Û (Ὧ Ã Á Á) (Ϣ (Ñ (show 0 ≤ 9 * log 3 ^ 5 by positivity)) Á)
  clear_value s y ℓ
  have Ῐ : R z - Ğ true y z ≤ R z * (1 - 1 / ℓ) := by
    have ῌ := h4 (#(Ý z) + 1) true y s Ὴ (by simpa [Ϧ] using o) Á
    rw [῏, (ὤ (z := z) Æ y).1] at ῌ
    have hf : Ĥ s ≤ s - 3 * log (s - 1) := by
      have := Ὂ s ⟨o, by linarith⟩; rw [ge_iff_le, ü Á, sub_mul, ἶ _ Á] at this; exact Á
    have Ὺ : 2 * A / (3 * ℓ) ≤ log (s - 1) := by
      set u := A / ℓ; have ῜ : 0 ≤ u :=Ã
      have hu : u ≤ 1 / 2 := (ü hℓ0).2 Á
      have W : u / (1 + u) ≤ log (1 + u) := by
        have := é (show 0 < (1 + u)⁻¹ by positivity); rw [log_inv] at this
        have : (1 + u)⁻¹ - 1 = -(u / (1 + u)) :=À
        exact Á
      exact ö (show 2 * A / (3 * ℓ) = u / (3 / 2) by simp only [u]; ring) <|
        (Ε ῜ Á Á).trans ((À:1 + u = s - 1) ▸ W)
    have Ῥ : ῖ * č s y * á true s ≤ B := by
      have := Ņ (Á: (1 : ℝ) ≤ s) y; have := Ἤ true s; have := (ĕ true s).le
      exact å (Ë: _ ≤ ῖ * D * 2) (by rw [hB]; ring)
    have ῍ : R z - Ğ true y z ≤ a / ℓ - 4 * a / ℓ ^ 2 := by
      have W : Ļ true s / log y + ῖ * č s y * á true s / log y ^ 2 ≤ (s - 2 * A / ℓ) / (s * ℓ) + B / (s * ℓ) ^ 2 := by
        rw [Ἀ, hsℓ]; gcongr; exact Ñ (show 3 * (2 * A / (3 * ℓ)) = 2 * A / ℓ by field_simp)
      have ῟ : (s - 2 * A / ℓ) / (s * ℓ) + B / (s * ℓ) ^ 2 ≤ 1 / ℓ - 4 / ℓ ^ 2 := by
        have ῧ : 4 * s ^ 2 ≤ 2 * A * s - B := by nlinarith only [ῦ, M, o, L]
        have : 4 / ℓ ^ 2 ≤ (2 * A * s - B) / (s ^ 2 * ℓ ^ 2) := (Ŋ Ã Ã).2 (by nlinarith only [ῧ, hℓ0])
        have : (s - 2 * A / ℓ) / (s * ℓ) + B / (s * ℓ) ^ 2 = 1 / ℓ - (2 * A * s - B) / (s ^ 2 * ℓ ^ 2) :=À
        exact Á
      exact Û ῌ (å (Ø (Û W ῟) t.le) Ä)
    have w : (a - b * ù z) / ℓ ≤ R z := (ü hℓ0).2 (by rw [hℓe]; linarith [(ύ.1 (῔ z Q)).1])
    have X : a / ℓ - 4 * a / ℓ ^ 2 ≤ (a - b * ù z) / ℓ * (1 - 1 / ℓ) := by
      have V : b * ù z * ℓ ≤ 3 * a := by linarith only [H, t, show b * ù z * ℓ = b * (ù z * ℓ) by ring]
      have : b * ù z / ℓ ≤ 3 * a / ℓ ^ 2 := (Ŋ hℓ0 Ã).2 (by nlinarith only [V, hℓ0])
      have : 0 ≤ b * ù z / ℓ ^ 2 := by have := (ġ z).le; exact Ã
      have : (a - b * ù z) / ℓ * (1 - 1 / ℓ) = a / ℓ - a / ℓ ^ 2 - b * ù z / ℓ + b * ù z / ℓ ^ 2 :=À
      exact Ñ (show 4 * a / ℓ ^ 2 = a / ℓ ^ 2 + 3 * a / ℓ ^ 2 by ring)
    exact Û ῍ <| Û X <| Ú w (Α.2 <| (ϴ hℓ0).2 Á)
  have F : (#(ç true y z) : ℝ) ≤ K * z ^ 2 / ℓ ^ 2 := by
    have ῎ := h5 #(Ý z) true y s Ὴ o Á
    rw [῏, filter_true_of_mem fun d hd ↦ card_le_card (õ hd)] at ῎
    have := Ņ (Á: (1 : ℝ) ≤ s) y; have := Ἤ true s; have := (ĕ true s).le
    have : ℓ ^ 2 ≤ log y ^ 2 := Ľ hℓ0.le Á 2
    exact å (Û ῎ (Ë: _ ≤ ΅ * D * 2 * y / ℓ ^ 2)) (by rw [U]; ring)
  have g := ᾴ y ΐ (j.trans f.symm) x m
  rw [filter_eq_empty_iff.2 fun k hk h ↦ let ⟨q, hq, hqk⟩ := hm k (mem_range.1 hk); h q (mem_union_left T hq) hqk, card_empty, Nat.cast_zero] at g
  have w := ῰c z; have Ύ : R z / ℓ ≤ Ğ true y z :=À
  have W : (m : ℝ) * (R z / ℓ) ≤ K * z ^ 2 / ℓ ^ 2 := by
    have ῝ : Ğ true y z ≤ (∏ q ∈ ῒ, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z) :=
      (show Ğ true y z = R z * (Ğ true y z / R z) by field_simp).trans_le (Ú (ὒ ΐ (j.trans f.symm)) (Ē ((ϥ w hℓ0).le.trans Ύ) w.le))
    have : (m : ℝ) * Ğ true y z ≤ #(ç true y z) := by
      linarith only [g, Ø ῝ (Ĝ m), show (m : ℝ) * ((∏ q ∈ ῒ, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z)) = (m * ∏ q ∈ ῒ, (1 - (q : ℝ)⁻¹)) * (Ğ true y z / R z) by ring]
    exact Û (Ø Ύ (Ĝ m)) (Û this F)
  have Ή : a / 2 ≤ R z * ℓ := by
    have : b * ù z ≤ a / 2 := by nlinarith only [H, þ ῠ (ġ z).le, show 1 ≤ ℓ by linarith only [Ῑ, ῦ, M]]
    rw [hℓe]; exact Ñ ((ύ.1 (῔ z Q)).1)
  have ῥ : (m : ℝ) ≤ 2 * K / a * z ^ 2 := by
    have : (m : ℝ) * (a / 2) ≤ K * z ^ 2 := by
      linarith only [Ú W (ἕ ℓ), Ø Ή (Ĝ m),
        show (m : ℝ) * (R z / ℓ) * ℓ ^ 2 = m * (R z * ℓ) by grind, show K * z ^ 2 / ℓ ^ 2 * ℓ ^ 2 = K * z ^ 2 by grind]
    rw [Ŏ, ÿ t]; exact Á
  have Y : (2 : ℝ) ≤ r :=Ð (hr)
  have l : log 2 ≤ log r := ì Ç Y
  have ῡ : (1 : ℝ) ≤ v :=Ð ((Æ: 1 ≤ v))
  have P : log N ≤ (log v / log 2 + 1) * log r := by
    rw [Nat.cast_mul, ś Ã Ã]
    have : log v ≤ log v / log 2 * log r := by rw [Ŏ, ÿ (Č one_lt_two)]; exact Ø l (Ė ῡ)
    linarith only [this]
  have ` : (2 : ℝ) ≤ N :=Ð (Έ)
  have ῤ : (p : ℝ) ≤ |Z| * (E * (r * log r)) := by
    have ῟ : (N : ℝ) * log N ≤ E * (r * log r) := ö (show (N : ℝ) * log N = v * r * log N by push_cast [N]; ring) <| å (Ø P (þ (ĺ _) (ĺ _))) Ä
    exact Û (ῗ N Έ) <| Û (show Z * N * log N ≤ |Z| * (N * log N) by rw [Ζ]; exact Ú (le_abs_self _) (þ (by linarith only [`]) (Ė (by linarith only [`])))) <| Ø ῟ (ι _)
  have ῞ : z ≤ (|Z| * E + 1) * (r * log r) := by nlinarith only [ῤ, Y, l, ϳ, show z = p + 1 from rfl]
  exact Û ῥ <| å (Ø (Ľ (by linarith only [Q]) ῞ 2) (Ē Ã t.le)) Ä
end
end
end Q
theorem OMA_IWANIEC_H2.sol :
  (∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
    (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) →
  ∃ C : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 2 ≤ S.card →
    ∀ (x : ℤ) (m : ℕ), (∀ k < m, ∃ p ∈ S, (p : ℤ) ∣ x + k) →
      (m : ℝ) ≤ C * ((S.card : ℝ) * Real.log S.card) ^ 2 :=
  fun h => Q.῰r h

theorem Erdos687_erdos_687_variants_iwaniec_R1_H1_case2Proof : OMA.R_Erdos687_erdos_687_variants_iwaniec_R1_H1_R1.H2 :=
  OMA_IWANIEC_H2.sol


theorem Erdos687_erdos_687_variants_iwaniec_case1Proof : OMA.R_Erdos687_erdos_687_variants_iwaniec_R1.H1 :=
  OMA.R_Erdos687_erdos_687_variants_iwaniec_R1_H1_R1.main Erdos687_erdos_687_variants_iwaniec_R1_H1_case1Proof Erdos687_erdos_687_variants_iwaniec_R1_H1_case2Proof



/-!
Lower bound in Mertens' third theorem: the product of (1 - 1/p) over primes p ≤ x is at
least 1/(3 log x) for x ≥ 3, and equals 1/2 at x = 2.

Credit: the explicit Mertens bound is the merged proof
proofs/Erdos1141.erdos_1141.variants.mertens_third.lean by Sebastian Bachmaier (PR #1431),
reused verbatim (namespace OMA_M3); only the final step x = 2 and the change from 1 / p to
p⁻¹ are new.
-/


namespace OMA_M3
open Real Finset

noncomputable def Sm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
noncomputable def Lm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, -Real.log (1 - 1 / (p:ℝ))
noncomputable def Qm (n : ℕ) : ℝ := ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 - 1 / (p:ℝ))
noncomputable def cM : ℝ := 2 * Real.log 2 - 1 + 1 / 12
noncomputable def Hm (n : ℕ) : ℝ :=
  Lm n - Real.log (Real.log n) + (Real.log n + cM - Sm n) / Real.log n + 1 / n

lemma filter_succ (n : ℕ) : (range (n + 2)).filter Nat.Prime =
    if (n+1).Prime then insert (n+1) ((range (n+1)).filter Nat.Prime)
    else (range (n+1)).filter Nat.Prime := by
  rw [Finset.range_add_one, Finset.filter_insert]

lemma not_mem_filter (n : ℕ) : n + 1 ∉ (range (n+1)).filter Nat.Prime := by simp

lemma Sm_succ (n : ℕ) : Sm (n+1) = Sm n +
    (if (n+1).Prime then Real.log ((n:ℝ)+1) / ((n:ℝ)+1) else 0) := by
  unfold Sm
  rw [filter_succ]
  split_ifs
  · rw [sum_insert (not_mem_filter n)]; push_cast; ring
  · simp

lemma Lm_succ (n : ℕ) : Lm (n+1) = Lm n +
    (if (n+1).Prime then -Real.log (1 - 1 / ((n:ℝ)+1)) else 0) := by
  unfold Lm
  rw [filter_succ]
  split_ifs
  · rw [sum_insert (not_mem_filter n)]; push_cast; ring
  · simp

lemma Qm_succ (n : ℕ) : Qm (n+1) = Qm n *
    (if (n+1).Prime then (1 - 1 / ((n:ℝ)+1)) else 1) := by
  unfold Qm
  rw [filter_succ]
  split_ifs
  · rw [prod_insert (not_mem_filter n)]; push_cast; ring
  · simp

lemma Qm_nonneg (n : ℕ) : 0 ≤ Qm n := by
  unfold Qm
  apply prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have : 1 / (p:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

lemma Qm_anti (n : ℕ) : ∀ m, n ≤ m → Qm m ≤ Qm n := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_refl _
  | succ m hm ih =>
    rw [Qm_succ]
    refine le_trans ?_ ih
    split_ifs
    · have h0 := Qm_nonneg m
      have h1 : (0:ℝ) ≤ 1 / ((m:ℝ)+1) := by positivity
      nlinarith
    · simp

lemma Qm_eq_exp (n : ℕ) : Qm n = Real.exp (- Lm n) := by
  unfold Qm Lm
  rw [← sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have : 0 < 1 - 1 / (p:ℝ) := by
    have : 1 / (p:ℝ) < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  rw [neg_neg, Real.exp_log this]

lemma log_fact_le (t : ℕ) (ht : 1 ≤ t) :
    Real.log (t.factorial) ≤ ((t:ℝ)+1) * Real.log t - t + 1 := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have htp : (0:ℝ) < t := by exact_mod_cast ht
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((t:ℝ)+1)/t) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h1
    have h2 : 1 - (t:ℝ) / (t+1) = 1 / (t+1) := by field_simp; ring
    rw [h2] at h1
    have h3 : 1 ≤ ((t:ℝ)+1) * (Real.log (t+1) - Real.log t) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    push_cast
    nlinarith

lemma sum_div_log_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, ((t / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (t.factorial) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (range (t+1)).filter Nat.Prime) ?_ ?_)
  · apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
    have h1 : 1 ∈ Ico 1 (t+1) := by
      simp only [mem_Ico]; have := hpp.two_le; omega
    have := Finset.single_le_sum (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma theta_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, Real.log p ≤ 2 * Real.log 2 * t := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg t)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range] at h
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [this] at h
  linarith

lemma log_aux (t : ℝ) (ht : 64 ≤ t) : Real.log t + 1 ≤ t / 12 := by
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have h1 := Real.log_le_sub_one_of_pos (x := t / 64) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), h64] at h1
  have := Real.log_two_lt_d9
  linarith

lemma mertens1 (t : ℕ) (ht : 64 ≤ t) : Sm t ≤ Real.log t + cM := by
  have htr : (64:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t:ℝ) * Sm t ≤ ∑ p ∈ (range (t+1)).filter Nat.Prime,
      (((t / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
    unfold Sm
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hp2 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have hlt := Nat.lt_mul_div_succ t hpp.pos
    have hle : (t:ℝ) ≤ p * (((t / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    have : (t:ℝ) / p ≤ ((t / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp2]; linarith
    have hl := Real.log_natCast_nonneg p
    calc (t:ℝ) * (Real.log p / p) = ((t:ℝ) / p) * Real.log p := by ring
      _ ≤ (((t / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right this hl
      _ = _ := by ring
  rw [sum_add_distrib] at h1
  have h2 := sum_div_log_le t
  have h3 := theta_le t
  have h4 := log_fact_le t (by omega)
  have h5 := log_aux t htr
  have htp : (0:ℝ) < t := by linarith
  have key : (t:ℝ) * Sm t ≤ t * (Real.log t + cM) := by
    unfold cM; nlinarith
  exact le_of_mul_le_mul_left key htp

lemma key_ineq (a b u : ℝ) (ha : 0 < a) (hab : a < b) (hu : -a ≤ u) :
    u / b - Real.log b ≤ u / a - Real.log a := by
  have hb : 0 < b := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h1
  have e1 : u / b - u / a = -(u * (b - a)) / (a * b) := by field_simp; ring
  have e2 : 1 - a / b = (b - a) / b := by field_simp
  have h2 : -(u * (b - a)) / (a * b) ≤ (b - a) / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    have : 0 < b - a := by linarith
    have : -u * (b - a) ≤ a * (b - a) := mul_le_mul_of_nonneg_right (by linarith) this.le
    nlinarith
  linarith

lemma H_step (m : ℕ) (hm : 64 ≤ m) : Hm (m+1) ≤ Hm m := by
  have hS := mertens1 m hm
  have hmr : (64:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < Real.log m := Real.log_pos (by linarith)
  have hab : Real.log m < Real.log ((m:ℝ)+1) := Real.log_lt_log (by linarith) (by linarith)
  have hb : 0 < Real.log ((m:ℝ)+1) := by linarith
  have K := key_ineq _ _ (cM - Sm m) ha hab (by linarith)
  have hD : -Real.log (1 - 1 / ((m:ℝ)+1)) ≤ 1 / m := by
    have e : 1 - 1 / ((m:ℝ)+1) = ((m:ℝ)+1)⁻¹ * m := by field_simp; ring
    have := Real.log_le_sub_one_of_pos (x := ((m:ℝ)+1) / m) (by positivity)
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_inv]
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e2 : ((m:ℝ)+1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have hinv : 1 / ((m:ℝ)+1) ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hinv0 : 0 ≤ 1 / ((m:ℝ)+1) := by positivity
  have ea : (Real.log m + cM - Sm m) / Real.log m = 1 + (cM - Sm m) / Real.log m := by
    field_simp; ring
  unfold Hm
  rw [Lm_succ, Sm_succ]
  push_cast
  rw [ea]
  split_ifs
  · have eb : (Real.log ((m:ℝ)+1) + cM - (Sm m + Real.log ((m:ℝ)+1) / ((m:ℝ)+1)))
        / Real.log ((m:ℝ)+1) = 1 + (cM - Sm m) / Real.log ((m:ℝ)+1) - 1 / ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith
  · have eb : (Real.log ((m:ℝ)+1) + cM - (Sm m + 0))
        / Real.log ((m:ℝ)+1) = 1 + (cM - Sm m) / Real.log ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith

lemma H_le (n : ℕ) (hn : 64 ≤ n) : Hm n ≤ Hm 64 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih => exact le_trans (H_step n hn) ih

lemma log_ge (p q m : ℕ) (hq : 0 < q) (h : 2 ^ m ≤ p ^ q) :
    (m:ℝ) / q * Real.log 2 ≤ Real.log p := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; rw [zero_pow hq.ne'] at h; have := Nat.one_le_two_pow (n := m); omega
    · exact h0
  have : (m:ℝ) * Real.log 2 ≤ q * Real.log p := by
    rw [← Real.log_pow, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h
  rw [div_mul_eq_mul_div, div_le_iff₀ hq']
  linarith

lemma filt64 : (Finset.range 65).filter Nat.Prime =
    {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide

lemma Q64 : Qm 64 = 770527199232000/5855632691117327 := by
  unfold Qm
  rw [filt64]
  norm_num [prod_insert]

lemma S64 : (419/100 : ℝ) * Real.log 2 ≤ Sm 64 := by
  unfold Sm
  rw [filt64]
  norm_num [sum_insert]
  have h3 := log_ge 3 2 3 (by norm_num) (by norm_num)
  have h5 := log_ge 5 4 9 (by norm_num) (by norm_num)
  have h7 := log_ge 7 4 11 (by norm_num) (by norm_num)
  have h11 := log_ge 11 3 10 (by norm_num) (by norm_num)
  have h13 := log_ge 13 3 11 (by norm_num) (by norm_num)
  have h17 := log_ge 17 1 4 (by norm_num) (by norm_num)
  have h19 := log_ge 19 1 4 (by norm_num) (by norm_num)
  have h23 := log_ge 23 2 9 (by norm_num) (by norm_num)
  have h29 := log_ge 29 4 19 (by norm_num) (by norm_num)
  have h31 := log_ge 31 4 19 (by norm_num) (by norm_num)
  have h37 := log_ge 37 1 5 (by norm_num) (by norm_num)
  have h41 := log_ge 41 3 16 (by norm_num) (by norm_num)
  have h43 := log_ge 43 3 16 (by norm_num) (by norm_num)
  have h47 := log_ge 47 2 11 (by norm_num) (by norm_num)
  have h53 := log_ge 53 3 17 (by norm_num) (by norm_num)
  have h59 := log_ge 59 4 23 (by norm_num) (by norm_num)
  have h61 := log_ge 61 4 23 (by norm_num) (by norm_num)
  norm_num at h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59 h61
  have := Real.log_two_gt_d9
  linarith

lemma H64 : Hm 64 ≤ Real.log 3 := by
  have hL : Lm 64 = -Real.log (Qm 64) := by
    rw [Qm_eq_exp, Real.log_exp]; ring
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hℓ : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have hℓpos : 0 < Real.log 64 := by rw [hℓ]; linarith
  have hS := S64
  have hX : (Real.log 64 + cM - Sm 64) / Real.log 64 ≤ 0.44 - 1/64 := by
    rw [div_le_iff₀ hℓpos]; unfold cM; rw [hℓ]; linarith
  have hE : Real.exp 0.44 ≤ 3 * Real.log 64 * (770527199232000/5855632691117327) := by
    have e : Real.exp (0.44:ℝ) = Real.exp 0.055 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 : Real.exp 0.055 ≤ 1 / (1 - 0.055) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have h2 : Real.exp 0.055 ^ 8 ≤ (1 / (1 - 0.055)) ^ 8 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 8
    rw [e, hℓ]
    norm_num at h2 ⊢
    linarith
  have hlog : (0.44:ℝ) ≤ Real.log 3 + Real.log (Real.log 64)
      + Real.log (770527199232000/5855632691117327) := by
    have := Real.log_le_log (Real.exp_pos _) hE
    rw [Real.log_exp, Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by norm_num) hℓpos.ne'] at this
    exact this
  unfold Hm
  rw [hL, Q64]
  simp only [Nat.cast_ofNat]
  linarith

lemma big (n : ℕ) (hn : 64 ≤ n) : 1 / (3 * Real.log n) ≤ Qm n := by
  have hH := le_trans (H_le n hn) H64
  have hS := mertens1 n hn
  have hnr : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hnn : 0 ≤ (Real.log n + cM - Sm n) / Real.log n := div_nonneg (by linarith) hlogpos.le
  have h1n : 0 ≤ 1 / (n:ℝ) := by positivity
  have hL : Lm n ≤ Real.log 3 + Real.log (Real.log n) := by unfold Hm at hH; linarith
  rw [Qm_eq_exp]
  have e : 1 / (3 * Real.log n) = Real.exp (-(Real.log 3 + Real.log (Real.log n))) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hlogpos]
    rw [one_div]
  rw [e]
  exact Real.exp_le_exp.mpr (by linarith)

lemma small (a b : ℕ) (qb r : ℝ) (hQ : Qm b = qb) (hr : r ≤ Real.log a) (hrpos : 0 < r)
    (h : 1 ≤ 3 * r * qb) (n : ℕ) (han : a ≤ n) (hnb : n ≤ b) :
    1 / (3 * Real.log n) ≤ Qm n := by
  have ha : (a:ℝ) ≤ n := by exact_mod_cast han
  have hapos : 0 < (a:ℝ) := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at hr; linarith
    · exact_mod_cast h0
  have hlog : Real.log a ≤ Real.log n := Real.log_le_log hapos ha
  calc 1 / (3 * Real.log n) ≤ 1 / (3 * r) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ qb := by rw [div_le_iff₀ (by positivity)]; linarith
    _ = Qm b := hQ.symm
    _ ≤ Qm n := Qm_anti n b hnb

lemma Q4 : Qm 4 = 1/3 := by
  unfold Qm
  rw [show (Finset.range (4+1)).filter Nat.Prime = {2,3} by decide]
  norm_num [prod_insert]

lemma Q10 : Qm 10 = 8/35 := by
  unfold Qm
  rw [show (Finset.range (10+1)).filter Nat.Prime = {2,3,5,7} by decide]
  norm_num [prod_insert]

lemma Q42 : Qm 42 = 19110297600/131710070791 := by
  unfold Qm
  rw [show (Finset.range (42+1)).filter Nat.Prime = {2,3,5,7,11,13,17,19,23,29,31,37,41} by decide]
  norm_num [prod_insert]

lemma main (n : ℕ) (hn : 3 ≤ n) : 1 / (3 * Real.log n) ≤ Qm n := by
  have hl2 := Real.log_two_gt_d9
  rcases le_or_gt n 4 with h4 | h4
  · have := log_ge 3 2 3 (by norm_num) (by norm_num)
    norm_num at this
    exact small 3 4 (1/3) 1.03 Q4 (by push_cast; linarith) (by norm_num) (by norm_num) n hn h4
  rcases le_or_gt n 10 with h10 | h10
  · have := log_ge 5 4 9 (by norm_num) (by norm_num)
    norm_num at this
    exact small 5 10 (8/35) 1.5 Q10 (by push_cast; linarith) (by norm_num) (by norm_num) n
      (by omega) h10
  rcases le_or_gt n 42 with h42 | h42
  · have := log_ge 11 3 10 (by norm_num) (by norm_num)
    norm_num at this
    exact small 11 42 _ 2.3 Q42 (by push_cast; linarith) (by norm_num) (by norm_num) n
      (by omega) h42
  rcases le_or_gt n 64 with h64 | h64
  · have := log_ge 43 3 16 (by norm_num) (by norm_num)
    norm_num at this
    exact small 43 64 _ 3 Q64 (by push_cast; linarith) (by norm_num) (by norm_num) n
      (by omega) h64
  exact big n h64.le

end OMA_M3


theorem Erdos687_erdos_687_variants_iwaniec_case2Proof : OMA.R_Erdos687_erdos_687_variants_iwaniec_R1.H2 := by
  unfold OMA.R_Erdos687_erdos_687_variants_iwaniec_R1.H2
  refine ⟨1 / 3, by norm_num, ?_⟩
  intro x hx
  have key : 1 / (3 * Real.log x) ≤ OMA_M3.Qm x := by
    rcases Nat.lt_or_ge x 3 with h | h
    · have hx2 : x = 2 := by omega
      subst hx2
      have hl2 := Real.log_two_gt_d9
      have hQ : OMA_M3.Qm 2 = 1 / 2 := by
        unfold OMA_M3.Qm
        rw [show (Finset.range (2 + 1)).filter Nat.Prime = {2} by decide]
        norm_num
      rw [hQ]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    · exact OMA_M3.main x h
  have heq : OMA_M3.Qm x =
      ∏ p ∈ (Finset.range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
    unfold OMA_M3.Qm
    simp only [one_div]
  rw [← heq]
  calc 1 / 3 / Real.log (x : ℝ) = 1 / (3 * Real.log x) := by rw [div_div]
    _ ≤ OMA_M3.Qm x := key


theorem OMA.solution : type_of% @Erdos687.erdos_687.variants.iwaniec :=
  OMA.R_Erdos687_erdos_687_variants_iwaniec_R1.main Erdos687_erdos_687_variants_iwaniec_case1Proof Erdos687_erdos_687_variants_iwaniec_case2Proof
