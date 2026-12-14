import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @MatEE404
-- H2 := 

-- Reused by lts-wiki: OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 states the same proposition as OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2,
-- solved in proofs/HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (LTS 4f6ddba). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4f6ddba665bb0307969ff39478a6c8cd5847c55a/proofs/HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1: Selberg Sieve Split for Pairwise Correlations

This reduction splits the unconditional `O(1)` pairwise correlation bound `parent.H2` into two
clean ingredients by expanding `(Λ_W(n + m i₁) - 1) * (Λ_W(n + m i₂) - 1)` and separating prime
pairs from prime-power and linear contributions:
- `H1`: Unconditional `O(1)` bound on the prime-power and linear contributions.
- `H2`: Selberg sieve upper bound on shifted prime pairs in residue classes:
  `(W / N) * (log (N + 2)) ^ 2 * #{n ∈ (0, N] : n ≡ r (mod W), n + m i₁ prime, n + m i₂ prime} ≤ C`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology

/-- Unconditional `O(1)` upper bound on the prime-power and linear contributions to the pairwise
balanced `W`-tricked von Mangoldt correlation on every surviving residue class `r : ZMod W`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
           else ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁)) *
                ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂)))| +
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (-((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁)) -
           ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂)) + 1)| ≤ C

/-- Selberg sieve upper bound for shifted prime pairs in arithmetic progressions modulo `W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
        (((Finset.Ioc 0 N).filter (fun n : ℕ =>
          (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) ≤ C

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ h12
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ h12
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ h12
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  obtain ⟨C₁, hC₁, hN₁⟩ := hs1 r hr
  obtain ⟨C₂, hC₂, hN₂⟩ := hs2 r hr
  refine ⟨C₁ + 4 * C₂, by positivity, ?_⟩
  filter_upwards [hN₁, hN₂, eventually_ge_atTop (max (m i₁) (m i₂)), eventually_gt_atTop 0] with
    N h1N h2N hNmax hN0
  set A : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW0 : 0 ≤ cW := by positivity
  have hcW1 : cW ≤ 1 := by
    dsimp only [cW]
    exact (div_le_one (by exact_mod_cast hWpos)).mpr (by exact_mod_cast Nat.totient_le W)
  have hWN0 : 0 ≤ (W : ℝ) / (N : ℝ) := by positivity
  set S_pr : ℝ :=
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
      (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
        (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
      else 0)
  set S_pp : ℝ :=
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
      (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
      else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂)))
  set S_lin : ℝ :=
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
      (-(cW * vonMangoldt (n + m i₁)) - (cW * vonMangoldt (n + m i₂)) + 1)
  have hsplit :
      (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
        (cW * vonMangoldt (n + m i₁) - 1) * (cW * vonMangoldt (n + m i₂) - 1) =
      S_pr + S_pp + S_lin := by
    dsimp only [S_pr, S_pp, S_lin]
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> ring
  have hSpr0 : 0 ≤ S_pr := by
    dsimp only [S_pr]
    apply mul_nonneg hWN0
    apply Finset.sum_nonneg
    intro n _
    split_ifs
    · exact mul_nonneg (mul_nonneg hcW0 vonMangoldt_nonneg) (mul_nonneg hcW0 vonMangoldt_nonneg)
    · exact le_rfl
  have hlog_bd : ∀ (n c : ℕ), n ∈ A → c ≤ N →
      cW * vonMangoldt (n + c) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    intro n c hn hc
    have hn_mem : n ∈ Finset.Ioc 0 N := (Finset.mem_filter.mp hn).1
    have hn0 : 0 < n := (Finset.mem_Ioc.mp hn_mem).1
    have hnN : n ≤ N := (Finset.mem_Ioc.mp hn_mem).2
    have hpos : (0 : ℝ) < ((n + c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + c)
    have hle_sq : ((n + c : ℕ) : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by
      have h1 : (n + c : ℕ) ≤ 2 * N := by omega
      have h2 : ((n + c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h1
      nlinarith
    have hlog_le : Real.log ((n + c : ℕ) : ℝ) ≤ 2 * Real.log ((N : ℝ) + 2) := by
      calc
        Real.log ((n + c : ℕ) : ℝ)
            ≤ Real.log (((N : ℝ) + 2) ^ 2) := Real.log_le_log hpos hle_sq
        _ = 2 * Real.log ((N : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    have hL_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    calc
      cW * vonMangoldt (n + c)
          ≤ 1 * vonMangoldt (n + c) := mul_le_mul_of_nonneg_right hcW1 vonMangoldt_nonneg
      _ = vonMangoldt (n + c) := one_mul _
      _ ≤ Real.log ((n + c : ℕ) : ℝ) := vonMangoldt_le_log
      _ ≤ 2 * Real.log ((N : ℝ) + 2) := hlog_le
  have hSpr_le : S_pr ≤ 4 * C₂ := by
    dsimp only [S_pr]
    have hL_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hsum_le :
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
            (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
          else 0) ≤
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
            4 * (Real.log ((N : ℝ) + 2)) ^ 2
          else 0) := by
      apply Finset.sum_le_sum
      intro n hn
      split_ifs
      · have h1b := hlog_bd n (m i₁) hn (le_trans (le_max_left _ _) hNmax)
        have h2b := hlog_bd n (m i₂) hn (le_trans (le_max_right _ _) hNmax)
        have hnn1 : 0 ≤ cW * vonMangoldt (n + m i₁) := mul_nonneg hcW0 vonMangoldt_nonneg
        have hnn2 : 0 ≤ cW * vonMangoldt (n + m i₂) := mul_nonneg hcW0 vonMangoldt_nonneg
        calc
          (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
              ≤ (2 * Real.log ((N : ℝ) + 2)) * (2 * Real.log ((N : ℝ) + 2)) :=
            mul_le_mul h1b h2b hnn2 (by positivity)
          _ = 4 * (Real.log ((N : ℝ) + 2)) ^ 2 := by ring
      · exact le_rfl
    have hsum_eq :
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
            4 * (Real.log ((N : ℝ) + 2)) ^ 2
          else 0) =
        4 * (Real.log ((N : ℝ) + 2)) ^ 2 *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      dsimp only [A]
      rw [Finset.filter_filter]
    calc
      (W : ℝ) / (N : ℝ) *
          ∑ n ∈ A,
            (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
              (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
            else 0)
          ≤ (W : ℝ) / (N : ℝ) *
              (4 * (Real.log ((N : ℝ) + 2)) ^ 2 *
                (((Finset.Ioc 0 N).filter (fun n : ℕ =>
                  (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ)) := by
            rw [← hsum_eq]
            exact mul_le_mul_of_nonneg_left hsum_le hWN0
      _ = 4 * ((W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
            (((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ)) := by ring
      _ ≤ 4 * C₂ := by linarith
  have htri : |S_pr + S_pp + S_lin| ≤ |S_pr| + |S_pp| + |S_lin| := by
    linarith [abs_add_le (S_pr + S_pp) S_lin, abs_add_le S_pr S_pp]
  rw [hsplit]
  rw [abs_of_nonneg hSpr0] at htri
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace Wrap1

/-!
# Step H1 of HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1

The prime-power part and the linear part of the pairwise `W`-tricked correlation are `O(1)`:
for fixed `W`, `r` and shifts the bound may depend on them. The linear part is at most
`(W / N) (#S + ψ(N + m₁) + ψ(N + m₂))`, bounded by Chebyshev's `ψ x ≤ (log 4 + 4) x`. A term of
the prime-power part vanishes unless `n + m₁` or `n + m₂` is a prime power that is not prime, so
the part is at most `(W / N) · 2 log X (ψ X - θ X)` with `X = N + m₁ + m₂`; Mathlib's
`ψ X - θ X ≤ 2 √X log X` and `log X ≤ 4 X^(1/4)` give `log X (ψ X - θ X) ≤ 32 X`.
-/

namespace OMAHLpp

open Finset Real Chebyshev
open ArithmeticFunction hiding log

/-- A shifted sum of `Λ` over `n ∈ S ⊆ (0, N]` restricted to a predicate on the shifted value is at
most the sum of `Λ` over `(0, N + M]` restricted to the same predicate, for `m ≤ M`. -/
theorem shift_le (S : Finset ℕ) (N m M : ℕ) (hS : S ⊆ Finset.Ioc 0 N) (hm : m ≤ M)
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ n ∈ S.filter (fun n => p (n + m)), (Λ (n + m) : ℝ) ≤
      ∑ j ∈ (Finset.Ioc 0 (N + M)).filter p, (Λ j : ℝ) := by
  calc ∑ n ∈ S.filter (fun n => p (n + m)), (Λ (n + m) : ℝ)
      = ∑ j ∈ (S.filter (fun n => p (n + m))).map (addRightEmbedding m), (Λ j : ℝ) := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ j ∈ (Finset.Ioc 0 (N + M)).filter p, (Λ j : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨n, hn, rfl⟩ := Finset.mem_map.1 hj
          rw [Finset.mem_filter] at hn
          have h1 := hS hn.1
          rw [Finset.mem_Ioc] at h1
          rw [Finset.mem_filter, Finset.mem_Ioc]
          simp only [addRightEmbedding_apply]
          exact ⟨⟨by omega, by omega⟩, hn.2⟩
        · intro j _ _; exact vonMangoldt_nonneg

/-- `log X · (ψ X - θ X) ≤ 32 X` for `X ≥ 1`. -/
theorem log_mul_psi_sub_theta_le {X : ℝ} (hX : 1 ≤ X) : log X * (ψ X - θ X) ≤ 32 * X := by
  have hL : 0 ≤ log X := log_nonneg hX
  have hD : ψ X - θ X ≤ 2 * √X * log X := psi_sub_theta_le hX
  have hD0 : 0 ≤ ψ X - θ X := sub_nonneg.2 (theta_le_psi X)
  have h4 : log X ≤ X ^ (1 / 4 : ℝ) / (1 / 4) := log_le_rpow_div (by linarith) (by norm_num)
  have ht0 : 0 ≤ X ^ (1 / 4 : ℝ) := rpow_nonneg (by linarith) _
  have hts : (X ^ (1 / 4 : ℝ)) ^ 2 = √X := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), sqrt_eq_rpow]; norm_num
  have hs0 : 0 ≤ √X := sqrt_nonneg X
  have hss : √X * √X = X := mul_self_sqrt (by linarith)
  have hL4 : log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have : X ^ (1 / 4 : ℝ) / (1 / 4) = 4 * X ^ (1 / 4 : ℝ) := by ring
    linarith
  have hL2 : log X * log X ≤ 16 * √X := by
    have := mul_le_mul hL4 hL4 hL (by positivity)
    nlinarith [hts]
  calc log X * (ψ X - θ X) ≤ log X * (2 * √X * log X) := mul_le_mul_of_nonneg_left hD hL
    _ = 2 * √X * (log X * log X) := by ring
    _ ≤ 2 * √X * (16 * √X) := mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ = 32 * (√X * √X) := by ring
    _ = 32 * X := by rw [hss]

end OMAHLpp

open Finset Real Chebyshev in
open ArithmeticFunction hiding log in
open scoped ArithmeticFunction.vonMangoldt in
theorem h1_proof :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k m _ _ _ _ i₁ i₂ _
  refine Filter.Eventually.of_forall (fun s => ?_)
  intro W r _
  have hW0 : 0 < W := by
    show 0 < 2 * ∏ q ∈ s, (q : ℕ)
    have : 0 < ∏ q ∈ s, (q : ℕ) := Finset.prod_pos (fun q _ => q.2.1.pos)
    omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW0
  set a : ℝ := (W.totient : ℝ) / (W : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hWr]; exact_mod_cast Nat.totient_le W
  set m₁ := m i₁
  set m₂ := m i₂
  set M := m₁ + m₂ with hM
  set c0 : ℝ := Real.log 4 + 4 with hc0
  have hc0p : 0 < c0 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    rw [hc0]; linarith
  refine ⟨W * (c0 * (2 + 2 * M) + 1) + 64 * W * (1 + M) + 1, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun N hN => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r) with hS
  have hSsub : S ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hScard : (S.card : ℝ) ≤ N := by
    have := Finset.card_le_card hSsub
    rw [Nat.card_Ioc] at this
    exact_mod_cast (by omega : S.card ≤ N)
  have hXge : (1 : ℝ) ≤ ((N + M : ℕ) : ℝ) := by
    have : 1 ≤ N + M := by omega
    exact_mod_cast this
  -- the shifted sums of `Λ`
  have hpsi : ∀ m' : ℕ, m' ≤ M → ∑ n ∈ S, (Λ (n + m') : ℝ) ≤ c0 * (N + M) := by
    intro m' hm'
    have h := OMAHLpp.shift_le S N m' M hSsub hm' (fun _ => True)
    rw [Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    have hpsi' : ψ ((N + M : ℕ) : ℝ) ≤ c0 * ((N + M : ℕ) : ℝ) :=
      psi_le_const_mul_self (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast] at hpsi'
    push_cast at hpsi'
    linarith
  have hnp : ∀ m' : ℕ, m' ≤ M →
      ∑ n ∈ S.filter (fun n => ¬ (n + m').Prime), (Λ (n + m') : ℝ) ≤
        ψ ((N + M : ℕ) : ℝ) - θ ((N + M : ℕ) : ℝ) := by
    intro m' hm'
    have h := OMAHLpp.shift_le S N m' M hSsub hm' (fun j => ¬ j.Prime)
    rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    exact h
  have hkey := OMAHLpp.log_mul_psi_sub_theta_le hXge
  set L := Real.log ((N + M : ℕ) : ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hXge
  set D := ψ ((N + M : ℕ) : ℝ) - θ ((N + M : ℕ) : ℝ) with hDdef
  have h32 : (32 : ℝ) * ((N + M : ℕ) : ℝ) = 32 * ((N : ℝ) + M) := by push_cast; ring
  -- the linear part
  have hlin : |(W : ℝ) / (N : ℝ) * ∑ n ∈ S, (-(a * (Λ (n + m₁) : ℝ)) - a * (Λ (n + m₂) : ℝ) + 1)|
      ≤ W * (c0 * (2 + 2 * M) + 1) := by
    have h1 : |∑ n ∈ S, (-(a * (Λ (n + m₁) : ℝ)) - a * (Λ (n + m₂) : ℝ) + 1)| ≤
        ∑ n ∈ S, ((Λ (n + m₁) : ℝ) + (Λ (n + m₂) : ℝ) + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      have e1 : 0 ≤ (Λ (n + m₁) : ℝ) := vonMangoldt_nonneg
      have e2 : 0 ≤ (Λ (n + m₂) : ℝ) := vonMangoldt_nonneg
      rw [abs_le]
      constructor <;> nlinarith
    have h2 : ∑ n ∈ S, ((Λ (n + m₁) : ℝ) + (Λ (n + m₂) : ℝ) + 1) ≤
        c0 * (N + M) + c0 * (N + M) + N := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have := hpsi m₁ (by omega)
      have := hpsi m₂ (by omega)
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ W / N)]
    have h3 : (W : ℝ) / N * |∑ n ∈ S, (-(a * (Λ (n + m₁) : ℝ)) - a * (Λ (n + m₂) : ℝ) + 1)| ≤
        (W : ℝ) / N * (c0 * (N + M) + c0 * (N + M) + N) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have h4 : (W : ℝ) / N * (c0 * (N + M) + c0 * (N + M) + N) ≤ W * (c0 * (2 + 2 * M) + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      have hMr : (0 : ℝ) ≤ M := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hNr (by positivity : (0 : ℝ) ≤ W * c0 * M)]
    linarith
  -- the prime-power part
  have hpp : |(W : ℝ) / (N : ℝ) * ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
      else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ)))| ≤ 64 * W * (1 + M) := by
    have hterm : ∀ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) ≤
        (if ¬ (n + m₁).Prime then (Λ (n + m₁) : ℝ) else 0) * L +
        (if ¬ (n + m₂).Prime then (Λ (n + m₂) : ℝ) else 0) * L := by
      intro n hn
      have hn' := hSsub hn
      rw [Finset.mem_Ioc] at hn'
      have e1 : 0 ≤ (Λ (n + m₁) : ℝ) := vonMangoldt_nonneg
      have e2 : 0 ≤ (Λ (n + m₂) : ℝ) := vonMangoldt_nonneg
      have l1 : (Λ (n + m₁) : ℝ) ≤ L := by
        refine vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (by omega : 0 < n + m₁)) ?_)
        exact_mod_cast (by omega : n + m₁ ≤ N + M)
      have l2 : (Λ (n + m₂) : ℝ) ≤ L := by
        refine vonMangoldt_le_log.trans (log_le_log (by exact_mod_cast (by omega : 0 < n + m₂)) ?_)
        exact_mod_cast (by omega : n + m₂ ≤ N + M)
      have hprod : (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ)) ≤
          (Λ (n + m₁) : ℝ) * (Λ (n + m₂) : ℝ) := by
        have : a * a ≤ 1 := by nlinarith
        nlinarith [mul_nonneg e1 e2]
      by_cases hA : (n + m₁).Prime <;> by_cases hB : (n + m₂).Prime
      · rw [if_pos ⟨hA, hB⟩, if_neg (not_not.2 hA), if_neg (not_not.2 hB)]
        simp
      · rw [if_neg (fun h => hB h.2), if_neg (not_not.2 hA), if_pos hB]
        nlinarith [mul_le_mul_of_nonneg_left l1 e2]
      · rw [if_neg (fun h => hA h.1), if_pos hA, if_neg (not_not.2 hB)]
        nlinarith [mul_le_mul_of_nonneg_left l2 e1]
      · rw [if_neg (fun h => hA h.1), if_pos hA, if_pos hB]
        nlinarith [mul_le_mul_of_nonneg_left l2 e1, mul_nonneg e2 hL0]
    have hsum0 : 0 ≤ ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) := by
      refine Finset.sum_nonneg fun n _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg ha0 vonMangoldt_nonneg) (mul_nonneg ha0 vonMangoldt_nonneg)
    have hsum : ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) ≤ 64 * (N + M) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter,
        ← Finset.sum_filter]
      have h1 := hnp m₁ (by omega)
      have h2 := hnp m₂ (by omega)
      have h3 : ∀ x y : ℝ, x ≤ D → y ≤ D → x * L + y * L ≤ 64 * (N + M) := by
        intro x y hx hy
        have hx' := mul_le_mul_of_nonneg_right hx hL0
        have hy' := mul_le_mul_of_nonneg_right hy hL0
        have hk : D * L ≤ 32 * ((N : ℝ) + M) := by rw [mul_comm D L, ← h32]; exact hkey
        linarith
      exact h3 _ _ h1 h2
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ W / N), abs_of_nonneg hsum0]
    have h5 : (W : ℝ) / N * ∑ n ∈ S, (if (n + m₁).Prime ∧ (n + m₂).Prime then (0 : ℝ)
        else (a * (Λ (n + m₁) : ℝ)) * (a * (Λ (n + m₂) : ℝ))) ≤ (W : ℝ) / N * (64 * (N + M)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h6 : (W : ℝ) / N * (64 * (N + M)) ≤ 64 * W * (1 + M) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      have hMr : (0 : ℝ) ≤ M := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hNr (by positivity : (0 : ℝ) ≤ 64 * W * M)]
    linarith
  have := add_le_add hpp hlin
  linarith
end Wrap1

namespace Wrap2


/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1: Selberg Quadratic-Form Sieve Reduction

This reduction reduces the Selberg sieve upper bound on shifted prime pairs `parent.H2` into two
clean ingredients using the Selberg quadratic form at level `z = Nat.sqrt (Nat.sqrt N)`:
- `H1`: Existence of bounded Selberg sieve weights (`lam 1 = 1`, `∀ d, |lam d| ≤ 1`) whose main
  quadratic form is `O(1 / (log (N + 2)) ^ 2)`.
- `H2`: Uniform remainder-term bound for the Selberg quadratic form over `1 ≤ d₁, d₂ ≤ z`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open HardyLittlewood Filter Finset
open scoped Topology

/-- Existence of bounded Selberg sieve weights (`lam 1 = 1`, `|lam d| ≤ 1`) whose main quadratic
form at level `z = Nat.sqrt (Nat.sqrt N)` is `O(1 / (log (N + 2)) ^ 2)`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∃ lam : ℕ → ℝ, lam 1 = 1 ∧ (∀ d, |lam d| ≤ 1) ∧
        (Real.log ((N : ℝ) + 2)) ^ 2 *
          ∑ d₁ ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt N)),
            ∑ d₂ ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt N)),
              lam d₁ * lam d₂ *
                ((((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                  (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ) /
                  ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤ C

/-- Uniform Selberg remainder-term bound at level `z = Nat.sqrt (Nat.sqrt N)`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
        ∑ d₁ ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt N)),
          ∑ d₂ ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt N)),
            |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
                (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
              ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                  (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))| ≤ C

lemma divisors_mul_prime_filter_le {p q z : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hz1 : 1 ≤ z) (hzp : z < p) (hzq : z < q) :
    (p * q).divisors.filter (· ≤ z) = {1} := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hd, _⟩, hdz⟩
    rcases Nat.dvd_mul.mp hd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    rcases hp.eq_one_or_self_of_dvd d₁ hd₁ with rfl | h1
    · rcases hq.eq_one_or_self_of_dvd d₂ hd₂ with rfl | h2
      · rfl
      · omega
    · rcases hq.eq_one_or_self_of_dvd d₂ hd₂ with rfl | h2
      · omega
      · have hq1 : 1 ≤ q := hq.one_lt.le
        have hle : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
        rw [h1, h2] at hdz
        omega
  · rintro rfl
    exact ⟨⟨one_dvd _, mul_ne_zero hp.ne_zero hq.ne_zero⟩, hz1⟩

lemma card_prime_pairs_le_small_add_selberg {N z a b : ℕ} {S : Finset ℕ} {lam : ℕ → ℝ}
    (hS : S ⊆ Finset.Ioc 0 N) (hz1 : 1 ≤ z) (hlam1 : lam 1 = 1) :
    ((S.filter (fun n => (n + a).Prime ∧ (n + b).Prime)).card : ℝ) ≤
      (z : ℝ) + ∑ n ∈ S, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 := by
  set P := S.filter (fun n => (n + a).Prime ∧ (n + b).Prime)
  set P_small := P.filter (fun n => n + a ≤ z ∨ n + b ≤ z)
  set P_large := P.filter (fun n => ¬ (n + a ≤ z ∨ n + b ≤ z))
  have hcard : P.card = P_small.card + P_large.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext n
      simp only [P_small, P_large, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [P_small, P_large, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  have hsmall : P_small.card ≤ z := by
    have hsub : P_small ⊆ Finset.Ioc 0 z := by
      intro n hn
      have hnP : n ∈ P := (Finset.mem_filter.mp hn).1
      have hcond : n + a ≤ z ∨ n + b ≤ z := (Finset.mem_filter.mp hn).2
      have hnS : n ∈ S := (Finset.mem_filter.mp hnP).1
      have hn0 : 0 < n := (Finset.mem_Ioc.mp (hS hnS)).1
      exact Finset.mem_Ioc.mpr ⟨hn0, by omega⟩
    calc
      P_small.card ≤ (Finset.Ioc 0 z).card := Finset.card_le_card hsub
      _ = z := by simp
  have hlarge :
      (P_large.card : ℝ) ≤
        ∑ n ∈ S, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 := by
    have heq :
        (P_large.card : ℝ) =
          ∑ n ∈ P_large, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 := by
      calc
        (P_large.card : ℝ) = ∑ _n ∈ P_large, (1 : ℝ) := by simp
        _ = ∑ n ∈ P_large, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 := by
          apply Finset.sum_congr rfl
          intro n hn
          have hnP : n ∈ P := (Finset.mem_filter.mp hn).1
          have hcond : ¬ (n + a ≤ z ∨ n + b ≤ z) := (Finset.mem_filter.mp hn).2
          have hpr : (n + a).Prime ∧ (n + b).Prime := (Finset.mem_filter.mp hnP).2
          have hdiv := divisors_mul_prime_filter_le hpr.1 hpr.2 hz1 (by omega) (by omega)
          rw [hdiv, Finset.sum_singleton, hlam1]
          norm_num
    rw [heq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    · intro n _ _
      exact sq_nonneg _
  have hcardR : (P.card : ℝ) = (P_small.card : ℝ) + (P_large.card : ℝ) := by
    exact_mod_cast hcard
  have hsmallR : (P_small.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hsmall
  linarith

lemma selberg_quadratic_expansion {z a b : ℕ} {S : Finset ℕ} {lam : ℕ → ℝ}
    (hpos : ∀ n ∈ S, 0 < (n + a) * (n + b)) :
    ∑ n ∈ S, (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 =
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ * ((S.filter (fun n => Nat.lcm d₁ d₂ ∣ (n + a) * (n + b))).card : ℝ) := by
  have hterm : ∀ n ∈ S,
      (∑ d ∈ ((n + a) * (n + b)).divisors.filter (· ≤ z), lam d) ^ 2 =
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          if Nat.lcm d₁ d₂ ∣ (n + a) * (n + b) then lam d₁ * lam d₂ else 0 := by
    intro n hn
    set M := (n + a) * (n + b)
    have hM0 : M ≠ 0 := (hpos n hn).ne'
    have hdiv_eq : M.divisors.filter (· ≤ z) = (Finset.Icc 1 z).filter (fun d => d ∣ M) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, hdz⟩
        have hd0 : d ≠ 0 := fun h0 => hM0 (zero_dvd_iff.mp (h0 ▸ hd))
        exact ⟨⟨Nat.pos_of_ne_zero hd0, hdz⟩, hd⟩
      · rintro ⟨⟨_, hdz⟩, hd⟩
        exact ⟨⟨hd, hM0⟩, hdz⟩
    rw [hdiv_eq, sq, Finset.sum_mul_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d₁ _
    by_cases h1 : d₁ ∣ M
    · rw [if_pos h1, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d₂ _
      by_cases h2 : d₂ ∣ M
      · rw [if_pos h2, if_pos (Nat.lcm_dvd_iff.mpr ⟨h1, h2⟩)]
      · rw [if_neg h2, if_neg (fun h => h2 (Nat.lcm_dvd_iff.mp h).2)]
    · rw [if_neg h1]
      symm
      apply Finset.sum_eq_zero
      intro d₂ _
      rw [if_neg (fun h => h1 (Nat.lcm_dvd_iff.mp h).1)]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d₂ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma small_term_le_one {W N : ℕ} (hN : max 2 (2 * (64 * W) ^ 4) ≤ N) :
    (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 * (Nat.sqrt (Nat.sqrt N) : ℝ) ≤ 1 := by
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNW : 2 * (64 * W) ^ 4 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2)))
  have hu_pos : 0 < u := by
    dsimp only [u]
    positivity
  have hu8 : u ^ 8 = (N : ℝ) + 2 := by
    dsimp only [u]
    have h1 : 0 ≤ (N : ℝ) + 2 := by linarith
    have h2 : 0 ≤ Real.sqrt ((N : ℝ) + 2) := Real.sqrt_nonneg _
    have h3 : 0 ≤ Real.sqrt (Real.sqrt ((N : ℝ) + 2)) := Real.sqrt_nonneg _
    calc
      (Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2)))) ^ 8
          = (((Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2)))) ^ 2) ^ 2) ^ 2 := by ring
      _ = ((Real.sqrt (Real.sqrt ((N : ℝ) + 2))) ^ 2) ^ 2 := by rw [Real.sq_sqrt h3]
      _ = (Real.sqrt ((N : ℝ) + 2)) ^ 2 := by rw [Real.sq_sqrt h2]
      _ = (N : ℝ) + 2 := Real.sq_sqrt h1
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlog_le : Real.log ((N : ℝ) + 2) ≤ 8 * u := by
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    calc
      Real.log ((N : ℝ) + 2) = Real.log (u ^ 8) := by rw [hu8]
      _ = 8 * Real.log u := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * u := by linarith
  have hlog_sq : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ 64 * u ^ 2 := by
    calc
      (Real.log ((N : ℝ) + 2)) ^ 2 ≤ (8 * u) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 64 * u ^ 2 := by ring
  set z : ℕ := Nat.sqrt (Nat.sqrt N)
  have hz4_nat : z ^ 4 ≤ N := by
    have h1 : z * z ≤ Nat.sqrt N := Nat.sqrt_le (Nat.sqrt N)
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    calc
      z ^ 4 = (z * z) * (z * z) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      _ ≤ N := h2
  have hz4 : (z : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hz4_nat
  have hNW_real : 2 * (64 * (W : ℝ)) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hNW
  have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hpow4 : ((W : ℝ) * (64 * u ^ 2) * (z : ℝ)) ^ 4 ≤ (N : ℝ) ^ 4 := by
    have h_eq :
        ((W : ℝ) * (64 * u ^ 2) * (z : ℝ)) ^ 4 =
          (64 * (W : ℝ)) ^ 4 * u ^ 8 * (z : ℝ) ^ 4 := by ring
    rw [h_eq, hu8]
    have hfac1 : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
    have hfac2 : 2 * (64 * (W : ℝ)) ^ 4 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (64 * (W : ℝ)) ^ 4 := by positivity
    calc
      (64 * (W : ℝ)) ^ 4 * ((N : ℝ) + 2) * (z : ℝ) ^ 4
          ≤ (64 * (W : ℝ)) ^ 4 * (2 * (N : ℝ)) * (N : ℝ) := by
            have h1 : (64 * (W : ℝ)) ^ 4 * ((N : ℝ) + 2) ≤ (64 * (W : ℝ)) ^ 4 * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac1 hnonneg
            exact mul_le_mul h1 hz4 (by positivity) (by positivity)
      _ = (2 * (64 * (W : ℝ)) ^ 4) * (N : ℝ) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hfac2 (by positivity)
      _ = (N : ℝ) ^ 4 := by ring
  have hleN : (W : ℝ) * (64 * u ^ 2) * (z : ℝ) ≤ (N : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hNpos.le hpow4
  have hstep :
      (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 * (z : ℝ) ≤
        (W : ℝ) / (N : ℝ) * (64 * u ^ 2) * (z : ℝ) := by
    have h1 : (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
        (W : ℝ) / (N : ℝ) * (64 * u ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg z)
  calc
    (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 * (z : ℝ)
        ≤ (W : ℝ) / (N : ℝ) * (64 * u ^ 2) * (z : ℝ) := hstep
    _ = ((W : ℝ) * (64 * u ^ 2) * (z : ℝ)) / (N : ℝ) := by ring
    _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hleN hNpos.le
    _ = 1 := div_self hNpos.ne'

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ h12
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ h12
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ h12
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  obtain ⟨C₁, hC₁, hN₁⟩ := hs1 r hr
  obtain ⟨C₂, hC₂, hN₂⟩ := hs2 r hr
  refine ⟨C₁ + C₂ + 1, by linarith, ?_⟩
  filter_upwards [hN₁, hN₂, eventually_ge_atTop (max 2 (2 * (64 * W) ^ 4))] with N h1N h2N hNbig
  obtain ⟨lam, hlam1, hlam_bd, hmain_bd⟩ := h1N
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWposR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  set z : ℕ := Nat.sqrt (Nat.sqrt N)
  have hz1 : 1 ≤ z := by
    dsimp only [z]
    have hsq1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  set S : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  have hSsub : S ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  have hSpos : ∀ n ∈ S, 0 < (n + m i₁) * (n + m i₂) := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Ioc.mp (hSsub hn)).1
    exact Nat.mul_pos (by omega) (by omega)
  have hfilt_pr :
      (Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime) =
      S.filter (fun n => (n + m i₁).Prime ∧ (n + m i₂).Prime) := by
    dsimp only [S]
    rw [Finset.filter_filter]
  have hcard_le :
      (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) ≤
      (z : ℝ) + ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) := by
    rw [hfilt_pr]
    calc
      ((S.filter (fun n => (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ)
          ≤ (z : ℝ) + ∑ n ∈ S,
              (∑ d ∈ ((n + m i₁) * (n + m i₂)).divisors.filter (· ≤ z), lam d) ^ 2 :=
            card_prime_pairs_le_small_add_selberg hSsub hz1 hlam1
      _ = (z : ℝ) + ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            lam d₁ * lam d₂ *
              ((S.filter (fun n => Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) := by
            rw [selberg_quadratic_expansion hSpos]
      _ = (z : ℝ) + ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            lam d₁ * lam d₂ *
              (((Finset.Ioc 0 N).filter (fun n : ℕ =>
                (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro d₁ _
            apply Finset.sum_congr rfl
            intro d₂ _
            congr 2
            dsimp only [S]
            rw [Finset.filter_filter]
  set cN : ℝ := (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2
  have hcN0 : 0 ≤ cN := by positivity
  have hsmall : cN * (z : ℝ) ≤ 1 := small_term_le_one hNbig
  have hquad_split :
      cN * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) ≤
      C₁ + C₂ := by
    have hsum_le :
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            (((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) ≤
        (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
              (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))) +
        (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
            ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
              (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))|) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro d₁ _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro d₂ _
      set A := (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ)
      set B := ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
        (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
          (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ)
      have hlam_prod : |lam d₁ * lam d₂| ≤ 1 := by
        rw [abs_mul]
        calc
          |lam d₁| * |lam d₂| ≤ 1 * 1 :=
            mul_le_mul (hlam_bd d₁) (hlam_bd d₂) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hrem : lam d₁ * lam d₂ * (A - B) ≤ |A - B| := by
        calc
          lam d₁ * lam d₂ * (A - B) ≤ |lam d₁ * lam d₂ * (A - B)| := le_abs_self _
          _ = |lam d₁ * lam d₂| * |A - B| := abs_mul _ _
          _ ≤ 1 * |A - B| := mul_le_mul_of_nonneg_right hlam_prod (abs_nonneg _)
          _ = |A - B| := one_mul _
      linarith
    have hmain_eq :
        cN * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
              (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ)) =
        (Real.log ((N : ℝ) + 2)) ^ 2 *
          ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            lam d₁ * lam d₂ *
              ((((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ) /
                ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
      dsimp only [cN]
      rw [mul_comm ((W : ℝ) / (N : ℝ)), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d₂ _
      have hWne : (W : ℝ) ≠ 0 := hWposR.ne'
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      field_simp [hWne, hNne]
    calc
      cN * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            (((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ)
          ≤ cN * ((∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
              lam d₁ * lam d₂ *
                (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                    (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))) +
            (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
              |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
                  (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
                ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                    (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))|)) :=
            mul_le_mul_of_nonneg_left hsum_le hcN0
      _ = cN * (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
              lam d₁ * lam d₂ *
                (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                    (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))) +
          cN * (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
              |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
                  (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
                ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                    (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))|) :=
            mul_add _ _ _
      _ ≤ C₁ + C₂ := by
            rw [hmain_eq]
            exact add_le_add hmain_bd h2N
  have htotal :
      cN * (((Finset.Ioc 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) ≤
      cN * (z : ℝ) + cN * ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        lam d₁ * lam d₂ *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hcard_le hcN0
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace Hyp1

/-!
# Bounded Selberg sieve weights for a pair of distinct shifts

Registered hypothesis H1 of the reduction (PR #101954).
The weights and diagonalization follow Heath-Brown, *Lectures on sieves*, §2,
formula (2.3) and Lemma 2.2; §3 gives the twin-prime application.
The lower bound here groups pairs of integers by the radical of their product.
-/

open Filter Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace SelbergWeights

noncomputable def kernel (W a b d : ℕ) (r : ZMod W) : ℝ :=
  (((range (W * d)).filter (fun x : ℕ => (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))).card : ℝ) /
    (d : ℝ)

private def rootSet {d : ℕ} [NeZero d] (a b : ℕ) : Finset (ZMod d) :=
  univ.filter fun x => (x + a) * (x + b) = 0

private def rootCount (d a b : ℕ) : ℕ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    (rootSet (d := d) a b).card

private theorem rootCount_eq_card {d : ℕ} [NeZero d] (a b : ℕ) :
    rootCount d a b = (rootSet (d := d) a b).card := by
  simp [rootCount, NeZero.ne d]

private theorem rootCount_mul {m n a b : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    rootCount (m * n) a b = rootCount m a b * rootCount n a b := by
  let _ : NeZero m := ⟨hm⟩
  let _ : NeZero n := ⟨hn⟩
  let _ : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  let e := ZMod.chineseRemainder h
  have hmem (x : ZMod (m * n)) : x ∈ rootSet a b ↔ e x ∈ rootSet a b ×ˢ rootSet a b := by
    simp only [rootSet, mem_filter, mem_univ, true_and, mem_product]
    rw [← e.injective.eq_iff, map_mul, map_add, map_add, map_natCast, map_natCast, map_zero]
    exact Prod.ext_iff
  simp only [rootCount_eq_card, ← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) (fun x hx => (hmem x).mp hx)
    (fun _ _ _ _ eq => e.injective eq) ?_
  intro y hy
  exact ⟨e.symm y, (hmem _).mpr (by simpa using hy), e.apply_symm_apply y⟩

private theorem rootCount_prime {p a b : ℕ} (hp : p.Prime) (hab : ¬p ∣ Nat.dist a b) :
    rootCount p a b = 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hab' : (a : ZMod p) ≠ (b : ZMod p) := by
    intro h
    apply hab
    have he := (ZMod.natCast_eq_natCast_iff a b p).mp h
    by_cases hle : a ≤ b
    · exact Nat.dist_eq_sub_of_le hle ▸ (Nat.modEq_iff_dvd' hle).mp he
    · have hle' : b ≤ a := le_of_not_ge hle
      exact Nat.dist_eq_sub_of_le_right hle' ▸ (Nat.modEq_iff_dvd' hle').mp he.symm
  have hr : rootSet (d := p) a b = {-(a : ZMod p), -(b : ZMod p)} := by
    ext x
    simp [rootSet, mul_eq_zero, eq_neg_iff_add_eq_zero]
  rw [rootCount_eq_card, hr, card_insert_of_notMem, card_singleton]
  simpa using hab'

private theorem rootCount_prod {a b : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ ¬p ∣ Nat.dist a b) :
    rootCount (∏ p ∈ Q, p) a b = 2 ^ Q.card := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
    have h : rootSet (d := 1) a b = univ := by
      ext x
      simp only [rootSet, mem_filter, mem_univ, true_and, iff_true]
      exact Subsingleton.elim _ _
    simp [rootCount_eq_card, h]
  | insert p Q hp ih =>
    have hQ' : ∀ q ∈ Q, q.Prime ∧ ¬q ∣ Nat.dist a b := fun q hq => hQ q (mem_insert_of_mem hq)
    obtain ⟨hprime, hndvd⟩ := hQ p (mem_insert_self p Q)
    have hne : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hQ' q hq).1.ne_zero
    have hc : p.Coprime (∏ q ∈ Q, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hprime (hQ' q hq).1).mpr fun e => hp (e ▸ hq)
    rw [prod_insert hp, card_insert_of_notMem hp, rootCount_mul hprime.ne_zero hne hc,
      rootCount_prime hprime hndvd, ih hQ', pow_succ']

private theorem rootCount_squarefree {d a b : ℕ} (hd : Squarefree d)
    (h : ∀ p ∈ d.primeFactors, ¬p ∣ Nat.dist a b) : rootCount d a b = 2 ^ d.primeFactors.card := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact rootCount_prod d.primeFactors (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, h p hp⟩)

theorem kernel_eq_rootCount {W a b d : ℕ} (hW : W ≠ 0) (hd : d ≠ 0) (hc : W.Coprime d)
    (r : ZMod W) : kernel W a b d r = (rootCount d a b : ℝ) / d := by
  let _ : NeZero d := ⟨hd⟩
  let _ : NeZero (W * d) := ⟨mul_ne_zero hW hd⟩
  let e := ZMod.chineseRemainder hc
  have he (x : ℕ) : e (x : ZMod (W * d)) = ((x : ZMod W), (x : ZMod d)) := by
    rw [map_natCast]
    exact Prod.ext (Prod.fst_natCast x) (Prod.snd_natCast x)
  let A := (range (W * d)).filter (fun x : ℕ => (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))
  have hdvd (x : ℕ) : (x : ZMod d) ∈ rootSet a b ↔ d ∣ (x + a) * (x + b) := by
    simp only [rootSet, mem_filter, mem_univ, true_and, ← Nat.cast_add, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
  have hh : A.card = (rootSet (d := d) a b).card := by
    refine Finset.card_bij (fun x _ => (x : ZMod d))
      (fun x hx => (hdvd x).mpr (mem_filter.mp hx).2.2) ?_ ?_
    · intro x hx y hy hxy
      have hr : (x : ZMod W) = (y : ZMod W) := (mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm
      have hcast : (x : ZMod (W * d)) = (y : ZMod (W * d)) := e.injective (by rw [he, he, hr, hxy])
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
    · intro y hy
      let x := (e.symm (r, y)).val
      have hcast : (x : ZMod (W * d)) = e.symm (r, y) := ZMod.natCast_zmod_val _
      have hpair : ((x : ZMod W), (x : ZMod d)) = (r, y) := by
        rw [← he, hcast, e.apply_symm_apply]
      have hy' : (x : ZMod d) = y := congrArg Prod.snd hpair
      refine ⟨x, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), congrArg Prod.fst hpair, ?_⟩, hy'⟩
      exact (hdvd _).mp (hy'.symm ▸ hy)
  rw [kernel, rootCount_eq_card]
  change (A.card : ℝ) / d = _
  rw [hh]

private def sievePrimes (M z : ℕ) : Finset ℕ := (Nat.primesLE z).filter fun p => ¬p ∣ M

private theorem mem_sievePrimes {M z p : ℕ} :
    p ∈ sievePrimes M z ↔ p ≤ z ∧ p.Prime ∧ ¬p ∣ M := by
  simp only [sievePrimes, mem_filter, Nat.mem_primesLE, and_assoc]

private theorem sievePrimes_three {M z p : ℕ} (hM : 2 ∣ M) (hp : p ∈ sievePrimes M z) : 3 ≤ p := by
  obtain ⟨_, hp', hndvd⟩ := mem_sievePrimes.mp hp
  have hne : p ≠ 2 := fun e => hndvd (e.symm ▸ hM)
  have := hp'.two_le
  omega

private def sieveProduct (M z : ℕ) : ℕ := ∏ p ∈ sievePrimes M z, p

private theorem primeFactors_sieveProduct (M z : ℕ) :
    (sieveProduct M z).primeFactors = sievePrimes M z :=
  Nat.primeFactors_prod fun _ hp => (mem_sievePrimes.mp hp).2.1

private theorem squarefree_sieveProduct (M z : ℕ) : Squarefree (sieveProduct M z) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
    (fun p hp => (mem_sievePrimes.mp hp).2.1.squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (mem_sievePrimes.mp hp).2.1
    (mem_sievePrimes.mp hq).2.1).mpr hne)

private theorem mem_sievePrimes_of_prime_dvd {M z p : ℕ} (hp : p.Prime) (hd : p ∣ sieveProduct M z) :
    p ∈ sievePrimes M z := by
  rw [← primeFactors_sieveProduct]
  exact Nat.mem_primeFactors.mpr ⟨hp, hd, (squarefree_sieveProduct M z).ne_zero⟩

private noncomputable def density :=
  ArithmeticFunction.prodPrimeFactors (fun p : ℕ => (2 : ℝ) / p)

private theorem density_prime {p : ℕ} (hp : p.Prime) : density p = 2 / (p : ℝ) := by
  simp [density, hp.ne_zero, hp.primeFactors]

private noncomputable def sieve (M z : ℕ) (hM : 2 ∣ M) : BoundingSieve where
  support := ∅
  prodPrimes := sieveProduct M z
  prodPrimes_squarefree := squarefree_sieveProduct M z
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := density
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp _
    rw [density_prime hp]
    exact div_pos (by norm_num) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hd
    rw [density_prime hp]
    have hl : (3 : ℝ) ≤ p := by exact_mod_cast sievePrimes_three hM (mem_sievePrimes_of_prime_dvd hp hd)
    exact (div_lt_one (by positivity)).mpr (by linarith)

private def cutoff (s : BoundingSieve) (z : ℕ) : Finset ℕ := s.prodPrimes.divisors.filter (· ≤ z)

private theorem mem_cutoff {s : BoundingSieve} {z d : ℕ} :
    d ∈ cutoff s z ↔ d ∣ s.prodPrimes ∧ d ≤ z := by
  simp [cutoff, Nat.mem_divisors, s.prodPrimes_ne_zero]

private noncomputable def sieveMass (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ cutoff s z, s.selbergTerms d

private theorem sieveMass_pos {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) : 0 < sieveMass s z := by
  have hm : 1 ∈ cutoff s z := mem_cutoff.mpr ⟨one_dvd _, hz⟩
  exact (s.selbergTerms_pos (one_dvd _)).trans_le
    (single_le_sum (fun _ hd => (s.selbergTerms_pos (mem_cutoff.mp hd).1).le) hm)

private theorem selbergTerms_sieve {M z d : ℕ} (hM : 2 ∣ M) (hd : d ∣ sieveProduct M z) :
    (sieve M z hM).selbergTerms d = ∏ p ∈ d.primeFactors, 2 / ((p : ℝ) - 2) := by
  let s := sieve M z hM
  change s.selbergTerms d = _
  rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hd, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h3 := sievePrimes_three hM (mem_sievePrimes_of_prime_dvd hp' ((Nat.dvd_of_mem_primeFactors hp).trans hd))
  have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
  change density p * (1 - density p)⁻¹ = _
  rw [density_prime hp']
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  have h1 : 1 - 2 / (p : ℝ) ≠ 0 := by
    intro he
    have := (div_eq_iff hp0).mp (show (2 : ℝ) / p = 1 by linarith)
    linarith
  field_simp

end SelbergWeights

/- The two exponent coordinates at one sieve prime. -/


namespace SelbergWeights

def exponentPairs (B : ℕ) : Finset (ℕ × ℕ) :=
  (range (B + 1) ×ˢ range (B + 1)).erase (0, 0)

theorem exponentPairs_bound (B : ℕ) {p : ℕ} (hp : 3 ≤ p) :
    ∑ e ∈ exponentPairs B, (p : ℝ)⁻¹ ^ (e.1 + e.2) ≤ 2 / ((p : ℝ) - 2) := by
  let t := (p : ℝ)⁻¹
  let E := range (B + 1)
  let f : ℕ × ℕ → ℝ := fun e => t ^ (e.1 + e.2)
  have h00 : (0, 0) ∈ E ×ˢ E := by simp [E]
  have hsplit :
      (∑ e ∈ (E ×ˢ E).erase (0, 0), f e) = (∑ e ∈ E, t ^ e) ^ 2 - 1 := by
    apply (eq_sub_iff_add_eq).2
    rw [← show f (0, 0) = 1 by simp [f], sum_erase_add _ _ h00, sum_product]
    simp_rw [f, pow_add, ← mul_sum, ← sum_mul, sq]
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < (p : ℝ) := by linarith
  have ht : 0 ≤ t := inv_nonneg.mpr hpos.le
  have ht1 : t < 1 := (inv_lt_one₀ hpos).mpr (by linarith)
  have hs : (∑ e ∈ E, t ^ e) ≤ (1 - t)⁻¹ :=
    by simpa only [E, Nat.Ico_zero_eq_range, pow_zero, one_div] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := B + 1) ht ht1)
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hp2 : 0 < (p : ℝ) - 2 := by linarith
  change (∑ e ∈ (E ×ˢ E).erase (0, 0), f e) ≤ _
  rw [hsplit]
  calc
    _ ≤ (1 - t)⁻¹ ^ 2 - 1 := sub_le_sub_right (pow_le_pow_left₀ (by positivity) hs _) _
    _ = (2 * p - 1) / ((p : ℝ) - 1) ^ 2 := by
      dsimp only [t]
      field_simp
      ring
    _ ≤ 2 / ((p : ℝ) - 2) :=
      (div_le_div_iff₀ (sq_pos_of_pos hp1) hp2).mpr (by nlinarith)


private theorem inv_prod_of_primeFactors_subset {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hP : n.primeFactors ⊆ P) :
    (n : ℝ)⁻¹ = ∏ p ∈ P, (p : ℝ)⁻¹ ^ n.factorization p := by
  rw [← Finset.prod_subset hP (fun p _ hp => by
    simp [show n.factorization p = 0 from Finsupp.notMem_support_iff.mp hp])]
  simp_rw [inv_pow]
  rw [Finset.prod_inv_distrib]
  apply congrArg Inv.inv
  exact_mod_cast Nat.prod_primeFactors_pow_factorization hn

private theorem factorization_injOn_support {n m : ℕ} {P : Finset ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hsn : n.primeFactors ⊆ P) (hsm : m.primeFactors ⊆ P)
    (h : ∀ p ∈ P, n.factorization p = m.factorization p) : n = m := by
  have he : n.factorization = m.factorization := by
    ext p
    by_cases hp : p ∈ P
    · exact h p hp
    · exact (Finsupp.notMem_support_iff.mp (fun hnp => hp (hsn hnp))).trans
        (Finsupp.notMem_support_iff.mp (fun hmp => hp (hsm hmp))).symm
  rw [← Nat.prod_factorization_pow_eq_self hn, ← Nat.prod_factorization_pow_eq_self hm, he]

/-- The weight of all pairs with one prescribed set of prime factors. -/
theorem factorization_fibre_bound (B : ℕ) (P : Finset ℕ) (F : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, 3 ≤ p)
    (hF : ∀ x ∈ F, 0 < x.1 ∧ x.1 ≤ B ∧ 0 < x.2 ∧ x.2 ≤ B ∧
      (x.1 * x.2).primeFactors = P) :
    ∑ x ∈ F, ((x.1 : ℝ) * (x.2 : ℝ))⁻¹ ≤ ∏ p ∈ P, 2 / ((p : ℝ) - 2) := by
  classical
  let enc (x : ℕ × ℕ) (p : P) := (x.1.factorization p, x.2.factorization p)
  let A := Fintype.piFinset (fun _ : P => exponentPairs B)
  let weight (e : P → ℕ × ℕ) := ∏ p : P, ((p : ℕ) : ℝ)⁻¹ ^ ((e p).1 + (e p).2)
  have hsub (x : ℕ × ℕ) (hx : x ∈ F) :
      x.1.primeFactors ⊆ P ∧ x.2.primeFactors ⊆ P := by
    obtain ⟨h1, _, h2, _, he⟩ := hF x hx
    rw [← he]
    exact ⟨Nat.primeFactors_mono (Nat.dvd_mul_right _ _) (Nat.mul_pos h1 h2).ne',
           Nat.primeFactors_mono (Nat.dvd_mul_left _ _) (Nat.mul_pos h1 h2).ne'⟩
  have hMaps : Set.MapsTo enc (↑F) (↑A) := by
    intro x hx
    obtain ⟨h1p, h1B, h2p, h2B, hmul⟩ := hF x hx
    apply Fintype.mem_piFinset.mpr
    intro p
    simp only [exponentPairs, mem_erase, mem_product, mem_range, enc]
    refine ⟨?_, (Nat.factorization_lt p h1p.ne').trans_le (Nat.le_succ_of_le h1B),
      (Nat.factorization_lt p h2p.ne').trans_le (Nat.le_succ_of_le h2B)⟩
    intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change x.1.factorization p = 0 at h₁
    change x.2.factorization p = 0 at h₂
    have hnz : (x.1 * x.2).factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (hmul.symm ▸ p.property)
    simp [Nat.factorization_mul h1p.ne' h2p.ne', Finsupp.add_apply, h₁, h₂] at hnz
  have hInj : Set.InjOn enc (↑F) := by
    intro x hx y hy he
    have hx' := hF x hx
    have hy' := hF y hy
    refine Prod.ext (factorization_injOn_support hx'.1.ne' hy'.1.ne' (hsub x hx).1 (hsub y hy).1
      (fun p hp => congrArg Prod.fst (congrFun he ⟨p, hp⟩))) ?_
    exact factorization_injOn_support hx'.2.2.1.ne' hy'.2.2.1.ne'
      (hsub x hx).2 (hsub y hy).2
      (fun p hp => congrArg Prod.snd (congrFun he ⟨p, hp⟩))
  have hw (x : ℕ × ℕ) (hx : x ∈ F) :
      weight (enc x) = ((x.1 : ℝ) * (x.2 : ℝ))⁻¹ := by
    obtain ⟨h1, _, h2, _, _⟩ := hF x hx
    dsimp only [weight, enc]
    rw [Finset.prod_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹ ^ (x.1.factorization p + x.2.factorization p))]
    simp_rw [pow_add, Finset.prod_mul_distrib]
    rw [← inv_prod_of_primeFactors_subset h1.ne' (hsub x hx).1,
        ← inv_prod_of_primeFactors_subset h2.ne' (hsub x hx).2, mul_inv]
  calc
    _ = ∑ e ∈ F.image enc, weight e := by
      rw [Finset.sum_image hInj]
      exact Finset.sum_congr rfl fun x hx => (hw x hx).symm
    _ ≤ ∑ e ∈ A, weight e := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun x hx => hMaps hx)
      intro e _ _
      dsimp only [weight]
      positivity
    _ = ∏ p : P, ∑ e ∈ exponentPairs B, ((p : ℕ) : ℝ)⁻¹ ^ (e.1 + e.2) := by
      exact (Finset.prod_univ_sum (fun _ : P => exponentPairs B)
        (fun p e => ((p : ℕ) : ℝ)⁻¹ ^ (e.1 + e.2))).symm
    _ ≤ ∏ p : P, 2 / (((p : ℕ) : ℝ) - 2) := by
      apply Finset.prod_le_prod
      · intro p _
        positivity
      · intro p _
        exact exponentPairs_bound B (hP p p.property)
    _ = _ := Finset.prod_coe_sort P (fun p : ℕ => (2 : ℝ) / ((p : ℝ) - 2))

/-- Group pairs by the radical of their product, and bound each fibre separately. -/
private theorem sum_pair_weights_le_mass {M z x : ℕ} (hM : 2 ∣ M) (hx : x * x ≤ z)
    (A : Finset ℕ) (hA : ∀ n ∈ A, 0 < n ∧ n ≤ x ∧ n.Coprime M) :
    (∑ n ∈ A, (n : ℝ)⁻¹) ^ 2 ≤ sieveMass (sieve M z hM) z := by
  let rad (a : ℕ × ℕ) := ∏ p ∈ (a.1 * a.2).primeFactors, p
  let w (a : ℕ × ℕ) := ((a.1 : ℝ) * (a.2 : ℝ))⁻¹
  have hmaps : ∀ a ∈ A ×ˢ A, rad a ∈ cutoff (sieve M z hM) z := by
    intro a ha
    obtain ⟨h1, h1x, h1M⟩ := hA a.1 (mem_product.mp ha).1
    obtain ⟨h2, h2x, h2M⟩ := hA a.2 (mem_product.mp ha).2
    have hab0 := (Nat.mul_pos h1 h2).ne'
    have habz := (Nat.mul_le_mul h1x h2x).trans hx
    apply mem_cutoff.mpr
    constructor
    · change rad a ∣ sieveProduct M z
      apply (Nat.prod_primeFactors_dvd_iff (squarefree_sieveProduct M z).ne_zero).2
      rw [primeFactors_sieveProduct]
      intro p hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hc : (a.1 * a.2).Coprime M := Nat.coprime_mul_iff_left.mpr ⟨h1M, h2M⟩
      refine mem_sievePrimes.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hab0) hpd).trans habz, hprime, ?_⟩
      intro hpm
      have hone := Nat.dvd_gcd hpd hpm
      rw [hc.gcd_eq_one] at hone
      exact hprime.ne_one (Nat.dvd_one.mp hone)
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hab0) (Nat.prod_primeFactors_dvd (a.1 * a.2))).trans habz
  calc
    _ = ∑ a ∈ A ×ˢ A, w a := by
      simp only [w, mul_inv, sum_product, ← mul_sum, ← sum_mul, sq]
    _ = ∑ d ∈ cutoff (sieve M z hM) z, ∑ a ∈ (A ×ˢ A).filter (fun a => rad a = d), w a :=
      (Finset.sum_fiberwise_of_maps_to hmaps w).symm
    _ ≤ sieveMass (sieve M z hM) z := by
      apply sum_le_sum
      intro d hd
      rw [selbergTerms_sieve hM (mem_cutoff.mp hd).1]
      apply factorization_fibre_bound x d.primeFactors
      · intro p hp
        exact sievePrimes_three hM (mem_sievePrimes_of_prime_dvd (Nat.prime_of_mem_primeFactors hp)
          ((Nat.dvd_of_mem_primeFactors hp).trans (mem_cutoff.mp hd).1))
      · intro uv huv
        obtain ⟨hin, he⟩ := mem_filter.mp huv
        obtain ⟨hu, hu'⟩ := hA uv.1 (mem_product.mp hin).1
        obtain ⟨hv, hv'⟩ := hA uv.2 (mem_product.mp hin).2
        refine ⟨hu, hu'.1, hv, hv'.1, ?_⟩
        rw [← he]
        exact (Nat.primeFactors_prod_primeFactors (uv.1 * uv.2)).symm

private theorem progression_weight_lower {M q : ℕ} (hM : 0 < M) :
    Real.log (↑(q + 1) : ℝ) / M ≤ ∑ i ∈ range q, ((M * i + 1 : ℕ) : ℝ)⁻¹ := by
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  calc
    _ ≤ (harmonic q : ℝ) / M := div_le_div_of_nonneg_right (log_add_one_le_harmonic q) hM'.le
    _ = ∑ i ∈ range q, (↑(i + 1) : ℝ)⁻¹ / M := by
      simp [harmonic, sum_div, Rat.cast_sum]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [div_eq_mul_inv, ← mul_inv]
      apply inv_anti₀ (by positivity)
      exact_mod_cast (show M * i + 1 ≤ (i + 1) * M by
        rw [Nat.add_mul, one_mul, mul_comm i M]
        exact Nat.add_le_add_left (Nat.succ_le_of_lt hM) (M * i))

private theorem mass_lower {M z x : ℕ} (hM0 : 0 < M) (hM2 : 2 ∣ M) (hx : x * x ≤ z) :
    (Real.log (↑(x / M + 1) : ℝ) / M) ^ 2 ≤ sieveMass (sieve M z hM2) z := by
  let q := x / M
  let f (i : ℕ) := M * i + 1
  let A := (range q).image f
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hM0 (Nat.add_right_cancel hij)
  have hA : ∀ n ∈ A, 0 < n ∧ n ≤ x ∧ n.Coprime M := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    have hi' := mem_range.mp hi
    have hq : q * M ≤ x := Nat.div_mul_le_self x M
    have hmul : M * (i + 1) ≤ q * M := by
      rw [mul_comm M]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi')
    change 0 < M * i + 1 ∧ M * i + 1 ≤ x ∧ (M * i + 1).Coprime M
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.mul_add, mul_one] at hmul
      omega
    · rw [Nat.coprime_comm, add_comm, Nat.coprime_add_mul_left_right]
      exact Nat.coprime_one_right _
  have hlog : 0 ≤ Real.log (↑(q + 1) : ℝ) / M := by
    apply div_nonneg (Real.log_nonneg ?_) (by positivity)
    exact_mod_cast Nat.le_add_left 1 q
  calc
    _ ≤ (∑ i ∈ range q, (f i : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hlog (progression_weight_lower hM0) 2
    _ = (∑ n ∈ A, (n : ℝ)⁻¹) ^ 2 := by rw [show A = (range q).image f from rfl, sum_image hf.injOn]
    _ ≤ _ := sum_pair_weights_le_mass hM2 hx A hA

end SelbergWeights

/- A bound on the mass of the multiples of a divisor in the truncated Selberg sum. -/


namespace SelbergWeights

/-- The mass of multiples of `d` in the truncated Selberg sum is at most `ν(d)` times
the full mass. -/
theorem sum_selbergTerms_multiples_le (s : BoundingSieve) {z d : ℕ}
    (hd : d ∈ s.prodPrimes.divisors.filter (· ≤ z)) :
    (∑ r ∈ (s.prodPrimes.divisors.filter (· ≤ z)).filter (d ∣ ·), s.selbergTerms r) ≤
      s.nu d * ∑ r ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms r := by
  classical
  let T := s.prodPrimes.divisors.filter (· ≤ z)
  let U := T.filter (d ∣ ·)
  let productMap (x : ℕ × ℕ) := (x.1 / d) * x.2
  change (∑ r ∈ U, s.selbergTerms r) ≤ s.nu d * ∑ r ∈ T, s.selbergTerms r
  have hP0 := BoundingSieve.prodPrimes_ne_zero (s := s)
  have hTdvd {r : ℕ} (hr : r ∈ T) : r ∣ s.prodPrimes :=
    Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
  have hdP := hTdvd hd
  have hCoprime {r : ℕ} (hr : r ∈ U) : (r / d).Coprime d := by
    obtain ⟨hrT, hrd⟩ := Finset.mem_filter.mp hr
    apply Nat.coprime_of_squarefree_mul
    rw [Nat.div_mul_cancel hrd]
    exact BoundingSieve.squarefree_of_dvd_prodPrimes (hTdvd hrT)
  have hGcd {r f : ℕ} (hr : r ∈ U) (hf : f ∈ d.divisors) : ((r / d) * f).gcd d = f :=
    Nat.gcd_mul_of_coprime_of_dvd (hCoprime hr) (Nat.dvd_of_mem_divisors hf)
  have hInj : Set.InjOn productMap ↑(U ×ˢ d.divisors) := by
    rintro ⟨r, f⟩ hx ⟨r', f'⟩ hy he
    obtain ⟨hr, hf⟩ := Finset.mem_product.mp hx
    obtain ⟨hr', hf'⟩ := Finset.mem_product.mp hy
    change (r / d) * f = (r' / d) * f' at he
    have hff : f = f' := by
      simpa only [hGcd hr hf, hGcd hr' hf'] using congrArg (fun n => Nat.gcd n d) he
    subst f'
    have hfpos := Nat.pos_of_ne_zero
      (ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hf).2 (Nat.dvd_of_mem_divisors hf))
    have hqq : r / d = r' / d := Nat.mul_right_cancel hfpos he
    have hrr : r = r' := by
      simpa only [Nat.div_mul_cancel (Finset.mem_filter.mp hr).2,
        Nat.div_mul_cancel (Finset.mem_filter.mp hr').2] using congrArg (fun n => n * d) hqq
    exact Prod.ext hrr rfl
  have hImage : (U ×ˢ d.divisors).image productMap ⊆ T := by
    intro n hn
    obtain ⟨⟨r, f⟩, hx, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hr, hf⟩ := Finset.mem_product.mp hx
    obtain ⟨hrT, hrd⟩ := Finset.mem_filter.mp hr
    have hrP := hTdvd hrT
    have hrpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP0 hrP)
    have hprod : (r / d) * f ∣ r := calc
      _ ∣ (r / d) * d := Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hf)
      _ = r := Nat.div_mul_cancel hrd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hprod.trans hrP, hP0⟩,
      (Nat.le_of_dvd hrpos hprod).trans (Finset.mem_filter.mp hrT).2⟩
  have hSumDivisors : (∑ f ∈ d.divisors, s.selbergTerms f) = s.selbergTerms d * (s.nu d)⁻¹ := by
    rw [← Nat.divisors_filter_dvd_of_dvd hP0 hdP, Finset.sum_filter]
    exact BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
  have hMult := BoundingSieve.selbergTerms_isMultiplicative (s := s)
  have hInner {r : ℕ} (hr : r ∈ U) :
      (∑ f ∈ d.divisors, s.selbergTerms ((r / d) * f)) = s.selbergTerms r * (s.nu d)⁻¹ := calc
    _ = s.selbergTerms (r / d) * ∑ f ∈ d.divisors, s.selbergTerms f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f hf =>
        hMult.map_mul_of_coprime ((hCoprime hr).of_dvd_right (Nat.dvd_of_mem_divisors hf))
    _ = _ := by
      rw [hSumDivisors, ← mul_assoc, ← hMult.map_mul_of_coprime (hCoprime hr),
        Nat.div_mul_cancel (Finset.mem_filter.mp hr).2]
  have hBound : (∑ r ∈ U, s.selbergTerms r) / s.nu d ≤ ∑ r ∈ T, s.selbergTerms r := calc
    _ = ∑ r ∈ U, ∑ f ∈ d.divisors, s.selbergTerms ((r / d) * f) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r hr => (hInner hr).symm
    _ = ∑ n ∈ (U ×ˢ d.divisors).image productMap, s.selbergTerms n := by
      rw [Finset.sum_image hInj, Finset.sum_product]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hImage fun r hr _ =>
      (BoundingSieve.selbergTerms_pos (hTdvd hr)).le
  rw [mul_comm (s.nu d)]
  exact (div_le_iff₀ (BoundingSieve.nu_pos_of_dvd_prodPrimes hdP)).mp hBound

private noncomputable def multipleMass (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ r ∈ cutoff s z, if d ∣ r then s.selbergTerms r else 0

private noncomputable def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ((μ d : ℝ) * multipleMass s z d / sieveMass s z) / s.nu d

private theorem optimalWeight_off {s : BoundingSieve} {z d : ℕ} (hd : d ∉ cutoff s z) :
    optimalWeight s z d = 0 := by
  have hzero : multipleMass s z d = 0 := sum_eq_zero fun r hr => by
    have hrP := (mem_cutoff.mp hr).1
    have hr0 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hrP)
    have hnd : ¬d ∣ r := fun h => hd (mem_cutoff.mpr ⟨h.trans hrP,
      (Nat.le_of_dvd hr0 h).trans (mem_cutoff.mp hr).2⟩)
    simp [hnd]
  simp [optimalWeight, hzero]

private theorem optimalWeight_one {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  have hmass : (∑ d ∈ cutoff s z, s.selbergTerms d) ≠ 0 := (sieveMass_pos (s := s) hz).ne'
  simp [optimalWeight, multipleMass, sieveMass, hmass, s.nu_mult.map_one]

private theorem abs_optimalWeight_le {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |optimalWeight s z d| ≤ 1 := by
  by_cases hd : d ∈ cutoff s z
  · have hdP := (mem_cutoff.mp hd).1
    have hpos := s.nu_pos_of_dvd_prodPrimes hdP
    have hmass := sieveMass_pos (s := s) hz
    have hnonneg : 0 ≤ multipleMass s z d := by
      rw [multipleMass, ← sum_filter]
      exact sum_nonneg fun r hr => (s.selbergTerms_pos (mem_cutoff.mp (mem_filter.mp hr).1).1).le
    have hbound : multipleMass s z d ≤ s.nu d * sieveMass s z := by
      rw [multipleMass, ← sum_filter]
      exact sum_selbergTerms_multiples_le s hd
    have hmu : |(μ d : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hdP)
    rw [optimalWeight, abs_div, abs_div, abs_mul, hmu, one_mul, abs_of_nonneg hnonneg,
      abs_of_pos hmass, abs_of_pos hpos, div_le_iff₀ hpos, one_mul, div_le_iff₀ hmass]
    exact hbound
  · simp [optimalWeight_off hd]

private theorem sum_moebius {n : ℕ} : (∑ e ∈ n.divisors, (μ e : ℝ)) = if n = 1 then 1 else 0 := by
  calc
    _ = ((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) n := by
      simpa only [ArithmeticFunction.intCoe_apply] using
        (ArithmeticFunction.coe_zeta_mul_apply (f := (μ : ArithmeticFunction ℝ)) (x := n)).symm
    _ = _ := by rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply]

private theorem moebius_slice {f r : ℕ} (hr : Squarefree r) :
    ∑ d ∈ r.divisors.filter (f ∣ ·), (μ d : ℝ) = if f = r then (μ f : ℝ) else 0 := by
  by_cases hf : f ∣ r
  · have hf0 : 0 < f := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hr.ne_zero hf)
    have hfr : f * (r / f) = r := Nat.mul_div_cancel' hf
    have hq0 : r / f ≠ 0 := right_ne_zero_of_mul (hfr ▸ hr.ne_zero)
    have hc : f.Coprime (r / f) := Nat.coprime_of_squarefree_mul (by rwa [hfr])
    have hmap (e : ℕ) (he : e ∈ (r / f).divisors) : f * e ∈ r.divisors.filter (f ∣ ·) := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hr.ne_zero⟩, Nat.dvd_mul_right _ _⟩
      rw [← hfr]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors he)
    have hs : (∑ d ∈ r.divisors.filter (f ∣ ·), (μ d : ℝ)) =
        ∑ e ∈ (r / f).divisors, (μ (f * e) : ℝ) := by
      symm
      refine sum_bij (fun e _ => f * e) hmap (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hf0 he) ?_ ?_
      · intro d hd
        obtain ⟨hd', hfd⟩ := mem_filter.mp hd
        refine ⟨d / f, Nat.mem_divisors.mpr ⟨?_, hq0⟩, Nat.mul_div_cancel' hfd⟩
        exact (Nat.dvd_div_iff_mul_dvd hf).mpr (by
          rw [Nat.mul_div_cancel' hfd]
          exact Nat.dvd_of_mem_divisors hd')
      · intro e he
        rfl
    have hm (e : ℕ) (he : e ∈ (r / f).divisors) : (μ (f * e) : ℝ) = (μ f : ℝ) * (μ e : ℝ) := by
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hc.of_dvd_right (Nat.dvd_of_mem_divisors he))
    have heq : r / f = 1 ↔ f = r := by
      constructor
      · intro he
        simpa [he] using hfr
      · rintro rfl
        exact Nat.div_self hf0
    rw [hs, sum_congr rfl hm, ← mul_sum, sum_moebius]
    simp [heq, mul_ite]
  · have he : f ≠ r := fun e => hf (e ▸ dvd_rfl)
    rw [if_neg he]
    exact sum_eq_zero fun d hd => (hf ((mem_filter.mp hd).2.trans
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))).elim

private theorem optimalWeight_transform (s : BoundingSieve) (z f : ℕ) :
    (∑ d ∈ s.prodPrimes.divisors, if f ∣ d then s.nu d * optimalWeight s z d else 0) =
      if f ∈ cutoff s z then (μ f : ℝ) * s.selbergTerms f / sieveMass s z else 0 := by
  have hslice (r : ℕ) (hr : r ∈ cutoff s z) :
      (∑ d ∈ s.prodPrimes.divisors, if f ∣ d ∧ d ∣ r then (μ d : ℝ) else 0) =
        if f = r then (μ f : ℝ) else 0 := by
    have hrP := (mem_cutoff.mp hr).1
    rw [← sum_filter, show s.prodPrimes.divisors.filter (fun d => f ∣ d ∧ d ∣ r) =
      (s.prodPrimes.divisors.filter (· ∣ r)).filter (f ∣ ·) by ext d; simp only [mem_filter]; tauto,
      Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hrP]
    exact moebius_slice (s.squarefree_of_dvd_prodPrimes hrP)
  have hcancel (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) :
      s.nu d * optimalWeight s z d = (μ d : ℝ) * multipleMass s z d / sieveMass s z := by
    unfold optimalWeight
    field_simp [(s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)).ne']
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors, if f ∣ d then (μ d : ℝ) * multipleMass s z d else 0) /
        sieveMass s z := by
      rw [sum_div]
      apply sum_congr rfl
      intro d hd
      by_cases h : f ∣ d <;> simp [h, hcancel d hd]
    _ = (∑ r ∈ cutoff s z, (if f = r then (μ f : ℝ) else 0) * s.selbergTerms r) /
        sieveMass s z := by
      congr 1
      simp_rw [multipleMass, mul_sum, ite_sum_zero, mul_ite, mul_zero, ← ite_and]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [← hslice r hr, sum_mul]
      simp_rw [ite_mul, zero_mul]
    _ = _ := by
      simp only [ite_mul, zero_mul, sum_ite_eq]
      by_cases hf : f ∈ cutoff s z <;> simp [hf]

private theorem mainSum_optimalWeight {s : BoundingSieve} {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) = 1 / sieveMass s z := by
  have hmass := (sieveMass_pos (s := s) hz).ne'
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  simp_rw [optimalWeight_transform]
  calc
    _ = ∑ f ∈ cutoff s z, (s.selbergTerms f)⁻¹ *
        ((μ f : ℝ) * s.selbergTerms f / sieveMass s z) ^ 2 := by
      rw [cutoff, sum_filter]
      apply sum_congr rfl
      intro f hf
      simp only [mem_filter, hf, true_and]
      by_cases h : f ≤ z <;> simp [h]
    _ = ∑ f ∈ cutoff s z, s.selbergTerms f / (sieveMass s z) ^ 2 := by
      apply sum_congr rfl
      intro f hf
      have hfP := (mem_cutoff.mp hf).1
      have hgn := (s.selbergTerms_pos hfP).ne'
      have hmu : (μ f : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hfP)
      rw [div_pow, mul_pow, hmu, one_mul]
      field_simp
    _ = _ := by
      rw [← sum_div, ← sieveMass]
      field_simp

end SelbergWeights

/- Exact shape of the weight input to the registered Selberg sieve. -/


namespace SelbergWeights

def UniformWeights (W a b : ℕ) (r : ZMod W) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∃ lam : ℕ → ℝ, lam 1 = 1 ∧ (∀ d, |lam d| ≤ 1) ∧
      Real.log ((N : ℝ) + 2) ^ 2 *
        (∑ d₁ ∈ Icc 1 (Nat.sqrt (Nat.sqrt N)),
          ∑ d₂ ∈ Icc 1 (Nat.sqrt (Nat.sqrt N)),
            lam d₁ * lam d₂ * kernel W a b (d₁.lcm d₂) r) ≤ C

theorem exactFromUniformWeights
    (h : ∀ {W a b : ℕ}, 0 < W → a ≠ b → ∀ r : ZMod W, UniformWeights W a b r) :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k m _ _ hinj _ i₁ i₂ hne
  apply Filter.Eventually.of_forall
  intro s W r _
  exact h (OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s)
    (hinj.ne hne) r

private theorem kernel_eq_density {W a b M z d : ℕ} (hW : W ≠ 0) (hWM : W ∣ M)
    (habM : Nat.dist a b ∣ M) (hd : d ∣ sieveProduct M z) (r : ZMod W) :
    kernel W a b d r = density d := by
  have hsf := (squarefree_sieveProduct M z).squarefree_of_dvd hd
  have hgood (p : ℕ) (hp : p ∈ d.primeFactors) : p ∈ sievePrimes M z :=
    mem_sievePrimes_of_prime_dvd (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  have hcop : W.Coprime d := by
    suffices W.Coprime (∏ p ∈ d.primeFactors, p) by rwa [Nat.prod_primeFactors_of_squarefree hsf] at this
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
      (fun hpW => (mem_sievePrimes.mp (hgood p hp)).2.2 (hpW.trans hWM))).symm
  have hshift (p : ℕ) (hp : p ∈ d.primeFactors) : ¬p ∣ Nat.dist a b :=
    fun he => (mem_sievePrimes.mp (hgood p hp)).2.2 (he.trans habM)
  have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
  rw [kernel_eq_rootCount hW hsf.ne_zero hcop, rootCount_squarefree hsf hshift, density,
    ArithmeticFunction.prodPrimeFactors_apply hsf.ne_zero, prod_div_distrib, prod_const, hprod]
  norm_cast

private theorem weighted_product_sum_eq {T U : Finset ℕ} (hTU : T ⊆ U) {w : ℕ → ℝ}
    (hw : ∀ d ∉ T, w d = 0) (K : ℕ → ℝ) :
    (∑ d ∈ U, ∑ e ∈ U, w d * w e * K (d.lcm e)) = ∑ d ∈ T, ∑ e ∈ T, w d * w e * K (d.lcm e) := by
  symm
  calc
    _ = ∑ d ∈ T, ∑ e ∈ U, w d * w e * K (d.lcm e) := by
      apply sum_congr rfl
      intro d hd
      exact sum_subset hTU fun e _ he => by simp [hw e he]
    _ = _ := sum_subset hTU fun d _ hd => by simp [hw d hd]

private theorem mainSum_as_Icc {s : BoundingSieve} {z : ℕ} (w : ℕ → ℝ)
    (hw : ∀ d ∉ cutoff s z, w d = 0) (K : ℕ → ℝ) (hK : ∀ d, d ∣ s.prodPrimes → K d = s.nu d) :
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, w d * w e * K (d.lcm e)) = s.mainSum (BoundingSieve.lambdaSquared w) := by
  have hIcc : cutoff s z ⊆ Icc 1 z := by
    intro d hd
    obtain ⟨hdP, hdz⟩ := mem_cutoff.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hdP), hdz⟩
  have hdiv : cutoff s z ⊆ s.prodPrimes.divisors := fun _ hd => (mem_filter.mp hd).1
  calc
    _ = ∑ d ∈ cutoff s z, ∑ e ∈ cutoff s z, w d * w e * K (d.lcm e) := weighted_product_sum_eq hIcc hw K
    _ = ∑ d ∈ cutoff s z, ∑ e ∈ cutoff s z, w d * w e * s.nu (d.lcm e) := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      rw [hK _ (Nat.lcm_dvd (mem_cutoff.mp hd).1 (mem_cutoff.mp he).1)]
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors, w d * w e * s.nu (d.lcm e) :=
      (weighted_product_sum_eq hdiv hw s.nu).symm
    _ = _ := by
      rw [s.mainSum_lambdaSquared_eq_sum_sum_mul]
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      have hgd := (Nat.gcd_dvd_left d e).trans (Nat.dvd_of_mem_divisors hd)
      rw [s.nu_mult.map_lcm (s.nu_pos_of_dvd_prodPrimes hgd).ne', div_eq_mul_inv]
      ring

private theorem mass_log_bound {M N : ℕ} (hM0 : 0 < M) (hM2 : 2 ∣ M) (hN : (M * max M 2) ^ 8 ≤ N) :
    (Real.log ((N : ℝ) + 2) / (17 * (M : ℝ))) ^ 2 ≤
      sieveMass (sieve M N.sqrt.sqrt hM2) N.sqrt.sqrt := by
  let x := N.sqrt.sqrt.sqrt
  let q := x / M + 1
  have hx : M * max M 2 ≤ x := by
    dsimp only [x]
    simp only [Nat.le_sqrt', ← pow_mul]
    exact hN
  have hq : max M 2 ≤ x / M := (Nat.le_div_iff_mul_le hM0).mpr (by simpa only [mul_comm] using hx)
  have hMq : M ≤ q := (le_max_left M 2).trans (hq.trans (Nat.le_succ _))
  have hq2 : 2 ≤ q := (le_max_right M 2).trans (hq.trans (Nat.le_succ _))
  have hsmall : x + 1 ≤ q ^ 2 := by
    have hfloor : x < q * M := (Nat.div_lt_iff_lt_mul hM0).mp (Nat.lt_succ_self _)
    exact (Nat.succ_le_of_lt hfloor).trans (by simpa only [pow_two] using Nat.mul_le_mul_left q hMq)
  have hroot : N + 1 ≤ (x + 1) ^ 8 := calc
    _ ≤ (N.sqrt + 1) ^ 2 := Nat.succ_le_succ_sqrt' _
    _ ≤ ((N.sqrt.sqrt + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ_sqrt' _) _
    _ = (N.sqrt.sqrt + 1) ^ 4 := by ring
    _ ≤ ((x + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left (Nat.succ_le_succ_sqrt' _) _
    _ = _ := by ring
  have hpow : N + 2 ≤ q ^ 17 := calc
    _ ≤ q ^ 16 + 1 := Nat.add_le_add_right (hroot.trans (by
      simpa only [← pow_mul] using Nat.pow_le_pow_left hsmall 8)) 1
    _ ≤ q ^ 16 + q ^ 16 := Nat.add_le_add_left (Nat.pow_pos (by omega)) _
    _ = q ^ 16 * 2 := by ring
    _ ≤ q ^ 16 * q := Nat.mul_le_mul_left _ hq2
    _ = _ := (pow_succ q 16).symm
  have hlog : Real.log ((N : ℝ) + 2) ≤ 17 * Real.log (q : ℝ) := by
    have hpow' : (N : ℝ) + 2 ≤ (q : ℝ) ^ 17 := by exact_mod_cast hpow
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hpow'
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM0
  have hcmp : Real.log ((N : ℝ) + 2) / (17 * (M : ℝ)) ≤ Real.log (q : ℝ) / M := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hM'.le
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 17)).mpr (by rwa [mul_comm])
  have hnonneg : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  exact (pow_le_pow_left₀ (div_nonneg hnonneg (by positivity)) hcmp 2).trans
    (mass_lower hM0 hM2 (Nat.sqrt_le N.sqrt.sqrt))

private theorem uniformWeights {W a b : ℕ} (hW : 0 < W) (hab : a ≠ b) (r : ZMod W) : UniformWeights W a b r := by
  let M := 2 * W * Nat.dist a b
  have hM0 : 0 < M := by dsimp [M]; exact Nat.mul_pos (Nat.mul_pos (by decide) hW) (Nat.dist_pos_of_ne hab)
  have hM2 : 2 ∣ M := (Nat.dvd_mul_right 2 W).trans (Nat.dvd_mul_right _ _)
  have hWM : W ∣ M := (Nat.dvd_mul_left W 2).trans (Nat.dvd_mul_right _ _)
  have habM : Nat.dist a b ∣ M := Nat.dvd_mul_left _ _
  have hC : 0 < 17 * (M : ℝ) := by positivity
  refine ⟨(17 * (M : ℝ)) ^ 2, sq_pos_of_pos hC, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((M * max M 2) ^ 8)] with N hN
  let z := N.sqrt.sqrt
  let s := sieve M z hM2
  have hN1 : 1 ≤ N := (Nat.pow_pos (Nat.mul_pos hM0 (lt_of_lt_of_le (by decide) (le_max_right M 2)))).trans_le hN
  have hz : 1 ≤ z := by simpa only [z, Nat.le_sqrt', one_pow] using hN1
  refine ⟨optimalWeight s z, optimalWeight_one hz, abs_optimalWeight_le hz, ?_⟩
  change Real.log ((N : ℝ) + 2) ^ 2 *
    (∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, optimalWeight s z d * optimalWeight s z e * kernel W a b (d.lcm e) r) ≤ _
  have hK (d : ℕ) (hd : d ∣ s.prodPrimes) : kernel W a b d r = s.nu d :=
    kernel_eq_density hW.ne' hWM habM hd r
  rw [mainSum_as_Icc _ (fun _ => optimalWeight_off) _ hK, mainSum_optimalWeight hz]
  rw [mul_one_div, div_le_iff₀ (sieveMass_pos hz)]
  have hL := mass_log_bound hM0 hM2 hN
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hC)] at hL
  exact hL.trans_eq (mul_comm _ _)

end SelbergWeights

theorem h1_proof :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  SelbergWeights.exactFromUniformWeights SelbergWeights.uniformWeights
end Hyp1

namespace Hyp2

/-!
The periodic-residue remainder for the Selberg prime-pair sieve.

For the classical residue-class remainder argument, see Zeév Rudnick,
Selberg sieve, twin primes (2015), §1.
The divisor-pair argument below allows nonsquarefree moduli.
-/

open Filter Finset

namespace SelbergRemainders

/-- Shift the interval by one to use the library count on a half-open range. -/
private theorem count_ioc_mod_bounds {m : ℕ} (hm : 0 < m) (N r : ℕ) :
    let C := ((Ioc 0 N).filter (fun n : ℕ => n ≡ r [MOD m])).card
    N / m ≤ C ∧ C ≤ N / m + 1 := by
  let v := r + m - 1
  have hv : v + 1 ≡ r [MOD m] := by
    dsimp only [v]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r + m)]
    simp [Nat.ModEq]
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have hset :
      ((range N).filter (fun n => n ≡ v [MOD m])).map e =
        (Ioc 0 N).filter (fun n : ℕ => n ≡ r [MOD m]) := by
    ext n
    simp only [Finset.mem_map, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨x, ⟨hx, hxm⟩, rfl⟩
      change (0 < x + 1 ∧ x + 1 ≤ N) ∧ x + 1 ≡ r [MOD m]
      exact ⟨⟨by omega, by omega⟩, (hxm.add_right 1).trans hv⟩
    · rintro ⟨⟨hp, hN⟩, hnr⟩
      refine ⟨n - 1, ⟨by omega, ?_⟩, by change n - 1 + 1 = n; omega⟩
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel hp]
      exact hnr.trans hv.symm
  dsimp only
  rw [← hset, card_map, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hm]
  split_ifs <;> omega

private theorem periodic_error_le {m : ℕ} (hm : 0 < m) (N : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P (n % m) ↔ P n) :
    |(((Ioc 0 N).filter P).card : ℝ) -
      (N : ℝ) / (m : ℝ) * (((range m).filter P).card : ℝ)| ≤
      (((range m).filter P).card : ℝ) := by
  let T := (range m).filter P
  let A := ((Ioc 0 N).filter P).card
  have hsum : A = ∑ r ∈ T, ((Ioc 0 N).filter (fun n => n % m = r)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    apply congrArg Finset.card
    ext n
    simp [T, Nat.mod_lt _ hm, hP]
  have hres r (hr : r ∈ T) :
      (N / m ≤ ((Ioc 0 N).filter (fun n => n % m = r)).card) ∧
        ((Ioc 0 N).filter (fun n => n % m = r)).card ≤ N / m + 1 := by
    have hrm : r < m := mem_range.mp (mem_filter.mp hr).1
    have hfilter : (Ioc 0 N).filter (fun n => n % m = r) =
        (Ioc 0 N).filter (fun n : ℕ => n ≡ r [MOD m]) := by
      ext n
      simp [Nat.ModEq, Nat.mod_eq_of_lt hrm]
    rw [hfilter]
    exact count_ioc_mod_bounds hm N r
  have hlo : T.card * (N / m) ≤ A := by
    rw [hsum]
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_le_sum (s := T) (f := fun _ => N / m) (fun r hr => (hres r hr).1))
  have hhi : A ≤ T.card * (N / m + 1) := by
    rw [hsum]
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_le_sum (s := T) (g := fun _ => N / m + 1) (fun r hr => (hres r hr).2))
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hqL : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
  have hqU : (N : ℝ) / m ≤ ((N / m : ℕ) : ℝ) + 1 := by
    apply le_of_lt
    rw [div_lt_iff₀ hmR]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (N / m))
  change |(A : ℝ) - (N : ℝ) / m * (T.card : ℝ)| ≤ (T.card : ℝ)
  have hloR : (T.card : ℝ) * ((N / m : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hlo
  have hhiR : (A : ℝ) ≤ (T.card : ℝ) * (((N / m : ℕ) : ℝ) + 1) := by exact_mod_cast hhi
  have hT : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hL := mul_le_mul_of_nonneg_left hqL hT
  have hU := mul_le_mul_of_nonneg_left hqU hT
  exact abs_le.mpr ⟨by nlinarith only [hU, hloR], by nlinarith only [hL, hhiR]⟩

private theorem divisors_card_le (d : ℕ) (hd : 0 < d) : d.divisors.card ≤ 2 * d.sqrt := by
  let small := Icc 1 d.sqrt
  have hsub : d.divisors ⊆ small ∪ small.image (d / ·) := by
    intro u hu
    obtain ⟨hud, _⟩ := Nat.mem_divisors.mp hu
    have hup := Nat.pos_of_dvd_of_pos hud hd
    by_cases hus : u ≤ d.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hup, hus⟩)
    · have hprod : d = u * (d / u) := (Nat.mul_div_cancel_left' hud).symm
      have hvp : 0 < d / u := Nat.div_pos (Nat.le_of_dvd hd hud) hup
      have hvs : d / u ≤ d.sqrt := by
        by_contra! hv
        have hm : (d.sqrt + 1) * (d.sqrt + 1) ≤ u * (d / u) :=
          Nat.mul_le_mul (by omega) (by omega)
        exact (not_le_of_gt (Nat.lt_succ_sqrt d)) (hm.trans (le_of_eq hprod.symm))
      have hdiv : d / (d / u) = u := by
        conv_lhs => congr; rw [hprod]
        exact Nat.mul_div_cancel u hvp
      exact mem_union_right _ (mem_image.mpr ⟨d / u, mem_Icc.mpr ⟨hvp, hvs⟩, hdiv⟩)
  calc
    d.divisors.card ≤ (small ∪ small.image (d / ·)).card := card_le_card hsub
    _ ≤ small.card + (small.image (d / ·)).card := card_union_le _ _
    _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
    _ = 2 * d.sqrt := by simp [small, Nat.card_Icc, two_mul]

/-- A compatible pair of residues has one class modulo the least common multiple. -/
private theorem fibre_card_le (W u v a b : ℕ) (hu : 0 < u) (hv : 0 < v) (hab : a ≠ b) :
    ((range (W * (u * v))).filter (fun x => u ∣ x + a ∧ v ∣ x + b)).card ≤
      W * a.dist b := by
  let T := (range (W * (u * v))).filter (fun x => u ∣ x + a ∧ v ∣ x + b)
  let l := u.lcm v
  let g := u.gcd v
  have hl : 0 < l := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hu.ne' hv.ne')
  have hperiod : W * (u * v) = (W * g) * l := by
    rw [Nat.mul_assoc, Nat.gcd_mul_lcm]
  change T.card ≤ _
  by_cases hT : T.Nonempty
  · obtain ⟨x, hx⟩ := hT
    obtain ⟨_, hxa, hxb⟩ := mem_filter.mp hx
    have hga : g ∣ x + a := (Nat.gcd_dvd_left u v).trans hxa
    have hgb : g ∣ x + b := (Nat.gcd_dvd_right u v).trans hxb
    have hdist_dvd : g ∣ a.dist b := by
      rcases le_total a b with hab | hba
      · rw [Nat.dist_eq_sub_of_le hab]
        simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hgb hga
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
        simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hga hgb
    have hcard : T.card ≤ W * g := by
      rw [← card_range (W * g)]
      refine card_le_card_of_injOn (fun y => y / l) ?_ ?_
      · intro y hy
        have hyl := mem_range.mp (mem_filter.mp hy).1
        rw [hperiod] at hyl
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr hyl)
      · intro y hy z hz hc
        obtain ⟨_, hya, hyb⟩ := mem_filter.mp hy
        obtain ⟨_, hza, hzb⟩ := mem_filter.mp hz
        have hm₁ : y ≡ z [MOD u] := Nat.ModEq.add_right_cancel' a
          (hya.modEq_zero_nat.trans hza.zero_modEq_nat)
        have hm₂ : y ≡ z [MOD v] := Nat.ModEq.add_right_cancel' b
          (hyb.modEq_zero_nat.trans hzb.zero_modEq_nat)
        have hmod : y % l = z % l := Nat.mod_lcm hm₁ hm₂
        change y / l = z / l at hc
        exact (Nat.mod_add_div y l).symm.trans (by rw [hmod, hc, Nat.mod_add_div])
    have hdist := Nat.dist_pos_of_ne hab
    exact hcard.trans (Nat.mul_le_mul_left W (Nat.le_of_dvd hdist hdist_dvd))
  · simp [not_nonempty_iff_eq_empty.mp hT]

private noncomputable def remainder (W d N a b : ℕ) (r : ZMod W) : ℝ :=
  (((Ioc 0 N).filter (fun x : ℕ => (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))).card : ℝ) -
    ((N : ℝ) / ((W : ℝ) * (d : ℝ))) *
      (((range (W * d)).filter (fun x : ℕ =>
        (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))).card : ℝ)

private def uniformRemainder (W a b : ℕ) (r : ZMod W) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (W : ℝ) / (N : ℝ) * Real.log ((N : ℝ) + 2) ^ 2 *
      ∑ d₁ ∈ Icc 1 (Nat.sqrt (Nat.sqrt N)),
        ∑ d₂ ∈ Icc 1 (Nat.sqrt (Nat.sqrt N)), |remainder W (d₁.lcm d₂) N a b r| ≤ C
private theorem roots_card_le {W d a b : ℕ} (hd : 0 < d) (hab : a ≠ b) (r : ZMod W) :
    ((range (W * d)).filter (fun x : ℕ =>
      (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))).card ≤ 2 * W * a.dist b * d.sqrt := by
  let T := (range (W * d)).filter (fun x : ℕ => (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b))
  let part := fun u => (range (W * d)).filter (fun x => u ∣ x + a ∧ d / u ∣ x + b)
  have hsub : T ⊆ d.divisors.biUnion part := by
    intro x hx
    obtain ⟨hx, _, hroot⟩ := mem_filter.mp hx
    obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hroot
    have hud : u ∣ d := huv ▸ Nat.dvd_mul_right u v
    have hdiv : d / u = v := by
      rw [← huv, Nat.mul_div_cancel_left v (Nat.pos_of_dvd_of_pos hud hd)]
    refine mem_biUnion.mpr ⟨u, Nat.mem_divisors.mpr ⟨hud, hd.ne'⟩, mem_filter.mpr ⟨hx, hu, ?_⟩⟩
    rw [hdiv]
    exact hv
  calc
    T.card ≤ (d.divisors.biUnion part).card := card_le_card hsub
    _ ≤ ∑ u ∈ d.divisors, (part u).card := card_biUnion_le
    _ ≤ ∑ _ ∈ d.divisors, W * a.dist b := by
      apply sum_le_sum
      intro u hu
      obtain ⟨hud, _⟩ := Nat.mem_divisors.mp hu
      have hu0 := Nat.pos_of_dvd_of_pos hud hd
      have hv0 := Nat.div_pos (Nat.le_of_dvd hd hud) hu0
      simpa only [part, Nat.mul_div_cancel_left' hud] using
        fibre_card_le W u (d / u) a b hu0 hv0 hab
    _ = d.divisors.card * (W * a.dist b) := sum_const_nat (fun _ _ => rfl)
    _ ≤ (2 * d.sqrt) * (W * a.dist b) :=
      Nat.mul_le_mul_right _ (divisors_card_le d hd)
    _ = 2 * W * a.dist b * d.sqrt := by ring

private theorem remainder_le {W d a b : ℕ} (hW : 0 < W) (hd : 0 < d) (hab : a ≠ b)
    (N : ℕ) (r : ZMod W) :
    |remainder W d N a b r| ≤ 2 * (W : ℝ) * (a.dist b : ℝ) * (d.sqrt : ℝ) := by
  let P : ℕ → Prop := fun x => (x : ZMod W) = r ∧ d ∣ (x + a) * (x + b)
  have hP (x : ℕ) : P (x % (W * d)) ↔ P x := by
    have hmod := Nat.mod_modEq x (W * d)
    have hw := hmod.of_dvd (Nat.dvd_mul_right W d)
    have hd' := hmod.of_dvd (Nat.dvd_mul_left d W)
    have hw' := (ZMod.natCast_eq_natCast_iff _ _ W).mpr hw
    have hp := (hd'.add_right a).mul (hd'.add_right b)
    exact and_congr (by rw [hw']) (hp.dvd_iff dvd_rfl)
  have herr := periodic_error_le (Nat.mul_pos hW hd) N P hP
  have hbound := roots_card_le hd hab r
  have hboundR : (((range (W * d)).filter P).card : ℝ) ≤
      2 * (W : ℝ) * (a.dist b : ℝ) * (d.sqrt : ℝ) := by
    exact_mod_cast hbound
  simpa only [remainder, P, Nat.cast_mul] using herr.trans hboundR

private theorem log_scale_le (N z : ℕ) (hN : 1 ≤ N) (hz : z ^ 4 ≤ N) :
    (Real.log ((N : ℝ) + 2)) ^ 2 * (z : ℝ) ^ 3 ≤ 192 * (N : ℝ) := by
  let x : ℝ := (N : ℝ) + 2
  let t := x ^ (1 / 8 : ℝ)
  have hx : 0 ≤ x := by positivity
  have ht : 0 ≤ t := Real.rpow_nonneg hx _
  have ht8 : t ^ 8 = x := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hz4 : (z : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hz
  have hzt : (z : ℝ) ≤ t ^ 2 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (sq_nonneg t) ?_
    rw [show (t ^ 2) ^ 4 = t ^ 8 by ring, ht8]
    exact hz4.trans (by dsimp only [x]; linarith)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlog : Real.log x ≤ 8 * t := by
    have h := Real.log_le_rpow_div hx (show (0 : ℝ) < 1 / 8 by norm_num)
    convert h using 1
    dsimp only [t]
    ring
  have hNcast : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  change (Real.log x) ^ 2 * (z : ℝ) ^ 3 ≤ _
  calc
    _ ≤ (8 * t) ^ 2 * (t ^ 2) ^ 3 := by gcongr
    _ = 64 * x := by rw [← ht8]; ring
    _ ≤ 192 * (N : ℝ) := by dsimp only [x]; linarith

private theorem uniform_remainder_bound {W a b : ℕ} (hW : 0 < W) (hab : a ≠ b) (r : ZMod W) :
    uniformRemainder W a b r := by
  let K : ℝ := 2 * (W : ℝ) * (a.dist b : ℝ)
  have hWP : (0 : ℝ) < W := by exact_mod_cast hW
  have hdP : (0 : ℝ) < (a.dist b : ℝ) := by exact_mod_cast Nat.dist_pos_of_ne hab
  have hKP : 0 < K := by dsimp only [K]; positivity
  refine ⟨192 * (W : ℝ) * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  let z := Nat.sqrt (Nat.sqrt N)
  have hz4 : z ^ 4 ≤ N := by
    calc
      z ^ 4 = (z * z) * (z * z) := by ring
      _ ≤ N.sqrt * N.sqrt :=
        Nat.mul_le_mul (Nat.sqrt_le N.sqrt) (Nat.sqrt_le N.sqrt)
      _ ≤ N := Nat.sqrt_le N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpoint (d₁ d₂ : ℕ) (h₁ : d₁ ∈ Icc 1 z) (h₂ : d₂ ∈ Icc 1 z) :
      |remainder W (d₁.lcm d₂) N a b r| ≤ K * (z : ℝ) := by
    have h₁' := mem_Icc.mp h₁
    have h₂' := mem_Icc.mp h₂
    have h₁p : 0 < d₁ := h₁'.1
    have h₂p : 0 < d₂ := h₂'.1
    have hl := Nat.pos_of_ne_zero (Nat.lcm_ne_zero h₁p.ne' h₂p.ne')
    have hdz : d₁.lcm d₂ ≤ z * z :=
      (Nat.le_of_dvd (Nat.mul_pos h₁p h₂p) (Nat.lcm_dvd_mul d₁ d₂)).trans
        (Nat.mul_le_mul h₁'.2 h₂'.2)
    have hsq : (d₁.lcm d₂).sqrt ≤ z := by
      simpa only [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hdz
    exact (remainder_le hW hl hab N r).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hsq) hKP.le)
  have hsum :
      ∑ d₁ ∈ Icc 1 z, ∑ d₂ ∈ Icc 1 z, |remainder W (d₁.lcm d₂) N a b r| ≤ K * (z : ℝ) ^ 3 := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 z, ∑ _ ∈ Icc 1 z, (K * (z : ℝ)) :=
        sum_le_sum fun d₁ h₁ => sum_le_sum fun d₂ h₂ => hpoint d₁ d₂ h₁ h₂
      _ = K * (z : ℝ) ^ 3 := by
        simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring
  calc
    _ ≤ (W : ℝ) / N * Real.log ((N : ℝ) + 2) ^ 2 * (K * (z : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((W : ℝ) / N * K) * (Real.log ((N : ℝ) + 2) ^ 2 * (z : ℝ) ^ 3) := by ring
    _ ≤ ((W : ℝ) / N * K) * (192 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (log_scale_le N z hN hz4) (by positivity)
    _ = 192 * (W : ℝ) * K := by field_simp

end SelbergRemainders

theorem h2_proof :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k m _ _ hinj _ i₁ i₂ hne
  apply Filter.Eventually.of_forall
  intro s W r _
  exact SelbergRemainders.uniform_remainder_bound
    (OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s) (hinj.ne hne) r
end Hyp2

theorem h2_proof : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.main Hyp1.h1_proof Hyp2.h2_proof
end Wrap2

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.main Wrap1.h1_proof Wrap2.h2_proof
