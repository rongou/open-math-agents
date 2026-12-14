import OMAReductions.R_Grimm_grimm_conjecture_weak_R1

/-!
Reduction `Grimm.grimm_conjecture_weak.R1.H1.R2` of the smooth-number counting step in the weak
Grimm conjecture (`R1.H1`).

Unconditionally proves:
1. Prime-ladder lower bound `114 ≤ n`: any block of `k ≥ 8` consecutive composites with `k < n`
   cannot start in `[9, 113]` (checked via explicit prime witnesses with gaps `≤ 8`).
2. `4 ≤ Nat.primeCounting k` for `8 ≤ k`.
3. In the short-block regime `k ≤ Nat.log 2 n`, `8 ≤ k` forces `256 ≤ n`.

Splits into:
- `H1`: Short-block / Baker-Mahler regime (`k ≤ Nat.log 2 n`, forcing `256 ≤ n` and `2^k ≤ n`).
- `H2`: Medium-block / Ramachandra-Shorey-Tijdeman regime (`Nat.log 2 n < k` and
  `k^2 ≤ (Nat.log 2 n)^5`, with `114 ≤ n`).
-/

-- Reduction Grimm.grimm_conjecture_weak.R1.H1.R2 of step Grimm.grimm_conjecture_weak.R1.H1
-- Credit: @danwahl

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2

private lemma composite_block_no_prime {n k p : ℕ}
    (hcomp : ∀ i : Fin k, (n + i).Composite)
    (hp : p.Prime) (hlo : n ≤ p) (hhi : p < n + k) : False := by
  have hi : p - n < k := by omega
  have hc := hcomp ⟨p - n, hi⟩
  have heq : n + (p - n) = p := by omega
  rw [heq] at hc
  exact hc.2 hp

private lemma composite_block_ge_114 {n k : ℕ} (hk : 8 ≤ k) (hkn : k < n)
    (hcomp : ∀ i : Fin k, (n + i).Composite) : 114 ≤ n := by
  by_contra hlt
  push Not at hlt
  if h : n ≤ 11 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 11) h (by omega)
  else if h : n ≤ 17 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 17) h (by omega)
  else if h : n ≤ 23 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 23) h (by omega)
  else if h : n ≤ 31 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 31) h (by omega)
  else if h : n ≤ 37 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 37) h (by omega)
  else if h : n ≤ 43 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 43) h (by omega)
  else if h : n ≤ 47 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 47) h (by omega)
  else if h : n ≤ 53 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 53) h (by omega)
  else if h : n ≤ 61 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 61) h (by omega)
  else if h : n ≤ 67 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 67) h (by omega)
  else if h : n ≤ 73 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 73) h (by omega)
  else if h : n ≤ 79 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 79) h (by omega)
  else if h : n ≤ 83 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 83) h (by omega)
  else if h : n ≤ 89 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 89) h (by omega)
  else if h : n ≤ 97 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 97) h (by omega)
  else if h : n ≤ 103 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 103) h (by omega)
  else if h : n ≤ 109 then
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 109) h (by omega)
  else
    exact composite_block_no_prime hcomp (by norm_num : Nat.Prime 113) (by omega) (by omega)

private lemma primeCounting_ge_four {k : ℕ} (hk : 8 ≤ k) : 4 ≤ Nat.primeCounting k := by
  have h8 : Nat.primeCounting 8 = 4 := by decide
  calc 4 = Nat.primeCounting 8 := h8.symm
    _ ≤ Nat.primeCounting k := Nat.monotone_primeCounting hk

/-- Short-block regime: `8 ≤ k ≤ Nat.log 2 n` (forcing `256 ≤ n` and `2^k ≤ n`). -/
def H1 : Prop :=
  ∀ n k : ℕ, 8 ≤ k → k ≤ Nat.log 2 n → 256 ≤ n → 4 ≤ Nat.primeCounting k →
    n ≤ (Finset.Ico 1 k).lcm id →
    (∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id) →
    (∀ i : Fin k, (n + i).Composite) →
    (Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1))).card ≤
      Nat.primeCounting k

/-- Medium-block regime: `Nat.log 2 n < k` and `k^2 ≤ (Nat.log 2 n)^5` with `114 ≤ n`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 8 ≤ k → Nat.log 2 n < k → k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
    114 ≤ n → k < n → 4 ≤ Nat.primeCounting k →
    n ≤ (Finset.Ico 1 k).lcm id →
    (∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id) →
    (∀ i : Fin k, (n + i).Composite) →
    (Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1))).card ≤
      Nat.primeCounting k

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1.H1 := by
  intro h1 h2 n k hk hkn hlcm hdvd hlog hcomp
  have hn114 : 114 ≤ n := composite_block_ge_114 hk hkn hcomp
  have hpc : 4 ≤ Nat.primeCounting k := primeCounting_ge_four hk
  by_cases hshort : k ≤ Nat.log 2 n
  · have hn256 : 256 ≤ n := by
      have h8 : 8 ≤ Nat.log 2 n := le_trans hk hshort
      have hpow : 2 ^ 8 ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) h8
      have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      omega
    exact h1 n k hk hshort hn256 hpc hlcm hdvd hcomp
  · exact h2 n k hk (by omega) hlog hn114 hkn hpc hlcm hdvd hcomp

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2
