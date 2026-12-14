import OMAReductions.R_Grimm_grimm_conjecture_R2

/-!
Reduction `Grimm.grimm_conjecture.R2.H2.R1` of the Hall-critical prime-factor step in Grimm's
conjecture (`R2.H2`).

Unconditionally proves:
1. `3 ≤ k` (from `3 ≤ T.card ≤ k`) and `8 ≤ n` (every block of 3 consecutive integers starting
   in `[1, 7]` contains a prime or `1`, contradicting `Composite`).
2. Every prime `p ∈ T.biUnion (fun i => (n + i.val).primeFactors)` satisfies `p < k` (since
   `p ∣ Nat.dist i.val j.val` for some `j ≠ i` in `Fin k`, and `0 < Nat.dist i.val j.val < k`).
3. Any witness `i ∈ T` with `n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val)` has
   nonzero lcm, forcing `n + i.val ≤ (T.erase i).lcm (fun j => Nat.dist i.val j.val)`.

Splits the Hall-critical frontier (`|P(T)| + 1 = |T|`) into:
- `H1`: Minimal critical subset size `T.card = 3` (hence `|P(T)| = 2`).
- `H2`: Higher critical subset size `4 ≤ T.card` (hence `4 ≤ k`).
-/

-- Reduction Grimm.grimm_conjecture.R2.H2.R1 of step Grimm.grimm_conjecture.R2.H2
-- Credit: @danwahl

namespace OMA.R_Grimm_grimm_conjecture_R2_H2_R1

private lemma composite_three_ge_eight {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (hcomp : ∀ i : Fin k, (n + i.val).Composite) : 8 ≤ n := by
  by_contra hlt
  push Not at hlt
  have hno : ∀ p : ℕ, p.Prime → n ≤ p → p < n + k → False := by
    intro p hp hlo hhi
    have hi : p - n < k := by omega
    have hc := hcomp ⟨p - n, hi⟩
    have heq : n + (p - n) = p := by omega
    rw [heq] at hc
    exact hc.2 hp
  if h : n = 1 then
    have hc := hcomp ⟨0, by omega⟩
    have hgt : 1 < n + 0 := hc.1
    omega
  else if h : n ≤ 2 then
    exact hno 2 (by norm_num) (by omega) (by omega)
  else if h : n ≤ 3 then
    exact hno 3 (by norm_num) (by omega) (by omega)
  else if h : n ≤ 5 then
    exact hno 5 (by norm_num) (by omega) (by omega)
  else
    exact hno 7 (by norm_num) (by omega) (by omega)

private lemma prime_lt_k_of_dist_dvd {n k : ℕ} {T : Finset (Fin k)}
    (hdist : ∀ i ∈ T, ∀ p ∈ (n + i.val).primeFactors,
      ∃ j ∈ T.erase i, p ∣ Nat.dist i.val j.val) :
    ∀ p ∈ T.biUnion (fun i => (n + i.val).primeFactors), p < k := by
  intro p hp
  obtain ⟨i, hiT, hpi⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨j, hj, hdvd⟩ := hdist i hiT p hpi
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hdist_pos : 0 < Nat.dist i.val j.val := by
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
    rw [Nat.dist]
    omega
  have hle : p ≤ Nat.dist i.val j.val := Nat.le_of_dvd hdist_pos hdvd
  have hlt : Nat.dist i.val j.val < k := by
    have hi' := i.isLt
    have hj' := j.isLt
    rw [Nat.dist]
    omega
  omega

private lemma le_lcm_of_dvd_erase {n k : ℕ} {T : Finset (Fin k)} {i : Fin k}
    (hdvd : n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val)) :
    n + i.val ≤ (T.erase i).lcm (fun j => Nat.dist i.val j.val) := by
  have hlcm_ne : (T.erase i).lcm (fun j => Nat.dist i.val j.val) ≠ 0 := by
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨j, hj, hdj⟩ := h0
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
    rw [Nat.dist] at hdj
    omega
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hlcm_ne) hdvd

/-- Minimal Hall-critical subset size `T.card = 3` (with `|P(T)| = 2`, `8 ≤ n`, `3 ≤ k`,
all primes `< k`, and `n + i ≤ lcm`). -/
def H1 : Prop :=
  ∀ (n k : ℕ) (T : Finset (Fin k)), 8 ≤ n → 3 ≤ k →
    (∀ i : Fin k, (n + i.val).Composite) → T.card = 3 →
    (∀ p ∈ T.biUnion (fun i => (n + i.val).primeFactors), p < k) →
    (∀ i ∈ T, ∀ p ∈ (n + i.val).primeFactors,
      ∃ j ∈ T.erase i, p ∣ Nat.dist i.val j.val) →
    (∃ i ∈ T, n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val) ∧
      n + i.val ≤ (T.erase i).lcm (fun j => Nat.dist i.val j.val)) →
    (T.biUnion (fun i => (n + i.val).primeFactors)).card ≠ 2

/-- Higher Hall-critical subset size `4 ≤ T.card` (with `8 ≤ n`, `4 ≤ k`, all primes `< k`,
and `n + i ≤ lcm`). -/
def H2 : Prop :=
  ∀ (n k : ℕ) (T : Finset (Fin k)), 8 ≤ n → 4 ≤ k →
    (∀ i : Fin k, (n + i.val).Composite) → 4 ≤ T.card →
    (∀ p ∈ T.biUnion (fun i => (n + i.val).primeFactors), p < k) →
    (∀ i ∈ T, ∀ p ∈ (n + i.val).primeFactors,
      ∃ j ∈ T.erase i, p ∣ Nat.dist i.val j.val) →
    (∃ i ∈ T, n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val) ∧
      n + i.val ≤ (T.erase i).lcm (fun j => Nat.dist i.val j.val)) →
    (T.biUnion (fun i => (n + i.val).primeFactors)).card + 1 ≠ T.card

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R2.H2 := by
  intro h1 h2 n k T hn _hk hcomp hT3 hdist hlcm
  have hTk : T.card ≤ k := by
    calc T.card ≤ Fintype.card (Fin k) := Finset.card_le_univ T
      _ = k := Fintype.card_fin k
  have hk3 : 3 ≤ k := le_trans hT3 hTk
  have hn8 : 8 ≤ n := composite_three_ge_eight hn hk3 hcomp
  have hplt : ∀ p ∈ T.biUnion (fun i => (n + i.val).primeFactors), p < k :=
    prime_lt_k_of_dist_dvd hdist
  have hlcm' : ∃ i ∈ T, n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val) ∧
      n + i.val ≤ (T.erase i).lcm (fun j => Nat.dist i.val j.val) := by
    obtain ⟨i, hi, hd⟩ := hlcm
    exact ⟨i, hi, hd, le_lcm_of_dvd_erase hd⟩
  by_cases h3 : T.card = 3
  · have hne2 := h1 n k T hn8 hk3 hcomp h3 hplt hdist hlcm'
    omega
  · exact h2 n k T hn8 (by omega) hcomp (by omega) hplt hdist hlcm'

end OMA.R_Grimm_grimm_conjecture_R2_H2_R1
