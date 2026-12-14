import OMAReductions.R_oeis_a269304_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-! Characterize smallest-gap upward transitions in the composite-cofactor branch of A269304. -/

namespace OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a269304 Function

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/235182
private theorem largest_dvd {n : ℕ} (hn : 1 < n) : max 1 (n.primeFactors.sup id) ∣ n := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr hn) id
  change n.primeFactors.sup id = p at he
  have hprime := Nat.prime_of_mem_primeFactors hp
  simpa only [he, max_eq_right hprime.one_le] using Nat.dvd_of_mem_primeFactors hp

private theorem factor_rem {p k : ℕ} (hp : p % 12 = 1)
    (h : (p * k) % 12 = 11) : k % 12 = 11 := by
  rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod] at h
  exact h

private theorem gapTwelve {n p q k r : ℕ}
    (hn : n % 12 = 11) (hp : p % 12 = 1) (hq : q % 12 = 1)
    (hgap : q = p+12) (hnk : p*k = n) (hnext : q*r = n+k+1) :
    p+22 ≤ k ∧ ∃ s : ℕ, 0 < s ∧ 11*k = 12*q*s+1 := by
  have hk : k % 12 = 11 := factor_rem hp (by simpa only [hnk] using hn)
  have hqr : (q*r) % 12 = 11 := by rw [hnext]; omega
  have hr : r % 12 = 11 := factor_rem hq hqr
  have ht : q*r = (p+1)*k+1 := by
    rw [hnext, ← hnk, Nat.add_mul, Nat.one_mul]
  have hqk : q*k = p*k+12*k := by rw [hgap, Nat.add_mul]
  have hsmall : r < k := by
    by_contra! h
    have hh := Nat.mul_le_mul_left q h
    rw [hqk, ht] at hh
    simp only [Nat.add_mul, Nat.one_mul] at hh
    omega
  let s := (k-r)/12
  have hdiff : r+12*s = k := by dsimp [s]; omega
  have hs : 0 < s := by omega
  have he : q*(r+12*s) = q*k := congrArg (fun z : ℕ => q*z) hdiff
  rw [Nat.mul_add, ht, hqk, Nat.add_mul, Nat.one_mul] at he
  have hcomm : q*(12*s) = 12*q*s := by ac_rfl
  rw [hcomm] at he
  have h11 : 11*k = 12*q*s+1 := by omega
  have hsle : 12*q ≤ 12*q*s := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (12*q) hs
  exact ⟨by omega, s, hs, h11⟩

/-- At a gap of twelve the cofactor is large and in a progression
given by the next largest prime. -/
def H1 : Prop := ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → ¬ (n/p).Prime →
    q = p+12 → p+22 ≤ n/p →
    (∃ s : ℕ, 0 < s ∧ 11*(n/p) = 12*q*s+1) →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

/-- The separate composite-cofactor branch for larger upward gaps. -/
def H2 : Prop := ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → ¬ (n/p).Prime → p+24 ≤ q →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1_H1_R1_H1_R1.H2 := by
  intro close far n
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  let k := n/p
  let r := step n/q
  change n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → p < q → ¬ k.Prime →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1
  intro hn hp hq hl hcomp
  by_cases hg : p+24 ≤ q
  · exact far n hn hp hq hcomp hg
  · have hgap : q = p+12 := by omega
    have hnp : 1 < n := by omega
    have hpn : p ∣ n := largest_dvd hnp
    have hnk : p*k = n := by
      simpa only [k, Nat.mul_comm] using Nat.div_mul_cancel hpn
    have ht : step n = n+k+1 := rfl
    have hn' : 1 < step n := by
      rw [ht]
      exact hnp.trans_le ((Nat.le_add_right n k).trans (Nat.le_add_right (n+k) 1))
    have hqn : q ∣ step n := largest_dvd hn'
    have hnr : q*r = n+k+1 := by
      rw [← ht]
      simpa only [r, Nat.mul_comm] using Nat.div_mul_cancel hqn
    obtain ⟨hk, hs⟩ := gapTwelve hn hp hq hgap hnk hnr
    exact close n hn hp hq hcomp hgap hk hs

end OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1
