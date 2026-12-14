import OMAReductions.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/245431
namespace OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a269304 Function

/-- The gap-twelve case with the cofactor dropping by exactly twelve. -/
def H1 : Prop := ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → ¬ (n/p).Prime →
    (∃ t : ℕ, 0 < t ∧ p = 132*t+97 ∧ q = 132*t+109 ∧ n/p = 144*t+119 ∧
      ¬ (144*t+107).Prime) →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

/-- All other gap-twelve cases have cofactor at least twice the largest prime. -/
def H2 : Prop := ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → ¬ (n/p).Prime →
    q = p+12 → 2*p+27 ≤ n/p →
    (∃ s : ℕ, 2 ≤ s ∧ 11*(n/p) = 12*q*s+1) →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro close far n
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  let k := n/p
  change n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → ¬ k.Prime →
    q = p+12 → p+22 ≤ k → (∃ s : ℕ, 0 < s ∧ 11*k = 12*q*s+1) →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1
  intro hn hp hq hcomp hgap _ ⟨s, hs, he⟩
  by_cases h : s = 1
  · have hk : 11*k = 12*q+1 := by simpa only [h, Nat.mul_one] using he
    have hq11 : q % 11 = 10 := by omega
    have h12 : (q % 132) % 12 = q % 12 := Nat.mod_mod_of_dvd _ (by decide)
    have h11 : (q % 132) % 11 = q % 11 := Nat.mod_mod_of_dvd _ (by decide)
    have hb : q % 132 < 132 := Nat.mod_lt _ (by decide)
    have hres : q % 132 = 109 := by omega
    let t := q / 132
    have ht := Nat.mod_add_div q 132
    change q % 132 + 132*t = q at ht
    have hqform : q = 132*t+109 := by omega
    have hpform : p = 132*t+97 := by omega
    have hkform : k = 144*t+119 := by omega
    have hnpos : 1 < n := by omega
    have hpd : p ∣ n := by
      obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup n.primeFactors
        (Nat.nonempty_primeFactors.mpr hnpos) id
      change n.primeFactors.sup id = u at heq
      have uP := Nat.prime_of_mem_primeFactors hu
      exact (by simpa only [p, heq, max_eq_right uP.one_le] using Nat.dvd_of_mem_primeFactors hu)
    have hnk : p*k = n := by
      simpa only [k, Nat.mul_comm] using Nat.div_mul_cancel hpd
    by_cases hz : t = 0
    · have hsmall : n = 11543 := by
        rw [← hnk, hpform, hkform, hz] <;> decide +kernel
      refine ⟨2, ?_⟩
      rw [hsmall]
      decide +kernel
    · have htpos : 0 < t := by omega
      have hstep : step n = n+k+1 := rfl
      have hnext : step n = q*(144*t+107) := by
        rw [hstep, ← hnk, hpform, hkform, hqform]
        ring
      have hr : ¬ (144*t+107).Prime := by
        intro hrP
        have hrd : 144*t+107 ∣ step n := ⟨q, by simpa only [Nat.mul_comm] using hnext⟩
        have hsn : step n ≠ 0 := by rw [hstep]; omega
        have hrmem : 144*t+107 ∈ (step n).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrP, hrd, hsn⟩
        have hsup : 144*t+107 ≤ (step n).primeFactors.sup id :=
          Finset.le_sup (f := id) hrmem
        have hle : 144*t+107 ≤ q := hsup.trans (le_max_right _ _)
        omega
      exact close n hn hp hq hcomp ⟨t, htpos, hpform, hqform, hkform, hr⟩
  · have hs2 : 2 ≤ s := by omega
    have hb := Nat.mul_le_mul_left (12*q) hs2
    have hk : 2*p+27 ≤ k := by omega
    exact far n hn hp hq hcomp hgap hk ⟨s, hs2, he⟩

end OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H2_R1_H1_R1
