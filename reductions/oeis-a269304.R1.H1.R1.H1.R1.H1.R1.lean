import OMAReductions.R_oeis_a269304_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-! Separate the first possible upward gap for the prime-cofactor branch
of A269304. A gap of twelve is impossible; at gap twenty-four the
cofactor lies in one residue class modulo 144. -/

namespace OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H1_R1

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

private theorem nextParams {n p q k r : ℕ}
    (hn : n % 12 = 11) (hp : p % 12 = 1) (hq : q % 12 = 1)
    (hl : p < q) (hkp : k ≤ p) (hnk : p*k = n)
    (hnext : q*r = n+k+1) :
    p+36 ≤ q ∨ (q = p+24 ∧ 23*k = 12*q+1 ∧ k % 144 = 107) := by
  have hk : k % 12 = 11 := factor_rem hp (by simpa only [hnk] using hn)
  have qr : (q*r) % 12 = 11 := by rw [hnext]; omega
  have hr : r % 12 = 11 := factor_rem hq qr
  have hgap : p+12 ≤ q := by omega
  have hk0 : 0 < k := by omega
  have ht : q*r = (p+1)*k+1 := by
    rw [hnext, ← hnk, Nat.add_mul, Nat.one_mul]
  have hsmall : r < k := by
    by_contra! h
    have le₁ := Nat.mul_le_mul_left q h
    have le₂ := Nat.mul_le_mul_right k hgap
    have lt₁ : (p+1)*k+1 < (p+12)*k := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    exact (not_lt_of_ge (le₂.trans (le₁.trans_eq ht))) lt₁
  have hdrop : r+12 ≤ k := by omega
  have h24 : p+24 ≤ q := by
    by_contra! hh
    have he : q = p+12 := by omega
    have hineq := Nat.mul_le_mul_left q hdrop
    rw [Nat.mul_add, ht, he] at hineq
    simp only [Nat.add_mul, Nat.one_mul] at hineq
    have hk11 := Nat.mul_le_mul_left 11 hkp
    omega
  by_cases hg : p+36 ≤ q
  · exact Or.inl hg
  · right
    have he : q = p+24 := by omega
    have hd : r+12 = k := by
      by_contra hd
      have hz : r+24 ≤ k := by omega
      have hv := Nat.mul_le_mul_left q hz
      rw [Nat.mul_add, ht, he] at hv
      simp only [Nat.add_mul, Nat.one_mul] at hv
      have hk23 := Nat.mul_le_mul_left 23 hkp
      omega
    have eq : 23*k = 12*q+1 := by
      have aux : q*(r+12) = q*k := congrArg (fun z : ℕ => q*z) hd
      rw [Nat.mul_add, ht] at aux
      rw [he] at aux ⊢
      simp only [Nat.add_mul, Nat.one_mul] at aux
      omega
    have hm : k + 144 * (19*k) = 144 * (119*(q/12)+10) + 107 := by omega
    exact ⟨he, eq, by omega⟩

/-- The gap-24 progression after eliminating the gap-12 case. -/
def H1 : Prop := ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → (n/p).Prime →
    q = p+24 → 23*(n/p) = 12*q+1 → (n/p) % 144 = 107 →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

/-- The branch with all larger upward gaps. -/
def H2 : Prop := ∀ n : ℕ,
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → (n/p).Prime → p+36 ≤ q →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1_H1_R1_H1_R1.H1 := by
  intro close far n
  let p := max 1 (n.primeFactors.sup id)
  let q := max 1 ((step n).primeFactors.sup id)
  let k := n / p
  let r := step n / q
  change n % 12 = 11 → p % 12 = 1 → q % 12 = 1 → p < q → k.Prime →
    ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1
  intro hn hp hq hl hprime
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
  have hkDvd : k ∣ n := ⟨p, hnk.symm.trans (Nat.mul_comm p k)⟩
  have hkMem : k ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hprime, hkDvd, (Nat.zero_lt_one.trans hnp).ne'⟩
  have hkp : k ≤ p :=
    (Finset.le_sup hkMem : id k ≤ n.primeFactors.sup id).trans (le_max_right _ _)
  change ∃ i : ℕ, (max 1 (((step^[i]) n).primeFactors.sup id)) % 12 ≠ 1
  rcases nextParams hn hp hq hl hkp hnk hnr with h | ⟨g,e,m⟩
  · exact far n hn hp hq hprime h
  · exact close n hn hp hq hprime g e m

end OMA.R_oeis_a269304_R1_H1_R1_H1_R1_H1_R1
