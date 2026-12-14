import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R1
import Mathlib

/-!
# Reduction `Erdos931.erdos_931.variants.exists_prime.R1.H2.R2`

Step `Erdos931.erdos_931.variants.exists_prime.R1.H2` says: under the prime-free window
`[n₁, n₂+k₂]` and the support bound `hsmall`, the two blocks `∏_{i≤k₁}(n₁+i)` and
`∏_{j≤k₂}(n₂+j)` cannot have the same prime support.

This file reduces that step to two smaller statements, neither of which mentions Erdos931:

* `H1` — the open statement in **absolute number-theoretic form**: there is no triple
  `x, x+1, x+2` of consecutive integers with `p+2 ≤ x` and `x+2 < q` (so `x ≥ p+2`, not merely
  `p < x`) inside a prime gap `(p,q)` all of whose prime factors are `≤ q-p-3`.
* `H2` — the **finite** part of the target itself: the step's conclusion restricted to block end
  `n₂+k₂ ≤ 10^10`.  Evidence: pRizz's sweep of all 455,052,511 complete prime gaps up to the
  prime endpoint 10,000,000,019 (board note #1183660) found 16,927 eligible triples and none
  passed the local bound, so no instance with block end `≤ 10^10` exists.  A finite statement
  with an audited certificate and the bound written into the Prop.

`main` is FULLY PROVED: it splits on `n₂+k₂ ≤ 10^10`, applying `H2` on the finite side and the
proved chain from `H1` on the other.  The chain from `H1` works for every instance, so the split
is a division of labour — it keeps the finite range a separate, auditable statement instead of
hiding it inside `H1` — not a logical necessity.

The transfer `triple_of_prime_free_block` is pRizz's (board note #1183660, `Erdos931GapCertificate`),
restated with attribution and not re-derived.  Everything else here is proved: the two Bertrand
closures, the window lemmas, and the transfer from a smooth triple to the impossibility of equal
supports.

Credit: @MBimrose.
-/

open Finset

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2

/-! ## Window lemmas: prime factors of both blocks lie below `n₁` -/

/-- Every prime factor of the second block is `< n₁`. -/
theorem primeFactors_second_lt (k₂ n₁ n₂ : ℕ) (hsep : n₁ < n₂)
    (hnp : ∀ q : ℕ, n₁ ≤ q → q ≤ n₂ + k₂ → ¬ q.Prime) :
    ∀ q ∈ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors, q < n₁ := by
  intro q hq
  obtain ⟨hqp, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨j, hj, hjd⟩ := (hqp.prime.dvd_finsetProd_iff (fun j => n₂ + j)).mp hqdvd
  obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
  by_contra hlt
  push Not at hlt
  have hqd : q ≤ n₂ + j := Nat.le_of_dvd (by omega) hjd
  exact hnp q hlt (by omega) hqp

/-- Every prime factor of the first block is `< n₁` as well. -/
theorem primeFactors_first_lt (k₁ k₂ n₁ n₂ : ℕ) (hsep : n₁ + k₁ ≤ n₂)
    (hnp : ∀ q : ℕ, n₁ ≤ q → q ≤ n₂ + k₂ → ¬ q.Prime) :
    ∀ q ∈ (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors, q < n₁ := by
  intro q hq
  obtain ⟨hqp, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨i, hi, hid⟩ := (hqp.prime.dvd_finsetProd_iff (fun i => n₁ + i)).mp hqdvd
  obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
  have hqd : q ≤ n₁ + i := Nat.le_of_dvd (by omega) hid
  by_contra hlt
  push Not at hlt
  exact hnp q hlt (by omega) hqp

/-- Both blocks have all their prime factors below `n₁`; so does the common support. -/
theorem support_lt_both (k₁ k₂ n₁ n₂ : ℕ) (hsep : n₁ + k₁ ≤ n₂)
    (hnp : ∀ q : ℕ, n₁ ≤ q → q ≤ n₂ + k₂ → ¬ q.Prime)
    (hEq : (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors) :
    ∀ q ∈ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors, q < n₁ := by
  intro q hq
  exact primeFactors_first_lt k₁ k₂ n₁ n₂ hsep hnp q (hEq ▸ hq)

/-- If the two blocks have the same prime support, every prime of that support divides an integer of
the fixed window `[d+1-k₁, d+k₂-1]`. -/
theorem support_dvd_gap_window {k₁ k₂ n d : ℕ} (hd : k₁ ≤ d)
    (hEq : (∏ i ∈ Icc 1 k₁, (n + i)).primeFactors =
      (∏ j ∈ Icc 1 k₂, (n + d + j)).primeFactors) :
    ∀ q ∈ (∏ j ∈ Icc 1 k₂, (n + d + j)).primeFactors,
      ∃ t ∈ Icc (d + 1 - k₁) (d + k₂ - 1), q ∣ t := by
  intro q hq
  obtain ⟨hqp, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨j, hj, hjd⟩ := (hqp.prime.dvd_finsetProd_iff (fun j => n + d + j)).mp hqdvd
  have hleft : q ∈ (∏ i ∈ Icc 1 k₁, (n + i)).primeFactors := hEq ▸ hq
  obtain ⟨i, hi, hid⟩ :=
    (hqp.prime.dvd_finsetProd_iff (fun i => n + i)).mp (Nat.mem_primeFactors.mp hleft).2.1
  obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
  obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
  have hsub : q ∣ (n + d + j) - (n + i) := Nat.dvd_sub hjd hid
  refine ⟨(n + d + j) - (n + i), mem_Icc.mpr ⟨by omega, by omega⟩, hsub⟩

/-- The same window lemma in the `n₁, n₂` shape. -/
theorem support_dvd_gap_window' {k₁ k₂ n₁ n₂ : ℕ} (hsep : n₁ + k₁ ≤ n₂)
    (hEq : (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors) :
    ∀ q ∈ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors,
      ∃ t ∈ Icc ((n₂ - n₁) + 1 - k₁) ((n₂ - n₁) + k₂ - 1), q ∣ t := by
  have hcast : n₁ + (n₂ - n₁) = n₂ := by omega
  have := support_dvd_gap_window (k₁ := k₁) (k₂ := k₂) (n := n₁) (d := n₂ - n₁) (by omega)
    (by rw [hcast]; exact hEq)
  rwa [hcast] at this

/-! ## Two ranges closed outright by Bertrand's postulate -/

/-- The whole range `n₁ ≤ k₁ + k₂` is closed by Bertrand's postulate. -/
theorem main_contradiction_of_le_add (k₁ k₂ n₁ n₂ : ℕ) (h3 : 3 ≤ k₂)
    (hsep : n₁ + k₁ ≤ n₂)
    (hnp : ∀ q : ℕ, n₁ ≤ q → q ≤ n₂ + k₂ → ¬ q.Prime)
    (h31 : n₁ ≤ k₁ + k₂) :
    (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠
      (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors := by
  exfalso
  rcases Nat.eq_zero_or_pos n₁ with h0 | hpos
  · exact hnp 2 (by omega) (by omega) Nat.prime_two
  · obtain ⟨p, hpp, hpgt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul n₁ hpos.ne'
    exact hnp p (by omega) (by omega) hpp

/-- The range `2 n₁ ≤ n₂ + k₂` is closed by Bertrand's postulate as well. -/
theorem main_contradiction_of_two_mul_le (k₁ k₂ n₁ n₂ : ℕ) (h3 : 3 ≤ k₂)
    (hkn : k₁ + k₂ < n₁)
    (hnp : ∀ q : ℕ, n₁ ≤ q → q ≤ n₂ + k₂ → ¬ q.Prime)
    (hwin : 2 * n₁ ≤ n₂ + k₂) :
    (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠
      (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors := by
  exfalso
  have hpos : 0 < n₁ := by omega
  obtain ⟨p, hpp, hpgt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul n₁ hpos.ne'
  exact hnp p (le_of_lt hpgt) (by omega) hpp

/-- pRizz (board note #1183660), restated with attribution: the first three left-block entries give
a smooth triple `(n₁+1, n₁+2, n₁+3)` in the enclosing prime gap, using only `hsmall`. -/
theorem triple_of_prime_free_block {k₁ k₂ n₁ n₂ p q : ℕ}
    (hk : k₂ ≤ k₁) (hk2 : 3 ≤ k₂) (hord : n₁ + k₁ ≤ n₂)
    (hleft : p < n₁) (hright : n₂ + k₂ < q)
    (hsmall : ∀ r ∈ (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors,
      r ≤ n₂ + k₂ - n₁ - 1) :
    p + 2 ≤ n₁ + 1 ∧ (n₁ + 1) + 2 < q ∧
      ∀ i < 3, ∀ r ∈ ((n₁ + 1) + i).primeFactors, r ≤ q - p - 3 := by
  refine ⟨by omega, by omega, ?_⟩
  intro i hi r hmem
  have hdiv := Nat.dvd_of_mem_primeFactors hmem
  have hterm : i + 1 ∈ Icc 1 k₁ := mem_Icc.mpr ⟨by omega, by omega⟩
  have hprod : (∏ j ∈ Icc 1 k₁, (n₁ + j)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ hj => by have := (mem_Icc.mp hj).1; omega)
  have hdv : r ∣ ∏ j ∈ Icc 1 k₁, (n₁ + j) := by
    have hd' : r ∣ n₁ + (i + 1) := by
      simpa [Nat.add_assoc, Nat.add_comm i 1] using hdiv
    exact hd'.trans (dvd_prod_of_mem (fun j => n₁ + j) hterm)
  have h := hsmall r (Nat.mem_primeFactors.mpr
    ⟨(Nat.mem_primeFactors.mp hmem).1, hdv, hprod⟩)
  omega

/-! ## The two reduced statements -/

/-- **`H1`: the open core in ABSOLUTE number-theoretic form.**  No Erdos931 vocabulary: there is no
triple `x, x+1, x+2` of consecutive integers with `p+2 ≤ x` and `x+2 < q` (so `x ≥ p+2`, not merely
`p < x`) inside a prime gap `(p,q)` all of whose prime factors are `≤ q-p-3`.  (`SmoothTriple p q x`
is written out inline.) -/
def H1 : Prop :=
  ∀ p q x : ℕ, p.Prime → q.Prime →
    (∀ r, p < r → r < q → ¬ r.Prime) →
    ¬ (p + 2 ≤ x ∧ x + 2 < q ∧ ∀ i < 3, ∀ r ∈ (x + i).primeFactors, r ≤ q - p - 3)

/-- **`H2`: the FINITE part of the target itself** — the step's own conclusion restricted to block
end `n₂+k₂ ≤ 10^10`.  Evidence: pRizz's sweep of all 455,052,511 complete prime gaps up to the
prime endpoint 10,000,000,019 (board note #1183660) found 16,927 eligible triples and none passed
the local bound, so no instance with block end `≤ 10^10` exists. -/
def H2 : Prop :=
  ∀ k₁ k₂ n₁ n₂ : ℕ, k₂ ≤ k₁ → 3 ≤ k₂ → n₁ + k₁ ≤ n₂ → n₂ + k₂ ≤ 10000000000 →
    (∀ q : ℕ, n₁ ≤ q → q ≤ n₂ + k₂ → ¬ q.Prime) →
    (∀ q ∈ (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors, q ≤ n₂ + k₂ - n₁ - 1) →
    (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠
      (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors

/-- `H1` implies the step (with the two Bertrand ranges already removed): take `p` the last prime
below `n₁` and `q` the first prime above `n₂+k₂`; the prime-free window makes `(p,q)` prime-free,
`q-p-3 ≥ n₂+k₂-n₁-1` turns `hsmall` into a smooth triple, which `H1` forbids. -/
theorem residual'_of_smoothTripleOpen (h : H1) :
    ∀ k₁ k₂ n₁ n₂ : ℕ, k₂ ≤ k₁ → 3 ≤ k₂ → n₁ + k₁ ≤ n₂ → k₁ + k₂ < n₁ →
      n₂ + k₂ < 2 * n₁ →
      (∀ q : ℕ, n₁ ≤ q → q ≤ n₂ + k₂ → ¬ q.Prime) →
      (∀ q ∈ (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors, q ≤ n₂ + k₂ - n₁ - 1) →
      (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠
        (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors := by
  intro k₁ k₂ n₁ n₂ h21 h3 hsep hkn hwin hnp hsmall hEq
  have hn₁ : 2 < n₁ := by
    by_contra hle
    simp only [not_lt] at hle
    exact hnp 2 (by omega) (by omega) Nat.prime_two
  let left := (Icc 2 (n₁ - 1)).filter Nat.Prime
  have hleftne : left.Nonempty :=
    ⟨2, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩⟩
  let p := left.max' hleftne
  have hp_mem : p ∈ left := max'_mem _ _
  have hp_prime : p.Prime := (mem_filter.mp hp_mem).2
  have hp_lt : p < n₁ := by
    have := (mem_Icc.mp (mem_filter.mp hp_mem).1).2
    omega
  have hex : ∃ q, n₂ + k₂ < q ∧ q.Prime := by
    obtain ⟨qq, hqq, hlt, _⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (n₂ + k₂) (by omega : n₂ + k₂ ≠ 0)
    exact ⟨qq, hlt, hqq⟩
  let q := Nat.find hex
  have hq : n₂ + k₂ < q ∧ q.Prime := Nat.find_spec hex
  have hgap : ∀ r, p < r → r < q → ¬ r.Prime := by
    intro r hpr hrq hrp
    by_cases hbelow : r < n₁
    · have hmem : r ∈ left :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.Prime.two_le hrp, by omega⟩, hrp⟩
      have hle : r ≤ p := le_max' _ _ hmem
      exact (not_lt.mpr hle) hpr
    · simp only [not_lt] at hbelow
      by_cases hmid : r ≤ n₂ + k₂
      · exact hnp r (by omega) hmid hrp
      · simp only [not_le] at hmid
        have hfind := Nat.find_min' hex ⟨hmid, hrp⟩
        exact (not_lt.mpr hfind) hrq
  have htri := triple_of_prime_free_block h21 h3 hsep hp_lt hq.1 hsmall
  exact h p q (n₁ + 1) hp_prime hq.2 hgap htri

/-- `H1` alone implies the whole step: the two Bertrand ranges are closed outright, and on the rest
`residual'_of_smoothTripleOpen` applies. -/
theorem main_contradiction (h1 : H1) (k₁ k₂ n₁ n₂ : ℕ) (h21 : k₂ ≤ k₁)
    (h3 : 3 ≤ k₂) (hsep : n₁ + k₁ ≤ n₂)
    (hnp : ∀ q : ℕ, n₁ ≤ q → q ≤ n₂ + k₂ → ¬ q.Prime)
    (hsmall : ∀ q ∈ (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors, q ≤ n₂ + k₂ - n₁ - 1) :
    (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠
      (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors := by
  rcases Nat.lt_or_ge n₁ (k₁ + k₂ + 1) with h | h
  · exact main_contradiction_of_le_add k₁ k₂ n₁ n₂ h3 hsep hnp (by omega)
  · rcases Nat.lt_or_ge (n₂ + k₂) (2 * n₁) with hw | hw
    · exact residual'_of_smoothTripleOpen h1 k₁ k₂ n₁ n₂ h21 h3 hsep (by omega) hw hnp hsmall
    · exact main_contradiction_of_two_mul_le k₁ k₂ n₁ n₂ h3 (by omega) hnp hw

/-- **The reduction `H1 → H2 → R1.H2`.**  Split on whether the block end is inside the certificate
bound: the finite range is exactly `H2`, the rest is closed from `H1` by the proved chain. -/
theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R1.H2 := by
  intro h1 h2 k₁ k₂ n₁ n₂ h21 h3 hsep hnp hsmall
  by_cases hb : n₂ + k₂ ≤ 10000000000
  · exact h2 k₁ k₂ n₁ n₂ h21 h3 hsep hb hnp hsmall
  · exact main_contradiction h1 k₁ k₂ n₁ n₂ h21 h3 hsep hnp hsmall

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R1_H2_R2
