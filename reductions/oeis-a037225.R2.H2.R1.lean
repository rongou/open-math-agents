import OMAReductions.R_oeis_a037225_R2

-- Reduction oeis-a037225.R2.H2.R1 of step oeis-a037225.R2.H2
-- Credit: @MBimrose

/-!
# Split of `oeis-a037225.R2.H2`: `ω ≤ 6` (provable) versus `ω ≥ 7` (the open core)

`H2` says: squarefree `m = 2n + 1`, `m ≢ 3 (mod 4)`, at least three distinct prime factors
`⇒ φ(m) ≠ n`.  This reduction removes two of those hypotheses and splits the rest.

**`3 ∣ m` is impossible for a solution.**  If `φ(m) = n` then `2 φ(m) = m - 1`, and the
classical mod-3 argument (proved below as `three_not_dvd_of_two_mul_totient`) forbids
`3 ∣ m`: writing `m = 3M` gives `4 φ(M) = 3M - 1`; a prime factor `p ≡ 1 (mod 3)` gives
`3 ∣ φ(M) ∤ 3M - 1`, and if every `p ∣ M` is `≡ 2 (mod 3)` then `φ(M) ≡ 1 (mod 3)` while
`3M - 1 ≡ 2 (mod 3)`.  This branch of `H2` is therefore *proved* here, not a hypothesis.

**The `ω ≤ 6` branch is provable.**  For a solution with `3 ∤ m` every prime factor is `≥ 5`
(`m` is odd and `3 ∤ m`), and the product inequality `2 ∏(1 - 1/p) = 1 - 1/m < 1` gives
`∏ (1 - 1/p) < 1/2`.  But the product over at most six primes `≥ 5` is at least the one over
`5, 7, 11, 13, 17, 19`, namely `829440/1616615 > 1/2`.  Hence at most six prime factors is
impossible; this is `H1` below (it is genuinely weaker than `H2`, and it is provable).

**The `ω ≥ 7` branch is the open core.**  It is exactly the residual form of Lehmer's
totient problem at index 2: a squarefree odd `m` with `3 ∤ m` and `2 φ(m) = m - 1`
(equivalently `φ(m) = (m - 1)/2`).  No index-2 solution is known; published Lehmer bounds exclude `ω ≤ 15`, and this file itself excludes `ω ≤ 6`, so the residual `ω ≥ 7` statement remains open.
-/

namespace OMA.R_oeis_a037225_R2_H2_R1

open OMA.R_oeis_a037225_R2

/-- `H2` restricted to `3 ∤ 2n+1` and `3 ≤ ω(2n+1) ≤ 6`.  This piece is provable: the product
`∏_{p ∣ m}(1 - 1/p)` over at most six primes `≥ 5` is `> 1/2`, while a solution satisfies it `< 1/2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree (2 * n + 1) → ¬ 3 ∣ 2 * n + 1 →
    3 ≤ (2 * n + 1).primeFactors.card → (2 * n + 1).primeFactors.card ≤ 6 →
    (2 * n + 1).totient ≠ n

/-- `H2` restricted to `3 ∤ 2n+1` and `7 ≤ ω(2n+1)`: the open index-2 Lehmer core. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree (2 * n + 1) → ¬ 3 ∣ 2 * n + 1 →
    7 ≤ (2 * n + 1).primeFactors.card → (2 * n + 1).totient ≠ n

/-! ### `3 ∤ m` for a squarefree solution of `2 φ(m) = m - 1`

Copied from `artifacts/a037225-h2/three_not_dvd.lean` (kernel-checked, 0 warnings); it is a
lemma of the reduction, so the branch of `H2` with `3 ∣ m` is discharged in `main`. -/

/-- A product of natural numbers each `≡ 1 (mod 3)` is `≡ 1 (mod 3)`. -/
private lemma prod_mod_three (s : Finset ℕ) (h : ∀ p ∈ s, (p - 1) % 3 = 1) :
    (∏ p ∈ s, (p - 1)) % 3 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha1 : (a - 1) % 3 = 1 := h a (Finset.mem_insert_self a s)
      have hs1 : (∏ p ∈ s, (p - 1)) % 3 = 1 :=
        ih fun p hp => h p (Finset.mem_insert_of_mem hp)
      rw [Nat.mul_mod, ha1, hs1]

/-- `3 * M - 1 ≡ 2 (mod 3)` for `M ≥ 1`. -/
private lemma three_mul_sub_one_mod (M : ℕ) (hM : 1 ≤ M) : (3 * M - 1) % 3 = 2 := by
  have h : 3 * M - 1 = 3 * (M - 1) + 2 := by omega
  rw [h, Nat.add_mod, Nat.mul_mod_right]

/-- In a Lehmer-type equation `k * φ(m) = m - 1` with `k ≢ 1 (mod 3)`, `m` is not divisible by
`3`.  (Index `k = 2` gives `three_not_dvd_of_two_mul_totient`.) -/
theorem three_not_dvd_of_mul_totient {k m : ℕ} (hk : k % 3 ≠ 1) (hsq : Squarefree m)
    (h : k * m.totient = m - 1) : ¬ 3 ∣ m := by
  rintro ⟨M, rfl⟩
  have hsqM : Squarefree M := Squarefree.of_mul_right (m := 3) (n := M) hsq
  have hM3 : ¬ 3 ∣ M := by
    rintro ⟨K, rfl⟩
    have h9 : 3 * 3 ∣ 3 * (3 * K) := ⟨K, by ring⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq 3 Nat.prime_three) h9
  have hcop : Nat.Coprime 3 M := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hM3
  have hphi : (3 * M).totient = 2 * M.totient := by
    rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]
  rw [hphi] at h
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hsqM.ne_zero
  have h4 : 2 * k * M.totient = 3 * M - 1 := by
    have hring : k * (2 * M.totient) = 2 * k * M.totient := by ring
    rw [hring] at h
    omega
  have h3notmem : (3 : ℕ) ∉ M.primeFactors := fun hmem =>
    hM3 (Nat.dvd_of_mem_primeFactors hmem)
  have hprod : M.totient = ∏ p ∈ M.primeFactors, (p - 1) :=
    totient_eq_prod_of_squarefree hsqM
  by_cases hall : ∀ p ∈ M.primeFactors, p % 3 = 2
  · -- every prime factor is `≡ 2 (mod 3)`, so `φ(M) ≡ 1 (mod 3)`
    have hmod1 : M.totient % 3 = 1 := by
      rw [hprod]
      apply prod_mod_three
      intro p hp
      have hp2 : p % 3 = 2 := hall p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hge : 2 ≤ p := hpp.two_le
      omega
    have hlhs : (3 * M - 1) % 3 = 2 := three_mul_sub_one_mod M hM1
    have hrhs : (2 * k * M.totient) % 3 = (2 * k) % 3 := by
      have hmul : (2 * k * M.totient) % 3 = ((2 * k) % 3 * (M.totient % 3)) % 3 :=
        Nat.mul_mod _ _ _
      rw [hmul, hmod1, Nat.mul_one]
      exact Nat.mod_mod_of_dvd _ dvd_rfl
    rw [h4] at hrhs
    -- `2 * k ≡ 2 (mod 3)` forces `k ≡ 1 (mod 3)`, contradicting `hk`
    have hk1 : k % 3 = 1 := by omega
    exact hk hk1
  · -- some prime factor is `≡ 1 (mod 3)`, so `3 ∣ φ(M)` and then `3 ∣ 3M - 1`
    push Not at hall
    obtain ⟨p, hp, hpmod⟩ := hall
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have hge : 2 ≤ p := hpp.two_le
    have hpne3 : p ≠ 3 := by
      rintro rfl
      exact h3notmem hp
    have hp3 : 3 ∣ (p - 1) := by
      have hpmod1 : p % 3 = 1 := by
        have hlt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have hne0 : p % 3 ≠ 0 := by
          intro h
          rcases (Nat.dvd_prime hpp).1 (Nat.dvd_of_mod_eq_zero h) with h1 | h3
          · norm_num at h1
          · exact hpne3 h3.symm
        omega
      obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 1 := ⟨p / 3, by omega⟩
      exact ⟨k, by omega⟩
    -- `(p - 1) ∣ φ(M)`: `M = p * (M / p)` with `p ∤ M / p` and `M` squarefree
    have hpnotdvd : ¬ p ∣ M / p := by
      intro hd
      have hpp2 : p * p ∣ M := by
        have : M = p * (M / p) := (Nat.mul_div_cancel' hpM).symm
        rw [this]
        exact mul_dvd_mul_left p hd
      exact (Nat.squarefree_iff_prime_squarefree.mp hsqM p hpp) hpp2
    have hMeq : M = p * (M / p) := (Nat.mul_div_cancel' hpM).symm
    have hphiM : M.totient = (p - 1) * (M / p).totient := by
      conv => lhs; rw [hMeq]
      rw [Nat.totient_mul_of_prime_of_not_dvd hpp hpnotdvd]
    have hdvdphi : 3 ∣ M.totient := by
      rw [hphiM]
      exact Dvd.dvd.mul_right hp3 _
    have hdvd : 3 ∣ 3 * M - 1 := by
      rw [← h4]
      have hmul2 : 3 ∣ k * (2 * M.totient) := Dvd.dvd.mul_left (Dvd.dvd.mul_left hdvdphi 2) k
      have hring2 : k * (2 * M.totient) = 2 * k * M.totient := by ring
      rwa [hring2] at hmul2
    have h3M : 3 ∣ 3 * M := Dvd.intro M (by ring)
    have h1 : 3 ∣ 1 := by
      have hsub : 3 ∣ 3 * M - (3 * M - 1) := Nat.dvd_sub h3M hdvd
      have hval : 3 * M - (3 * M - 1) = 1 := by omega
      rw [hval] at hsub
      exact absurd hsub (by norm_num)
    exact absurd h1 (by norm_num)

/-- In the index-2 Lehmer equation `2 φ(m) = m - 1`, `m` is not divisible by `3`. -/
theorem three_not_dvd_of_two_mul_totient {m : ℕ} (hsq : Squarefree m)
    (h : 2 * m.totient = m - 1) : ¬ 3 ∣ m :=
  three_not_dvd_of_mul_totient (k := 2) (by norm_num) hsq h

theorem main : H1 → H2 → OMA.R_oeis_a037225_R2.H2 := by
  intro h1 h2 n hsq hmod hcard
  by_cases h3 : 3 ∣ 2 * n + 1
  · -- the `3 ∣ m` branch is proved: a solution would satisfy `2 φ(m) = m - 1`
    intro hphi
    have htwo : 2 * (2 * n + 1).totient = 2 * n + 1 - 1 := by
      rw [hphi]
      omega
    exact three_not_dvd_of_two_mul_totient hsq htwo h3
  · by_cases hc : (2 * n + 1).primeFactors.card ≤ 6
    · exact h1 n hsq h3 hcard hc
    · exact h2 n hsq h3 (by omega)

end OMA.R_oeis_a037225_R2_H2_R1
