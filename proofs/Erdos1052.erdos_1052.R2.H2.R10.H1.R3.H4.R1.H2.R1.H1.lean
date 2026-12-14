-- Credit: @MBimrose
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1_H2_R1

/-!
Step `Erdos1052.erdos_1052.R2.H2.R10.H1.R3.H4.R1.H2.R1.H1`: the largest prime factor of
the reduced quotient `a / gcd a b` is the largest prime of the support `S`.

Hypotheses used: the support hypothesis (`S` consists of odd primes) and the equality
`a * ∏ (p + 1) = b * ∏ p`.  The proof is original for this file; no other proof file
was copied, ported or adapted (see the report for the derivation).

Proof outline.  Write `g = gcd a b`, `x = a / g`, `y = b / g`, so that `a = x * g`,
`b = y * g` and `x * ∏ (p+1) = y * ∏ p` after cancelling `g`.

* Any prime `r | x` divides `y * ∏ p`; it cannot divide `y` (else `r * g` divides both
  `a` and `b`, hence `g`, forcing `r ≤ 1`), so `r` divides some `p ∈ S`, whence `r ∈ S`.
* Conversely `P = S.max' h` divides `∏ p` (since `P ∈ S`) and `P` divides no successor
  `p + 1` (as `P ∣ p + 1 ≤ P + 1` forces `p + 1 ∈ {P, P + 1}`, i.e. `P` even or `P ∣ 1`),
  so `P ∣ x`.

Hence the prime factors of `x` form a subset of `S` containing `P = S.max' h`, and the
maximum of that set is `P`.
-/

open scoped BigOperators

namespace Erdos1052R2H2R10H1R3H4R1H2R1Step

/-- A prime dividing a product of natural numbers divides one of the factors. -/
lemma prime_dvd_prod {p : ℕ} (hp : p.Prime) {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨i, hi, hdiv⟩ := ih h
      exact ⟨i, Finset.mem_insert_of_mem hi, hdiv⟩

/-- The largest prime of a nonempty support of odd primes divides none of the successors. -/
lemma max'_not_dvd_prod_succ {S : Finset ℕ} (h : S.Nonempty)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ¬ (S.max' h) ∣ ∏ p ∈ S, (p + 1) := by
  intro hdvd
  have hPmem : S.max' h ∈ S := Finset.max'_mem (s := S) (H := h)
  have hP : (S.max' h).Prime := (hp _ hPmem).1
  have hP2 : (S.max' h) ≠ 2 := (hp _ hPmem).2
  have hPodd : Odd (S.max' h) := hP.odd_of_ne_two hP2
  obtain ⟨p, hpS, hpdvd⟩ := prime_dvd_prod hP hdvd
  have hpp : p.Prime := (hp p hpS).1
  have hp2 : p ≠ 2 := (hp p hpS).2
  have hle : p ≤ S.max' h := Finset.le_max' S p hpS
  have hge : S.max' h ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hpdvd
  have hcases : p = S.max' h ∨ p + 1 = S.max' h := by omega
  rcases hcases with hc | hc
  · rw [hc] at hpdvd
    have h1 : S.max' h ∣ 1 := by
      have h2 : S.max' h ∣ S.max' h + 1 := hpdvd
      exact Nat.dvd_add_self_left.mp h2
    exact hP.not_dvd_one h1
  · obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
    obtain ⟨j, hj⟩ := hPodd
    omega

end Erdos1052R2H2R10H1R3H4R1H2R1Step

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1_H2_R1.H1 := by
  intro S h a b ha hb hp heq
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hgne : a.gcd b ≠ 0 := by omega
  have hxeq : a / a.gcd b * (a.gcd b) = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hyeq : b / a.gcd b * (a.gcd b) = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hxne : a / a.gcd b ≠ 0 := by
    rintro h0
    rw [h0, Nat.zero_mul] at hxeq
    omega
  -- cancel the gcd from the defining equality
  have hcancel :
      (a / a.gcd b) * (∏ p ∈ S, (p + 1)) = (b / a.gcd b) * (∏ p ∈ S, p) := by
    have key : ((a / a.gcd b) * (∏ p ∈ S, (p + 1))) * (a.gcd b)
        = ((b / a.gcd b) * (∏ p ∈ S, p)) * (a.gcd b) := by
      rw [mul_right_comm (a / a.gcd b), hxeq, mul_right_comm (b / a.gcd b), hyeq]
      exact heq
    exact Nat.eq_of_mul_eq_mul_right hg key
  -- every prime factor of the reduced numerator lies in `S`
  have hsubset : (a / a.gcd b).primeFactors ⊆ S := by
    intro r hr
    obtain ⟨hrp, hrdvd, -⟩ := Nat.mem_primeFactors.mp hr
    have hdiv : r ∣ (b / a.gcd b) * (∏ p ∈ S, p) := hcancel ▸ dvd_mul_of_dvd_left hrdvd _
    have hnrY : ¬ r ∣ (b / a.gcd b) := by
      intro hry
      have h1 : r * (a.gcd b) ∣ a := by
        have h1' : r * (a.gcd b) ∣ (a / a.gcd b) * (a.gcd b) :=
          Nat.mul_dvd_mul_right hrdvd _
        rwa [hxeq] at h1'
      have h2 : r * (a.gcd b) ∣ b := by
        have h2' : r * (a.gcd b) ∣ (b / a.gcd b) * (a.gcd b) :=
          Nat.mul_dvd_mul_right hry _
        rwa [hyeq] at h2'
      have h3 : r * (a.gcd b) ∣ a.gcd b := Nat.dvd_gcd h1 h2
      have h4 : r * (a.gcd b) ≤ a.gcd b := Nat.le_of_dvd hg h3
      have h5 : r ≤ 1 :=
        Nat.le_of_mul_le_mul_right (by simpa [Nat.one_mul] using h4) hg
      have := hrp.two_le
      omega
    have hdivB : r ∣ ∏ p ∈ S, p := (hrp.dvd_mul.mp hdiv).resolve_left hnrY
    obtain ⟨p, hpS, hpr⟩ := Erdos1052R2H2R10H1R3H4R1H2R1Step.prime_dvd_prod hrp hdivB
    have hpp : p.Prime := (hp p hpS).1
    have : r = p := (Nat.prime_dvd_prime_iff_eq hrp hpp).mp hpr
    rwa [this]
  -- the largest support prime divides the reduced numerator
  have hPmem : S.max' h ∈ (a / a.gcd b).primeFactors := by
    have hPmemS : S.max' h ∈ S := Finset.max'_mem (s := S) (H := h)
    have hP : (S.max' h).Prime := (hp _ hPmemS).1
    have hPB : S.max' h ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem id hPmemS
    have hdiv : S.max' h ∣ (b / a.gcd b) * (∏ p ∈ S, p) := dvd_mul_of_dvd_right hPB _
    have hdiv2 : S.max' h ∣ (a / a.gcd b) * (∏ p ∈ S, (p + 1)) := hcancel ▸ hdiv
    have hnotA : ¬ S.max' h ∣ ∏ p ∈ S, (p + 1) :=
      Erdos1052R2H2R10H1R3H4R1H2R1Step.max'_not_dvd_prod_succ h hp
    exact Nat.mem_primeFactors.mpr ⟨hP, (hP.dvd_mul.mp hdiv2).resolve_right hnotA, hxne⟩
  refine le_antisymm ?_ ?_
  · refine Finset.max_le (fun q hq => ?_)
    exact WithBot.coe_le_coe.mpr (Finset.le_max' S q (hsubset hq))
  · exact Finset.le_max hPmem
