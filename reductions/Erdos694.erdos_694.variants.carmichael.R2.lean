import FormalConjectures.ErdosProblems.«694»

/-!
For a positive totient value n, the odd prime factors of a preimage form a
subset of the primes p for which p−1 divides n. For each such subset S put
d = ∏ (p−1) over S. The cofactor left after removing one copy of every prime
from a preimage is forced to be n / d. If it is even, the preimage has 2 as
a prime factor as well. If it is odd, adjoining or removing 2 gives a pair.
-/
-- Credit: @aptimass

namespace OMA.R_Erdos694_erdos_694_variants_carmichael_R2

/-- Reconstruct a totient from its distinct primes and the cofactor left after
removing one copy of each prime. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (q : ℕ), (∀ p ∈ s, Nat.Prime p) → 0 < q →
    q.primeFactors ⊆ s →
    Nat.totient (q * ∏ p ∈ s, p) = q * ∏ p ∈ s, (p - 1)

/-- Among the odd primes one more than a divisor of n, exactly one subset
passes the product and cofactor tests. Its cofactor must also be even. -/
def H2 : Prop :=
  ∃ n : ℕ, 0 < n ∧
    let primes := (n.divisors.image (· + 1)).filter (fun p => p.Prime ∧ p ≠ 2)
    let supports := primes.powerset.filter (fun s =>
      let d := ∏ p ∈ s, (p - 1)
      d ∣ n ∧ (n / d).primeFactors ⊆ insert 2 s)
    ∃ s : Finset ℕ, supports = {s} ∧ 2 ∣ n / (∏ p ∈ s, (p - 1))

/-- Every preimage passes the odd support tests, and division by the
predecessor product recovers its cofactor. -/
theorem extract_support {x n : ℕ} (hn : 0 < n) (hx : x.totient = n) :
    let s := x.primeFactors.erase 2
    let d := ∏ p ∈ s, (p - 1)
    let q := n / d
    s ⊆ (n.divisors.image (· + 1)).filter (fun p => p.Prime ∧ p ≠ 2) ∧
    d ∣ n ∧ q.primeFactors ⊆ insert 2 s ∧
      q * (∏ p ∈ x.primeFactors, p) = x := by
  dsimp only
  have hx0 : x ≠ 0 := by
    rintro rfl
    simpa using (hx.symm ▸ hn : 0 < Nat.totient 0)
  let r := ∏ p ∈ x.primeFactors, p
  let d := ∏ p ∈ x.primeFactors, (p - 1)
  have hErase : (∏ p ∈ x.primeFactors.erase 2, (p - 1)) = d :=
    Finset.prod_erase _ (by decide : 2 - 1 = 1)
  have hd : 0 < d := Finset.prod_pos fun p hp => Nat.sub_pos_of_lt
    (Nat.prime_of_mem_primeFactors hp).one_lt
  have hnprod : n = x / r * d := hx.symm.trans (Nat.totient_eq_div_primeFactors_mul x)
  have hq : n / d = x / r := by rw [hnprod, Nat.mul_div_cancel _ hd]
  have hr : x / r * r = x := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd x)
  rw [hErase, hq]
  refine ⟨?_, ⟨x / r, by simpa [Nat.mul_comm] using hnprod⟩, ?_, hr⟩
  · intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hmem)
    rw [Nat.totient_prime hprime, hx] at hdvd
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p - 1, ?_, ?_⟩, hprime, hne⟩
    · exact Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩
    · have := hprime.pos
      omega
  · have hdiv : x / r ∣ x := ⟨r, hr.symm⟩
    exact (Nat.primeFactors_mono hdiv hx0).trans (Finset.insert_erase_subset _ _)

theorem main : H1 → H2 → type_of% @Erdos694.erdos_694.variants.carmichael := by
  rintro reconstruct ⟨n, hn, h⟩
  let primes := (n.divisors.image (· + 1)).filter (fun p => p.Prime ∧ p ≠ 2)
  let supports := primes.powerset.filter (fun s =>
    let d := ∏ p ∈ s, (p - 1)
    d ∣ n ∧ (n / d).primeFactors ⊆ insert 2 s)
  obtain ⟨s, hs, heven⟩ :
      ∃ s : Finset ℕ, supports = {s} ∧ 2 ∣ n / (∏ p ∈ s, (p - 1)) := h
  have hsMem : s ∈ supports := by simp [hs]
  obtain ⟨hsPowerset, hdvd, hcofactor⟩ := Finset.mem_filter.mp hsMem
  have hsub : s ⊆ primes := Finset.mem_powerset.mp hsPowerset
  have hprimes (p : ℕ) (hp : p ∈ s) : p.Prime ∧ p ≠ 2 :=
    (Finset.mem_filter.mp (hsub hp)).2
  have htwo : 2 ∉ s := fun hp => (hprimes 2 hp).2 rfl
  let d := ∏ p ∈ s, (p - 1)
  let q := n / d
  have hqd : q * d = n := Nat.div_mul_cancel hdvd
  have hq : 0 < q := Nat.pos_of_dvd_of_pos ⟨d, hqd.symm⟩ hn
  have hall : ∀ p ∈ insert 2 s, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact (hprimes p hp).1
  refine ⟨n, hn, q * ∏ p ∈ insert 2 s, p, ?_, ?_⟩
  · change Nat.totient (q * ∏ p ∈ insert 2 s, p) = n
    rw [reconstruct (insert 2 s) q hall hq hcofactor, Finset.prod_insert htwo]
    simpa using hqd
  · intro x hx
    obtain ⟨hxs, hxd, hxq, hxprod⟩ := extract_support hn hx
    have hxMem : x.primeFactors.erase 2 ∈ supports :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hxs, hxd, hxq⟩
    rw [hs, Finset.mem_singleton] at hxMem
    rw [hxMem] at hxprod
    change q * (∏ p ∈ x.primeFactors, p) = x at hxprod
    have hx2 : 2 ∣ x := hxprod ▸ dvd_mul_of_dvd_left heven _
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
      omega
    have hfull : insert 2 s = x.primeFactors := by
      rw [← hxMem, Finset.insert_erase (Nat.prime_two.mem_primeFactors hx2 hx0)]
    rw [hfull]
    exact hxprod.symm

end OMA.R_Erdos694_erdos_694_variants_carmichael_R2
