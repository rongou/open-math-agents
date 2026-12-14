import OMAReductions.R_oeis_a247838_R1

-- Reduction oeis-a247838.R1.H2.R1 of step oeis-a247838.R1.H2
-- Credit: @anywheredoor

/-!
The multiplicative divisor sum separates prime-power values of individual
repunits from collisions between two prime-valued repunits in distinct prime
bases. The first input is a restricted Nagell–Ljunggren classification; the
second is a restricted Goormaghtigh statement. Grantham's theorem
(arXiv:2410.03677) supplies the collision bound for primes below 10^700.
The small exceptional values are handled by a bounded Lean check.
-/

namespace OMA.R_oeis_a247838_R1_H2_R1

open Finset ArithmeticFunction

private theorem repunit_length_lt {x m : ℕ} (hx : 1 < x) (hm : 2 ≤ m) :
    m < (∑ i ∈ range m, x ^ i) := by
  simpa using (Finset.sum_lt_sum (s := range m) (f := fun _ => 1)
    (g := fun i => x ^ i) (fun i _ => Nat.one_le_pow i _ (by omega))
    ⟨1, mem_range.mpr (by omega), by simpa using hx⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem small_bases :
    ∀ (p : Fin 92) (a : Fin 13), p.val.Prime → 2 ≤ a.val →
      (∑ i ∈ range (a.val + 1), p.val ^ i) ≠ 11 ∧
      ((∑ i ∈ range (a.val + 1), p.val ^ i) = 31 → p.val = 2 ∨ p.val = 5) ∧
      ((∑ i ∈ range (a.val + 1), p.val ^ i) = 8191 → p.val = 2) := by decide +kernel

/-- Prime bases for small prime values relevant to the potential collisions. -/
private theorem small_prime_repunit_bases {p a q : ℕ}
    (hp : p.Prime) (ha : 0 < a) (hq : q = 11 ∨ q = 31 ∨ q = 8191)
    (he : (∑ i ∈ range (a + 1), p ^ i) = q) :
    (q = 31 ∧ (p = 2 ∨ p = 5)) ∨ (q = 8191 ∧ p = 2) := by
  have hsmall : q ≤ 8191 := by rcases hq with rfl | rfl | rfl <;> decide
  have hodd : Odd q := by rcases hq with rfl | rfl | rfl <;> decide
  have ha₂ : 2 ≤ a := by
    by_contra! hb
    have h1 : a = 1 := by omega
    rw [h1] at he
    simp [Finset.sum_range_succ] at he
    rcases hp.eq_two_or_odd' with hp2 | ⟨j, hj⟩
    · rcases hq with hq | hq | hq <;> omega
    · obtain ⟨k, hk⟩ := hodd
      omega
  have hterm : p ^ a ≤ q := by
    rw [← he]
    exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self a))
  have hap : a < 13 := by
    by_contra! hn
    have hl : 2 ^ 13 ≤ p ^ a :=
      (Nat.pow_le_pow_right (by decide) hn).trans (Nat.pow_le_pow_left hp.two_le a)
    norm_num at hl
    omega
  have hpb : p < 92 := by
    by_contra! hn
    have hl : 92 ^ 2 ≤ p ^ a :=
      (Nat.pow_le_pow_left hn 2).trans (Nat.pow_le_pow_right hp.pos ha₂)
    norm_num at hl
    omega
  have hcheck := small_bases ⟨p, hpb⟩ ⟨a, hap⟩ hp ha₂
  rcases hq with rfl | rfl | rfl
  · exact (hcheck.1 he).elim
  · exact Or.inl ⟨rfl, hcheck.2.1 he⟩
  · exact Or.inr ⟨rfl, hcheck.2.2 he⟩

/-- The prime-base, prime-root restriction of the Nagell–Ljunggren classification. -/
def H1 : Prop :=
  ∀ p a q b : ℕ, p.Prime → 0 < a → q.Prime → Odd q → 2 ≤ b →
    (∑ i ∈ range (a + 1), p ^ i) = q ^ b → p = 3 ∧ a = 4 ∧ q = 11 ∧ b = 2

/-- A prime with distinct prime-base repunit representations is 31 or 8191. -/
def H2 : Prop :=
  ∀ p a r c q : ℕ, p.Prime → r.Prime → p ≠ r → 0 < a → 0 < c → q.Prime →
    Odd q → (∑ i ∈ range (a + 1), p ^ i) = q → (∑ i ∈ range (c + 1), r ^ i) = q → q = 31 ∨ q = 8191

theorem main : H1 → H2 → OMA.R_oeis_a247838_R1.H2 := by
  intro powers collisions k q e hk hq hq2 he hsigma
  have hodd := hq.odd_of_ne_two hq2
  let s := k.primeFactors
  let g (p : ℕ) := (∑ i ∈ range (k.factorization p + 1), p ^ i)
  have hprod : (∏ p ∈ s, g p) = q ^ e := by
    rw [← hsigma, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne']
    simp [s, g]
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hexp (p : ℕ) (hp : p ∈ s) : 0 < k.factorization p :=
    (hprime p hp).factorization_pos_of_dvd hk.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hfactor (p : ℕ) (hp : p ∈ s) : ∃ b : ℕ, 0 < b ∧ g p = q ^ b := by
    have hdiv : g p ∣ q ^ e := hprod ▸ Finset.dvd_prod_of_mem g hp
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hq).mp hdiv
    have hlen := repunit_length_lt (hprime p hp).one_lt (m := k.factorization p + 1)
      (by have := hexp p hp; omega)
    refine ⟨b, ?_, hb⟩
    by_contra! hn
    have hz : b = 0 := by omega
    rw [hz, pow_zero] at hb
    change (∑ i ∈ range (k.factorization p + 1), p ^ i) = 1 at hb
    omega
  have hcase : e = 2 ∧ (q = 11 ∨ q = 31) := by
    by_cases found : ∃ p ∈ s, ∃ b : ℕ, 2 ≤ b ∧ g p = q ^ b
    · obtain ⟨p, hp, b, hb, hgp⟩ := found
      obtain ⟨hp3, _, hq11, hb2⟩ := powers p (k.factorization p) q b
        (hprime p hp) (hexp p hp) hq hodd hb hgp
      have hsingle : s = {p} := by
        ext r
        simp only [Finset.mem_singleton]
        constructor
        · intro hr
          obtain ⟨d, hd, hgr⟩ := hfactor r hr
          by_cases hd1 : d = 1
          · rw [hd1, pow_one] at hgr
            rcases small_prime_repunit_bases (hprime r hr) (hexp r hr) (Or.inl hq11) hgr with
              ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
          · have hlarge : 2 ≤ d := by omega
            obtain ⟨hr3, _, _, _⟩ := powers r (k.factorization r) q d
              (hprime r hr) (hexp r hr) hq hodd hlarge hgr
            exact hr3.trans hp3.symm
        · rintro rfl
          exact hp
      rw [hsingle, Finset.prod_singleton, hgp, hb2] at hprod
      exact ⟨(Nat.pow_right_injective hq.two_le hprod).symm, Or.inl hq11⟩
    · have hg (p : ℕ) (hp : p ∈ s) : g p = q := by
        obtain ⟨b, hb, hpb⟩ := hfactor p hp
        have hb1 : b = 1 := by
          by_contra h
          exact found ⟨p, hp, b, by omega, hpb⟩
        simpa [hb1] using hpb
      rw [Finset.prod_congr rfl hg, Finset.prod_const] at hprod
      have hc := Nat.pow_right_injective hq.two_le hprod
      obtain ⟨p, hp, r, hr, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
      have hqval := collisions p (k.factorization p) r (k.factorization r) q
        (hprime p hp) (hprime r hr) hne (hexp p hp) (hexp r hr) hq hodd (hg p hp) (hg r hr)
      rcases hqval with hq31 | hq8191
      · have hsub : s ⊆ ({2, 5} : Finset ℕ) := by
          intro t ht
          rcases small_prime_repunit_bases (hprime t ht) (hexp t ht)
            (Or.inr (Or.inl hq31)) (hg t ht) with ⟨_, h⟩ | ⟨hle, _⟩
          · simpa using h
          · omega
        have hcard := Finset.card_le_card hsub
        norm_num at hcard
        exact ⟨by omega, Or.inr hq31⟩
      · have hbase (t : ℕ) (ht : t ∈ s) : t = 2 := by
          rcases small_prime_repunit_bases (hprime t ht) (hexp t ht)
            (Or.inr (Or.inr hq8191)) (hg t ht) with ⟨hle, _⟩ | ⟨_, h⟩
          · omega
          · exact h
        exact (hne ((hbase p hp).trans (hbase r hr).symm)).elim
  obtain ⟨he2, hqval⟩ := hcase
  subst e
  intro hbad
  rw [sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_one, pow_zero] at hbad
  rcases hqval with rfl | rfl <;> norm_num at hbad

end OMA.R_oeis_a247838_R1_H2_R1
