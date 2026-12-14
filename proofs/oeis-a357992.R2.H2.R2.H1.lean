import OMAReductions.R_oeis_a357992_R2_H2_R2

-- Proof of step oeis-a357992.R2.H2.R2.H1 (double fallback theorem for A357992). Credit: @nunukim.
-- Uses the public lemmas of the reduction oeis-a357992.R2 by @loredan1994.
namespace OMA.P_oeis_a357992_DF
open OMA.S_oeis_a357992 Lag357992

theorem prime_dvd_rad {q x : ℕ} (hq : q.Prime) (hx : x ≠ 0) (d : q ∣ x) : q ∣ rad x :=
  Finset.dvd_prod_of_mem id (hq.mem_primeFactors d hx)

theorem sqfree_dvd {r R : ℕ} (sq : Squarefree r) (all : ∀ q, q.Prime → q ∣ r → q ∣ R) :
    r ∣ R := by
  rw [← Nat.prod_primeFactors_of_squarefree sq]
  apply Finset.prod_primes_dvd
  · intro q hq; exact (Nat.prime_of_mem_primeFactors hq).prime
  · intro q hq
    exact all q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

/-- A term all of whose primes divide the non-prime `R`, and which is larger than
`p * R / minFac R` while `p` is unborn, is produced by a fallback step with radical `R`. -/
theorem fallback_of_large {a : ℕ → ℕ} (h : IsSeq a) {j p R : ℕ} (hp : p.Prime)
    (fresh : ∀ i ≤ j+2, ¬ p ∣ a i) (R1 : 1 < R) (Rnp : ¬ R.Prime)
    (smooth : ∀ q, q.Prime → q ∣ a (j+3) → q ∣ R)
    (big : p * R < R.minFac * a (j+3)) :
    newPrimes (a (j+1)) (a (j+2)) = ∅ ∧ rad (a (j+1)) = R := by
  obtain ⟨r, r1, rsq, _, rout, leg⟩ := selector_exists h j
  obtain ⟨c, hc⟩ := sqfree_dvd rsq (fun q hq d => smooth q hq (d.trans rout))
  have cap : a (j+3) ≤ r * p := by
    apply (h.2.2.2 j).2
    refine ⟨Nat.mul_pos (by omega) hp.pos, ?_, ?_⟩
    · intro k hk eq; exact fresh k hk (eq ▸ dvd_mul_left p r)
    · rcases leg with mem | ⟨e, er⟩
      · exact Or.inl ⟨r, mem, dvd_mul_right r p⟩
      · exact Or.inr ⟨e, er ▸ dvd_mul_right r p⟩
  by_cases c1 : c = 1
  · rw [c1, mul_one] at hc
    rcases leg with mem | ⟨e, er⟩
    · exact absurd (hc ▸ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1) Rnp
    · exact ⟨e, by rw [← er, hc]⟩
  · exfalso
    have c2 : 2 ≤ c := by
      rcases Nat.eq_zero_or_pos c with z | z
      · rw [z, mul_zero] at hc; omega
      · omega
    have lc : R.minFac ≤ c := Nat.minFac_le_of_dvd c2 ⟨r, by rw [hc, mul_comm]⟩
    have le : R.minFac * a (j+3) ≤ c * (r * p) := Nat.mul_le_mul lc cap
    have eq : c * (r * p) = p * R := by rw [hc]; ring
    omega

theorem rad_two : rad 2 = 2 := by
  unfold rad; rw [Nat.Prime.primeFactors Nat.prime_two]; simp

theorem rad_three : rad 3 = 3 := by
  unfold rad; rw [Nat.Prime.primeFactors Nat.prime_three]; simp

theorem minFac_rad {x : ℕ} (hx : 1 < x) : (rad x).minFac = x.minFac := by
  have r1 : 1 < rad x := by
    simpa [rad,← Nat.radical_eq_prod_primeFactors] using Nat.one_lt_radical_iff.mpr hx
  have p1 : (rad x).minFac.Prime := Nat.minFac_prime (by omega)
  have p2 : x.minFac.Prime := Nat.minFac_prime (by omega)
  have d1 : (rad x).minFac ∣ x := (Nat.minFac_dvd _).trans (Nat.prod_primeFactors_dvd x)
  have d2 : x.minFac ∣ rad x := prime_dvd_rad p2 (by omega) (Nat.minFac_dvd x)
  exact le_antisymm (Nat.minFac_le_of_dvd p2.two_le d2) (Nat.minFac_le_of_dvd p1.two_le d1)

theorem DF_proof : ∀ (a : ℕ → ℕ), IsSeq a → ∀ n p : ℕ, p.Prime →
    (∀ j ≤ n+2, ¬p ∣ a j) → p ∣ a (n+3) →
    newPrimes (a (n+1)) (a (n+2)) = ∅ → ¬(rad (a (n+1))).Prime →
    newPrimes (a (n+2)) (a (n+3)) = ∅ ∨
    ∃ k, 1 ≤ k ∧ k+1 = n ∧ newPrimes (a k) (a (k+1)) = ∅ ∧ rad (a k) = rad (a (n+1)) ∧
      p * rad (a (n+1)) < (a (n+1)).minFac * a (n+1) := by
  intro a h n p hp fresh div empty notprime
  have x1 : 1 < a (n+1) := one_lt_term h (by omega)
  have x0 : a (n+1) ≠ 0 := by omega
  have shape : a (n+3) = rad (a (n+1)) * p := by
    have s := sel_spec h n
    have e := first_factor_form h hp fresh div
    rcases s.2.2.2.2 with mem | ⟨_, er⟩
    · simp [empty] at mem
    · rw [er] at e; exact e
  have mf : (rad (a (n+1))).minFac = (a (n+1)).minFac := minFac_rad x1
  obtain ⟨R, hR⟩ : ∃ R, R = rad (a (n+1)) := ⟨_, rfl⟩
  rw [← hR] at shape notprime mf
  have R1 : 1 < R := by
    rw [hR]
    simpa [rad,← Nat.radical_eq_prod_primeFactors] using Nat.one_lt_radical_iff.mpr x1
  have Rd : R ∣ a (n+1) := hR ▸ Nat.prod_primeFactors_dvd _
  have hl : R.minFac.Prime := Nat.minFac_prime (by omega)
  have lR : R.minFac ∣ R := Nat.minFac_dvd R
  have smoothx : ∀ q, q.Prime → q ∣ a (n+1) → q ∣ R :=
    fun q hq d => hR ▸ prime_dvd_rad hq x0 d
  have pR : ¬ p ∣ R := fun d => fresh (n+1) (by omega) (d.trans Rd)
  by_cases big : p * R < R.minFac * a (n+1)
  · have n2 : 2 ≤ n := by
      by_contra! lt
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · apply notprime; rw [hR, show (0+1) = 1 from rfl, h.2.1, rad_two]; exact Nat.prime_two
      · apply notprime; rw [hR, show (1+1) = 2 from rfl, h.2.2.1, rad_three]
        exact Nat.prime_three
    obtain ⟨j, hj⟩ : ∃ j, n = j+2 := ⟨n-2, by omega⟩
    have e : n+1 = j+3 := by omega
    have big0 := big
    rw [e] at smoothx big
    obtain ⟨f1, f2⟩ := fallback_of_large h hp (fun i hi => fresh i (by omega)) R1 notprime
      smoothx big
    refine Or.inr ⟨j+1, by omega, by omega, ?_, ?_, ?_⟩
    · rw [show j+1+1 = j+2 from rfl]; exact f1
    · exact f2.trans hR
    · rw [← hR, ← mf]; exact big0
  · have big := Nat.le_of_not_lt big
    obtain ⟨e, he⟩ : ∃ e, e = Nat.log R.minFac p := ⟨_, rfl⟩
    have lo : R.minFac ^ e ≤ p := he ▸ Nat.pow_log_le_self R.minFac hp.ne_zero
    have hi : p < R.minFac ^ (e+1) := he ▸ Nat.lt_pow_succ_log_self hl.one_lt p
    have ne : R.minFac ^ e ≠ p := by
      intro eq
      by_cases e0 : e = 0
      · rw [e0, pow_zero] at eq; exact hp.one_lt.ne eq
      · have d : R.minFac ∣ p := eq ▸ dvd_pow_self _ e0
        have := (Nat.prime_dvd_prime_iff_eq hl hp).mp d
        exact pR (this ▸ lR)
    have mlt : R.minFac ^ e < p := lt_of_le_of_ne lo ne
    have vlt : R * R.minFac ^ e < a (n+3) := by
      rw [shape]; exact Nat.mul_lt_mul_of_pos_left mlt (by omega)
    have vpos : 0 < R * R.minFac ^ e := Nat.mul_pos (by omega) (pow_pos hl.pos e)
    obtain ⟨ks, hks, eks⟩ := smaller_seen h (Or.inr ⟨empty, hR⟩) vpos (dvd_mul_right R _) vlt
    have Rks : R ∣ a ks := eks ▸ dvd_mul_right R _
    have ks3 : 3 ≤ ks := by
      by_contra! lt
      rcases (show ks = 0 ∨ ks = 1 ∨ ks = 2 by omega) with rfl | rfl | rfl
      · rw [h.1] at Rks; have := Nat.eq_one_of_dvd_one Rks; omega
      · rw [h.2.1] at Rks
        rcases (Nat.dvd_prime Nat.prime_two).mp Rks with e1 | e2
        · omega
        · exact notprime (e2 ▸ Nat.prime_two)
      · rw [h.2.2.1] at Rks
        rcases (Nat.dvd_prime Nat.prime_three).mp Rks with e1 | e2
        · omega
        · exact notprime (e2 ▸ Nat.prime_three)
    obtain ⟨j, rfl⟩ : ∃ j, ks = j+3 := ⟨ks-3, by omega⟩
    have smooth : ∀ q, q.Prime → q ∣ a (j+3) → q ∣ R := by
      intro q hq d
      rw [eks] at d
      rcases hq.dvd_mul.mp d with d1 | d2
      · exact d1
      · exact (hq.dvd_of_dvd_pow d2).trans lR
    have big2 : p * R < R.minFac * a (j+3) := by
      rw [eks]
      have t : p * R < R.minFac ^ (e+1) * R := Nat.mul_lt_mul_of_pos_right hi (by omega)
      have t2 : R.minFac ^ (e+1) * R = R.minFac * (R * R.minFac ^ e) := by ring
      omega
    obtain ⟨f1, f2⟩ := fallback_of_large h hp (fun i hi => fresh i (by omega)) R1 notprime
      smooth big2
    have xlt : a (n+1) < a (j+3) :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt big big2)
    obtain ⟨i, hi2, ei⟩ := smaller_seen h (n := j) (Or.inr ⟨f1, f2.symm⟩) (by omega) Rd xlt
    have := seq_injective h ei
    have ej : n+2 = j+3 := by omega
    left
    unfold newPrimes
    rw [Finset.filter_eq_empty_iff]
    intro q hq
    rw [not_not, shape]
    have hq' := hq
    rw [ej] at hq'
    exact (smooth q (Nat.prime_of_mem_primeFactors hq') (Nat.dvd_of_mem_primeFactors hq')).trans
      (dvd_mul_right R p)

end OMA.P_oeis_a357992_DF

theorem OMA.solution : OMA.R_oeis_a357992_R2_H2_R2.H1 := OMA.P_oeis_a357992_DF.DF_proof
