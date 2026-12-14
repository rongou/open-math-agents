import OMAReductions.R_oeis_a357992_R2_H2_R1

-- Step oeis-a357992.R2.H1: hypothesis H1 of reduction oeis-a357992.R2 (A357992, consecutive multiples at
-- the first appearance of a prime p). Credit: @nunukim. Uses the lemmas of the reduction file by
-- @loredan1994 (joint_second_form, first_factor_form, smaller_seen, sel_spec).
-- Argument: write a(n+3) = r p, a(n+4) = s p (joint_second_form, r ≠ s) and let t be a prime with
-- p < t < 2p dividing no term up to n+3.
-- 1. s is a genuine new prime of its step (a fallback there, or at the step before, would force r = s
--    or s | r), so every multiple of s below s p is used.
-- 2. If p does not divide a(n+5), then at the next step the new primes are among {s, p}, p is unused
--    and nothing smaller is available: a(n+6) = p.
-- 3. If p divides a(n+5), that term is selected by a prime q | r and is at most q t < 2 q p, so it is
--    q p. Then s is the only new prime, a(n+6) ≤ s t < 2 s p, and p | a(n+6) would give a(n+6) = s p
--    = a(n+4); hence p does not divide a(n+6), the new primes are among {q, p}, and a(n+7) = p.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a357992.R2.H1.lean (via LTS Wiki)
-- Leaf oeis-a357992.R2.H2.R1.H1 restates step oeis-a357992.R2.H1 verbatim; this reuses its accepted proof.
namespace OMAW_a357992_H2R1H1
open OMA.S_oeis_a357992 Lag357992 OMA.R_oeis_a357992_R2

private theorem fresh_bound {r p v : ℕ} (hp : p.Prime)
    (rp : ¬ p ∣ r) (rv : r ∣ v) (pv : p ∣ v) (hv : 0 < v) (lt : v < r*(2*p)) :
    v = r*p := by
  obtain ⟨u,rfl⟩ := rv
  obtain ⟨k,hk⟩ := (hp.dvd_mul.mp pv).resolve_left rp
  have small := Nat.lt_of_mul_lt_mul_left lt
  have kp : 0 < k := by by_contra! z; simp [hk,show k=0 by omega] at hv
  have k1 : k=1 := by
    by_contra ne
    have ux := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    omega
  simp [hk,k1]

/-- If `p` is a new prime at a step, `p` itself is unused, and every other new prime has
no unused multiple below `p`, then the step outputs `p`. -/
theorem hit_prime {a : ℕ → ℕ} (h : IsSeq a) {m p : ℕ}
    (pnew : p ∈ newPrimes (a (m+1)) (a (m+2)))
    (unused : ∀ k ≤ m+2, a k ≠ p)
    (others : ∀ u ∈ newPrimes (a (m+1)) (a (m+2)), u ≠ p →
      ∀ v, 0 < v → u ∣ v → v < p → ∃ k ≤ m+2, a k = v) : a (m+3) = p := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp pnew).1
  have rule := h.2.2.2 m
  have upper : a (m+3) ≤ p := rule.2 ⟨hp.pos, unused, Or.inl ⟨p, pnew, dvd_refl _⟩⟩
  by_contra ne
  have lt : a (m+3) < p := lt_of_le_of_ne upper ne
  rcases rule.1.2.2 with ⟨u, mem, uv⟩ | ⟨empty, _⟩
  · by_cases up : u = p
    · rw [up] at uv
      have := Nat.le_of_dvd (pos_term h (m+3)) uv
      omega
    · obtain ⟨k, hk, ek⟩ := others u mem up (a (m+3)) (pos_term h _) uv lt
      exact earlier_ne h (show k < m+3 by omega) ek
  · rw [empty] at pnew; simp at pnew

theorem H1_proof : H1 := by
  intro a h n p hp _ fresh d1 d2
  obtain ⟨shape, rs, t, ht, pt, t2, tfresh⟩ := joint_second_form h hp fresh d1 d2
  have R := sel_spec h n
  have S := sel_spec h (n+1)
  have x := first_factor_form h hp fresh d1
  generalize (selector_exists h n).choose = r at R x rs
  generalize (selector_exists h (n+1)).choose = s at S shape rs
  obtain ⟨r1, -, rd, -, rleg⟩ := R
  obtain ⟨s1, -, sd, -, sleg'⟩ := S
  have sd : s ∣ a (n+2) := sd
  have pr : ¬ p ∣ r := fun d => fresh (n+1) (by omega) (d.trans rd)
  have ps : ¬ p ∣ s := fun d => fresh (n+2) (by omega) (d.trans sd)
  have pos3 := pos_term h (n+3)
  have pos4 := pos_term h (n+4)
  have rad_dvd : ∀ z m : ℕ, (∀ q ∈ z.primeFactors, q ∣ m) → rad z ∣ m := fun z m hm =>
    Finset.prod_primes_dvd m (fun q hq => (Nat.prime_of_mem_primeFactors hq).prime) hm
  have dvd_rad : ∀ z q : ℕ, q ∈ z.primeFactors → q ∣ rad z := fun z q hq =>
    Finset.dvd_prod_of_mem (fun q => q) hq
  -- Step 1: the second selector is a genuine new prime.
  have sleg : s ∈ newPrimes (a (n+2)) (a (n+3)) := by
    rcases sleg' with mem | ⟨empty, srad⟩
    · exact mem
    · exfalso
      have empty : newPrimes (a (n+2)) (a (n+3)) = ∅ := empty
      have srad : s = rad (a (n+2)) := srad
      have sr : s ∣ r := by
        rw [srad]
        apply rad_dvd
        intro q hq
        have qp := Nat.prime_of_mem_primeFactors hq
        have qd : q ∣ a (n+3) := by
          by_contra nd
          have : q ∈ newPrimes (a (n+2)) (a (n+3)) := Finset.mem_filter.mpr ⟨hq, nd⟩
          rw [empty] at this; simp at this
        rw [x] at qd
        rcases qp.dvd_mul.mp qd with h1 | h2
        · exact h1
        · have e := (Nat.prime_dvd_prime_iff_eq qp hp).mp h2
          exact False.elim (fresh (n+2) (by omega) (by rw [← e]; exact Nat.dvd_of_mem_primeFactors hq))
      rcases rleg with mem | ⟨empty', rrad⟩
      · have rp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp mem).1
        rcases (Nat.dvd_prime rp).mp sr with e | e
        · omega
        · exact rs e.symm
      · have rs' : r ∣ s := by
          rw [rrad, srad]
          apply rad_dvd
          intro q hq
          apply dvd_rad
          have qp := Nat.prime_of_mem_primeFactors hq
          have qd : q ∣ a (n+2) := by
            by_contra nd
            have : q ∈ newPrimes (a (n+1)) (a (n+2)) := Finset.mem_filter.mpr ⟨hq, nd⟩
            rw [empty'] at this; simp at this
          exact qp.mem_primeFactors qd (pos_term h _).ne'
        exact rs (Nat.dvd_antisymm rs' sr)
  have sp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp sleg).1
  have snd : ¬ s ∣ a (n+3) := (Finset.mem_filter.mp sleg).2
  have snr : ¬ s ∣ r := fun d => snd (by rw [x]; exact d.trans (dvd_mul_right r p))
  have spne : s ≠ p := fun e => ps (dvd_of_eq e.symm)
  have t4 : ¬ t ∣ a (n+4) := by
    rw [shape]; intro d
    rcases ht.dvd_mul.mp d with d | d
    · exact tfresh (n+2) (by omega) (d.trans sd)
    · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp d; omega
  have r1' : p < r*p := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right r1 hp.pos
  have s1' : p < s*p := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right s1 hp.pos
  by_cases d5 : p ∣ a (n+5)
  swap
  · -- Sub-case I: p is a new prime two steps after its second multiple.
    refine ⟨n+6, by omega, ?_⟩
    apply hit_prime h (m := n+3)
    · exact Finset.mem_filter.mpr ⟨hp.mem_primeFactors d2 pos4.ne', d5⟩
    · intro k hk e
      have pd : p ∣ a k := dvd_of_eq e.symm
      rcases (show k ≤ n+2 ∨ k = n+3 ∨ k = n+4 ∨ k = n+5 by omega) with c | c | c | c
      · exact fresh k c pd
      · subst c; omega
      · subst c; omega
      · subst c; exact d5 pd
    · intro u mem up v hv uv lt
      have hu := Finset.mem_filter.mp mem
      have upr := Nat.prime_of_mem_primeFactors hu.1
      have ud : u ∣ a (n+4) := Nat.dvd_of_mem_primeFactors hu.1
      rw [shape] at ud
      have us : u = s := by
        rcases upr.dvd_mul.mp ud with d | d
        · exact (Nat.prime_dvd_prime_iff_eq upr sp').mp d
        · exact False.elim (up ((Nat.prime_dvd_prime_iff_eq upr hp).mp d))
      rw [us] at uv
      obtain ⟨k, hk, ek⟩ := smaller_seen h (n := n+1) (Or.inl sleg) hv uv
        (by have : a (n+1+3) = s*p := shape
            omega)
      exact ⟨k, by omega, ek⟩
  · -- Sub-case II: a third consecutive multiple of p.
    have rule2 := h.2.2.2 (n+2)
    have hq : ∃ q, q ∈ newPrimes (a (n+3)) (a (n+4)) ∧ q ∣ a (n+5) := by
      rcases rule2.1.2.2 with ⟨q, mem, qd⟩ | ⟨empty, _⟩
      · exact ⟨q, mem, qd⟩
      · exfalso
        have empty : newPrimes (a (n+3)) (a (n+4)) = ∅ := empty
        have q0p := Nat.minFac_prime (show r ≠ 1 by omega)
        have q0r := Nat.minFac_dvd r
        have : r.minFac ∈ newPrimes (a (n+3)) (a (n+4)) := by
          refine Finset.mem_filter.mpr ⟨q0p.mem_primeFactors
            (by rw [x]; exact q0r.trans (dvd_mul_right r p)) pos3.ne', ?_⟩
          rw [shape]; intro d
          rcases q0p.dvd_mul.mp d with d | d
          · have e := (Nat.prime_dvd_prime_iff_eq q0p sp').mp d
            exact snr (by rw [← e]; exact q0r)
          · have e := (Nat.prime_dvd_prime_iff_eq q0p hp).mp d
            exact pr (by rw [← e]; exact q0r)
        rw [empty] at this; simp at this
    obtain ⟨q, qmem, qd⟩ := hq
    have hqm := Finset.mem_filter.mp qmem
    have qp := Nat.prime_of_mem_primeFactors hqm.1
    have qd3 : q ∣ a (n+3) := Nat.dvd_of_mem_primeFactors hqm.1
    have qn4 : ¬ q ∣ a (n+4) := hqm.2
    have qnp : q ≠ p := by
      intro e; apply qn4; rw [shape, e]; exact dvd_mul_left p s
    have qr : q ∣ r := by
      rw [x] at qd3
      rcases qp.dvd_mul.mp qd3 with d | d
      · exact d
      · exact False.elim (qnp ((Nat.prime_dvd_prime_iff_eq qp hp).mp d))
    have pq : ¬ p ∣ q := fun d => qnp ((Nat.prime_dvd_prime_iff_eq hp qp).mp d).symm
    have tq : ¬ t ∣ q := fun d => tfresh (n+1) (by omega) (d.trans (qr.trans rd))
    have qs : q ≠ s := fun e => snr (by rw [← e]; exact qr)
    have un5 : ∀ k ≤ n+2+2, a k ≠ q*t := by
      intro k hk e
      have td : t ∣ a k := by rw [e]; exact dvd_mul_left t q
      rcases (show k ≤ n+3 ∨ k = n+4 by omega) with c | c
      · exact tfresh k c td
      · subst c; exact t4 td
    have cap5 : a (n+5) ≤ q*t :=
      rule2.2 ⟨Nat.mul_pos qp.pos ht.pos, un5, Or.inl ⟨q, qmem, dvd_mul_right q t⟩⟩
    have y5 : a (n+5) = q*p := fresh_bound hp pq qd d5 (pos_term h _)
      (lt_of_le_of_lt cap5 (Nat.mul_lt_mul_of_pos_left t2 qp.pos))
    have q1' : p < q*p := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right qp.one_lt hp.pos
    have smem : s ∈ newPrimes (a (n+4)) (a (n+5)) := by
      refine Finset.mem_filter.mpr ⟨sp'.mem_primeFactors
        (by rw [shape]; exact dvd_mul_right s p) pos4.ne', ?_⟩
      rw [y5]; intro d
      rcases sp'.dvd_mul.mp d with d | d
      · exact qs ((Nat.prime_dvd_prime_iff_eq sp' qp).mp d).symm
      · exact spne ((Nat.prime_dvd_prime_iff_eq sp' hp).mp d)
    have t5 : ¬ t ∣ a (n+5) := by
      rw [y5]; intro d
      rcases ht.dvd_mul.mp d with d | d
      · exact tq d
      · have := (Nat.prime_dvd_prime_iff_eq ht hp).mp d; omega
    have d6 : ¬ p ∣ a (n+6) := by
      intro d6
      have rule3 := h.2.2.2 (n+3)
      have un : ∀ k ≤ n+3+2, a k ≠ s*t := by
        intro k hk e
        have td : t ∣ a k := by rw [e]; exact dvd_mul_left t s
        rcases (show k ≤ n+3 ∨ k = n+4 ∨ k = n+5 by omega) with c | c | c
        · exact tfresh k c td
        · subst c; exact t4 td
        · subst c; exact t5 td
      have cap6 : a (n+6) ≤ s*t :=
        rule3.2 ⟨Nat.mul_pos sp'.pos ht.pos, un, Or.inl ⟨s, smem, dvd_mul_right s t⟩⟩
      have sd6 : s ∣ a (n+6) := by
        rcases rule3.1.2.2 with ⟨u, mem, ud⟩ | ⟨empty, _⟩
        · have hu := Finset.mem_filter.mp mem
          have upr := Nat.prime_of_mem_primeFactors hu.1
          have ud4 : u ∣ a (n+4) := Nat.dvd_of_mem_primeFactors hu.1
          have un5 : ¬ u ∣ a (n+5) := hu.2
          rw [shape] at ud4
          rcases upr.dvd_mul.mp ud4 with d | d
          · have e := (Nat.prime_dvd_prime_iff_eq upr sp').mp d
            rw [← e]; exact ud
          · have e := (Nat.prime_dvd_prime_iff_eq upr hp).mp d
            exact False.elim (un5 (by rw [y5, e]; exact dvd_mul_left p q))
        · have empty : newPrimes (a (n+4)) (a (n+5)) = ∅ := empty
          rw [empty] at smem; simp at smem
      have y6 : a (n+6) = s*p := fresh_bound hp ps sd6 d6 (pos_term h _)
        (lt_of_le_of_lt cap6 (Nat.mul_lt_mul_of_pos_left t2 sp'.pos))
      exact earlier_ne h (show n+4 < n+6 by omega) (by rw [shape, y6])
    refine ⟨n+7, le_rfl, ?_⟩
    apply hit_prime h (m := n+4)
    · exact Finset.mem_filter.mpr ⟨hp.mem_primeFactors d5 (pos_term h _).ne', d6⟩
    · intro k hk e
      have pd : p ∣ a k := dvd_of_eq e.symm
      rcases (show k ≤ n+2 ∨ k = n+3 ∨ k = n+4 ∨ k = n+5 ∨ k = n+6 by omega) with c | c | c | c | c
      · exact fresh k c pd
      · subst c; omega
      · subst c; omega
      · subst c; omega
      · subst c; exact d6 pd
    · intro u mem up v hv uv lt
      have hu := Finset.mem_filter.mp mem
      have upr := Nat.prime_of_mem_primeFactors hu.1
      have ud : u ∣ a (n+5) := Nat.dvd_of_mem_primeFactors hu.1
      rw [y5] at ud
      have uq : u = q := by
        rcases upr.dvd_mul.mp ud with d | d
        · exact (Nat.prime_dvd_prime_iff_eq upr qp).mp d
        · exact False.elim (up ((Nat.prime_dvd_prime_iff_eq upr hp).mp d))
      rw [uq] at uv
      obtain ⟨k, hk, ek⟩ := smaller_seen h (n := n+2) (Or.inl qmem) hv uv
        (by have : a (n+2+3) = q*p := y5
            omega)
      exact ⟨k, by omega, ek⟩

end OMAW_a357992_H2R1H1

theorem OMA.solution : OMA.R_oeis_a357992_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a357992_R2_H2_R1.H1
  exact OMAW_a357992_H2R1H1.H1_proof
