import OMAReductions.R_oeis_a247834_R1

/-! The larger candidate 45 rules out 27 as a maximum of class two. -/

open OMA.S_oeis_a247834

private theorem primesFromThree (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 6) :
    (Nat.primesLE n).filter (fun p => 3 ≤ p) = ({3, 5} : Finset ℕ) := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hle, hp⟩, hge⟩
    have hup := hle.trans hu
    interval_cases p <;> norm_num at *
  · rintro (rfl | rfl) <;> exact ⟨⟨by omega, by norm_num⟩, by decide⟩

private theorem notSemiprime45 : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 45 = p * q := by
  have ordered (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
      (hprod : 45 = p * q) : False := by
    have hsquare : p * p ≤ 45 := hprod ▸ Nat.mul_le_mul_left p hpq
    have hbound : p ≤ 6 := by nlinarith
    have hposs : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hlow := hp.two_le
      interval_cases p <;> norm_num at *
    rcases hposs with rfl | rfl | rfl
    · omega
    · have : q = 15 := by omega
      subst q
      norm_num at hq
    · have : q = 9 := by omega
      subst q
      norm_num at hq
  rintro ⟨p, q, hp, hq, hprod⟩
  rcases le_total p q with hpq | hqp
  · exact ordered p q hp hq hpq hprod
  · exact ordered q p hq hp hqp (by simpa only [mul_comm] using hprod)

private theorem fortyFive : 45 ∈ candidates 2 := by
  have hmin : (45 : ℕ).minFac = 3 := by norm_num
  have hroot : (45 : ℕ).sqrt = 6 := by decide +kernel
  refine ⟨by decide, by norm_num, ?_, ?_, notSemiprime45⟩
  · rw [hmin, hroot]
    decide
  · rw [hmin, hroot, primesFromThree 6 (by decide) (by decide)]
    decide

theorem OMA.solution : OMA.R_oeis_a247834_R1.H1 := by
  intro p _ h
  rintro rfl
  change occurs 27 at h
  obtain ⟨k, _, hg⟩ := h
  have hmin : (27 : ℕ).minFac = 3 := by norm_num
  have hroot : (27 : ℕ).sqrt = 5 := by decide +kernel
  have hk : ((Nat.primesLE (27 : ℕ).sqrt).filter (fun p => (27 : ℕ).minFac ≤ p)).card = k :=
    hg.1.2.2.2.1
  rw [hmin, hroot, primesFromThree 5 (by decide) (by decide)] at hk
  have hcard : ({3, 5} : Finset ℕ).card = 2 := by decide
  have heq : k = 2 := hk.symm.trans hcard
  subst k
  exact (by decide : ¬ 45 ≤ 27) (hg.2 fortyFive)

