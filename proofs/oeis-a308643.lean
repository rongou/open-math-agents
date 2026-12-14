import OMAStatements.S_oeis_a308643

open OMA.S_oeis_a308643

private theorem third_eq (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    third p q + p + q = p * q := by
  have hm : 1 ≤ (p - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  unfold third
  zify [show 1 ≤ p by omega, show 1 ≤ q by omega, hm]
  ring

private theorem distinct_bounds (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (h : p ≠ q) : p < third p q ∧ q < third p q := by
  have he := third_eq p q hp hq
  have ha : 3 ≤ (p : ℤ) := by exact_mod_cast hp
  have hb : 3 ≤ (q : ℤ) := by exact_mod_cast hq
  have hc : 6 < (p : ℤ) + q := by omega
  have hd : 0 ≤ ((p : ℤ) - 3) * ((q : ℤ) - 3) := by positivity
  zify at he ⊢
  constructor <;> nlinarith

private theorem prime_coprime {a b : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a ≠ b) : a.Coprime b := by
  apply ha.coprime_iff_not_dvd.mpr
  intro h
  exact hab ((hb.dvd_iff_eq ha.ne_one).mp h).symm

private theorem term_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (hr : (third p q).Prime) : IsTerm (p * q * third p q) := by
  let r := third p q
  change r.Prime at hr
  change IsTerm (p * q * r)
  have hp3 := hp.odd_iff.mp hop
  have hq3 := hq.odd_iff.mp hoq
  have ⟨hpr, hqr⟩ := distinct_bounds p q hp3 hq3 hne
  change p < r at hpr
  change q < r at hqr
  have he : r + p + q = p * q := third_eq p q hp3 hq3
  have hor : Odd r := hr.odd_of_ne_two (by omega)
  have hc := prime_coprime hp hq hne
  have hcr : (p * q).Coprime r := Nat.coprime_mul_iff_left.mpr
    ⟨prime_coprime hp hr hpr.ne, prime_coprime hq hr hqr.ne⟩
  have hpos : 1 < p * q := by nlinarith
  refine ⟨(hop.mul hoq).mul hor, ?_, ?_, ?_, ?_⟩
  · exact (Nat.squarefree_mul hcr).mpr
      ⟨(Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
  · nlinarith [hr.two_le]
  · exact Nat.not_prime_mul (by omega) hr.ne_one
  · rw [Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors,
      hq.primeFactors, hr.primeFactors]
    have hf : ({p} ∪ {q} ∪ {r} : Finset ℕ) = {p, q, r} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    rw [hf]
    rw [Finset.sum_insert (by simp [hne, hpr.ne]),
      Finset.sum_insert (by simp [hqr.ne]), Finset.sum_singleton]
    have hh : p + (q + r) = p * q := by omega
    rw [hh]
    exact dvd_mul_right _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a308643.main := by
  refine ⟨term_of_primes, ?_⟩
  intro hd p hp hop
  have hp3 := hp.odd_iff.mp hop
  let a : Fin 2 → ℕ := fun i => if i = 0 then 1 else p - 1
  let b : Fin 2 → ℤ := fun i => if i = 0 then 0 else -(p : ℤ)
  have ha : ∀ i, 0 < a i := by
    intro i
    fin_cases i <;> simp [a] <;> omega
  have hb : ∀ l : ℕ, l.Prime → ∃ x : ℕ, ∀ i,
      ¬ (l : ℤ) ∣ (a i : ℤ) * (x : ℤ) + b i := by
    intro l hl
    have hn : ¬ (l : ℤ) ∣ (1 : ℤ) := by
      intro h
      have h' : l ∣ 1 := Int.natCast_dvd_natCast.mp h
      exact hl.ne_one (Nat.dvd_one.mp h')
    refine ⟨1, ?_⟩
    intro i
    fin_cases i
    · simpa [a, b] using hn
    · have he : (a 1 : ℤ) * (1 : ℤ) + b 1 = -1 := by
        simp [a, b, Nat.cast_sub (show 1 ≤ p by omega)]
        ring
      change ¬ (l : ℤ) ∣ (a 1 : ℤ) * (1 : ℤ) + b 1
      rw [he, Int.dvd_neg]
      exact hn
  have hi := hd 2 a b ha hb
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro B
  obtain ⟨q, hq, hbig⟩ := not_bddAbove_iff.mp hi.not_bddAbove (max B (p + 2))
  have hB : B < q := lt_of_le_of_lt (le_max_left _ _) hbig
  have hpq : p + 2 < q := lt_of_le_of_lt (le_max_right _ _) hbig
  have hq3 : 3 ≤ q := by omega
  change ∀ i, (((a i : ℤ) * (q : ℤ) + b i).toNat).Prime at hq
  have hqp : q.Prime := by simpa [a, b] using hq 0
  have he := third_eq p q hp3 hq3
  have he' : (a 1 : ℤ) * (q : ℤ) + b 1 = (third p q : ℤ) := by
    simp [a, b, Nat.cast_sub (show 1 ≤ p by omega)]
    zify at he
    linarith
  have hr : (third p q).Prime := by
    have h := hq 1
    rw [he'] at h
    simpa using h
  have hoq := hqp.odd_iff.mpr hq3
  have hne : p ≠ q := by omega
  refine ⟨p * q * third p q, ⟨q, hqp, hoq, hne, hr, rfl,
    term_of_primes p q hp hqp hop hoq hne hr⟩, ?_⟩
  have hv : q ≤ p * q := by nlinarith
  have hw : p * q ≤ p * q * third p q := by nlinarith [hr.two_le]
  omega
