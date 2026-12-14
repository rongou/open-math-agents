import OMAReductions.R_oeis_a064114_R1_H1_R1

namespace OMA.A064114Step

open OMA.S_oeis_a064114

-- The next three lemmas are adapted from proofs/oeis-a063719.lean (same definition of usigma).
theorem usigma_eq (x : ℕ) :
    usigma x = ∑ d ∈ x.divisors, if Nat.Coprime d (x / d) then d else 0 :=
  Finset.sum_filter _ _

theorem usigma_mul {m n : ℕ} (h : m.Coprime n) : usigma (m * n) = usigma m * usigma n := by
  rw [usigma_eq, usigma_eq, usigma_eq, Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image (fun p hp q hq hpq => h.mul_injOn_divisors hp hq hpq), Finset.sum_product,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
  have ha' := Nat.dvd_of_mem_divisors ha
  have hb' := Nat.dvd_of_mem_divisors hb
  simp only
  rw [← Nat.div_mul_div_comm ha' hb']
  have c1 : Nat.Coprime a (n / b) :=
    (h.coprime_dvd_left ha').coprime_dvd_right (Nat.div_dvd_of_dvd hb')
  have c2 : Nat.Coprime b (m / a) :=
    (h.symm.coprime_dvd_left hb').coprime_dvd_right (Nat.div_dvd_of_dvd ha')
  have key : Nat.Coprime (a * b) (m / a * (n / b)) ↔
      Nat.Coprime a (m / a) ∧ Nat.Coprime b (n / b) := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    tauto
  rw [if_congr key rfl rfl, ite_zero_mul_ite_zero]

theorem usigma_prime_pow (q f : ℕ) (hq : q.Prime) (hf : 1 ≤ f) : usigma (q ^ f) = q ^ f + 1 := by
  have hlt : 1 < q ^ f := Nat.one_lt_pow (by omega) hq.one_lt
  have hset : (q ^ f).divisors.filter (fun d => Nat.Coprime d (q ^ f / d)) = {1, q ^ f} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors_prime_pow hq, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hc⟩
      rw [Nat.pow_div hi hq.pos] at hc
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · left; simp [h0]
      · right
        by_contra hne
        have hi' : i < f := lt_of_le_of_ne hi (fun h => hne (by rw [h]))
        have h1 : Nat.Coprime q q :=
          (hc.coprime_dvd_left (dvd_pow_self q hpos.ne')).coprime_dvd_right
            (dvd_pow_self q (by omega))
        exact hq.one_lt.ne' ((Nat.coprime_self q).1 h1)
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega, by simp⟩, by simp⟩
      · exact ⟨⟨f, le_rfl, rfl⟩, by simp [Nat.div_self (by omega : 0 < q ^ f)]⟩
  rw [usigma, unitaryDivisors, hset, Finset.sum_pair (by omega)]
  ring

theorem usigma_one : usigma 1 = 1 := by decide

/-- usigma of a product of pairwise coprime factors. -/
theorem usigma_prod (s : Finset ℕ) (g : ℕ → ℕ)
    (hc : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime (g p) (g q)) :
    usigma (∏ p ∈ s, g p) = ∏ p ∈ s, usigma (g p) := by
  induction s using Finset.induction_on with
  | empty => simp [usigma_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have cop : Nat.Coprime (g a) (∏ p ∈ s, g p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact hc a (Finset.mem_insert_self a s) q (Finset.mem_insert_of_mem hq)
        (fun h => ha (h ▸ hq))
    rw [usigma_mul cop, ih (fun p hp q hq hpq =>
      hc p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq)]

theorem usigma_factor {n : ℕ} (hn : n ≠ 0) :
    usigma n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [usigma_prod]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact usigma_prime_pow p _ hpp
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        (by rwa [Nat.support_factorization])))
  · intro p hp q hq hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)

theorem three_contra (a b c : ℕ) (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) :
    ¬ 2 * (a * (b * c)) < (a + 1) * ((b + 1) * (c + 1)) := by
  intro h
  have r : 105 * ((a + 1) * ((b + 1) * (c + 1))) ≤ 192 * (a * (b * c)) := by
    calc
      _ = (3 * (a + 1)) * ((5 * (b + 1)) * (7 * (c + 1))) := by ring
      _ ≤ (4 * a) * ((6 * b) * (8 * c)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  omega

theorem two_contra (a b : ℕ) (ha : 3 ≤ a) (hb : 5 ≤ b) :
    ¬ 2 * (a * b) < (a + 1) * (b + 1) := by
  intro h
  have r : 15 * ((a + 1) * (b + 1)) ≤ 24 * (a * b) := by
    calc
      _ = (3 * (a + 1)) * (5 * (b + 1)) := by ring
      _ ≤ (4 * a) * (6 * b) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  omega

theorem four_contra (a b c d : ℕ) (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) (hd : 11 ≤ d) :
    ¬ 2 * (a * (b * (c * d))) < (a + 1) * ((b + 1) * ((c + 1) * (d + 1))) := by
  intro h
  have r := OMA.R_oeis_a064114_R1_H1_R1.four_block_ratio a b c d ha hb hc hd
  have e1 : a * (b * (c * d)) = a * b * c * d := by ring
  have e2 : (a + 1) * ((b + 1) * ((c + 1) * (d + 1))) = (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
    ring
  rw [e1, e2] at h
  omega

theorem step : OMA.R_oeis_a064114_R1_H1_R1.H1 := by
  intro n hn odd ab card5
  have hn0 : n ≠ 0 := hn.ne'
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hginj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by have := hpos p hp; omega)
    have h2 : p ∣ q ^ n.factorization q := by
      have e : p ^ n.factorization p = q ^ n.factorization q := hpq
      rw [e] at h1; exact h1
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow h2)
  set B := n.primeFactors.image (fun p => p ^ n.factorization p) with hB
  have hprodB : n = ∏ x ∈ B, x := by
    rw [Finset.prod_image hginj]; exact Nat.prod_primeFactors_pow_factorization hn0
  have hsigB : usigma n = ∏ x ∈ B, (x + 1) := by
    rw [Finset.prod_image hginj]; exact usigma_factor hn0
  have hcardB : B.card = n.primeFactors.card := Finset.card_image_of_injOn hginj
  have hBodd : ∀ x ∈ B, x % 2 = 1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpo : Odd p := by
      rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd' with h | h
      · exact absurd (h ▸ hpn) odd
      · exact h
    exact Nat.odd_iff.mp (hpo.pow)
  have hBgt : ∀ x ∈ B, 1 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.one_lt_pow (by have := hpos p hp; omega) (Nat.prime_of_mem_primeFactors hp).one_lt
  have hBcop : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h => hxy (h ▸ rfl)
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  have hsorted : B.sort.Pairwise (· < ·) := (Finset.sortedLT_sort B).pairwise
  have hlen : B.sort.length ≤ 5 := by rw [Finset.length_sort, hcardB]; exact card5
  have hmem : ∀ x, x ∈ B.sort ↔ x ∈ B := fun x => Finset.mem_sort _
  have hprodL : n = (B.sort.map id).prod := by
    rw [hprodB]
    conv_lhs => rw [← Finset.sort_toFinset B (fun a b => a ≤ b)]
    exact List.prod_toFinset _ (Finset.sort_nodup B _)
  have hsigL : usigma n = (B.sort.map (· + 1)).prod := by
    rw [hsigB]
    conv_lhs => rw [← Finset.sort_toFinset B (fun a b => a ≤ b)]
    exact List.prod_toFinset _ (Finset.sort_nodup B _)
  have hLodd : ∀ x ∈ B.sort, x % 2 = 1 := fun x hx => hBodd x ((hmem x).1 hx)
  have hLgt : ∀ x ∈ B.sort, 1 < x := fun x hx => hBgt x ((hmem x).1 hx)
  have hLcop : B.sort.Pairwise Nat.Coprime := hsorted.imp_of_mem
    (fun ha hb hab => hBcop _ ((hmem _).1 ha) _ ((hmem _).1 hb) (ne_of_lt hab))
  unfold IsUnitaryAbundant at ab
  rw [hsigL] at ab
  rw [hprodL] at ab
  generalize B.sort = L at hsorted hlen hprodL hsigL hLodd hLgt hLcop ab
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, L⟩⟩⟩⟩⟩⟩
  · simp at ab
  · simp at ab hLgt
    omega
  · simp [List.pairwise_cons] at hprodL hsigL hLodd hLgt hsorted ab
    exact absurd ab (two_contra a b (by omega) (by omega))
  · simp [List.pairwise_cons] at hprodL hsigL hLodd hLgt hsorted ab
    exact absurd ab (three_contra a b c (by omega) (by omega) (by omega))
  · simp [List.pairwise_cons] at hprodL hsigL hLodd hLgt hsorted hLcop ab
    have hd : 11 ≤ d := by
      by_contra hd
      have h9 : d = 9 := by omega
      have h3 : a = 3 := by omega
      have := hLcop.1.2.2
      rw [h9, h3] at this
      exact absurd this (by decide)
    exact absurd ab (four_contra a b c d (by omega) (by omega) (by omega) hd)
  · simp [List.pairwise_cons] at hprodL hsigL hLodd hLgt hsorted
    refine ⟨a, b, c, d, e, ?_, by omega, by omega, by omega, by omega, by omega, ?_, hLcop, ?_⟩
    · rw [hprodL]; ring
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [hsigL]; ring
  · simp at hlen
    omega

end OMA.A064114Step

theorem OMA.solution : OMA.R_oeis_a064114_R1_H1_R1.H1 := by
  exact OMA.A064114Step.step
