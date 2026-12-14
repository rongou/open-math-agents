import OMAStatements.S_mo_38411

open OMA.S_mo_38411

theorem OMA.solution : type_of% @OMA.S_mo_38411.main := by
  intro k n hn
  classical
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have prime_mem_of_dvd_prod : ∀ {p : ℕ}, p.Prime → ∀ {t : Finset ℕ},
      (∀ q ∈ t, q.Prime) → p ∣ ∏ q ∈ t, q → p ∈ t := by
    intro p hp t
    induction t using Finset.induction_on with
    | empty =>
        intro ht hdiv
        have hp1 : p = 1 := Nat.dvd_one.mp (by simpa using hdiv)
        exact (hp.ne_one hp1).elim
    | @insert a t ha ih =>
        intro ht hdiv
        rw [Finset.prod_insert ha] at hdiv
        have hpa : a.Prime := ht a (by simp)
        have hpt : ∀ q ∈ t, q.Prime := by
          intro q hq
          exact ht q (by simp [hq])
        rcases hp.dvd_mul.mp hdiv with hpa_dvd | hpt_dvd
        · have hEq : p = a := (Nat.prime_dvd_prime_iff_eq hp hpa).mp hpa_dvd
          simp [hEq]
        · exact Finset.mem_insert_of_mem (ih hpt hpt_dvd)
  have prod_inj : ∀ {s t : Finset ℕ},
      (∀ p ∈ s, p.Prime) → (∀ p ∈ t, p.Prime) →
      (∏ p ∈ s, p) = (∏ p ∈ t, p) → s = t := by
    intro s t hs ht hprod
    ext p
    constructor
    · intro hps
      apply prime_mem_of_dvd_prod (hs p hps) ht
      rw [← hprod]
      exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hps
    · intro hpt
      apply prime_mem_of_dvd_prod (ht p hpt) hs
      rw [hprod]
      exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hpt
  have prod_dvd : ∀ {s : Finset ℕ}, s ⊆ n.primeFactors →
      (∏ p ∈ s, p) ∣ n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro hs
        simp
    | @insert p s hps ih =>
        intro hsub
        have hp_mem : p ∈ n.primeFactors := hsub (by simp)
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
        have hs_sub : s ⊆ n.primeFactors := by
          intro q hq
          exact hsub (by simp [hq])
        have hs_prime : ∀ q ∈ s, q.Prime := by
          intro q hq
          exact Nat.prime_of_mem_primeFactors (hs_sub hq)
        have hs_dvd : (∏ q ∈ s, q) ∣ n := ih hs_sub
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          apply hp_prime.coprime_iff_not_dvd.mpr
          intro hp_dvd_prod
          exact hps (prime_mem_of_dvd_prod hp_prime hs_prime hp_dvd_prod)
        rw [Finset.prod_insert hps]
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd
  have hP : ∀ d ∈ n.divisors.filter (fun d => lam k d = 1),
      ∃ s : Finset ℕ, s.card = k ∧ (∀ p ∈ s, p.Prime) ∧ ∏ p ∈ s, p = d := by
    intro d hd
    have hlam : lam k d = 1 := (Finset.mem_filter.mp hd).2
    by_contra h
    simp [lam, h] at hlam
  have hsum :
      (∑ d ∈ n.divisors, lam k d) =
        ∑ d ∈ n.divisors.filter (fun d => lam k d = 1), 1 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : ∃ s : Finset ℕ,
        s.card = k ∧ (∀ p ∈ s, p.Prime) ∧ ∏ p ∈ s, p = d
    · simp [lam, h]
    · simp [lam, h]
  have hbij :
      (∑ d ∈ n.divisors.filter (fun d => lam k d = 1), (1 : ℕ)) =
        ∑ s ∈ n.primeFactors.powersetCard k, (1 : ℕ) := by
    refine Finset.sum_bij (fun d hd => (hP d hd).choose) ?_ ?_ ?_ ?_
    · intro d hd
      have hdspec := (hP d hd).choose_spec
      have hddiv : d ∣ n :=
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro p hp
        have hpprime : p.Prime := hdspec.2.1 p hp
        have hpd : p ∣ d := by
          rw [← hdspec.2.2]
          exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
        exact Nat.mem_primeFactors.mpr ⟨hpprime, hpd.trans hddiv, hn0⟩
      · exact hdspec.1
    · intro a ha b hb hab
      have has := (hP a ha).choose_spec
      have hbs := (hP b hb).choose_spec
      calc
        a = ∏ p ∈ (hP a ha).choose, p := has.2.2.symm
        _ = ∏ p ∈ (hP b hb).choose, p := by rw [hab]
        _ = b := hbs.2.2
    · intro s hs
      have hss := Finset.mem_powersetCard.mp hs
      have hspr : ∀ p ∈ s, p.Prime := by
        intro p hp
        exact Nat.prime_of_mem_primeFactors (hss.1 hp)
      have hsdvd : (∏ p ∈ s, p) ∣ n := prod_dvd hss.1
      have hPprod : ∃ t : Finset ℕ, t.card = k ∧ (∀ p ∈ t, p.Prime) ∧
          ∏ p ∈ t, p = ∏ p ∈ s, p :=
        ⟨s, hss.2, hspr, rfl⟩
      have hdmem : (∏ p ∈ s, p) ∈
          n.divisors.filter (fun d => lam k d = 1) := by
        apply Finset.mem_filter.mpr
        constructor
        · exact Nat.mem_divisors.mpr ⟨hsdvd, hn0⟩
        · simp [lam, hPprod]
      refine ⟨∏ p ∈ s, p, hdmem, ?_⟩
      have ht := (hP (∏ p ∈ s, p) hdmem).choose_spec
      exact prod_inj ht.2.1 hspr ht.2.2
    · intro d hd
      rfl
  calc
    (∑ d ∈ n.divisors, lam k d) =
        ∑ d ∈ n.divisors.filter (fun d => lam k d = 1), 1 := hsum
    _ = ∑ s ∈ n.primeFactors.powersetCard k, (1 : ℕ) := hbij
    _ = (n.primeFactors.card).choose k := by
      simp [Finset.card_powersetCard]
