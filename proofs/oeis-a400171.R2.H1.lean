import OMAReductions.R_oeis_a400171_R2
import Mathlib

/-!
# Step `oeis-a400171.R2.H1` — proof file

Assembly of the step from the two merged halves `proofs/oeis-a400171.R2.H1.R1.H1.lean` and
`proofs/oeis-a400171.R2.H1.R1.H2.lean` (reduction `reductions/oeis-a400171.R2.H1.R1.lean`), which
split the sparse range into the prime-power case and the squarefree case with at most three prime
factors.  Those two modules each declare the root name `OMA.solution`, so they cannot be imported
together, and only the parent reduction module may be imported here; their content is therefore
restated below under private namespaces, and the step is assembled with the same case split.
-/

namespace OMA.AssetA400171

open OMA.S_oeis_a400171

/-- The prime-power half of the sparse range (statement of `R2.H1.R1.H1`). -/
def SparsePP : Prop :=
  ∀ k : ℕ, 1 < k → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k → IsPrimePow k →
    k ∈ ({2, 10, 15} : Finset ℕ) ∧ arithmeticDerivative k / primorialLog k = 1 ∧ Squarefree k

theorem AD_pp (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    arithmeticDerivative (p ^ e) = e * p ^ (e - 1) := by
  unfold arithmeticDerivative
  rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.sum_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]
  congr 1
  rw [show p ^ e / p = p ^ e / p ^ 1 by rw [pow_one], Nat.pow_div he hp.pos]

theorem PL_pp (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    primorialLog (p ^ e) = e * primorial (p - 1) := by
  unfold primorialLog
  rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.sum_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

/-- For `k = p^e` the criterion reads `primorial (p-1) ∣ p^(e-1)`; an odd `p` puts `2` on the
left, so `p = 2`, and `e < p` forces `k = 2`. -/
theorem H1_holds : SparsePP := by
  intro k hk hcap hd hpp
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
  have hep : e < p := by
    by_contra h
    push Not at h
    exact hcap p hp (Nat.pow_dvd_pow p h)
  rw [AD_pp p e hp he, PL_pp p e hp he] at hd
  have hd' : primorial (p - 1) ∣ p ^ (e - 1) := (Nat.mul_dvd_mul_iff_left he).mp hd
  have hp2 : p = 2 := by
    by_contra hne
    have h2p : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hne)
    have h2 : 2 ∣ primorial (p - 1) := by
      unfold primorial
      apply Finset.dvd_prod_of_mem
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, Nat.prime_two⟩
    have h3 := Nat.prime_two.dvd_of_dvd_pow (h2.trans hd')
    have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h3
    omega
  subst hp2
  have he1 : e = 1 := by omega
  subst he1
  refine ⟨by decide, ?_, Nat.prime_two.squarefree⟩
  rw [AD_pp 2 1 Nat.prime_two he, PL_pp 2 1 Nat.prime_two he]
  decide

end OMA.AssetA400171

namespace OMA.AssetA400171H2

open OMA.S_oeis_a400171

/-- The squarefree half of the sparse range (statement of `R2.H1.R1.H2`). -/
def SparseSF : Prop :=
  ∀ k : ℕ, 1 < k → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k → Squarefree k → k.primeFactors.card ≤ 3 →
    k ∈ ({2, 10, 15} : Finset ℕ) ∧ arithmeticDerivative k / primorialLog k = 1 ∧ Squarefree k

theorem growth : ∀ n, 11 ≤ n → 3 * (n + 1) ^ 2 < primorial n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hsmall : n ≤ 23
    · have h11 : primorial 11 = 2310 := by decide +kernel
      have hmono := primorial_mono hn
      have hsq : (n + 1) ^ 2 ≤ 24 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at hsq
      omega
    · obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
      have hih := ih (n / 2) (by omega) (by omega)
      have hdvd : primorial (n / 2) * p ∣ primorial n := by
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
        · apply Nat.Coprime.symm
          apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
          intro h
          have := hp.dvd_primorial_iff.mp h
          omega
        · exact primorial_dvd_primorial (by omega)
        · exact hp.dvd_primorial_iff.mpr (by omega)
      have hle := Nat.le_of_dvd (primorial_pos n) hdvd
      have h1 : 3 * (n / 2 + 1) ^ 2 * (n / 2 + 1) ≤ primorial (n / 2) * p :=
        Nat.mul_le_mul hih.le (by omega)
      have h3 : (n + 1) ^ 2 ≤ (2 * (n / 2 + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h4 : (n / 2 + 1) ^ 2 * 4 ≤ (n / 2 + 1) ^ 2 * (n / 2 + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h5 : 3 * (n / 2 + 1) ^ 2 * (n / 2 + 1) < primorial n := by
        have hstrict : 3 * (n / 2 + 1) ^ 2 * (n / 2 + 1) < primorial (n / 2) * p := by
          calc 3 * (n / 2 + 1) ^ 2 * (n / 2 + 1) < primorial (n / 2) * (n / 2 + 1) :=
                Nat.mul_lt_mul_of_pos_right hih (by omega)
            _ ≤ primorial (n / 2) * p := Nat.mul_le_mul_left _ (by omega)
        omega
      nlinarith [h3, h4, h5]

theorem fin_check : ∀ F ∈ ({2, 3, 5, 7, 11} : Finset ℕ).powerset, F.Nonempty → F.card ≤ 3 →
    (∑ p ∈ F, primorial (p - 1)) ∣ (∑ p ∈ F, (∏ q ∈ F, q) / p) →
    (∏ q ∈ F, q) ∈ ({2, 10, 15} : Finset ℕ) ∧
      (∑ p ∈ F, (∏ q ∈ F, q) / p) / (∑ p ∈ F, primorial (p - 1)) = 1 := by
  decide +kernel

theorem H2_holds : SparseSF := by
  intro k hk1 _hpp hdvd hsq hcard
  have hk0 : k ≠ 0 := by omega
  have hprod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hsq
  have hfac : ∀ p ∈ k.primeFactors, k.factorization p = 1 := by
    intro p hp
    have h1 : k.factorization p ≤ 1 := hsq.natFactorization_le_one p
    have h2 : 0 < k.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk0 (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hD : arithmeticDerivative k = ∑ p ∈ k.primeFactors, k / p := by
    unfold arithmeticDerivative
    exact Finset.sum_congr rfl (fun p hp => by rw [hfac p hp, one_mul])
  have hL : primorialLog k = ∑ p ∈ k.primeFactors, primorial (p - 1) := by
    unfold primorialLog
    exact Finset.sum_congr rfl (fun p hp => by rw [hfac p hp, one_mul])
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hk1
  rw [hD, hL] at hdvd
  have hsmall : ∀ p ∈ k.primeFactors, p ≤ 11 := by
    intro p hp
    by_contra hp12
    set r := k.primeFactors.max' hne with hr
    have hrF : r ∈ k.primeFactors := Finset.max'_mem _ _
    have hpr : p ≤ r := Finset.le_max' _ p hp
    have hrge : ∀ q ∈ k.primeFactors, q ≤ r := fun q hq => Finset.le_max' _ q hq
    have hterm : ∀ q ∈ k.primeFactors, k / q ≤ r ^ 2 := by
      intro q hq
      have hmul := Finset.mul_prod_erase k.primeFactors (fun x => x) hq
      rw [hprod] at hmul
      have hq0 : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
      have hdiv : k / q = ∏ x ∈ k.primeFactors.erase q, x := by
        have h := Nat.mul_div_cancel_left (∏ x ∈ k.primeFactors.erase q, x) hq0
        rw [hmul] at h
        exact h
      rw [hdiv]
      calc ∏ x ∈ k.primeFactors.erase q, x ≤ r ^ (k.primeFactors.erase q).card :=
            Finset.prod_le_pow_card _ _ _ (fun x hx => hrge x (Finset.mem_of_mem_erase hx))
        _ ≤ r ^ 2 := Nat.pow_le_pow_right (by omega)
            (by rw [Finset.card_erase_of_mem hq]; omega)
    have hDle : ∑ q ∈ k.primeFactors, k / q ≤ 3 * r ^ 2 := by
      calc ∑ q ∈ k.primeFactors, k / q ≤ k.primeFactors.card * r ^ 2 := by
            have := Finset.sum_le_card_nsmul k.primeFactors (fun q => k / q) (r ^ 2) hterm
            simpa using this
        _ ≤ 3 * r ^ 2 := Nat.mul_le_mul_right _ hcard
    have hDpos : 0 < ∑ q ∈ k.primeFactors, k / q := by
      have h1 : k / r ≤ ∑ q ∈ k.primeFactors, k / q :=
        Finset.single_le_sum (f := fun q => k / q) (fun _ _ => Nat.zero_le _) hrF
      have hr0 : 0 < k / r := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hrF))
        (Nat.prime_of_mem_primeFactors hrF).pos
      omega
    have hLle := Nat.le_of_dvd hDpos hdvd
    have hrL : primorial (r - 1) ≤ ∑ q ∈ k.primeFactors, primorial (q - 1) :=
      Finset.single_le_sum (f := fun q => primorial (q - 1)) (fun _ _ => Nat.zero_le _) hrF
    have hg := growth (r - 1) (by omega)
    rw [show r - 1 + 1 = r by omega] at hg
    omega
  have hsub : k.primeFactors ∈ ({2, 3, 5, 7, 11} : Finset ℕ).powerset := by
    rw [Finset.mem_powerset]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle := hsmall p hp
    clear hp
    revert hpp
    interval_cases p <;> decide
  obtain ⟨h1, h2⟩ := fin_check _ hsub hne hcard (by rw [hprod]; exact hdvd)
  rw [hprod] at h1 h2
  exact ⟨h1, by rw [hD, hL]; exact h2, hsq⟩

end OMA.AssetA400171H2

/-- Case split of `R2.H1.R1.main`: prime powers and small squarefree numbers. -/
theorem OMA.solution : OMA.R_oeis_a400171_R2.H1 := by
  intro k hk hcap hd h
  rcases h with hp | ⟨hs, hc⟩
  · exact OMA.AssetA400171.H1_holds k hk hcap hd hp
  · exact OMA.AssetA400171H2.H2_holds k hk hcap hd hs hc
