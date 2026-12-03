import OMAStatements.S_oeis_a039650

open OMA.S_oeis_a039650
open Function Finset

namespace A039650Reverse

private theorem supported_pow_dvd {n q : ℕ} :
    q^n.factorization q ∣ n := Nat.ordProj_dvd n q

/-- An explicit common bound for all positive preimages of a bounded totient. -/
theorem preimage_le (n B : ℕ) (hn : 0 < n) (hB : n.totient ≤ B) :
    n ≤ (B+1)^(2*(B+1)) := by
  have hP (q) (hq : q ∈ n.primeFactors) : q ≤ B+1 ∧
      q^n.factorization q ≤ (B+1)^2 := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have he : 0 < n.factorization q :=
      hp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hq)
    have hd := Nat.totient_dvd_of_dvd (supported_pow_dvd (n:=n) (q:=q))
    have hloc : (q^n.factorization q).totient ≤ B :=
      (Nat.le_of_dvd (Nat.totient_pos.mpr hn) hd).trans hB
    rw [Nat.totient_prime_pow hp he] at hloc
    have hq' : 0 < q - 1 := by have := hp.two_le; omega
    have hpow : 0 < q ^ (n.factorization q-1) := pow_pos hp.pos _
    have hl : q ^ (n.factorization q-1) ≤ B :=
      (Nat.le_mul_of_pos_right _ hq').trans hloc
    have hqB : q - 1 ≤ B := (Nat.le_mul_of_pos_left _ hpow).trans hloc
    refine ⟨by have := hp.two_le; omega, ?_⟩
    rw [← Nat.sub_add_cancel (show 1 ≤ n.factorization q from he), pow_succ]
    have hpw : q ^ (n.factorization q - 1 + 1 - 1) ≤ B := by simpa using hl
    rw [pow_two]
    exact Nat.mul_le_mul (hpw.trans (Nat.le_succ B)) (by have := hp.two_le; omega)
  have hC : n.primeFactors.card ≤ B+1 := by
    calc
      _ ≤ (Finset.Icc 1 (B+1)).card := Finset.card_le_card fun q hq =>
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hq).pos, (hP q hq).1⟩
      _ = B+1 := by simp
  calc
    n = ∏ q ∈ n.primeFactors, q^n.factorization q := Nat.prod_primeFactors_pow_factorization hn.ne'
    _ ≤ ∏ _q ∈ n.primeFactors, (B+1)^2 := Finset.prod_le_prod' fun q hq => (hP q hq).2
    _ ≤ (B+1)^(2*(B+1)) := by
      rw [Finset.prod_const, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hC)

private theorem prime_fixed {p : ℕ} (hp : p.Prime) : phiPlusOne p = p := by
  simpa [phiPlusOne, Nat.totient_prime hp] using Nat.sub_add_cancel hp.pos

private theorem grow_for_composite {n : ℕ} (hn : 2 ≤ n) (h : ¬ n.Prime) :
    phiPlusOne n < n := by
  have hl := Nat.totient_lt n (by omega)
  have he : n.totient ≠ n - 1 := fun hh => h ((Nat.totient_eq_iff_prime (by omega)).mp hh)
  unfold phiPlusOne
  omega

private theorem first_hit_time_le (p n k : ℕ) (hn : 2 ≤ n) (h : (phiPlusOne^[k]) n = p)
    (hfirst : ∀ j < k, (phiPlusOne^[j]) n ≠ p) : k ≤ n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have hnot : ¬ n.Prime := by
      intro hp
      have hf : ∀ j, (phiPlusOne^[j]) n = n := by
        intro j
        induction j with
        | zero => rfl
        | succ j hh => rw [Function.iterate_succ_apply, prime_fixed hp, hh]
      rw [prime_fixed hp, hf] at h
      exact hfirst 0 (by omega) h
    have hm : 2 ≤ phiPlusOne n := by
      have := Nat.totient_pos.mpr (show 0 < n by omega)
      unfold phiPlusOne
      omega
    have hc := grow_for_composite hn hnot
    have hk : k ≤ phiPlusOne n := ih _ hm h (fun j hj => by
      rw [← Function.iterate_succ_apply]
      exact hfirst (j+1) (by omega))
    omega

/-- Odd first arrivals suffice, because all immediate inputs from n > 2 are odd. -/
private def OddDepthBound (p : ℕ) : Prop :=
  ∃ B : ℕ, ∀ n k : ℕ, Odd n → (phiPlusOne^[k]) n = p →
    (∀ j < k, (phiPlusOne^[j]) n ≠ p) → k ≤ B

private def sizeBound : ℕ → ℕ
  | B => (B+1)^(2*(B+1))

private theorem sizeBound_le {a b : ℕ} (h : a ≤ b) : sizeBound a ≤ sizeBound b := by
  unfold sizeBound
  calc
    (a+1)^(2*(a+1)) ≤ (b+1)^(2*(a+1)) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b+1)^(2*(b+1)) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem self_le_sizeBound (b : ℕ) : b ≤ sizeBound b := by
  unfold sizeBound
  calc
    b ≤ b+1 := Nat.le_succ b
    _ = (b+1)^1 := (pow_one _).symm
    _ ≤ (b+1)^(2*(b+1)) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem iterate_hit_le (p n k B : ℕ) (hn : 0 < n) (hk : k ≤ B)
    (h : (phiPlusOne^[k]) n = p) : n ≤ (sizeBound^[B]) p := by
  induction B generalizing n k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst k
    exact h.le
  | succ B ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero =>
      exact (ih n 0 hn (Nat.zero_le _) h).trans (self_le_sizeBound _)
    | succ k =>
      rw [Function.iterate_succ_apply] at h
      have hp : 0 < phiPlusOne n := Nat.succ_pos _
      have hnext := ih (phiPlusOne n) k hp (by omega) h
      exact (preimage_le n _ hn (Nat.le_succ _)).trans (sizeBound_le hnext)

private theorem from_one_or_two {n p : ℕ} (hn₁ : 0 < n) (hn₂ : n ≤ 2)
    (k : ℕ) (h : (phiPlusOne^[k]) n = p) : p ≤ 2 := by
  induction k generalizing n with
  | zero => exact h ▸ hn₂
  | succ k ih =>
    have hf : phiPlusOne n = 2 := by interval_cases n <;> decide
    rw [Function.iterate_succ_apply, hf] at h
    exact ih (by decide) le_rfl h

/-- For each prime p > 2, bounded odd first-arrival times are exactly what is
needed for the set of all starts ending at p to have a greatest element. -/
theorem greatest_iff_odd_depth {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) :
    (∃ n, IsGreatest (startingValues p) n) ↔ OddDepthBound p := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n k hn h hfirst => ?_⟩
    have hn₀ : 0 < n := hn.pos
    have hn₂ : 2 ≤ n := by
      by_contra! hlt
      have := from_one_or_two hn₀ (by omega) k h
      omega
    exact (first_hit_time_le p n k hn₂ h hfirst).trans (hN.2 ⟨hn₀, k, h⟩)
  · rintro ⟨B, hB⟩
    have H : (startingValues p).Nonempty := ⟨p, hp.pos, 0, rfl⟩
    have hbdd : BddAbove (startingValues p) := by
      refine ⟨(sizeBound^[B+1]) p, ?_⟩
      intro n hn
      obtain ⟨hn₀, hex⟩ := hn
      let k := Nat.find hex
      have heq : (phiPlusOne^[k]) n = p := Nat.find_spec hex
      have hbefore (j) (hj : j < k) : (phiPlusOne^[j]) n ≠ p := Nat.find_min hex hj
      have hn₂ : 2 < n := by
        by_contra! hle
        have := from_one_or_two hn₀ hle k heq
        omega
      have hK : k ≤ B+1 := by
        cases h : k with
        | zero => omega
        | succ j =>
          rw [h, Function.iterate_succ_apply] at heq
          have ho : Odd (phiPlusOne n) := by
            obtain ⟨r, hr⟩ := Nat.totient_even hn₂
            refine ⟨r, ?_⟩
            unfold phiPlusOne
            omega
          have hle := hB _ j ho heq (fun i hi => by
            rw [← Function.iterate_succ_apply]
            exact hbefore (i+1) (by omega))
          omega
      exact iterate_hit_le p n k (B+1) hn₀ hK heq
    exact hbdd.exists_isGreatest_of_nonempty H



/-- When the totient is twice an odd number, an odd argument has exactly one prime factor. -/
theorem odd_pow_of_totient_mod_four {n : ℕ} (hn : Odd n) (ht : n.totient % 4 = 2) :
    ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 0 < e ∧ n = p^e := by
  have hn₁ : 1 < n := by
    have hn₀ := hn.pos
    by_contra! h
    have : n = 1 := by omega
    subst n
    norm_num at ht
  have ho (x : ℕ) (hx : x ∈ n.primeFactors) : Odd x :=
    (Nat.prime_of_mem_primeFactors hx).odd_of_ne_two (by
      rintro rfl
      exact hn.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hx))
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn₁
  have hpp := Nat.prime_of_mem_primeFactors hp
  have only (r : ℕ) (hr : r ∈ n.primeFactors) : r = p := by
    by_contra hpne
    have hprime := Nat.prime_of_mem_primeFactors hr
    have hprod : r*p ∣ n :=
      Nat.Prime.dvd_mul_of_dvd_ne hpne hprime hpp (Nat.dvd_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hp)
    have hC : r.Coprime p := (Nat.coprime_primes hprime hpp).mpr hpne
    have H := Nat.totient_dvd_of_dvd hprod
    rw [Nat.totient_mul hC, Nat.totient_prime hprime, Nat.totient_prime hpp] at H
    have h₁ : 2 ∣ r-1 := by
      rcases ho r hr with ⟨a, ha⟩
      exact ⟨a, by omega⟩
    have h₂ : 2 ∣ p-1 := by
      rcases ho p hp with ⟨a, ha⟩
      exact ⟨a, by omega⟩
    have hD : 4 ∣ n.totient := (mul_dvd_mul h₁ h₂).trans H
    exact (by omega : n.totient % 4 ≠ 0) (Nat.mod_eq_zero_of_dvd hD)
  have hsup : n.primeFactors = {p} := by
    ext r
    constructor
    · intro hr
      exact Finset.mem_singleton.mpr (only r hr)
    · intro hr
      simpa [Finset.mem_singleton.mp hr] using hp
  let e := n.factorization p
  have hn' : n = p^e := by
    rw [Nat.prod_primeFactors_pow_factorization hn.pos.ne', hsup, Finset.prod_singleton]
  have he : 0 < e :=
    hpp.factorization_pos_of_dvd hn.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  exact ⟨p,e,hpp,ho p hp,he,hn'⟩

private theorem odd_prime_preimages_of_safe (q n : ℕ) (hq : q.Prime) (h₅ : 5 ≤ q)
    (hn : Odd n) (ht : n.totient = 2*q) : n = 2*q+1 := by
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  obtain ⟨p,e,hpp,hop,he,hn'⟩ := odd_pow_of_totient_mod_four hn (by omega)
  rw [hn', Nat.totient_prime_pow hpp he] at ht
  have he1 : e = 1 := by
    by_contra! he1
    have hpD : p ∣ p^(e-1) :=
      by simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ e-1 by omega))
    have hpq : p ∣ 2*q := ht ▸ (hpD.trans (dvd_mul_right _ _))
    have hpeq : p = q := by
      rcases hpp.dvd_mul.mp hpq with hp₂|hpq
      · exact (hop.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hp₂ ▸ dvd_rfl)).elim
      · exact (Nat.prime_dvd_prime_iff_eq hpp hq).mp hpq
    have hL : p ≤ p^(e-1) := Nat.le_of_dvd (pow_pos hpp.pos _) hpD
    have hL' : p*(p-1) ≤ 2*p := by
      rw [hpeq] at ht ⊢
      rw [← ht]
      exact Nat.mul_le_mul_right _ (hpeq ▸ hL)
    have hp5 : 5 ≤ p := hpeq ▸ h₅
    have hne : p-1+1 = p := by omega
    nlinarith
  rw [he1, pow_one] at hn'
  rw [he1] at ht
  simp only [Nat.sub_self, pow_zero, one_mul] at ht
  omega

private theorem all_preimages_of_safe (q n : ℕ) (hq : q.Prime) (h₅ : 5 ≤ q)
    (ht : n.totient = 2*q) : n = 2*q+1 ∨ n = 2*(2*q+1) := by
  by_cases ho : Odd n
  · exact Or.inl (odd_prime_preimages_of_safe q n hq h₅ ho ht)
  · obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
    by_cases hm : Odd m
    · rw [Nat.totient_two_mul_of_odd hm] at ht
      exact Or.inr (congrArg (2 * ·) (odd_prime_preimages_of_safe q m hq h₅ hm ht))
    · rw [Nat.totient_two_mul_of_even (Nat.not_odd_iff_even.mp hm)] at ht
      have hphi : m.totient = q := by omega
      have hm₂ : m ≤ 2 := by
        by_contra! h
        have h₁ := Nat.even_iff.mp (Nat.totient_even h)
        have h₂ := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
        omega
      have hh := Nat.totient_le m
      omega

/-- At a safe prime p=2q+1 with q≥5 prime, only p and 2p are in its orbit basin. -/
theorem safe_basin (q : ℕ) (hq : q.Prime) (h₅ : 5 ≤ q) (hp : (2*q+1).Prime) :
    startingValues (2*q+1) = {(2*q+1), 2*(2*q+1)} := by
  let p := 2*q+1
  have hfixed : phiPlusOne p = p := prime_fixed hp
  have hl : 2 < p := by dsimp [p]; omega
  have hpodd := hp.odd_of_ne_two hl.ne'
  have maximum (n k : ℕ) (hn : 0 < n) (heq : (phiPlusOne^[k]) n = p) :
      n = p ∨ n = 2*p := by
    induction k generalizing n with
    | zero => exact Or.inl heq
    | succ k ih =>
      rw [Function.iterate_succ_apply] at heq
      have ht := ih (phiPlusOne n) (Nat.succ_pos _) heq
      rcases ht with h | h
      · have htφ : n.totient = 2*q := by unfold phiPlusOne at h; dsimp [p] at h; omega
        exact all_preimages_of_safe q n hq h₅ htφ
      · have hn₂ : 2 < n := by
          by_contra! hle
          have H := from_one_or_two hn hle (k+1) (by simpa only [Function.iterate_succ_apply] using heq)
          omega
        have ht := Nat.even_iff.mp (Nat.totient_even hn₂)
        unfold phiPlusOne at h
        omega
  change startingValues p = {p, 2*p}
  ext n
  constructor
  · rintro ⟨hn, k, heq⟩
    rcases maximum n k hn heq with rfl|rfl <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨hp.pos, 0, rfl⟩
    · refine ⟨by omega, 1, ?_⟩
      change phiPlusOne (2*p) = p
      rw [phiPlusOne, Nat.totient_two_mul_of_odd (n := p) hpodd]
      exact hfixed


/-- A prime whose predecessor is a power of two has no odd proper preimage. -/
theorem odd_preimage_fermat (a n : ℕ) (hn : Odd n)
    (ht : n.totient = 2^(2^a)) : n = 2^(2^a)+1 := by
  classical
  have hn₀ := hn.pos.ne'
  have hloc (q : ℕ) (hq : q ∈ n.primeFactors) :
      n.factorization q = 1 ∧ ∃ j : ℕ, q = 2^(2^j)+1 := by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq₂ : q ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ hqd)
    have hq₁ : 2 < q := lt_of_le_of_ne hqp.two_le (Ne.symm hq₂)
    let e := n.factorization q
    have he : 0 < e := hqp.factorization_pos_of_dvd hn₀ hqd
    have hd := Nat.totient_dvd_of_dvd (supported_pow_dvd (n:=n) (q:=q))
    change (q^e).totient ∣ n.totient at hd
    rw [Nat.totient_prime_pow hqp he, ht] at hd
    have he1 : e = 1 := by
      by_contra! he1
      have hqE : q ∣ q^(e-1) := by simpa only [pow_one] using (pow_dvd_pow q (show 1 ≤ e-1 by omega))
      have hqD := (hqE.trans (dvd_mul_right _ _)).trans hd
      exact hq₂ ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hqD))
    refine ⟨he1, ?_⟩
    have hD : q-1 ∣ 2^(2^a) := (dvd_mul_left _ _).trans hd
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hD
    have hqt : q = 2^t+1 := by omega
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at hqt
      exact hq₂ hqt
    obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) ht0 (hqt ▸ hqp)
    exact ⟨j, hj ▸ hqt⟩
  let idx (q : ℕ) := if h : q ∈ n.primeFactors then Nat.find (hloc q h).2 else 0
  have hi (q : ℕ) (hq : q ∈ n.primeFactors) : q = 2^(2^(idx q))+1 := by
    simpa only [idx, dif_pos hq] using Nat.find_spec (hloc q hq).2
  have hins : Set.InjOn idx n.primeFactors := by
    intro q hq r hr h
    rw [hi q hq, hi r hr, h]
  have hprod : n.totient = ∏ q ∈ n.primeFactors, 2^(2^(idx q)) := by
    rw [Nat.totient_eq_prod_factorization hn₀]
    change (∏ q ∈ n.factorization.support, q^(n.factorization q-1)*(q-1)) = _
    rw [Nat.support_factorization]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [(hloc q hq).1, Nat.sub_self, pow_zero, one_mul]
    exact Nat.sub_eq_of_eq_add (hi q hq)
  rw [Finset.prod_pow_eq_pow_sum, ht] at hprod
  have hsum := Nat.pow_right_injective (by decide : 1 < 2) hprod
  have hsum' : ∑ i ∈ n.primeFactors.image idx, 2^i = 2^a := by
    rw [Finset.sum_image hins]
    exact hsum.symm
  have hI : n.primeFactors.image idx = {a} := by
    simpa using congrArg (fun m : ℕ => m.bitIndices.toFinset) hsum'
  have all (q : ℕ) (hq : q ∈ n.primeFactors) : q = 2^(2^a)+1 := by
    have H := Finset.mem_image_of_mem idx hq
    rw [hI, Finset.mem_singleton] at H
    rw [hi q hq, H]
  have hP : n.primeFactors = {2^(2^a)+1} := by
    apply Finset.Subset.antisymm
    · intro q hq
      exact Finset.mem_singleton.mpr (all q hq)
    · intro q hq
      rcases Finset.mem_singleton.mp hq with rfl
      have H : a ∈ n.primeFactors.image idx := hI.symm ▸ (Finset.mem_singleton_self _)
      obtain ⟨q, hq, _⟩ := Finset.mem_image.mp H
      simpa only [← all q hq] using hq
  obtain ⟨q, hq, _⟩ := Finset.mem_image.mp (hI.symm ▸ (Finset.mem_singleton_self a))
  have hEq := Nat.prod_primeFactors_pow_factorization hn₀
  have hfac : n.factorization (2^(2^a)+1) = 1 := all q hq ▸ (hloc q hq).1
  rw [hP, Finset.prod_singleton, hfac, pow_one] at hEq
  exact hEq

/-- If a prime has no odd proper one-step preimages, every orbit in its basin
reaches it in at most one step. -/
theorem one_step_basin {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (hpre : ∀ n, Odd n → phiPlusOne n = p → n = p) :
    startingValues p = {n | 0 < n ∧ phiPlusOne n = p} := by
  have H (n k : ℕ) (hn : 0 < n) (h : (phiPlusOne^[k]) n = p) :
      phiPlusOne n = p := by
    induction k generalizing n with
    | zero =>
      change n = p at h
      subst n
      exact prime_fixed hp
    | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      have h₂ : 2 < n := by
        by_contra! hle
        have H := from_one_or_two hn hle (k+1) (by simpa only [Function.iterate_succ_apply] using h)
        omega
      have ho : Odd (phiPlusOne n) := by
        obtain ⟨r, hr⟩ := Nat.totient_even h₂
        refine ⟨r, ?_⟩
        unfold phiPlusOne
        omega
      exact hpre _ ho (ih _ (Nat.succ_pos _) h)
  ext n
  constructor
  · rintro ⟨hn,k,h⟩
    exact ⟨hn,H n k hn h⟩
  · rintro ⟨hn,h⟩
    exact ⟨hn,1,h⟩

theorem greatest_fermat (a : ℕ) (hp : (2^(2^a)+1).Prime) :
    ∃ n, IsGreatest (startingValues (2^(2^a)+1)) n := by
  have hp₂ : 2 < 2^(2^a)+1 := Nat.lt_succ_of_le
    (Nat.le_self_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) _)
  rw [one_step_basin hp hp₂]
  · apply BddAbove.exists_isGreatest_of_nonempty
    · refine ⟨sizeBound (2^(2^a)), ?_⟩
      rintro n ⟨hn,h⟩
      exact preimage_le n _ hn (Nat.add_right_cancel h).le
    · exact ⟨_,hp.pos,prime_fixed hp⟩
  · intro n hn hn'
    exact odd_preimage_fermat a n hn (Nat.add_right_cancel hn')


theorem greatest_two : IsGreatest (startingValues 2) 2 := by
  refine ⟨⟨by decide,0,rfl⟩, ?_⟩
  rintro n ⟨hn,k,heq⟩
  clear hn
  induction k generalizing n with
  | zero => exact heq.le
  | succ k ih =>
    rw [Function.iterate_succ_apply] at heq
    have H := ih heq
    by_contra! h
    have ht := Nat.totient_pos.mpr (show 0 < n by omega)
    have hEven := Nat.even_iff.mp (Nat.totient_even h)
    unfold phiPlusOne at H
    omega

theorem greatest_safe (q : ℕ) (hq : q.Prime) (h₅ : 5 ≤ q) (hp : (2*q+1).Prime) :
    IsGreatest (startingValues (2*q+1)) (2*(2*q+1)) := by
  rw [safe_basin q hq h₅ hp]
  refine ⟨by simp, ?_⟩
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  obtain rfl|rfl := hn <;> omega


private theorem proper_odd_preimage {p n : ℕ} (hp₄ : p % 4 = 3)
    (hn : Odd n) (hne : n ≠ p) (hφ : phiPlusOne n = p) :
    ∃ q e : ℕ, q.Prime ∧ Odd q ∧ 2 ≤ e ∧ n = q^e := by
  unfold phiPlusOne at hφ
  obtain ⟨q,e,hq,hqo,he,hn'⟩ := odd_pow_of_totient_mod_four hn (by omega)
  refine ⟨q,e,hq,hqo,?_,hn'⟩
  by_contra! h
  have he1 : e = 1 := by omega
  rw [he1,pow_one] at hn'
  subst n
  exact hne ((prime_fixed hq).symm.trans hφ)

private theorem odd_pow_totient_unique {q r e f : ℕ} (hq : q.Prime) (hr : r.Prime)
    (he : 2 ≤ e) (hf : 2 ≤ f)
    (h : (q^e).totient = (r^f).totient) : q^e = r^f := by
  have base_le {a b s t : ℕ} (ha : a.Prime) (hb : b.Prime) (hs : 2 ≤ s) (ht : 2 ≤ t)
      (h : (a^s).totient = (b^t).totient) : a ≤ b := by
    rw [Nat.totient_prime_pow ha (by omega), Nat.totient_prime_pow hb (by omega)] at h
    have hd : a ∣ a^(s-1) := by simpa only [pow_one] using (pow_dvd_pow a (show 1 ≤ s-1 by omega))
    have hdb : a ∣ b^(t-1)*(b-1) := h ▸ (hd.trans (dvd_mul_right _ _))
    rcases ha.dvd_mul.mp hdb with ha'|ha'
    · exact ((Nat.prime_dvd_prime_iff_eq ha hb).mp (ha.dvd_of_dvd_pow ha')).le
    · have := Nat.le_of_dvd (show 0 < b-1 by have := hb.two_le; omega) ha'
      omega
  have hqr : q = r := (base_le hq hr he hf h).antisymm (base_le hr hq hf he h.symm)
  subst r
  rw [Nat.totient_prime_pow hq (by omega), Nat.totient_prime_pow hq (by omega)] at h
  have hq₁ : 0 < q-1 := by have := hq.two_le; omega
  have hEF := Nat.pow_right_injective hq.two_le (Nat.eq_of_mul_eq_mul_right hq₁ h)
  have hef : e = f := by omega
  rw [hef]

private theorem iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < (phiPlusOne^[k]) n := by
  cases k with
  | zero => exact hn
  | succ k => rw [Function.iterate_succ_apply']; exact Nat.succ_pos _

private theorem last_before_prime {p n k : ℕ} (hp₂ : 2 < p) (hn : Odd n)
    (h : (phiPlusOne^[k+1]) n = p) (hfirst : ∀ j < k+1, (phiPlusOne^[j]) n ≠ p) :
    let y := (phiPlusOne^[k]) n
    Odd y ∧ y ≠ p ∧ phiPlusOne y = p ∧ ∀ j < k, (phiPlusOne^[j]) n ≠ y := by
  let y := (phiPlusOne^[k]) n
  have hstep : phiPlusOne y = p := by
    simpa only [y, Function.iterate_succ_apply'] using h
  have hy : Odd y := by
    cases k with
    | zero => exact hn
    | succ k =>
      let z := (phiPlusOne^[k]) n
      have hz : 2 < z := by
        by_contra! hle
        have H := from_one_or_two (iterate_pos hn.pos k) hle 2 (by
          change phiPlusOne (phiPlusOne z) = p
          simpa only [Function.iterate_succ_apply', z] using h)
        omega
      obtain ⟨r, hr⟩ := Nat.totient_even hz
      refine ⟨r, ?_⟩
      change (phiPlusOne^[k+1]) n = 2*r+1
      rw [Function.iterate_succ_apply']
      change phiPlusOne z = _
      unfold phiPlusOne
      omega
  refine ⟨hy, hfirst k (by omega), hstep, fun j hj heq => ?_⟩
  apply hfirst (j+1) (by omega)
  rw [Function.iterate_succ_apply', heq, hstep]

/-- A prime congruent to three modulo four has at most one odd proper
preimage. Controlling first arrivals at that prime power suffices. -/
theorem depth_of_prime_power_preimage {p : ℕ} (hp₄ : p % 4 = 3)
    (h : ∀ q e : ℕ, q.Prime → Odd q → 2 ≤ e → phiPlusOne (q^e) = p → OddDepthBound (q^e)) :
    OddDepthBound p := by
  have hp₂ : 2 < p := by omega
  by_cases he : ∃ q e : ℕ, q.Prime ∧ Odd q ∧ 2 ≤ e ∧ phiPlusOne (q^e) = p
  · obtain ⟨q,e,hq,hqo,he,hφ⟩ := he
    obtain ⟨B,hB⟩ := h q e hq hqo he hφ
    refine ⟨B+1, fun n k hn hit first => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hodd,hne,hstep,hfirst⟩ := last_before_prime hp₂ hn hit first
      obtain ⟨r,f,hr,hro,hf,hrf⟩ := proper_odd_preimage hp₄ hodd hne hstep
      rw [hrf] at hstep
      have htot : (r^f).totient = (q^e).totient := by
        unfold phiPlusOne at hstep hφ
        omega
      have huy := hrf.trans (odd_pow_totient_unique hr hq hf he htot)
      exact Nat.succ_le_succ (hB n k hn huy (by simpa only [← huy] using hfirst))
  · refine ⟨0, fun n k hn hit first => ?_⟩
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hodd,hne,hstep,_⟩ := last_before_prime hp₂ hn hit first
      obtain ⟨r,f,hr,hro,hf,hrf⟩ := proper_odd_preimage hp₄ hodd hne hstep
      exact (he ⟨r,f,hr,hro,hf,hrf ▸ hstep⟩).elim

theorem depth_of_bound_for_basin {p y : ℕ} (hp₂ : 2 < p) (hφ : phiPlusOne y = p)
    (h : ∃ n, IsGreatest (startingValues p) n) : OddDepthBound y := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N, fun n k hn hhit hfirst => ?_⟩
  have he : (phiPlusOne^[k+1]) n = p := by rw [Function.iterate_succ_apply', hhit, hφ]
  have hn₂ : 2 ≤ n := by
    by_contra! hle
    have := from_one_or_two hn.pos (by omega) (k+1) he
    omega
  exact (first_hit_time_le y n k hn₂ hhit hfirst).trans (hN.2 ⟨hn.pos,k+1,he⟩)

end A039650Reverse


namespace OMA.R_oeis_a039650_R1

/-- For non-Fermat primes in the first residue class, bound the odd first
arrival depths in the original basin. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → (∀ a : ℕ, p ≠ 2^(2^a)+1) →
    ∃ B : ℕ, ∀ n k : ℕ, Odd n → (phiPlusOne^[k]) n = p →
      (∀ j < k, (phiPlusOne^[j]) n ≠ p) → k ≤ B

/-- For the other residue class, control just the basin of its unique
proper odd preimage when such a prime power exists. -/
def H2 : Prop :=
  ∀ p q e : ℕ, p.Prime → p % 4 = 3 → q.Prime → Odd q → 2 ≤ e → phiPlusOne (q^e) = p →
    ∃ B : ℕ, ∀ n k : ℕ, Odd n → (phiPlusOne^[k]) n = q^e →
      (∀ j < k, (phiPlusOne^[j]) n ≠ q^e) → k ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a039650.main := by
  intro h₁ h₂ p hp
  by_cases hp₂ : 2 < p
  · have hpmod := Nat.odd_iff.mp (hp.odd_of_ne_two hp₂.ne')
    by_cases h₄ : p % 4 = 1
    · by_cases hF : ∃ a : ℕ, p = 2^(2^a)+1
      · obtain ⟨a,rfl⟩ := hF
        exact A039650Reverse.greatest_fermat a hp
      · exact (A039650Reverse.greatest_iff_odd_depth hp hp₂).mpr
            (h₁ p hp h₄ (fun a he => hF ⟨a,he⟩))
    · have h₄' : p % 4 = 3 := by omega
      exact (A039650Reverse.greatest_iff_odd_depth hp hp₂).mpr
        (A039650Reverse.depth_of_prime_power_preimage h₄' (h₂ p · · hp h₄'))
  · have ht := hp.two_le
    have he : p = 2 := by omega
    subst p
    exact ⟨2, A039650Reverse.greatest_two⟩

/-- Both depth hypotheses are also necessary. -/
theorem necessary (h : ∀ p : ℕ, p.Prime → ∃ n, IsGreatest (startingValues p) n) : H1 ∧ H2 := by
  constructor
  · intro p hp hp₄ _
    exact (A039650Reverse.greatest_iff_odd_depth hp (by have := hp.two_le; omega)).mp (h p hp)
  · intro p q e hp hp₄ _ _ _ hφ
    exact A039650Reverse.depth_of_bound_for_basin (by omega) hφ (h p hp)

end OMA.R_oeis_a039650_R1
