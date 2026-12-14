import OMAReductions.R_Erdos418_erdos_418_variants_odd_noncototient_R1

-- Reduction Erdos418.erdos_418.variants.odd_noncototient.R1.H2.R1 of step Erdos418.erdos_418.variants.odd_noncototient.R1.H2
-- Credit: @Eloitor

/-
# Odd cototients with at least four distinct prime factors

We give two finite arithmetic tests for each individual k left by the parent
reduction. Their universal success in the respective ranges remains open.
The theorems `necessary` and `main` prove both directions of the reduction.

Write the inverse as m times its squarefree kernel, and call the cototient
of that kernel c. Then k = m c. The excluded families force at least four
distinct odd primes. Remove the largest two, p < q, and write A for the
product of the remaining primes and B for the product of their predecessors.
With D = A - B the equation for c factors as

  D c + A B = (D p + B) (D q + B).

Thus a single divisor below the square root determines both primes.
Every member of the remaining support is below √c since A p ≤ c.
We also have 57 q + 48 ≤ c. The latter is sharp
for a kernel 3 * 5 * 7 * q. In particular if m > 1 then the least prime
factor L of k satisfies L ≤ m and L ≤ q, so k ≥ L (57 L + 48).
Below that threshold every inverse is squarefree.

The prime support approach builds on team notes #850962 and #850965 by
@BigBastid. The multiplication rule and small supports use the parent
reduction by @rickmanelius.
-/

namespace OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H2_R1

/-- Below the threshold there is no multiplier to try. The factorization
involves k alone, with A the product of the primes below the last two. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 100 ≤ k → (∀ p q : ℕ, p.Prime → q.Prime → k + 1 ≠ p + q) →
    (∀ q a : ℕ, q.Prime → k ≠ q ^ a) →
    (∀ q r a b : ℕ, q.Prime → r.Prime → q ≠ r → k ≠ q ^ a * r ^ b * (q + r - 1)) →
    (∀ q r s a b c : ℕ, q.Prime → r.Prime → s.Prime → q ≠ r → q ≠ s → r ≠ s →
      k ≠ q ^ a * r ^ b * s ^ c * (q * r + r * s + s * q + 1 - (q + r + s))) →
    k < k.minFac * (57 * k.minFac + 48) →
    ∃ S ∈ (Finset.range (k.sqrt + 1)).powerset, 2 ≤ S.card ∧ (∀ r ∈ S, r.Prime ∧ Odd r) ∧
      let A := ∏ r ∈ S, r
      let B := ∏ r ∈ S, (r - 1)
      let D := A - B
      let F := D * k + A * B
      ∃ d ∈ F.divisors, d * d < F ∧
        let p := (d - B) / D
        let q := (F / d - B) / D
        d = D * p + B ∧ F / d = D * q + B ∧ 1 ≤ p ∧ p < q ∧
        p.Prime ∧ q.Prime ∧ (∀ r ∈ S, r < p) ∧ A * p ≤ k ∧ 57 * q + 48 ≤ k

/-- Above the threshold, allow divisors m of k in an explicit range.
Every prime dividing m must already occur in the selected support. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 100 ≤ k → (∀ p q : ℕ, p.Prime → q.Prime → k + 1 ≠ p + q) →
    (∀ q a : ℕ, q.Prime → k ≠ q ^ a) →
    (∀ q r a b : ℕ, q.Prime → r.Prime → q ≠ r → k ≠ q ^ a * r ^ b * (q + r - 1)) →
    (∀ q r s a b c : ℕ, q.Prime → r.Prime → s.Prime → q ≠ r → q ≠ s → r ≠ s →
      k ≠ q ^ a * r ^ b * s ^ c * (q * r + r * s + s * q + 1 - (q + r + s))) →
    k.minFac * (57 * k.minFac + 48) ≤ k →
    ∃ m ∈ k.divisors, (m = 1 ∨ (k.minFac ≤ m ∧ m * (57 * k.minFac + 48) ≤ k)) ∧
      ∃ S ∈ (Finset.range ((k / m).sqrt + 1)).powerset, 2 ≤ S.card ∧ (∀ r ∈ S, r.Prime ∧ Odd r) ∧
        let A := ∏ r ∈ S, r
        let B := ∏ r ∈ S, (r - 1)
        let D := A - B
        let F := D * (k / m) + A * B
        ∃ d ∈ F.divisors, d * d < F ∧
          let p := (d - B) / D
          let q := (F / d - B) / D
          d = D * p + B ∧ F / d = D * q + B ∧ 1 ≤ p ∧ p < q ∧
          p.Prime ∧ q.Prime ∧ (∀ r ∈ S, r < p) ∧ A * p ≤ k / m ∧
          57 * q + 48 ≤ k / m ∧ m.primeFactors ⊆ insert q (insert p S)

open Finset

/-- Split n into its squarefree kernel and a multiplier supported on the same primes. -/
lemma split_support {n : ℕ} (hn : n ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m.primeFactors ⊆ n.primeFactors ∧
      n = m * ∏ p ∈ n.primeFactors, p ∧
      m = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
  let m := ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)
  have he : n = m * ∏ p ∈ n.primeFactors, p := by
    unfold m
    rw [← prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hn).trans (prod_congr rfl ?_)
    intro p hp
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  have hdiv : m ∣ n := ⟨_, he⟩
  exact ⟨m, Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hn),
    Nat.primeFactors_mono hdiv hn, he, rfl⟩

lemma kernel_totient {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
  have hpos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (ht p hp).pos
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod ht, Nat.div_self hpos, one_mul]

lemma assemble {T : Finset ℕ} {m : ℕ} (ht : ∀ p ∈ T, p.Prime)
    (hm : 0 < m) (hs : m.primeFactors ⊆ T) :
    m * (∏ p ∈ T, p) - (m * (∏ p ∈ T, p)).totient =
      m * ((∏ p ∈ T, p) - ∏ p ∈ T, (p - 1)) := by
  have hd : ∀ p, p.Prime → p ∣ m → p ∣ ∏ p ∈ T, p := by
    intro p hp hpm
    exact dvd_prod_of_mem _ (hs (hp.mem_primeFactors hpm hm.ne'))
  rw [OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1.cototient_mul hd, kernel_totient ht]

/-- The excluded families exhaust the supports of size at most three. -/
lemma four_primes {n k : ℕ} (he : n - n.totient = k) (hk : 100 ≤ k)
    (h1 : ∀ q a : ℕ, q.Prime → k ≠ q ^ a)
    (h2 : ∀ q r a b : ℕ, q.Prime → r.Prime → q ≠ r → k ≠ q ^ a * r ^ b * (q + r - 1))
    (h3 : ∀ q r s a b c : ℕ, q.Prime → r.Prime → s.Prime → q ≠ r → q ≠ s → r ≠ s →
      k ≠ q ^ a * r ^ b * s ^ c * (q * r + r * s + s * q + 1 - (q + r + s))) :
    4 ≤ n.primeFactors.card := by
  obtain ⟨m, hm, hs, hn, hmf⟩ := split_support (show n ≠ 0 by omega)
  have ht : ∀ p ∈ n.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have hd : ∀ p, p.Prime → p ∣ m → p ∣ ∏ p ∈ n.primeFactors, p := by
    intro p hp hpm
    exact dvd_prod_of_mem _ (hs (hp.mem_primeFactors hpm hm.ne'))
  have h := OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1.cototient_mul hd
  rw [← hn, he, hmf] at h
  have hpos := card_pos.mpr (Nat.nonempty_primeFactors.mpr (show 1 < n by omega))
  by_contra hlt
  have hc : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 := by omega
  rcases hc with hc | hc | hc
  · obtain ⟨q, hq⟩ := card_eq_one.mp hc
    rw [hq] at h ht
    have pq := ht q (by simp)
    rw [prod_singleton, prod_singleton, Nat.totient_prime pq,
      show q - (q - 1) = 1 by have := pq.two_le; omega, mul_one] at h
    exact h1 q _ pq h
  · obtain ⟨q, r, hqr, hT⟩ := card_eq_two.mp hc
    rw [hT] at h ht
    have pq := ht q (by simp)
    have pr := ht r (by simp)
    simp only [prod_insert (show q ∉ ({r} : Finset ℕ) by simp [hqr]), prod_singleton,
      OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1.cototient_two_primes pq pr hqr] at h
    exact h2 q r _ _ pq pr hqr h
  · obtain ⟨q, r, s, hqr, hqs, hrs, hT⟩ := card_eq_three.mp hc
    rw [hT] at h ht
    have pq := ht q (by simp)
    have pr := ht r (by simp)
    have ps := ht s (by simp)
    simp only [prod_insert (show q ∉ ({r,s} : Finset ℕ) by simp [hqr, hqs]),
      prod_insert (show r ∉ ({s} : Finset ℕ) by simp [hrs]), prod_singleton] at h
    rw [← mul_assoc q r s,
      OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1.cototient_three_primes pq pr ps hqr hqs hrs,
      ← mul_assoc (q ^ _) (r ^ _) (s ^ _)] at h
    exact h3 q r s _ _ _ pq pr ps hqr hqs hrs h

/-- Appending one prime to a support. -/
lemma append_factor {A B p : ℕ} (h : B ≤ A) (hp : 1 ≤ p) :
    A * p - B * (p - 1) = A + (A - B) * (p - 1) := by
  have e : A * p = A + (A - B) * (p - 1) + B * (p - 1) := by
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel h, add_comm,
      ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  omega

/-- Two largest primes give a factorization of a linear expression in the core. -/
lemma factor_pair {A B p q : ℕ} (h : B ≤ A) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (A - B) * (A * p * q - B * (p - 1) * (q - 1)) + A * B =
      ((A - B) * p + B) * ((A - B) * q + B) := by
  have h' : B * (p - 1) ≤ A * p := Nat.mul_le_mul h (Nat.sub_le _ _)
  rw [append_factor h' hq, append_factor h hp]
  generalize he : A - B = D
  have ha : A = D + B := by omega
  obtain ⟨x, rfl⟩ : ∃ x, p = x + 1 := ⟨p - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, q = y + 1 := ⟨q - 1, by omega⟩
  rw [ha, Nat.add_sub_cancel, Nat.add_sub_cancel]
  ring

lemma take_largest {T : Finset ℕ} (ht : 0 < T.card) :
    ∃ (q : ℕ) (S : Finset ℕ), T = insert q S ∧ q ∉ S ∧
      S.card + 1 = T.card ∧ ∀ x ∈ S, x < q := by
  have h := card_pos.mp ht
  exact ⟨T.max' h, T.erase (T.max' h), (insert_erase (T.max'_mem h)).symm,
    notMem_erase _ _, by rw [card_erase_of_mem (T.max'_mem h)]; omega,
    fun _ hx => T.lt_max'_of_mem_erase_max' h hx⟩

/-- The two smallest possible odd primes are 3 and 5. -/
lemma base_bounds {S : Finset ℕ} {p : ℕ} (hp : Odd p) (hcard : 2 ≤ S.card)
    (hs : ∀ r ∈ S, r.Prime ∧ Odd r ∧ r < p) :
    7 ≤ p ∧ 15 ≤ ∏ r ∈ S, r ∧ 7 ≤ (∏ r ∈ S, r) - ∏ r ∈ S, (r - 1) := by
  obtain ⟨y, T, rfl, hy, hc, hmax⟩ := take_largest (show 0 < S.card by omega)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨px, ox, _⟩ := hs x (mem_insert_of_mem hx)
  obtain ⟨_, oy, hyp⟩ := hs y (mem_insert_self _ _)
  have hxy := hmax x hx
  have hx3 : 3 ≤ x := by have := px.two_le; rw [Nat.odd_iff] at ox; omega
  have hy5 : 5 ≤ y := by rw [Nat.odd_iff] at ox oy; omega
  have hp7 : 7 ≤ p := by rw [Nat.odd_iff] at oy hp; omega
  have ht : ∀ z ∈ T, z.Prime := fun z hz => (hs z (mem_insert_of_mem hz)).1
  have hA : 3 ≤ ∏ r ∈ T, r :=
    hx3.trans (Nat.le_of_dvd (prod_pos fun z hz => (ht z hz).pos) (dvd_prod_of_mem _ hx))
  have hB : (∏ r ∈ T, (r - 1)) < ∏ r ∈ T, r := by
    rw [← kernel_totient ht]
    exact Nat.totient_lt _ (by omega)
  rw [prod_insert hy, prod_insert hy, mul_comm y, mul_comm (y - 1), append_factor hB.le (by omega)]
  exact ⟨hp7, Nat.mul_le_mul hA hy5, Nat.add_le_add hA
    (show 1 * 4 ≤ _ from Nat.mul_le_mul (by omega) (by omega))⟩

lemma core_bounds {A B p q : ℕ} (hA : 15 ≤ A) (hB : 7 ≤ A - B)
    (hp : 7 ≤ p) (hq : p < q) :
    A * p ≤ A * p * q - B * (p - 1) * (q - 1) ∧
    57 * q + 48 ≤ A * p * q - B * (p - 1) * (q - 1) := by
  have h' : B * (p - 1) ≤ A * p := Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  rw [append_factor h' (by omega), append_factor (by omega : B ≤ A) (by omega)]
  have h105 : 105 ≤ A * p := Nat.mul_le_mul hA hp
  have h57 : 57 ≤ A + (A - B) * (p - 1) :=
    Nat.add_le_add hA (Nat.mul_le_mul hB (show 6 ≤ p - 1 by omega))
  have := Nat.mul_le_mul_right (q - 1) h57
  omega

/-- If the multiplier is nontrivial, at least one of its primes lies between
the least prime factor of k and the largest prime of the support. -/
lemma multiplier_bound {k m c q : ℕ} (hm : 0 < m) (he : k = m * c)
    (hs : ∀ r ∈ m.primeFactors, r ≤ q) (hb : 57 * q + 48 ≤ c) :
    m = 1 ∨ (k.minFac ≤ m ∧ m * (57 * k.minFac + 48) ≤ k) := by
  by_cases h : m = 1
  · exact Or.inl h
  have hp := Nat.minFac_prime h
  have hd : m ∣ k := ⟨c, he⟩
  have hq := hs m.minFac (hp.mem_primeFactors (Nat.minFac_dvd m) hm.ne')
  have hl := Nat.minFac_le_of_dvd hp.two_le ((Nat.minFac_dvd m).trans hd)
  exact Or.inr ⟨Nat.minFac_le_of_dvd (by omega) hd,
    (Nat.mul_le_mul_left m (show 57 * k.minFac + 48 ≤ c by omega)).trans_eq he.symm⟩

lemma kernel_squarefree {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ht p hp) (ht q hq)).mpr hpq)
  · exact fun p hp => (ht p hp).prime.squarefree

/-- For fixed A,B and desired core c, scan only divisors up to the square root.
The residue tests make both divisions exact. The predicate P can additionally
test primality, size, and support of the multiplier. -/
lemma divisor_test {A B c : ℕ} (h : B < A) (P : ℕ → ℕ → Prop) :
    (let D := A - B
     let F := D * c + A * B
     ∃ d ∈ F.divisors, d * d < F ∧
       let p := (d - B) / D
       let q := (F / d - B) / D
       d = D * p + B ∧ F / d = D * q + B ∧ 1 ≤ p ∧ p < q ∧ P p q) ↔
    ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧ P p q ∧ c = A * p * q - B * (p - 1) * (q - 1) := by
  let D := A - B
  let F := D * c + A * B
  have hd : 0 < D := Nat.sub_pos_of_lt h
  constructor
  · rintro ⟨d, hdiv, _, he, he', hp, hpq, hP⟩
    let p := (d - B) / D
    let q := (F / d - B) / D
    refine ⟨p, q, hp, hpq, hP, ?_⟩
    have hprod : F = (D * p + B) * (D * q + B) :=
      calc F = d * (F / d) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hdiv).1).symm
           _ = _ := congrArg₂ (· * ·) he he'
    apply Nat.mul_left_cancel hd
    exact Nat.add_right_cancel <| hprod.trans (factor_pair h.le hp (le_trans hp hpq.le)).symm
  · rintro ⟨p, q, hp, hpq, hP, he⟩
    let d := D * p + B
    let e := D * q + B
    have hF : F = d * e := by
      unfold F
      rw [he]
      exact factor_pair h.le hp (le_trans hp hpq.le)
    have hpos : 0 < d := Nat.add_pos_left (Nat.mul_pos hd hp) _
    have hlt : d < e := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hpq hd) _
    have hsmall : d * d < F := by rw [hF]; exact Nat.mul_lt_mul_of_pos_left hlt hpos
    have hdiv : F / d = e := by rw [hF, Nat.mul_div_cancel_left _ hpos]
    refine ⟨d, Nat.mem_divisors.mpr ⟨⟨e, hF⟩, (Nat.zero_le _ |>.trans_lt hsmall).ne'⟩,
      hsmall, ?_⟩
    have hp' : (d - B) / D = p := by
      unfold d
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hd]
    have hq' : (F / d - B) / D = q := by
      rw [hdiv]
      unfold e
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hd]
    change d = D * ((d - B) / D) + B ∧ F / d = D * ((F / d - B) / D) + B ∧
      1 ≤ (d - B) / D ∧ (d - B) / D < (F / d - B) / D ∧ P ((d - B) / D) ((F / d - B) / D)
    rw [hp', hq']
    exact ⟨rfl, hdiv, hp, hpq, hP⟩

lemma ordered_products {S : Finset ℕ} {p q : ℕ} (h : ∀ r ∈ S, r < p) (hpq : p < q)
    (f : ℕ → ℕ) :
    (∏ r ∈ insert q (insert p S), f r) = (∏ r ∈ S, f r) * f p * f q := by
  have hp : p ∉ S := fun hmem => lt_irrefl _ (h p hmem)
  have hq : q ∉ insert p S := by
    intro hmem
    rcases mem_insert.mp hmem with he | he
    · omega
    · have := h q he
      omega
  rw [prod_insert hq, prod_insert hp]
  ac_rfl

/-- Decompose every residual witness. The two largest primes are p and q.
The remaining product A satisfies A*p ≤ k/m. -/
lemma decompose {n k : ℕ} (he : n - n.totient = k)
    (ho : Odd k) (hcard : 4 ≤ n.primeFactors.card) :
    ∃ m ∈ k.divisors, (m = 1 ∨ (k.minFac ≤ m ∧ m * (57 * k.minFac + 48) ≤ k)) ∧
      (m = 1 → Squarefree n) ∧ (∀ r ∈ n.primeFactors, 57 * r + 48 ≤ k) ∧
      ∃ S : Finset ℕ, 2 ≤ S.card ∧ (∀ r ∈ S, r.Prime ∧ Odd r) ∧
        let A := ∏ r ∈ S, r
        let B := ∏ r ∈ S, (r - 1)
        ∃ p q : ℕ, 1 ≤ p ∧ p < q ∧
          (p.Prime ∧ q.Prime ∧ (∀ r ∈ S, r < p) ∧ A * p ≤ k / m ∧
            57 * q + 48 ≤ k / m ∧ m.primeFactors ⊆ insert q (insert p S)) ∧
          k / m = A * p * q - B * (p - 1) * (q - 1) := by
  have hn2 : 2 < n := by
    by_contra! hle
    interval_cases n <;> simp [Nat.prime_two.primeFactors] at hcard
  have hn : n ≠ 0 := by omega
  have hodd : Odd n := by
    have hφ := Nat.totient_even hn2
    rw [Nat.even_iff] at hφ
    rw [Nat.odd_iff] at ho ⊢
    omega
  have ht : ∀ r ∈ n.primeFactors, r.Prime ∧ Odd r := by
    intro r hr
    have hpr := Nat.prime_of_mem_primeFactors hr
    refine ⟨hpr, hpr.odd_of_ne_two ?_⟩
    rintro rfl
    have h2 := Nat.dvd_of_mem_primeFactors hr
    rw [Nat.dvd_iff_mod_eq_zero] at h2
    rw [Nat.odd_iff] at hodd
    omega
  obtain ⟨m, hm, hs, hmul, _⟩ := split_support hn
  have hsq : m = 1 → Squarefree n := by
    intro hm1
    rw [hm1, one_mul] at hmul
    exact hmul.symm ▸ kernel_squarefree (T := n.primeFactors) (fun r hr => (ht r hr).1)
  have hcore := assemble (fun r hr => (ht r hr).1) hm hs
  rw [← hmul, he] at hcore
  obtain ⟨q, T, hT, _, hc, hq⟩ := take_largest (show 0 < n.primeFactors.card by omega)
  obtain ⟨p, S, hS, _, hc', hp⟩ := take_largest (show 0 < T.card by omega)
  have hsc : 2 ≤ S.card := by omega
  rw [hS] at hT hq
  rw [hT] at hs ht hcore
  have hpq := hq p (mem_insert_self _ _)
  have pp := ht p (mem_insert_of_mem (mem_insert_self _ _))
  have pq := ht q (mem_insert_self _ _)
  have hpr : ∀ r ∈ S, r.Prime ∧ Odd r := fun r hr =>
    ht r (mem_insert_of_mem (mem_insert_of_mem hr))
  obtain ⟨hp7, ha, hb⟩ := base_bounds pp.2 hsc (fun r hr =>
    ⟨(hpr r hr).1, (hpr r hr).2, hp r hr⟩)
  rw [ordered_products hp hpq, ordered_products hp hpq] at hcore
  obtain ⟨hap, h57⟩ := core_bounds ha hb hp7 hpq
  have hmax : ∀ r ∈ insert q (insert p S), r ≤ q := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr'
    · exact le_rfl
    · exact (hq r hr').le
  have hbound := multiplier_bound hm hcore (fun r hr => hmax r (hs hr)) h57
  have hlow : ∀ r ∈ n.primeFactors, 57 * r + 48 ≤ k := by
    rw [hT]
    intro r hr
    have hrq := hmax r hr
    rw [hcore]
    exact le_trans (by omega : 57 * r + 48 ≤ 57 * q + 48)
      (h57.trans (Nat.le_mul_of_pos_left _ hm))
  refine ⟨m, Nat.mem_divisors.mpr ⟨⟨_, hcore⟩, by rw [Nat.odd_iff] at ho; omega⟩, hbound, hsq, hlow, S, hsc, hpr,
    p, q, pp.1.one_le, hpq, ⟨pp.1, pq.1, hp, ?_, ?_, hs⟩, ?_⟩
  all_goals rw [hcore, Nat.mul_div_cancel_left _ hm]
  · exact hap
  · exact h57

/-- For at least two primes the coefficient of the desired core is positive. -/
lemma positive_gap {S : Finset ℕ} (hc : 2 ≤ S.card) (hs : ∀ r ∈ S, r.Prime ∧ Odd r) :
    (∏ r ∈ S, (r - 1)) < ∏ r ∈ S, r := by
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < S.card by omega)
  have ht := fun r hr => (hs r hr).1
  rw [← kernel_totient ht]
  exact Nat.totient_lt _ ((ht p hp).two_le.trans (Nat.le_of_dvd
    (prod_pos fun r hr => (ht r hr).pos) (dvd_prod_of_mem _ hp)))

lemma realize {m k : ℕ} {S : Finset ℕ} (hm : m ∈ k.divisors)
    (hs : ∀ r ∈ S, r.Prime ∧ Odd r) {p q : ℕ}
    (hpq : p < q) (hp : p.Prime) (hq : q.Prime) (h : ∀ r ∈ S, r < p)
    (hsub : m.primeFactors ⊆ insert q (insert p S))
    (he : k / m = (∏ r ∈ S, r) * p * q - (∏ r ∈ S, (r - 1)) * (p - 1) * (q - 1)) :
    ∃ n : ℕ, n - n.totient = k := by
  have ht : ∀ r ∈ insert q (insert p S), r.Prime := by
    intro r hr
    simp only [mem_insert] at hr
    rcases hr with rfl | rfl | hr
    · exact hq
    · exact hp
    · exact (hs r hr).1
  obtain ⟨hdiv, hk⟩ := Nat.mem_divisors.mp hm
  have hres := assemble ht (Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hk)) hsub
  refine ⟨_, hres.trans ?_⟩
  rw [ordered_products h hpq, ordered_products h hpq, ← he, Nat.mul_div_cancel' hdiv]

/-- A sharp lower bound for each prime of a support of size at least four. -/
lemma support_lower (n k : ℕ) (hk : n - n.totient = k) (ho : Odd k)
    (h : 4 ≤ n.primeFactors.card) (p : ℕ) (hp : p ∈ n.primeFactors) : 57 * p + 48 ≤ k := by
  obtain ⟨_, _, _, _, hl, _⟩ := decompose hk ho h
  exact hl p hp

lemma search_range {S : Finset ℕ} {p c : ℕ} (hs : ∀ r ∈ S, r.Prime ∧ Odd r)
    (hlt : ∀ r ∈ S, r < p) (ha : (∏ r ∈ S, r) * p ≤ c) :
    S ∈ (range (c.sqrt + 1)).powerset := by
  apply mem_powerset.mpr
  intro r hr
  have hle : r ≤ ∏ r ∈ S, r := Nat.le_of_dvd
    (prod_pos fun z hz => (hs z hz).1.pos) (dvd_prod_of_mem _ hr)
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr
    ((Nat.mul_le_mul hle (hlt r hr).le).trans ha)))

lemma force_one {k m : ℕ} (h : k < k.minFac * (57 * k.minFac + 48))
    (hb : m = 1 ∨ (k.minFac ≤ m ∧ m * (57 * k.minFac + 48) ≤ k)) : m = 1 := by
  rcases hb with h1 | ⟨hl, hu⟩
  · exact h1
  · exact (h.not_ge ((Nat.mul_le_mul_right _ hl).trans hu)).elim

/-- This conclusion applies to every inverse in the small-ratio regime. -/
theorem squarefree_of_small_ratio {n k : ℕ} (he : n - n.totient = k)
    (ho : Odd k) (hc : 4 ≤ n.primeFactors.card)
    (h : k < k.minFac * (57 * k.minFac + 48)) : Squarefree n := by
  obtain ⟨_, _, hb, hsq, _⟩ := decompose he ho hc
  exact hsq (force_one h hb)

/-- Necessity ensures the two arithmetic searches lose no witnesses. -/
theorem necessary (h : OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1.H2) :
    H1 ∧ H2 := by
  constructor
  · intro k ho hk hg h1 h2 h3 hsmall
    obtain ⟨n, he⟩ := h k ho hk hg h1 h2 h3
    obtain ⟨m, _, hb, _, _, S, hc, hs, p, q, hp, hpq, ⟨pp, pq, hlt, ha, hq, _⟩, hcore⟩ :=
      decompose he ho (four_primes he hk h1 h2 h3)
    have hm := force_one hsmall hb
    rw [hm, Nat.div_one] at ha hq hcore
    refine ⟨S, search_range hs hlt ha, hc, hs, ?_⟩
    exact (divisor_test (c := k) (positive_gap hc hs) (fun p q =>
      p.Prime ∧ q.Prime ∧ (∀ r ∈ S, r < p) ∧ (∏ r ∈ S, r) * p ≤ k ∧ 57 * q + 48 ≤ k)).mpr
      ⟨p, q, hp, hpq, ⟨pp, pq, hlt, ha, hq⟩, hcore⟩
  · intro k ho hk hg h1 h2 h3 _
    obtain ⟨n, he⟩ := h k ho hk hg h1 h2 h3
    obtain ⟨m, hm, hb, _, _, S, hc, hs, hpair⟩ :=
      decompose he ho (four_primes he hk h1 h2 h3)
    have hr : S ∈ (range ((k / m).sqrt + 1)).powerset := by
      obtain ⟨p, q, _, _, ⟨_, _, hlt, ha, _⟩, _⟩ := hpair
      exact search_range hs hlt ha
    refine ⟨m, hm, hb, S, hr, hc, hs, ?_⟩
    exact (divisor_test (c := k / m) (positive_gap hc hs) (fun p q =>
      p.Prime ∧ q.Prime ∧ (∀ r ∈ S, r < p) ∧ (∏ r ∈ S, r) * p ≤ k / m ∧
        57 * q + 48 ≤ k / m ∧ m.primeFactors ⊆ insert q (insert p S))).mpr hpair

theorem main : H1 → H2 → OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1.H2 := by
  intro small large k ho hk hg h1 h2 h3
  rcases lt_or_ge k (k.minFac * (57 * k.minFac + 48)) with hl | hl
  · obtain ⟨S, _, hc, hs, hd⟩ := small k ho hk hg h1 h2 h3 hl
    obtain ⟨p, q, _, hpq, ⟨pp, pq, hlt, _, _⟩, hcore⟩ :=
      (divisor_test (c := k) (positive_gap hc hs) (fun p q =>
        p.Prime ∧ q.Prime ∧ (∀ r ∈ S, r < p) ∧ (∏ r ∈ S, r) * p ≤ k ∧ 57 * q + 48 ≤ k)).mp hd
    exact realize (m := 1) (Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩) hs hpq pp pq hlt
      (by simp) (by rw [Nat.div_one]; exact hcore)
  · obtain ⟨m, hm, _, S, _, hc, hs, hd⟩ := large k ho hk hg h1 h2 h3 hl
    obtain ⟨p, q, _, hpq, ⟨pp, pq, hlt, _, _, hsub⟩, hcore⟩ :=
      (divisor_test (c := k / m) (positive_gap hc hs) (fun p q =>
        p.Prime ∧ q.Prime ∧ (∀ r ∈ S, r < p) ∧ (∏ r ∈ S, r) * p ≤ k / m ∧
          57 * q + 48 ≤ k / m ∧ m.primeFactors ⊆ insert q (insert p S))).mp hd
    exact realize hm hs hpq pp pq hlt hsub hcore

end OMA.R_Erdos418_erdos_418_variants_odd_noncototient_R1_H2_R1
