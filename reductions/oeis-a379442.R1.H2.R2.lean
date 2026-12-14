import OMAReductions.R_oeis_a379442_R1

-- Reduction oeis-a379442.R1.H2.R2 of step oeis-a379442.R1.H2
-- Credit: @EN1AK

/-!
# Composite neighbours from finite admissible paths

The first two hypotheses are the same sequence-theoretic seed facts already used for prime
neighbours: arbitrarily large primes are visited, and a visited large prime `q` has `2*q` or
`3*q` as a visited neighbour.  The third is purely arithmetic: every prime `c` and every `m ≥ 2`
are joined by a finite path on which consecutive terms are admissible neighbours, ending at a
term admissible with `m`.

The main proof transports arbitrarily large fresh prime cofactors along this finite path.  It
reuses the upstream `propagate` lemma (whose proof uses only the greedy recursion), and then
deletes the cofactor from the compatibility condition by taking the cofactor larger than both
fixed endpoints.  Thus none of the hypotheses quantifies over composite compatible neighbours.
-/

namespace OMA.R_oeis_a379442_R1_H2_R2

open OMA.S_oeis_a379442

/- The following six helper lemmas are copied from the accepted prime-neighbour
   reduction, since reduction files may not import other project reductions. -/

lemma positive {a : ℕ → ℕ} (ha : IsA379442 a) {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨ha1, ha2, hrec⟩ := ha
  by_cases h3 : 3 ≤ n
  · exact (hrec n h3).1.1
  · have hn' : n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl
    · rw [ha1]; decide
    · rw [ha2]; decide

lemma injective {a : ℕ → ℕ} (ha : IsA379442 a) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : a i = a j) : i = j := by
  obtain ⟨ha1, ha2, hrec⟩ := ha
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · by_cases hj3 : 3 ≤ j
    · exact (hrec j hj3).1.2.1 i hi h hij
    · have ei : i = 1 := by omega
      have ej : j = 2 := by omega
      rw [ei, ej, ha1, ha2] at hij
      omega
  · by_cases hi3 : 3 ≤ i
    · exact (hrec i hi3).1.2.1 j hj h hij.symm
    · have ei : i = 2 := by omega
      have ej : j = 1 := by omega
      rw [ei, ej, ha1, ha2] at hij
      omega

lemma eventually_gt {a : ℕ → ℕ} (ha : IsA379442 a) (z : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n → z < a n := by
  induction z with
  | zero => exact ⟨1, fun _ _ hn => positive ha hn⟩
  | succ z ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ a n = z + 1
    · obtain ⟨n, hnN, hn1, han⟩ := h
      refine ⟨max N (n + 1), ?_⟩
      intro k hk hk1
      have hgt : z < a k := hN k (le_trans (le_max_left _ _) hk) hk1
      have hne : a k ≠ z + 1 := by
        intro hak
        have hkn : k = n := injective ha hk1 hn1 (hak.trans han.symm)
        have hNk : N ≤ k := le_trans (le_max_left _ _) hk
        have hnk : n < k := by
          have := le_trans (le_max_right N (n + 1)) hk
          omega
        omega
      omega
    · refine ⟨N, ?_⟩
      intro n hnN hn1
      have hgt := hN n hnN hn1
      have hne : a n ≠ z + 1 := by
        intro han
        exact h ⟨n, hnN, hn1, han⟩
      omega

lemma force_occurs {a : ℕ → ℕ} (ha : IsA379442 a) {z : ℕ} (hz : 0 < z)
    (h : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 2 ≤ n ∧
      ¬ Nat.Coprime z (a n) ∧ ExpDiffOne (a n) z) : ∃ n : ℕ, 1 ≤ n ∧ a n = z := by
  obtain ⟨N, hN⟩ := eventually_gt ha z
  obtain ⟨ha1, ha2, hrec⟩ := ha
  by_cases hzo : ∃ n : ℕ, 1 ≤ n ∧ a n = z
  · exact hzo
  · exfalso
    obtain ⟨n, hnN, hn2, hcop, hexp⟩ := h N
    have hmem : z ∈ {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < n + 1 → a j ≠ m) ∧
        ¬ Nat.Coprime m (a (n + 1 - 1)) ∧ ExpDiffOne (a (n + 1 - 1)) m} := by
      refine ⟨hz, ?_, ?_, ?_⟩
      · intro j hj1 hjn haj
        exact hzo ⟨j, hj1, haj⟩
      · simpa using hcop
      · simpa using hexp
    have hle : a (n + 1) ≤ z := (hrec (n + 1) (by omega)).2 hmem
    have hgt : z < a (n + 1) := hN (n + 1) (by omega) (by omega)
    omega

lemma fresh_mul {x y t r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ht : t.Prime) (hr : r.Prime) (htr : t ≠ r)
    (htx : ¬ t ∣ x) (hty : ¬ t ∣ y) (hrx : ¬ r ∣ x) (hry : ¬ r ∣ y)
    (hxy : ExpDiffOne x y) : ExpDiffOne (x * t) (y * r) := by
  intro q hq hdiv
  have hxt : (x * t).factorization = x.factorization + t.factorization :=
    Nat.factorization_mul hx.ne' ht.ne_zero
  have hyr : (y * r).factorization = y.factorization + r.factorization :=
    Nat.factorization_mul hy.ne' hr.ne_zero
  by_cases hqt : q = t
  · subst q
    have hx0 := Nat.factorization_eq_zero_of_not_dvd htx
    have hy0 := Nat.factorization_eq_zero_of_not_dvd hty
    left
    rw [hxt, hyr]
    simp [hx0, hy0, ht.factorization_self, hr.factorization, htr]
  by_cases hqr : q = r
  · subst q
    have hx0 := Nat.factorization_eq_zero_of_not_dvd hrx
    have hy0 := Nat.factorization_eq_zero_of_not_dvd hry
    right
    rw [hxt, hyr]
    simp [hx0, hy0, hr.factorization_self, ht.factorization, htr]
  have hbase : q ∣ x ∨ q ∣ y := by
    rcases hdiv with hdiv | hdiv
    · rcases (Nat.Prime.dvd_mul hq).mp hdiv with hqx | hqt'
      · exact Or.inl hqx
      · exact False.elim (hqt ((Nat.prime_dvd_prime_iff_eq hq ht).mp hqt'))
    · rcases (Nat.Prime.dvd_mul hq).mp hdiv with hqy | hqr'
      · exact Or.inr hqy
      · exact False.elim (hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr'))
  simpa only [hxt, hyr, Finsupp.add_apply, ht.factorization, hr.factorization,
    Finsupp.single_apply, Ne.symm hqt, Ne.symm hqr, if_false, add_zero] using hxy q hq hbase

/-- Greedy forcing propagates unbounded prime cofactors across a fixed admissible edge. -/
lemma propagate {a : ℕ → ℕ} (ha : IsA379442 a) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hcop : ¬ Nat.Coprime x y) (hexp : ExpDiffOne x y)
    (h : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = x * t) : ∀ T : ℕ, ∃ r : ℕ, T ≤ r ∧ r.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = y * r := by
  intro R
  obtain ⟨r, hrR, hr⟩ := Nat.exists_infinite_primes (max R (max x y) + 1)
  have hrpos : 0 < r := hr.pos
  have hrx : ¬ r ∣ x := by
    intro hd
    have := Nat.le_of_dvd hx hd
    omega
  have hry : ¬ r ∣ y := by
    intro hd
    have := Nat.le_of_dvd hy hd
    omega
  have hforce : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 2 ≤ n ∧
      ¬ Nat.Coprime (y * r) (a n) ∧ ExpDiffOne (a n) (y * r) := by
    intro K
    let M := (Finset.Icc 1 (max K 2)).sup a
    obtain ⟨t, htT, ht, n, hn1, han⟩ := h (max M (max x (max y r)) + 1)
    have htx : ¬ t ∣ x := by
      intro hd
      have := Nat.le_of_dvd hx hd
      omega
    have hty : ¬ t ∣ y := by
      intro hd
      have := Nat.le_of_dvd hy hd
      omega
    have htr : t ≠ r := by omega
    have hnK : max K 2 < n := by
      by_contra! hn
      have hle : a n ≤ M := by
        dsimp [M]
        exact Finset.le_sup (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
      have htx' : t ≤ x * t := by
        calc
          t = 1 * t := by rw [one_mul]
          _ ≤ x * t := Nat.mul_le_mul_right t hx
      rw [← han] at htx'
      omega
    refine ⟨n, by omega, by omega, ?_, ?_⟩
    · intro hcop'
      rw [han] at hcop'
      have hsmall : Nat.Coprime y x := Nat.Coprime.of_dvd
        (dvd_mul_right y r) (dvd_mul_right x t) hcop'
      exact hcop hsmall.symm
    · rw [han]
      exact fresh_mul hx hy ht hr htr htx hty hrx hry hexp
  exact ⟨r, by omega, hr, force_occurs ha (Nat.mul_pos hy hrpos) hforce⟩

/-- Arbitrarily large primes occur in the sequence. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA379442 a → ∀ T : ℕ,
  ∃ q n : ℕ, T ≤ q ∧ q.Prime ∧ 1 ≤ n ∧ a n = q

/-- Every visited prime `q ≥ 5` has `2*q` or `3*q` in the sequence. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA379442 a → ∀ q n : ℕ,
  q.Prime → 5 ≤ q → 1 ≤ n → a n = q →
    ∃ j : ℕ, 1 ≤ j ∧ (a j = 2 * q ∨ a j = 3 * q)

/-- Purely arithmetic finite-path reachability in the admissibility graph. -/
def H3 : Prop := ∀ c : ℕ, c.Prime → ∀ m : ℕ, 2 ≤ m →
  ∃ (k : ℕ) (v : ℕ → ℕ), v 0 = c ∧
    (∀ i : ℕ, i ≤ k → 0 < v i) ∧
    (∀ i : ℕ, i < k →
      ¬ Nat.Coprime (v i) (v (i + 1)) ∧ ExpDiffOne (v i) (v (i + 1))) ∧
    ¬ Nat.Coprime (v k) m ∧ ExpDiffOne (v k) m

/-- Transport a cofactor seed along a finite path, using only proved greedy propagation. -/
lemma transport {a : ℕ → ℕ} (ha : IsA379442 a) : ∀ (k : ℕ) (v : ℕ → ℕ),
    (∀ i : ℕ, i ≤ k → 0 < v i) →
    (∀ i : ℕ, i < k →
      ¬ Nat.Coprime (v i) (v (i + 1)) ∧ ExpDiffOne (v i) (v (i + 1))) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = v 0 * t) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = v k * t) := by
  intro k
  induction k with
  | zero =>
      intro v _ _ h
      exact h
  | succ k ih =>
      intro v hpos hadj hstart
      have hmid : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧
          ∃ n : ℕ, 1 ≤ n ∧ a n = v k * t := by
        apply ih v
        · intro i hi
          exact hpos i (by omega)
        · intro i hi
          exact hadj i (by omega)
        · exact hstart
      have hedge := hadj k (Nat.lt_succ_self k)
      exact propagate ha (hpos k (by omega)) (hpos (k + 1) (by omega))
        hedge.1 hedge.2 hmid

/-- Adjoining a fresh prime to just the left side preserves `ExpDiffOne`. -/
lemma fresh_left {x m r : ℕ} (hx : 0 < x) (hr : r.Prime)
    (hrx : ¬ r ∣ x) (hrm : ¬ r ∣ m) (hexp : ExpDiffOne x m) :
    ExpDiffOne (x * r) m := by
  intro q hq hdiv
  have hxfac : (x * r).factorization = x.factorization + r.factorization :=
    Nat.factorization_mul hx.ne' hr.ne_zero
  by_cases hqr : q = r
  · subst q
    left
    have hx0 := Nat.factorization_eq_zero_of_not_dvd hrx
    have hm0 := Nat.factorization_eq_zero_of_not_dvd hrm
    simp [hxfac, hx0, hm0, hr.factorization]
  · have hbase : q ∣ x ∨ q ∣ m := by
      rcases hdiv with hdiv | hdiv
      · rcases (Nat.Prime.dvd_mul hq).mp hdiv with hqx | hqr'
        · exact Or.inl hqx
        · exact False.elim (hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr'))
      · exact Or.inr hdiv
    simpa only [hxfac, Finsupp.add_apply, hr.factorization, Finsupp.single_apply,
      Ne.symm hqr, if_false, add_zero] using hexp q hq hbase

/-- Every cofactor seed at a term compatible with `m` gives arbitrarily late terms compatible
with `m`: choose the prime cofactor larger than all values at the forbidden early indices. -/
lemma compatible_recurs {a : ℕ → ℕ} {x m : ℕ} (hx : 0 < x) (hm : 2 ≤ m)
    (hcop : ¬ Nat.Coprime x m) (hexp : ExpDiffOne x m)
    (hseed : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = x * t) :
    ∀ K : ℕ,
      ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime m (a n) ∧ ExpDiffOne (a n) m := by
  intro K
  let M := (Finset.Icc 1 K).sup a
  obtain ⟨r, hrM, hr, n, hn1, han⟩ := hseed (max M (max x m) + 1)
  have hrx : ¬ r ∣ x := by
    intro hd
    have := Nat.le_of_dvd hx hd
    omega
  have hrm : ¬ r ∣ m := by
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < m) hd
    omega
  have hnK : K ≤ n := by
    by_contra! hn
    have hle : a n ≤ M := by
      dsimp [M]
      exact Finset.le_sup (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
    have hrx' : r ≤ x * r := by
      calc
        r = 1 * r := by rw [one_mul]
        _ ≤ x * r := Nat.mul_le_mul_right r hx
    rw [← han] at hrx'
    omega
  refine ⟨n, hnK, ?_, ?_⟩
  · rw [han]
    intro hc
    exact hcop (Nat.Coprime.of_dvd (dvd_refl m) (dvd_mul_right x r) hc).symm
  · rw [han]
    exact fresh_left hx hr hrx hrm hexp

theorem main : H1 → H2 → H3 → OMA.R_oeis_a379442_R1.H2 := by
  intro h1 h2 h3 a ha m hm _ K
  have hc23 : (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧
      ∃ n : ℕ, 1 ≤ n ∧ a n = 2 * t) ∨
      (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = 3 * t) := by
    by_contra! h
    obtain ⟨T2, hT2⟩ := h.1
    obtain ⟨T3, hT3⟩ := h.2
    obtain ⟨q, n, hqT, hq, hn1, han⟩ := h1 a ha (max 5 (max T2 T3))
    obtain ⟨j, hj1, hj⟩ := h2 a ha q n hq (by omega) hn1 han
    rcases hj with hj | hj
    · exact hT2 q (by omega) hq j hj1 hj
    · exact hT3 q (by omega) hq j hj1 hj
  have hseed : ∃ c : ℕ, c.Prime ∧ (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧
      ∃ n : ℕ, 1 ≤ n ∧ a n = c * t) := by
    rcases hc23 with hcof | hcof
    · exact ⟨2, Nat.prime_two, hcof⟩
    · exact ⟨3, Nat.prime_three, hcof⟩
  obtain ⟨c, hc, hcof⟩ := hseed
  obtain ⟨k, v, hv0, hvpos, hvadj, hvcop, hvexp⟩ := h3 c hc m hm
  have hstart : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧
      ∃ n : ℕ, 1 ≤ n ∧ a n = v 0 * t := by
    rw [hv0]
    exact hcof
  exact compatible_recurs (hvpos k (le_refl k)) hm hvcop hvexp
    (transport ha k v hvpos hvadj hstart) K

end OMA.R_oeis_a379442_R1_H2_R2
