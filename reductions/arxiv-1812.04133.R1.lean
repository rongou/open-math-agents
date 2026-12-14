import OMAStatements.S_arxiv_1812_04133

/-!
# Serre constants via compatibility of local first failures
Credit: @Ethant35

The 22 values of Theorem 10 and seven extra values of Conjecture 12 in
Daniels and González-Jiménez, arXiv:1812.04133, give 29 profiles. Their
prime-power parts are first failures of surjectivity. There are eleven
possible single parts and fourteen pairs. Pairwise compatibility allows
only six triples. We need to exclude just 30, 42 and 84 among those six.

Every subset of the first failures of a curve must then give a profile
on the list. To certify a proposed profile, check its own first failures
and test surjectivity only at prime powers giving a compatible extension.
For all seven sporadic values the second check is empty. No assertion
that every curve has a Serre constant is needed in this argument.
-/

namespace OMA.R_arxiv_1812_04133_R1
open OMA.S_arxiv_1812_04133

/-- Single-prime restrictions, including uniformity and bounds on first failure levels. -/
def H1 : Prop :=
  ∀ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants →
    ∀ p k : ℕ, p.Prime →
      IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} k →
      p ^ k ∈ ({2,3,4,5,7,8,9,11,13,17,37} : Finset ℕ)

/-- Restrictions on simultaneous first failures. The last three exclusions
are the only ones not detected by pairs. -/
def H2 : Prop :=
  ∀ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants →
    let F := fun p k : ℕ =>
      p.Prime ∧ IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} k
    (∀ p q i j : ℕ, p ≠ q → F p i → F q j →
      p ^ i * q ^ j ∈ ({6,10,12,14,15,20,21,24,28,36,40,44,56,104} : Finset ℕ)) ∧
    (∀ p q r i j k : ℕ, p ≠ q → p ≠ r → q ≠ r → F p i → F q j → F r k →
      p ^ i * q ^ j * r ^ k ∉ ({30,42,84} : Finset ℕ))

/-- Families with prescribed first failures and only finitely many good
levels to test. A level is tested only if adjoining it stays on the list. -/
def H3 : Prop :=
  ∀ N ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,21,24,28,40,56,104} : Finset ℕ),
    Set.Infinite {j : ℚ | j ∉ cmInvariants ∧
      ∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) = j ∧
        (∀ p : ℕ, p.Prime → p ∣ N →
          IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} (N.factorization p)) ∧
        (∀ p k : ℕ, p.Prime → ¬ p ∣ N → 0 < k →
          N * p ^ k ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ) →
          ModSurjective E (p ^ k))}

/-- The seven sporadic witnesses require only the indicated bad levels
and surjectivity at their lower positive powers. -/
def H4 : Prop :=
  ∀ N ∈ ({17,36,37,44,60,120,168} : Finset ℕ),
    ∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants ∧
      ∀ p : ℕ, p.Prime → p ∣ N →
        IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} (N.factorization p)

set_option maxHeartbeats 3000000 in
theorem triple_table :
    ∀ x ∈ ({2,3,4,5,7,8,9,11,13,17,37} : Finset ℕ),
    ∀ y ∈ ({2,3,4,5,7,8,9,11,13,17,37} : Finset ℕ),
    x * y ∈ ({6,10,12,14,15,20,21,24,28,36,40,44,56,104} : Finset ℕ) →
    ∀ z ∈ ({2,3,4,5,7,8,9,11,13,17,37} : Finset ℕ),
    x * z ∈ ({6,10,12,14,15,20,21,24,28,36,40,44,56,104} : Finset ℕ) →
    y * z ∈ ({6,10,12,14,15,20,21,24,28,36,40,44,56,104} : Finset ℕ) →
    x * y * z ∉ ({30,42,84} : Finset ℕ) → x * y * z ∈ ({60,120,168} : Finset ℕ) := by
  decide +kernel

theorem maximal_sporadic :
    ∀ N ∈ ({17,36,37,44,60,120,168} : Finset ℕ),
    ∀ x ∈ ({2,3,4,5,7,8,9,11,13,17,37} : Finset ℕ), Nat.Coprime x N →
      N * x ∉ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ) := by
  decide +kernel

/-- Every compatible pair uses at least one of the primes 2 and 3.
Hence a set of local failures contains at most three primes. -/
theorem small_support (s : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p)
    (pairs : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      p ^ f p * q ^ f q ∈ ({6,10,12,14,15,20,21,24,28,36,40,44,56,104} : Finset ℕ)) :
    s.card ≤ 3 := by
  let t := s \ ({2,3} : Finset ℕ)
  have h : t.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hpt q hqt
    obtain ⟨hps, hpn⟩ := Finset.mem_sdiff.mp hpt
    obtain ⟨hqs, hqn⟩ := Finset.mem_sdiff.mp hqt
    by_contra hne
    have test : ∀ x ∈ ({6,10,12,14,15,20,21,24,28,36,40,44,56,104} : Finset ℕ), 2 ∣ x ∨ 3 ∣ x := by
      decide +kernel
    have exclude (r : ℕ) (hr : r.Prime) (hm : r ∈ ({2,3} : Finset ℕ))
        (hd : r ∣ p ^ f p * q ^ f q) : False := by
      rcases hr.dvd_or_dvd hd with h | h
      · have he := (Nat.prime_dvd_prime_iff_eq hr (hp p hps)).mp (hr.dvd_of_dvd_pow h)
        exact hpn (he ▸ hm)
      · have he := (Nat.prime_dvd_prime_iff_eq hr (hp q hqs)).mp (hr.dvd_of_dvd_pow h)
        exact hqn (he ▸ hm)
    rcases test _ (pairs p hps q hqs hne) with h | h
    · exact exclude 2 Nat.prime_two (by decide) h
    · exact exclude 3 Nat.prime_three (by decide) h
  have sub : s ⊆ insert 2 (insert 3 t) := by
    intro p hp'
    by_cases e : p = 2 ∨ p = 3
    · rcases e with rfl | rfl <;> simp
    · have ht : p ∈ t := Finset.mem_sdiff.mpr ⟨hp', by simpa using e⟩
      simp [ht]
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_insert_le 2 (insert 3 t)
  have h3 := Finset.card_insert_le 3 t
  omega

/-- Even without knowing the other Galois images, every finite selection
of exact local failures has product on the candidate list. -/
theorem profile (single : H1) (joint : H2) (E : RationalCurve)
    (hcm : (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants)
    (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧
      IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} (f p)) :
    (∏ p ∈ s, p ^ f p) ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ) := by
  have one (p : ℕ) (hp : p ∈ s) := single E hcm p (f p) (hs p hp).1 (hs p hp).2
  have two (p : ℕ) (hp : p ∈ s) (q : ℕ) (hq : q ∈ s) (hne : p ≠ q) :=
    (joint E hcm).1 p q (f p) (f q) hne (hs p hp) (hs q hq)
  have bound := small_support s f (fun p hp => (hs p hp).1) two
  have cases' : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases cases' with h | h | h | h
  · rw [Finset.card_eq_zero.mp h, Finset.prod_empty]
    decide
  · obtain ⟨p, he⟩ := Finset.card_eq_one.mp h
    have hsub : ({2,3,4,5,7,8,9,11,13,17,37} : Finset ℕ) ⊆ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ) := by decide +kernel
    have ha := one p (by simp [he])
    rw [he, Finset.prod_singleton]
    exact hsub ha
  · obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp h
    have hsub : ({6,10,12,14,15,20,21,24,28,36,40,44,56,104} : Finset ℕ) ⊆ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ) := by decide +kernel
    have ha := two p (by simp [he]) q (by simp [he]) hpq
    rw [he, Finset.prod_insert (by simp [hpq]), Finset.prod_singleton]
    exact hsub ha
  · obtain ⟨p, q, r, hpq, hpr, hqr, he⟩ := Finset.card_eq_three.mp h
    have hp : p ∈ s := by simp [he]
    have hq : q ∈ s := by simp [he]
    have hr : r ∈ s := by simp [he]
    have hx := (joint E hcm).2 p q r (f p) (f q) (f r) hpq hpr hqr
      (hs p hp) (hs q hq) (hs r hr)
    have ht := triple_table _ (one p hp) _ (one q hq) (two p hp q hq hpq)
      _ (one r hr) (two p hp r hr hpr) (two q hq r hr hqr) hx
    have hsub : ({60,120,168} : Finset ℕ) ⊆ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ) := by decide +kernel
    rw [he, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_insert (by simp [hqr]),
      Finset.prod_singleton, ← mul_assoc]
    exact hsub ht

/-- Reconstruct an exact constant from its specified bad levels.
An unexpected failure has a least exponent, and adjoining that exponent
to the known profile gives an allowed extension. -/
theorem certify (single : H1) (joint : H2) (E : RationalCurve)
    (hcm : (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants) {N : ℕ} (hN : 0 < N)
    (bad : ∀ p : ℕ, p.Prime → p ∣ N →
      IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} (N.factorization p))
    (exclude : ∀ p k : ℕ, p.Prime → ¬ p ∣ N →
      IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} k →
      N * p ^ k ∉ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ)) :
    HasSerreConstant E N := by
  classical
  refine ⟨hN, ?_⟩
  intro p hp
  by_cases hd : p ∣ N
  · exact Or.inr (bad p hp hd)
  refine Or.inl ⟨Nat.factorization_eq_zero_of_not_dvd hd, ?_⟩
  intro i hi
  by_contra hn
  have hex : ∃ k : ℕ, 0 < k ∧ ¬ ModSurjective E (p ^ k) := ⟨i, hi, hn⟩
  let k := Nat.find hex
  have hk : IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} k :=
    ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  let f := fun r : ℕ => if r = p then k else N.factorization r
  have hne (r : ℕ) (hr : r ∈ N.primeFactors) : r ≠ p :=
    fun e => hd (e ▸ Nat.dvd_of_mem_primeFactors hr)
  have hs : ∀ r ∈ insert p N.primeFactors, Nat.Prime r ∧
      IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (r ^ i)} (f r) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simpa only [f, if_pos rfl] using And.intro hp hk
    · have hpr := Nat.prime_of_mem_primeFactors hr
      rw [show f r = N.factorization r by simp [f, hne r hr]]
      exact ⟨hpr, bad r hpr (Nat.dvd_of_mem_primeFactors hr)⟩
  have hprod : (∏ r ∈ N.primeFactors, r ^ f r) = N := by
    apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hN.ne').symm
    apply Finset.prod_congr rfl
    intro r hr
    simp [f, hne r hr]
  have hlist := profile single joint E hcm _ _ hs
  have hnot : p ∉ N.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  rw [Finset.prod_insert hnot, hprod, show f p = k by simp [f], mul_comm] at hlist
  exact exclude p k hp hd hk hlist

theorem recognized (single : H1) (joint : H2) (E : RationalCurve)
    (hcm : (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants) {N : ℕ} (h : HasSerreConstant E N) :
    N ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ) := by
  have hs : ∀ p ∈ N.primeFactors, Nat.Prime p ∧
      IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} (N.factorization p) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr, ?_⟩
    rcases h.2 p hpr with ⟨hz, _⟩ | hbad
    · have h1 := (hpr.pow_dvd_iff_le_factorization (k := 1) h.1.ne').mp
        (by simpa using Nat.dvd_of_mem_primeFactors hp)
      omega
    · exact hbad
  have hlist := profile single joint E hcm _ _ hs
  rw [← Nat.prod_primeFactors_pow_factorization h.1.ne'] at hlist
  exact hlist

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1812_04133.main := by
  intro single joint families examples
  have pos : ∀ n ∈ ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ), 0 < n := by decide +kernel
  have union : ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,20,21,24,28,36,37,40,44,56,60,104,120,168} : Finset ℕ) =
      ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,21,24,28,40,56,104} : Finset ℕ) ∪ ({17,36,37,44,60,120,168} : Finset ℕ) := by decide +kernel
  apply Set.Subset.antisymm
  · rintro N ⟨j, hj, E, he, h⟩
    have hcm : (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants := he.symm ▸ hj
    have hmem := recognized single joint E hcm h
    rw [union, Finset.mem_union] at hmem
    rcases hmem with hfreq | hx
    · left
      apply Set.Infinite.mono _ (families N hfreq)
      rintro j' ⟨hj', E', he', bad, good⟩
      refine ⟨hj', E', he', ?_⟩
      apply certify single joint E' (he'.symm ▸ hj')
        (pos N (by rw [union]; exact Finset.mem_union_left _ hfreq)) bad
      intro p k hp hd hf hm
      exact hf.1.2 (good p k hp hd hf.1.1 hm)
    · right
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
        Finset.mem_singleton] using hx
  · intro N h
    rcases h with h | h
    · exact (show Set.Infinite {j : ℚ | OccursAt j N} from h).nonempty
    · have hx : N ∈ ({17,36,37,44,60,120,168} : Finset ℕ) := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
          Finset.mem_singleton] using h
      obtain ⟨E, hcm, bad⟩ := examples N hx
      refine ⟨(@WeierstrassCurve.j ℚ _ E.val E.property), hcm, E, rfl, ?_⟩
      apply certify single joint E hcm (pos N (by rw [union]; exact Finset.mem_union_right _ hx)) bad
      intro p k hp hd hf
      exact maximal_sporadic N hx _ (single E hcm p k hp hf)
        ((hp.coprime_iff_not_dvd.mpr hd).pow_left k)

end OMA.R_arxiv_1812_04133_R1

