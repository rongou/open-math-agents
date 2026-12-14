import OMAReductions.R_oeis_a361301_R2

-- Credit: @longvvy

open OMA.S_oeis_a361301

private def CanRepresentUpToSum (N : ℕ) : Prop :=
  0 < N ∧ ∀ k : ℕ, k ≤ ∑ d ∈ N.divisors, d → ∃ s ⊆ N.divisors, ∑ d ∈ s, d = k

private lemma sum_divisors_pow_two (a : ℕ) :
    ∑ d ∈ (2 ^ a).divisors, d = 2 ^ (a + 1) - 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hgeom : ∀ m : ℕ, (∑ x ∈ Finset.range (m + 1), 2 ^ x) + 1 = 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := hgeom a
  omega

private lemma canRep_pow_two (a : ℕ) : CanRepresentUpToSum (2 ^ a) := by
  refine ⟨by positivity, ?_⟩
  induction a with
  | zero =>
    intro k hk
    simp only [pow_zero, Nat.divisors_one, Finset.sum_singleton] at hk ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact ⟨∅, Finset.empty_subset _, by simp⟩
    · exact ⟨{1}, Finset.Subset.refl _, by simp⟩
  | succ a ih =>
    intro k hk
    have hdiv_sub : (2 ^ a).divisors ⊆ (2 ^ (a + 1)).divisors := by
      intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨dvd_trans hd.1 (pow_dvd_pow 2 (Nat.le_succ a)), by positivity⟩
    have hpow_mem : 2 ^ (a + 1) ∈ (2 ^ (a + 1)).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_rfl, by positivity⟩
    have hsum_succ : ∑ d ∈ (2 ^ (a + 1)).divisors, d =
        (∑ d ∈ (2 ^ a).divisors, d) + 2 ^ (a + 1) := by
      rw [Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_two]
      rw [Finset.sum_map, Finset.sum_map, Finset.sum_range_succ]
      simp [Function.Embedding.coeFn_mk]
    have hsum_val := sum_divisors_pow_two a
    by_cases hle : k ≤ ∑ d ∈ (2 ^ a).divisors, d
    · obtain ⟨s, hs, hsum⟩ := ih k hle
      exact ⟨s, hs.trans hdiv_sub, hsum⟩
    · have hk_ge : 2 ^ (a + 1) ≤ k := by omega
      have hk_rem : k - 2 ^ (a + 1) ≤ ∑ d ∈ (2 ^ a).divisors, d := by
        rw [hsum_succ] at hk
        omega
      obtain ⟨s, hs, hsum⟩ := ih (k - 2 ^ (a + 1)) hk_rem
      have hnot_mem : 2 ^ (a + 1) ∉ s := by
        intro hmem
        have hd_le : 2 ^ (a + 1) ≤ 2 ^ a :=
          Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors (hs hmem))
        have hlt : 2 ^ a < 2 ^ (a + 1) := by
          have hp2 : 0 < 2 ^ a := by positivity
          rw [pow_succ]
          omega
        omega
      refine ⟨insert (2 ^ (a + 1)) s, Finset.insert_subset_iff.mpr ⟨hpow_mem, hs.trans hdiv_sub⟩, ?_⟩
      rw [Finset.sum_insert hnot_mem, hsum]
      omega

private lemma divisors_mul_prime_of_not_dvd {N q : ℕ} (hN : 0 < N) (hq : q.Prime)
    (_hnd : ¬ q ∣ N) :
    (N * q).divisors = N.divisors ∪ N.divisors.image (· * q) := by
  ext x
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq,
    mul_eq_zero, not_or]
  constructor
  · rintro ⟨hx, -, -⟩
    by_cases hqx : q ∣ x
    · right
      obtain ⟨d, rfl⟩ := hqx
      refine ⟨d, ⟨?_, hN.ne'⟩, mul_comm d q⟩
      exact (Nat.mul_dvd_mul_iff_right hq.pos).mp (by simpa [mul_comm] using hx)
    · left
      refine ⟨?_, hN.ne'⟩
      have hcop : Nat.Coprime x q := (hq.coprime_iff_not_dvd.mpr hqx).symm
      exact hcop.dvd_of_dvd_mul_right hx
  · rintro (⟨hxN, _⟩ | ⟨d, ⟨hdN, _⟩, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_left hxN q, hN.ne', hq.ne_zero⟩
    · exact ⟨mul_dvd_mul_right hdN q, hN.ne', hq.ne_zero⟩

private lemma disjoint_divisors_image {N q : ℕ} (_hq : q.Prime) (hnd : ¬ q ∣ N) :
    Disjoint N.divisors (N.divisors.image (· * q)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_image] at hx2
  obtain ⟨d, _, rfl⟩ := hx2
  exact hnd (dvd_trans ⟨d, mul_comm d q⟩ (Nat.dvd_of_mem_divisors hx1))

private lemma canRep_mul_prime {N q : ℕ} (hN : CanRepresentUpToSum N) (hq : q.Prime)
    (hnd : ¬ q ∣ N) (hle : q ≤ (∑ d ∈ N.divisors, d) + 1) :
    CanRepresentUpToSum (N * q) := by
  rcases hN with ⟨hNpos, hNrep⟩
  refine ⟨mul_pos hNpos hq.pos, ?_⟩
  set σN := ∑ d ∈ N.divisors, d
  have hdiv_eq := divisors_mul_prime_of_not_dvd hNpos hq hnd
  have hdisj := disjoint_divisors_image hq hnd
  have hσ_mul : ∑ d ∈ (N * q).divisors, d = (q + 1) * σN := by
    rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image (by
      intro a _ b _ hab
      exact Nat.mul_right_cancel hq.pos hab)]
    have hsum_img : ∑ d ∈ N.divisors, d * q = σN * q := by
      rw [← Finset.sum_mul]
    rw [hsum_img]
    ring
  intro k hk
  rw [hσ_mul] at hk
  let t : ℕ := min (k / q) σN
  have ht_le : t ≤ σN := min_le_right _ _
  have hqt_le : q * t ≤ k := by
    calc
      q * t ≤ q * (k / q) := Nat.mul_le_mul_left q (min_le_left _ _)
      _ ≤ k := Nat.mul_div_le k q
  have hrem_le : k - q * t ≤ σN := by
    by_cases hcase : k / q ≤ σN
    · have ht_eq : t = k / q := min_eq_left hcase
      rw [ht_eq, ← Nat.mod_eq_sub_mul_div]
      have hmod : k % q < q := Nat.mod_lt k hq.pos
      omega
    · have ht_eq : t = σN := min_eq_right (le_of_not_ge hcase)
      rw [ht_eq]
      have hk' : k ≤ q * σN + σN := by linarith
      omega
  obtain ⟨s2, hs2, hsum2⟩ := hNrep t ht_le
  obtain ⟨s1, hs1, hsum1⟩ := hNrep (k - q * t) hrem_le
  have hs_disj : Disjoint s1 (s2.image (· * q)) :=
    Finset.disjoint_of_subset_left hs1
      (Finset.disjoint_of_subset_right (Finset.image_subset_image hs2) hdisj)
  refine ⟨s1 ∪ s2.image (· * q), ?_, ?_⟩
  · rw [hdiv_eq]
    exact Finset.union_subset (hs1.trans Finset.subset_union_left)
      ((Finset.image_subset_image hs2).trans Finset.subset_union_right)
  · rw [Finset.sum_union hs_disj, hsum1, Finset.sum_image (by
      intro a _ b _ hab
      exact Nat.mul_right_cancel hq.pos hab), ← Finset.sum_mul, hsum2, mul_comm t q]
    omega

private lemma canRep_finset (a : ℕ) (n : ℕ) :
    ∀ S : Finset ℕ, S.card = n →
      (∀ q ∈ S, q.Prime ∧ 2 < q ∧
        q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ S.filter (· < q), s).divisors, d) + 1) →
      CanRepresentUpToSum (2 ^ a * ∏ s ∈ S, s) := by
  induction n with
  | zero =>
    intro S hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simpa using canRep_pow_two a
  | succ n ih =>
    intro S hcard hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let q := S.max' hne
    have hq_mem : q ∈ S := Finset.max'_mem S hne
    let S' := S.erase q
    have hS'_card : S'.card = n := by
      rw [Finset.card_erase_of_mem hq_mem, hcard]
      omega
    have hfilter_eq : S.filter (· < q) = S' := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, S']
      constructor
      · rintro ⟨hxS, hxq⟩
        exact ⟨hxq.ne, hxS⟩
      · rintro ⟨hxne, hxS⟩
        exact ⟨hxS, lt_of_le_of_ne (Finset.le_max' S x hxS) hxne⟩
    have hfilter_sub : ∀ p ∈ S', S'.filter (· < p) = S.filter (· < p) := by
      intro p hp
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, S']
      constructor
      · rintro ⟨⟨_, hxS⟩, hxp⟩
        exact ⟨hxS, hxp⟩
      · rintro ⟨hxS, hxp⟩
        have hp_lt_q : p < q :=
          lt_of_le_of_ne (Finset.le_max' S p (Finset.mem_of_mem_erase hp))
            (Finset.ne_of_mem_erase hp)
        exact ⟨⟨(hxp.trans hp_lt_q).ne, hxS⟩, hxp⟩
    have hS' : ∀ p ∈ S', p.Prime ∧ 2 < p ∧
        p ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ S'.filter (· < p), s).divisors, d) + 1 := by
      intro p hp
      have hpS := hS p (Finset.mem_of_mem_erase hp)
      rw [hfilter_sub p hp]
      exact hpS
    have ih_rep := ih S' hS'_card hS'
    obtain ⟨hq_prime, hq_gt2, hq_bound⟩ := hS q hq_mem
    rw [hfilter_eq] at hq_bound
    have hnd : ¬ q ∣ 2 ^ a * ∏ s ∈ S', s := by
      intro hdvd
      rcases hq_prime.dvd_mul.mp hdvd with h2 | hprod
      · have hq2 := hq_prime.dvd_of_dvd_pow h2
        have : q ≤ 2 := Nat.le_of_dvd (by decide) hq2
        omega
      · obtain ⟨s, hs, hqs⟩ := Prime.exists_mem_finset_dvd hq_prime.prime hprod
        have hs_prime : s.Prime := (hS s (Finset.mem_of_mem_erase hs)).1
        have hsq : q = s := (Nat.prime_dvd_prime_iff_eq hq_prime hs_prime).mp hqs
        rw [← hsq] at hs
        exact (Finset.mem_erase.mp hs).1 rfl
    have hprod_eq : 2 ^ a * ∏ s ∈ S, s = (2 ^ a * ∏ s ∈ S', s) * q := by
      rw [← Finset.mul_prod_erase S (fun s => s) hq_mem]
      ring
    rw [hprod_eq]
    exact canRep_mul_prime ih_rep hq_prime hnd hq_bound

theorem OMA.solution : OMA.R_oeis_a361301_R2.H1 := by
  intro a r _ hodd hsq hbound
  have hr_ne : r ≠ 0 := by
    intro h0
    subst h0
    exact (by decide : ¬ Odd 0) hodd
  have hrep : CanRepresentUpToSum (2 ^ a * r) := by
    have hprod : ∏ s ∈ r.primeFactors, s = r := by
      have := Nat.prod_primeFactors_of_squarefree hsq
      exact this
    rw [← hprod]
    apply canRep_finset a r.primeFactors.card r.primeFactors rfl
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ r := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := by
      intro h2
      subst h2
      exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hq_dvd)) hodd
    have hq_gt2 : 2 < q := lt_of_le_of_ne hq_prime.two_le hq_ne2.symm
    exact ⟨hq_prime, hq_gt2, hbound q hq_prime hq_dvd⟩
  refine ⟨hrep.1, fun k _ hkN => ?_⟩
  have hmem : 2 ^ a * r ∈ (2 ^ a * r).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_rfl, hrep.1.ne'⟩
  have hN_le : 2 ^ a * r ≤ ∑ d ∈ (2 ^ a * r).divisors, d :=
    Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem
  exact hrep.2 k (hkN.trans hN_le)
