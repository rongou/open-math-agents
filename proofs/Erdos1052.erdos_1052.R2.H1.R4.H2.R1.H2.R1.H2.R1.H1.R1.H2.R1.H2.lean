import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1.H3.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1.H3.R1.H3.lean

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1.H3.R1.H3`

Proves boundedness of unitary perfect numbers with at most `k` distinct prime
factors (`n.primeFactors.card ≤ k → n ≤ M(k)`) by combining the multiplicative
unitary-divisor sum identity with an inductive positive gap lower bound on products
`∏ p ∈ S, (1 + (x p : ℚ)⁻¹) < r`.
-/

open scoped BigOperators

private lemma prod_primeFactors_pow_factorization {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma prime_dvd_prod_pow_iff {n : ℕ} (S : Finset ℕ) (hS : S ⊆ n.primeFactors)
    {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ S, q ^ n.factorization q) ↔ p ∈ S := by
  constructor
  · intro hd
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hS hqS)
    have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq'
    rwa [hpeq]
  · intro hpS
    have hmem : p ∈ n.primeFactors := hS hpS
    have hpos : 0 < n.factorization p := by
      have hne : n.factorization p ≠ 0 := by
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      omega
    have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    exact h1.trans (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hpS)

private lemma unitary_prod_eq_two_mul {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rcases hup with ⟨hsum, hpos⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt hpos
  let U : Finset ℕ := insert n (Erdos1052.properUnitaryDivisors n)
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    rw [Finset.sum_insert hnotmem, hsum]
    omega
  have hmemU : ∀ d : ℕ, d ∈ U ↔ d ∣ n ∧ d.Coprime (n / d) := by
    intro d
    simp only [U, Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro (rfl | ⟨_, hd, hcop⟩)
      · exact ⟨dvd_refl _, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right _⟩
      · exact ⟨hd, hcop⟩
    · rintro ⟨hd, hcop⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
      have hdle : d ≤ n := Nat.le_of_dvd hpos hd
      rcases lt_or_eq_of_le hdle with hlt | rfl
      · exact Or.inr ⟨⟨hdpos, hlt⟩, hd, hcop⟩
      · exact Or.inl rfl
  rw [← hsumU, Finset.prod_one_add]
  refine Finset.sum_nbij (fun S => ∏ p ∈ S, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [hmemU]
    let d := ∏ p ∈ S, p ^ n.factorization p
    let e := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
    have hmul : d * e = n := by
      dsimp only [d, e]
      rw [mul_comm, Finset.prod_sdiff hS]
      exact prod_primeFactors_pow_factorization hn0
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdp
      · rw [hd0, zero_mul] at hmul; exact absurd hmul.symm hn0
      · exact hdp
    have hdvd : d ∣ n := ⟨e, hmul.symm⟩
    have hdiv : n / d = e := by
      rw [← hmul, Nat.mul_div_cancel_left e hdpos]
    refine ⟨hdvd, ?_⟩
    rw [hdiv]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hne : p ≠ q := by
      intro hEq
      subst hEq
      exact (Finset.mem_sdiff.mp hq).2 hp
    exact ((Nat.coprime_primes hpp hqp).mpr hne).pow _ _
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    dsimp only at heq
    ext p
    by_cases hp : p.Prime
    · rw [← prime_dvd_prod_pow_iff S₁ hS₁ hp, heq, prime_dvd_prod_pow_iff S₂ hS₂ hp]
    · constructor
      · intro h; exact absurd (Nat.prime_of_mem_primeFactors (hS₁ h)) hp
      · intro h; exact absurd (Nat.prime_of_mem_primeFactors (hS₂ h)) hp
  · intro d hd
    rw [Finset.mem_coe, hmemU] at hd
    rcases hd with ⟨hdvd, hcop⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hpos
    have hd0 : d ≠ 0 := Nat.ne_of_gt hdpos
    have hnd0 : n / d ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at this
      exact hn0 this.symm
    refine ⟨d.primeFactors, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powerset]
      exact Nat.primeFactors_mono hdvd hn0
    · have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnotdvd : ¬ p ∣ n / d := fun h =>
          hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
      dsimp only
      rw [Finset.prod_congr rfl (fun p hp => by rw [hfac p hp])]
      exact prod_primeFactors_pow_factorization hd0

private lemma prod_pos_of_pos (S : Finset ℕ) (x : ℕ → ℕ) (hx : ∀ p ∈ S, 0 < x p) :
    (0 : ℚ) < ∏ p ∈ S, (1 + (x p : ℚ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hpq : (0 : ℚ) < (x p : ℚ) := by exact_mod_cast hx p hp
  positivity

private lemma exists_gap : ∀ (K : ℕ) (r : ℚ), 0 < r →
    ∃ δ : ℚ, 0 < δ ∧ ∀ (S : Finset ℕ) (x : ℕ → ℕ), S.card ≤ K → (∀ p ∈ S, 0 < x p) →
      (∏ p ∈ S, (1 + (x p : ℚ)⁻¹)) < r → (∏ p ∈ S, (1 + (x p : ℚ)⁻¹)) ≤ r - δ
  | 0, r, hr => by
    by_cases h1 : (1 : ℚ) < r
    · refine ⟨r - 1, by linarith, fun S _ hcard _ _ => ?_⟩
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hS
      simp
    · refine ⟨1, by norm_num, fun S _ hcard _ hlt => ?_⟩
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hS
      simp at hlt
      linarith
  | K + 1, r, hr => by
    classical
    obtain ⟨δ₀, hδ₀, h0⟩ := exists_gap K r hr
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * r / δ₀)
    let M : ℕ := max M₀ 1
    have hM_ge1 : 1 ≤ M := le_max_right _ _
    have hM_gt : 2 * r / δ₀ < (M : ℚ) := lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
    have hbranch : ∀ m : ℕ, 1 ≤ m →
        ∃ δ : ℚ, 0 < δ ∧ ∀ (S' : Finset ℕ) (x : ℕ → ℕ), S'.card ≤ K → (∀ p ∈ S', 0 < x p) →
          (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) < r * (m : ℚ) / ((m : ℚ) + 1) →
          (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) ≤ r * (m : ℚ) / ((m : ℚ) + 1) - δ := by
      intro m hm
      have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      exact exists_gap K (r * (m : ℚ) / ((m : ℚ) + 1)) (by positivity)
    let δfn (m : ℕ) : ℚ :=
      if h : 1 ≤ m then (hbranch m h).choose else 1
    have hδfn_pos (m : ℕ) : 0 < δfn m := by
      dsimp only [δfn]
      split_ifs with h
      · exact (hbranch m h).choose_spec.1
      · norm_num
    let D : Finset ℚ := insert (δ₀ / 2) ((Finset.Ico 1 M).image δfn)
    have hDne : D.Nonempty := ⟨δ₀ / 2, Finset.mem_insert_self _ _⟩
    let δ : ℚ := D.min' hDne
    have hδ_pos : 0 < δ := by
      have hmem : δ ∈ D := Finset.min'_mem D hDne
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [h]; linarith
      · obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp h
        rw [← hm_eq]
        exact hδfn_pos m
    have hδ_le0 : δ ≤ δ₀ / 2 := Finset.min'_le D _ (Finset.mem_insert_self _ _)
    have hδ_lem : ∀ m ∈ Finset.Ico 1 M, δ ≤ δfn m := fun m hm =>
      Finset.min'_le D _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δfn hm))
    refine ⟨δ, hδ_pos, ?_⟩
    intro S x hcard hxpos hPlt
    by_cases hsmall : S.card ≤ K
    · have := h0 S x hsmall hxpos hPlt
      linarith
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p₀, hp₀S, _⟩ := Finset.exists_min_image S x hSne
      let m := x p₀
      have hm_pos : 0 < m := hxpos p₀ hp₀S
      have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
      let S' := S.erase p₀
      have hS'card : S'.card ≤ K := by
        dsimp only [S']
        rw [Finset.card_erase_of_mem hp₀S]
        omega
      have hS'pos : ∀ p ∈ S', 0 < x p := fun p hp => hxpos p (Finset.mem_of_mem_erase hp)
      have hPsplit : (∏ p ∈ S, (1 + (x p : ℚ)⁻¹)) =
          (1 + (m : ℚ)⁻¹) * (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) := by
        rw [← Finset.mul_prod_erase S _ hp₀S]
      have hP'pos : 0 < ∏ p ∈ S', (1 + (x p : ℚ)⁻¹) := prod_pos_of_pos S' x hS'pos
      have hm_factor_gt : (1 : ℚ) < 1 + (m : ℚ)⁻¹ := by
        have : (0 : ℚ) < (m : ℚ)⁻¹ := inv_pos.mpr hmq
        linarith
      by_cases hmM : M ≤ m
      · have hP'lt : (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) < r := by
          have : (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) <
              (1 + (m : ℚ)⁻¹) * (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) :=
            lt_mul_of_one_lt_left hP'pos hm_factor_gt
          linarith
        have hP'le : (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) ≤ r - δ₀ := h0 S' x hS'card hS'pos hP'lt
        have hrm : r * (m : ℚ)⁻¹ ≤ δ₀ / 2 := by
          have hMm : (M : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmM
          have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_ge1
          have h1 : 2 * r < (M : ℚ) * δ₀ := (div_lt_iff₀ hδ₀).mp hM_gt
          have h2 : 2 * r ≤ (m : ℚ) * δ₀ := by nlinarith
          rw [← div_eq_mul_inv, div_le_iff₀ hmq]
          linarith
        have h1 : (1 + (m : ℚ)⁻¹) * (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) ≤ (1 + (m : ℚ)⁻¹) * (r - δ₀) :=
          mul_le_mul_of_nonneg_left hP'le (by positivity)
        have h2 : (r - δ₀) * (m : ℚ)⁻¹ ≤ r * (m : ℚ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [hPsplit]
        linarith
      · have hm_mem : m ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hm_pos, by omega⟩
        have hfac_eq : (1 + (m : ℚ)⁻¹) = ((m : ℚ) + 1) / (m : ℚ) := by
          field_simp
        have hP'lt : (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) < r * (m : ℚ) / ((m : ℚ) + 1) := by
          rw [hPsplit, hfac_eq] at hPlt
          have hmul : ((m : ℚ) + 1) * (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) < r * (m : ℚ) := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hmq] at hPlt
            exact hPlt
          exact (lt_div_iff₀ (by positivity : (0 : ℚ) < (m : ℚ) + 1)).mpr (by linarith)
        have hm1 : 1 ≤ m := hm_pos
        have hspec := (hbranch m hm1).choose_spec.2 S' x hS'card hS'pos hP'lt
        have hδm_eq : (hbranch m hm1).choose = δfn m := by
          simp only [δfn, dif_pos hm1]
        rw [hδm_eq] at hspec
        have hδm_pos : 0 < δfn m := hδfn_pos m
        have h1 : (1 + (m : ℚ)⁻¹) * (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) ≤
            (1 + (m : ℚ)⁻¹) * (r * (m : ℚ) / ((m : ℚ) + 1) - δfn m) :=
          mul_le_mul_of_nonneg_left hspec (by positivity)
        have h2 : (1 + (m : ℚ)⁻¹) * (r * (m : ℚ) / ((m : ℚ) + 1) - δfn m) =
            r - (1 + (m : ℚ)⁻¹) * δfn m := by
          rw [hfac_eq]
          field_simp
        have h3 : δfn m ≤ (1 + (m : ℚ)⁻¹) * δfn m :=
          le_mul_of_one_le_left hδm_pos.le hm_factor_gt.le
        have h4 : δ ≤ δfn m := hδ_lem m hm_mem
        rw [hPsplit]
        linarith

private lemma exists_bound_of_prod_eq_two (k : ℕ) :
    ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ k → ∀ x : ℕ → ℕ,
      (∀ p ∈ S, 0 < x p) →
      (∏ p ∈ S, (1 + x p)) = 2 * (∏ p ∈ S, x p) →
      ∀ p ∈ S, x p ≤ B := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap k 2 (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 : ℚ) / δ)
  refine ⟨B, ?_⟩
  intro S hcard x hxpos heq p₀ hp₀S
  have hprod_pos : (0 : ℚ) < ∏ p ∈ S, (x p : ℚ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast hxpos p hp)
  have heqq : (∏ p ∈ S, (1 + (x p : ℚ))) = 2 * (∏ p ∈ S, (x p : ℚ)) := by
    have h := congrArg (Nat.cast (R := ℚ)) heq
    push_cast at h
    exact h
  have hprod_div : (∏ p ∈ S, (1 + (x p : ℚ))) / (∏ p ∈ S, (x p : ℚ)) =
      ∏ p ∈ S, (1 + (x p : ℚ)⁻¹) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpq : (x p : ℚ) ≠ 0 := by exact_mod_cast (hxpos p hp).ne'
    rw [add_div, div_self hpq, one_div, add_comm]
  have hmain : (∏ p ∈ S, (1 + (x p : ℚ)⁻¹)) = 2 := by
    rw [← hprod_div, heqq, mul_div_cancel_right₀ 2 hprod_pos.ne']
  let S' := S.erase p₀
  have hS'card : S'.card ≤ k := (Finset.card_erase_le).trans hcard
  have hS'pos : ∀ p ∈ S', 0 < x p := fun p hp => hxpos p (Finset.mem_of_mem_erase hp)
  have hPsplit : (1 + (x p₀ : ℚ)⁻¹) * (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) = 2 := by
    dsimp only [S']
    rw [Finset.mul_prod_erase S (fun p => (1 + (x p : ℚ)⁻¹)) hp₀S]
    exact hmain
  have hx0_pos : (0 : ℚ) < (x p₀ : ℚ) := by exact_mod_cast hxpos p₀ hp₀S
  have hinv_pos : (0 : ℚ) < (x p₀ : ℚ)⁻¹ := inv_pos.mpr hx0_pos
  have hP'pos : 0 < ∏ p ∈ S', (1 + (x p : ℚ)⁻¹) := prod_pos_of_pos S' x hS'pos
  have hP'lt : (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) < 2 := by
    have : (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) <
        (1 + (x p₀ : ℚ)⁻¹) * (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) :=
      lt_mul_of_one_lt_left hP'pos (by linarith)
    linarith
  have hP'le : (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) ≤ 2 - δ := hgap S' x hS'card hS'pos hP'lt
  have hstep : δ ≤ (x p₀ : ℚ)⁻¹ * 2 := by
    have h1 : (x p₀ : ℚ)⁻¹ * (∏ p ∈ S', (1 + (x p : ℚ)⁻¹)) ≤ (x p₀ : ℚ)⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left hP'lt.le hinv_pos.le
    linarith
  have hx0_le : (x p₀ : ℚ) ≤ 2 / δ := by
    rw [le_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left hstep hx0_pos.le
    have hcancel : (x p₀ : ℚ) * ((x p₀ : ℚ)⁻¹ * 2) = 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ hx0_pos.ne', one_mul]
    linarith
  have hx0_lt_B : (x p₀ : ℚ) ≤ (B : ℚ) := hx0_le.trans hB.le
  exact_mod_cast hx0_lt_B

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro k
  obtain ⟨B, hB⟩ := exists_bound_of_prod_eq_two k
  let B' := max B 1
  refine ⟨B' ^ k, ?_⟩
  intro n hup hcard
  have hn0 : n ≠ 0 := Nat.ne_of_gt hup.2
  have hprod := unitary_prod_eq_two_mul hup
  have hfac := prod_primeFactors_pow_factorization hn0
  have heq : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
      2 * (∏ p ∈ n.primeFactors, p ^ n.factorization p) := by
    rw [hfac]
    exact hprod
  have hpos : ∀ p ∈ n.primeFactors, 0 < p ^ n.factorization p :=
    fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hbound : ∀ p ∈ n.primeFactors, p ^ n.factorization p ≤ B' := fun p hp =>
    (hB n.primeFactors hcard (fun q => q ^ n.factorization q) hpos heq p hp).trans (le_max_left B 1)
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hfac.symm
    _ ≤ ∏ _p ∈ n.primeFactors, B' := Finset.prod_le_prod' hbound
    _ = B' ^ n.primeFactors.card := by simp
    _ ≤ B' ^ k := Nat.pow_le_pow_right (le_max_right B 1) hcard
