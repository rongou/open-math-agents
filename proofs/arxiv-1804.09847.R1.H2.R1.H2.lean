import OMAReductions.R_arxiv_1804_09847_R1_H2_R1

namespace PolyMertens

open OMA.S_arxiv_1804_09847 Polynomial

open scoped Classical

private lemma mem_monicOfDegree_iff {K : Type} [Field K] [Fintype K] (d : ℕ) (P : K[X]) :
    P ∈ monicOfDegree K d ↔ P.Monic ∧ P.natDegree = d := by
  constructor
  · intro hP
    unfold monicOfDegree at hP
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hP
    have hdeg_sum : (∑ i : Fin d, C (c i) * X ^ (i : ℕ)).degree < (X ^ d : K[X]).degree := by
      rw [degree_X_pow]
      have hfin : ∀ s : Finset (Fin d),
          (∑ i ∈ s, C (c i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, degree_zero]
          exact WithBot.bot_lt_coe d
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (degree_add_le _ _).trans_lt (max_lt
            ((degree_C_mul_X_pow_le (a : ℕ) (c a)).trans_lt (WithBot.coe_lt_coe.mpr a.isLt)) ih)
      exact hfin Finset.univ
    refine ⟨(monic_X_pow d).add_of_left hdeg_sum, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt hdeg_sum, natDegree_X_pow]
  · rintro ⟨hmon, hdeg⟩
    unfold monicOfDegree
    refine Finset.mem_image.mpr ⟨fun i : Fin d => P.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext k
    rw [coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hk : k < d
    · have hne : k ≠ d := Nat.ne_of_lt hk
      rw [if_neg hne, zero_add]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi
        have hik : k ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
        exact if_neg hik
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum0 : ∑ i : Fin d, (if k = (i : ℕ) then P.coeff (i : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        exact if_neg (by omega)
      rw [hsum0, add_zero]
      by_cases heq : k = d
      · subst heq
        rw [if_pos rfl, ← hdeg]
        exact hmon.leadingCoeff.symm
      · rw [if_neg heq]
        exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma monic_multiset_prod {K : Type} [Field K] (s : Multiset K[X])
    (hs : ∀ P ∈ s, P.Monic) : s.prod.Monic := by
  induction s using Multiset.induction_on with
  | empty => exact monic_one
  | cons P t ih =>
    rw [Multiset.prod_cons]
    exact (hs P (Multiset.mem_cons_self P t)).mul
      (ih fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))

private lemma sum_deg_mul_card_irred {K : Type} [Field K] [Fintype K] {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d * ((monicOfDegree K d).filter Irreducible).card = (Fintype.card K) ^ n := by
  have hq_gt : 1 < Fintype.card K := Fintype.one_lt_card
  let q := Fintype.card K
  let F : K[X] := X ^ (q ^ n) - X
  have hF_ne : F ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero K hn.ne' hq_gt
  have hF_deg : F.natDegree = q ^ n := FiniteField.X_pow_card_pow_sub_X_natDegree_eq K hn.ne' hq_gt
  have hF_sep : F.Separable := by
    obtain ⟨p, hp⟩ := CharP.exists K
    have : CharP K p := hp
    obtain ⟨m, _, hm⟩ := FiniteField.card K p
    have hpq : p ∣ q := by
      have : p ∣ p ^ (m : ℕ) := dvd_pow_self p m.ne_zero
      rwa [← hm] at this
    exact galois_poly_separable p (q ^ n) (dvd_pow hpq hn.ne')
  have hF_sqf : Squarefree F := hF_sep.squarefree
  set s := UniqueFactorizationMonoid.normalizedFactors F
  have hs_nodup : s.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro P
    by_contra hgt
    have h2 : 2 ≤ s.count P := by omega
    have hle : P ::ₘ P ::ₘ 0 ≤ s := by
      rw [Multiset.le_iff_count]
      intro Q
      by_cases hQP : Q = P
      · subst hQP
        simp only [Multiset.count_cons_self, Multiset.count_zero]
        omega
      · simp only [Multiset.count_cons_of_ne hQP, Multiset.count_zero]
        exact Nat.zero_le _
    have hmul : P * P ∣ s.prod := by
      have := Multiset.prod_dvd_prod_of_le hle
      simpa only [Multiset.prod_cons, Multiset.prod_zero, mul_one] using this
    have hdvd : P * P ∣ F := hmul.trans (UniqueFactorizationMonoid.prod_normalizedFactors hF_ne).dvd
    have hmem : P ∈ s := Multiset.count_pos.mp (by omega)
    have hirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hmem
    exact hirr.not_isUnit (hF_sqf P hdvd)
  have h0_notMem : (0 : K[X]) ∉ s := UniqueFactorizationMonoid.zero_notMem_normalizedFactors F
  have hF_mon : F.Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    have h2 : 1 < q ^ n := by
      have h1 : q ^ 1 ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
      rw [pow_one] at h1
      omega
    exact_mod_cast h2
  have hs_prod : s.prod = F := by
    have hprod_mon : s.prod.Monic :=
      monic_multiset_prod s fun P hP => ((Polynomial.mem_normalizedFactors_iff hF_ne).mp hP).2.1
    exact eq_of_monic_of_associated hprod_mon hF_mon
      (UniqueFactorizationMonoid.prod_normalizedFactors hF_ne)
  have hsum_deg : ∑ P ∈ s.toFinset, P.natDegree = q ^ n := by
    rw [← hF_deg, ← hs_prod, natDegree_multiset_prod s h0_notMem]
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hs_nodup]
  have hmem_s : ∀ P : K[X], P ∈ s.toFinset ↔ Irreducible P ∧ P.Monic ∧ P.natDegree ∣ n := by
    intro P
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hF_ne]
    constructor
    · rintro ⟨hirr, hmon, hdvd⟩
      refine ⟨hirr, hmon, ?_⟩
      have hdvd' : P ∣ X ^ (Nat.card K) ^ n - X := by
        rwa [Nat.card_eq_fintype_card]
      exact (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mpr hdvd'
    · rintro ⟨hirr, hmon, hdeg_dvd⟩
      refine ⟨hirr, hmon, ?_⟩
      have hdvd' := (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp hdeg_dvd
      rwa [Nat.card_eq_fintype_card] at hdvd'
  rw [← hsum_deg]
  have hmaps : ∀ P ∈ s.toFinset, P.natDegree ∈ n.divisors := by
    intro P hP
    exact Nat.mem_divisors.mpr ⟨((hmem_s P).mp hP).2.2, hn.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hfilt : s.toFinset.filter (fun P => P.natDegree = d) = (monicOfDegree K d).filter Irreducible := by
    ext P
    simp only [Finset.mem_filter, hmem_s, mem_monicOfDegree_iff]
    constructor
    · rintro ⟨⟨hirr, hmon, _⟩, hdeg⟩
      exact ⟨⟨hmon, hdeg⟩, hirr⟩
    · rintro ⟨⟨hmon, hdeg⟩, hirr⟩
      exact ⟨⟨hirr, hmon, hdeg ▸ hd_dvd⟩, hdeg⟩
  rw [hfilt]
  have hconst : ∑ P ∈ (monicOfDegree K d).filter Irreducible, P.natDegree =
      ∑ _P ∈ (monicOfDegree K d).filter Irreducible, d := by
    refine Finset.sum_congr rfl fun P hP => ?_
    exact ((mem_monicOfDegree_iff d P).mp (Finset.mem_filter.mp hP).1).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_irred_le_card_pow {K : Type} [Field K] [Fintype K] {d : ℕ} (hd : 0 < d) :
    ((monicOfDegree K d).filter Irreducible).card ≤ (Fintype.card K) ^ d := by
  have h1 : d * ((monicOfDegree K d).filter Irreducible).card ≤
      ∑ e ∈ d.divisors, e * ((monicOfDegree K e).filter Irreducible).card :=
    Finset.single_le_sum (f := fun e => e * ((monicOfDegree K e).filter Irreducible).card)
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self d hd.ne')
  rw [sum_deg_mul_card_irred hd] at h1
  exact (Nat.le_mul_of_pos_left _ hd).trans h1

private lemma sum_partial_log_eq_harmonic {K : Type} [Field K] [Fintype K] (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M,
      (((monicOfDegree K d).filter Irreducible).card : ℝ) *
        (∑ i ∈ Finset.range (M / d), ((Fintype.card K : ℝ) ^ d)⁻¹ ^ (i + 1) / ((i : ℝ) + 1)) =
      (harmonic M : ℝ) := by
  let π : ℕ → ℕ := fun d => ((monicOfDegree K d).filter Irreducible).card
  let qR : ℝ := (Fintype.card K : ℝ)
  have hqR_pos : 0 < qR := Nat.cast_pos.mpr Fintype.card_pos
  have hlhs :
      ∑ d ∈ Finset.Icc 1 M,
        (π d : ℝ) * (∑ i ∈ Finset.range (M / d), (qR ^ d)⁻¹ ^ (i + 1) / ((i : ℝ) + 1)) =
      ∑ x ∈ (Finset.Icc 1 M).sigma (fun d => Finset.range (M / d)),
        ((x.1 * π x.1 : ℕ) : ℝ) * (qR ^ (x.1 * (x.2 + 1)))⁻¹ / ((x.1 * (x.2 + 1) : ℕ) : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    dsimp only
    rw [inv_pow, ← pow_mul]
    push_cast
    field_simp [hd_ne]
  have hrhs :
      (harmonic M : ℝ) =
      ∑ y ∈ (Finset.Icc 1 M).sigma (fun n => n.divisors),
        ((y.2 * π y.2 : ℕ) : ℝ) * (qR ^ y.1)⁻¹ / (y.1 : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hqn_ne : qR ^ n ≠ 0 := (pow_pos hqR_pos n).ne'
    have hsum_nat : (∑ d ∈ n.divisors, ((d * π d : ℕ) : ℝ)) = qR ^ n := by
      have := congrArg (fun m : ℕ => (m : ℝ)) (sum_deg_mul_card_irred (K := K) hn_pos)
      simpa only [Nat.cast_sum, Nat.cast_pow] using this
    rw [← Finset.sum_div, ← Finset.sum_mul, hsum_nat, mul_inv_cancel₀ hqn_ne, one_div,
      Rat.cast_inv, Rat.cast_natCast]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun x _ => ⟨x.1 * (x.2 + 1), x.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma] at hx ⊢
    obtain ⟨hd, hi⟩ := hx
    have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hd).1
    have hi_lt : x.2 < M / x.1 := Finset.mem_range.mp hi
    have hmul_le : x.1 * (x.2 + 1) ≤ M :=
      (Nat.mul_le_mul_left x.1 hi_lt).trans (Nat.mul_div_le M x.1)
    have hmul_pos : 1 ≤ x.1 * (x.2 + 1) := Nat.mul_pos hd1 (Nat.succ_pos x.2)
    refine ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right x.1 (x.2 + 1), Nat.ne_of_gt hmul_pos⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hd1 : 1 ≤ x₁.1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hx₁).1).1
    have h2 : x₁.1 = x₂.1 := congrArg Sigma.snd heq
    have h1 : x₁.1 * (x₁.2 + 1) = x₂.1 * (x₂.2 + 1) := congrArg Sigma.fst heq
    rw [h2] at h1
    have h3 : x₁.2 + 1 = x₂.2 + 1 := Nat.eq_of_mul_eq_mul_left (by omega) h1
    cases x₁; cases x₂
    simp only [Sigma.mk.inj_iff]
    exact ⟨h2, by simpa using Nat.succ.inj h3⟩
  · intro y hy
    rw [Finset.mem_sigma] at hy
    obtain ⟨hn, hd⟩ := hy
    have hn1 : 1 ≤ y.1 := (Finset.mem_Icc.mp hn).1
    have hnM : y.1 ≤ M := (Finset.mem_Icc.mp hn).2
    have hd_dvd : y.2 ∣ y.1 := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hd_dvd hn1
    have hd_le : y.2 ≤ M := (Nat.le_of_dvd hn1 hd_dvd).trans hnM
    have hk_pos : 0 < y.1 / y.2 := Nat.div_pos (Nat.le_of_dvd hn1 hd_dvd) hd_pos
    have hk_le : y.1 / y.2 ≤ M / y.2 := Nat.div_le_div_right hnM
    refine ⟨⟨y.2, y.1 / y.2 - 1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      dsimp only
      exact ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, Finset.mem_range.mpr (by omega)⟩
    · have hmul : y.2 * (y.1 / y.2 - 1 + 1) = y.1 := by
        rw [Nat.sub_add_cancel hk_pos, Nat.mul_div_cancel' hd_dvd]
      cases y
      simp only [Sigma.mk.inj_iff]
      exact ⟨hmul, HEq.rfl⟩
  · intro x _
    rfl

private lemma sq_le_two_mul_two_pow (m : ℕ) : m ^ 2 ≤ 2 * 2 ^ m := by
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n + 4 =>
    have ih := sq_le_two_mul_two_pow (n + 3)
    have hstep : (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := by
      calc (n + 4) ^ 2 = n ^ 2 + 8 * n + 16 := by ring
        _ ≤ 2 * n ^ 2 + 12 * n + 18 := by omega
        _ = 2 * (n + 3) ^ 2 := by ring
    calc (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := hstep
      _ ≤ 2 * (2 * 2 ^ (n + 3)) := Nat.mul_le_mul_left 2 ih
      _ = 2 * 2 ^ (n + 4) := by rw [pow_succ]; ring

private lemma tail_bound {K : Type} [Field K] [Fintype K] {M : ℕ} (hM : 0 < M) :
    |(∑ d ∈ Finset.Icc 1 M,
        (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) -
      (harmonic M : ℝ)| ≤ 16 / (M : ℝ) := by
  let π : ℕ → ℕ := fun d => ((monicOfDegree K d).filter Irreducible).card
  let q := Fintype.card K
  let qR : ℝ := (q : ℝ)
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR_pos : 0 < qR := by positivity
  rw [← sum_partial_log_eq_harmonic (K := K) M, ← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      |(π d : ℝ) * -Real.log (1 - (qR ^ d)⁻¹) -
        (π d : ℝ) * ∑ i ∈ Finset.range (M / d), (qR ^ d)⁻¹ ^ (i + 1) / ((i : ℝ) + 1)| ≤
        16 / ((M : ℝ) ^ 2) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdM : d ≤ M := (Finset.mem_Icc.mp hd).2
    let x : ℝ := (qR ^ d)⁻¹
    have hqd_ge2 : (2 : ℕ) ≤ q ^ d := by
      calc 2 ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd1
    have hqd_ge2R : (2 : ℝ) ≤ qR ^ d := by
      dsimp only [qR]
      exact_mod_cast hqd_ge2
    have hx_pos : 0 < x := inv_pos.mpr (pow_pos hqR_pos d)
    have hx_le_half : x ≤ 1 / 2 := by
      dsimp [x]
      rw [one_div]
      exact inv_anti₀ (by norm_num) hqd_ge2R
    have hx_abs : |x| = x := abs_of_pos hx_pos
    have hx_lt1 : |x| < 1 := by linarith
    have hlog_err : |-Real.log (1 - x) - ∑ i ∈ Finset.range (M / d), x ^ (i + 1) / ((i : ℝ) + 1)| ≤
        x ^ (M / d + 1) / (1 - x) := by
      have h := Real.abs_log_sub_add_sum_range_le hx_lt1 (M / d)
      rw [hx_abs] at h
      have heq : -Real.log (1 - x) - ∑ i ∈ Finset.range (M / d), x ^ (i + 1) / ((i : ℝ) + 1) =
          -((∑ i ∈ Finset.range (M / d), x ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - x)) := by ring
      rw [heq, abs_neg]
      exact h
    have h1_sub : (1 / 2 : ℝ) ≤ 1 - x := by linarith
    have hdiv_le : x ^ (M / d + 1) / (1 - x) ≤ 2 * x ^ (M / d + 1) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hx_pos.le (M / d + 1)]
    have hpi_le : (π d : ℝ) ≤ qR ^ d := by
      dsimp only [π, qR, q]
      exact_mod_cast card_irred_le_card_pow (K := K) hd1
    have hdk_ge : (M + 1) / 2 ≤ d * (M / d) := by
      have hdiv_pos : 1 ≤ M / d := Nat.div_pos hdM hd1
      have hlt : M < d * (M / d + 1) := Nat.lt_mul_div_succ M hd1
      have hd_le : d ≤ d * (M / d) := Nat.le_mul_of_pos_right d hdiv_pos
      rw [mul_add, mul_one] at hlt
      omega
    have hM_sq : M ^ 2 ≤ 8 * q ^ (d * (M / d)) := by
      let m := (M + 1) / 2
      have hM_le : M ≤ 2 * m := by omega
      have hpow1 : 2 ^ m ≤ 2 ^ (d * (M / d)) := Nat.pow_le_pow_right (by decide) hdk_ge
      have hpow2 : 2 ^ (d * (M / d)) ≤ q ^ (d * (M / d)) := Nat.pow_le_pow_left hq2 _
      have hsq := sq_le_two_mul_two_pow m
      calc M ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hM_le 2
        _ = 4 * m ^ 2 := by ring
        _ ≤ 4 * (2 * 2 ^ m) := Nat.mul_le_mul_left 4 hsq
        _ = 8 * 2 ^ m := by ring
        _ ≤ 8 * 2 ^ (d * (M / d)) := Nat.mul_le_mul_left 8 hpow1
        _ ≤ 8 * q ^ (d * (M / d)) := Nat.mul_le_mul_left 8 hpow2
    have hM_sqR : (M : ℝ) ^ 2 ≤ 8 * qR ^ (d * (M / d)) := by
      dsimp only [qR]
      exact_mod_cast hM_sq
    have hinv_le : 2 * (qR ^ (d * (M / d)))⁻¹ ≤ 16 / (M : ℝ) ^ 2 := by
      have hpos1 : 0 < qR ^ (d * (M / d)) := pow_pos hqR_pos _
      have hpos2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      rw [← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2]
      linarith
    have hstep1 :
        |(π d : ℝ) * -Real.log (1 - x) -
          (π d : ℝ) * ∑ i ∈ Finset.range (M / d), x ^ (i + 1) / ((i : ℝ) + 1)| =
        (π d : ℝ) * |-Real.log (1 - x) - ∑ i ∈ Finset.range (M / d), x ^ (i + 1) / ((i : ℝ) + 1)| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hstep1]
    calc (π d : ℝ) * |-Real.log (1 - x) - ∑ i ∈ Finset.range (M / d), x ^ (i + 1) / ((i : ℝ) + 1)|
        ≤ (π d : ℝ) * (2 * x ^ (M / d + 1)) :=
          mul_le_mul_of_nonneg_left (hlog_err.trans hdiv_le) (Nat.cast_nonneg _)
      _ ≤ qR ^ d * (2 * x ^ (M / d + 1)) :=
          mul_le_mul_of_nonneg_right hpi_le (by positivity)
      _ = 2 * (qR ^ (d * (M / d)))⁻¹ := by
          dsimp only [x]
          rw [pow_succ', inv_pow, ← pow_mul]
          have hne : qR ^ d ≠ 0 := (pow_pos hqR_pos d).ne'
          calc qR ^ d * (2 * ((qR ^ d)⁻¹ * (qR ^ (d * (M / d)))⁻¹))
              = 2 * (qR ^ d * (qR ^ d)⁻¹) * (qR ^ (d * (M / d)))⁻¹ := by ring
            _ = 2 * (qR ^ (d * (M / d)))⁻¹ := by rw [mul_inv_cancel₀ hne, mul_one]
      _ ≤ 16 / (M : ℝ) ^ 2 := hinv_le
  calc |∑ d ∈ Finset.Icc 1 M,
          ((π d : ℝ) * -Real.log (1 - (qR ^ d)⁻¹) -
            (π d : ℝ) * ∑ i ∈ Finset.range (M / d), (qR ^ d)⁻¹ ^ (i + 1) / ((i : ℝ) + 1))|
      ≤ ∑ d ∈ Finset.Icc 1 M,
          |(π d : ℝ) * -Real.log (1 - (qR ^ d)⁻¹) -
            (π d : ℝ) * ∑ i ∈ Finset.range (M / d), (qR ^ d)⁻¹ ^ (i + 1) / ((i : ℝ) + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 M, (16 / (M : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = (M : ℝ) * (16 / (M : ℝ) ^ 2) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = 16 / (M : ℝ) := by
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        field_simp [hM_ne]

private lemma harmonic_sub_log_sub_gamma_bound {M : ℕ} (hM : 0 < M) :
    |(harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant| ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlow : (harmonic M : ℝ) - Real.log ((M : ℝ) + 1) < Real.eulerMascheroniConstant := by
    simpa [Real.eulerMascheroniSeq] using Real.eulerMascheroniSeq_lt_eulerMascheroniConstant M
  have hhigh : Real.eulerMascheroniConstant < (harmonic M : ℝ) - Real.log M := by
    simpa [Real.eulerMascheroniSeq', hM.ne'] using Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' M
  have hpos : 0 ≤ (harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant := by linarith
  rw [abs_of_nonneg hpos]
  have hlog_diff : Real.log ((M : ℝ) + 1) - Real.log M ≤ 1 / (M : ℝ) := by
    rw [← Real.log_div (by positivity) hM_pos.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1) hM_pos)
    have heq : ((M : ℝ) + 1) / (M : ℝ) - 1 = 1 / (M : ℝ) := by
      field_simp [hM_pos.ne']
      ring
    linarith
  linarith

private theorem mertens_fq_poly (K : Type) [Field K] [Fintype K] :
    ∃ B : ℝ, ∀ M : ℕ, 0 < M →
      |(∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
          -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)) - Real.log M -
          Real.eulerMascheroniConstant| ≤ B / M := by
  refine ⟨17, fun M hM => ?_⟩
  let S := ∑ d ∈ Finset.Icc 1 M, (((monicOfDegree K d).filter Irreducible).card : ℝ) *
    -Real.log (1 - ((Fintype.card K : ℝ) ^ d)⁻¹)
  have hsplit : S - Real.log M - Real.eulerMascheroniConstant =
      (S - (harmonic M : ℝ)) + ((harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant) := by
    ring
  rw [hsplit]
  calc |(S - (harmonic M : ℝ)) + ((harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant)|
      ≤ |S - (harmonic M : ℝ)| + |(harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant| :=
        abs_add_le _ _
    _ ≤ 16 / (M : ℝ) + 1 / (M : ℝ) :=
        add_le_add (tail_bound (K := K) hM) (harmonic_sub_log_sub_gamma_bound hM)
    _ = 17 / (M : ℝ) := by ring

end PolyMertens

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H2_R1.H2 :=
  PolyMertens.mertens_fq_poly
