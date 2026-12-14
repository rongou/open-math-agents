import OMAReductions.R_Erdos770_erdos_770_parts_i_R1

-- Credit: @Oceanswave
/-! Exact prime-congruence characterization of `Erdos770.h n = p`, unconditional `p = 2` density
zero, and Cauchy completeness bridge (`Erdos770.erdos_770.parts.i.R1.H1`). -/

open Set ENat Filter
open scoped Topology Classical

private lemma gcd_pow_sub_one_eq_one_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    ((Finset.Icc 2 m).image fun i => i ^ n - 1).gcd id = 1 ↔
    ∀ q : ℕ, q.Prime → m < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ m ∧ i ^ n % q ≠ 1 := by
  let g := ((Finset.Icc 2 m).image fun i => i ^ n - 1).gcd id
  constructor
  · intro hg1 q hq _
    by_contra hall
    push Not at hall
    have hq_dvd : q ∣ g := by
      refine Finset.dvd_gcd fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc] at hi
      have h1 : i ^ n % q = 1 := hall i hi.1 hi.2
      have hge1 : 1 ≤ i ^ n := one_le_pow₀ (by omega)
      have hdiv := Nat.div_add_mod (i ^ n) q
      have : i ^ n - 1 = q * (i ^ n / q) := by omega
      exact ⟨i ^ n / q, this⟩
    change g = 1 at hg1
    rw [hg1] at hq_dvd
    exact hq.not_dvd_one hq_dvd
  · intro hall
    by_contra hne1
    let q := g.minFac
    have hq : q.Prime := Nat.minFac_prime hne1
    have hq_dvd_g : q ∣ g := Nat.minFac_dvd g
    have hq_div_all : ∀ i : ℕ, 2 ≤ i → i ≤ m → q ∣ i ^ n - 1 := by
      intro i hi1 hi2
      have hmem : i ^ n - 1 ∈ (Finset.Icc 2 m).image (fun i => i ^ n - 1) :=
        Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi2⟩, rfl⟩
      exact dvd_trans hq_dvd_g (Finset.gcd_dvd hmem)
    have hmq : m < q := by
      by_contra hle
      have hqm : q ≤ m := by omega
      have hdvd1 : q ∣ q ^ n - 1 := hq_div_all q hq.two_le hqm
      have hdvd2 : q ∣ q ^ n := dvd_pow_self q (by omega)
      have hge1 : 1 ≤ q ^ n := one_le_pow₀ hq.one_le
      have hdvd_one : q ∣ 1 := by
        have := (Nat.dvd_sub_iff_right hge1 hdvd2).mp hdvd1
        exact this
      exact hq.not_dvd_one hdvd_one
    obtain ⟨i, hi1, hi2, hne⟩ := hall q hq hmq
    have hdvd : q ∣ i ^ n - 1 := hq_div_all i hi1 hi2
    have hge1 : 1 ≤ i ^ n := one_le_pow₀ (by omega)
    obtain ⟨t, ht⟩ := hdvd
    have hmod : i ^ n % q = 1 := by
      have : i ^ n = 1 + q * t := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq.one_lt]
    exact hne hmod

private lemma h_eq_prime_iff {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n : ℕ) :
    Erdos770.h n = p ↔
    (1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · constructor
    · intro heq
      have htop : Erdos770.h 0 = ⊤ := by
        unfold Erdos770.h
        rw [sInf_eq_top]
        intro m hm
        have hgcd : ((Finset.Icc 2 m.toNat).image fun i => i ^ 0 - 1).gcd id = 0 := by
          have : ∀ x ∈ (Finset.Icc 2 m.toNat).image (fun i => i ^ 0 - 1), id x = 0 := by
            intro x hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            simp
          exact Finset.gcd_eq_zero_iff.mpr this
        have h1 := hm.2
        rw [hgcd] at h1
        exact absurd h1 (by decide)
      rw [htop] at heq
      exact absurd heq (ENat.top_ne_natCast p)
    · intro ⟨h1, _⟩; omega
  · have hn1 : 1 ≤ n := hn_pos
    have hmem_p_iff : ((p : ℕ∞) ∈ {m : ℕ∞ | 2 < m ∧
        ((Finset.Icc 2 m.toNat).image fun i => i ^ n - 1).gcd id = 1}) ↔
        ∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1 := by
      simp only [Set.mem_ofPred_eq, ENat.toNat_natCast]
      have h2lt : (2 : ℕ∞) < (p : ℕ∞) := by exact_mod_cast (by omega : 2 < p)
      rw [and_iff_right h2lt]
      exact gcd_pow_sub_one_eq_one_iff hn1 (by omega)
    constructor
    · intro heq
      have hp_mem : (p : ℕ∞) ∈ {m : ℕ∞ | 2 < m ∧
          ((Finset.Icc 2 m.toNat).image fun i => i ^ n - 1).gcd id = 1} := by
        have hne : {m : ℕ∞ | 2 < m ∧
            ((Finset.Icc 2 m.toNat).image fun i => i ^ n - 1).gcd id = 1}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have htop : Erdos770.h n = ⊤ := by unfold Erdos770.h; rw [hemp, sInf_empty]
          rw [htop] at heq
          exact ENat.top_ne_natCast p heq
        have hmin := csInf_mem hne
        rwa [← Erdos770.h, heq] at hmin
      refine ⟨hn1, hmem_p_iff.mp hp_mem, ?_⟩
      by_cases hp3' : p = 3
      · exact Or.inl hp3'
      · right
        have hp_gt3 : 2 < p - 1 := by omega
        have hnot_mem : ¬ ((p - 1 : ℕ) : ℕ∞) ∈ {m : ℕ∞ | 2 < m ∧
            ((Finset.Icc 2 m.toNat).image fun i => i ^ n - 1).gcd id = 1} := by
          intro hmem
          have hle : Erdos770.h n ≤ ((p - 1 : ℕ) : ℕ∞) := sInf_le hmem
          rw [heq] at hle
          have : p ≤ p - 1 := by exact_mod_cast hle
          omega
        simp only [Set.mem_ofPred_eq, ENat.toNat_natCast, not_and] at hnot_mem
        have hne1 : ¬ (((Finset.Icc 2 (p - 1)).image fun i => i ^ n - 1).gcd id = 1) :=
          hnot_mem (by exact_mod_cast hp_gt3)
        rw [gcd_pow_sub_one_eq_one_iff hn1 (by omega)] at hne1
        push Not at hne1
        obtain ⟨q, hq, hqgt, hqall⟩ := hne1
        exact ⟨q, hq, by omega, hqall⟩
    · rintro ⟨_, hno_gt, hprev⟩
      unfold Erdos770.h
      apply le_antisymm
      · exact sInf_le (hmem_p_iff.mpr hno_gt)
      · refine le_sInf fun m hm => ?_
        cases m with
        | top => exact le_top
        | coe k =>
          have hk3 : 3 ≤ k := by
            have h2lt : 2 < k := by exact_mod_cast hm.1
            omega
          rcases hprev with rfl | ⟨q, hq, hqp, hqall⟩
          · exact_mod_cast hk3
          · by_contra hlt
            have hk_le : k ≤ p - 1 := by
              have : k < p := by exact_mod_cast (lt_of_not_ge hlt)
              omega
            have hgcd1 : ((Finset.Icc 2 k).image fun i => i ^ n - 1).gcd id = 1 := by
              simpa using hm.2
            obtain ⟨i, hi1, hi2, hne⟩ := (gcd_pow_sub_one_eq_one_iff hn1 (by omega)).mp hgcd1 q hq (by omega)
            exact hne (hqall i hi1 (hi2.trans hk_le))

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_i_R1.H1 := by
  intro h2 p hp
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨0, ?_⟩
    unfold Set.HasDensity Set.partialDensity
    have hemp : {n : ℕ | Erdos770.h n = ((2 : ℕ) : ℕ∞)} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq
      have hge3 : (3 : ℕ∞) ≤ Erdos770.h n := by
        unfold Erdos770.h
        refine le_sInf fun m hm => ?_
        cases m with
        | top => exact le_top
        | coe k =>
          have h2lt : 2 < k := by exact_mod_cast hm.1
          exact_mod_cast (by omega : 3 ≤ k)
      rw [heq] at hge3
      exact absurd (by exact_mod_cast hge3 : 3 ≤ 2) (by omega)
    rw [hemp]
    simp only [Set.empty_inter, Set.ncard_empty, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    let S : Set ℕ := {n | Erdos770.h n = p}
    let P : ℕ → Prop := fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 → i ^ n % q = 1)
    have hSP : ∀ n, n ∈ S ↔ P n := fun n => h_eq_prime_iff hp hp3 n
    have hpd_eq : ∀ N : ℕ, S.partialDensity Set.univ N =
        (((Finset.range N).filter P).card : ℝ) / (N : ℝ) := by
      intro N
      unfold Set.partialDensity
      rw [Set.inter_univ, Set.univ_inter]
      have h1 : (S ∩ Set.Iio N) = (((Finset.range N).filter P : Finset ℕ) : Set ℕ) := by
        ext n
        simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_range, hSP]
        tauto
      have h2' : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
        ext n; simp
      rw [h1, h2', Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
    have hcauchy : CauchySeq (fun N : ℕ => S.partialDensity Set.univ N) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have hk1 : 1 ≤ k := by
        have h1 : (0 : ℝ) < 1 / ε := by positivity
        have h2' : (0 : ℝ) < (k : ℝ) := h1.trans hk
        have : 0 < k := by exact_mod_cast h2'
        omega
      obtain ⟨N₀, hN₀⟩ := h2 p hp hp3 k hk1
      refine ⟨max N₀ 1, fun M hM N hN => ?_⟩
      have hMN₀ : N₀ ≤ M := (le_max_left _ _).trans hM
      have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
      have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
      have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
      obtain ⟨hc1, hc2⟩ := hN₀ M N hMN₀ hNN₀
      rw [hpd_eq M, hpd_eq N, Real.dist_eq]
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have h1r : (k : ℝ) * (((Finset.range M).filter P).card : ℝ) * (N : ℝ) ≤
          (k : ℝ) * (((Finset.range N).filter P).card : ℝ) * (M : ℝ) + (M : ℝ) * (N : ℝ) := by
        exact_mod_cast hc1
      have h2r : (k : ℝ) * (((Finset.range N).filter P).card : ℝ) * (M : ℝ) ≤
          (k : ℝ) * (((Finset.range M).filter P).card : ℝ) * (N : ℝ) + (M : ℝ) * (N : ℝ) := by
        exact_mod_cast hc2
      have hinv : 1 / (k : ℝ) < ε := by
        rw [div_lt_iff₀ hk_r]
        have := (div_lt_iff₀ hε).mp hk
        linarith
      have hle_inv : |(((Finset.range M).filter P).card : ℝ) / (M : ℝ) -
          (((Finset.range N).filter P).card : ℝ) / (N : ℝ)| ≤ 1 / (k : ℝ) := by
        have hden := mul_pos hM_r hN_r
        have hdiff_eq : (((Finset.range M).filter P).card : ℝ) / (M : ℝ) -
            (((Finset.range N).filter P).card : ℝ) / (N : ℝ) =
            ((((Finset.range M).filter P).card : ℝ) * (N : ℝ) -
              (((Finset.range N).filter P).card : ℝ) * (M : ℝ)) / ((M : ℝ) * (N : ℝ)) := by
          field_simp
        rw [hdiff_eq, abs_div, abs_of_pos hden, div_le_iff₀ hden, one_div_mul_eq_div,
          le_div_iff₀ hk_r, ← abs_of_pos hk_r, ← abs_mul, abs_le]
        constructor <;> nlinarith only [h1r, h2r]
      exact lt_of_le_of_lt hle_inv hinv
    exact cauchySeq_tendsto_of_complete hcauchy
