import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
Proves `OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1`
via an elementary Chebyshev-type bound on von Mangoldt sums in arithmetic progressions modulo `W`
and an explicit `O((log W)^4 / W^3)` vanishing estimate at the origin.
-/

namespace HLOriginZero

open Filter Finset ArithmeticFunction Complex
open scoped ArithmeticFunction Nat

private lemma ap_div_count {W M d a : ℕ} (hd : 0 < d) (hcop : Nat.Coprime W d) :
    M / d ≤ ((Finset.Ioc M (2 * M)).filter (fun k => d ∣ a + k * W)).card := by
  have : NeZero d := ⟨hd.ne'⟩
  let w : (ZMod d)ˣ := ZMod.unitOfCoprime W hcop
  let r₀ : ℕ := (-(a : ZMod d) * ((w⁻¹ : (ZMod d)ˣ) : ZMod d) - ((M + 1 : ℕ) : ZMod d)).val
  have hr₀ : r₀ < d := ZMod.val_lt _
  let f : ℕ → ℕ := fun t => M + 1 + t * d + r₀
  have hf_inj : Function.Injective f := fun t₁ t₂ h => by
    have hmul : t₁ * d = t₂ * d := by dsimp only [f] at h; omega
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  have hsub : (Finset.range (M / d)).image f ⊆
      (Finset.Ioc M (2 * M)).filter (fun k => d ∣ a + k * W) := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range] at ht
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by dsimp only [f]; omega, ?_⟩, ?_⟩
    · have h1 : (t + 1) * d ≤ M / d * d := Nat.mul_le_mul_right d (by omega)
      have h2 : M / d * d ≤ M := Nat.div_mul_le_self M d
      dsimp only [f]
      rw [Nat.add_mul, one_mul] at h1
      omega
    · rw [← ZMod.natCast_eq_zero_iff]
      have hr₀_cast : (r₀ : ZMod d) =
          -(a : ZMod d) * ((w⁻¹ : (ZMod d)ˣ) : ZMod d) - ((M + 1 : ℕ) : ZMod d) :=
        ZMod.natCast_zmod_val _
      have hW_cast : (W : ZMod d) = (w : ZMod d) := (ZMod.coe_unitOfCoprime W hcop).symm
      have hf_cast : (f t : ZMod d) = -(a : ZMod d) * ((w⁻¹ : (ZMod d)ˣ) : ZMod d) := by
        dsimp only [f]
        push_cast at hr₀_cast ⊢
        rw [ZMod.natCast_self, mul_zero, add_zero, hr₀_cast]
        ring
      push_cast
      rw [hf_cast, hW_cast, mul_assoc]
      have hinv : ((w⁻¹ : (ZMod d)ˣ) : ZMod d) * (w : ZMod d) = 1 := Units.inv_mul w
      rw [hinv, mul_one, add_neg_cancel]
  calc M / d = (Finset.range (M / d)).card := (Finset.card_range _).symm
    _ = ((Finset.range (M / d)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ ((Finset.Ioc M (2 * M)).filter (fun k => d ∣ a + k * W)).card := Finset.card_le_card hsub

private lemma factorial_val_le_ap_prod {W M a q : ℕ} (hW : 1 ≤ W) (hq : q.Prime) (hqW : ¬ q ∣ W) :
    (M !).factorization q ≤ (∏ k ∈ Finset.Ioc M (2 * M), (a + k * W)).factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  have hne : ∀ k ∈ Finset.Ioc M (2 * M), a + k * W ≠ 0 := fun k hk => by
    rw [Finset.mem_Ioc] at hk
    nlinarith
  rw [Nat.factorization_def _ hq, padicValNat_factorial (Nat.lt_succ_self (Nat.log q M)),
    Nat.factorization_prod_apply hne]
  have hstep : ∀ i ∈ Finset.Ico 1 (Nat.log q M + 1),
      M / q ^ i ≤ ((Finset.Ioc M (2 * M)).filter (fun k => q ^ i ∣ a + k * W)).card := by
    intro i _
    have hcop : Nat.Coprime W (q ^ i) := (hq.coprime_iff_not_dvd.mpr hqW).symm.pow_right i
    exact ap_div_count (pow_pos hq.pos i) hcop
  calc ∑ i ∈ Finset.Ico 1 (Nat.log q M + 1), M / q ^ i
      ≤ ∑ i ∈ Finset.Ico 1 (Nat.log q M + 1),
          ((Finset.Ioc M (2 * M)).filter (fun k => q ^ i ∣ a + k * W)).card :=
        Finset.sum_le_sum hstep
    _ = ∑ i ∈ Finset.Ico 1 (Nat.log q M + 1),
          ∑ k ∈ Finset.Ioc M (2 * M), if q ^ i ∣ a + k * W then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
    _ = ∑ k ∈ Finset.Ioc M (2 * M),
          ∑ i ∈ Finset.Ico 1 (Nat.log q M + 1), if q ^ i ∣ a + k * W then 1 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.Ioc M (2 * M), (a + k * W).factorization q := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [← Finset.card_filter]
        have hsub : (Finset.Ico 1 (Nat.log q M + 1)).filter (fun i => q ^ i ∣ a + k * W) ⊆
            Finset.Icc 1 ((a + k * W).factorization q) := by
          intro i hi
          rw [Finset.mem_filter, Finset.mem_Ico] at hi
          rw [Finset.mem_Icc]
          exact ⟨hi.1.1, (hq.pow_dvd_iff_le_factorization (hne k hk)).mp hi.2⟩
        calc ((Finset.Ico 1 (Nat.log q M + 1)).filter (fun i => q ^ i ∣ a + k * W)).card
            ≤ (Finset.Icc 1 ((a + k * W).factorization q)).card := Finset.card_le_card hsub
          _ = (a + k * W).factorization q := by rw [Nat.card_Icc]; omega

private lemma factorial_mul_primes_dvd {W M : ℕ} (hW : 2 ≤ W) (hM : 1 ≤ M) (a : ℕ) :
    M ! * (∏ k ∈ (Finset.Ioc M (2 * M)).filter (fun k => (a + k * W).Prime), (a + k * W)) ∣
      (∏ k ∈ Finset.Ioc M (2 * M), (a + k * W)) * W ^ M := by
  let S := Finset.Ioc M (2 * M)
  let SP := S.filter (fun k => (a + k * W).Prime)
  let A := ∏ k ∈ S, (a + k * W)
  let P := ∏ k ∈ SP, (a + k * W)
  have hpos : ∀ k ∈ S, 0 < a + k * W := fun k hk => by
    rw [Finset.mem_Ioc] at hk
    nlinarith
  have hA0 : A ≠ 0 := (Finset.prod_pos hpos).ne'
  have hP0 : P ≠ 0 := (Finset.prod_pos fun k hk => hpos k (Finset.filter_subset _ _ hk)).ne'
  have hPA : P ∣ A := Finset.prod_dvd_prod_of_subset SP S _ (Finset.filter_subset _ _)
  have hLHS0 : M ! * P ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero M) hP0
  have hRHS0 : A * W ^ M ≠ 0 := mul_ne_zero hA0 (pow_ne_zero M (by omega))
  rw [← Nat.factorization_le_iff_dvd hLHS0 hRHS0, ← Finsupp.coe_le_coe]
  intro q
  by_cases hq : q.Prime
  · have hPA_f : P.factorization q ≤ A.factorization q :=
      Finsupp.coe_le_coe.mpr ((Nat.factorization_le_iff_dvd hP0 hA0).mpr hPA) q
    rw [Nat.factorization_mul (Nat.factorial_ne_zero M) hP0,
      Nat.factorization_mul hA0 (pow_ne_zero M (by omega)),
      Nat.factorization_pow]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hqW : q ∣ W
    · have : Fact q.Prime := ⟨hq⟩
      have hfac : (M !).factorization q ≤ M := by
        rw [Nat.factorization_def _ hq]
        exact padicValNat_factorial_le q M
      have hW1 : 1 ≤ W.factorization q := by
        rw [← hq.pow_dvd_iff_le_factorization (by omega : W ≠ 0), pow_one]
        exact hqW
      have hMW : M ≤ M * W.factorization q := Nat.le_mul_of_pos_right M (by omega)
      omega
    · by_cases hqM : q ≤ M
      · have hndvdP : ¬ q ∣ P := by
          intro hdvd
          obtain ⟨k, hk, hqk⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
          rw [Finset.mem_filter, Finset.mem_Ioc] at hk
          rcases (Nat.dvd_prime hk.2).mp hqk with h1 | heq
          · exact hq.ne_one h1
          · have hbig : M < a + k * W := by nlinarith
            omega
        have hP0q : P.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hndvdP
        have hval := factorial_val_le_ap_prod (M := M) (a := a) (by omega : 1 ≤ W) hq hqW
        change (M !).factorization q ≤ A.factorization q at hval
        omega
      · have hndvdF : ¬ q ∣ M ! := by
          rw [hq.dvd_factorial]
          omega
        have hF0q : (M !).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hndvdF
        omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]

private lemma ap_dyadic_prime_sum_le {W M a : ℕ} (hW : 2 ≤ W) (ha : a < W) (hM : 1 ≤ M) :
    ∑ k ∈ (Finset.Ioc M (2 * M)).filter (fun k => (a + k * W).Prime),
      Real.log ((a + k * W : ℕ) : ℝ) ≤ (M : ℝ) * (2 * Real.log (W : ℝ) + 3) := by
  let S := Finset.Ioc M (2 * M)
  let SP := S.filter (fun k => (a + k * W).Prime)
  let A := ∏ k ∈ S, (a + k * W)
  let P := ∏ k ∈ SP, (a + k * W)
  have hpos : ∀ k ∈ S, 0 < a + k * W := fun k hk => by
    rw [Finset.mem_Ioc] at hk
    nlinarith
  have hApos : 0 < A := Finset.prod_pos hpos
  have hPpos : 0 < P := Finset.prod_pos fun k hk => hpos k (Finset.filter_subset _ _ hk)
  have hdvd : M ! * P ∣ A * W ^ M := factorial_mul_primes_dvd hW hM a
  have hle : M ! * P ≤ A * W ^ M := Nat.le_of_dvd (mul_pos hApos (pow_pos (by omega) M)) hdvd
  have hAle : A ≤ (3 * M * W) ^ M := by
    calc A ≤ ∏ _k ∈ S, (3 * M * W) := by
          refine Finset.prod_le_prod' fun k hk => ?_
          rw [Finset.mem_Ioc] at hk
          nlinarith
      _ = (3 * M * W) ^ S.card := Finset.prod_const _
      _ = (3 * M * W) ^ M := by rw [Nat.card_Ioc, show 2 * M - M = M by omega]
  have hnat : M ! * P ≤ (3 * M * W) ^ M * W ^ M := hle.trans (Nat.mul_le_mul_right _ hAle)
  have hcast : (M ! : ℝ) * (P : ℝ) ≤ (3 * (M : ℝ) * (W : ℝ)) ^ M * (W : ℝ) ^ M := by
    exact_mod_cast hnat
  have hring : (3 * (M : ℝ) * (W : ℝ)) ^ M * (W : ℝ) ^ M =
      (3 * (W : ℝ) ^ 2) ^ M * (M : ℝ) ^ M := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  rw [hring] at hcast
  have hexp : (M : ℝ) ^ M / (M ! : ℝ) ≤ Real.exp (M : ℝ) := by
    calc (M : ℝ) ^ M / (M ! : ℝ)
        ≤ ∑ i ∈ Finset.range (M + 1), (M : ℝ) ^ i / (i ! : ℝ) :=
          Finset.single_le_sum (f := fun i => (M : ℝ) ^ i / (i ! : ℝ))
            (fun i _ => by positivity) (Finset.self_mem_range_succ M)
      _ ≤ Real.exp (M : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg M) (M + 1)
  have hfac_pos : (0 : ℝ) < (M ! : ℝ) := by exact_mod_cast Nat.factorial_pos M
  have hMpow : (M : ℝ) ^ M ≤ (M ! : ℝ) * Real.exp (M : ℝ) := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hexp
  have hP_le : (P : ℝ) ≤ (3 * (W : ℝ) ^ 2) ^ M * Real.exp (M : ℝ) := by
    have hmul : (M ! : ℝ) * (P : ℝ) ≤ (M ! : ℝ) * ((3 * (W : ℝ) ^ 2) ^ M * Real.exp (M : ℝ)) := by
      calc (M ! : ℝ) * (P : ℝ)
          ≤ (3 * (W : ℝ) ^ 2) ^ M * (M : ℝ) ^ M := hcast
        _ ≤ (3 * (W : ℝ) ^ 2) ^ M * ((M ! : ℝ) * Real.exp (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hMpow (by positivity)
        _ = (M ! : ℝ) * ((3 * (W : ℝ) ^ 2) ^ M * Real.exp (M : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hfac_pos
  have hPposR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
  have hlog_eq : Real.log (P : ℝ) = ∑ k ∈ SP, Real.log ((a + k * W : ℕ) : ℝ) := by
    dsimp only [P]
    rw [Nat.cast_prod]
    exact Real.log_prod fun k hk => by
      exact_mod_cast (hpos k (Finset.filter_subset _ _ hk)).ne'
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hlog_le : Real.log (P : ℝ) ≤ Real.log ((3 * (W : ℝ) ^ 2) ^ M * Real.exp (M : ℝ)) :=
    Real.log_le_log hPposR hP_le
  rw [hlog_eq, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_le
  simp only [Nat.cast_ofNat] at hlog_le
  change ∑ k ∈ SP, Real.log ((a + k * W : ℕ) : ℝ) ≤ _
  nlinarith [hlog3, Nat.cast_nonneg (α := ℝ) M]

private lemma ap_prime_sum_Icc_le {W a : ℕ} (hW : 2 ≤ W) (ha : a < W) (K : ℕ) :
    ∑ k ∈ (Finset.Icc 1 K).filter (fun k => (a + k * W).Prime),
      Real.log ((a + k * W : ℕ) : ℝ) ≤ 2 * (K : ℝ) * (2 * Real.log (W : ℝ) + 3) := by
  have hWlog : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
  induction K using Nat.strong_induction_on with
  | h K ih =>
    rcases K with _ | _ | K'
    · simp
    · have hsub : (Finset.Icc 1 1).filter (fun k => (a + k * W).Prime) ⊆ {1} := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        rw [Finset.mem_singleton]
        omega
      have hlog1 : Real.log ((a + 1 * W : ℕ) : ℝ) ≤ 2 * (1 : ℝ) * (2 * Real.log (W : ℝ) + 3) := by
        have hpos : (0 : ℝ) < ((a + 1 * W : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + 1 * W)
        have hle2 : ((a + 1 * W : ℕ) : ℝ) ≤ 2 * (W : ℝ) := by
          have : a + 1 * W ≤ 2 * W := by omega
          exact_mod_cast this
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h := Real.log_le_log hpos hle2
        rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : W ≠ 0))] at h
        linarith
      calc ∑ k ∈ (Finset.Icc 1 1).filter (fun k => (a + k * W).Prime),
            Real.log ((a + k * W : ℕ) : ℝ)
          ≤ ∑ k ∈ ({1} : Finset ℕ), Real.log ((a + k * W : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
              rw [Finset.mem_singleton] at hk
              subst hk
              exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + 1 * W))
        _ = Real.log ((a + 1 * W : ℕ) : ℝ) := Finset.sum_singleton _ _
        _ ≤ 2 * ((1 : ℕ) : ℝ) * (2 * Real.log (W : ℝ) + 3) := by simpa only [Nat.cast_one] using hlog1
    · let N' := K' + 2
      let m := (N' + 1) / 2
      have hm1 : 1 ≤ m := by dsimp only [m, N']; omega
      have hm_lt : m < N' := by dsimp only [m, N']; omega
      have h2m : N' ≤ 2 * m := by dsimp only [m, N']; omega
      have h3m : 3 * m ≤ 2 * N' := by dsimp only [m, N']; omega
      have hsub : (Finset.Icc 1 N').filter (fun k => (a + k * W).Prime) ⊆
          (Finset.Icc 1 m).filter (fun k => (a + k * W).Prime) ∪
          (Finset.Ioc m (2 * m)).filter (fun k => (a + k * W).Prime) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        by_cases hkm : k ≤ m
        · exact Or.inl ⟨⟨hk.1.1, hkm⟩, hk.2⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hk.2⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 m).filter (fun k => (a + k * W).Prime))
          ((Finset.Ioc m (2 * m)).filter (fun k => (a + k * W).Prime)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_filter, Finset.mem_Icc] at hk1
        rw [Finset.mem_filter, Finset.mem_Ioc] at hk2
        omega
      have hnonneg : ∀ k ∈ (Finset.Icc 1 m).filter (fun k => (a + k * W).Prime) ∪
          (Finset.Ioc m (2 * m)).filter (fun k => (a + k * W).Prime),
          0 ≤ Real.log ((a + k * W : ℕ) : ℝ) := by
        intro k hk
        have hpk : (a + k * W).Prime := by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk
          exact hk.elim And.right And.right
        exact Real.log_nonneg (by exact_mod_cast hpk.one_le)
      have h1 := ih m hm_lt
      have h2 := ap_dyadic_prime_sum_le hW ha hm1
      have h3mR : (3 : ℝ) * (m : ℝ) ≤ 2 * (N' : ℝ) := by exact_mod_cast h3m
      calc ∑ k ∈ (Finset.Icc 1 N').filter (fun k => (a + k * W).Prime),
            Real.log ((a + k * W : ℕ) : ℝ)
          ≤ ∑ k ∈ (Finset.Icc 1 m).filter (fun k => (a + k * W).Prime) ∪
              (Finset.Ioc m (2 * m)).filter (fun k => (a + k * W).Prime),
              Real.log ((a + k * W : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnonneg k hk)
        _ = (∑ k ∈ (Finset.Icc 1 m).filter (fun k => (a + k * W).Prime),
              Real.log ((a + k * W : ℕ) : ℝ)) +
            (∑ k ∈ (Finset.Ioc m (2 * m)).filter (fun k => (a + k * W).Prime),
              Real.log ((a + k * W : ℕ) : ℝ)) := Finset.sum_union hdisj
        _ ≤ 2 * (m : ℝ) * (2 * Real.log (W : ℝ) + 3) +
            (m : ℝ) * (2 * Real.log (W : ℝ) + 3) := add_le_add h1 h2
        _ = 3 * (m : ℝ) * (2 * Real.log (W : ℝ) + 3) := by ring
        _ ≤ 2 * (N' : ℝ) * (2 * Real.log (W : ℝ) + 3) := by nlinarith

private lemma ap_prime_sum_range_le {W a : ℕ} (hW : 2 ≤ W) (ha : a < W) (K : ℕ) :
    ∑ k ∈ (Finset.range (K + 1)).filter (fun k => (a + k * W).Prime),
      Real.log ((a + k * W : ℕ) : ℝ) ≤ (2 * (K : ℝ) + 1) * (2 * Real.log (W : ℝ) + 3) := by
  have hWlog : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
  have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ (Finset.Icc 1 K).filter (fun k => (a + k * W).Prime) := by simp
  rw [hrange, Finset.filter_insert]
  split_ifs with h0
  · simp only [zero_mul, add_zero] at h0
    rw [Finset.sum_insert h0not]
    simp only [zero_mul, add_zero]
    have ha_le : Real.log (a : ℝ) ≤ 2 * Real.log (W : ℝ) + 3 := by
      have h1 := Real.log_le_log (by exact_mod_cast h0.pos) (by exact_mod_cast ha.le : (a : ℝ) ≤ W)
      linarith
    have h2 := ap_prime_sum_Icc_le hW ha K
    linarith
  · have h2 := ap_prime_sum_Icc_le hW ha K
    linarith

private lemma nonprime_vonMangoldt_sum_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ x ∈ (Finset.Icc 1 X).filter (fun x => ¬ x.Prime), Λ x ≤
      (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
  let Q : Finset ℕ := (Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)).image
    (fun pe : ℕ × ℕ => pe.1 ^ pe.2)
  let F := (Finset.Icc 1 X).filter (fun x => ¬ x.Prime)
  have hzero : ∀ x ∈ F, x ∉ Q → Λ x = 0 := by
    intro x hx hxQ
    rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs with hpp
    · exfalso
      apply hxQ
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨p, e, hp, hepos, rfl⟩ := (isPrimePow_nat_iff x).mp hpp
      have he2 : 2 ≤ e := by
        by_contra hlt
        have he1 : e = 1 := by omega
        subst he1
        exact hx.2 (by simpa using hp)
      have hp_le : p ≤ Nat.sqrt X := by
        by_contra hgt
        have h1 : Nat.sqrt X + 1 ≤ p := by omega
        have h2 : (Nat.sqrt X + 1) * (Nat.sqrt X + 1) ≤ p * p := Nat.mul_le_mul h1 h1
        have h3 : p * p ≤ p ^ e := by
          calc p * p = p ^ 2 := by ring
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
        have h4 : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
        omega
      have he_le : e ≤ Nat.log 2 X := by
        apply Nat.le_log_of_pow_le (by decide : 1 < 2)
        exact (Nat.pow_le_pow_left hp.two_le e).trans hx.1.2
      exact Finset.mem_image.mpr ⟨(p, e),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le⟩,
          Finset.mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
    · rfl
  have heq : ∑ x ∈ F, Λ x = ∑ x ∈ F.filter (· ∈ Q), Λ x :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot =>
      hzero x hx (fun hQ => hnot (Finset.mem_filter.mpr ⟨hx, hQ⟩))).symm
  have hQcard : Q.card ≤ Nat.sqrt X * (Nat.log 2 X + 1) := by
    calc Q.card
        ≤ (Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)).card := Finset.card_image_le
      _ = (Finset.Icc 1 (Nat.sqrt X)).card * (Finset.Icc 2 (Nat.log 2 X)).card :=
          Finset.card_product _ _
      _ ≤ Nat.sqrt X * (Nat.log 2 X + 1) := by
          rw [Nat.card_Icc, Nat.card_Icc]
          exact Nat.mul_le_mul (by omega) (by omega)
  have hXlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hsubQ : F.filter (· ∈ Q) ⊆ Q := fun x hx => (Finset.mem_filter.mp hx).2
  calc ∑ x ∈ F, Λ x
      = ∑ x ∈ F.filter (· ∈ Q), Λ x := heq
    _ ≤ ∑ _x ∈ F.filter (· ∈ Q), Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hxF := (Finset.mem_filter.mp hx).1
        rw [Finset.mem_filter, Finset.mem_Icc] at hxF
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hxF.1.2))
    _ = ((F.filter (· ∈ Q)).card : ℝ) * Real.log (X : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q.card : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubQ) hXlog
    _ ≤ ((Nat.sqrt X * (Nat.log 2 X + 1) : ℕ) : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQcard) hXlog
    _ = (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by push_cast; ring

private lemma nonprime_tail_le {W X : ℕ} (hW : 2 ≤ W) (hX : (200 * W) ^ 4 ≤ X) :
    (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) / (W : ℝ) := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hXposN : 1 ≤ X := by
    have : 1 ≤ (200 * W) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXposN
  let y : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (X : ℝ)))
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hXpos))
  have hy2 : y ^ 2 = Real.sqrt (Real.sqrt (X : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy4 : y ^ 4 = Real.sqrt (X : ℝ) := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt (X : ℝ))) ^ 2 := by rw [hy2]
      _ = Real.sqrt (X : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy8 : y ^ 8 = (X : ℝ) := by
    calc y ^ 8 = (y ^ 4) ^ 2 := by ring
      _ = (Real.sqrt (X : ℝ)) ^ 2 := by rw [hy4]
      _ = (X : ℝ) := Real.sq_sqrt hXpos.le
  have hy2_ge : 200 * (W : ℝ) ≤ y ^ 2 := by
    have h4 : (200 * (W : ℝ)) ^ 4 ≤ (X : ℝ) := by exact_mod_cast hX
    have h4' : (200 * (W : ℝ)) ^ 2 ≤ y ^ 4 := by
      rw [hy4, Real.le_sqrt (by positivity) hXpos.le]
      linarith [h4, show ((200 * (W : ℝ)) ^ 2) ^ 2 = (200 * (W : ℝ)) ^ 4 by ring]
    rw [hy2, Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)]
    rwa [← hy4]
  have hW2R : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hy1 : 1 ≤ y := by nlinarith
  have hlogX : Real.log (X : ℝ) ≤ 8 * y := by
    have h1 : Real.log (X : ℝ) = 8 * Real.log y := by
      rw [← hy8, Real.log_pow]
      push_cast
      rfl
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hsqrtX : (Nat.sqrt X : ℝ) ≤ y ^ 4 := by
    rw [hy4, Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]
    have h := Nat.sqrt_le X
    have h' : (Nat.sqrt X : ℝ) * (Nat.sqrt X : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
    linarith [show (Nat.sqrt X : ℝ) ^ 2 = (Nat.sqrt X : ℝ) * (Nat.sqrt X : ℝ) by ring]
  have hlog2X : (Nat.log 2 X : ℝ) ≤ 16 * y := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
  have hlog_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hXposN)
  have hprod : (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤
      y ^ 4 * (17 * y) * (8 * y) := by
    have hmid : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 17 * y := by push_cast; linarith
    have h1 : (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ y ^ 4 * (17 * y) :=
      mul_le_mul hsqrtX hmid (by positivity) (by positivity)
    exact mul_le_mul h1 hlogX hlog_nonneg (by positivity)
  rw [le_div_iff₀ hWpos]
  have h6 : 136 * y ^ 6 * (W : ℝ) ≤ y ^ 8 := by
    have hy6 : 0 ≤ y ^ 6 := pow_nonneg hy_pos.le 6
    have : 136 * (W : ℝ) ≤ y ^ 2 := by linarith
    calc 136 * y ^ 6 * (W : ℝ) = (136 * (W : ℝ)) * y ^ 6 := by ring
      _ ≤ y ^ 2 * y ^ 6 := mul_le_mul_of_nonneg_right this hy6
      _ = y ^ 8 := by ring
  calc (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) * (W : ℝ)
      ≤ (y ^ 4 * (17 * y) * (8 * y)) * (W : ℝ) := mul_le_mul_of_nonneg_right hprod hWpos.le
    _ = 136 * y ^ 6 * (W : ℝ) := by ring
    _ ≤ y ^ 8 := h6
    _ = (X : ℝ) := hy8

private lemma ap_single_factor_bound {W N c : ℕ} (hW : 2 ≤ W) (r : ZMod W)
    (hN1 : W ≤ N) (hN2 : c ≤ N) (hN3 : (200 * W) ^ 4 ≤ N) :
    ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (((W.totient : ℝ) / (W : ℝ) * Λ (n + c) - 1 : ℝ) : ℂ)‖ ≤
      ((N : ℝ) / (W : ℝ)) * (10 * Real.log (W : ℝ) + 19) := by
  have : NeZero W := ⟨by omega⟩
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  have hcardS : S.card ≤ N / W + 1 := by
    let g : ℕ → ℕ := fun n => n / W
    have hg_inj : Set.InjOn g (S : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      have hmod : n₁ % W = n₂ % W :=
        (ZMod.natCast_eq_natCast_iff' n₁ n₂ W).mp (hn₁.2.trans hn₂.2.symm)
      have h1 := Nat.div_add_mod n₁ W
      have h2 := Nat.div_add_mod n₂ W
      dsimp only [g] at heq
      rw [heq, hmod] at h1
      omega
    have hsub : S.image g ⊆ Finset.range (N / W + 1) := by
      intro q hq
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
    calc S.card = (S.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (Finset.range (N / W + 1)).card := Finset.card_le_card hsub
      _ = N / W + 1 := Finset.card_range _
  let a : ℕ := (r + (c : ZMod W)).val
  have ha : a < W := ZMod.val_lt _
  have hmod_eq : ∀ n ∈ S, a + ((n + c) / W) * W = n + c := by
    intro n hn
    rw [Finset.mem_filter] at hn
    have hcast : ((n + c : ℕ) : ZMod W) = (a : ZMod W) := by
      push_cast
      rw [hn.2, ZMod.natCast_zmod_val]
    have hrem : (n + c) % W = a := by
      have := (ZMod.natCast_eq_natCast_iff' (n + c) a W).mp hcast
      rwa [Nat.mod_eq_of_lt ha] at this
    have hdiv := Nat.div_add_mod (n + c) W
    rw [mul_comm] at hdiv
    omega
  let S_p := S.filter (fun n => (n + c).Prime)
  let S_np := S.filter (fun n => ¬ (n + c).Prime)
  let fdiv : ℕ → ℕ := fun n => (n + c) / W
  have hfdiv_inj : Set.InjOn fdiv (S_p : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := hmod_eq n₁ (Finset.filter_subset _ _ hn₁)
    have h2 := hmod_eq n₂ (Finset.filter_subset _ _ hn₂)
    dsimp only [fdiv] at heq
    rw [heq] at h1
    omega
  have hsub_p : S_p.image fdiv ⊆
      (Finset.range ((N + c) / W + 1)).filter (fun k => (a + k * W).Prime) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have hnS : n ∈ S := Finset.filter_subset _ _ hn
    have hnp : (n + c).Prime := (Finset.mem_filter.mp hn).2
    have hnIoc := (Finset.mem_filter.mp hnS).1
    rw [Finset.mem_Ioc] at hnIoc
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), by dsimp only [fdiv]; rwa [hmod_eq n hnS]⟩
  have hsum_p : ∑ n ∈ S_p, Λ (n + c) ≤
      (2 * (((N + c) / W : ℕ) : ℝ) + 1) * (2 * Real.log (W : ℝ) + 3) := by
    calc ∑ n ∈ S_p, Λ (n + c)
        = ∑ n ∈ S_p, Real.log ((a + fdiv n * W : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          dsimp only [fdiv]
          rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2,
            hmod_eq n (Finset.filter_subset _ _ hn)]
      _ = ∑ k ∈ S_p.image fdiv, Real.log ((a + k * W : ℕ) : ℝ) :=
          (Finset.sum_image (f := fun k => Real.log ((a + k * W : ℕ) : ℝ)) hfdiv_inj).symm
      _ ≤ ∑ k ∈ (Finset.range ((N + c) / W + 1)).filter (fun k => (a + k * W).Prime),
            Real.log ((a + k * W : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun k hk _ => by
            exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hk).2.one_le)
      _ ≤ (2 * (((N + c) / W : ℕ) : ℝ) + 1) * (2 * Real.log (W : ℝ) + 3) :=
          ap_prime_sum_range_le hW ha ((N + c) / W)
  have hsum_np : ∑ n ∈ S_np, Λ (n + c) ≤ ((N + c : ℕ) : ℝ) / (W : ℝ) := by
    let ψ : ℕ → ℕ := fun n => n + c
    have hψ_inj : Set.InjOn ψ (S_np : Set ℕ) := fun _ _ _ _ h => by dsimp only [ψ] at h; omega
    have hsub_np : S_np.image ψ ⊆ (Finset.Icc 1 (N + c)).filter (fun x => ¬ x.Prime) := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      have hnS := (Finset.mem_filter.mp (Finset.filter_subset _ _ hn)).1
      rw [Finset.mem_Ioc] at hnS
      rw [Finset.mem_filter, Finset.mem_Icc]
      dsimp only [ψ]
      exact ⟨⟨by omega, by omega⟩, (Finset.mem_filter.mp hn).2⟩
    have hNc1 : 1 ≤ N + c := by omega
    calc ∑ n ∈ S_np, Λ (n + c)
        = ∑ x ∈ S_np.image ψ, Λ x := (Finset.sum_image hψ_inj).symm
      _ ≤ ∑ x ∈ (Finset.Icc 1 (N + c)).filter (fun x => ¬ x.Prime), Λ x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_np fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ (Nat.sqrt (N + c) : ℝ) * ((Nat.log 2 (N + c) + 1 : ℕ) : ℝ) *
            Real.log ((N + c : ℕ) : ℝ) := nonprime_vonMangoldt_sum_le hNc1
      _ ≤ ((N + c : ℕ) : ℝ) / (W : ℝ) := nonprime_tail_le hW (by omega)
  have hsum_L : ∑ n ∈ S, Λ (n + c) ≤ ((N : ℝ) / (W : ℝ)) * (10 * Real.log (W : ℝ) + 17) := by
    have hsplit : ∑ n ∈ S, Λ (n + c) = (∑ n ∈ S_p, Λ (n + c)) + ∑ n ∈ S_np, Λ (n + c) :=
      (Finset.sum_filter_add_sum_filter_not S (fun n => (n + c).Prime) (fun n => Λ (n + c))).symm
    have hdiv_le : (((N + c) / W : ℕ) : ℝ) ≤ 2 * ((N : ℝ) / (W : ℝ)) := by
      rw [show 2 * ((N : ℝ) / (W : ℝ)) = (2 * (N : ℝ)) / (W : ℝ) by ring, le_div_iff₀ hWpos]
      have h1 : ((N + c) / W) * W ≤ N + c := Nat.div_mul_le_self (N + c) W
      have h2 : (((N + c) / W : ℕ) : ℝ) * (W : ℝ) ≤ ((N + c : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      push_cast at h2
      linarith
    have h1le : (1 : ℝ) ≤ (N : ℝ) / (W : ℝ) := by
      rw [le_div_iff₀ hWpos, one_mul]
      exact_mod_cast hN1
    have hNc_le : ((N + c : ℕ) : ℝ) / (W : ℝ) ≤ 2 * ((N : ℝ) / (W : ℝ)) := by
      rw [show 2 * ((N : ℝ) / (W : ℝ)) = (2 * (N : ℝ)) / (W : ℝ) by ring,
        div_le_div_iff_of_pos_right hWpos]
      have h3 : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      push_cast
      linarith
    have hWlog : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
    rw [hsplit]
    nlinarith
  have hS_le : (S.card : ℝ) ≤ 2 * ((N : ℝ) / (W : ℝ)) := by
    have hdivN : ((N / W : ℕ) : ℝ) ≤ (N : ℝ) / (W : ℝ) := by
      rw [le_div_iff₀ hWpos]
      exact_mod_cast Nat.div_mul_le_self N W
    have h1le : (1 : ℝ) ≤ (N : ℝ) / (W : ℝ) := by
      rw [le_div_iff₀ hWpos, one_mul]
      exact_mod_cast hN1
    have hc : (S.card : ℝ) ≤ ((N / W : ℕ) : ℝ) + 1 := by exact_mod_cast hcardS
    linarith
  have htot_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one hWpos]
    exact_mod_cast Nat.totient_le W
  have hL_nonneg : 0 ≤ ∑ n ∈ S, Λ (n + c) :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  change ‖∑ n ∈ S, (((W.totient : ℝ) / (W : ℝ) * Λ (n + c) - 1 : ℝ) : ℂ)‖ ≤ _
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  have hrew : ∑ n ∈ S, ((W.totient : ℝ) / (W : ℝ) * Λ (n + c) - 1) =
      (W.totient : ℝ) / (W : ℝ) * (∑ n ∈ S, Λ (n + c)) - (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hrew]
  have hA_nonneg : 0 ≤ (W.totient : ℝ) / (W : ℝ) * (∑ n ∈ S, Λ (n + c)) := by positivity
  have hB_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have habs : |(W.totient : ℝ) / (W : ℝ) * (∑ n ∈ S, Λ (n + c)) - (S.card : ℝ)| ≤
      (W.totient : ℝ) / (W : ℝ) * (∑ n ∈ S, Λ (n + c)) + (S.card : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

private lemma log_poly_bound {W : ℕ} (hW : 2 ≤ W) :
    (10 * Real.log (W : ℝ) + 19) ^ 4 ≤ (59 : ℝ) ^ 4 * (W : ℝ) := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  let z : ℝ := Real.sqrt (Real.sqrt (W : ℝ))
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hWpos)
  have hz2 : z ^ 2 = Real.sqrt (W : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hz4 : z ^ 4 = (W : ℝ) := by
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (W : ℝ)) ^ 2 := by rw [hz2]
      _ = (W : ℝ) := Real.sq_sqrt hWpos.le
  have hz1 : 1 ≤ z := by
    have : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
    have h1 : (1 : ℝ) ≤ Real.sqrt (W : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hWpos.le]; linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
    linarith
  have hlogW : Real.log (W : ℝ) ≤ 4 * z := by
    have h1 : Real.log (W : ℝ) = 4 * Real.log z := by
      rw [← hz4, Real.log_pow]
      push_cast
      rfl
    linarith [Real.log_le_sub_one_of_pos hz_pos]
  have hlin : 10 * Real.log (W : ℝ) + 19 ≤ 59 * z := by linarith
  have h0 : 0 ≤ 10 * Real.log (W : ℝ) + 19 := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W) : (1 : ℝ) ≤ W)
    linarith
  calc (10 * Real.log (W : ℝ) + 19) ^ 4
      ≤ (59 * z) ^ 4 := pow_le_pow_left₀ h0 hlin 4
    _ = (59 : ℝ) ^ 4 * z ^ 4 := by ring
    _ = (59 : ℝ) ^ 4 * (W : ℝ) := by rw [hz4]

end HLOriginZero

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k m _ _ _ _ I hI4 i₀ hi₀ ε hε
  let W₀ : ℕ := Nat.ceil ((59 : ℝ) ^ 4 / ε) + 3
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes W₀
  let q₀ : {q : ℕ // q.Prime ∧ 3 ≤ q} := ⟨p, hp_prime, by omega⟩
  rw [Filter.eventually_atTop]
  refine ⟨{q₀}, fun s hs => ?_⟩
  intro W r _
  have hq₀_mem : q₀ ∈ s := hs (Finset.mem_singleton_self q₀)
  have hprod_pos : 0 < ∏ q ∈ s, (q : ℕ) :=
    Finset.prod_pos fun q _ => by have := q.2.2; omega
  have hp_dvd : p ∣ ∏ q ∈ s, (q : ℕ) :=
    Finset.dvd_prod_of_mem (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hq₀_mem
  have hW_ge : W₀ ≤ W := by
    have h1 := Nat.le_of_dvd hprod_pos hp_dvd
    dsimp only [W]
    omega
  have hW2 : 2 ≤ W := by omega
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  let Mmax : ℕ := Finset.univ.sup m
  let N₀ : ℕ := max (max W Mmax) ((200 * W) ^ 4)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : W ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN3 : (200 * W) ^ 4 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcard3 : (Finset.univ : Finset (I.erase i₀)).card = 3 := by
    rw [Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem hi₀, hI4]
  let B : ℝ := 10 * Real.log (W : ℝ) + 19
  have hB0 : 0 ≤ B := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W) : (1 : ℝ) ≤ W)
    dsimp only [B]
    linarith
  have hfac : ∀ j : Fin (k + 2),
      ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j) - 1 : ℝ) : ℂ)‖ ≤
        ((N : ℝ) / (W : ℝ)) * B := fun j =>
    HLOriginZero.ap_single_factor_bound hW2 r hN1
      ((Finset.le_sup (f := m) (Finset.mem_univ j)).trans
        ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hN))
      hN3
  have hprod_bound :
      ‖∏ j : I.erase i₀,
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ)‖ ≤
        (((N : ℝ) / (W : ℝ)) * B) ^ 3 := by
    rw [Complex.norm_prod]
    calc ∏ j : I.erase i₀, ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ)‖
        ≤ ∏ _j : I.erase i₀, (((N : ℝ) / (W : ℝ)) * B) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hfac j.1)
      _ = (((N : ℝ) / (W : ℝ)) * B) ^ (Finset.univ : Finset (I.erase i₀)).card :=
          Finset.prod_const _
      _ = (((N : ℝ) / (W : ℝ)) * B) ^ 3 := by rw [hcard3]
  have hpre : ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 3))‖ =
      (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3) := by
    rw [Complex.norm_div, Complex.norm_mul, Complex.norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_natCast]
  have h4bound :
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 3)) *
        (∏ j : I.erase i₀,
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ)) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ))‖ ≤
        B ^ 4 / (W : ℝ) ^ 3 := by
    rw [Complex.norm_mul, Complex.norm_mul, hpre, Complex.norm_conj]
    have hmul1 :
        (‖∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ)‖) *
        ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ)‖ ≤
        ((((N : ℝ) / (W : ℝ)) * B) ^ 3) * (((N : ℝ) / (W : ℝ)) * B) :=
      mul_le_mul hprod_bound (hfac i₀) (norm_nonneg _) (by positivity)
    have hmul :
        (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3) *
          (‖∏ j : I.erase i₀,
              ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ)‖) *
          ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ)‖ ≤
        (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3) *
          ((((N : ℝ) / (W : ℝ)) * B) ^ 3) * (((N : ℝ) / (W : ℝ)) * B) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul1 (by positivity)
    have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    have hN4 : (N : ℝ) ^ 4 ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3 := by
      have h3 : (N : ℝ) ^ 3 ≤ ((N + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ hNpos.le hN_le 3
      calc (N : ℝ) ^ 4 = (N : ℝ) * (N : ℝ) ^ 3 := by ring
        _ ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h3 hNpos.le
    have hfrac : (N : ℝ) ^ 4 / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hN4
    have hsimp : (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3) *
        ((((N : ℝ) / (W : ℝ)) * B) ^ 3) * (((N : ℝ) / (W : ℝ)) * B) =
        ((N : ℝ) ^ 4 / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 3)) * (B ^ 4 / (W : ℝ) ^ 3) := by
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hWne : (W : ℝ) ≠ 0 := hWpos.ne'
      field_simp
    calc _ ≤ _ := hmul
      _ = _ := hsimp
      _ ≤ 1 * (B ^ 4 / (W : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = B ^ 4 / (W : ℝ) ^ 3 := one_mul _
  have hB4 : B ^ 4 / (W : ℝ) ^ 3 < ε := by
    have hpoly : B ^ 4 ≤ (59 : ℝ) ^ 4 * (W : ℝ) := HLOriginZero.log_poly_bound hW2
    have hW_gt : (59 : ℝ) ^ 4 / ε < (W : ℝ) := by
      have hceil : (59 : ℝ) ^ 4 / ε ≤ (Nat.ceil ((59 : ℝ) ^ 4 / ε) : ℝ) := Nat.le_ceil _
      have hW0_le : (W₀ : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_ge
      have hW0_eq : (W₀ : ℝ) = (Nat.ceil ((59 : ℝ) ^ 4 / ε) : ℝ) + 3 := by
        dsimp only [W₀]; push_cast; rfl
      linarith
    have h1 : B ^ 4 / (W : ℝ) ^ 3 ≤ (59 : ℝ) ^ 4 / (W : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc B ^ 4 * (W : ℝ) ^ 2 ≤ ((59 : ℝ) ^ 4 * (W : ℝ)) * (W : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = (59 : ℝ) ^ 4 * (W : ℝ) ^ 3 := by ring
    have h2 : (59 : ℝ) ^ 4 / (W : ℝ) ^ 2 ≤ (59 : ℝ) ^ 4 / (W : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hWpos]
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
      nlinarith
    have h3 : (59 : ℝ) ^ 4 / (W : ℝ) < ε := by
      rw [div_lt_iff₀ hWpos]
      rwa [div_lt_iff₀ hε, mul_comm] at hW_gt
    linarith
  exact lt_of_le_of_lt h4bound hB4
