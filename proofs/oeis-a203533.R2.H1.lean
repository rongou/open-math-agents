import OMAReductions.R_oeis_a203533_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/oeis-a203533.R1.H1.lean (same-root step reuse)

-- Source step: oeis-a203533.R1.H1
-- Source proof: proofs/oeis-a203533.R1.H1.lean (Git blob 8f22e694df0e6ad2f971dd682cb4799a5da2d662)
-- Target step: oeis-a203533.R2.H1
-- Normalized body SHA-256: 5aad17d50a7fd72ebec7f18498f4ded84a8d4943254f41d672a8db47139d098c
-- Corpus commit: 0b255468236cc12885629528c3dc5ada1aa75e68
-- Elaborate against the pinned OMA environment to confirm definitional equality.

namespace _oma_reuse_37dc846006dfc599c1f8f961

-- Proof of oeis-a203533.R1.H1
-- Credit: @LanglandsLin

open Finset OMA.S_oeis_a203533

namespace OMA_A203533_H1

-- =========================================================================
-- Part 0: Pure structural-recursion arithmetic helpers (fast in kernel!)
-- =========================================================================

private def s2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n == 0 then 0 else n % 2 + s2Fuel fuel (n / 2)

private lemma s2Fuel_eq_digits_sum :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → s2Fuel fuel n = (Nat.digits 2 n).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro n hn
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · unfold s2Fuel
      have hbeq : (n == 0) = false := beq_false_of_ne hn0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : n / 2 < 2 ^ fuel := by
        rw [pow_succ, mul_comm] at hn
        omega
      rw [ih (n / 2) hdiv, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn0), List.sum_cons]

private def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private lemma s2_zero : s2 0 = 0 := rfl

private lemma s2_pos_step {n : ℕ} (hn : n ≠ 0) : s2 n = n % 2 + s2 (n / 2) := by
  unfold s2
  rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn), List.sum_cons]

private lemma s2_pos {n : ℕ} (hn : 0 < n) : 0 < s2 n := by
  unfold s2
  have hnil : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 (Nat.pos_iff_ne_zero.mp hn))⟩

private lemma s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [s2_pos_step (by omega)]
    simp [Nat.mul_div_right _ (by decide : 0 < 2)]

private lemma s2_two_mul_add_one (n : ℕ) : s2 (2 * n + 1) = 1 + s2 n := by
  rw [s2_pos_step (by omega)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]

private lemma s2_le_log_add_one {n : ℕ} (hn : 0 < n) : s2 n ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; unfold s2; decide
    · have hdiv : 0 < n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by decide) (by omega)
      have ih' := ih (n / 2) hlt hdiv
      rw [s2_pos_step (by omega), hlog]
      omega

private lemma v2_fact_add_s2 (n : ℕ) : n.factorial.factorization 2 + s2 n = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : padicValNat 2 (n.factorial) = n - (Nat.digits 2 n).sum := by
    simpa using (sub_one_mul_padicValNat_factorial (p := 2) n)
  have h2 : n.factorial.factorization 2 = padicValNat 2 (n.factorial) :=
    Nat.factorization_def n.factorial Nat.prime_two
  have hle : (Nat.digits 2 n).sum ≤ n := Nat.digit_sum_le 2 n
  unfold s2
  rw [h2, h1]
  omega

private lemma s2_two_mul_sub_one {y : ℕ} (hy : 1 ≤ y) :
    s2 (2 * y - 1) = s2 y + y.factorization 2 := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases he : y % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
      have hk : 1 ≤ k := by omega
      have hsub : 2 * (2 * k) - 1 = 2 * (2 * k - 1) + 1 := by omega
      rw [hsub, s2_two_mul_add_one, ih k (by omega) hk, s2_two_mul,
          Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
      have hsub : 2 * (2 * k + 1) - 1 = 2 * (2 * k) + 1 := by omega
      have hndvd : ¬ 2 ∣ (2 * k + 1) := by omega
      rw [hsub, s2_two_mul_add_one, s2_two_mul, s2_two_mul_add_one,
          Nat.factorization_eq_zero_of_not_dvd hndvd]
      omega

private lemma Icc_one_succ (m : ℕ) : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma notMem_Icc_one (m : ℕ) : m + 1 ∉ Icc 1 m := by
  simp only [Finset.mem_Icc]
  omega

-- =========================================================================
-- Part 1: Exact 2-adic Inclusion-Exclusion Miracle Identity
-- =========================================================================

private lemma prod_Ico_add_mul_fact (y : ℕ) :
    ∀ k : ℕ, 1 ≤ k → (∏ x ∈ Ico 1 k, (x + y)) * y.factorial = (y + k - 1).factorial := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk]
    have hsub : y + (k + 1) - 1 = (y + k - 1) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
    have hmul : (k + y) = (y + k - 1) + 1 := by omega
    rw [← hmul]
    calc
      (∏ x ∈ Ico 1 k, (x + y)) * (k + y) * y.factorial
          = (k + y) * ((∏ x ∈ Ico 1 k, (x + y)) * y.factorial) := by ring
      _ = (k + y) * (y + k - 1).factorial := by rw [ih]

private lemma sum_Ico_v2_row {y : ℕ} (hy : 1 ≤ y) :
    (∑ x ∈ Ico 1 y, (x + y).factorization 2) + y.factorization 2 = y - 1 := by
  have hprod : (∏ x ∈ Ico 1 y, (x + y)) * y.factorial = (2 * y - 1).factorial := by
    simpa [two_mul] using prod_Ico_add_mul_fact y y hy
  have hp1 : (∏ x ∈ Ico 1 y, (x + y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x hx => by have := (Finset.mem_Ico.mp hx).1; omega
  have hp2 : y.factorial ≠ 0 := Nat.factorial_ne_zero y
  have hfac := congrArg (fun z => z.factorization 2) hprod
  rw [Nat.factorization_mul hp1 hp2, Finsupp.add_apply,
      Nat.factorization_prod_apply (fun x hx => by have := (Finset.mem_Ico.mp hx).1; omega)] at hfac
  have hv1 := v2_fact_add_s2 (2 * y - 1)
  have hv2 := v2_fact_add_s2 y
  have hs := s2_two_mul_sub_one hy
  omega

private lemma prod_Icc_eq_fact (M : ℕ) : (∏ y ∈ Icc 1 M, y) = M.factorial := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Icc_one_succ, Finset.prod_insert (notMem_Icc_one M), ih, Nat.factorial_succ]

private lemma sum_Icc_sub_one (M : ℕ) : (∑ y ∈ Icc 1 M, (y - 1)) = M * (M - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Icc_one_succ, Finset.sum_insert (notMem_Icc_one M), ih]
    have h2 : 2 * (M * (M - 1) / 2) = M * (M - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self M).two_dvd
    have h2' : 2 * ((M + 1) * M / 2) = (M + 1) * M := by
      simpa [Nat.add_sub_cancel] using Nat.mul_div_cancel' (Nat.even_mul_pred_self (M + 1)).two_dvd
    have hmul : M * (M - 1) + 2 * M = (M + 1) * M := by
      cases M with
      | zero => simp
      | succ k => simp; ring
    simp only [Nat.add_sub_cancel]
    omega

private def pairV2 (T : Finset ℕ) : ℕ :=
  ∑ y ∈ T, ∑ x ∈ T.filter (· < y), (x + y).factorization 2

private lemma pairV2_Icc (M : ℕ) :
    pairV2 (Icc 1 M) + M = M * (M - 1) / 2 + s2 M := by
  have hfilt : ∀ y ∈ Icc 1 M, (Icc 1 M).filter (· < y) = Ico 1 y := by
    intro y hy
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    have hyM := (Finset.mem_Icc.mp hy).2
    omega
  have hpv : pairV2 (Icc 1 M) = ∑ y ∈ Icc 1 M, ∑ x ∈ Ico 1 y, (x + y).factorization 2 := by
    unfold pairV2
    exact Finset.sum_congr rfl fun y hy => by rw [hfilt y hy]
  have hsum :
      (∑ y ∈ Icc 1 M, ∑ x ∈ Ico 1 y, (x + y).factorization 2) +
        (∑ y ∈ Icc 1 M, y.factorization 2) = ∑ y ∈ Icc 1 M, (y - 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y hy => sum_Ico_v2_row (Finset.mem_Icc.mp hy).1
  have hfact : (∑ y ∈ Icc 1 M, y.factorization 2) = M.factorial.factorization 2 := by
    rw [← prod_Icc_eq_fact M, Nat.factorization_prod_apply (fun y hy => by
      have := (Finset.mem_Icc.mp hy).1; omega)]
  have hv := v2_fact_add_s2 M
  rw [hpv]
  rw [hfact, sum_Icc_sub_one] at hsum
  omega

private lemma prod_Icc_add_mul_fact (p M : ℕ) :
    (∏ y ∈ Icc 1 M, (p + y)) * p.factorial = (p + M).factorial := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Icc_one_succ, Finset.prod_insert (notMem_Icc_one M)]
    have hadd : p + (M + 1) = (p + M) + 1 := by omega
    rw [hadd, Nat.factorial_succ]
    calc
      (p + M + 1) * (∏ y ∈ Icc 1 M, (p + y)) * p.factorial
          = (p + M + 1) * ((∏ y ∈ Icc 1 M, (p + y)) * p.factorial) := by ring
      _ = (p + M + 1) * (p + M).factorial := by rw [ih]

private lemma sum_erase_v2_row {p M : ℕ} (hp : p ∈ Icc 1 M) :
    (∑ y ∈ (Icc 1 M).erase p, (p + y).factorization 2) + 1 + p.factorization 2 + s2 (p + M) =
      M + s2 p := by
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
  have hprod := prod_Icc_add_mul_fact p M
  have hne1 : (∏ y ∈ Icc 1 M, (p + y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun y hy => by have := (Finset.mem_Icc.mp hy).1; omega
  have hfac := congrArg (fun z => z.factorization 2) hprod
  rw [Nat.factorization_mul hne1 (Nat.factorial_ne_zero p), Finsupp.add_apply,
      Nat.factorization_prod_apply (fun y hy => by have := (Finset.mem_Icc.mp hy).1; omega)] at hfac
  have herase :
      (∑ y ∈ Icc 1 M, (p + y).factorization 2) =
        (p + p).factorization 2 + ∑ y ∈ (Icc 1 M).erase p, (p + y).factorization 2 :=
    (Finset.add_sum_erase (Icc 1 M) (fun y => (p + y).factorization 2) hp).symm
  have h2p : (p + p).factorization 2 = 1 + p.factorization 2 := by
    rw [← two_mul, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
  have hv1 := v2_fact_add_s2 (p + M)
  have hv2 := v2_fact_add_s2 p
  omega

private lemma two_mul_pairV2 (T : Finset ℕ) :
    2 * pairV2 T = ∑ y ∈ T, ∑ x ∈ T.erase y, (x + y).factorization 2 := by
  classical
  have hsplit : ∀ y ∈ T,
      (∑ x ∈ T.erase y, (x + y).factorization 2) =
        (∑ x ∈ T.filter (· < y), (x + y).factorization 2) +
        (∑ x ∈ T.filter (y < ·), (x + y).factorization 2) := by
    intro y _
    have hdisj : Disjoint (T.filter (· < y)) (T.filter (y < ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hunion : T.erase y = T.filter (· < y) ∪ T.filter (y < ·) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hxT⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hxT, h⟩
        · exact Or.inr ⟨hxT, h⟩
      · rintro (⟨hxT, h⟩ | ⟨hxT, h⟩)
        · exact ⟨ne_of_lt h, hxT⟩
        · exact ⟨ne_of_gt h, hxT⟩
    rw [hunion, Finset.sum_union hdisj]
  have hsym :
      (∑ y ∈ T, ∑ x ∈ T.filter (y < ·), (x + y).factorization 2) =
        (∑ x ∈ T, ∑ y ∈ T.filter (· < x), (y + x).factorization 2) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y < x
    · simp [h, add_comm]
    · simp [h]
  calc
    2 * pairV2 T = pairV2 T + pairV2 T := by omega
    _ = (∑ y ∈ T, ∑ x ∈ T.filter (· < y), (x + y).factorization 2) +
          (∑ y ∈ T, ∑ x ∈ T.filter (y < ·), (x + y).factorization 2) := by
        unfold pairV2; rw [hsym]
    _ = ∑ y ∈ T, ((∑ x ∈ T.filter (· < y), (x + y).factorization 2) +
          (∑ x ∈ T.filter (y < ·), (x + y).factorization 2)) := by
        rw [← Finset.sum_add_distrib]
    _ = ∑ y ∈ T, ∑ x ∈ T.erase y, (x + y).factorization 2 :=
        Finset.sum_congr rfl fun y hy => (hsplit y hy).symm

private lemma pairV2_inclusion_exclusion {S D U : Finset ℕ}
    (hdisj : Disjoint S D) (hU : S ∪ D = U) :
    pairV2 U + pairV2 D =
      pairV2 S + ∑ p ∈ D, ∑ y ∈ U.erase p, (p + y).factorization 2 := by
  classical
  suffices h2 :
      2 * (pairV2 U + pairV2 D) =
        2 * (pairV2 S + ∑ p ∈ D, ∑ y ∈ U.erase p, (p + y).factorization 2) by omega
  rw [mul_add, mul_add, two_mul_pairV2 U, two_mul_pairV2 D, two_mul_pairV2 S]
  have hsumU :
      (∑ y ∈ U, ∑ x ∈ U.erase y, (x + y).factorization 2) =
        (∑ y ∈ S, ∑ x ∈ U.erase y, (x + y).factorization 2) +
        (∑ y ∈ D, ∑ x ∈ U.erase y, (x + y).factorization 2) := by
    rw [← hU, Finset.sum_union hdisj]
  have hSrow : ∀ y ∈ S,
      (∑ x ∈ U.erase y, (x + y).factorization 2) =
        (∑ x ∈ S.erase y, (x + y).factorization 2) + (∑ p ∈ D, (p + y).factorization 2) := by
    intro y hy
    have hunion : U.erase y = S.erase y ∪ D := by
      rw [← hU]
      ext x
      simp only [Finset.mem_erase, Finset.mem_union]
      have hyD : y ∉ D := Finset.disjoint_left.mp hdisj hy
      constructor
      · rintro ⟨hne, hS | hD⟩
        · exact Or.inl ⟨hne, hS⟩
        · exact Or.inr hD
      · rintro (⟨hne, hS⟩ | hD)
        · exact ⟨hne, Or.inl hS⟩
        · exact ⟨fun hxy => hyD (hxy ▸ hD), Or.inr hD⟩
    have hd : Disjoint (S.erase y) D := Disjoint.mono_left (Finset.erase_subset y S) hdisj
    rw [hunion, Finset.sum_union hd]
  have hDrow : ∀ p ∈ D,
      (∑ y ∈ U.erase p, (p + y).factorization 2) =
        (∑ y ∈ S, (p + y).factorization 2) + (∑ q ∈ D.erase p, (p + q).factorization 2) := by
    intro p hp
    have hunion : U.erase p = S ∪ D.erase p := by
      rw [← hU]
      ext x
      simp only [Finset.mem_erase, Finset.mem_union]
      have hpS : p ∉ S := Finset.disjoint_right.mp hdisj hp
      constructor
      · rintro ⟨hne, hS | hD⟩
        · exact Or.inl hS
        · exact Or.inr ⟨hne, hD⟩
      · rintro (hS | ⟨hne, hD⟩)
        · exact ⟨fun hxp => hpS (hxp ▸ hS), Or.inl hS⟩
        · exact ⟨hne, Or.inr hD⟩
    have hd : Disjoint S (D.erase p) := Disjoint.mono_right (Finset.erase_subset p D) hdisj
    rw [hunion, Finset.sum_union hd]
  have hcomm1 :
      (∑ y ∈ D, ∑ x ∈ U.erase y, (x + y).factorization 2) =
        ∑ p ∈ D, ∑ y ∈ U.erase p, (p + y).factorization 2 :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => by rw [add_comm]
  have hcomm2 :
      (∑ y ∈ D, ∑ x ∈ D.erase y, (x + y).factorization 2) =
        ∑ p ∈ D, ∑ q ∈ D.erase p, (p + q).factorization 2 :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [add_comm]
  have hcross :
      (∑ y ∈ S, ∑ p ∈ D, (p + y).factorization 2) =
        ∑ p ∈ D, ∑ y ∈ S, (p + y).factorization 2 := Finset.sum_comm
  rw [hsumU, Finset.sum_congr rfl hSrow, Finset.sum_add_distrib, hcomm1, hcomm2, hcross]
  have hDsum :
      (∑ p ∈ D, ∑ y ∈ U.erase p, (p + y).factorization 2) =
        (∑ p ∈ D, ∑ y ∈ S, (p + y).factorization 2) +
        (∑ p ∈ D, ∑ q ∈ D.erase p, (p + q).factorization 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hDrow
  omega

private lemma pairV2_odd_ge {D : Finset ℕ} (h2 : 2 ∈ D)
    (hodd : ∀ p ∈ D, p ≠ 2 → p % 2 = 1) :
    (D.card - 1) * (D.card - 2) / 2 ≤ pairV2 D := by
  classical
  let O := D.erase 2
  have hcard : O.card = D.card - 1 := Finset.card_erase_of_mem h2
  have hsub : O ⊆ D := Finset.erase_subset 2 D
  have hmono : pairV2 O ≤ pairV2 D := by
    unfold pairV2
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    refine Finset.sum_le_sum fun y _ => ?_
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hsub)
  have hO : O.card * (O.card - 1) / 2 ≤ pairV2 O := by
    have h2O : 2 * pairV2 O = ∑ y ∈ O, ∑ x ∈ O.erase y, (x + y).factorization 2 := two_mul_pairV2 O
    have hge2 : ∑ y ∈ O, ∑ x ∈ O.erase y, (1 : ℕ) ≤ ∑ y ∈ O, ∑ x ∈ O.erase y, (x + y).factorization 2 := by
      refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun x hx => ?_
      have hxO := Finset.mem_of_mem_erase hx
      have hy1 := hodd y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
      have hx1 := hodd x (Finset.mem_of_mem_erase hxO) (Finset.ne_of_mem_erase hxO)
      have hdvd : 2 ∣ x + y := by omega
      exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) hdvd
    have hones : (∑ y ∈ O, ∑ _x ∈ O.erase y, (1 : ℕ)) = O.card * (O.card - 1) := by
      have : ∀ y ∈ O, (∑ _x ∈ O.erase y, (1 : ℕ)) = O.card - 1 := fun y hy => by
        simp [Finset.card_erase_of_mem hy]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    omega
  rw [hcard] at hO
  have hsub2 : D.card - 1 - 1 = D.card - 2 := by omega
  rw [hsub2] at hO
  exact le_trans hO hmono

private def sumS2 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, s2 j

private lemma sf_v2_add_sumS2 {n : ℕ} (hn : 1 ≤ n) :
    (sf (n - 1)).factorization 2 + sumS2 n = n * (n - 1) / 2 := by
  have hsf : (sf (n - 1)).factorization 2 = ∑ j ∈ Finset.range n, j.factorial.factorization 2 := by
    rw [sf, Nat.sub_add_cancel hn,
        Nat.factorization_prod_apply (fun j _ => Nat.factorial_ne_zero j)]
  rw [hsf, sumS2, ← Finset.sum_add_distrib]
  have hcongr : (∑ j ∈ Finset.range n, (j.factorial.factorization 2 + s2 j)) =
      ∑ j ∈ Finset.range n, j :=
    Finset.sum_congr rfl fun j _ => v2_fact_add_s2 j
  rw [hcongr, Finset.sum_range_id]

private lemma composite_infinite : Set.Infinite {m : ℕ | 1 < m ∧ ¬m.Prime} := by
  refine Set.infinite_of_forall_exists_gt fun k => ?_
  refine ⟨2 * (k + 2), ⟨by omega, ?_⟩, by omega⟩
  intro hp
  have hdvd : 2 ∣ 2 * (k + 2) := dvd_mul_right 2 _
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega

private lemma c_strictMono : StrictMono (fun i => Nat.nth (fun m : ℕ => 1 < m ∧ ¬m.Prime) i) :=
  Nat.nth_strictMono composite_infinite

private lemma c_mem_composite {i : ℕ} : 1 < c i ∧ ¬(c i).Prime :=
  Nat.nth_mem_of_infinite composite_infinite (i - 1)

private lemma c_four_le (i : ℕ) : 4 ≤ c i := by
  obtain ⟨h1, hnp⟩ := @c_mem_composite i
  by_contra hlt
  have : c i = 2 ∨ c i = 3 := by omega
  rcases this with h | h <;> rw [h] at hnp
  · exact hnp Nat.prime_two
  · exact hnp Nat.prime_three

private lemma c_strictMono_pos {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : c i < c j := by
  unfold c
  exact c_strictMono (by omega)

private lemma c_injOn (n : ℕ) : Set.InjOn c (Icc 1 n : Set ℕ) := by
  intro a ha b hb hab
  have ha1 := (Finset.mem_Icc.mp ha).1
  have hb1 := (Finset.mem_Icc.mp hb).1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ne_of_lt (c_strictMono_pos ha1 h) hab
  · exact ne_of_gt (c_strictMono_pos hb1 h) hab

private lemma c_image_eq_filter {n : ℕ} (hn : 1 ≤ n) :
    (Icc 1 n).image c = (Icc 1 (c n)).filter (fun m => 1 < m ∧ ¬m.Prime) := by
  classical
  ext m
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨hi1, hin⟩, rfl⟩
    refine ⟨⟨by have := c_four_le i; omega, ?_⟩, c_mem_composite⟩
    by_cases heq : i = n
    · rw [heq]
    · exact le_of_lt (c_strictMono_pos hi1 (by omega))
  · rintro ⟨⟨_, hmle⟩, hm1, hmnp⟩
    let k := Nat.count (fun x : ℕ => 1 < x ∧ ¬x.Prime) m
    have hcm : Nat.nth (fun x : ℕ => 1 < x ∧ ¬x.Prime) k = m :=
      Nat.nth_count ⟨hm1, hmnp⟩
    have hkn : k ≤ n - 1 := by
      by_contra hgt
      have hlt : n - 1 < k := by omega
      have hstep : Nat.nth (fun x : ℕ => 1 < x ∧ ¬x.Prime) (n - 1) <
          Nat.nth (fun x : ℕ => 1 < x ∧ ¬x.Prime) k := c_strictMono hlt
      rw [hcm] at hstep
      change c n < m at hstep
      omega
    refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
    simpa [c] using hcm

private lemma partition_Icc_c {n : ℕ} (hn : 1 ≤ n) :
    Disjoint ((Icc 1 n).image c) ((Icc 1 (c n)).filter (fun m => m = 1 ∨ m.Prime)) ∧
    ((Icc 1 n).image c) ∪ ((Icc 1 (c n)).filter (fun m => m = 1 ∨ m.Prime)) = Icc 1 (c n) ∧
    n + ((Icc 1 (c n)).filter (fun m => m = 1 ∨ m.Prime)).card = c n := by
  classical
  have hS_eq := c_image_eq_filter hn
  have hdisj : Disjoint ((Icc 1 n).image c) ((Icc 1 (c n)).filter (fun m => m = 1 ∨ m.Prime)) := by
    rw [hS_eq, Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    rcases (Finset.mem_filter.mp hx2).2 with rfl | hp
    · omega
    · exact h1.2 hp
  have hunion : ((Icc 1 n).image c) ∪ ((Icc 1 (c n)).filter (fun m => m = 1 ∨ m.Prime)) = Icc 1 (c n) := by
    rw [hS_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hx1 : x = 1
      · exact Or.inr ⟨h, Or.inl hx1⟩
      · by_cases hxp : x.Prime
        · exact Or.inr ⟨h, Or.inr hxp⟩
        · exact Or.inl ⟨h, ⟨by omega, hxp⟩⟩
  have hScard : ((Icc 1 n).image c).card = n := by
    rw [Finset.card_image_of_injOn (c_injOn n)]
    simp
  have hcard : n + ((Icc 1 (c n)).filter (fun m => m = 1 ∨ m.Prime)).card = c n := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard] at this
    simpa using this.symm
  exact ⟨hdisj, hunion, hcard⟩

private lemma v_v2_eq_pairV2 {n : ℕ} :
    (v n).factorization 2 = pairV2 ((Icc 1 n).image c) := by
  classical
  have hrow_ne : ∀ j ∈ Icc 1 n, (∏ i ∈ Ico 1 j, (c i + c j)) ≠ 0 := fun j _ =>
    Finset.prod_ne_zero_iff.mpr fun i _ => by have := c_four_le i; omega
  rw [v, Nat.factorization_prod_apply hrow_ne]
  have hinner : ∀ j ∈ Icc 1 n,
      (∏ i ∈ Ico 1 j, (c i + c j)).factorization 2 =
        ∑ i ∈ Ico 1 j, (c i + c j).factorization 2 := fun j _ =>
    Nat.factorization_prod_apply fun i _ => by have := c_four_le i; omega
  rw [Finset.sum_congr rfl hinner]
  unfold pairV2
  rw [Finset.sum_image (c_injOn n)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj1 := (Finset.mem_Icc.mp hj).1
  have hjn := (Finset.mem_Icc.mp hj).2
  have hfilt : ((Icc 1 n).image c).filter (· < c j) = (Ico 1 j).image c := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨i, ⟨hi1, hin⟩, rfl⟩, hlt⟩
      refine ⟨i, ⟨hi1, ?_⟩, rfl⟩
      by_contra hge
      have hle : j ≤ i := by omega
      rcases eq_or_lt_of_le hle with rfl | hji
      · exact lt_irrefl _ hlt
      · exact not_lt_of_ge (le_of_lt (c_strictMono_pos hj1 hji)) hlt
    · rintro ⟨i, ⟨hi1, hij⟩, rfl⟩
      exact ⟨⟨i, ⟨hi1, by omega⟩, rfl⟩, c_strictMono_pos hi1 hij⟩
  rw [hfilt, Finset.sum_image ((c_injOn n).mono (fun x hx => by
    have := Finset.mem_Ico.mp hx; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩))]

private lemma master_ie_ineq {n : ℕ} (hn : 1 ≤ n) :
    let M := c n
    let D := (Icc 1 M).filter (fun m => m = 1 ∨ m.Prime)
    M + D.card + (∑ p ∈ D, s2 p) ≤ sumS2 n + (∑ p ∈ D, s2 (p + M)) + s2 M + 2 →
      (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  classical
  intro M D hcond
  obtain ⟨hdisj, hunion, hMcard⟩ := partition_Icc_c hn
  have hM4 : 4 ≤ M := c_four_le n
  have h2D : 2 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, Or.inr Nat.prime_two⟩
  have hoddD : ∀ p ∈ D, p ≠ 2 → p % 2 = 1 := by
    intro p hp hp2
    rcases (Finset.mem_filter.mp hp).2 with rfl | hprime
    · rfl
    · rcases hprime.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · exact hodd
  have hD_card_ge : 2 ≤ D.card := by
    have h1D : 1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, Or.inl rfl⟩
    have hsub : ({1, 2} : Finset ℕ) ⊆ D := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h1D
      · rw [Finset.mem_singleton.mp hx]; exact h2D
    exact le_trans (by decide : 2 ≤ ({1, 2} : Finset ℕ).card) (Finset.card_le_card hsub)
  have hv2D_sum : (∑ p ∈ D, p.factorization 2) = 1 := by
    rw [← Finset.add_sum_erase D (fun p => p.factorization 2) h2D]
    have hzero : (∑ p ∈ D.erase 2, p.factorization 2) = 0 :=
      Finset.sum_eq_zero fun p hp =>
        Nat.factorization_eq_zero_of_not_dvd (by
          have := hoddD p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp); omega)
    rw [hzero, Nat.Prime.factorization_self Nat.prime_two]
  have hrow_sum :
      (∑ p ∈ D, ∑ y ∈ (Icc 1 M).erase p, (p + y).factorization 2) +
        D.card + 1 + (∑ p ∈ D, s2 (p + M)) = D.card * M + (∑ p ∈ D, s2 p) := by
    have h1 : ∀ p ∈ D,
        (∑ y ∈ (Icc 1 M).erase p, (p + y).factorization 2) + 1 + p.factorization 2 + s2 (p + M) =
          M + s2 p := fun p hp => sum_erase_v2_row (Finset.mem_filter.mp hp).1
    have h2 := Finset.sum_congr rfl h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h2
    rw [hv2D_sum] at h2
    omega
  have hie := pairV2_inclusion_exclusion hdisj hunion
  have hpairU := pairV2_Icc M
  have hpairD := pairV2_odd_ge h2D hoddD
  have hsf := sf_v2_add_sumS2 hn
  have hv_eq : (v n).factorization 2 = pairV2 ((Icc 1 n).image c) := v_v2_eq_pairV2
  set d := D.card
  have hM1 : 1 ≤ M := by omega
  have hd1 : 1 ≤ d := by omega
  have hevM : 2 * (M * (M - 1) / 2) = M * (M - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self M).two_dvd
  have hevn : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hevd : 2 * ((d - 1) * (d - 2) / 2) = (d - 1) * (d - 2) := by
    have : 2 ∣ (d - 1) * ((d - 1) - 1) := (Nat.even_mul_pred_self (d - 1)).two_dvd
    have hsub : d - 1 - 1 = d - 2 := by omega
    rw [hsub] at this
    exact Nat.mul_div_cancel' this
  have hquad : M * (M - 1) + (d - 1) * (d - 2) + 4 * d = n * (n - 1) + 2 * d * M + 2 := by
    zify [hM1, hn, hd1, hD_card_ge]
    have hM_z : (M : ℤ) = (n : ℤ) + (d : ℤ) := by exact_mod_cast hMcard.symm
    rw [hM_z]
    ring
  change pairV2 (Icc 1 M) + pairV2 D =
    pairV2 ((Icc 1 n).image c) + ∑ p ∈ D, ∑ y ∈ (Icc 1 M).erase p, (p + y).factorization 2 at hie
  rw [hv_eq]
  linarith

private lemma master_simple_ineq {n : ℕ} (hn : 1 ≤ n) :
    let M := c n
    let D := (Icc 1 M).filter (fun m => m = 1 ∨ m.Prime)
    M + D.card * (Nat.log 2 M + 1) ≤ sumS2 n →
      (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  intro M D hbound
  have hD_s2_le : (∑ p ∈ D, s2 p) ≤ D.card * (Nat.log 2 M + 1) := by
    calc
      (∑ p ∈ D, s2 p) ≤ ∑ _p ∈ D, (Nat.log 2 M + 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        have hle := s2_le_log_add_one (by omega : 0 < p)
        have hlog := Nat.log_mono_right hpIcc.2 (b := 2)
        omega
      _ = D.card * (Nat.log 2 M + 1) := by simp
  have hD_s2_ge : D.card ≤ ∑ p ∈ D, s2 (p + M) := by
    calc
      D.card = ∑ _p ∈ D, 1 := by simp
      _ ≤ ∑ p ∈ D, s2 (p + M) := Finset.sum_le_sum fun p hp =>
        s2_pos (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega)
  exact master_ie_ineq hn (by dsimp only [M, D] at *; omega)

-- =========================================================================
-- Part 2: Pure Nat lower bound on sumS2 (n)
-- =========================================================================

private lemma sumS2_mono {a b : ℕ} (h : a ≤ b) : sumS2 a ≤ sumS2 b := by
  unfold sumS2
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma sumS2_add_pow_two (k r : ℕ) (hr : r ≤ 2 ^ k) :
    sumS2 (2 ^ k + r) = sumS2 (2 ^ k) + r + sumS2 r := by
  induction r with
  | zero => simp [sumS2]
  | succ r ih =>
    have hle : r ≤ 2 ^ k := by omega
    have hlt : r < 2 ^ k := by omega
    have hstep : s2 (2 ^ k + r) = 1 + s2 r := by
      clear ih hr hle
      induction k generalizing r with
      | zero =>
        have hr0 : r = 0 := by omega
        rw [hr0]; unfold s2; decide
      | succ k ihk =>
        have hne : 2 ^ (k + 1) + r ≠ 0 := by positivity
        rw [s2_pos_step hne]
        have hmod : (2 ^ (k + 1) + r) % 2 = r % 2 := by
          rw [pow_succ, mul_comm]; omega
        have hdiv : (2 ^ (k + 1) + r) / 2 = 2 ^ k + r / 2 := by
          rw [pow_succ, mul_comm]; omega
        rw [hmod, hdiv, ihk (r / 2) (by omega)]
        by_cases hr0 : r = 0
        · rw [hr0, s2_zero]
        · rw [s2_pos_step hr0]; omega
    unfold sumS2 at *
    rw [show 2 ^ k + (r + 1) = (2 ^ k + r) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih hle, hstep]
    omega

private lemma sumS2_pow_two (k : ℕ) : 2 * sumS2 (2 ^ k) = k * 2 ^ k := by
  induction k with
  | zero => unfold sumS2; simp [s2_zero]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [hpow, sumS2_add_pow_two k (2 ^ k) le_rfl]
    have : 2 * (sumS2 (2 ^ k) + 2 ^ k + sumS2 (2 ^ k)) = 2 * (2 * sumS2 (2 ^ k)) + 2 * 2 ^ k := by ring
    rw [this, ih]
    ring

private lemma two_mul_le_pow_sub_one (t : ℕ) : 2 * t + 1 ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
    omega

private lemma sumS2_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n * n ≤ 2 * sumS2 n + 2 ^ (Nat.log 2 n - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    set k := Nat.log 2 n
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hk1 : 1 ≤ k := by omega
      have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hhi : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
      set r := n - 2 ^ k
      have hr_eq : n = 2 ^ k + r := by omega
      have hr_lt : r < 2 ^ k := by rw [pow_succ] at hhi; omega
      have hadd := sumS2_add_pow_two k r (le_of_lt hr_lt)
      have hpow := sumS2_pow_two k
      rw [hr_eq, hadd]
      by_cases hr0 : r = 0
      · rw [hr0, add_zero]
        have hs0 : sumS2 0 = 0 := by simp [sumS2]
        rw [hs0, add_zero, add_zero, hpow]
        exact Nat.le_add_right _ _
      · have hr_pos : 1 ≤ r := by omega
        have hr_lt_n : r < n := by omega
        have ihr := ih r hr_lt_n hr_pos
        set j := Nat.log 2 r
        have hj_lt : j < k := by
          have : 2 ^ j ≤ r := Nat.pow_log_le_self 2 (by omega)
          by_contra hge
          have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        by_cases hjk : k ≤ j + 2
        · have hjpow : 2 ^ (j - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          by_cases hk2 : k = 1
          · rw [hk2]; omega
          · have hk2' : 2 ≤ k := by omega
            have hkr : (k - 2) * r ≤ j * r := Nat.mul_le_mul_right r (by omega)
            have hexp : k * (2 ^ k + r) = k * 2 ^ k + 2 * r + (k - 2) * r := by
              zify [hk2']; ring
            omega
        · have hk2 : 2 ≤ k := by omega
          have hjk' : j + 2 ≤ k := by omega
          have hr_ub : r < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) r
          have haux := two_mul_le_pow_sub_one (k - 2 - j)
          have hexp : (k - 2 - j) + 1 + j = k - 1 := by omega
          have hmul : (2 * (k - 2 - j) + 1) * 2 ^ j ≤ 2 ^ (k - 1) := by
            calc
              (2 * (k - 2 - j) + 1) * 2 ^ j ≤ 2 ^ ((k - 2 - j) + 1) * 2 ^ j :=
                Nat.mul_le_mul_right _ haux
              _ = 2 ^ ((k - 2 - j) + 1 + j) := (pow_add 2 _ _).symm
              _ = 2 ^ (k - 1) := by rw [hexp]
          have hstep : (k - 2 - j) * r + 2 ^ (j - 1) ≤ 2 ^ (k - 1) := by
            have h1 : (k - 2 - j) * r ≤ (k - 2 - j) * (2 * 2 ^ j) := by
              have : r ≤ 2 * 2 ^ j := by rw [pow_succ, mul_comm] at hr_ub; omega
              exact Nat.mul_le_mul_left _ this
            have h2 : 2 ^ (j - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            nlinarith
          have hdecomp : k * (2 ^ k + r) = k * 2 ^ k + 2 * r + j * r + (k - 2 - j) * r := by
            have hsub_le : j ≤ k - 2 := by omega
            zify [hk2, hsub_le]; ring
          omega

private lemma four_mul_sumS2_ge {n : ℕ} (hn : 2 ≤ n) :
    (2 * Nat.log 2 n - 1) * n ≤ 4 * sumS2 n := by
  have h1 := sumS2_lower_bound (by omega : 1 ≤ n)
  set k := Nat.log 2 n
  have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hpow : 2 * 2 ^ (k - 1) ≤ n := by
    have : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [this]
    exact Nat.pow_log_le_self 2 (by omega)
  have h2k1 : 1 ≤ 2 * k := by omega
  have hident : (2 * k - 1) * n + n = 2 * (k * n) := by
    zify [h2k1]; ring
  omega

-- =========================================================================
-- Part 3: Mod-210 prime upper bound and infinite tail M >= 8192
-- =========================================================================

private lemma card_coprime_210 :
    ((Finset.range 210).filter (fun r => Nat.Coprime r 210)).card = 48 := by
  decide

private lemma card_coprime_210_Ico (q : ℕ) :
    ((Finset.Ico (210 * q) (210 * (q + 1))).filter (fun m => Nat.Coprime m 210)).card = 48 := by
  have hmap :
      (Finset.Ico (210 * q) (210 * (q + 1))).filter (fun m => Nat.Coprime m 210) =
        ((Finset.range 210).filter (fun r => Nat.Coprime r 210)).image (fun r => 210 * q + r) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hcop⟩
      refine ⟨m - 210 * q, ⟨by omega, ?_⟩, by omega⟩
      have heq : m = 210 * q + (m - 210 * q) := by omega
      rw [heq, Nat.coprime_comm, Nat.coprime_mul_left_add_right, Nat.coprime_comm] at hcop
      exact hcop
    · rintro ⟨r, ⟨hr, hcop⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.coprime_comm, Nat.coprime_mul_left_add_right, Nat.coprime_comm]
      exact hcop
  rw [hmap, Finset.card_image_of_injective _ (fun a b h => by omega), card_coprime_210]

private lemma card_coprime_210_range (Q : ℕ) :
    ((Finset.range (210 * Q)).filter (fun m => Nat.Coprime m 210)).card = 48 * Q := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hunion : Finset.range (210 * (Q + 1)) =
        Finset.range (210 * Q) ∪ Finset.Ico (210 * Q) (210 * (Q + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (210 * Q)) (Finset.Ico (210 * Q) (210 * (Q + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := Finset.mem_range.mp hx1
      have := (Finset.mem_Ico.mp hx2).1
      omega
    rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj),
        ih, card_coprime_210_Ico]
    ring

private lemma D_card_le_mod210 (M : ℕ) :
    ((Icc 1 M).filter (fun m => m = 1 ∨ m.Prime)).card ≤ 48 * (M / 210 + 1) + 5 := by
  let D := (Icc 1 M).filter (fun m => m = 1 ∨ m.Prime)
  let small : Finset ℕ := {1, 2, 3, 5, 7}
  let cop := (Finset.range (210 * (M / 210 + 1))).filter (fun m => Nat.Coprime m 210)
  have hsub : D ⊆ small ∪ cop := by
    intro m hm
    obtain ⟨hIcc, h1 | hp⟩ := Finset.mem_filter.mp hm
    · exact Finset.mem_union_left _ (by simp [small, h1])
    · by_cases hle7 : m ≤ 7
      · have h2le : 2 ≤ m := hp.two_le
        have hcases : m = 2 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by
          have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hp (by decide)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd hp (by decide)
          · exact Or.inr (Or.inr (Or.inr rfl))
        rcases hcases with rfl | rfl | rfl | rfl <;>
          exact Finset.mem_union_left _ (by simp [small])
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
        · have := (Finset.mem_Icc.mp hIcc).2; omega
        · rw [Nat.Prime.coprime_iff_not_dvd hp]
          intro hdvd
          have h210 : 210 = 2 * 3 * 5 * 7 := by norm_num
          rw [h210] at hdvd
          rcases hp.dvd_mul.mp hdvd with h | h7
          · rcases hp.dvd_mul.mp h with h' | h5
            · rcases hp.dvd_mul.mp h' with h2 | h3
              · have := Nat.le_of_dvd (by decide) h2; omega
              · have := Nat.le_of_dvd (by decide) h3; omega
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega
  calc
    D.card ≤ (small ∪ cop).card := Finset.card_le_card hsub
    _ ≤ small.card + cop.card := Finset.card_union_le _ _
    _ = 5 + 48 * (M / 210 + 1) := by rw [card_coprime_210_range]; rfl
    _ = 48 * (M / 210 + 1) + 5 := by omega

private lemma solve_large {n : ℕ} (hn : 1 ≤ n) (hM : 8192 ≤ c n) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  apply master_simple_ineq hn
  set M := c n
  set D := (Icc 1 M).filter (fun m => m = 1 ∨ m.Prime)
  set d := D.card
  set k := Nat.log 2 M
  have hk13 : 13 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hM)
  have hM_pow : 2 ^ k ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hd_ub : d ≤ 48 * (M / 210 + 1) + 5 := D_card_le_mod210 M
  have hM_eq : n + d = M := (partition_Icc_c hn).2.2
  have hd210 : 210 * d ≤ 48 * M + 11130 := by
    have hdiv : 210 * (M / 210) ≤ M := Nat.mul_div_le M 210
    omega
  have hn210 : 162 * M ≤ 210 * n + 11130 := by omega
  have hn_half : 2 ^ (k - 1) ≤ n := by
    have h2pow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have hlog_n : k - 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn_half
  have hsum4 : (2 * k - 3) * n ≤ 4 * sumS2 n := by
    have h4 := four_mul_sumS2_ge (by omega : 2 ≤ n)
    have hmono : 2 * k - 3 ≤ 2 * Nat.log 2 n - 1 := by omega
    exact le_trans (Nat.mul_le_mul_right n hmono) h4
  have hpow_lin : 600 * k + 100 ≤ M := by
    have haux : ∀ t : ℕ, 13 ≤ t → 600 * t + 100 ≤ 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => decide
      | succ t ht ih => rw [pow_succ]; omega
    exact le_trans (haux k hk13) hM_pow
  have hmul_target : 4 * (M + d * (k + 1)) ≤ (2 * k - 3) * n := by
    suffices h210 : 210 * (4 * (M + d * (k + 1))) ≤ 210 * ((2 * k - 3) * n) by omega
    have h1 : 210 * (4 * (M + d * (k + 1))) = 840 * M + 4 * (k + 1) * (210 * d) := by ring
    have h2 : 210 * ((2 * k - 3) * n) = (2 * k - 3) * (210 * n) := by ring
    rw [h1, h2]
    have h3 : 4 * (k + 1) * (210 * d) ≤ 4 * (k + 1) * (48 * M + 11130) :=
      Nat.mul_le_mul_left _ hd210
    have h4 : (2 * k - 3) * (162 * M - 11130) ≤ (2 * k - 3) * (210 * n) :=
      Nat.mul_le_mul_left _ (by omega)
    have h5 : 840 * M + 4 * (k + 1) * (48 * M + 11130) ≤ (2 * k - 3) * (162 * M - 11130) := by
      have hM_big : 11130 ≤ 162 * M := by omega
      have h2k3 : 3 ≤ 2 * k := by omega
      zify [h2k3, hM_big]
      have hk_z : (13 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk13
      have hM_z : 600 * (k : ℤ) + 100 ≤ (M : ℤ) := by exact_mod_cast hpow_lin
      nlinarith
    omega
  omega

-- =========================================================================
-- Part 4A: Medium range 286 <= M <= 8191 via structural-recursion sieve
-- =========================================================================

private def isCand71 (x : ℕ) : Bool :=
  if 71 < x then
    x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 && x % 11 != 0 &&
    x % 13 != 0 && x % 17 != 0 && x % 19 != 0 && x % 23 != 0 && x % 29 != 0 &&
    x % 31 != 0 && x % 37 != 0 && x % 41 != 0 && x % 43 != 0 && x % 47 != 0 &&
    x % 53 != 0 && x % 59 != 0 && x % 61 != 0 && x % 67 != 0 && x % 71 != 0
  else
    x == 1 || x == 2 || x == 3 || x == 5 || x == 7 || x == 11 || x == 13 || x == 17 ||
    x == 19 || x == 23 || x == 29 || x == 31 || x == 37 || x == 41 || x == 43 ||
    x == 47 || x == 53 || x == 59 || x == 61 || x == 67 || x == 71

private lemma isCand71_le_71_ok :
    (List.range 72).all (fun x =>
      if x == 1 || x == 2 || x == 3 || x == 5 || x == 7 ||
         (2 ≤ x && x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0)
      then isCand71 x else true) = true := by
  decide

private lemma prime_imp_isCand71 {x : ℕ} (hx : x = 1 ∨ x.Prime) : isCand71 x = true := by
  rcases hx with rfl | hp
  · rfl
  · have hnot : ∀ p : ℕ, p.Prime → x ≠ p → x % p ≠ 0 := fun p hp_p hne hmod => by
      have hdvd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | heq
      · exact hp_p.ne_one h1
      · exact hne heq.symm
    by_cases hgt : 71 < x
    · unfold isCand71
      simp only [hgt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals exact hnot _ (by decide) (by omega)
    · have hmem : x ∈ List.range 72 := List.mem_range.mpr (by omega)
      have hok := List.all_eq_true.mp isCand71_le_71_ok x hmem
      have hcond : (x == 1 || x == 2 || x == 3 || x == 5 || x == 7 ||
          (2 ≤ x && x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0)) = true := by
        by_cases hsm : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7
        · rcases hsm with rfl | rfl | rfl | rfl <;> decide
        · have h2 : 2 ≤ x := hp.two_le
          have hm2 : x % 2 ≠ 0 := hnot 2 (by decide) (by tauto)
          have hm3 : x % 3 ≠ 0 := hnot 3 (by decide) (by tauto)
          have hm5 : x % 5 ≠ 0 := hnot 5 (by decide) (by tauto)
          have hm7 : x % 7 ≠ 0 := hnot 7 (by decide) (by tauto)
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
          exact Or.inr ⟨⟨⟨⟨h2, hm2⟩, hm3⟩, hm5⟩, hm7⟩
      rw [hcond] at hok
      simpa using hok

private def candCount71Aux : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => candCount71Aux k (acc + if isCand71 (k + 1) then 1 else 0)

private lemma candCount71Aux_eq (B acc : ℕ) :
    candCount71Aux B acc = acc + ((Icc 1 B).filter (fun x => isCand71 x = true)).card := by
  induction B generalizing acc with
  | zero => simp [candCount71Aux]
  | succ B ih =>
    rw [candCount71Aux, ih, Icc_one_succ, Finset.filter_insert]
    by_cases h : isCand71 (B + 1) = true
    · have hnot : B + 1 ∉ (Icc 1 B).filter (fun x => isCand71 x = true) :=
        fun hm => notMem_Icc_one B (Finset.mem_filter.mp hm).1
      simp [h, Finset.card_insert_of_notMem hnot]; omega
    · simp [h]

private lemma D_card_le_candCount71 (B : ℕ) :
    ((Icc 1 B).filter (fun m => m = 1 ∨ m.Prime)).card ≤ candCount71Aux B 0 := by
  rw [candCount71Aux_eq, zero_add]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨hIcc, h1p⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hIcc, prime_imp_isCand71 h1p⟩

private def log2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m < 2 then 0 else 1 + log2Fuel fuel (m / 2)

private lemma log2Fuel_eq : ∀ (fuel m : ℕ), m < 2 ^ fuel → log2Fuel fuel m = Nat.log 2 m := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro m hm
    unfold log2Fuel
    by_cases hlt : m < 2
    · simp only [hlt, ↓reduceIte]
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · simp only [hlt, ↓reduceIte]
      have hdiv : m / 2 < 2 ^ fuel := by rw [pow_succ, mul_comm] at hm; omega
      rw [Nat.log_of_one_lt_of_le (by decide) (by omega : 2 ≤ m), ih (m / 2) hdiv]
      omega

private def sumS2FastFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m =>
    if m == 0 then 0
    else
      let b := log2Fuel 16 m
      let p := 2 ^ b
      b * (p / 2) + (m - p) + sumS2FastFuel fuel (m - p)

private lemma sumS2FastFuel_eq :
    ∀ (fuel m : ℕ), m < 2 ^ fuel → fuel ≤ 16 → sumS2FastFuel fuel m = sumS2 m := by
  intro fuel
  induction fuel with
  | zero =>
    intro m hm _
    have : m = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro m hm hle16
    by_cases hm0 : m = 0
    · subst hm0; rfl
    · unfold sumS2FastFuel
      have hbeq : (m == 0) = false := beq_false_of_ne hm0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hm16 : m < 2 ^ 16 := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hle16)
      rw [log2Fuel_eq 16 m hm16]
      set b := Nat.log 2 m
      set p := 2 ^ b
      have hp_le : p ≤ m := Nat.pow_log_le_self 2 hm0
      have hp_lt : m < 2 * p := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
        rw [pow_succ, mul_comm] at hlt
        exact hlt
      have hrem_lt : m - p < 2 ^ fuel := by
        have hb_le : b ≤ fuel := by
          by_contra hgt
          have : 2 ^ (fuel + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have : p ≤ 2 ^ fuel := Nat.pow_le_pow_right (by decide) hb_le
        omega
      rw [ih (m - p) hrem_lt (by omega)]
      have hdecomp : m = p + (m - p) := by omega
      have hadd : sumS2 m = sumS2 p + (m - p) + sumS2 (m - p) := by
        conv_lhs => rw [hdecomp]
        exact sumS2_add_pow_two b (m - p) (by omega)
      have hpow : sumS2 p = b * (p / 2) := by
        have h2 := sumS2_pow_two b
        change 2 * sumS2 p = b * p at h2
        by_cases hb : b = 0
        · rw [hb]; simp [p, hb, sumS2, s2_zero]
        · have hev : 2 * (p / 2) = p := Nat.mul_div_cancel' (dvd_pow_self 2 hb)
          have hmul : 2 * (b * (p / 2)) = b * (2 * (p / 2)) := by ring
          rw [hev] at hmul
          omega
      omega

private lemma interval_step {n A B Dmax L : ℕ} (hn : 1 ≤ n)
    (hA : A ≤ c n) (hB : c n ≤ B) (hB16 : B < 2 ^ 16)
    (hDmax : candCount71Aux B 0 ≤ Dmax)
    (hL : log2Fuel 16 B + 1 ≤ L)
    (hDleA : Dmax < A)
    (hineq : B + Dmax * L ≤ sumS2FastFuel 16 (A - Dmax)) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  apply master_simple_ineq hn
  set M := c n
  set D := (Icc 1 M).filter (fun m => m = 1 ∨ m.Prime)
  have hD_le : D.card ≤ Dmax := by
    have hsub : D ⊆ (Icc 1 B).filter (fun m => m = 1 ∨ m.Prime) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hB)
    exact le_trans (Finset.card_le_card hsub) (le_trans (D_card_le_candCount71 B) hDmax)
  have hM_eq : n + D.card = M := (partition_Icc_c hn).2.2
  have hn_ge : A - Dmax ≤ n := by omega
  rw [log2Fuel_eq 16 B hB16] at hL
  have hlog_le : Nat.log 2 M + 1 ≤ L := by
    have := Nat.log_mono_right hB (b := 2)
    omega
  have hAD16 : A - Dmax < 2 ^ 16 := by omega
  rw [sumS2FastFuel_eq 16 (A - Dmax) hAD16 le_rfl] at hineq
  have hsum_mono : sumS2 (A - Dmax) ≤ sumS2 n := sumS2_mono hn_ge
  have hmul : D.card * (Nat.log 2 M + 1) ≤ Dmax * L := Nat.mul_le_mul hD_le hlog_le
  omega

private def countCandRange : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, lo, hi => if lo ≤ a && a ≤ hi && isCand71 a then 1 else 0
  | d + 1, a, lo, hi =>
    if hi < a || a + 2 ^ (d + 1) ≤ lo then 0
    else countCandRange d a lo hi + countCandRange d (a + 2 ^ d) lo hi

private lemma countCandRange_eq (d a lo hi : ℕ) :
    countCandRange d a lo hi =
      ((Ico a (a + 2 ^ d)).filter (fun x => lo ≤ x ∧ x ≤ hi ∧ isCand71 x = true)).card := by
  induction d generalizing a with
  | zero =>
    unfold countCandRange
    have hico : Ico a (a + 2 ^ 0) = {a} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hico]
    by_cases h : lo ≤ a ∧ a ≤ hi ∧ isCand71 a = true
    · have hcond : (lo ≤ a && a ≤ hi && isCand71 a) = true := by
        simp [h.1, h.2.1, h.2.2]
      have hfilt : ({a} : Finset ℕ).filter (fun x => lo ≤ x ∧ x ≤ hi ∧ isCand71 x = true) = {a} := by
        simp [Finset.filter_singleton, h]
      rw [hcond, hfilt]
      simp
    · have hcond : (lo ≤ a && a ≤ hi && isCand71 a) = false := by
        cases hc : (lo ≤ a && a ≤ hi && isCand71 a)
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact absurd ⟨hc.1.1, hc.1.2, hc.2⟩ h
      have hfilt : ({a} : Finset ℕ).filter (fun x => lo ≤ x ∧ x ≤ hi ∧ isCand71 x = true) = ∅ := by
        simp [Finset.filter_singleton, h]
      rw [hcond, hfilt]
      simp
  | succ d ih =>
    unfold countCandRange
    by_cases hskip : hi < a ∨ a + 2 ^ (d + 1) ≤ lo
    · have hcond : (hi < a || a + 2 ^ (d + 1) ≤ lo) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hskip
      rw [hcond]; simp only [↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      simp only [Finset.mem_Ico] at hx
      omega
    · have hcond : (hi < a || a + 2 ^ (d + 1) ≤ lo) = false := by
        cases hc : (hi < a || a + 2 ^ (d + 1) ≤ lo)
        · rfl
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
          exact absurd hc hskip
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih a, ih (a + 2 ^ d)]
      have hsplit : Ico a (a + 2 ^ (d + 1)) =
          Ico a (a + 2 ^ d) ∪ Ico (a + 2 ^ d) (a + 2 ^ d + 2 ^ d) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; rw [pow_succ]; omega
      have hdisj : Disjoint (Ico a (a + 2 ^ d)) (Ico (a + 2 ^ d) (a + 2 ^ d + 2 ^ d)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
      rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

private lemma candCount_step {a b c d : ℕ} (hab : a ≤ b) (hb : b < 2 ^ 13)
    (hprev : candCount71Aux a 0 = c)
    (hdiff : countCandRange 13 0 (a + 1) b = d) :
    candCount71Aux b 0 = c + d := by
  rw [← hprev, ← hdiff, candCount71Aux_eq, candCount71Aux_eq, zero_add, zero_add, countCandRange_eq]
  have hset : (Ico 0 (0 + 2 ^ 13)).filter (fun x => a + 1 ≤ x ∧ x ≤ b ∧ isCand71 x = true) =
      (Icc (a + 1) b).filter (fun x => isCand71 x = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hlo, hhi, hc⟩; exact ⟨⟨hlo, hhi⟩, hc⟩
    · rintro ⟨⟨hlo, hhi⟩, hc⟩; exact ⟨⟨by omega, by omega⟩, hlo, hhi, hc⟩
  rw [hset]
  have hunion : Icc 1 b = Icc 1 a ∪ Icc (a + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Icc 1 a) (Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]

private lemma cnt_01 : countCandRange 13 0 1 290 = 62 := by decide
private lemma cnt_02 : countCandRange 13 0 291 297 = 1 := by decide
private lemma cnt_03 : countCandRange 13 0 298 310 = 1 := by decide
private lemma cnt_04 : countCandRange 13 0 311 330 = 3 := by decide
private lemma cnt_05 : countCandRange 13 0 331 366 = 6 := by decide
private lemma cnt_06 : countCandRange 13 0 367 408 = 7 := by decide
private lemma cnt_07 : countCandRange 13 0 409 462 = 10 := by decide
private lemma cnt_08 : countCandRange 13 0 463 511 = 8 := by decide
private lemma cnt_09 : countCandRange 13 0 512 592 = 10 := by decide
private lemma cnt_10 : countCandRange 13 0 593 718 = 20 := by decide
private lemma cnt_11 : countCandRange 13 0 719 917 = 29 := by decide
private lemma cnt_12 : countCandRange 13 0 918 1170 = 36 := by decide
private lemma cnt_13a : countCandRange 13 0 1171 1570 = 55 := by decide
private lemma cnt_13b : countCandRange 13 0 1571 1606 = 5 := by decide
private lemma cnt_14a : countCandRange 13 0 1607 2006 = 52 := by decide
private lemma cnt_14b : countCandRange 13 0 2007 2268 = 32 := by decide
private lemma cnt_15a : countCandRange 13 0 2269 2668 = 50 := by decide
private lemma cnt_15b : countCandRange 13 0 2669 3068 = 53 := by decide
private lemma cnt_15c : countCandRange 13 0 3069 3468 = 47 := by decide
private lemma cnt_15d : countCandRange 13 0 3469 3498 = 2 := by decide
private lemma cnt_16a : countCandRange 13 0 3499 3898 = 51 := by decide
private lemma cnt_16b : countCandRange 13 0 3899 4298 = 51 := by decide
private lemma cnt_16c : countCandRange 13 0 4299 4698 = 44 := by decide
private lemma cnt_16d : countCandRange 13 0 4699 5098 = 46 := by decide
private lemma cnt_16e : countCandRange 13 0 5099 5498 = 46 := by decide
private lemma cnt_16f : countCandRange 13 0 5499 5590 = 12 := by decide
private lemma cnt_17a : countCandRange 13 0 5591 5990 = 47 := by decide
private lemma cnt_17b : countCandRange 13 0 5991 6390 = 52 := by decide
private lemma cnt_17c : countCandRange 13 0 6391 6790 = 42 := by decide
private lemma cnt_17d : countCandRange 13 0 6791 7190 = 48 := by decide
private lemma cnt_17e : countCandRange 13 0 7191 7590 = 49 := by decide
private lemma cnt_17f : countCandRange 13 0 7591 7990 = 47 := by decide
private lemma cnt_17g : countCandRange 13 0 7991 8191 = 24 := by decide

private lemma solve_medium {n : ℕ} (hn : 1 ≤ n) (hlo : 286 ≤ c n) (hhi : c n ≤ 8191) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  have hc0 : candCount71Aux 0 0 = 0 := rfl
  have hc1 : candCount71Aux 290 0 = 62 := candCount_step (by omega) (by omega) hc0 cnt_01
  have hc2 : candCount71Aux 297 0 = 63 := candCount_step (by omega) (by omega) hc1 cnt_02
  have hc3 : candCount71Aux 310 0 = 64 := candCount_step (by omega) (by omega) hc2 cnt_03
  have hc4 : candCount71Aux 330 0 = 67 := candCount_step (by omega) (by omega) hc3 cnt_04
  have hc5 : candCount71Aux 366 0 = 73 := candCount_step (by omega) (by omega) hc4 cnt_05
  have hc6 : candCount71Aux 408 0 = 80 := candCount_step (by omega) (by omega) hc5 cnt_06
  have hc7 : candCount71Aux 462 0 = 90 := candCount_step (by omega) (by omega) hc6 cnt_07
  have hc8 : candCount71Aux 511 0 = 98 := candCount_step (by omega) (by omega) hc7 cnt_08
  have hc9 : candCount71Aux 592 0 = 108 := candCount_step (by omega) (by omega) hc8 cnt_09
  have hc10 : candCount71Aux 718 0 = 128 := candCount_step (by omega) (by omega) hc9 cnt_10
  have hc11 : candCount71Aux 917 0 = 157 := candCount_step (by omega) (by omega) hc10 cnt_11
  have hc12 : candCount71Aux 1170 0 = 193 := candCount_step (by omega) (by omega) hc11 cnt_12
  have hc13a : candCount71Aux 1570 0 = 248 := candCount_step (by omega) (by omega) hc12 cnt_13a
  have hc13 : candCount71Aux 1606 0 = 253 := candCount_step (by omega) (by omega) hc13a cnt_13b
  have hc14a : candCount71Aux 2006 0 = 305 := candCount_step (by omega) (by omega) hc13 cnt_14a
  have hc14 : candCount71Aux 2268 0 = 337 := candCount_step (by omega) (by omega) hc14a cnt_14b
  have hc15a : candCount71Aux 2668 0 = 387 := candCount_step (by omega) (by omega) hc14 cnt_15a
  have hc15b : candCount71Aux 3068 0 = 440 := candCount_step (by omega) (by omega) hc15a cnt_15b
  have hc15c : candCount71Aux 3468 0 = 487 := candCount_step (by omega) (by omega) hc15b cnt_15c
  have hc15 : candCount71Aux 3498 0 = 489 := candCount_step (by omega) (by omega) hc15c cnt_15d
  have hc16a : candCount71Aux 3898 0 = 540 := candCount_step (by omega) (by omega) hc15 cnt_16a
  have hc16b : candCount71Aux 4298 0 = 591 := candCount_step (by omega) (by omega) hc16a cnt_16b
  have hc16c : candCount71Aux 4698 0 = 635 := candCount_step (by omega) (by omega) hc16b cnt_16c
  have hc16d : candCount71Aux 5098 0 = 681 := candCount_step (by omega) (by omega) hc16c cnt_16d
  have hc16e : candCount71Aux 5498 0 = 727 := candCount_step (by omega) (by omega) hc16d cnt_16e
  have hc16 : candCount71Aux 5590 0 = 739 := candCount_step (by omega) (by omega) hc16e cnt_16f
  have hc17a : candCount71Aux 5990 0 = 786 := candCount_step (by omega) (by omega) hc16 cnt_17a
  have hc17b : candCount71Aux 6390 0 = 838 := candCount_step (by omega) (by omega) hc17a cnt_17b
  have hc17c : candCount71Aux 6790 0 = 880 := candCount_step (by omega) (by omega) hc17b cnt_17c
  have hc17d : candCount71Aux 7190 0 = 928 := candCount_step (by omega) (by omega) hc17c cnt_17d
  have hc17e : candCount71Aux 7590 0 = 977 := candCount_step (by omega) (by omega) hc17d cnt_17e
  have hc17f : candCount71Aux 7990 0 = 1024 := candCount_step (by omega) (by omega) hc17e cnt_17f
  have hc17 : candCount71Aux 8191 0 = 1048 := candCount_step (by omega) (by omega) hc17f cnt_17g
  by_cases h1 : c n ≤ 290
  · exact interval_step (A := 286) (L := 9) hn hlo h1 (by decide) (le_of_eq hc1) (by decide) (by decide) (by decide)
  by_cases h2 : c n ≤ 297
  · exact interval_step (A := 291) (L := 9) hn (by omega) h2 (by decide) (le_of_eq hc2) (by decide) (by decide) (by decide)
  by_cases h3 : c n ≤ 310
  · exact interval_step (A := 298) (L := 9) hn (by omega) h3 (by decide) (le_of_eq hc3) (by decide) (by decide) (by decide)
  by_cases h4 : c n ≤ 330
  · exact interval_step (A := 311) (L := 9) hn (by omega) h4 (by decide) (le_of_eq hc4) (by decide) (by decide) (by decide)
  by_cases h5 : c n ≤ 366
  · exact interval_step (A := 331) (L := 9) hn (by omega) h5 (by decide) (le_of_eq hc5) (by decide) (by decide) (by decide)
  by_cases h6 : c n ≤ 408
  · exact interval_step (A := 367) (L := 9) hn (by omega) h6 (by decide) (le_of_eq hc6) (by decide) (by decide) (by decide)
  by_cases h7 : c n ≤ 462
  · exact interval_step (A := 409) (L := 9) hn (by omega) h7 (by decide) (le_of_eq hc7) (by decide) (by decide) (by decide)
  by_cases h8 : c n ≤ 511
  · exact interval_step (A := 463) (L := 9) hn (by omega) h8 (by decide) (le_of_eq hc8) (by decide) (by decide) (by decide)
  by_cases h9 : c n ≤ 592
  · exact interval_step (A := 512) (L := 10) hn (by omega) h9 (by decide) (le_of_eq hc9) (by decide) (by decide) (by decide)
  by_cases h10 : c n ≤ 718
  · exact interval_step (A := 593) (L := 10) hn (by omega) h10 (by decide) (le_of_eq hc10) (by decide) (by decide) (by decide)
  by_cases h11 : c n ≤ 917
  · exact interval_step (A := 719) (L := 10) hn (by omega) h11 (by decide) (le_of_eq hc11) (by decide) (by decide) (by decide)
  by_cases h12 : c n ≤ 1170
  · exact interval_step (A := 918) (L := 11) hn (by omega) h12 (by decide) (le_of_eq hc12) (by decide) (by decide) (by decide)
  by_cases h13 : c n ≤ 1606
  · exact interval_step (A := 1171) (L := 11) hn (by omega) h13 (by decide) (le_of_eq hc13) (by decide) (by decide) (by decide)
  by_cases h14 : c n ≤ 2268
  · exact interval_step (A := 1607) (L := 12) hn (by omega) h14 (by decide) (le_of_eq hc14) (by decide) (by decide) (by decide)
  by_cases h15 : c n ≤ 3498
  · exact interval_step (A := 2269) (L := 12) hn (by omega) h15 (by decide) (le_of_eq hc15) (by decide) (by decide) (by decide)
  by_cases h16 : c n ≤ 5590
  · exact interval_step (A := 3499) (L := 13) hn (by omega) h16 (by decide) (le_of_eq hc16) (by decide) (by decide) (by decide)
  exact interval_step (A := 5591) (L := 13) hn (by omega) hhi (by decide) (le_of_eq hc17) (by decide) (by decide) (by decide)

-- =========================================================================
-- Part 4B: Small range 22 <= M <= 285 via exact 6-prime trial division
-- =========================================================================

private def isPrime285 (x : ℕ) : Bool :=
  if x < 2 then false
  else if x == 2 || x == 3 || x == 5 || x == 7 || x == 11 || x == 13 then true
  else x % 2 != 0 && x % 3 != 0 && x % 5 != 0 && x % 7 != 0 && x % 11 != 0 && x % 13 != 0

private lemma prime_le_16_cases {q : ℕ} (hq : q.Prime) (hle : q ≤ 16) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  have h2 : 2 ≤ q := hq.two_le
  have hcases : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨
      q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact absurd hq (by decide)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd hq (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact absurd hq (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)

private lemma isPrime285_iff {x : ℕ} (hx : x ≤ 285) : isPrime285 x = true ↔ x.Prime := by
  constructor
  · intro h
    unfold isPrime285 at h
    by_cases hlt2 : x < 2
    · simp [hlt2] at h
    by_cases hsm : x == 2 || x == 3 || x == 5 || x == 7 || x == 11 || x == 13
    · simp only [Bool.or_eq_true, beq_iff_eq] at hsm
      rcases hsm with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) <;> decide
    · simp only [hlt2, ↓reduceIte, hsm, Bool.false_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩ := h
      by_contra hnp
      have hmf_prime : x.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_sq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
      have hmf_le : x.minFac ≤ 16 := by nlinarith
      have hmf_dvd : x.minFac ∣ x := Nat.minFac_dvd x
      rcases prime_le_16_cases hmf_prime hmf_le with hq | hq | hq | hq | hq | hq <;> rw [hq] at hmf_dvd
      · exact h2 (Nat.mod_eq_zero_of_dvd hmf_dvd)
      · exact h3 (Nat.mod_eq_zero_of_dvd hmf_dvd)
      · exact h5 (Nat.mod_eq_zero_of_dvd hmf_dvd)
      · exact h7 (Nat.mod_eq_zero_of_dvd hmf_dvd)
      · exact h11 (Nat.mod_eq_zero_of_dvd hmf_dvd)
      · exact h13 (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    have hge2 : ¬ x < 2 := by have := hp.two_le; omega
    unfold isPrime285
    by_cases hsm : x == 2 || x == 3 || x == 5 || x == 7 || x == 11 || x == 13
    · simp [hge2, hsm]
    · simp only [hge2, ↓reduceIte, hsm, Bool.false_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsm
      have hnot : ∀ p : ℕ, p.Prime → x ≠ p → x % p ≠ 0 := fun p hp_p hne hmod => by
        rcases hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | heq
        · exact hp_p.ne_one h1
        · exact hne heq.symm
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals exact hnot _ (by decide) (by tauto)

private def isDel285 (x : ℕ) : Bool :=
  x == 1 || isPrime285 x

private def ieTripleTree : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, a, M =>
    if 1 ≤ a && a ≤ M && isDel285 a then (1, s2Fuel 10 a, s2Fuel 10 (a + M)) else (0, 0, 0)
  | d + 1, a, M =>
    if M < a then (0, 0, 0)
    else
      let r1 := ieTripleTree d a M
      let r2 := ieTripleTree d (a + 2 ^ d) M
      (r1.1 + r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)

private lemma ieTripleTree_eq (d a M : ℕ) :
    let T := (Ico a (a + 2 ^ d)).filter (fun p => 1 ≤ p ∧ p ≤ M ∧ isDel285 p = true)
    ieTripleTree d a M =
      (T.card, ∑ p ∈ T, s2Fuel 10 p, ∑ p ∈ T, s2Fuel 10 (p + M)) := by
  induction d generalizing a with
  | zero =>
    dsimp only
    unfold ieTripleTree
    have hico : Ico a (a + 2 ^ 0) = {a} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hico]
    by_cases h : 1 ≤ a ∧ a ≤ M ∧ isDel285 a = true
    · have hcond : (1 ≤ a && a ≤ M && isDel285 a) = true := by
        simp [h.1, h.2.1, h.2.2]
      have hfilt : ({a} : Finset ℕ).filter (fun p => 1 ≤ p ∧ p ≤ M ∧ isDel285 p = true) = {a} := by
        simp [Finset.filter_singleton, h]
      rw [hcond, hfilt]
      simp
    · have hcond : (1 ≤ a && a ≤ M && isDel285 a) = false := by
        cases hc : (1 ≤ a && a ≤ M && isDel285 a)
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact absurd ⟨hc.1.1, hc.1.2, hc.2⟩ h
      have hfilt : ({a} : Finset ℕ).filter (fun p => 1 ≤ p ∧ p ≤ M ∧ isDel285 p = true) = ∅ := by
        simp [Finset.filter_singleton, h]
      rw [hcond, hfilt]
      simp
  | succ d ih =>
    dsimp only
    unfold ieTripleTree
    by_cases hskip : M < a
    · simp only [hskip, ↓reduceIte]
      have hempty : (Ico a (a + 2 ^ (d + 1))).filter (fun p => 1 ≤ p ∧ p ≤ M ∧ isDel285 p = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx; simp only [Finset.mem_Ico] at hx; omega
      rw [hempty]; simp
    · simp only [hskip, ↓reduceIte]
      have h1 := ih a
      have h2 := ih (a + 2 ^ d)
      dsimp only at h1 h2
      rw [h1, h2]
      have hsplit : Ico a (a + 2 ^ (d + 1)) =
          Ico a (a + 2 ^ d) ∪ Ico (a + 2 ^ d) (a + 2 ^ d + 2 ^ d) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; rw [pow_succ]; omega
      have hdisj : Disjoint (Ico a (a + 2 ^ d)) (Ico (a + 2 ^ d) (a + 2 ^ d + 2 ^ d)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
      have hfd : Disjoint
          ((Ico a (a + 2 ^ d)).filter (fun p => 1 ≤ p ∧ p ≤ M ∧ isDel285 p = true))
          ((Ico (a + 2 ^ d) (a + 2 ^ d + 2 ^ d)).filter (fun p => 1 ≤ p ∧ p ≤ M ∧ isDel285 p = true)) :=
        Finset.disjoint_filter_filter hdisj
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hfd,
          Finset.sum_union hfd, Finset.sum_union hfd]

private def allTree : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, a, f => f a
  | d + 1, a, f => allTree d a f && allTree d (a + 2 ^ d) f

private lemma allTree_sound (d a : ℕ) (f : ℕ → Bool) :
    allTree d a f = true → ∀ x, a ≤ x → x < a + 2 ^ d → f x = true := by
  induction d generalizing a with
  | zero =>
    intro h x hlo hhi
    have : x = a := by omega
    subst this; exact h
  | succ d ih =>
    intro h x hlo hhi
    unfold allTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : x < a + 2 ^ d
    · exact ih a h.1 x hlo hmid
    · exact ih (a + 2 ^ d) h.2 x (by omega) (by rw [pow_succ] at hhi; omega)

private def checkIE285 (M : ℕ) : Bool :=
  let t := ieTripleTree 9 0 M
  let d := t.1
  let n := M - d
  M + d + t.2.1 <= sumS2FastFuel 16 n + t.2.2 + s2Fuel 10 M + 2

private def iePred (M : ℕ) : Bool :=
  if 22 ≤ M && M ≤ 285 && !isDel285 M then checkIE285 M else true

private lemma ie_blk_01 : allTree 4 16 iePred = true := by decide
private lemma ie_blk_02 : allTree 4 32 iePred = true := by decide
private lemma ie_blk_03 : allTree 4 48 iePred = true := by decide
private lemma ie_blk_04 : allTree 4 64 iePred = true := by decide
private lemma ie_blk_05 : allTree 4 80 iePred = true := by decide
private lemma ie_blk_06 : allTree 4 96 iePred = true := by decide
private lemma ie_blk_07 : allTree 4 112 iePred = true := by decide
private lemma ie_blk_08 : allTree 4 128 iePred = true := by decide
private lemma ie_blk_09 : allTree 4 144 iePred = true := by decide
private lemma ie_blk_10 : allTree 4 160 iePred = true := by decide
private lemma ie_blk_11 : allTree 4 176 iePred = true := by decide
private lemma ie_blk_12 : allTree 4 192 iePred = true := by decide
private lemma ie_blk_13 : allTree 4 208 iePred = true := by decide
private lemma ie_blk_14 : allTree 4 224 iePred = true := by decide
private lemma ie_blk_15 : allTree 4 240 iePred = true := by decide
private lemma ie_blk_16 : allTree 4 256 iePred = true := by decide
private lemma ie_blk_17 : allTree 4 272 iePred = true := by decide

private lemma iePred_all {M : ℕ} (hlo : 22 ≤ M) (hhi : M ≤ 285) : iePred M = true := by
  by_cases h1 : M < 32
  · exact allTree_sound 4 16 iePred ie_blk_01 M (by omega) (by omega)
  by_cases h2 : M < 48
  · exact allTree_sound 4 32 iePred ie_blk_02 M (by omega) (by omega)
  by_cases h3 : M < 64
  · exact allTree_sound 4 48 iePred ie_blk_03 M (by omega) (by omega)
  by_cases h4 : M < 80
  · exact allTree_sound 4 64 iePred ie_blk_04 M (by omega) (by omega)
  by_cases h5 : M < 96
  · exact allTree_sound 4 80 iePred ie_blk_05 M (by omega) (by omega)
  by_cases h6 : M < 112
  · exact allTree_sound 4 96 iePred ie_blk_06 M (by omega) (by omega)
  by_cases h7 : M < 128
  · exact allTree_sound 4 112 iePred ie_blk_07 M (by omega) (by omega)
  by_cases h8 : M < 144
  · exact allTree_sound 4 128 iePred ie_blk_08 M (by omega) (by omega)
  by_cases h9 : M < 160
  · exact allTree_sound 4 144 iePred ie_blk_09 M (by omega) (by omega)
  by_cases h10 : M < 176
  · exact allTree_sound 4 160 iePred ie_blk_10 M (by omega) (by omega)
  by_cases h11 : M < 192
  · exact allTree_sound 4 176 iePred ie_blk_11 M (by omega) (by omega)
  by_cases h12 : M < 208
  · exact allTree_sound 4 192 iePred ie_blk_12 M (by omega) (by omega)
  by_cases h13 : M < 224
  · exact allTree_sound 4 208 iePred ie_blk_13 M (by omega) (by omega)
  by_cases h14 : M < 240
  · exact allTree_sound 4 224 iePred ie_blk_14 M (by omega) (by omega)
  by_cases h15 : M < 256
  · exact allTree_sound 4 240 iePred ie_blk_15 M (by omega) (by omega)
  by_cases h16 : M < 272
  · exact allTree_sound 4 256 iePred ie_blk_16 M (by omega) (by omega)
  exact allTree_sound 4 272 iePred ie_blk_17 M (by omega) (by omega)

private lemma solve_small_ie {n : ℕ} (hn : 1 ≤ n) (hlo : 22 ≤ c n) (hhi : c n ≤ 285) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  apply master_ie_ineq hn
  set M := c n
  set D := (Icc 1 M).filter (fun m => m = 1 ∨ m.Prime)
  have hcheck_all : iePred M = true := iePred_all hlo hhi
  unfold iePred at hcheck_all
  have hnot_del : isDel285 M = false := by
    have hcomp := @c_mem_composite n
    unfold isDel285
    have hne1 : (M == 1) = false := beq_false_of_ne (by omega)
    have hnp : isPrime285 M = false := by
      cases hp : isPrime285 M with
      | false => rfl
      | true => exact absurd ((isPrime285_iff hhi).mp hp) hcomp.2
    simp [hne1, hnp]
  have hcondM : (22 ≤ M && M ≤ 285 && !isDel285 M) = true := by
    simp [hlo, hhi, hnot_del]
  simp only [hcondM, ↓reduceIte, checkIE285, decide_eq_true_eq] at hcheck_all
  have hT_eq : (Ico 0 (0 + 2 ^ 9)).filter (fun p => 1 ≤ p ∧ p ≤ M ∧ isDel285 p = true) = D := by
    ext x
    simp only [D, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, isDel285,
      Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨_, h1, hle, h1p | hp⟩
      · exact ⟨⟨h1, hle⟩, Or.inl h1p⟩
      · exact ⟨⟨h1, hle⟩, Or.inr ((isPrime285_iff (by omega)).mp hp)⟩
    · rintro ⟨⟨h1, hle⟩, rfl | hp⟩
      · exact ⟨⟨by omega, by omega⟩, h1, hle, Or.inl rfl⟩
      · exact ⟨⟨by omega, by omega⟩, h1, hle, Or.inr ((isPrime285_iff (by omega)).mpr hp)⟩
  have htriple := ieTripleTree_eq 9 0 M
  dsimp only at htriple
  rw [hT_eq] at htriple
  rw [htriple] at hcheck_all
  dsimp only at hcheck_all
  have hsum1 : (∑ p ∈ D, s2Fuel 10 p) = ∑ p ∈ D, s2 p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpM : p ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact s2Fuel_eq_digits_sum 10 p (by omega)
  have hsum2 : (∑ p ∈ D, s2Fuel 10 (p + M)) = ∑ p ∈ D, s2 (p + M) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpM : p ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact s2Fuel_eq_digits_sum 10 (p + M) (by omega)
  have hs2M : s2Fuel 10 M = s2 M := s2Fuel_eq_digits_sum 10 M (by omega)
  have hM_eq : n + D.card = M := (partition_Icc_c hn).2.2
  rw [hsum1, hsum2, hs2M, show M - D.card = n by omega,
      sumS2FastFuel_eq 16 n (by omega) le_rfl] at hcheck_all
  exact hcheck_all

-- =========================================================================
-- Part 4C: Tiny base cases c n <= 21 (n <= 12) via structural v2Fuel
-- =========================================================================

private def v2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x == 0 || x % 2 != 0 then 0 else 1 + v2Fuel fuel (x / 2)

private lemma v2Fuel_eq_factorization :
    ∀ (fuel x : ℕ), x < 2 ^ fuel → v2Fuel fuel x = x.factorization 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this; simp [v2Fuel]
  | succ fuel ih =>
    intro x hx
    unfold v2Fuel
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hodd : x % 2 ≠ 0
      · have hcond : (x == 0 || x % 2 != 0) = true := by
          simp [show x % 2 = 1 by omega]
        rw [hcond]
        simp only [↓reduceIte]
        exact (Nat.factorization_eq_zero_of_not_dvd (by omega)).symm
      · push Not at hodd
        have hcond : (x == 0 || x % 2 != 0) = false := by
          simp [beq_false_of_ne hx0, hodd]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hdiv : x / 2 < 2 ^ fuel := by rw [pow_succ, mul_comm] at hx; omega
        rw [ih (x / 2) hdiv]
        have hx2 : x = 2 * (x / 2) := by omega
        conv_rhs => rw [hx2]
        rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two]

private def pairV2List : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.map (fun y => v2Fuel 10 (x + y))).sum + pairV2List xs

private lemma pairV2List_eq_pairV2 :
    ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ x ∈ l, x < 500) → pairV2List l = pairV2 l.toFinset := by
  intro l hpw hlt500
  induction l with
  | nil => simp [pairV2List, pairV2]
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hnodup_xs : xs.Nodup := htail.imp (fun h => ne_of_lt h)
    have hx_not : x ∉ xs.toFinset := by
      simp only [List.mem_toFinset]
      intro hm; exact lt_irrefl x (hhead x hm)
    have hcons : (x :: xs).toFinset = insert x xs.toFinset := List.toFinset_cons
    have hx500 : x < 500 := hlt500 x (by simp)
    have hxs500 : ∀ y ∈ xs, y < 500 := fun y hy => hlt500 y (by simp [hy])
    rw [pairV2List, ih htail hxs500, hcons]
    unfold pairV2
    rw [Finset.sum_insert hx_not]
    have hfilt_x : (insert x xs.toFinset).filter (· < x) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset, Finset.notMem_empty,
        iff_false, not_and, not_lt]
      rintro (rfl | hy)
      · exact le_rfl
      · exact le_of_lt (hhead y hy)
    rw [hfilt_x, Finset.sum_empty, zero_add]
    have hfilt_y : ∀ y ∈ xs.toFinset,
        (insert x xs.toFinset).filter (· < y) = insert x (xs.toFinset.filter (· < y)) := by
      intro y hy
      have hxy : x < y := hhead y (List.mem_toFinset.mp hy)
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz, hzy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, hzy⟩
      · rintro (rfl | ⟨hz, hzy⟩)
        · exact ⟨Or.inl rfl, hxy⟩
        · exact ⟨Or.inr hz, hzy⟩
    have hstep :
        (∑ y ∈ xs.toFinset, ∑ z ∈ (insert x xs.toFinset).filter (· < y), (z + y).factorization 2) =
          (∑ y ∈ xs.toFinset, (x + y).factorization 2) +
            ∑ y ∈ xs.toFinset, ∑ z ∈ xs.toFinset.filter (· < y), (z + y).factorization 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hfilt_y y hy, Finset.sum_insert (fun hm => hx_not (Finset.mem_filter.mp hm).1)]
    rw [hstep]
    have hmap : (xs.map (fun y => v2Fuel 10 (x + y))).sum = ∑ y ∈ xs.toFinset, (x + y).factorization 2 := by
      rw [← List.sum_toFinset _ hnodup_xs]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy500 := hxs500 y (List.mem_toFinset.mp hy)
      exact v2Fuel_eq_factorization 10 (x + y) (by omega)
    rw [hmap]

private def compList21 (M : ℕ) : List ℕ :=
  (List.range M).map (· + 1) |>.filter (fun m => decide (1 < m) && !isPrime285 m)

private lemma compList21_sorted (M : ℕ) : (compList21 M).Pairwise (· < ·) := by
  unfold compList21
  have h1 : ((List.range M).map (· + 1)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => by omega)
  exact h1.filter _

private lemma compList21_toFinset {M : ℕ} (hM : M ≤ 285) :
    (compList21 M).toFinset = (Icc 1 M).filter (fun m => 1 < m ∧ ¬m.Prime) := by
  ext x
  simp only [List.mem_toFinset, compList21, List.mem_filter, List.mem_map, List.mem_range,
    Finset.mem_filter, Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, h1, hnp⟩
    refine ⟨⟨by omega, by omega⟩, h1, ?_⟩
    intro hp
    have := (isPrime285_iff (by omega)).mpr hp
    simp [this] at hnp
  · rintro ⟨⟨h1, hle⟩, hx1, hnp⟩
    refine ⟨⟨x - 1, by omega, by omega⟩, hx1, ?_⟩
    cases hp : isPrime285 x with
    | false => rfl
    | true => exact absurd ((isPrime285_iff (by omega)).mp hp) hnp

private def checkTiny21 : Bool :=
  ((List.range 22).filter (fun M => decide (4 ≤ M) && !isPrime285 M)).all fun M =>
    let S := compList21 M
    let n := S.length
    n * (n - 1) / 2 - sumS2FastFuel 16 n <= pairV2List S

private lemma checkTiny21_true : checkTiny21 = true := by
  decide

private lemma solve_tiny {n : ℕ} (hn : 1 ≤ n) (hhi : c n ≤ 21) :
    (sf (n - 1)).factorization 2 ≤ (v n).factorization 2 := by
  set M := c n
  have hM4 : 4 ≤ M := c_four_le n
  have hM285 : M ≤ 285 := by omega
  have hmem : M ∈ (List.range 22).filter (fun m => decide (4 ≤ m) && !isPrime285 m) := by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨by omega, hM4, ?_⟩
    cases hp : isPrime285 M with
    | false => rfl
    | true => exact absurd ((isPrime285_iff hM285).mp hp) (@c_mem_composite n).2
  have hchk := List.all_eq_true.mp checkTiny21_true M hmem
  simp only [decide_eq_true_eq] at hchk
  have htoF : (compList21 M).toFinset = (Icc 1 n).image c := by
    rw [compList21_toFinset hM285, ← c_image_eq_filter hn]
  have hnodup : (compList21 M).Nodup := (compList21_sorted M).imp (fun h => ne_of_lt h)
  have hlen : (compList21 M).length = n := by
    rw [← List.toFinset_card_of_nodup hnodup, htoF, Finset.card_image_of_injOn (c_injOn n)]
    simp
  have hlt500 : ∀ x ∈ compList21 M, x < 500 := by
    intro x hx
    have := List.mem_toFinset.mpr hx
    rw [compList21_toFinset hM285] at this
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp this).1).2
    omega
  have hpv : pairV2List (compList21 M) = (v n).factorization 2 := by
    rw [pairV2List_eq_pairV2 _ (compList21_sorted M) hlt500, htoF, ← v_v2_eq_pairV2]
  have hsf := sf_v2_add_sumS2 hn
  have hn16 : n < 2 ^ 16 := by
    have := (partition_Icc_c hn).2.2
    omega
  rw [hlen, hpv, sumS2FastFuel_eq 16 n hn16 le_rfl] at hchk
  omega

end OMA_A203533_H1

private theorem _oma_reuse_source : OMA.R_oeis_a203533_R2.H1 := by
  intro n hn
  by_cases h1 : c n ≤ 21
  · exact OMA_A203533_H1.solve_tiny hn h1
  · by_cases h2 : c n ≤ 285
    · exact OMA_A203533_H1.solve_small_ie hn (by omega) h2
    · by_cases h3 : c n ≤ 8191
      · exact OMA_A203533_H1.solve_medium hn (by omega) h3
      · exact OMA_A203533_H1.solve_large hn (by omega)

end _oma_reuse_37dc846006dfc599c1f8f961

theorem OMA.solution : OMA.R_oeis_a203533_R2.H1 := by
  exact _oma_reuse_37dc846006dfc599c1f8f961._oma_reuse_source
