import OMAReductions.R_oeis_a192628_R1

open scoped BigOperators

namespace OEISA192628H2

/-! ### Section 1: Congruence Obstruction for `2a^2 + b^2` -/

private def chi (n : ℕ) : ℝ :=
  if n % 8 = 1 ∨ n % 8 = 3 then 1
  else if n % 8 = 5 ∨ n % 8 = 7 then -1
  else 0

private lemma chi_one : chi 1 = 1 := by
  simp [chi]

private lemma chi_mul (m n : ℕ) : chi (m * n) = chi m * chi n := by
  unfold chi
  rw [Nat.mul_mod]
  have hm : m % 8 < 8 := Nat.mod_lt m (by decide)
  have hn : n % 8 < 8 := Nat.mod_lt n (by decide)
  generalize m % 8 = a at hm ⊢
  generalize n % 8 = b at hn ⊢
  interval_cases a <;> interval_cases b <;> norm_num

private lemma abs_chi_le_one (n : ℕ) : |chi n| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

private lemma not_isSquare_neg_two {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 5 ∨ p % 8 = 7) :
    ¬ IsSquare (-2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : (p : ℕ) ≠ 2 := by omega
  have hleg : legendreSym p (-2 : ℤ) = -1 := by
    have hmul : legendreSym p (-2 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (2 : ℤ) := by
      rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, legendreSym.mul]
    rw [hmul, legendreSym.at_neg_one hp2, legendreSym.at_two hp2,
      ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
    rcases hmod with h5 | h7
    · have h4 : p % 4 = 1 := by omega
      have h2 : p % 2 ≠ 0 := by omega
      simp [h5, h4, h2]
    · have h4 : p % 4 = 3 := by omega
      have h2 : p % 2 ≠ 0 := by omega
      simp [h7, h4, h2]
  intro hsq
  have h1 : legendreSym p (-2 : ℤ) = 1 := by
    rw [legendreSym.eq_one_iff]
    · simpa using hsq
    · intro h0
      have h2 : ((-2 : ℤ) : ZMod p) = 0 := h0
      have hdvd : (p : ℤ) ∣ (-2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-2) p).mp h2
      have hle : p ≤ 2 := by
        have hnat : p ∣ 2 := by
          have : (p : ℤ) ∣ (2 : ℤ) := by simpa using dvd_neg.mp hdvd
          exact_mod_cast this
        exact Nat.le_of_dvd (by decide) hnat
      omega
  omega

private lemma dvd_sq_of_two_sq_add_sq {p k a b : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 5 ∨ p % 8 = 7) (hk : k = 2 * a ^ 2 + b ^ 2) (hdvd : p ∣ k) :
    p ^ 2 ∣ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hdvd
  rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hz
  have ha0 : (a : ZMod p) = 0 := by
    by_contra ha
    have hsq : ((b : ZMod p) / (a : ZMod p)) ^ 2 = (-2 : ZMod p) := by
      have hb2 : (b : ZMod p) ^ 2 = (-2 : ZMod p) * (a : ZMod p) ^ 2 := by
        linear_combination hz
      rw [div_pow, hb2, mul_div_cancel_right₀ _ (pow_ne_zero 2 ha)]
    exact not_isSquare_neg_two hp hmod ⟨(b : ZMod p) / (a : ZMod p), by rw [← sq, hsq]⟩
  have hb0 : (b : ZMod p) = 0 := by
    rw [ha0] at hz
    have hb2 : (b : ZMod p) ^ 2 = 0 := by simpa using hz
    exact sq_eq_zero_iff.mp hb2
  have hpa : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha0
  have hpb : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp hb0
  rcases hpa with ⟨a', rfl⟩
  rcases hpb with ⟨b', rfl⟩
  rw [hk]
  refine ⟨2 * a' ^ 2 + b' ^ 2, ?_⟩
  ring

/-! ### Section 2: CRT Sieve Upper Bound for a Finite Set of Primes -/

private def good (P : Finset ℕ) (k : ℕ) : Prop :=
  ∀ p ∈ P, p ∣ k → p ^ 2 ∣ k

private instance (P : Finset ℕ) (k : ℕ) : Decidable (good P k) := by
  unfold good; infer_instance

private lemma card_good_prime_sq {p : ℕ} (hp : p.Prime) :
    ((Finset.range (p ^ 2)).filter (fun r => p ∣ r → p ^ 2 ∣ r)).card = p ^ 2 - p + 1 := by
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.range (p ^ 2))
    (p := fun r => p ∣ r → p ^ 2 ∣ r)
  rw [Finset.card_range] at htot
  have hbad : ((Finset.range (p ^ 2)).filter (fun r => ¬ (p ∣ r → p ^ 2 ∣ r))).card = p - 1 := by
    have h1 : (Finset.Icc 1 (p - 1)).card = p - 1 := by simp
    rw [← h1]
    symm
    refine Finset.card_bij (fun j _ => p * j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      have hp2 : 2 ≤ p := hp.two_le
      refine ⟨?_, ?_⟩
      · calc p * j ≤ p * (p - 1) := Nat.mul_le_mul_left p hj.2
          _ < p * p := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
          _ = p ^ 2 := (sq p).symm
      · push Not
        refine ⟨dvd_mul_right p j, ?_⟩
        intro hdvd
        have hle : p ^ 2 ≤ p * j := Nat.le_of_dvd (Nat.mul_pos hp.pos (by omega)) hdvd
        have : p * p ≤ p * j := by rwa [sq] at hle
        have : p ≤ j := Nat.le_of_mul_le_mul_left this hp.pos
        omega
    · intro j₁ _ j₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      push Not at hr
      obtain ⟨hrm, ⟨j, rfl⟩, hndvd⟩ := hr
      refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hj0
        have hj : j = 0 := by omega
        subst hj
        exact hndvd (dvd_zero _)
      · have hlt : p * j < p * p := by rwa [sq] at hrm
        have hjlt : j < p := Nat.lt_of_mul_lt_mul_left hlt
        omega
  have hp2 : 2 ≤ p := hp.two_le
  have hle : p ≤ p ^ 2 := by nlinarith
  omega

private lemma card_good_range_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((Finset.range (∏ p ∈ P, p ^ 2)).filter (good P)).card =
      ∏ p ∈ P, (p ^ 2 - p + 1) := by
  induction P using Finset.induction_on with
  | empty =>
    have h1 : (Finset.range (∏ p ∈ (∅ : Finset ℕ), p ^ 2)).filter (good ∅) = {0} := by
      ext x; simp [good]
    rw [h1]; simp
  | @insert p P hp_not_mem ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem]
    set M := ∏ q ∈ P, q ^ 2
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (hP' q hq).pos 2
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hcop : (p ^ 2).Coprime M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hp_not_mem (heq ▸ hq)
      exact ((Nat.coprime_primes hp (hP' q hq)).mpr hne).pow 2 2
    have hcard_mul :
        (((Finset.range (p ^ 2)).filter (fun r => p ∣ r → p ^ 2 ∣ r)) ×ˢ
          ((Finset.range M).filter (good P))).card =
          (p ^ 2 - p + 1) * ∏ q ∈ P, (q ^ 2 - q + 1) := by
      rw [Finset.card_product, card_good_prime_sq hp, ih hP']
    rw [← hcard_mul]
    refine Finset.card_bij (fun k _ => (k % p ^ 2, k % M)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt k hp2_pos, ?_⟩, ⟨Nat.mod_lt k hM_pos, ?_⟩⟩
      · intro hpk
        have hp_dvd_k : p ∣ k := (Nat.dvd_mod_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mp hpk
        have hp2_dvd_k : p ^ 2 ∣ k := hk.2 p (Finset.mem_insert_self p P) hp_dvd_k
        exact (Nat.dvd_mod_iff dvd_rfl).mpr hp2_dvd_k
      · intro q hq hqk
        have hq2_dvd_M : q ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun x => x ^ 2) hq
        have hq_dvd_M : q ∣ M := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2_dvd_M
        have hq_dvd_k : q ∣ k := (Nat.dvd_mod_iff hq_dvd_M).mp hqk
        have hq2_dvd_k : q ^ 2 ∣ k := hk.2 q (Finset.mem_insert_of_mem hq) hq_dvd_k
        exact (Nat.dvd_mod_iff hq2_dvd_M).mpr hq2_dvd_k
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have h1 : k₁ ≡ k₂ [MOD p ^ 2] := congrArg Prod.fst heq
      have h2 : k₁ ≡ k₂ [MOD M] := congrArg Prod.snd heq
      have h12 : k₁ ≡ k₂ [MOD p ^ 2 * M] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      change k₁ % (p ^ 2 * M) = k₂ % (p ^ 2 * M) at h12
      rwa [Nat.mod_eq_of_lt hk₁.1, Nat.mod_eq_of_lt hk₂.1] at h12
    · rintro ⟨r₁, r₂⟩ hr
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range] at hr
      let cr := Nat.chineseRemainder hcop r₁ r₂
      let k := cr.val % (p ^ 2 * M)
      have hk_lt : k < p ^ 2 * M := Nat.mod_lt _ (Nat.mul_pos hp2_pos hM_pos)
      have hk_mod1 : k % p ^ 2 = r₁ := by
        have h1 : k ≡ cr.val [MOD p ^ 2] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr (Nat.mod_modEq _ _) |>.1
        change k % p ^ 2 = cr.val % p ^ 2 at h1
        rw [h1, cr.property.1, Nat.mod_eq_of_lt hr.1.1]
      have hk_mod2 : k % M = r₂ := by
        have h2 : k ≡ cr.val [MOD M] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr (Nat.mod_modEq _ _) |>.2
        change k % M = cr.val % M at h2
        rw [h2, cr.property.2, Nat.mod_eq_of_lt hr.2.1]
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, ?_⟩, Prod.ext hk_mod1 hk_mod2⟩
      intro q hq hqk
      rcases Finset.mem_insert.mp hq with rfl | hqP
      · have hqr1 : q ∣ r₁ := by
          rw [← hk_mod1]
          exact (Nat.dvd_mod_iff (dvd_pow_self q (by decide : 2 ≠ 0))).mpr hqk
        have hq2r1 : q ^ 2 ∣ r₁ := hr.1.2 hqr1
        rw [← hk_mod1] at hq2r1
        exact (Nat.dvd_mod_iff dvd_rfl).mp hq2r1
      · have hq2_dvd_M : q ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun x => x ^ 2) hqP
        have hq_dvd_M : q ∣ M := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2_dvd_M
        have hqr2 : q ∣ r₂ := by
          rw [← hk_mod2]
          exact (Nat.dvd_mod_iff hq_dvd_M).mpr hqk
        have hq2r2 : q ^ 2 ∣ r₂ := hr.2.2 q hqP hqr2
        rw [← hk_mod2] at hq2r2
        exact (Nat.dvd_mod_iff hq2_dvd_M).mp hq2r2

private lemma card_good_range_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (((Finset.range N).filter (good P)).card : ℝ) ≤
      (N : ℝ) * (∏ p ∈ P, (((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2)) +
        ((∏ p ∈ P, p ^ 2 : ℕ) : ℝ) := by
  set M := ∏ p ∈ P, p ^ 2
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (hP p hp).pos 2
  set q := N / M + 1
  have hN_le : N ≤ q * M := by
    have hlt := Nat.lt_mul_div_succ N hM_pos
    change N ≤ (N / M + 1) * M
    rw [mul_comm]
    exact hlt.le
  have hsub : (Finset.range N).filter (good P) ⊆ (Finset.range (q * M)).filter (good P) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨lt_of_lt_of_le hk.1 hN_le, hk.2⟩
  have hperiod : ((Finset.range (q * M)).filter (good P)).card =
      q * ((Finset.range M).filter (good P)).card := by
    have hcard_prod : ((Finset.range q) ×ˢ ((Finset.range M).filter (good P))).card =
        q * ((Finset.range M).filter (good P)).card := by
      rw [Finset.card_product, Finset.card_range]
    rw [← hcard_prod]
    symm
    refine Finset.card_bij (fun x _ => x.1 * M + x.2) ?_ ?_ ?_
    · rintro ⟨j, r⟩ hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have h1 : (j + 1) * M ≤ q * M := Nat.mul_le_mul_right M (by omega)
        nlinarith
      · intro p hp hpdvd
        have hp2_M : p ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun x => x ^ 2) hp
        have hp_M : p ∣ M := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2_M
        have hpr : p ∣ r := (Nat.dvd_add_right (hp_M.trans (dvd_mul_left M j))).mp hpdvd
        exact dvd_add (hp2_M.trans (dvd_mul_left M j)) (hx.2.2 p hp hpr)
    · rintro ⟨j₁, r₁⟩ hx₁ ⟨j₂, r₂⟩ hx₂ heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
      dsimp only at heq
      have hr : r₁ = r₂ := by
        have h1 := congrArg (· % M) heq
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx₁.2.1,
          Nat.mod_eq_of_lt hx₂.2.1] at h1
        exact h1
      have hj : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hM_pos (by omega)
      exact Prod.ext hj hr
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨(k / M, k % M), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
        refine ⟨(Nat.div_lt_iff_lt_mul hM_pos).mpr hk.1, Nat.mod_lt k hM_pos, ?_⟩
        intro p hp hpr
        have hp2_M : p ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun x => x ^ 2) hp
        have hp_M : p ∣ M := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2_M
        have hpk : p ∣ k := (Nat.dvd_mod_iff hp_M).mp hpr
        exact (Nat.dvd_mod_iff hp2_M).mpr (hk.2 p hp hpk)
      · have := Nat.div_add_mod k M
        nlinarith
  have hcard_le : ((Finset.range N).filter (good P)).card ≤
      q * ∏ p ∈ P, (p ^ 2 - p + 1) := by
    calc ((Finset.range N).filter (good P)).card
        ≤ ((Finset.range (q * M)).filter (good P)).card := Finset.card_le_card hsub
      _ = q * ((Finset.range M).filter (good P)).card := hperiod
      _ = q * ∏ p ∈ P, (p ^ 2 - p + 1) := by rw [card_good_range_prod P hP]
  have hcard_R : (((Finset.range N).filter (good P)).card : ℝ) ≤
      (q : ℝ) * ∏ p ∈ P, ((p : ℝ) ^ 2 - (p : ℝ) + 1) := by
    have h1 : (((Finset.range N).filter (good P)).card : ℝ) ≤
        ((q * ∏ p ∈ P, (p ^ 2 - p + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_le
    rw [Nat.cast_mul, Nat.cast_prod] at h1
    refine h1.trans_eq ?_
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (hP p hp).two_le
    have hle : p ≤ p ^ 2 := by nlinarith
    rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
  have hprod_div : ∏ p ∈ P, (((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2) =
      (∏ p ∈ P, ((p : ℝ) ^ 2 - (p : ℝ) + 1)) / (M : ℝ) := by
    rw [Finset.prod_div_distrib]
    congr 1
    simp [M]
  have hprod_le_M : ∏ p ∈ P, ((p : ℝ) ^ 2 - (p : ℝ) + 1) ≤ (M : ℝ) := by
    have hM_eq : (M : ℝ) = ∏ p ∈ P, (p : ℝ) ^ 2 := by simp [M]
    rw [hM_eq]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      nlinarith
    · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      nlinarith
  have hq_le : (q : ℝ) ≤ (N : ℝ) / (M : ℝ) + 1 := by
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hlo : ((N / M : ℕ) : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N M
    have hdiv : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := (le_div_iff₀ hMR).mpr hlo
    have hq_eq : (q : ℝ) = ((N / M : ℕ) : ℝ) + 1 := by simp [q]
    linarith
  have hprod_nonneg : 0 ≤ ∏ p ∈ P, ((p : ℝ) ^ 2 - (p : ℝ) + 1) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    nlinarith
  calc (((Finset.range N).filter (good P)).card : ℝ)
      ≤ (q : ℝ) * ∏ p ∈ P, ((p : ℝ) ^ 2 - (p : ℝ) + 1) := hcard_R
    _ ≤ ((N : ℝ) / (M : ℝ) + 1) * ∏ p ∈ P, ((p : ℝ) ^ 2 - (p : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hq_le hprod_nonneg
    _ = (N : ℝ) * ((∏ p ∈ P, ((p : ℝ) ^ 2 - (p : ℝ) + 1)) / (M : ℝ)) +
          ∏ p ∈ P, ((p : ℝ) ^ 2 - (p : ℝ) + 1) := by ring
    _ ≤ (N : ℝ) * (∏ p ∈ P, (((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2)) + (M : ℝ) := by
        rw [hprod_div]; linarith

/-! ### Section 3: Finite Euler Product Divergence for Primes `p ≡ 5, 7 (mod 8)` -/

private noncomputable def smoothSet (Q : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun _ : Q => Finset.range (L + 1))).image
    (fun e => ∏ p : Q, (p : ℕ) ^ (e p))

private lemma factorization_prod_pow_eq (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (e : Q → ℕ) (q : Q) :
    (∏ p : Q, (p : ℕ) ^ (e p)).factorization (q : ℕ) = e q := by
  have hne : ∀ p : Q, (p : ℕ) ^ (e p) ≠ 0 := fun p => pow_ne_zero _ (hQ p.1 p.2).ne_zero
  rw [Nat.factorization_prod (fun p _ => hne p), Finsupp.finsetSum_apply]
  have hterm : ∀ p : Q, ((p : ℕ) ^ (e p)).factorization (q : ℕ) = if p = q then e q else 0 := by
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (hQ p.1 p.2).factorization, Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hval : (p : ℕ) ≠ (q : ℕ) := fun h => hpq (Subtype.ext h)
      simp [hpq, hval]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma finite_euler_product (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (L : ℕ)
    (f : ℕ → ℝ) (hf1 : f 1 = 1) (hfmul : ∀ a b : ℕ, f (a * b) = f a * f b) :
    ∏ p ∈ Q, ∑ j ∈ Finset.range (L + 1), (f p) ^ j =
      ∑ n ∈ smoothSet Q L, f n := by
  have hf_pow : ∀ a j : ℕ, f (a ^ j) = (f a) ^ j := by
    intro a j
    induction j with
    | zero => simpa using hf1
    | succ m ih => rw [pow_succ, pow_succ, hfmul, ih]
  have hf_prod : ∀ (S : Finset Q) (g : Q → ℕ), f (∏ p ∈ S, g p) = ∏ p ∈ S, f (g p) := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simpa using hf1
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, hfmul, ih]
  have hinj : Set.InjOn (fun e : Q → ℕ => ∏ p : Q, (p : ℕ) ^ (e p))
      (Fintype.piFinset (fun _ : Q => Finset.range (L + 1))) := by
    intro e₁ _ e₂ _ heq
    dsimp only at heq
    funext q
    have h1 := factorization_prod_pow_eq Q hQ e₁ q
    have h2 := factorization_prod_pow_eq Q hQ e₂ q
    rw [heq] at h1
    omega
  rw [smoothSet, Finset.sum_image hinj]
  have h1 : ∏ p ∈ Q, ∑ j ∈ Finset.range (L + 1), (f p) ^ j =
      ∏ p : Q, ∑ j ∈ Finset.range (L + 1), (f (p : ℕ)) ^ j := by
    exact (Finset.prod_coe_sort Q (fun p => ∑ j ∈ Finset.range (L + 1), (f p) ^ j)).symm
  rw [h1, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hf_prod]
  refine Finset.prod_congr rfl fun p _ => (hf_pow p.1 (e p)).symm

private lemma odd_Icc_subset_smoothSet (K : ℕ) :
    (Finset.Icc 1 K).filter Odd ⊆
      smoothSet ((Finset.Icc 3 K).filter Nat.Prime) K := by
  set Q := (Finset.Icc 3 K).filter Nat.Prime
  intro n hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  have hn0 : n ≠ 0 := by omega
  have h2_ndvd : ¬ 2 ∣ n := by
    intro h2
    obtain ⟨m, rfl⟩ := h2
    rcases hn.2 with ⟨t, ht⟩
    omega
  have hpf_sub : n.primeFactors ⊆ Q := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h => h2_ndvd (h ▸ hpdvd)
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    have hpK : p ≤ K := (Nat.le_of_dvd (by omega) hpdvd).trans hn.1.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpK⟩, hpp⟩
  rw [smoothSet, Finset.mem_image]
  refine ⟨fun p : Q => n.factorization (p : ℕ), ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have hpp : (p : ℕ).Prime := (Finset.mem_filter.mp p.2).2
    have h1 : n.factorization (p : ℕ) < 2 ^ (n.factorization (p : ℕ)) := Nat.lt_two_pow_self
    have h2 : 2 ^ (n.factorization (p : ℕ)) ≤ (p : ℕ) ^ (n.factorization (p : ℕ)) :=
      Nat.pow_le_pow_left hpp.two_le _
    have h3 : (p : ℕ) ^ (n.factorization (p : ℕ)) ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n (p : ℕ))
    omega
  · have hprod1 : ∏ p : Q, (p : ℕ) ^ (n.factorization (p : ℕ)) =
        ∏ p ∈ Q, p ^ (n.factorization p) :=
      Finset.prod_coe_sort Q (fun p => p ^ (n.factorization p))
    rw [hprod1]
    have hprod2 : ∏ p ∈ Q, p ^ (n.factorization p) =
        ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      symm
      refine Finset.prod_subset hpf_sub fun p _ hp_not => ?_
      have h0 : n.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp_not
      rw [h0, pow_zero]
    rw [hprod2]
    have hfact := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hfact
    exact hfact

private lemma smoothSet_filter_le_eq (K : ℕ) :
    (smoothSet ((Finset.Icc 3 K).filter Nat.Prime) K).filter (fun n => n ≤ K) =
      (Finset.Icc 1 K).filter Odd := by
  set Q := (Finset.Icc 3 K).filter Nat.Prime
  ext n
  constructor
  · intro hn
    rw [Finset.mem_filter] at hn
    rw [smoothSet, Finset.mem_image] at hn
    rcases hn with ⟨⟨e, _, rfl⟩, hle⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hpos : 1 ≤ ∏ p : Q, (p : ℕ) ^ (e p) :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ =>
        pow_ne_zero _ (Finset.mem_filter.mp p.2).2.ne_zero)
    have hodd : Odd (∏ p : Q, (p : ℕ) ^ (e p)) := by
      have hodd_each : ∀ p : Q, Odd ((p : ℕ) ^ (e p)) := fun p => by
        have hp_info := Finset.mem_filter.mp p.2
        have hp_odd : Odd (p : ℕ) :=
          hp_info.2.odd_of_ne_two (by have := (Finset.mem_Icc.mp hp_info.1).1; omega)
        exact hp_odd.pow
      have hprod_odd : ∀ S : Finset Q, Odd (∏ p ∈ S, (p : ℕ) ^ (e p)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha]
          exact (hodd_each a).mul ih
      exact hprod_odd Finset.univ
    exact ⟨⟨hpos, hle⟩, hodd⟩
  · intro hn
    rw [Finset.mem_filter]
    exact ⟨odd_Icc_subset_smoothSet K hn, (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2⟩

private lemma partial_chi_sum_le_two (K : ℕ) (s : ℝ) (hs : 0 < s) :
    ∑ n ∈ (Finset.Icc 1 K).filter Odd, chi n * ((n : ℝ) ^ s)⁻¹ ≤ 2 := by
  let term : ℕ → ℝ := fun n => if Odd n then chi n * ((n : ℝ) ^ s)⁻¹ else 0
  have hrew : ∀ m : ℕ, ∑ n ∈ (Finset.Icc 1 m).filter Odd, chi n * ((n : ℝ) ^ s)⁻¹ =
      ∑ n ∈ Finset.Icc 1 m, term n := by
    intro m; rw [Finset.sum_filter]
  rw [hrew K]
  let S : ℕ → ℝ := fun m => ∑ n ∈ Finset.Icc 1 m, term n
  have hstep : ∀ m : ℕ, S (m + 1) = S m + term (m + 1) := by
    intro m
    dsimp [S]
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  have hterm_even : ∀ m : ℕ, Even m → term m = 0 := by
    intro m hm
    have : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
    simp [term, this]
  have hterm_1 : ∀ j : ℕ, term (8 * j + 1) = ((8 * j + 1 : ℕ) : ℝ) ^ (-s) := by
    intro j
    have hodd : Odd (8 * j + 1) := ⟨4 * j, by omega⟩
    have hchi : chi (8 * j + 1) = 1 := by simp [chi, Nat.add_mod]
    simp only [term, hodd, ite_true, hchi, one_mul]
    exact (Real.rpow_neg (Nat.cast_nonneg (8 * j + 1)) s).symm
  have hterm_3 : ∀ j : ℕ, term (8 * j + 3) = ((8 * j + 3 : ℕ) : ℝ) ^ (-s) := by
    intro j
    have hodd : Odd (8 * j + 3) := ⟨4 * j + 1, by omega⟩
    have hchi : chi (8 * j + 3) = 1 := by simp [chi, Nat.add_mod]
    simp only [term, hodd, ite_true, hchi, one_mul]
    exact (Real.rpow_neg (Nat.cast_nonneg (8 * j + 3)) s).symm
  have hterm_5 : ∀ j : ℕ, term (8 * j + 5) = -(((8 * j + 5 : ℕ) : ℝ) ^ (-s)) := by
    intro j
    have hodd : Odd (8 * j + 5) := ⟨4 * j + 2, by omega⟩
    have hchi : chi (8 * j + 5) = -1 := by simp [chi, Nat.add_mod]
    simp only [term, hodd, ite_true, hchi, neg_one_mul]
    rw [Real.rpow_neg (Nat.cast_nonneg (8 * j + 5)) s]
  have hterm_7 : ∀ j : ℕ, term (8 * j + 7) = -(((8 * j + 7 : ℕ) : ℝ) ^ (-s)) := by
    intro j
    have hodd : Odd (8 * j + 7) := ⟨4 * j + 3, by omega⟩
    have hchi : chi (8 * j + 7) = -1 := by simp [chi, Nat.add_mod]
    simp only [term, hodd, ite_true, hchi, neg_one_mul]
    rw [Real.rpow_neg (Nat.cast_nonneg (8 * j + 7)) s]
  have hrpow_anti : ∀ a b : ℕ, 1 ≤ a → a ≤ b → ((b : ℝ) ^ (-s)) ≤ ((a : ℝ) ^ (-s)) := by
    intro a b ha hab
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    rw [Real.rpow_neg haR.le, Real.rpow_neg (haR.le.trans habR)]
    exact inv_anti₀ (Real.rpow_pos_of_pos haR s) (Real.rpow_le_rpow haR.le habR hs.le)
  have hblock : ∀ j : ℕ, S (8 * j + 3) ≤ 2 := by
    intro j
    induction j with
    | zero =>
      have h0 : S 0 = 0 := by simp [S]
      have h3 : S 3 = S 0 + term 1 + term 2 + term 3 := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, hstep, show (2 : ℕ) = 1 + 1 by rfl, hstep,
          show (1 : ℕ) = 0 + 1 by rfl, hstep]
      rw [h3, h0, zero_add, hterm_even 2 ⟨1, rfl⟩, add_zero]
      have h1 := hterm_1 0
      have h3' := hterm_3 0
      simp only [Nat.mul_zero, zero_add] at h1 h3'
      rw [h1, h3']
      have ha : ((1 : ℕ) : ℝ) ^ (-s) = 1 := by simp
      have hb : ((3 : ℕ) : ℝ) ^ (-s) ≤ ((1 : ℕ) : ℝ) ^ (-s) := hrpow_anti 1 3 le_rfl (by omega)
      linarith
    | succ m ih =>
      have hexp : S (8 * (m + 1) + 3) =
          S (8 * m + 3) + term (8 * m + 4) + term (8 * m + 5) + term (8 * m + 6) +
            term (8 * m + 7) + term (8 * m + 8) + term (8 * m + 9) + term (8 * m + 10) +
            term (8 * m + 11) := by
        rw [show 8 * (m + 1) + 3 = (8 * m + 10) + 1 by omega, hstep,
            show 8 * m + 10 = (8 * m + 9) + 1 by omega, hstep,
            show 8 * m + 9 = (8 * m + 8) + 1 by omega, hstep,
            show 8 * m + 8 = (8 * m + 7) + 1 by omega, hstep,
            show 8 * m + 7 = (8 * m + 6) + 1 by omega, hstep,
            show 8 * m + 6 = (8 * m + 5) + 1 by omega, hstep,
            show 8 * m + 5 = (8 * m + 4) + 1 by omega, hstep,
            show 8 * m + 4 = (8 * m + 3) + 1 by omega, hstep]
      rw [hexp,
        hterm_even (8 * m + 4) ⟨4 * m + 2, by omega⟩,
        hterm_even (8 * m + 6) ⟨4 * m + 3, by omega⟩,
        hterm_even (8 * m + 8) ⟨4 * m + 4, by omega⟩,
        hterm_even (8 * m + 10) ⟨4 * m + 5, by omega⟩,
        hterm_5 m, hterm_7 m,
        show 8 * m + 9 = 8 * (m + 1) + 1 by omega, hterm_1 (m + 1),
        show 8 * m + 11 = 8 * (m + 1) + 3 by omega, hterm_3 (m + 1)]
      have hc1 : (((8 * (m + 1) + 1 : ℕ) : ℝ) ^ (-s)) ≤ (((8 * m + 5 : ℕ) : ℝ) ^ (-s)) :=
        hrpow_anti (8 * m + 5) (8 * (m + 1) + 1) (by omega) (by omega)
      have hc2 : (((8 * (m + 1) + 3 : ℕ) : ℝ) ^ (-s)) ≤ (((8 * m + 7 : ℕ) : ℝ) ^ (-s)) :=
        hrpow_anti (8 * m + 7) (8 * (m + 1) + 3) (by omega) (by omega)
      linarith
  set j := K / 8
  set r := K % 8
  have hK_eq : K = 8 * j + r := by omega
  have hr_lt : r < 8 := Nat.mod_lt K (by decide)
  have hpos1 : (0 : ℝ) ≤ ((8 * j + 1 : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpos3 : (0 : ℝ) ≤ ((8 * j + 3 : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpos5 : (0 : ℝ) ≤ ((8 * j + 5 : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpos7 : (0 : ℝ) ≤ ((8 * j + 7 : ℕ) : ℝ) ^ (-s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb := hblock j
  change S K ≤ 2
  rw [hK_eq]
  interval_cases r
  · have h3 : S (8 * j + 3) = S (8 * j) + term (8 * j + 1) + term (8 * j + 2) + term (8 * j + 3) := by
      rw [show 8 * j + 3 = (8 * j + 2) + 1 by omega, hstep,
          show 8 * j + 2 = (8 * j + 1) + 1 by omega, hstep,
          show 8 * j + 1 = (8 * j) + 1 by omega, hstep]
    rw [hterm_even (8 * j + 2) ⟨4 * j + 1, by omega⟩, hterm_1 j, hterm_3 j] at h3
    simp only [add_zero]
    linarith
  · have h3 : S (8 * j + 3) = S (8 * j + 1) + term (8 * j + 2) + term (8 * j + 3) := by
      rw [show 8 * j + 3 = (8 * j + 2) + 1 by omega, hstep,
          show 8 * j + 2 = (8 * j + 1) + 1 by omega, hstep]
    rw [hterm_even (8 * j + 2) ⟨4 * j + 1, by omega⟩, hterm_3 j] at h3
    linarith
  · have h3 : S (8 * j + 3) = S (8 * j + 2) + term (8 * j + 3) := by
      rw [show 8 * j + 3 = (8 * j + 2) + 1 by omega, hstep]
    rw [hterm_3 j] at h3
    linarith
  · exact hb
  · rw [show 8 * j + 4 = (8 * j + 3) + 1 by omega, hstep,
      hterm_even (8 * j + 4) ⟨4 * j + 2, by omega⟩, add_zero]
    exact hb
  · rw [show 8 * j + 5 = (8 * j + 4) + 1 by omega, hstep,
      show 8 * j + 4 = (8 * j + 3) + 1 by omega, hstep,
      hterm_even (8 * j + 4) ⟨4 * j + 2, by omega⟩, hterm_5 j]
    linarith
  · rw [show 8 * j + 6 = (8 * j + 5) + 1 by omega, hstep,
      show 8 * j + 5 = (8 * j + 4) + 1 by omega, hstep,
      show 8 * j + 4 = (8 * j + 3) + 1 by omega, hstep,
      hterm_even (8 * j + 6) ⟨4 * j + 3, by omega⟩,
      hterm_even (8 * j + 4) ⟨4 * j + 2, by omega⟩, hterm_5 j]
    linarith
  · rw [show 8 * j + 7 = (8 * j + 6) + 1 by omega, hstep,
      show 8 * j + 6 = (8 * j + 5) + 1 by omega, hstep,
      show 8 * j + 5 = (8 * j + 4) + 1 by omega, hstep,
      show 8 * j + 4 = (8 * j + 3) + 1 by omega, hstep,
      hterm_even (8 * j + 6) ⟨4 * j + 3, by omega⟩,
      hterm_even (8 * j + 4) ⟨4 * j + 2, by omega⟩, hterm_5 j, hterm_7 j]
    linarith

private lemma odd_harmonic_unbounded (R : ℝ) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ R < ∑ n ∈ (Finset.Icc 1 M₀).filter Odd, (1 : ℝ) / (n : ℝ) := by
  have hlog : ∀ m : ℕ, Real.log ((m : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ t ih =>
      have hsplit : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hstep : Real.log (((t + 1 : ℕ) : ℝ) + 1) - Real.log ((t : ℝ) + 1) ≤
          1 / ((t + 1 : ℕ) : ℝ) := by
        push_cast
        rw [← Real.log_div (by linarith) ht1.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (t : ℝ) + 1 + 1) ht1)
        have h2 : ((t : ℝ) + 1 + 1) / ((t : ℝ) + 1) - 1 = 1 / ((t : ℝ) + 1) := by
          field_simp; ring
        linarith
      linarith
  have hodd_ge : ∀ m : ℕ, (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 (2 * m)).filter Odd, (1 : ℝ) / (n : ℝ) := by
    intro m
    rw [Finset.mul_sum]
    have hbij : ∑ n ∈ (Finset.Icc 1 (2 * m)).filter Odd, (1 : ℝ) / (n : ℝ) =
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((2 * k - 1 : ℕ) : ℝ) := by
      symm
      refine Finset.sum_bij (fun k _ => 2 * k - 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, ⟨k - 1, by omega⟩⟩
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro n hn
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rcases hn.2 with ⟨t, rfl⟩
        exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    rw [hbij]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have h1 : (1 / 2 : ℝ) * (1 / (k : ℝ)) = 1 / (2 * (k : ℝ)) := by ring
    rw [h1]
    refine one_div_le_one_div_of_le (by exact_mod_cast (show 0 < 2 * k - 1 by omega)) ?_
    exact_mod_cast (show 2 * k - 1 ≤ 2 * k by omega)
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (2 * max R 0))
  refine ⟨2 * (m + 1), by omega, ?_⟩
  have hm1 : Real.exp (2 * max R 0) < ((m + 1 : ℕ) : ℝ) + 1 := by
    push_cast; linarith
  have hlog_gt : 2 * max R 0 < Real.log (((m + 1 : ℕ) : ℝ) + 1) := by
    rw [← Real.log_exp (2 * max R 0)]
    exact Real.log_lt_log (Real.exp_pos _) hm1
  have h1 := hlog (m + 1)
  have h2 := hodd_ge (m + 1)
  have hR : R ≤ max R 0 := le_max_left R 0
  linarith

private lemma geom_ratio_le {x : ℝ} {K : ℕ} (hx0 : 0 < x) (hx1 : x < 1) (hKeven : Even K) :
    (∑ j ∈ Finset.range (K + 1), x ^ j) / (∑ j ∈ Finset.range (K + 1), (-x) ^ j) ≤
      (1 + x) / (1 - x) := by
  have hnum : ∑ j ∈ Finset.range (K + 1), x ^ j = (1 - x ^ (K + 1)) / (1 - x) := by
    have := geom_sum_eq (ne_of_lt hx1) (K + 1)
    have h1 : (x ^ (K + 1) - 1) / (x - 1) = (1 - x ^ (K + 1)) / (1 - x) := by
      field_simp [sub_ne_zero.mpr (ne_of_lt hx1), sub_ne_zero.mpr (ne_of_gt hx1)]
      ring
    linarith
  have hodd : Odd (K + 1) := hKeven.add_one
  have hnegpow : (-x) ^ (K + 1) = -(x ^ (K + 1)) := hodd.neg_pow x
  have hden : ∑ j ∈ Finset.range (K + 1), (-x) ^ j = (1 + x ^ (K + 1)) / (1 + x) := by
    have hne : -x ≠ 1 := by linarith
    have := geom_sum_eq hne (K + 1)
    rw [hnegpow] at this
    have h1 : (-(x ^ (K + 1)) - 1) / (-x - 1) = (1 + x ^ (K + 1)) / (1 + x) := by
      field_simp [show -x - 1 ≠ 0 by linarith, show 1 + x ≠ 0 by linarith]
      ring
    linarith
  rw [hnum, hden]
  have hxK_pos : 0 < x ^ (K + 1) := pow_pos hx0 (K + 1)
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have h1pxK : 0 < 1 + x ^ (K + 1) := by linarith
  rw [div_div_div_eq]
  rw [div_le_div_iff₀ (mul_pos h1mx h1pxK) h1mx]
  have hprod : 0 < (1 + x) * (1 - x) := mul_pos h1px h1mx
  nlinarith

private lemma geom_alt_pos {x : ℝ} {K : ℕ} (hx0 : 0 < x) (hx1 : x < 1) (hKeven : Even K) :
    0 < ∑ j ∈ Finset.range (K + 1), (-x) ^ j := by
  have hodd : Odd (K + 1) := hKeven.add_one
  have hnegpow : (-x) ^ (K + 1) = -(x ^ (K + 1)) := hodd.neg_pow x
  have hne : -x ≠ 1 := by linarith
  have := geom_sum_eq hne (K + 1)
  rw [hnegpow] at this
  have h1 : (-(x ^ (K + 1)) - 1) / (-x - 1) = (1 + x ^ (K + 1)) / (1 + x) := by
    field_simp [show -x - 1 ≠ 0 by linarith, show 1 + x ≠ 0 by linarith]
    ring
  rw [this, h1]
  have : 0 < x ^ (K + 1) := pow_pos hx0 (K + 1)
  positivity

private lemma cube_factor_le_one {p : ℝ} (hp5 : 5 ≤ p) :
    ((p ^ 2 - p + 1) / p ^ 2) ^ 3 * ((1 + 1 / p) / (1 - 1 / p)) ≤ 1 := by
  have hp_pos : (0 : ℝ) < p := by linarith
  have h1mp : (0 : ℝ) < p - 1 := by linarith
  have hsimp : (1 + 1 / p) / (1 - 1 / p) = (p + 1) / (p - 1) := by
    field_simp [hp_pos.ne', h1mp.ne']
  rw [hsimp, div_pow, div_mul_div_comm, div_le_one (by positivity)]
  have hdiff : (p ^ 2) ^ 3 * (p - 1) - (p ^ 2 - p + 1) ^ 3 * (p + 1) =
      p ^ 5 * (p - 3) + p ^ 2 * (p ^ 2 - 3) + p ^ 3 + (2 * p - 1) := by ring
  have h1 : 0 ≤ p ^ 5 * (p - 3) := mul_nonneg (pow_nonneg hp_pos.le 5) (by linarith)
  have h2 : 0 ≤ p ^ 2 * (p ^ 2 - 3) := mul_nonneg (sq_nonneg p) (by nlinarith)
  have h3 : 0 ≤ p ^ 3 := by positivity
  have h4 : 0 ≤ 2 * p - 1 := by linarith
  linarith

private lemma exists_exp_odd_sum_gt (R : ℝ) :
    ∃ (M₀ : ℕ) (s : ℝ), 1 ≤ M₀ ∧ 1 < s ∧
      6 * R < ∑ n ∈ (Finset.Icc 1 M₀).filter Odd, ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := odd_harmonic_unbounded (12 * R)
  let δ : ℝ := Real.log 2 / (Real.log (M₀ : ℝ) + 1)
  have hlogM_nonneg : 0 ≤ Real.log (M₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₀_pos)
  have hδ_pos : 0 < δ := div_pos (Real.log_pos one_lt_two) (by linarith)
  let s : ℝ := 1 + δ
  have hs_gt1 : 1 < s := by linarith
  refine ⟨M₀, s, hM₀_pos, hs_gt1, ?_⟩
  have hM₀_rpow : (M₀ : ℝ) ^ (-δ) ≥ 1 / 2 := by
    have hM₀R : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
    have h1 : δ * Real.log (M₀ : ℝ) ≤ Real.log 2 := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < Real.log (M₀ : ℝ) + 1)]
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      nlinarith
    have h2 : (M₀ : ℝ) ^ δ ≤ 2 := by
      rw [Real.rpow_def_of_pos hM₀R]
      calc Real.exp (Real.log (M₀ : ℝ) * δ) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
    rw [Real.rpow_neg hM₀R.le, ← one_div]
    exact (one_div_le_one_div (by norm_num) (Real.rpow_pos_of_pos hM₀R δ)).mpr h2
  have hterm : ∀ n ∈ (Finset.Icc 1 M₀).filter Odd,
      (1 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ)) ≤ ((n : ℝ) ^ s)⁻¹ := by
    intro n hn
    have hnIcc := (Finset.mem_filter.mp hn).1
    rw [Finset.mem_Icc] at hnIcc
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnIcc.1
    have hnle : (n : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hnIcc.2
    have hrpow_split : ((n : ℝ) ^ s)⁻¹ = (1 / (n : ℝ)) * (n : ℝ) ^ (-δ) := by
      rw [show s = 1 + δ from rfl, Real.rpow_add hnR, Real.rpow_one, mul_inv,
        Real.rpow_neg hnR.le, one_div]
    rw [hrpow_split]
    have hnd : (M₀ : ℝ) ^ (-δ) ≤ (n : ℝ) ^ (-δ) := by
      rw [Real.rpow_neg (hnR.le.trans hnle), Real.rpow_neg hnR.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnR δ) (Real.rpow_le_rpow hnR.le hnle hδ_pos.le)
    have hhalf : (1 / 2 : ℝ) ≤ (n : ℝ) ^ (-δ) := hM₀_rpow.trans hnd
    have := mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    linarith
  calc 6 * R = (1 / 2 : ℝ) * (12 * R) := by ring
    _ < (1 / 2 : ℝ) * ∑ n ∈ (Finset.Icc 1 M₀).filter Odd, (1 : ℝ) / (n : ℝ) :=
        mul_lt_mul_of_pos_left hM₀ (by norm_num)
    _ = ∑ n ∈ (Finset.Icc 1 M₀).filter Odd, (1 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ)) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 M₀).filter Odd, ((n : ℝ) ^ s)⁻¹ :=
        Finset.sum_le_sum hterm

private lemma exists_prime_set_ratio_gt (R : ℝ) (hR_pos : 0 < R) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∧
      2 * R < ∏ p ∈ P, ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ))) := by
  obtain ⟨M₀, s, _, hs_gt1, hsum_M₀⟩ := exists_exp_odd_sum_gt R
  have hs_pos : 0 < s := by linarith
  -- Choose even K ≥ M₀ such that the tail ∑_{n > K} n^{-s} < 1
  have hsummable : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs_gt1
  have htend := hsummable.hasSum.tendsto_sum_nat
  have htail_ev : ∃ K₀ : ℕ, ∀ m : ℕ, K₀ ≤ m →
      (∑' n : ℕ, ((n : ℝ) ^ s)⁻¹) - ∑ n ∈ Finset.range m, ((n : ℝ) ^ s)⁻¹ < 1 := by
    have hmem := Metric.tendsto_atTop.mp htend 1 one_pos
    rcases hmem with ⟨K₀, hK₀⟩
    refine ⟨K₀, fun m hm => ?_⟩
    have hdist := hK₀ m hm
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  obtain ⟨K₀, hK₀⟩ := htail_ev
  let K : ℕ := 2 * (max M₀ K₀ + 1)
  have hKeven : Even K := ⟨max M₀ K₀ + 1, by omega⟩
  have hKM₀ : M₀ ≤ K := by omega
  have hKK₀ : K₀ ≤ K + 1 := by omega
  set Q := (Finset.Icc 3 K).filter Nat.Prime
  have hQ_prime : ∀ p ∈ Q, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  -- Define multiplicative functions f₁(n) = n^{-s} and f₂(n) = chi(n) * n^{-s}
  let f₁ : ℕ → ℝ := fun n => ((n : ℝ) ^ s)⁻¹
  let f₂ : ℕ → ℝ := fun n => chi n * ((n : ℝ) ^ s)⁻¹
  have hf₁_1 : f₁ 1 = 1 := by simp [f₁]
  have hf₁_mul : ∀ a b : ℕ, f₁ (a * b) = f₁ a * f₁ b := by
    intro a b
    simp only [f₁, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), mul_inv]
  have hf₂_1 : f₂ 1 = 1 := by simp [f₂, chi_one]
  have hf₂_mul : ∀ a b : ℕ, f₂ (a * b) = f₂ a * f₂ b := by
    intro a b
    simp only [f₂, chi_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b),
      mul_inv]
    ring
  have hE1 : ∏ p ∈ Q, ∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j = ∑ n ∈ smoothSet Q K, f₁ n :=
    finite_euler_product Q hQ_prime K f₁ hf₁_1 hf₁_mul
  have hE2 : ∏ p ∈ Q, ∑ j ∈ Finset.range (K + 1), (f₂ p) ^ j = ∑ n ∈ smoothSet Q K, f₂ n :=
    finite_euler_product Q hQ_prime K f₂ hf₂_1 hf₂_mul
  -- Numerator E₁ > 6 * R
  have hE1_gt : 6 * R < ∑ n ∈ smoothSet Q K, f₁ n := by
    have hsub1 : (Finset.Icc 1 M₀).filter Odd ⊆ (Finset.Icc 1 K).filter Odd := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1, hn.1.2.trans hKM₀⟩, hn.2⟩
    have hsub2 : (Finset.Icc 1 M₀).filter Odd ⊆ smoothSet Q K :=
      hsub1.trans (odd_Icc_subset_smoothSet K)
    have hle : ∑ n ∈ (Finset.Icc 1 M₀).filter Odd, f₁ n ≤ ∑ n ∈ smoothSet Q K, f₁ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by dsimp [f₁]; positivity)
    exact lt_of_lt_of_le hsum_M₀ hle
  -- Denominator 0 < E₂ ≤ 3
  have hE2_pos : 0 < ∏ p ∈ Q, ∑ j ∈ Finset.range (K + 1), (f₂ p) ^ j := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_info := Finset.mem_filter.mp hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp_info.1).1
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_info.2.odd_of_ne_two (by omega))
    have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    have hx_pos : 0 < ((p : ℝ) ^ s)⁻¹ := by positivity
    have hx_lt1 : ((p : ℝ) ^ s)⁻¹ < 1 := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
      have : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp1 hs_pos
      exact (inv_lt_one_iff₀).mpr (Or.inr this)
    rcases hmod8 with h1 | h3 | h5 | h7
    · have hchi : chi p = 1 := by simp [chi, h1]
      have hf2p : f₂ p = ((p : ℝ) ^ s)⁻¹ := by simp [f₂, hchi]
      rw [hf2p]
      have h0 : (0 : ℝ) < (((p : ℝ) ^ s)⁻¹) ^ 0 := by simp
      calc (0 : ℝ) < (((p : ℝ) ^ s)⁻¹) ^ 0 := h0
        _ ≤ ∑ j ∈ Finset.range (K + 1), (((p : ℝ) ^ s)⁻¹) ^ j :=
            Finset.single_le_sum (f := fun j => (((p : ℝ) ^ s)⁻¹) ^ j)
              (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
    · have hchi : chi p = 1 := by simp [chi, h3]
      have hf2p : f₂ p = ((p : ℝ) ^ s)⁻¹ := by simp [f₂, hchi]
      rw [hf2p]
      have h0 : (0 : ℝ) < (((p : ℝ) ^ s)⁻¹) ^ 0 := by simp
      calc (0 : ℝ) < (((p : ℝ) ^ s)⁻¹) ^ 0 := h0
        _ ≤ ∑ j ∈ Finset.range (K + 1), (((p : ℝ) ^ s)⁻¹) ^ j :=
            Finset.single_le_sum (f := fun j => (((p : ℝ) ^ s)⁻¹) ^ j)
              (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
    · have hchi : chi p = -1 := by simp [chi, h5]
      have hf2p : f₂ p = -(((p : ℝ) ^ s)⁻¹) := by simp [f₂, hchi]
      rw [hf2p]
      exact geom_alt_pos hx_pos hx_lt1 hKeven
    · have hchi : chi p = -1 := by simp [chi, h7]
      have hf2p : f₂ p = -(((p : ℝ) ^ s)⁻¹) := by simp [f₂, hchi]
      rw [hf2p]
      exact geom_alt_pos hx_pos hx_lt1 hKeven
  have hE2_le : ∑ n ∈ smoothSet Q K, f₂ n ≤ 3 := by
    rw [← Finset.sum_filter_add_sum_filter_not (smoothSet Q K) (fun n => n ≤ K) f₂]
    rw [smoothSet_filter_le_eq K]
    have hpart1 : ∑ n ∈ (Finset.Icc 1 K).filter Odd, f₂ n ≤ 2 :=
      partial_chi_sum_le_two K s hs_pos
    have hpart2 : ∑ n ∈ (smoothSet Q K).filter (fun n => ¬ n ≤ K), f₂ n ≤ 1 := by
      set T := (smoothSet Q K).filter (fun n => ¬ n ≤ K)
      have hle_abs : ∑ n ∈ T, f₂ n ≤ ∑ n ∈ T, f₁ n := by
        refine Finset.sum_le_sum fun n _ => ?_
        have h1 : chi n ≤ 1 := (abs_le.mp (abs_chi_le_one n)).2
        have h2 : 0 ≤ f₁ n := by dsimp [f₁]; positivity
        dsimp [f₂, f₁]
        nlinarith
      have hdisj : Disjoint (Finset.range (K + 1)) T := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Finset.mem_range] at hn1
        have := (Finset.mem_filter.mp hn2).2
        omega
      have hunion_le : ∑ n ∈ Finset.range (K + 1) ∪ T, f₁ n ≤ ∑' n : ℕ, f₁ n :=
        hsummable.sum_le_tsum (Finset.range (K + 1) ∪ T) (fun n _ => by dsimp [f₁]; positivity)
      rw [Finset.sum_union hdisj] at hunion_le
      have htail := hK₀ (K + 1) hKK₀
      linarith
    linarith
  -- Ratio bound over P := Q.filter (fun p => p % 8 = 5 ∨ p % 8 = 7)
  set P := Q.filter (fun p => p % 8 = 5 ∨ p % 8 = 7)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨hQ_prime p hp.1, hp.2⟩
  have hratio_gt : 2 * R < ∏ p ∈ P, ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ))) := by
    have hdiv_gt : 2 * R <
        (∏ p ∈ Q, ∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j) /
          (∏ p ∈ Q, ∑ j ∈ Finset.range (K + 1), (f₂ p) ^ j) := by
      rw [hE2] at hE2_pos
      rw [hE1, hE2, lt_div_iff₀ hE2_pos]
      nlinarith
    rw [← Finset.prod_div_distrib] at hdiv_gt
    have hfactor_le :
        ∏ p ∈ Q, ((∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j) /
          (∑ j ∈ Finset.range (K + 1), (f₂ p) ^ j)) ≤
        ∏ p ∈ P, ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ))) := by
      have hsplit : ∏ p ∈ Q, ((∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j) /
            (∑ j ∈ Finset.range (K + 1), (f₂ p) ^ j)) =
          (∏ p ∈ P, ((∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j) /
            (∑ j ∈ Finset.range (K + 1), (f₂ p) ^ j))) *
          (∏ p ∈ Q.filter (fun p => ¬ (p % 8 = 5 ∨ p % 8 = 7)),
            ((∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j) /
              (∑ j ∈ Finset.range (K + 1), (f₂ p) ^ j))) :=
        (Finset.prod_filter_mul_prod_filter_not Q (fun p => p % 8 = 5 ∨ p % 8 = 7) _).symm
      rw [hsplit]
      have hother_one : ∏ p ∈ Q.filter (fun p => ¬ (p % 8 = 5 ∨ p % 8 = 7)),
          ((∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j) /
            (∑ j ∈ Finset.range (K + 1), (f₂ p) ^ j)) = 1 := by
        refine Finset.prod_eq_one fun p hp => ?_
        rw [Finset.mem_filter] at hp
        have hp_info := Finset.mem_filter.mp hp.1
        have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hp_info.1).1
        have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_info.2.odd_of_ne_two (by omega))
        have h13 : p % 8 = 1 ∨ p % 8 = 3 := by omega
        have hchi : chi p = 1 := by simp [chi, h13]
        have heq : f₂ p = f₁ p := by simp [f₁, f₂, hchi]
        rw [heq]
        have hpos : 0 < ∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j := by
          have h0 : (0 : ℝ) < (f₁ p) ^ 0 := by simp
          calc (0 : ℝ) < (f₁ p) ^ 0 := h0
            _ ≤ ∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j :=
                Finset.single_le_sum (f := fun j => (f₁ p) ^ j)
                  (fun _ _ => by dsimp [f₁]; positivity) (Finset.mem_range.mpr (by omega))
        exact div_self hpos.ne'
      rw [hother_one, mul_one]
      refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
      · have hpP := hP_spec p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.1.pos
        have hx_pos : 0 < ((p : ℝ) ^ s)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hp_pos s)
        have hx_lt1 : ((p : ℝ) ^ s)⁻¹ < 1 := by
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by have := hpP.1.two_le; omega)
          exact (inv_lt_one_iff₀).mpr (Or.inr (Real.one_lt_rpow hp1 hs_pos))
        have hchi : chi p = -1 := by
          rcases hpP.2 with h | h <;> simp [chi, h]
        have hf2p : f₂ p = -(((p : ℝ) ^ s)⁻¹) := by simp [f₂, hchi]
        rw [hf2p]
        have hden_pos := geom_alt_pos hx_pos hx_lt1 hKeven
        have hnum_nonneg : 0 ≤ ∑ j ∈ Finset.range (K + 1), (f₁ p) ^ j :=
          Finset.sum_nonneg fun _ _ => by dsimp [f₁]; positivity
        exact div_nonneg hnum_nonneg hden_pos.le
      · have hpP := hP_spec p hp
        have hp5 : 5 ≤ p := by have := hpP.2; omega
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
        have hx_pos : 0 < ((p : ℝ) ^ s)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos (by linarith) s)
        have hx_lt1 : ((p : ℝ) ^ s)⁻¹ < 1 :=
          (inv_lt_one_iff₀).mpr (Or.inr (Real.one_lt_rpow hp1 hs_pos))
        have hx_le : ((p : ℝ) ^ s)⁻¹ ≤ 1 / (p : ℝ) := by
          rw [one_div]
          refine inv_anti₀ (by positivity) ?_
          conv_lhs => rw [← Real.rpow_one (p : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hp1.le hs_gt1.le
        have hchi : chi p = -1 := by
          rcases hpP.2 with h | h <;> simp [chi, h]
        have hf2p : f₂ p = -(((p : ℝ) ^ s)⁻¹) := by simp [f₂, hchi]
        rw [hf2p]
        have hstep1 := geom_ratio_le hx_pos hx_lt1 hKeven
        have hstep2 : (1 + ((p : ℝ) ^ s)⁻¹) / (1 - ((p : ℝ) ^ s)⁻¹) ≤
            (1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) := by
          have h1m1 : 0 < 1 - ((p : ℝ) ^ s)⁻¹ := by linarith
          have h1m2 : 0 < 1 - 1 / (p : ℝ) := by
            have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact hp1
            linarith
          rw [div_le_div_iff₀ h1m1 h1m2]
          nlinarith
        exact hstep1.trans hstep2
    exact lt_of_lt_of_le hdiv_gt hfactor_le
  exact ⟨P, hP_spec, hratio_gt⟩

private lemma exists_prime_set_prod_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7)) ∧
      ∏ p ∈ P, (((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2) < ε := by
  let R : ℝ := 1 / ε ^ 3 + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨P, hP_spec, hratio_gt⟩ := exists_prime_set_ratio_gt R hR_pos
  -- Relate (p^2 - p + 1)/p^2 to (1 - 1/p)/(1 + 1/p) via cube inequality
  refine ⟨P, hP_spec, ?_⟩
  have hcube_each : ∀ p ∈ P,
      ((((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2) ^ 3) *
        ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ))) ≤ 1 := by
    intro p hp
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show 5 ≤ p by have := (hP_spec p hp).2; omega)
    exact cube_factor_le_one hp5
  have hprod_mul_le :
      (∏ p ∈ P, (((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2)) ^ 3 *
        (∏ p ∈ P, ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)))) ≤ 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_one (fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (show 5 ≤ p by have := (hP_spec p hp).2; omega)
      have h1 : 0 ≤ ((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2 := by
        exact div_nonneg (by nlinarith) (by positivity)
      have h2 : 0 ≤ (1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) := by
        have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        exact div_nonneg (by positivity) (by linarith)
      exact mul_nonneg (pow_nonneg h1 3) h2) hcube_each
  set A := ∏ p ∈ P, (((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2)
  have hA_nonneg : 0 ≤ A := Finset.prod_nonneg fun p hp => by
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show 5 ≤ p by have := (hP_spec p hp).2; omega)
    exact div_nonneg (by nlinarith) (by positivity)
  by_contra hge
  push Not at hge
  have hA3 : ε ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hε.le hge 3
  have h1 : ε ^ 3 * (2 * R) < A ^ 3 * ∏ p ∈ P, ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ))) := by
    calc ε ^ 3 * (2 * R) ≤ A ^ 3 * (2 * R) :=
          mul_le_mul_of_nonneg_right hA3 (by linarith)
      _ < A ^ 3 * ∏ p ∈ P, ((1 + 1 / (p : ℝ)) / (1 - 1 / (p : ℝ))) :=
          mul_lt_mul_of_pos_left hratio_gt (lt_of_lt_of_le (pow_pos hε 3) hA3)
  have h2 : 1 < ε ^ 3 * (2 * R) := by
    have hε3 : 0 < ε ^ 3 := pow_pos hε 3
    have : ε ^ 3 * (2 * R) = 2 + 2 * ε ^ 3 := by
      dsimp only [R]
      field_simp [hε3.ne']
    linarith
  linarith

end OEISA192628H2

theorem OMA.solution : OMA.R_oeis_a192628_R1.H2 := by
  unfold OMA.R_oeis_a192628_R1.H2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP_spec, hP_prod⟩ := OEISA192628H2.exists_prime_set_prod_lt (ε / 2) (by linarith)
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (hP_spec p hp).1
  set M := ∏ p ∈ P, p ^ 2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (M : ℝ)) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  rw [Real.dist_eq, sub_zero]
  have hnonneg : (0 : ℝ) ≤
      (Set.ncard {k : ℕ | k < N ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2} : ℝ) / (N : ℝ) := by
    positivity
  rw [abs_of_nonneg hnonneg]
  have hncard_le : Set.ncard {k : ℕ | k < N ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2} ≤
      ((Finset.range N).filter (OEISA192628H2.good P)).card := by
    have hsub : {k : ℕ | k < N ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2} ⊆
        (((Finset.range N).filter (OEISA192628H2.good P)) : Set ℕ) := by
      intro k hk
      rcases hk with ⟨hkN, a, b, hkab⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨hkN, fun p hp hpk => ?_⟩
      exact OEISA192628H2.dvd_sq_of_two_sq_add_sq (hP_spec p hp).1 (hP_spec p hp).2 hkab hpk
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset] at hle
  have hcard_R := OEISA192628H2.card_good_range_le P hP_prime N
  have hncard_R : (Set.ncard {k : ℕ | k < N ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2} : ℝ) ≤
      (N : ℝ) * (∏ p ∈ P, (((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2)) + (M : ℝ) := by
    have h1 : (Set.ncard {k : ℕ | k < N ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2} : ℝ) ≤
        (((Finset.range N).filter (OEISA192628H2.good P)).card : ℝ) := by exact_mod_cast hncard_le
    exact h1.trans hcard_R
  have hdiv_le :
      (Set.ncard {k : ℕ | k < N ∧ ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2} : ℝ) / (N : ℝ) ≤
      (∏ p ∈ P, (((p : ℝ) ^ 2 - (p : ℝ) + 1) / (p : ℝ) ^ 2)) + (M : ℝ) / (N : ℝ) := by
    rw [div_le_iff₀ hNR, add_mul, div_mul_cancel₀ _ hNR.ne']
    linarith
  have hMN : (M : ℝ) / (N : ℝ) < ε / 2 := by
    have hN0 : (2 * (M : ℝ)) / ε < (N : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((le_max_left N₀ 1).trans hN)
      linarith
    rw [div_lt_iff₀ hNR]
    have h1 : 2 * (M : ℝ) < (N : ℝ) * ε := by
      have := (div_lt_iff₀ hε).mp hN0
      linarith
    linarith
  linarith
