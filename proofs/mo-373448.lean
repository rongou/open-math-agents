import OMAStatements.S_mo_373448

open Polynomial IsLocalization

namespace OMA.Mo373448

noncomputable section

abbrev mod2 : Polynomial ℤ →+* Polynomial (ZMod 2) :=
  Polynomial.mapRingHom (Int.castRingHom (ZMod 2))

lemma mod2_C_two : mod2 (C (2 : ℤ)) = 0 := by
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
  change C ((2 : ℤ) : ZMod 2) = 0
  rw [h2, map_zero]

def S : Submonoid (Polynomial ℤ) where
  carrier := {Q : Polynomial ℤ | Q.coeff 0 ≠ 0 ∧ mod2 Q ≠ 0}
  one_mem' := by
    refine ⟨by simp, ?_⟩
    rw [map_one]
    exact one_ne_zero
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero]
      exact mul_ne_zero ha.1 hb.1
    · rw [map_mul]
      exact mul_ne_zero ha.2 hb.2

lemma S_le_nonZeroDivisors : S ≤ nonZeroDivisors (Polynomial ℤ) := by
  intro Q hQ
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  exact hQ.1 (by simp [h0])

abbrev R : Type := Localization S

instance : IsDomain R :=
  isDomain_localization S_le_nonZeroDivisors

lemma algebraMap_C_two : algebraMap (Polynomial ℤ) R (C (2 : ℤ)) = (2 : R) := by
  have hC : C (2 : ℤ) = (2 : Polynomial ℤ) := map_ofNat C 2
  rw [hC, map_ofNat]

lemma factor_X : ∀ (d : ℕ) (Q : Polynomial ℤ), Q ≠ 0 → Q.natDegree ≤ d →
    ∃ (b : ℕ) (Q1 : Polynomial ℤ), Q = X ^ b * Q1 ∧ Q1.coeff 0 ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro Q hQ hdeg
    refine ⟨0, Q, by simp, ?_⟩
    intro hc0
    apply hQ
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), hc0, map_zero]
  | succ d ih =>
    intro Q hQ hdeg
    by_cases hc0 : Q.coeff 0 = 0
    · have hdvd : (X : Polynomial ℤ) ∣ Q := Polynomial.X_dvd_iff.mpr hc0
      rcases hdvd with ⟨Q', hQ'⟩
      have hQ'_ne : Q' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ'
        exact hQ hQ'
      have hQ'_deg : Q'.natDegree ≤ d := by
        have hnd : Q.natDegree = Q'.natDegree + 1 := by
          rw [hQ', Polynomial.natDegree_X_mul hQ'_ne]
        omega
      rcases ih Q' hQ'_ne hQ'_deg with ⟨b, Q1, hQ1, hQ1_c0⟩
      refine ⟨b + 1, Q1, ?_, hQ1_c0⟩
      rw [hQ', hQ1, pow_succ', mul_assoc]
    · exact ⟨0, Q, by simp, hc0⟩

lemma mod2_eq_zero_iff_C_two_dvd (Q : Polynomial ℤ) :
    mod2 Q = 0 ↔ (C (2 : ℤ)) ∣ Q := by
  constructor
  · intro h0
    refine ⟨∑ k ∈ Q.support, C (Q.coeff k / 2) * X ^ k, ?_⟩
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    have hcn_mod : ((Q.coeff n : ℤ) : ZMod 2) = 0 := by
      have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff n) h0
      simpa [mod2] using this
    have h2dvd : (2 : ℤ) ∣ Q.coeff n :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (Q.coeff n) 2).mp hcn_mod
    by_cases hn : n ∈ Q.support
    · rw [Finset.sum_eq_single n]
      · rw [if_pos rfl]
        exact (Int.mul_ediv_cancel' h2dvd).symm
      · intro k _ hkn
        rw [if_neg (Ne.symm hkn)]
      · intro hnot
        exact absurd hn hnot
    · have hqn : Q.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      have hsum0 : ∑ k ∈ Q.support, (if n = k then Q.coeff k / 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnk : n ≠ k := fun h => hn (h ▸ hk)
        rw [if_neg hnk]
      rw [hsum0, mul_zero, hqn]
  · rintro ⟨Q', rfl⟩
    rw [map_mul, mod2_C_two, zero_mul]

lemma factor_two : ∀ (m : ℕ) (Q1 : Polynomial ℤ),
    Q1.coeff 0 ≠ 0 → (Q1.coeff 0).natAbs ≤ m →
    ∃ (a : ℕ) (Q0 : Polynomial ℤ), Q1 = C (2 : ℤ) ^ a * Q0 ∧ Q0 ∈ S := by
  intro m
  induction m with
  | zero =>
    intro Q1 hc0 hle
    exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle)) hc0
  | succ m ih =>
    intro Q1 hc0 hle
    by_cases hmod : mod2 Q1 = 0
    · rcases (mod2_eq_zero_iff_C_two_dvd Q1).mp hmod with ⟨Q2, hQ2⟩
      have hc0_eq : Q1.coeff 0 = 2 * Q2.coeff 0 := by
        rw [hQ2, Polynomial.coeff_C_mul]
      have hQ2_c0 : Q2.coeff 0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hc0_eq
        exact hc0 hc0_eq
      have hQ2_abs : (Q2.coeff 0).natAbs ≤ m := by
        have habs : (Q1.coeff 0).natAbs = 2 * (Q2.coeff 0).natAbs := by
          rw [hc0_eq, Int.natAbs_mul]
          rfl
        have hpos : 0 < (Q2.coeff 0).natAbs := Int.natAbs_pos.mpr hQ2_c0
        omega
      rcases ih Q2 hQ2_c0 hQ2_abs with ⟨a, Q0, hQ0, hQ0S⟩
      refine ⟨a + 1, Q0, ?_, hQ0S⟩
      rw [hQ2, hQ0, pow_succ', mul_assoc]
    · exact ⟨0, Q1, by simp, ⟨hc0, hmod⟩⟩

lemma factor_poly {Q : Polynomial ℤ} (hQ : Q ≠ 0) :
    ∃ (a b : ℕ) (Q0 : Polynomial ℤ), Q = C (2 : ℤ) ^ a * X ^ b * Q0 ∧ Q0 ∈ S := by
  rcases factor_X Q.natDegree Q hQ le_rfl with ⟨b, Q1, hQ1, hQ1_c0⟩
  rcases factor_two (Q1.coeff 0).natAbs Q1 hQ1_c0 le_rfl with ⟨a, Q0, hQ0, hQ0S⟩
  refine ⟨a, b, Q0, ?_, hQ0S⟩
  rw [hQ1, hQ0]
  ring

abbrev xR : R := algebraMap (Polynomial ℤ) R X

lemma factor_R {r : R} (hr : r ≠ 0) :
    ∃ (a b : ℕ) (u : Rˣ), r = (u : R) * (2 : R) ^ a * xR ^ b := by
  rcases mk'_surjective S r with ⟨⟨Q, s⟩, hr_mk⟩
  dsimp only at hr_mk
  subst hr_mk
  have hQ : Q ≠ 0 := by
    intro h0
    apply hr
    rw [h0, mk'_zero]
  rcases factor_poly hQ with ⟨a, b, Q0, hQ_eq, hQ0S⟩
  let u : Rˣ :=
    { val := mk' R Q0 s
      inv := mk' R (s : Polynomial ℤ) ⟨Q0, hQ0S⟩
      val_inv := by
        rw [← mk'_mul]
        have hnum : Q0 * (s : Polynomial ℤ) = ((s * ⟨Q0, hQ0S⟩ : S) : Polynomial ℤ) := mul_comm _ _
        rw [hnum]
        exact mk'_self' R
      inv_val := by
        rw [← mk'_mul]
        have hnum : (s : Polynomial ℤ) * Q0 = ((⟨Q0, hQ0S⟩ * s : S) : Polynomial ℤ) := mul_comm _ _
        rw [hnum]
        exact mk'_self' R }
  refine ⟨a, b, u, ?_⟩
  have hmul :
      mk' R (Q0 * (C (2 : ℤ) ^ a * X ^ b)) s =
        mk' R Q0 s * algebraMap (Polynomial ℤ) R (C (2 : ℤ) ^ a * X ^ b) := by
    rw [← mk'_one (M := S) R (C (2 : ℤ) ^ a * X ^ b), ← mk'_mul]
    simp
  calc
    mk' R Q s
        = mk' R (Q0 * (C (2 : ℤ) ^ a * X ^ b)) s := by
          rw [hQ_eq]
          congr 1
          ring
    _ = mk' R Q0 s * algebraMap (Polynomial ℤ) R (C (2 : ℤ) ^ a * X ^ b) := hmul
    _ = (u : R) * (2 : R) ^ a * xR ^ b := by
          rw [map_mul, map_pow, map_pow, algebraMap_C_two]
          dsimp only [u, xR]
          ring

lemma poly_two_pow_add_X_pow_mem_S {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) :
    C (2 : ℤ) ^ d2 + X ^ d1 ∈ S := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.coeff_add, ← map_pow, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow,
      if_neg (Nat.ne_of_lt hd1), add_zero]
    positivity
  · intro h0
    have hcoeff := congrArg (fun p : Polynomial (ZMod 2) => p.coeff d1) h0
    have hC2 : mod2 (C (2 : ℤ) ^ d2) = 0 := by
      rw [map_pow, mod2_C_two, zero_pow (Nat.ne_of_gt hd2)]
    rw [map_add, hC2, zero_add] at hcoeff
    have hXd1 : mod2 (X ^ d1) = (X : Polynomial (ZMod 2)) ^ d1 := by
      simp [mod2]
    rw [hXd1, Polynomial.coeff_X_pow_self, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff

instance : IsPrincipalIdealRing R := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hbot : I = ⊥
  · refine ⟨0, ?_⟩
    simp [hbot]
  · have hne : ∃ r ∈ I, r ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext r
      simp only [Submodule.mem_bot]
      exact ⟨fun hr => hall r hr, fun hr => hr ▸ I.zero_mem⟩
    rcases hne with ⟨r0, hr0I, hr0_ne⟩
    rcases factor_R hr0_ne with ⟨a_init, b_init, u_init, hr0_eq⟩
    have hinit_mem : (2 : R) ^ a_init * xR ^ b_init ∈ I := by
      have heq : (2 : R) ^ a_init * xR ^ b_init = ((u_init⁻¹ : Rˣ) : R) * r0 := by
        rw [hr0_eq]
        calc
          (2 : R) ^ a_init * xR ^ b_init
              = (((u_init⁻¹ : Rˣ) : R) * (u_init : R)) * ((2 : R) ^ a_init * xR ^ b_init) := by
                rw [Units.inv_mul, one_mul]
          _ = ((u_init⁻¹ : Rˣ) : R) * ((u_init : R) * (2 : R) ^ a_init * xR ^ b_init) := by ring
      rw [heq]
      exact I.mul_mem_left _ hr0I
    have hex_a : ∃ a : ℕ, ∃ b : ℕ, (2 : R) ^ a * xR ^ b ∈ I := ⟨a_init, b_init, hinit_mem⟩
    have hex_b : ∃ b : ℕ, ∃ a : ℕ, (2 : R) ^ a * xR ^ b ∈ I := ⟨b_init, a_init, hinit_mem⟩
    let a0 : ℕ := Nat.find hex_a
    let b0 : ℕ := Nat.find hex_b
    rcases Nat.find_spec hex_a with ⟨b1, hb1_mem⟩
    rcases Nat.find_spec hex_b with ⟨a1, ha1_mem⟩
    have ha0_le : ∀ a b, (2 : R) ^ a * xR ^ b ∈ I → a0 ≤ a :=
      fun a b hmem => Nat.find_min' hex_a ⟨b, hmem⟩
    have hb0_le : ∀ a b, (2 : R) ^ a * xR ^ b ∈ I → b0 ≤ b :=
      fun a b hmem => Nat.find_min' hex_b ⟨a, hmem⟩
    have hgen_mem : (2 : R) ^ a0 * xR ^ b0 ∈ I := by
      have ha_le : a0 ≤ a1 := ha0_le a1 b0 ha1_mem
      have hb_le : b0 ≤ b1 := hb0_le a0 b1 hb1_mem
      by_cases ha_eq : a0 = a1
      · rwa [ha_eq]
      · by_cases hb_eq : b0 = b1
        · rwa [hb_eq]
        · have hd1 : 0 < b1 - b0 := by omega
          have hd2 : 0 < a1 - a0 := by omega
          have hQ_mem : C (2 : ℤ) ^ (a1 - a0) + X ^ (b1 - b0) ∈ S :=
            poly_two_pow_add_X_pow_mem_S hd1 hd2
          have hsum_mem : (2 : R) ^ a1 * xR ^ b0 + (2 : R) ^ a0 * xR ^ b1 ∈ I :=
            I.add_mem ha1_mem hb1_mem
          have hfac :
              (2 : R) ^ a1 * xR ^ b0 + (2 : R) ^ a0 * xR ^ b1 =
              algebraMap (Polynomial ℤ) R (C (2 : ℤ) ^ (a1 - a0) + X ^ (b1 - b0)) *
                ((2 : R) ^ a0 * xR ^ b0) := by
            rw [map_add, map_pow, map_pow, algebraMap_C_two]
            have ha1_eq : (2 : R) ^ a1 = (2 : R) ^ (a1 - a0) * (2 : R) ^ a0 := by
              rw [← pow_add, Nat.sub_add_cancel ha_le]
            have hb1_eq : xR ^ b1 = xR ^ (b1 - b0) * xR ^ b0 := by
              rw [← pow_add, Nat.sub_add_cancel hb_le]
            rw [ha1_eq, hb1_eq]
            dsimp only [xR]
            ring
          rw [hfac] at hsum_mem
          rcases map_units R ⟨C (2 : ℤ) ^ (a1 - a0) + X ^ (b1 - b0), hQ_mem⟩ with
            ⟨w, hw⟩
          have hmul : ((w⁻¹ : Rˣ) : R) * ((w : R) * ((2 : R) ^ a0 * xR ^ b0)) ∈ I := by
            rw [hw]
            exact I.mul_mem_left _ hsum_mem
          rwa [← mul_assoc, Units.inv_mul, one_mul] at hmul
    refine ⟨(2 : R) ^ a0 * xR ^ b0, le_antisymm ?_ ?_⟩
    · intro r hrI
      rw [Ideal.mem_span_singleton]
      by_cases hr0 : r = 0
      · rw [hr0]
        exact dvd_zero _
      · rcases factor_R hr0 with ⟨a, b, u, hr_eq⟩
        have h2x_mem : (2 : R) ^ a * xR ^ b ∈ I := by
          have heq : (2 : R) ^ a * xR ^ b = ((u⁻¹ : Rˣ) : R) * r := by
            rw [hr_eq]
            calc
              (2 : R) ^ a * xR ^ b
                  = (((u⁻¹ : Rˣ) : R) * (u : R)) * ((2 : R) ^ a * xR ^ b) := by
                    rw [Units.inv_mul, one_mul]
              _ = ((u⁻¹ : Rˣ) : R) * ((u : R) * (2 : R) ^ a * xR ^ b) := by ring
          rw [heq]
          exact I.mul_mem_left _ hrI
        have ha : a0 ≤ a := ha0_le a b h2x_mem
        have hb : b0 ≤ b := hb0_le a b h2x_mem
        refine ⟨(u : R) * (2 : R) ^ (a - a0) * xR ^ (b - b0), ?_⟩
        rw [hr_eq]
        have ha_eq : (2 : R) ^ a = (2 : R) ^ a0 * (2 : R) ^ (a - a0) := by
          rw [← pow_add, Nat.add_sub_cancel' ha]
        have hb_eq : xR ^ b = xR ^ b0 * xR ^ (b - b0) := by
          rw [← pow_add, Nat.add_sub_cancel' hb]
        rw [ha_eq, hb_eq]
        ring
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hgen_mem

abbrev J : Ideal R := Ideal.span {xR}

abbrev M : Type := R ⧸ J

lemma one_not_mem_J : (1 : R) ∉ J := by
  intro h1
  rw [Ideal.mem_span_singleton] at h1
  rcases h1 with ⟨r, hr⟩
  rcases mk'_surjective S r with ⟨⟨Q, s⟩, rfl⟩
  dsimp only at hr
  have hmul : algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) =
      algebraMap (Polynomial ℤ) R (X * Q) := by
    have h1' : (1 : R) * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) =
        xR * mk' R Q s * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) :=
      congrArg (· * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ)) hr
    rw [one_mul, mul_assoc, mk'_spec R Q s, ← map_mul] at h1'
    exact h1'
  have hinj : Function.Injective (algebraMap (Polynomial ℤ) R) :=
    IsLocalization.injective R S_le_nonZeroDivisors
  have heq : (s : Polynomial ℤ) = X * Q := hinj hmul
  have hc0 : (s : Polynomial ℤ).coeff 0 = 0 := by
    rw [heq, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
  exact s.2.1 hc0

lemma C_add_X_mem_S {n : ℤ} (hn : n ≠ 0) : C n + X ∈ S := by
  refine ⟨?_, ?_⟩
  · simp [hn]
  · intro h0
    have hc1 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h0
    have hmap : mod2 (C n + X) = C ((n : ZMod 2)) + X := by
      simp [mod2]
    rw [hmap, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0),
      zero_add, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc1
    exact one_ne_zero hc1

lemma exists_divisible_in_M :
    ∃ x : M, x ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → ∃ y : M, n • y = x := by
  refine ⟨Ideal.Quotient.mk J 1, ?_, ?_⟩
  · intro h0
    exact one_not_mem_J (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  · intro n hn
    let s : S := ⟨C n + X, C_add_X_mem_S hn⟩
    refine ⟨Ideal.Quotient.mk J (mk' R 1 s), ?_⟩
    rw [← map_zsmul, zsmul_eq_mul]
    rw [Ideal.Quotient.eq]
    rw [Ideal.mem_span_singleton]
    refine ⟨-mk' R 1 s, ?_⟩
    have hns : ((n : R) * mk' R 1 s - 1) * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) =
        (xR * -mk' R 1 s) * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) := by
      have hn_alg : (n : R) = algebraMap (Polynomial ℤ) R (C n) := by simp
      have hspec : mk' R 1 s * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) = 1 := by
        rw [mk'_spec R 1 s, map_one]
      have hs : algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) = (n : R) + xR := by
        change algebraMap (Polynomial ℤ) R (C n + X) = (n : R) + xR
        rw [map_add, ← hn_alg]
      calc
        ((n : R) * mk' R 1 s - 1) * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ)
            = (n : R) * (mk' R 1 s * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ)) -
                algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) := by ring
        _ = (n : R) * 1 - ((n : R) + xR) := by rw [hspec, hs]
        _ = -xR * 1 := by ring
        _ = -xR * (mk' R 1 s * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ)) := by
              rw [hspec]
        _ = (xR * -mk' R 1 s) * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) := by
              ring
    have hs_ne : algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) ≠ 0 := by
      intro h0
      have hinj : Function.Injective (algebraMap (Polynomial ℤ) R) :=
        IsLocalization.injective R S_le_nonZeroDivisors
      have hs0 : (s : Polynomial ℤ) = 0 := hinj (h0.trans (map_zero _).symm)
      exact s.2.1 (by simp [hs0])
    exact mul_right_cancel₀ hs_ne hns

lemma no_divisible_in_R :
    ¬ ∃ r : R, r ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → ∃ s : R, n • s = r := by
  rintro ⟨r, hr_ne, hdiv⟩
  rcases factor_R hr_ne with ⟨a, b, u, hr_eq⟩
  have hn_ne : ((2 : ℤ) ^ (a + 1)) ≠ 0 := by positivity
  rcases hdiv ((2 : ℤ) ^ (a + 1)) hn_ne with ⟨t, ht⟩
  rw [zsmul_eq_mul] at ht
  rcases mk'_surjective S t with ⟨⟨P, s⟩, ht_mk⟩
  dsimp only at ht_mk
  subst ht_mk
  rcases mk'_surjective S (u : R) with ⟨⟨Q, sQ⟩, huQ⟩
  dsimp only at huQ
  have hQ_mem : mod2 Q ≠ 0 := by
    intro hQ0
    have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
    rcases mk'_surjective S ((u⁻¹ : Rˣ) : R) with ⟨⟨Q', sQ'⟩, huQ'⟩
    dsimp only at huQ'
    rw [← huQ, ← huQ', ← mk'_mul] at hmul
    have hinj : Function.Injective (algebraMap (Polynomial ℤ) R) :=
      IsLocalization.injective R S_le_nonZeroDivisors
    have heq1 : algebraMap (Polynomial ℤ) R (Q * Q') =
        algebraMap (Polynomial ℤ) R ((sQ * sQ' : S) : Polynomial ℤ) := by
      have hspec := mk'_spec R (Q * Q') (sQ * sQ')
      rw [hmul, one_mul] at hspec
      exact hspec.symm
    have hpoly : Q * Q' = (sQ : Polynomial ℤ) * (sQ' : Polynomial ℤ) := hinj heq1
    have hmod : mod2 (Q * Q') = mod2 ((sQ : Polynomial ℤ) * (sQ' : Polynomial ℤ)) :=
      congrArg mod2 hpoly
    rw [map_mul, hQ0, zero_mul, map_mul] at hmod
    exact mul_ne_zero sQ.2.2 sQ'.2.2 hmod.symm
  have hclear :
      algebraMap (Polynomial ℤ) R (C (2 : ℤ) ^ (a + 1) * P * (sQ : Polynomial ℤ)) =
      algebraMap (Polynomial ℤ) R (Q * C (2 : ℤ) ^ a * X ^ b * (s : Polynomial ℤ)) := by
    have hlhs :
        algebraMap (Polynomial ℤ) R (C (2 : ℤ) ^ (a + 1) * P * (sQ : Polynomial ℤ)) =
        (((2 : ℤ) ^ (a + 1) : ℤ) : R) * mk' R P s *
          algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) *
          algebraMap (Polynomial ℤ) R (sQ : Polynomial ℤ) := by
      rw [map_mul, map_mul, map_pow, algebraMap_C_two]
      rw [mul_assoc (((2 : ℤ) ^ (a + 1) : ℤ) : R), mk'_spec R P s]
      push_cast
      ring
    have hrhs :
        algebraMap (Polynomial ℤ) R (Q * C (2 : ℤ) ^ a * X ^ b * (s : Polynomial ℤ)) =
        r * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) *
          algebraMap (Polynomial ℤ) R (sQ : Polynomial ℤ) := by
      rw [hr_eq, ← huQ, map_mul, map_mul, map_mul, map_pow, map_pow, algebraMap_C_two]
      have hspecQ := mk'_spec R Q sQ
      calc
        algebraMap (Polynomial ℤ) R Q * (2 : R) ^ a * xR ^ b *
            algebraMap (Polynomial ℤ) R (s : Polynomial ℤ)
            = (mk' R Q sQ * algebraMap (Polynomial ℤ) R (sQ : Polynomial ℤ)) *
                (2 : R) ^ a * xR ^ b * algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) := by
              rw [hspecQ]
        _ = mk' R Q sQ * (2 : R) ^ a * xR ^ b *
              algebraMap (Polynomial ℤ) R (s : Polynomial ℤ) *
              algebraMap (Polynomial ℤ) R (sQ : Polynomial ℤ) := by ring
    rw [hlhs, hrhs, ht]
  have hinj : Function.Injective (algebraMap (Polynomial ℤ) R) :=
    IsLocalization.injective R S_le_nonZeroDivisors
  have hpoly : C (2 : ℤ) ^ (a + 1) * P * (sQ : Polynomial ℤ) =
      Q * C (2 : ℤ) ^ a * X ^ b * (s : Polynomial ℤ) := hinj hclear
  have hpoly2 : C (2 : ℤ) ^ a * (C (2 : ℤ) * P * (sQ : Polynomial ℤ)) =
      C (2 : ℤ) ^ a * (Q * X ^ b * (s : Polynomial ℤ)) := by
    calc
      C (2 : ℤ) ^ a * (C (2 : ℤ) * P * (sQ : Polynomial ℤ))
          = C (2 : ℤ) ^ (a + 1) * P * (sQ : Polynomial ℤ) := by
            rw [pow_succ]
            ring
      _ = Q * C (2 : ℤ) ^ a * X ^ b * (s : Polynomial ℤ) := hpoly
      _ = C (2 : ℤ) ^ a * (Q * X ^ b * (s : Polynomial ℤ)) := by ring
  have hC2a_ne : (C (2 : ℤ) : Polynomial ℤ) ^ a ≠ 0 := by
    apply pow_ne_zero
    simp
  have hcancel : C (2 : ℤ) * P * (sQ : Polynomial ℤ) = Q * X ^ b * (s : Polynomial ℤ) :=
    mul_left_cancel₀ hC2a_ne hpoly2
  have hmod : mod2 (C (2 : ℤ) * P * (sQ : Polynomial ℤ)) =
      mod2 (Q * X ^ b * (s : Polynomial ℤ)) := congrArg mod2 hcancel
  have hlhs0 : mod2 (C (2 : ℤ) * P * (sQ : Polynomial ℤ)) = 0 := by
    rw [map_mul, map_mul, mod2_C_two, zero_mul, zero_mul]
  rw [hlhs0, map_mul, map_mul, map_pow] at hmod
  have hX_ne : (mod2 X) ^ b ≠ 0 := by
    have hX : mod2 X = (X : Polynomial (ZMod 2)) := by simp [mod2]
    rw [hX]
    exact pow_ne_zero b Polynomial.X_ne_zero
  exact mul_ne_zero (mul_ne_zero hQ_mem hX_ne) s.2.2 hmod.symm

end

end OMA.Mo373448

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373448.main) := by
  intro hmain
  have hfin : Module.Finite OMA.Mo373448.R OMA.Mo373448.M :=
    Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ OMA.Mo373448.R OMA.Mo373448.J).toLinearMap
      Ideal.Quotient.mk_surjective
  exact OMA.Mo373448.no_divisible_in_R
    (hmain OMA.Mo373448.R OMA.Mo373448.M OMA.Mo373448.exists_divisible_in_M)

