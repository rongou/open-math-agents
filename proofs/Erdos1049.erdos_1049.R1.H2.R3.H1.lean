import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R3

/-!
# Erdos1049.erdos_1049.R1.H2.R3.H1: rational moment kernel construction

For every `r ∈ (0, 1)` and `m : ℕ`, we construct an explicit degree-`≤ m` polynomial `P : ℚ[X]`
with `P.eval 1 = 1` and `M (P ^ 2) = r ^ ((m + 1) ^ 2) / (1 - r ^ ((m + 1) ^ 2))`, together with
`B : ℚ[X]` satisfying `(1 - X) * B + P ^ 2 = 1`.
-/

namespace OMA.P_Erdos1049_R1_H2_R3_H1

open Polynomial
open scoped BigOperators

noncomputable def vVal (r : ℚ) (m : ℕ) : ℚ :=
  r ^ ((m + 1) ^ 2) / (1 - r ^ ((m + 1) ^ 2))

private def tri (m : ℕ) : ℕ :=
  m * (m + 1) / 2

noncomputable def coeffC (r : ℚ) (m k : ℕ) : ℚ :=
  -vVal r m * r ^ (-(tri m : ℤ)) *
    (∏ j ∈ Finset.range (m + 1), (r ^ j - r ^ (-((k + 1 : ℕ) : ℤ)))) /
    (∏ i ∈ (Finset.range (m + 1)).erase k, (1 - r ^ ((i : ℤ) - k)))

noncomputable def polyP (r : ℚ) (m : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.monomial k (coeffC r m k)

noncomputable def polyA (r : ℚ) (m : ℕ) : ℚ[X] :=
  C (vVal r m + 1) * ∏ i ∈ Finset.range (m + 1), (1 - C (r ^ (i + 1)) * X) -
    C (vVal r m * r ^ (-(tri m : ℤ))) *
      ∏ j ∈ Finset.range (m + 1), (C (r ^ j) - X)

noncomputable def polyRHS (r : ℚ) (m : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    C (coeffC r m k) * ∏ i ∈ (Finset.range (m + 1)).erase k, (1 - C (r ^ (i + 1)) * X)

noncomputable def momentLM (r : ℚ) : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun k : ℕ => LinearMap.mulRight ℚ (r ^ (k + 1) / (1 - r ^ (k + 1))))

private lemma zpow_ne_one_of_ne_zero {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℤ} (hz : z ≠ 0) : r ^ z ≠ 1 := by
  simpa using (zpow_right_strictAnti₀ hr0 hr1).injective.ne hz

private lemma one_sub_pow_ne_zero {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    1 - r ^ (n + 1) ≠ 0 :=
  sub_ne_zero.mpr (pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero n)).ne'

private lemma one_sub_v_denom_ne_zero {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    1 - r ^ ((m + 1) ^ 2) ≠ 0 :=
  sub_ne_zero.mpr (pow_lt_one₀ hr0.le hr1 (by positivity)).ne'

private lemma vVal_add_one {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    vVal r m + 1 = 1 / (1 - r ^ ((m + 1) ^ 2)) := by
  have h := one_sub_v_denom_ne_zero hr0 hr1 m
  dsimp [vVal]
  field_simp
  ring

private lemma vVal_add_one_mul_pow {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    (vVal r m + 1) * r ^ ((m + 1) ^ 2) = vVal r m := by
  rw [vVal_add_one hr0 hr1 m]
  dsimp [vVal]
  ring

private lemma sum_range_id_eq (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), j = tri m := by
  rw [Finset.sum_range_id]
  simp [tri, Nat.mul_comm]

private lemma sum_range_succ_add_half (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), (i + 1)) + tri m = (m + 1) ^ 2 := by
  have hid : ∑ i ∈ Finset.range (m + 1), (i + 1) = tri m + (m + 1) := by
    rw [Finset.sum_add_distrib, sum_range_id_eq, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hdvd : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
  have htwo : tri m + tri m = m * (m + 1) := by
    have hmul := Nat.mul_div_cancel' hdvd
    dsimp [tri]
    omega
  rw [hid, add_right_comm, htwo]
  ring

private lemma polyA_natDegree_le {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    (polyA r m).natDegree ≤ m := by
  let P1 : ℚ[X] := ∏ i ∈ Finset.range (m + 1), (X - C ((r ^ (i + 1))⁻¹))
  let P2 : ℚ[X] := ∏ j ∈ Finset.range (m + 1), (X - C (r ^ j))
  have hP1_monic : P1.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hP2_monic : P2.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hP1_deg : P1.natDegree = m + 1 := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    calc
      ∑ i ∈ Finset.range (m + 1), (X - C ((r ^ (i + 1))⁻¹)).natDegree
          = ∑ _i ∈ Finset.range (m + 1), 1 :=
            Finset.sum_congr rfl (fun i _ => natDegree_X_sub_C _)
      _ = m + 1 := by simp
  have hP2_deg : P2.natDegree = m + 1 := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    calc
      ∑ j ∈ Finset.range (m + 1), (X - C (r ^ j)).natDegree
          = ∑ _j ∈ Finset.range (m + 1), 1 :=
            Finset.sum_congr rfl (fun j _ => natDegree_X_sub_C _)
      _ = m + 1 := by simp
  have hprod1 :
      ∏ i ∈ Finset.range (m + 1), (1 - C (r ^ (i + 1)) * X) =
        C (∏ i ∈ Finset.range (m + 1), (-(r ^ (i + 1)))) * P1 := by
    have hfac (i : ℕ) :
        (1 : ℚ[X]) - C (r ^ (i + 1)) * X = C (-(r ^ (i + 1))) * (X - C ((r ^ (i + 1))⁻¹)) := by
      have hne : r ^ (i + 1) ≠ 0 := pow_ne_zero _ hr0.ne'
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hne, map_neg, map_neg, map_one]
      ring
    calc
      ∏ i ∈ Finset.range (m + 1), (1 - C (r ^ (i + 1)) * X)
          = ∏ i ∈ Finset.range (m + 1), (C (-(r ^ (i + 1))) * (X - C ((r ^ (i + 1))⁻¹))) :=
            Finset.prod_congr rfl (fun i _ => hfac i)
      _ = (∏ i ∈ Finset.range (m + 1), C (-(r ^ (i + 1)))) * P1 := Finset.prod_mul_distrib
      _ = C (∏ i ∈ Finset.range (m + 1), (-(r ^ (i + 1)))) * P1 := by rw [← map_prod]
  have hprod2 :
      ∏ j ∈ Finset.range (m + 1), (C (r ^ j) - X) = C ((-1 : ℚ) ^ (m + 1)) * P2 := by
    have hfac (j : ℕ) : C (r ^ j) - X = C (-1 : ℚ) * (X - C (r ^ j)) := by
      rw [C_neg, map_one]
      ring
    calc
      ∏ j ∈ Finset.range (m + 1), (C (r ^ j) - X)
          = ∏ j ∈ Finset.range (m + 1), (C (-1 : ℚ) * (X - C (r ^ j))) :=
            Finset.prod_congr rfl (fun j _ => hfac j)
      _ = (∏ _j ∈ Finset.range (m + 1), C (-1 : ℚ)) * P2 := Finset.prod_mul_distrib
      _ = C ((-1 : ℚ) ^ (m + 1)) * P2 := by
        rw [Finset.prod_const, Finset.card_range, ← map_pow]
  have hlead_coeff :
      (vVal r m + 1) * (∏ i ∈ Finset.range (m + 1), (-(r ^ (i + 1)))) =
        vVal r m * r ^ (-(tri m : ℤ)) * (-1 : ℚ) ^ (m + 1) := by
    have hpow_prod :
        ∏ i ∈ Finset.range (m + 1), (-(r ^ (i + 1))) =
          (-1 : ℚ) ^ (m + 1) * r ^ (∑ i ∈ Finset.range (m + 1), (i + 1)) := by
      calc
        ∏ i ∈ Finset.range (m + 1), (-(r ^ (i + 1)))
            = ∏ i ∈ Finset.range (m + 1), ((-1 : ℚ) * r ^ (i + 1)) :=
              Finset.prod_congr rfl (fun i _ => by ring)
        _ = (∏ _i ∈ Finset.range (m + 1), (-1 : ℚ)) *
              (∏ i ∈ Finset.range (m + 1), r ^ (i + 1)) := Finset.prod_mul_distrib
        _ = (-1 : ℚ) ^ (m + 1) * r ^ (∑ i ∈ Finset.range (m + 1), (i + 1)) := by
          rw [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]
    have hexp :
        r ^ (∑ i ∈ Finset.range (m + 1), (i + 1)) =
          r ^ ((m + 1) ^ 2) * r ^ (-(tri m : ℤ)) := by
      rw [← zpow_natCast r (∑ i ∈ Finset.range (m + 1), (i + 1)), ← zpow_natCast r ((m + 1) ^ 2),
        ← zpow_add₀ hr0.ne']
      congr 1
      have hs := sum_range_succ_add_half m
      omega
    rw [hpow_prod, hexp]
    calc
      (vVal r m + 1) * ((-1 : ℚ) ^ (m + 1) * (r ^ ((m + 1) ^ 2) * r ^ (-(tri m : ℤ))))
          = (-1 : ℚ) ^ (m + 1) * ((vVal r m + 1) * r ^ ((m + 1) ^ 2)) *
              r ^ (-(tri m : ℤ)) := by ring
      _ = (-1 : ℚ) ^ (m + 1) * vVal r m * r ^ (-(tri m : ℤ)) := by
        rw [vVal_add_one_mul_pow hr0 hr1 m]
      _ = vVal r m * r ^ (-(tri m : ℤ)) * (-1 : ℚ) ^ (m + 1) := by ring
  let α : ℚ := vVal r m * r ^ (-(tri m : ℤ)) * (-1 : ℚ) ^ (m + 1)
  have hA_eq : polyA r m = C α * (P1 - P2) := by
    dsimp [polyA]
    rw [hprod1, hprod2, ← mul_assoc, ← C_mul, hlead_coeff, ← mul_assoc, ← C_mul]
    change C α * P1 - C α * P2 = C α * (P1 - P2)
    ring
  have hsub_le : (P1 - P2).natDegree ≤ m + 1 := by
    refine (natDegree_sub_le P1 P2).trans ?_
    rw [hP1_deg, hP2_deg, max_self]
  have hsub_coeff : (P1 - P2).coeff (m + 1) = 0 := by
    have hc1 : P1.coeff (m + 1) = 1 := by
      rw [← hP1_deg]
      exact hP1_monic.leadingCoeff
    have hc2 : P2.coeff (m + 1) = 1 := by
      rw [← hP2_deg]
      exact hP2_monic.leadingCoeff
    rw [coeff_sub, hc1, hc2, sub_self]
  have hsub_deg : (P1 - P2).natDegree ≤ m := by
    by_contra hlt
    have heq : (P1 - P2).natDegree = m + 1 := by omega
    have hlc : (P1 - P2).leadingCoeff = 0 := by
      rw [leadingCoeff, heq]
      exact hsub_coeff
    have hzero : P1 - P2 = 0 := leadingCoeff_eq_zero.mp hlc
    rw [hzero, natDegree_zero] at heq
    omega
  rw [hA_eq]
  exact (natDegree_C_mul_le α (P1 - P2)).trans hsub_deg

private lemma polyRHS_natDegree_le (r : ℚ) (m : ℕ) :
    (polyRHS r m).natDegree ≤ m := by
  dsimp [polyRHS]
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  refine (natDegree_C_mul_le _ _).trans ?_
  have hdeg1 (i : ℕ) : (1 - C (r ^ (i + 1)) * X).natDegree ≤ 1 := by
    refine (natDegree_sub_le (1 : ℚ[X]) (C (r ^ (i + 1)) * X)).trans ?_
    refine max_le (by simp) ?_
    exact (natDegree_C_mul_le _ _).trans (by simp)
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum (f := fun i => (1 - C (r ^ (i + 1)) * X).natDegree)
    (fun i _ => hdeg1 i)).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hk,
    Finset.card_range, Nat.add_sub_cancel]

private lemma polyA_eq_polyRHS {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    polyA r m = polyRHS r m := by
  have hdeg : (polyA r m - polyRHS r m).natDegree < Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]
    have hle : (polyA r m - polyRHS r m).natDegree ≤ m :=
      (natDegree_sub_le _ _).trans (max_le (polyA_natDegree_le hr0 hr1 m) (polyRHS_natDegree_le r m))
    omega
  let nodes : Fin (m + 1) → ℚ := fun k => r ^ (-((k.1 + 1 : ℕ) : ℤ))
  have hnodes_inj : Function.Injective nodes := by
    intro i j hij
    have hz : (-((i.1 + 1 : ℕ) : ℤ)) = -((j.1 + 1 : ℕ) : ℤ) :=
      (zpow_right_strictAnti₀ hr0 hr1).injective hij
    exact Fin.ext (by omega)
  have heval : ∀ k : Fin (m + 1), (polyA r m - polyRHS r m).eval (nodes k) = 0 := by
    intro k
    rw [eval_sub, sub_eq_zero]
    let t : ℚ := nodes k
    have hk_mem : k.1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr k.2
    have hcancel (n : ℕ) : r ^ (n + 1) * t = r ^ ((n : ℤ) - k.1) := by
      dsimp [t, nodes]
      rw [← zpow_natCast r (n + 1), ← zpow_add₀ hr0.ne']
      congr 1
      push_cast
      ring
    have hzero_k : 1 - r ^ (k.1 + 1) * t = 0 := by
      rw [hcancel k.1, sub_self, zpow_zero, sub_self]
    have hA_eval :
        (polyA r m).eval t =
          -vVal r m * r ^ (-(tri m : ℤ)) *
            ∏ j ∈ Finset.range (m + 1), (r ^ j - t) := by
      dsimp [polyA]
      rw [eval_sub, eval_mul, eval_C, eval_prod, eval_mul, eval_C, eval_prod]
      have hp0 : ∏ i ∈ Finset.range (m + 1), (1 - C (r ^ (i + 1)) * X).eval t = 0 := by
        refine Finset.prod_eq_zero hk_mem ?_
        simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
        exact hzero_k
      rw [hp0, mul_zero, zero_sub]
      simp only [eval_sub, eval_C, eval_X]
      ring
    have hRHS_eval :
        (polyRHS r m).eval t =
          coeffC r m k.1 * ∏ i ∈ (Finset.range (m + 1)).erase k.1, (1 - r ^ ((i : ℤ) - k.1)) := by
      dsimp [polyRHS]
      rw [eval_finsetSum]
      have hsingle :
          ∑ l ∈ Finset.range (m + 1),
              (C (coeffC r m l) * ∏ i ∈ (Finset.range (m + 1)).erase l, (1 - C (r ^ (i + 1)) * X)).eval t =
            (C (coeffC r m k.1) *
              ∏ i ∈ (Finset.range (m + 1)).erase k.1, (1 - C (r ^ (i + 1)) * X)).eval t := by
        refine Finset.sum_eq_single k.1 ?_ (fun hk' => absurd hk_mem hk')
        intro l hl hlk
        rw [eval_mul, eval_prod]
        have hp0 : ∏ i ∈ (Finset.range (m + 1)).erase l, (1 - C (r ^ (i + 1)) * X).eval t = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlk.symm, hk_mem⟩) ?_
          simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
          exact hzero_k
        rw [hp0, mul_zero]
      rw [hsingle, eval_mul, eval_C, eval_prod]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro i _
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      rw [hcancel i]
    have hden_ne :
        ∏ i ∈ (Finset.range (m + 1)).erase k.1, (1 - r ^ ((i : ℤ) - k.1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      have hik : i ≠ k.1 := (Finset.mem_erase.mp hi).1
      have hsub : (i : ℤ) - k.1 ≠ 0 := by omega
      exact sub_ne_zero.mpr (zpow_ne_one_of_ne_zero hr0 hr1 hsub).symm
    rw [hA_eval, hRHS_eval]
    dsimp [coeffC, t, nodes]
    rw [div_mul_cancel₀ _ hden_ne]
  exact sub_eq_zero.mp
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hnodes_inj heval hdeg)

private lemma sum_coeffC_eq_one {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), coeffC r m k = 1 := by
  have hev := congrArg (fun T : ℚ[X] => T.eval 0) (polyA_eq_polyRHS hr0 hr1 m)
  have hA0 : (polyA r m).eval 0 = 1 := by
    dsimp [polyA]
    rw [eval_sub, eval_mul, eval_C, eval_prod, eval_mul, eval_C, eval_prod]
    have hp1 : ∏ i ∈ Finset.range (m + 1), (1 - C (r ^ (i + 1)) * X).eval 0 = 1 := by
      refine Finset.prod_eq_one ?_
      intro i _
      simp
    have hp2 : ∏ j ∈ Finset.range (m + 1), (C (r ^ j) - X).eval 0 = r ^ tri m := by
      calc
        ∏ j ∈ Finset.range (m + 1), (C (r ^ j) - X).eval 0
            = ∏ j ∈ Finset.range (m + 1), r ^ j :=
              Finset.prod_congr rfl (fun j _ => by simp)
        _ = r ^ (∑ j ∈ Finset.range (m + 1), j) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = r ^ tri m := by rw [sum_range_id_eq]
    rw [hp1, hp2, mul_one, mul_assoc, ← zpow_natCast r (tri m), ← zpow_add₀ hr0.ne',
      neg_add_cancel, zpow_zero, mul_one]
    ring
  have hRHS0 : (polyRHS r m).eval 0 = ∑ k ∈ Finset.range (m + 1), coeffC r m k := by
    dsimp [polyRHS]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [eval_mul, eval_C, eval_prod]
    have hp : ∏ i ∈ (Finset.range (m + 1)).erase k, (1 - C (r ^ (i + 1)) * X).eval 0 = 1 := by
      refine Finset.prod_eq_one ?_
      intro i _
      simp
    rw [hp, mul_one]
  rw [hA0, hRHS0] at hev
  exact hev.symm

private lemma polyP_natDegree_le (r : ℚ) (m : ℕ) : (polyP r m).natDegree ≤ m := by
  dsimp [polyP]
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (natDegree_monomial_le _).trans hk_le

private lemma polyP_eval_one {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    (polyP r m).eval 1 = 1 := by
  dsimp [polyP]
  rw [eval_finsetSum]
  simpa [eval_monomial] using sum_coeffC_eq_one hr0 hr1 m

private lemma exists_polyB {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ∃ B : ℚ[X], (1 - X) * B + (polyP r m) ^ 2 = 1 := by
  have hroot : (1 - (polyP r m) ^ 2).IsRoot 1 := by
    rw [IsRoot, eval_sub, eval_one, eval_pow, polyP_eval_one hr0 hr1 m, one_pow, sub_self]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨-Q, ?_⟩
  have h1 : 1 - (polyP r m) ^ 2 = (1 - X) * (-Q) := by
    rw [hQ, map_one]
    ring
  rw [← h1]
  ring

private lemma momentLM_apply (r : ℚ) (T : ℚ[X]) :
    momentLM r T = ∑ k ∈ T.support, T.coeff k * (r ^ (k + 1) / (1 - r ^ (k + 1))) :=
  rfl

private lemma momentLM_monomial (r : ℚ) (n : ℕ) (a : ℚ) :
    momentLM r (Polynomial.monomial n a) = a * (r ^ (n + 1) / (1 - r ^ (n + 1))) := by
  change (Polynomial.monomial n a).sum (fun k c => c * (r ^ (k + 1) / (1 - r ^ (k + 1)))) = _
  exact Polynomial.sum_monomial_index a _ (zero_mul _)

private lemma moment_polyP_mul_X_pow {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ)
    {j : ℕ} (hj : j ∈ Finset.range (m + 1)) :
    momentLM r (polyP r m * X ^ j) = vVal r m := by
  have hev := congrArg (fun T : ℚ[X] => T.eval (r ^ j)) (polyA_eq_polyRHS hr0 hr1 m)
  have hAj :
      (polyA r m).eval (r ^ j) =
        (vVal r m + 1) * ∏ i ∈ Finset.range (m + 1), (1 - r ^ (i + j + 1)) := by
    dsimp [polyA]
    rw [eval_sub, eval_mul, eval_C, eval_prod, eval_mul, eval_C, eval_prod]
    have hp2 : ∏ l ∈ Finset.range (m + 1), (C (r ^ l) - X).eval (r ^ j) = 0 := by
      refine Finset.prod_eq_zero hj ?_
      simp
    rw [hp2, mul_zero, sub_zero]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [← pow_add, show i + 1 + j = i + j + 1 by omega]
  have hRHSj :
      (polyRHS r m).eval (r ^ j) =
        ∑ k ∈ Finset.range (m + 1),
          coeffC r m k * ∏ i ∈ (Finset.range (m + 1)).erase k, (1 - r ^ (i + j + 1)) := by
    dsimp [polyRHS]
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [eval_mul, eval_C, eval_prod]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [← pow_add, show i + 1 + j = i + j + 1 by omega]
  let D : ℚ := ∏ i ∈ Finset.range (m + 1), (1 - r ^ (i + j + 1))
  have hD_ne : D ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact one_sub_pow_ne_zero hr0 hr1 (i + j)
  have herase (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
      ∏ i ∈ (Finset.range (m + 1)).erase k, (1 - r ^ (i + j + 1)) = D / (1 - r ^ (k + j + 1)) := by
    have hmul := Finset.mul_prod_erase (Finset.range (m + 1))
      (fun i => 1 - r ^ (i + j + 1)) hk
    have hne := one_sub_pow_ne_zero hr0 hr1 (k + j)
    exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hmul)
  have hD_eq :
      D * (vVal r m + 1) =
        D * ∑ k ∈ Finset.range (m + 1), coeffC r m k / (1 - r ^ (k + j + 1)) := by
    calc
      D * (vVal r m + 1) = (polyA r m).eval (r ^ j) := by rw [hAj]; ring
      _ = (polyRHS r m).eval (r ^ j) := hev
      _ = ∑ k ∈ Finset.range (m + 1), coeffC r m k * (D / (1 - r ^ (k + j + 1))) := by
        rw [hRHSj]
        refine Finset.sum_congr rfl ?_
        intro k hk
        rw [herase k hk]
      _ = ∑ k ∈ Finset.range (m + 1), D * (coeffC r m k / (1 - r ^ (k + j + 1))) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        ring
      _ = D * ∑ k ∈ Finset.range (m + 1), coeffC r m k / (1 - r ^ (k + j + 1)) := by
        rw [Finset.mul_sum]
  have hsum_div :
      vVal r m + 1 = ∑ k ∈ Finset.range (m + 1), coeffC r m k / (1 - r ^ (k + j + 1)) :=
    mul_left_cancel₀ hD_ne hD_eq
  have hmoment :
      momentLM r (polyP r m * X ^ j) =
        ∑ k ∈ Finset.range (m + 1), coeffC r m k * (r ^ (k + j + 1) / (1 - r ^ (k + j + 1))) := by
    have hmul :
        polyP r m * X ^ j = ∑ k ∈ Finset.range (m + 1), Polynomial.monomial (k + j) (coeffC r m k) := by
      dsimp [polyP]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    rw [hmul, map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [momentLM_monomial]
  have hsplit :
      ∑ k ∈ Finset.range (m + 1), coeffC r m k / (1 - r ^ (k + j + 1)) =
        (∑ k ∈ Finset.range (m + 1), coeffC r m k) +
          ∑ k ∈ Finset.range (m + 1), coeffC r m k * (r ^ (k + j + 1) / (1 - r ^ (k + j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hne := one_sub_pow_ne_zero hr0 hr1 (k + j)
    field_simp
    ring
  rw [hsplit, sum_coeffC_eq_one hr0 hr1 m, ← hmoment] at hsum_div
  linarith

private lemma moment_polyP_sq {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    momentLM r ((polyP r m) ^ 2) = vVal r m := by
  have hsq :
      (polyP r m) ^ 2 =
        ∑ j ∈ Finset.range (m + 1), (coeffC r m j) • (polyP r m * X ^ j) := by
    rw [pow_two]
    conv_rhs =>
      arg 2
      ext j
      rw [smul_eq_C_mul]
    calc
      polyP r m * polyP r m
          = polyP r m * ∑ j ∈ Finset.range (m + 1), Polynomial.monomial j (coeffC r m j) := rfl
      _ = ∑ j ∈ Finset.range (m + 1), polyP r m * Polynomial.monomial j (coeffC r m j) :=
            Finset.mul_sum _ _ _
      _ = ∑ j ∈ Finset.range (m + 1), C (coeffC r m j) * (polyP r m * X ^ j) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← C_mul_X_pow_eq_monomial]
        ring
  rw [hsq, map_sum]
  calc
    ∑ j ∈ Finset.range (m + 1), momentLM r ((coeffC r m j) • (polyP r m * X ^ j))
        = ∑ j ∈ Finset.range (m + 1), coeffC r m j * momentLM r (polyP r m * X ^ j) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [LinearMap.map_smul, smul_eq_mul]
    _ = ∑ j ∈ Finset.range (m + 1), coeffC r m j * vVal r m := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [moment_polyP_mul_X_pow hr0 hr1 m hj]
    _ = (∑ j ∈ Finset.range (m + 1), coeffC r m j) * vVal r m := by rw [← Finset.sum_mul]
    _ = vVal r m := by rw [sum_coeffC_eq_one hr0 hr1 m, one_mul]

private lemma h1_proof : OMA.R_Erdos1049_erdos_1049_R1_H2_R3.H1 := by
  intro r hr0 hr1 m
  obtain ⟨B, hB⟩ := exists_polyB hr0 hr1 m
  refine ⟨polyP r m, B, polyP_natDegree_le r m, polyP_eval_one hr0 hr1 m, hB, ?_⟩
  change momentLM r ((polyP r m) ^ 2) = vVal r m
  exact moment_polyP_sq hr0 hr1 m

end OMA.P_Erdos1049_R1_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R3.H1 :=
  P_Erdos1049_R1_H2_R3_H1.h1_proof
