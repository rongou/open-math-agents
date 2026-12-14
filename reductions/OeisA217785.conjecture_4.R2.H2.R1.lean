import OMAReductions.R_OeisA217785_conjecture_4_R2
import Mathlib

/- Reduction of OeisA217785.conjecture_4.R2.H2
Credit: @Eloitor

For n = 2m the sign character on the roots is governed by the square
class of (-1)^m (m+1). The computation uses all roots in a splitting
field, without assuming rational irreducibility.

Degrees four and six have explicit finite-field certificates. For n+2 = 2p
with p prime at least five, we prove the Galois group is the full symmetric
group. Two odd multiplicities force rational irreducibility, wild inertia
supplies a p-cycle, and a commutator moving at most four points yields
alternating containment. The general sign computation then gives symmetry.

The two group hypotheses at the end only concern the remaining degrees.
Full-cycle specialization is the same input as in the first reduction tree.
-/

namespace OMA.R_OeisA217785_conjecture_4_R2_H2_R1

open Polynomial OeisA217785 Finset Equiv Equiv.Perm MulAction
open private series_sparse series_at_one series_coeff series_degree_le series_derivative_at_root
  from OMAReductions.R_OeisA217785_conjecture_4_R2

lemma square_class (m : ℕ) (hm : 2 ≤ m) :
    IsSquare ((-1 : ℚ)^m * (m + 1)) ↔ ∃ k : ℕ, 0 < k ∧ 2*m = 8*k*(k+1) := by
  constructor
  · intro hs
    rcases Nat.even_or_odd m with he | ho
    · rw [he.neg_one_pow, one_mul, ← Nat.cast_succ, Rat.isSquare_natCast_iff] at hs
      obtain ⟨r, hr⟩ := hs
      have hodd : Odd (r * r) := by rw [← hr]; exact he.add_one
      obtain ⟨k, rfl⟩ := (Nat.odd_mul.mp hodd).1
      refine ⟨k, ?_, ?_⟩
      · by_contra! h
        have : k = 0 := by omega
        simp [this] at hr
        omega
      · nlinarith
    · rw [ho.neg_one_pow, neg_one_mul] at hs
      obtain ⟨r, hr⟩ := hs
      nlinarith [sq_nonneg r, Nat.cast_nonneg (α := ℚ) m]
  · rintro ⟨k, _, hk⟩
    have hm' : m = 2 * (2*k*(k+1)) := by nlinarith
    rw [hm', (even_two_mul _).neg_one_pow]
    refine ⟨2 * k + 1, ?_⟩
    push_cast
    ring

lemma series_degree (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ((polyS n).map (Int.castRingHom K)).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (series_degree_le K n)
  rw [series_coeff, if_pos le_rfl]
  exact_mod_cast (Nat.succ_ne_zero n)

lemma series_separable (n : ℕ) : ((polyS n).map (Int.castRingHom ℚ)).Separable := by
  rw [Polynomial.separable_def]
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr
  intro r
  by_contra! h
  obtain ⟨hr, hd⟩ := h
  have h0 : r ≠ 0 := by
    rintro rfl
    rw [← eval_map_algebraMap, Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ),
      ← coeff_zero_eq_eval_zero, series_coeff, if_pos (Nat.zero_le _)] at hr
    simp at hr
  have h1 : r ≠ 1 := by
    rintro rfl
    rw [← eval_map_algebraMap, Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at hr
    have he := series_at_one ℂ n
    rw [hr, mul_zero] at he
    exact (by exact_mod_cast (Nat.mul_ne_zero (Nat.succ_ne_zero n) (Nat.succ_ne_zero (n+1))) :
      ((n : ℂ)+1) * (n+2) ≠ 0) he.symm
  have e := series_derivative_at_root hr
  rw [hd, mul_zero] at e
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr (by positivity))
    (pow_ne_zero _ h0)) (sub_ne_zero.mpr h1) e.symm

/-- Pair opposite differences in the derivative product. -/
lemma difference_product {K : Type*} [Field K] {n m : ℕ} (hn : n = 2*m) (hn0 : 0 < n)
    (r : Fin n → K) :
    (∏ i, ∏ j ∈ univ.erase i, (r i - r j)) =
      (-1 : K)^m * (Matrix.vandermonde r).det^2 := by
  have : NeZero n := ⟨hn0.ne'⟩
  have hcard : (∑ i : Fin n, #(Ioi i)) = n * (n-1) / 2 := by
    rw [← sum_range_id, sum_range]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    rw [Fin.card_Ioi]
    change n - 1 - i.val = n - (i.val + 1)
    omega
  have hsign : (-1 : K) ^ (n * (n-1) / 2) = (-1 : K)^m := by
    have h : n * (n-1) / 2 = (n-1)*m := by
      rw [mul_comm n, hn, ← mul_assoc, mul_comm _ 2, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    rw [h, pow_mul, (show Odd (n-1) from Nat.odd_iff.mpr (by omega)).neg_one_pow]
  have h := prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => r j - r i)
  simp only [compl_singleton] at h
  rw [← h, Matrix.det_vandermonde]
  simp_rw [show ∀ i j, (r i - r j) * (r j - r i) = -((r j - r i)^2) by intros; ring,
    prod_neg, prod_mul_distrib, prod_pow, prod_pow_eq_pow_sum, hcard, hsign]

lemma series_factor {K : Type*} [Field K] [CharZero K] {n : ℕ} (r : Fin n → K)
    (hi : Function.Injective r)
    (hr : ∀ i, ((polyS n).map (Int.castRingHom K)).eval (r i) = 0) :
    (polyS n).map (Int.castRingHom K) = C ((n : K) + 1) * ∏ i, (X - C (r i)) := by
  let f := (polyS n).map (Int.castRingHom K)
  have hl : f.leadingCoeff = n + (1 : K) := by
    simp only [f, Polynomial.leadingCoeff, series_degree, series_coeff, le_refl, if_true]
  have ha : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd : (∏ i, (X - C (r i))) ∣ f := by
    refine prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hi.ne hij)))
    · intro i _
      exact dvd_iff_isRoot.mpr (hr i)
  have hm : (C ((n : K) + 1)⁻¹ * f).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, hl, inv_mul_cancel₀ ha]
  have hp := monic_prod_of_monic univ (fun i => X - C (r i)) (fun i _ => monic_X_sub_C _)
  have he := eq_of_monic_of_dvd_of_natDegree_le hp hm (dvd_mul_of_dvd_right hd _) (by
    rw [natDegree_C_mul (inv_ne_zero ha), natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp [f, series_degree])
  rw [← he, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]

lemma determinant_identity {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (hn : n = 2*m) (hn0 : 0 < n) (r : Fin n → K)
    (hi : Function.Injective r)
    (hr : ∀ i, ((polyS n).map (Int.castRingHom K)).eval (r i) = 0) :
    ((-1 : K)^m * (m + 1)) * (Matrix.vandermonde r).det^2 =
      (((n : K) + 2) / ((n : K) + 1))^n := by
  let f := (polyS n).map (Int.castRingHom K)
  let a := (n : K) + 1
  let b := (n : K) + 2
  have ha : a ≠ 0 := by unfold a; exact_mod_cast Nat.succ_ne_zero n
  have hb : b ≠ 0 := by unfold b; exact_mod_cast Nat.succ_ne_zero (n+1)
  have he : Even n := hn ▸ even_two_mul m
  have hf : f = C a * ∏ i, (X - C (r i)) := series_factor r hi hr
  have h1 : 2 * f.eval 1 = a * b := series_at_one K n
  have prod0 : (∏ i, r i) = a⁻¹ := by
    have e : f.eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, show f = (polyS n).map (Int.castRingHom K) from rfl, series_coeff, if_pos (Nat.zero_le _)]
      simp
    rw [hf, eval_mul, eval_C, eval_prod] at e
    simp only [eval_sub, eval_X, eval_C, zero_sub, prod_neg, card_univ, Fintype.card_fin,
      he.neg_one_pow, one_mul] at e
    exact eq_inv_of_mul_eq_one_right e
  have prod1 : (∏ i, (r i - 1)) = (m : K) + 1 := by
    have e := h1
    rw [hf, eval_mul, eval_C, eval_prod] at e
    simp only [eval_sub, eval_X, eval_C, show ∀ x : K, 1 - x = -(x - 1) by intro x; ring,
      prod_neg, card_univ, Fintype.card_fin, he.neg_one_pow, one_mul] at e
    have eb : b = 2 * ((m : K) + 1) := by unfold b; rw [hn]; push_cast; ring
    rw [eb] at e
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) ha)
    linear_combination e
  have hstep (i : Fin n) : (r i - 1) * (∏ j ∈ univ.erase i, (r i - r j)) = b * r i ^ n := by
    have hne : r i - 1 ≠ 0 := by
      intro e
      have h := hr i
      rw [sub_eq_zero.mp e] at h
      exact mul_ne_zero ha hb (by rw [← h1, show f.eval 1 = 0 from h, mul_zero])
    have hd : f.derivative.eval (r i) = a * ∏ j ∈ univ.erase i, (r i - r j) := by
      rw [hf, derivative_C_mul, eval_mul, eval_C, ← mul_prod_erase univ
        (fun j => X - C (r j)) (mem_univ i), derivative_mul]
      simp [eval_prod]
    have hroot : aeval (r i) f = 0 := by rw [coe_aeval_eq_eval]; exact hr i
    have e := series_derivative_at_root (n := n) (K := K) hroot
    rw [coe_aeval_eq_eval, Algebra.algebraMap_self_apply] at e
    change (r i - 1)^2 * f.derivative.eval (r i) = a*b*r i^n*(r i-1) at e
    rw [hd] at e
    apply mul_left_cancel₀ (mul_ne_zero ha hne)
    linear_combination e
  have e := prod_congr (s₁ := univ) rfl (fun i _ => hstep i)
  rw [prod_mul_distrib, prod1, difference_product hn hn0, prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, prod_pow, prod0, ← mul_pow, ← div_eq_mul_inv] at e
  linear_combination e
open scoped Classical

lemma fixed_det (f : ℚ[X]) (hs : f.Separable)
    (h : (toPermHom f.Gal (f.rootSet f.SplittingField)).range ≤
      alternatingGroup (f.rootSet f.SplittingField))
    {n : ℕ} (e : Fin n ≃ f.rootSet f.SplittingField) :
    ∃ t : ℚ, algebraMap ℚ f.SplittingField t =
      (Matrix.vandermonde fun i => (e i : f.SplittingField)).det := by
  let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
  let : IsGalois ℚ f.SplittingField :=
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  apply IntermediateField.mem_bot.mp
  apply (IsGalois.mem_bot_iff_fixed _).mpr
  intro σ
  let π := toPermHom f.Gal (f.rootSet f.SplittingField) σ
  let τ := e.symm.permCongr π
  have ht : sign τ = 1 := (sign_permCongr e.symm π).trans (mem_alternatingGroup.mp (h ⟨σ,rfl⟩))
  let r (i : Fin n) := (e i : f.SplittingField)
  have he (i : Fin n) : σ (r i) = r (τ i) := by
    simp only [r, τ, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  have hmat : σ.mapMatrix (Matrix.vandermonde r) =
      (Matrix.vandermonde r).submatrix τ id := by
    ext i j
    change σ (r i ^ j.val) = r (τ i) ^ j.val
    rw [map_pow, he]
  change σ (Matrix.vandermonde r).det = (Matrix.vandermonde r).det
  rw [AlgEquiv.map_det, hmat, Matrix.det_permute, ht]
  simp

/-- Without any transitivity assumption, there is an odd automorphism
in every nonexceptional even degree at least four. -/
theorem odd_action (n : ℕ) (hn : 4 ≤ n) (he : Even n)
    (hne : ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    ¬ (toPermHom f.Gal (f.rootSet f.SplittingField)).range ≤
      alternatingGroup (f.rootSet f.SplittingField) := by
  intro f h
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
  let L := f.SplittingField
  have hs : f.Separable := series_separable n
  have hc : Fintype.card (f.rootSet L) = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans (series_degree ℚ n)
  let e := (Fintype.equivFinOfCardEq hc).symm
  let r (i : Fin n) : L := e i
  have hi : Function.Injective r := Subtype.val_injective.comp e.injective
  have hr (i : Fin n) : ((polyS n).map (Int.castRingHom L)).eval (r i) = 0 := by
    have hroot := (mem_rootSet.mp (e i).2).2
    change aeval (r i) ((polyS n).map (Int.castRingHom ℚ)) = 0 at hroot
    rwa [← eval_map_algebraMap, Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ L).comp (Int.castRingHom ℚ)) (Int.castRingHom L)] at hroot
  obtain ⟨t, ht⟩ := fixed_det f hs h e
  have hq : ((-1 : ℚ)^m * (m + 1)) * t^2 = (((n : ℚ)+2) / ((n : ℚ)+1))^n := by
    apply (algebraMap ℚ L).injective
    simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_div₀, map_ofNat,
      show algebraMap ℚ L t = (Matrix.vandermonde r).det from ht]
    exact determinant_identity hm (by omega) r hi hr
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hq
    exact (by positivity : (((n : ℚ)+2) / ((n : ℚ)+1))^n ≠ 0) hq.symm
  apply hne
  rw [hm, ← square_class m (by omega)]
  rw [(eq_div_iff (pow_ne_zero 2 ht0)).mpr hq]
  exact (he.isSquare_pow _).div (by rw [pow_two]; exact IsSquare.mul_self _)

/-- The factor of smaller degree in a nontrivial factorization supplies
an irreducible divisor of degree at most half the total degree. -/
-- Adapted from the monic criterion of A002893FiniteCertificates.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean#L11-L37 (via LTS Wiki)
lemma small_certificate {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    (ht : (n : ZMod p) + 1 ≠ 0)
    (hc : ∀ d : ℕ, 0 < d → d ≤ n / 2 →
      IsCoprime ((polyS n).map (Int.castRingHom (ZMod p))) (X ^ (p ^ d) - X)) :
    Irreducible ((polyS n).map (Int.castRingHom (ZMod p))) := by
  let f := (polyS n).map (Int.castRingHom (ZMod p))
  have hd : f.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (series_degree_le _ n)
    rwa [series_coeff, if_pos le_rfl]
  have h0 : f ≠ 0 := ne_zero_of_natDegree_gt (hd.symm ▸ hn)
  have hu : ¬ IsUnit f := fun h => hn.ne (natDegree_eq_zero_of_isUnit h |>.symm.trans hd)
  apply (Polynomial.irreducible_iff_lt_natDegree_lt h0 hu).mpr
  intro q hq hqd hdiv
  rw [mem_Ioc, hd] at hqd
  obtain ⟨g, hg, hgd⟩ := exists_irreducible_of_natDegree_pos hqd.1
  have hle := (natDegree_le_of_dvd hgd hq.ne_zero).trans hqd.2
  have hF : g ∣ (X ^ (p ^ g.natDegree) - X : (ZMod p)[X]) := by
    simpa only [Nat.card_zmod] using hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
  exact hg.not_isUnit ((hc _ hg.natDegree_pos hle).isUnit_of_dvd' (hgd.trans hdiv) hF)

open private series_expansion from OMAReductions.R_OeisA217785_conjecture_4_R2

set_option maxHeartbeats 1500000 in
lemma degree_4 : Irreducible ((polyS 4).map (Int.castRingHom (ZMod 7))) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply small_certificate (by decide) (by decide +revert)
  intro d hd hle
  have hf : (polyS 4).map (Int.castRingHom (ZMod 7)) =
      1 + 2*X + 3*X^2 + 4*X^3 + 5*X^4 := by
    rw [series_expansion]
    simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_succ, map_add, map_one, map_zero]
    ring
  rw [hf]
  interval_cases d
  · refine ⟨1 - 2*X^2 - X^3 - X^4 - X^5 - 2*X^6,
      2 + X - X^2 + 3*X^3, ?_⟩
    norm_num only [Nat.reducePow]
    grind only
  · refine ⟨1 - 3*X - 3*X^2 - X^5 + 3*X^6 - 3*X^7 + X^8 + X^10 + 2*X^11 + 2*X^12 + 2*X^14 - X^15 +
      2*X^17 - 3*X^18 - 2*X^19 - 2*X^20 - 2*X^21 - 2*X^22 + 3*X^24 - 2*X^25 - 2*X^26 - 2*X^27 +
      3*X^28 - 3*X^29 + X^30 - 2*X^31 - 2*X^32 + 2*X^34 - 3*X^36 - 2*X^37 + 3*X^38 - 2*X^39 - 3*X^40
      + 3*X^41 + 3*X^42 + X^44 - X^45 - 2*X^46 + 3*X^47 - X^48,
      -1 + X + 3*X^2 - 2*X^3, ?_⟩
    norm_num only [Nat.reducePow]
    grind only

set_option maxHeartbeats 1500000 in
lemma degree_6 : Irreducible ((polyS 6).map (Int.castRingHom (ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply small_certificate (by decide) (by decide +revert)
  intro d hd hle
  have hf : (polyS 6).map (Int.castRingHom (ZMod 3)) =
      1 + 2*X + 3*X^2 + 4*X^3 + 5*X^4 + 6*X^5 + 7*X^6 := by
    rw [series_expansion]
    simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_succ, map_add, map_one, map_zero]
    ring
  rw [hf]
  interval_cases d
  · refine ⟨1,
      -1 - X^3, ?_⟩
    norm_num only [Nat.reducePow]
    grind only
  · refine ⟨1 + X^2 - X^3 - X^4 - X^5 - X^6 - X^7 + X^8,
      -1 + X - X^2 - X^3 + X^4 - X^5, ?_⟩
    norm_num only [Nat.reducePow]
    grind only
  · refine ⟨1 + X - X^2 - X^7 + X^10 + X^14 + X^15 - X^17 - X^18 - X^21 + X^22 - X^23 + X^24 - X^25
      + X^26,
      X - X^2 + X^4 - X^5, ?_⟩
    norm_num only [Nat.reducePow]
    grind only

/- When n + 2 = 2p, the two roots modulo p have odd multiplicities p and
p-2. Neither cluster can split between two rational factors, since the
values at both roots are divisible by p exactly once. -/

lemma no_real_root {n : ℕ} (he : Even n) (x : ℝ) :
    ¬ ((polyS n).map (Int.castRingHom ℝ)).IsRoot x := by
  intro hx
  rw [IsRoot.def] at hx
  rcases le_or_gt 0 x with h | h
  · rw [series_expansion, eval_finsetSum] at hx
    apply ne_of_gt _ hx
    apply sum_pos'
    · intro i _
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      positivity
    · exact ⟨0, by simp, by simp⟩
  · have e := congrArg (eval x) (series_sparse ℝ n)
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_one, eval_X, eval_C, hx, mul_zero] at e
    have h1 := he.add_one.pow_neg_iff.mpr h
    have h2 : 0 ≤ x ^ (n + 2) := he.add_one.add_one.pow_nonneg x
    nlinarith [mul_neg_of_pos_of_neg (show 0 < (n : ℝ) + 2 by positivity) h1,
      mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity) h2]

lemma factor_even {n : ℕ} (he : Even n) {A : ℤ[X]} (hd : A ∣ polyS n) : Even A.natDegree := by
  let P := A.map (Int.castRingHom ℝ)
  have h : ∀ x : ℝ, ¬ P.IsRoot x := fun x hx =>
    no_real_root he x (IsRoot.dvd hx (Polynomial.map_dvd (Int.castRingHom ℝ) hd))
  have hdP : P.natDegree = A.natDegree := natDegree_map_eq_of_injective Int.cast_injective A
  rw [← hdP]
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have hs : ((Int.negOnePow P.natDegree : ℤ) : ℝ) = -1 := by
    rw [Int.cast_negOnePow_natCast, ho.neg_one_pow]
  rcases le_total 0 P.leadingCoeff with hc | hc
  · have hpos := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (x := 0) (fun y hy => (h y hy).elim) hc
    have hneg := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
      (x := 0) (fun y hy => (h y hy).elim) hc
    rw [hs] at hneg
    linarith
  · have hneg := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
      (x := 0) (fun y hy => (h y hy).elim) hc
    have hpos := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos
      (x := 0) (fun y hy => (h y hy).elim) hc
    rw [hs] at hpos
    linarith

lemma cluster {p : ℕ} [Fact p.Prime] {A B : ℤ[X]} (t : ℤ) (k : ℕ)
    (he : ¬ (p : ℤ)^2 ∣ (A*B).eval t)
    (hd : (X - C (t : ZMod p))^k ∣ (A*B).map (Int.castRingHom (ZMod p))) :
    (X - C (t : ZMod p))^k ∣ A.map (Int.castRingHom (ZMod p)) ∨
    (X - C (t : ZMod p))^k ∣ B.map (Int.castRingHom (ZMod p)) := by
  let φ := Int.castRingHom (ZMod p)
  have h (P : ℤ[X]) (hP : X - C (t : ZMod p) ∣ P.map φ) : (p : ℤ) ∣ P.eval t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hroot := dvd_iff_isRoot.mp hP
    rw [IsRoot.def, eval_map] at hroot
    change φ (P.eval t) = 0
    rw [← eval₂_at_apply]
    exact hroot
  rw [Polynomial.map_mul] at hd
  by_cases ha : X - C (t : ZMod p) ∣ A.map φ
  · left
    apply (prime_X_sub_C _).pow_dvd_of_dvd_mul_right k _ hd
    intro hb
    apply he
    rw [eval_mul, pow_two]
    exact mul_dvd_mul (h A ha) (h B hb)
  · exact Or.inr ((prime_X_sub_C _).pow_dvd_of_dvd_mul_left k ha hd)

lemma two_clusters {p n : ℕ} [hp : Fact p.Prime] (hn : n+2 = 2*p) :
    (polyS n).map (Int.castRingHom (ZMod p)) =
      -((X - C 1)^(p-2) * (X - C (-1))^p) := by
  have hc : (n : ZMod p) + 2 = 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by simp, ← Nat.cast_add, hn, Nat.cast_mul,
      ZMod.natCast_self, mul_zero]
  have hc' : (n : ZMod p) + 1 = -1 := by linear_combination hc
  have hu : (1 - (X : (ZMod p)[X])) ≠ 0 := by
    simpa only [C_1] using sub_ne_zero.mpr (Ne.symm (X_ne_C (1 : ZMod p)))
  apply mul_left_cancel₀ (pow_ne_zero 2 hu)
  rw [series_sparse, hc, hc', map_zero, zero_mul, sub_zero, map_neg, map_one, hn,
    show (1 - (X : (ZMod p)[X]))^2 = (X - 1)^2 by ring, mul_neg,
    ← mul_assoc, ← pow_add, Nat.add_sub_of_le hp.out.two_le, ← mul_pow, pow_mul,
    show ((X : (ZMod p)[X])-1)*(X - -1) = X^2-1 by ring, sub_pow_char, one_pow]
  ring

lemma cluster_values {p n : ℕ} [hp : Fact p.Prime] (hn : n+2 = 2*p) :
    ¬ (p : ℤ)^2 ∣ (polyS n).eval 1 ∧ ¬ (p : ℤ)^2 ∣ (polyS n).eval (-1) := by
  have he : Even n := even_iff_two_dvd.mpr (by omega)
  have he1 : (polyS n).eval 1 = (p : ℤ) * (n+1) := by
    have e := series_at_one ℤ n
    simp only [Int.castRingHom_int, Polynomial.map_id] at e
    have hc : (n : ℤ)+2 = 2*p := by exact_mod_cast hn
    rw [hc] at e
    linarith
  have hm : (polyS n).eval (-1) = (p : ℤ) := by
    have e := congrArg (eval (-1 : ℤ)) (series_sparse ℤ n)
    simp only [Int.castRingHom_int, Polynomial.map_id, eval_mul, eval_pow, eval_sub, eval_add,
      eval_X, eval_one, eval_C, he.add_one.neg_one_pow, (show Even (n+2) from he.add_one.add_one).neg_one_pow] at e
    have hc : (n : ℤ)+2 = 2*p := by exact_mod_cast hn
    linarith
  have hnot : ¬ (p : ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hp.out).not_isUnit ∘ isUnit_of_dvd_one
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [he1, hm, pow_two]
  constructor
  · intro hd
    have hd' := (mul_dvd_mul_iff_left hp0).mp hd
    have hd2 : (p : ℤ) ∣ (n : ℤ)+2 := ⟨2, by exact_mod_cast hn.trans (mul_comm 2 p)⟩
    exact hnot (by simpa using dvd_sub hd2 hd')
  · intro hd
    apply hnot
    exact (mul_dvd_mul_iff_left hp0).mp (by rwa [mul_one])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/OeisA217785.conjecture_1.R1.lean#L97-L102 (via LTS Wiki)
lemma primitive_series (n : ℕ) : (polyS n).IsPrimitive := by
  intro r hr
  have h := (C_dvd_iff_dvd_coeff r _).mp hr 0
  have h0 := series_coeff ℤ n 0
  simp at h0
  rw [h0] at h
  exact isUnit_of_dvd_one h

lemma irreducible_twice_prime {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : n+2 = 2*p) : Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have he : Even n := even_iff_two_dvd.mpr (by omega)
  have ho := hp.odd_of_ne_two hp2.ne'
  have hd : (polyS n).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (by simpa using series_degree_le ℤ n) ?_
    have h := series_coeff ℤ n n
    simp at h
    rw [h]
    positivity
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (primitive_series n)).mp
  refine ⟨fun h => ?_, fun A B hAB => ?_⟩
  · have := natDegree_eq_zero_of_isUnit h
    omega
  by_contra! h
  have hpos (T : ℤ[X]) (hT : T ∣ polyS n) (hu : ¬ IsUnit T) : 0 < T.natDegree := by
    by_contra! h0
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)] at hT hu
    exact hu (isUnit_C.mpr (primitive_series n _ hT))
  have ha : A ∣ polyS n := ⟨B,hAB⟩
  have hb : B ∣ polyS n := ⟨A,hAB.trans (mul_comm _ _)⟩
  have hA := hpos _ ha h.1
  have hB := hpos _ hb h.2
  have heA := factor_even he ha
  have heB := factor_even he hb
  have hdeg := hd
  rw [hAB, natDegree_mul (ne_zero_of_natDegree_gt hA) (ne_zero_of_natDegree_gt hB)] at hdeg
  let φ := Int.castRingHom (ZMod p)
  let u := (X - C (1 : ZMod p))^(p-2)
  let v := (X - C (-1 : ZMod p))^p
  have hφ : A.map φ * B.map φ = -(u*v) := by
    rw [← Polynomial.map_mul, ← hAB]
    exact two_clusters hn
  have hu : u ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have hv : v ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have hne : A.map φ * B.map φ ≠ 0 := by rw [hφ]; exact neg_ne_zero.mpr (mul_ne_zero hu hv)
  have hma := left_ne_zero_of_mul hne
  have hmb := right_ne_zero_of_mul hne
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2 ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
  have hc : IsCoprime u v := by
    apply IsCoprime.pow
    apply isCoprime_X_sub_C_of_isUnit_sub
    exact isUnit_iff_ne_zero.mpr (by simpa [sub_neg_eq_add, one_add_one_eq_two] using h2)
  have du : u.natDegree = p-2 := by unfold u; rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have dv : v.natDegree = p := by unfold v; rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hbound {T : ℤ[X]} {g : (ZMod p)[X]} (ht : T.map φ ≠ 0) (hg : g ∣ T.map φ) :
      g.natDegree ≤ T.natDegree := (natDegree_le_of_dvd hg ht).trans natDegree_map_le
  obtain ⟨hplus, hminus⟩ := cluster_values hn
  rw [hAB] at hplus hminus
  have hleft : u ∣ A.map φ ∨ u ∣ B.map φ := by
    simpa only [Int.cast_one] using cluster 1 (p-2) hplus (by
      rw [Polynomial.map_mul, show A.map _ * B.map _ = _ from hφ]
      simp [u])
  have hright : v ∣ A.map φ ∨ v ∣ B.map φ := by
    simpa only [Int.cast_neg, Int.cast_one] using cluster (-1) p hminus (by
      rw [Polynomial.map_mul, show A.map _ * B.map _ = _ from hφ]
      simp [v])
  have duv : (u*v).natDegree = n := by rw [natDegree_mul hu hv, du, dv]; omega
  rcases hleft with a|b <;> rcases hright with c|d
  · have := hbound hma (hc.mul_dvd a c)
    omega
  · have := hbound hma a
    have := hbound hmb d
    obtain ⟨k,hk⟩ := heB
    obtain ⟨l,hl⟩ := ho
    omega
  · have := hbound hmb b
    have := hbound hma c
    obtain ⟨k,hk⟩ := heA
    obtain ⟨l,hl⟩ := ho
    omega
  · have := hbound hmb (hc.mul_dvd b d)
    omega

/- Adapted from the odd-degree ramification and permutation arguments in PR 261253.
Source: https://github.com/lefttosolve2/open-math-agents/pull/261253
For n + 2 = 2p the reciprocal root satisfies a different trinomial.
Now (x²-1)^p itself is p times a local unit at a root reducing to -1. -/
namespace TwicePrime
open NumberField

lemma expand_prime {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (t : R) :
    ∃ d : R, (t+1)^p = t^p + 1 + p*t*d := by
  let b (k : ℕ) := p.choose (k+1) / p
  refine ⟨∑ k ∈ range (p-1), t^k * (b k : R), ?_⟩
  have h : (p : R)*t*(∑ k ∈ range (p-1), t^k * (b k : R)) =
      ∑ k ∈ range (p-1), t^(k+1) * (p.choose (k+1) : R) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    have hd : p*b k = p.choose (k+1) :=
      Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
    rw [← hd, Nat.cast_mul, pow_succ]
    ring
  rw [h, add_pow, sum_range_succ]
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one]
  have hh := sum_range_succ' (fun k => t^k * (p.choose k : R)) (p-1)
  rw [Nat.sub_add_cancel hp.pos] at hh
  rw [hh]
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one]
  ring

section
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- An exact p-th power up to a local unit forces p to divide inertia. -/
lemma wild_index {p : ℕ} [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x y z : 𝓞 L)
    (hx : x ∉ Q) (hz : z ∉ Q) (he : x*y^p = p*z) :
    p ∣ Nat.card Gal(L/ℚ) := by
  let P := Ideal.span {(p : ℤ)}
  let : Field (ℤ ⧸ P) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field _
  have hmap : P.map (algebraMap ℤ (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hne : P.map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := by
    rw [hmap]; simpa using hp.out.ne_zero
  have hq : Prime Q := Ideal.prime_of_isPrime (by
    intro h
    exact hne (bot_unique (h ▸ (Ideal.map_le_iff_le_comap.mpr (le_of_eq (Q.over_def P)) :
      P.map (algebraMap ℤ (𝓞 L)) ≤ Q)))) hQ.isPrime
  have hu (a : 𝓞 L) (ha : a ∉ Q) : emultiplicity Q (Ideal.span {a}) = 0 := by
    rwa [emultiplicity_eq_zero, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  have hm := congrArg (fun a : 𝓞 L => emultiplicity Q (Ideal.span {a})) he
  simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
    emultiplicity_mul hq, emultiplicity_pow hq, hu x hx, hu z hz, zero_add, add_zero] at hm
  apply dvd_trans _ (Subgroup.card_subgroup_dvd_card (Q.inertia Gal(L/ℚ)))
  rw [Ideal.card_inertia_eq_ramificationIdxIn P Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L/ℚ),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P Q hne, hmap]
  rw [hmap] at hne
  rw [(FiniteMultiplicity.of_prime_left hq hne).emultiplicity_eq_multiplicity] at hm
  have ht := congrArg ENat.toNat hm
  rw [ENat.toNat_mul, ENat.toNat_natCast, ENat.toNat_natCast] at ht
  exact ⟨_,ht.symm⟩

lemma wild_card {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (x : 𝓞 L) (hx : x+1 ∈ Q) (he : x^(2*p) = (2*p : 𝓞 L)*x-(2*p-1)) :
    p ∣ Nat.card Gal(L/ℚ) := by
  let t := x^2-1
  obtain ⟨d,hd⟩ := expand_prime hp.out t
  rw [show t+1 = x^2 by unfold t; ring, ← pow_mul] at hd

  let z := 2*(x-1)-t*d
  have eq : 1*t^p = p*z := by
    unfold z
    linear_combination he - hd
  have h2 : (2 : 𝓞 L) ∉ Q := by
    intro h
    have ha := (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (2 : ℤ)).mpr (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp2 (by exact_mod_cast Ideal.mem_span_singleton.mp ha)
  apply wild_index Q 1 t z hQ.isPrime.one_notMem _ eq
  · intro hz
    have ht : t ∈ Q := by
      rw [show t = (x-1)*(x+1) by unfold t; ring]
      exact Q.mul_mem_left _ hx
    have hh : 2*(x-1) ∈ Q := by
      simpa [z] using Q.add_mem hz (Q.mul_mem_right d (ht))
    have h1 := (hQ.isPrime.mem_or_mem hh).resolve_left h2
    exact h2 (by convert Q.sub_mem hx h1 using 1; ring)
end

lemma split_eval {L : Type} [Field L] [Algebra ℚ L] {f : ℚ[X]} (hs : f.Separable)
    (hsp : (f.map (algebraMap ℚ L)).Splits) (a : L) :
    aeval a f = (f.map (algebraMap ℚ L)).leadingCoeff * ∏ i : f.rootSet L, (a - i.val) := by
  classical
  rw [aeval_def, ← eval_map, hsp.eval_eq_prod_roots]
  congr 1
  rw [← Finset.prod_subtype (f.aroots L).toFinset
    (show ∀ i, i ∈ (f.aroots L).toFinset ↔ i ∈ f.rootSet L by simp [rootSet_def]) (fun i => a - i)]
  rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (show (f.aroots L).Nodup from nodup_roots hs.map)]

lemma integral_recip {L : Type} [Field L] (x : L) {N : ℕ} (hn : 0 < N)
    (hx : x^(N+1) = ((N : L)+1)*x - N) : IsIntegral ℤ x := by
  let g : ℤ[X] := C ((N : ℤ)+1) * X - C (N : ℤ)
  have hd : g.degree < ↑(N+1) := by
    apply degree_le_natDegree.trans_lt
    suffices g.natDegree ≤ 1 by exact_mod_cast (show g.natDegree < N+1 by omega)
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans natDegree_X.le
    · simp
  refine ⟨_, monic_X_pow_sub hd, ?_⟩
  simp [g,hx]

lemma zero_value {L : Type} [Field L] [CharZero L] (n : ℕ) :
    aeval (0 : L) ((polyS n).map (Int.castRingHom ℚ)) = 1 := by
  have h := congrArg (aeval (0 : L)) (series_sparse ℚ n)
  simpa using h

lemma recip_eq {L : Type} [Field L] [CharZero L] {n : ℕ} (r : L)
    (hr : aeval r ((polyS n).map (Int.castRingHom ℚ)) = 0) :
    r⁻¹^(n+2) = (((n+1 : ℕ) : L)+1)*r⁻¹ - ((n+1 : ℕ) : L) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact one_ne_zero ((zero_value n).symm.trans hr)
  have hv := congrArg (aeval r) (series_sparse ℚ n)
  simp only [map_mul, hr, mul_zero, map_add, map_sub, map_one, map_pow, aeval_X,
    map_ofNat, map_natCast] at hv
  rw [inv_pow]
  apply mul_left_cancel₀ (pow_ne_zero (n+2) hr0)
  rw [mul_inv_cancel₀ (pow_ne_zero _ hr0)]
  push_cast
  simp only [pow_succ] at hv ⊢
  field_simp
  linear_combination -hv

lemma minus_value {L : Type} [Field L] [CharZero L] {n p : ℕ} (he : n+2 = 2*p) :
    aeval (-1 : L) ((polyS n).map (Int.castRingHom ℚ)) = (p : L) := by
  have hv := congrArg (aeval (-1 : L)) (series_sparse ℚ n)
  have h : Even (n+2) := he ▸ even_two_mul _
  have ho : Odd (n+1) := Nat.odd_iff.mpr (by omega)
  simp only [map_mul, map_add, map_sub, map_one, map_pow, aeval_X, map_ofNat,
    map_natCast, h.neg_one_pow, ho.neg_one_pow] at hv
  have hn : (n : L)+2 = 2*p := by exact_mod_cast he
  linear_combination hv / 4 + hn / 2

lemma recip_prod {L : Type} [Field L] [CharZero L] {n p : ℕ} (he : n+2 = 2*p) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    f.Separable → (f.map (algebraMap ℚ L)).Splits →
    (∏ i : f.rootSet L, (i.val⁻¹ + 1)) = (p : L) := by
  classical
  intro f hs hsp
  have hz : aeval (0 : L) f = 1 := zero_value n
  have hm : aeval (-1 : L) f = (p : L) := minus_value he
  have hv (i : f.rootSet L) : (i.val⁻¹ + 1) * (0 - i.val) = -1 - i.val := by
    have hi : i.val ≠ 0 := by
      intro hi
      have ht := (mem_rootSet.mp i.prop).2
      rw [hi, hz] at ht
      exact one_ne_zero ht
    field_simp
    ring
  rw [split_eval hs hsp] at hz hm
  have ht := congrArg (fun t => (∏ i : f.rootSet L, (i.val⁻¹ + 1)) * t) hz
  rw [mul_one, mul_left_comm (∏ i : f.rootSet L, (i.val⁻¹ + 1)), ← prod_mul_distrib] at ht
  simp_rw [hv] at ht
  exact ht.symm.trans hm

lemma prime_divides {n p : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (he : n+2 = 2*p)
    (hs : ((polyS n).map (Int.castRingHom ℚ)).Separable) :
    p ∣ Nat.card ((polyS n).map (Int.castRingHom ℚ)).Gal := by
  classical
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let A := f.rootSet L
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hroot (i : A) := recip_eq (n := n) i.val (mem_rootSet.mp i.prop).2
  let x (i : A) : 𝓞 L := ⟨i.val⁻¹, integral_recip _ (Nat.succ_pos n) (hroot i)⟩
  have hprod : (∏ i : A, (x i+1)) = (p : 𝓞 L) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_prod,map_natCast]
    simp only [map_add,map_one]
    exact recip_prod he hs (SplittingField.splits f)
  have hm : (∏ i : A, (x i+1)) ∈ Q := by
    rw [hprod]
    simpa using (Ideal.mem_of_liesOver Q P (p : ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  apply wild_card (p := p) (by omega) Q (x i) hi
  apply FaithfulSMul.algebraMap_injective (𝓞 L) L

  simp only [map_pow, map_sub, map_mul, map_natCast, map_one, map_ofNat]
  have hv := hroot i
  have hcast : ((n+1 : ℕ) : L) = 2*p-1 := by
    have hc : (n : L)+2 = 2*p := by
      rw [show (2 : L) = ((2 : ℕ) : L) by simp, ← Nat.cast_add, he, Nat.cast_mul]
    push_cast
    linear_combination hc
  rw [he, hcast, sub_add_cancel] at hv
  exact hv

open scoped Pointwise

lemma orbit_bound {G X : Type} [Group G] [MulAction G X] [Finite X]
    (g : G) {p : ℕ} (hp : p.Prime) (hg : orderOf g = p) (x : X)
    (hx : g • x ≠ x) : p ≤ (orbit G x).ncard := by
  classical
  let := Fintype.ofFinite (orbit (Subgroup.zpowers g) x)
  have h := period_dvd_orderOf g x
  rw [hg] at h
  have he : period g x = p := (hp.eq_one_or_self_of_dvd _ h).resolve_left (by
    intro h1
    apply hx; simpa using (pow_smul_eq_iff_period_dvd.mpr (by rw [h1]) :
      g ^ 1 • x = x))
  rw [period_eq_minimalPeriod, minimalPeriod_eq_card, Set.fintypeCard_eq_ncard] at he
  rw [← he]
  refine Set.ncard_le_ncard ?_
  rintro y ⟨s,rfl⟩
  exact ⟨s.val,rfl⟩

lemma primitive_large {G A : Type} [Group G] [Finite A] [MulAction G A]
    [IsPretransitive G A] (g : G) {p : ℕ} (hp : p.Prime) (hg : orderOf g = p)
    (hn : Nat.card A < 2*p) (x : A) (hx : g • x ≠ x) : IsPreprimitive G A := by
  apply IsPreprimitive.of_isTrivialBlock_base x
  intro B hB hb
  by_cases hs : g • B = B
  · right
    let s : stabilizer G B := ⟨g,hs⟩
    have ho : orderOf s = p := (orderOf_injective (stabilizer G B).subtype
      (stabilizer G B).subtype_injective s).symm.trans hg
    have hk := orbit_bound s hp ho x hx
    rw [hb.orbit_stabilizer_eq hB] at hk
    exact hb.eq_univ_of_card_lt (by omega)
  · left
    have hk := orbit_bound g hp hg B hs
    exact hb.subsingleton_of_card_lt (by omega)
end TwicePrime

namespace TwicePrime
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}

omit [DecidableEq A] in
/-- In a k-transitive group one can prescribe the images of at most k points. -/
lemma prescribe {k : ℕ} (hm : IsMultiplyPretransitive G A k) (hk : k ≤ Nat.card A)
    (s : Finset A) (hs : s.card ≤ k) (π : Perm A) :
    ∃ h ∈ G, ∀ a ∈ s, h a = π a := by
  have : IsMultiplyPretransitive G A s.card := isMultiplyPretransitive_of_le hs hk
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let x := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  obtain ⟨h,hh⟩ := exists_smul_eq G x (π • x)
  refine ⟨h.val, h.prop, fun a ha => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
  have hxi : x i = a := congrArg Subtype.val hi
  rw [← hxi]
  exact congrArg (fun t : Fin s.card ↪ A => t i) hh

/-- Agree with a conjugating permutation on the support. -/
lemma conjugate_mem {k : ℕ} (hm : IsMultiplyPretransitive G A k) (hk : k ≤ Nat.card A)
    {g : Perm A} (hg : g ∈ G) (hs : g.support.card ≤ k) (π : Perm A) :
    π * g * π⁻¹ ∈ G := by
  obtain ⟨h,hh,he⟩ := prescribe hm hk _ hs π
  have hd : Equiv.Perm.Disjoint (π⁻¹ * h) g := by
    intro a
    by_cases ha : g a = a
    · exact Or.inr ha
    left
    rw [mul_apply, he a (mem_support.mpr ha)]
    exact π.symm_apply_apply _
  have eq : π * g * π⁻¹ = h * g * h⁻¹ := by
    calc
      _ = π * (g * (π⁻¹ * h)) * h⁻¹ := by group
      _ = _ := by rw [← hd.commute.eq]; group
  rw [eq]
  exact G.mul_mem (G.mul_mem hh hg) (G.inv_mem hh)

/-- Send one point to its successor, fixing the rest of the cycle except
that successor. The conjugate can differ from g only at these two points,
the new image of the successor, and the predecessor of the first point. -/
lemma compress {g : Perm A} (hg : g ∈ G) (hp : 2 < orderOf g)
    (hm : IsMultiplyPretransitive G A (g.support.card - 1)) :
    ∃ d ∈ G, d.support.Nonempty ∧ d.support.card ≤ 4 := by
  have hex : ∃ a : A, g (g a) ≠ a := by
    by_contra! h
    have e : g^2 = 1 := by ext a; rw [pow_two, mul_apply, h, one_apply]
    exact hp.not_ge (orderOf_le_of_pow_eq_one (by decide : 0 < 2) e)
  obtain ⟨a,haa⟩ := hex
  let c := g a
  have hca : c ≠ a := fun e => haa ((congrArg g e).trans e)
  have ha : a ∈ g.support := mem_support.mpr hca
  have hc : c ∈ g.support := apply_mem_support.mpr ha
  have hk : g.support.card-1 ≤ Nat.card A :=
    (Nat.sub_le _ _).trans (by rw [Nat.card_eq_fintype_card]; exact card_le_univ _)
  obtain ⟨h,hh,he⟩ := prescribe hm hk (g.support.erase c)
    (card_erase_of_mem hc).le (swap a c)
  have hea : h a = c := by rw [he a (mem_erase.mpr ⟨hca.symm,ha⟩), swap_apply_left]
  have hfix (x : A) (hx : x ∈ g.support) (ha' : x ≠ a) (hc' : x ≠ c) : h x = x := by
    rw [he x (mem_erase.mpr ⟨hc',hx⟩), swap_apply_of_ne_of_ne ha' hc']
  let d := g⁻¹ * (h * g * h⁻¹)
  have hd (x : A) : d x = x ↔ h (g (h⁻¹ x)) = g x := by
    simp only [d, mul_apply, inv_eq_iff_eq]
  refine ⟨d, G.mul_mem (G.inv_mem hg) (G.mul_mem (G.mul_mem hh hg) (G.inv_mem hh)), ⟨c, ?_⟩, ?_⟩
  · rw [mem_support, Ne, hd, inv_eq_iff_eq.mpr hea.symm]
    have hgc := hfix (g c) (apply_mem_support.mpr hc) haa (mem_support.mp hc)
    exact fun e => mem_support.mp hc (h.injective (hgc.trans e.symm))
  let s : Finset A := {a,c,h c,g⁻¹ a}
  have hsub : d.support ⊆ s := by
    intro x hx
    by_contra hn
    simp only [s, mem_insert, mem_singleton, not_or] at hn
    apply mem_support.mp hx
    rw [hd]
    by_cases hs : x ∈ g.support
    · have hfx := hfix x hs hn.1 hn.2.1
      rw [show h⁻¹ x = x from inv_eq_iff_eq.mpr hfx.symm]
      exact hfix _ (apply_mem_support.mpr hs)
        (fun e => hn.2.2.2 (eq_inv_iff_eq.mpr e)) (g.injective.ne hn.1)
    · have ht : h⁻¹ x ∉ g.support := by
        intro ht
        have hne : h⁻¹ x ≠ a := fun e => hn.2.1 ((inv_eq_iff_eq.mp e).trans hea)
        have hne' : h⁻¹ x ≠ c := fun e => hn.2.2.1 (inv_eq_iff_eq.mp e)
        have e := hfix _ ht hne hne'
        rw [Perm.inv_def, apply_symm_apply] at e
        exact hs (e.symm ▸ ht)
      rw [notMem_support.mp ht, Perm.inv_def, apply_symm_apply, notMem_support.mp hs]
  apply (card_le_card hsub).trans
  unfold s
  repeat' refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  simp

/-- A p-cycle in a primitive group of degree at least 2p-2 gives (p-1)-transitivity.
The support compression above then supplies a three-cycle. -/
-- Adapted from the shorter-cycle argument in PR 261253.
lemma half_cycle {g : Perm A} (hG : IsPreprimitive G A) (hg : g ∈ G) (hc : g.IsCycle)
    (hp : g.support.card.Prime) (hs : 2 * g.support.card ≤ Nat.card A + 2) :
    alternatingGroup A ≤ G := by
  by_cases h2 : g.support.card = 2
  · rw [subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hG g (card_support_eq_two.mp h2) hg]
    exact le_top
  by_cases h3 : g.support.card = 3
  · exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG
      (card_support_eq_three_iff.mp h3) hg
  have h5 : 5 ≤ g.support.card := by
    have := hp.two_le
    have := hp.odd_of_ne_two h2
    rw [Nat.odd_iff] at this
    omega
  let k := Nat.card A - g.support.card - 1
  have hk : k + 1 + g.support.card = Nat.card A := by unfold k; omega
  have hm : IsMultiplyPretransitive G A (k+2) := by
    suffices IsMultiplyPreprimitive G A (k+2) from
      IsMultiplyPreprimitive.isMultiplyPretransitive ..
    apply hG.isMultiplyPreprimitive (s := (g.supportᶜ : Set A))
    · apply Nat.add_left_cancel (n := g.support.card)
      rw [← Set.ncard_coe_finset, Set.ncard_add_ncard_compl, Set.ncard_coe_finset]
      omega
    · omega
    have := isPretransitive_of_isCycle_mem hc hg
    apply IsPreprimitive.of_prime_card
    convert! hp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congr_arg
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff]

  have ht : IsMultiplyPretransitive G A (g.support.card-1) :=
    isMultiplyPretransitive_of_le (n := k+2) (by omega) (by omega)
  obtain ⟨d,hd,⟨a,ha⟩,hd4⟩ := compress hg (by rw [hc.orderOf]; omega) ht
  obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show d.support.card < (Finset.univ : Finset A).card by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  have hb' := notMem_support.mp hb.2
  have hcj := G.mul_mem (conjugate_mem ht (by omega) hd (by omega) (swap b a)) (G.inv_mem hd)
  rw [swap_inv, mul_assoc _ d (swap b a), mul_swap_eq_swap_mul, hb', ← mul_assoc, mul_inv_cancel_right] at hcj
  apply alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG _ hcj
  apply isThreeCycle_swap_mul_swap_same
  · exact fun h => hb.2 (h.symm ▸ ha)
  · exact fun h => hb.2 (h.symm ▸ apply_mem_support.mpr ha)
  · exact (mem_support.mp ha).symm

/-- Connect the prime divisor of the group order to the action on the roots. -/
lemma large_image (f : ℚ[X]) (hi : Irreducible f) {p : ℕ} (hp : p.Prime)
    (he : f.natDegree + 2 = 2*p) (hd : p ∣ Nat.card f.Gal) :
    alternatingGroup (f.rootSet f.SplittingField) ≤ (toPermHom f.Gal (f.rootSet f.SplittingField)).range := by
  classical
  let A := f.rootSet f.SplittingField
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' p hd
  let rep := MulAction.toPermHom f.Gal A
  have hrep : Function.Injective rep := by
    rw [injective_iff_map_eq_one]
    intro g heq
    ext (x hx)
    exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨x,hx⟩)
  let π := rep σ
  let G := rep.range
  have hord : orderOf π = p := (orderOf_injective rep hrep σ).trans hσ
  have hc : Fintype.card A = f.natDegree :=
    card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)
  have hcy : π.IsCycle := isCycle_of_prime_order' (hord.symm ▸ hp) (by omega)
  have hmem : π ∈ G := ⟨σ,rfl⟩
  have hsize : π.support.card = p := hcy.orderOf.symm.trans hord
  have hcard : Nat.card A = f.natDegree := (Nat.card_eq_fintype_card).trans hc
  have : IsPretransitive G A := by
    constructor
    intro i j
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    let : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hi.separable
    have hxi := minpoly.eq_of_irreducible hi (mem_rootSet.mp i.prop).2
    have hxj := minpoly.eq_of_irreducible hi (mem_rootSet.mp j.prop).2
    obtain ⟨τ,hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp (hxj.symm.trans hxi)
    exact ⟨⟨rep τ,τ,rfl⟩,Subtype.ext hτ⟩
  have hprim : IsPreprimitive G A := by
    obtain ⟨x,hx,_⟩ := hcy
    let g : G := ⟨π,hmem⟩
    have ho : orderOf g = p := (orderOf_injective G.subtype G.subtype_injective g).symm.trans hord
    exact primitive_large g hp ho (by omega) x hx

  have hrel : 2 * π.support.card = Nat.card A + 2 := by rw [hcard, hsize, he]
  exact half_cycle hprim hmem hcy (hsize.symm ▸ hp) hrel.le

end TwicePrime

/-- The arithmetic primitivity question for the roots of Sun's polynomial. -/
def H1 : Prop := ∀ n : ℕ, 10 ≤ n → Even n →
    (¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) →
    (¬ ∃ p : ℕ, p.Prime ∧ n+2 = 2*p) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    IsPreprimitive (toPermHom f.Gal A).range A

/-- A single cycle of prime length at most n/2+1 suffices.
All points outside the cycle must be fixed. -/
def H2 : Prop := ∀ n : ℕ, 10 ≤ n → Even n →
    (¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)) →
    (¬ ∃ p : ℕ, p.Prime ∧ n+2 = 2*p) →
    let f := (polyS n).map (Int.castRingHom ℚ)
    ∃ σ : f.Gal,
      let g := toPermHom f.Gal (f.rootSet f.SplittingField) σ
      g.IsCycle ∧ g.support.card.Prime ∧ 2 * g.support.card ≤ n+2

/-- Full-cycle specialization, shared with the first reduction tree. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/OeisA217785.conjecture_4.R1.H1.R1.lean#L114-L120 (via LTS Wiki)
def H3 : Prop :=
  ∀ P : ℤ[X], 0 < P.natDegree →
    let f := P.map (Int.castRingHom ℚ)
    f.Separable →
    (∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y) →
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ P.leadingCoeff ∧
      Irreducible (P.map (Int.castRingHom (ZMod p)))

lemma full_image {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A]
    {G : Subgroup (Perm A)} (ha : alternatingGroup A ≤ G) (ho : ¬ G ≤ alternatingGroup A) :
    G = ⊤ := by
  obtain ⟨g, hg, hg'⟩ := Set.not_subset.mp ho
  apply top_unique
  intro s _
  by_cases hs : s ∈ alternatingGroup A
  · exact ha hs
  have h : g⁻¹ * s ∈ alternatingGroup A := by
    rw [Subgroup.mul_mem_iff_of_index_two alternatingGroup.index_eq_two, Subgroup.inv_mem_iff]
    exact iff_of_false hg' hs
  exact (G.mul_mem_cancel_left (G.inv_mem hg)).mp (ha h)

/-- The Galois group on the 2p-2 roots is symmetric for every prime p ≥ 5. -/
theorem symmetric_twice_prime {n p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hpn : n+2 = 2*p) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    (toPermHom f.Gal (f.rootSet f.SplittingField)).range = ⊤ := by
  intro f
  have hn : 4 ≤ n := by omega
  have he : Even n := even_iff_two_dvd.mpr (by omega)
  have hne : ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
    rintro ⟨k, _, hk⟩
    apply (Nat.prime_iff.mp hp).not_isSquare
    exact ⟨2*k+1, by nlinarith⟩
  have hc : Fintype.card (f.rootSet f.SplittingField) = n :=
    (card_rootSet_eq_natDegree (series_separable n) (SplittingField.splits f)).trans (series_degree ℚ n)
  have : Nontrivial (f.rootSet f.SplittingField) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply full_image _ (odd_action n hn he hne)
  exact TwicePrime.large_image f (irreducible_twice_prime hp (by omega) hpn) hp
    (by unfold f; rwa [series_degree])
    (TwicePrime.prime_divides hn hp hpn (series_separable n))

theorem main : H1 → H2 → H3 → OMA.R_OeisA217785_conjecture_4_R2.H2 := by
  intro hprim hcycle liftPrime n hn he hne
  by_cases h : n < 8
  · have : n = 4 ∨ n = 6 := by obtain ⟨k, hk⟩ := he; omega
    rcases this with rfl | rfl
    · exact ⟨7, by decide, degree_4⟩
    · exact ⟨3, by decide, degree_6⟩
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let ρ := toPermHom f.Gal A
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree (series_separable n) (SplittingField.splits f)).trans (series_degree ℚ n)
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htop : ρ.range = ⊤ := by
    by_cases htwice : ∃ p : ℕ, p.Prime ∧ n+2 = 2*p
    · obtain ⟨p,hp,hpn⟩ := htwice
      exact symmetric_twice_prime hp (by omega) hpn
    · have h10 : 10 ≤ n := by
        by_contra! hsmall
        obtain ⟨k,hk⟩ := he
        exact htwice ⟨5, by decide, by omega⟩
      obtain ⟨σ,hσ,hp,hs⟩ := hcycle n h10 he hne htwice
      apply full_image _ (odd_action n hn he hne)
      have hcard : Nat.card A = n := (Nat.card_eq_fintype_card).trans hc
      have hsize : 2 * (ρ σ).support.card ≤ Nat.card A + 2 := by rw [hcard]; exact hs
      exact TwicePrime.half_cycle (hprim n h10 he hne htwice) (g := ρ σ) ⟨σ,rfl⟩ hσ hp hsize
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (univ : Finset A)
  obtain ⟨τ, hτ⟩ : g ∈ ρ.range := by rw [htop]; trivial
  have hcyc (x y : A) : ∃ j : ℕ, (τ ^ j) • x = y := by
    obtain ⟨j, _, hj⟩ := hg.exists_pow_eq (mem_univ x) (mem_univ y)
    rw [← hτ, ← map_pow] at hj
    exact ⟨j, hj⟩
  have hpos : 0 < (polyS n).natDegree := by
    have := (natDegree_map_le (f := Int.castRingHom ℚ) (p := polyS n))
    rw [series_degree] at this
    omega
  obtain ⟨p,hp,_,hirr⟩ := liftPrime _ hpos (series_separable n) ⟨τ,hcyc⟩
  exact ⟨p, hp, hirr⟩

end OMA.R_OeisA217785_conjecture_4_R2_H2_R1
