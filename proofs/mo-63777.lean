import OMAStatements.S_mo_63777
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Polynomial.IrreducibleRing

namespace OMA.P_mo_63777

open Polynomial

private lemma charZero_of_isSemireal (R : Type*) [Field R] [IsSemireal R] : CharZero R := by
  refine ⟨fun n m hnm => ?_⟩
  by_contra hne
  wlog hlt : n < m generalizing n m
  · exact this m n hnm.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hsub : ((m - n : ℕ) : R) = 0 := by
    rw [Nat.cast_sub (le_of_lt hlt), hnm, sub_self]
  have hpos : 0 < m - n := Nat.sub_pos_of_lt hlt
  have hsum : IsSumSq (-1 : R) := by
    have heq : (-1 : R) = ((m - n - 1 : ℕ) : R) := by
      have : m - n = (m - n - 1) + 1 := (Nat.succ_pred_eq_of_pos hpos).symm
      rw [this, Nat.cast_add, Nat.cast_one] at hsub
      linear_combination -hsub
    rw [heq]
    clear hnm hne hlt hsub hpos heq
    induction (m - n - 1) with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact ih.add (by simp)
  exact IsSemireal.not_isSumSq_neg_one R hsum

private lemma x_sq_add_one_irreducible {R : Type*} [Field R] [IsSemireal R] :
    Irreducible (X ^ 2 + 1 : R[X]) := by
  have hdeg : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
  have hne0 : (X ^ 2 + 1 : R[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hnot
    rw [not_or] at hnot
    have ha0 : a ≠ 0 := fun h0 => hne0 (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hne0 (by rw [hab, h0, mul_zero])
    have ha_pos : 0 < a.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit ha0 hnot.1)
    have hb_pos : 0 < b.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit hb0 hnot.2)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have ha1 : a.natDegree = 1 := by omega
    have ha_eq : a = C (a.coeff 0) + C (a.coeff 1) * X := by
      simpa [add_comm] using Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
    have ha_lc : a.coeff 1 ≠ 0 := by
      intro h0
      have hle : (C (a.coeff 0) + C (a.coeff 1) * X).natDegree ≤ 0 := by
        rw [h0, C_0, zero_mul, add_zero]
        exact le_of_eq (Polynomial.natDegree_C (a.coeff 0))
      rw [← ha_eq] at hle
      omega
    let x : R := -a.coeff 0 / a.coeff 1
    have hax : a.eval x = 0 := by
      rw [ha_eq]
      simp only [eval_add, eval_C, eval_mul, eval_X, x]
      field_simp [ha_lc]
      ring
    have hx : (X ^ 2 + 1 : R[X]).eval x = 0 := by
      rw [hab, eval_mul, hax, zero_mul]
    rw [eval_add, eval_pow, eval_X, eval_one] at hx
    have hsq : IsSquare (-1 : R) := ⟨x, by linear_combination -hx⟩
    exact IsSemireal.not_isSumSq_neg_one R hsq.isSumSq

private lemma not_isSquare_neg_of_isSumSq {R : Type*} [Field R] [IsSemireal R]
    {x : R} (hx : IsSumSq x) (hne : x ≠ 0) : ¬ IsSquare (-x) := by
  intro ⟨c, hc⟩
  have h0 : IsSumSq (x + c * c) := hx.add (IsSquare.isSumSq ⟨c, rfl⟩)
  have hsum0 : x + c * c = 0 := by linear_combination -hc
  have : IsSumSq (-1 : R) := by
    have hx_inv : IsSumSq (x⁻¹) := by
      have : x⁻¹ = (x⁻¹) * (x⁻¹) * x := by field_simp
      rw [this]
      exact (IsSquare.isSumSq ⟨x⁻¹, rfl⟩).mul hx
    have hmul := hx_inv.mul (IsSquare.isSumSq ⟨c, rfl⟩)
    have heq : x⁻¹ * (c * c) = -1 := by
      field_simp
      linear_combination -hc
    rwa [heq] at hmul
  exact IsSemireal.not_isSumSq_neg_one R this

private lemma isSquare_of_isSumSq {R : Type*} [Field R] [IsRealClosed R]
    {x : R} (hx : IsSumSq x) : IsSquare x := by
  by_cases h0 : x = 0
  · subst h0; exact IsSquare.zero
  · exact IsSquare.of_not_isSquare_neg (not_isSquare_neg_of_isSumSq hx h0)

private lemma adjoinRoot_basis_repr {R : Type*} [Field R]
    (z : AdjoinRoot (X ^ 2 + 1 : R[X])) :
    ∃ a b : R, z = AdjoinRoot.of (X ^ 2 + 1 : R[X]) a +
      AdjoinRoot.of (X ^ 2 + 1 : R[X]) b * AdjoinRoot.root (X ^ 2 + 1 : R[X]) := by
  induction z using AdjoinRoot.induction_on with
  | ih f =>
    have hmon : (X ^ 2 + 1 : R[X]).Monic := by
      rw [Polynomial.Monic, ← C_1, Polynomial.leadingCoeff_X_pow_add_C (by norm_num)]
    let r := f %ₘ (X ^ 2 + 1 : R[X])
    have hr_deg : r.degree < (X ^ 2 + 1 : R[X]).degree :=
      Polynomial.degree_modByMonic_lt f hmon
    have hdeg2 : (X ^ 2 + 1 : R[X]).degree = 2 := by compute_degree!
    rw [hdeg2] at hr_deg
    have hr_nat : r.natDegree ≤ 1 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have := Polynomial.degree_eq_natDegree hr0
        rw [this] at hr_deg
        exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hr_deg)
    have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hr_nat |>.trans (by ring)
    have hmod : AdjoinRoot.mk (X ^ 2 + 1 : R[X]) f = AdjoinRoot.mk (X ^ 2 + 1 : R[X]) r := by
      exact AdjoinRoot.mk_eq_mk.mpr ⟨f /ₘ (X ^ 2 + 1 : R[X]), by
        have hdiv := Polynomial.modByMonic_add_div f (X ^ 2 + 1 : R[X])
        linear_combination -hdiv⟩
    refine ⟨r.coeff 0, r.coeff 1, ?_⟩
    rw [hmod]
    conv_lhs => rw [hr_eq, map_add, map_mul]
    simp only [AdjoinRoot.mk_C, AdjoinRoot.mk_X]

private lemma adjoinRoot_of_inj_and_linear_indep {R : Type*} [Field R] [IsSemireal R]
    {a b : R}
    (h : AdjoinRoot.of (X ^ 2 + 1 : R[X]) a +
      AdjoinRoot.of (X ^ 2 + 1 : R[X]) b * AdjoinRoot.root (X ^ 2 + 1 : R[X]) = 0) :
    a = 0 ∧ b = 0 := by
  have : Fact (Irreducible (X ^ 2 + 1 : R[X])) := ⟨x_sq_add_one_irreducible⟩
  have h1 : (X ^ 2 + 1 : R[X]) ∣ C a + C b * X := by
    have hmk : AdjoinRoot.mk (X ^ 2 + 1 : R[X]) (C a + C b * X) = 0 := by
      simpa [map_add, map_mul] using h
    exact AdjoinRoot.mk_eq_zero.mp hmk
  have hdeg_le : (C a + C b * X).natDegree ≤ 1 := by compute_degree!
  have hzero : C a + C b * X = 0 := by
    by_contra hne
    have h2 := Polynomial.natDegree_le_of_dvd h1 hne
    have hdeg2 : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
    omega
  have ha : a = 0 := by
    have := congrArg (fun p : R[X] => p.coeff 0) hzero
    simpa using this
  have hb : b = 0 := by
    have := congrArg (fun p : R[X] => p.coeff 1) hzero
    simpa using this
  exact ⟨ha, hb⟩

private lemma adjoinRoot_exists_sq {R : Type*} [Field R] [IsRealClosed R]
    (z : AdjoinRoot (X ^ 2 + 1 : R[X])) :
    ∃ w : AdjoinRoot (X ^ 2 + 1 : R[X]), w ^ 2 = z := by
  have : CharZero R := charZero_of_isSemireal R
  obtain ⟨a, b, rfl⟩ := adjoinRoot_basis_repr z
  let i := AdjoinRoot.root (X ^ 2 + 1 : R[X])
  let of := AdjoinRoot.of (X ^ 2 + 1 : R[X])
  have hi2 : i ^ 2 = -1 := by
    have h0 : (X ^ 2 + 1 : R[X]).eval₂ (AdjoinRoot.of _) i = 0 := AdjoinRoot.eval₂_root _
    have h1 : i ^ 2 + 1 = 0 := by simpa [i] using h0
    linear_combination h1
  have hsumsq : IsSumSq (a ^ 2 + b ^ 2) :=
    (IsSquare.isSumSq ⟨a, sq a⟩).add (IsSquare.isSumSq ⟨b, sq b⟩)
  obtain ⟨r, hr⟩ := isSquare_of_isSumSq hsumsq
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by linear_combination -hr
  have htwo_sq : IsSquare (2 : R) := by
    have : IsSumSq ((1 : R) + 1) :=
      (IsSquare.isSumSq (IsSquare.one (α := R))).add (IsSquare.isSumSq (IsSquare.one (α := R)))
    rw [one_add_one_eq_two] at this
    exact isSquare_of_isSumSq this
  obtain ⟨s, hs⟩ := htwo_sq
  have hs2 : s ^ 2 = 2 := by linear_combination -hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs2
    norm_num at hs2
  have hchoose_r : ∃ r' : R, r' ^ 2 = a ^ 2 + b ^ 2 ∧ IsSquare (r' + a) := by
    by_cases h1 : IsSquare (r + a)
    · exact ⟨r, hr2, h1⟩
    · have hneg : IsSquare (-(r + a)) := IsRealClosed.isSquare_neg_of_not_isSquare h1
      have hne : r + a ≠ 0 := by
        intro h0
        rw [h0] at h1
        exact h1 IsSquare.zero
      obtain ⟨c, hc⟩ := hneg
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0] at hc
        apply hne
        linear_combination -hc
      refine ⟨-r, by linear_combination hr2, ⟨b / c, ?_⟩⟩
      have hprod : (-r + a) * (-(r + a)) = b ^ 2 := by
        linear_combination hr2
      have hc2 : c ^ 2 = -(r + a) := by linear_combination -hc
      rw [← hc2] at hprod
      field_simp [hc0]
      exact hprod
  obtain ⟨r', hr'2, ⟨u, hu⟩⟩ := hchoose_r
  have hu2 : u ^ 2 = r' + a := by linear_combination -hu
  by_cases hu0 : u = 0
  · rw [hu0, zero_pow two_ne_zero] at hu2
    have hb0 : b = 0 := by
      have : b ^ 2 = 0 := by linear_combination -hr'2 - (r' - a) * hu2
      exact sq_eq_zero_iff.mp this
    rw [hb0, map_zero, zero_mul, add_zero]
    rcases IsRealClosed.isSquare_or_isSquare_neg a with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨of t, by rw [← map_pow]; congr 1; linear_combination -ht⟩
    · refine ⟨of t * i, ?_⟩
      rw [mul_pow, ← map_pow, hi2]
      have : t ^ 2 = -a := by linear_combination -ht
      rw [this, map_neg, mul_neg_one, neg_neg]
  · refine ⟨of (u / s) + of (b / (u * s)) * i, ?_⟩
    have hsq_exp : (of (u / s) + of (b / (u * s)) * i) ^ 2 =
        of ((u / s) ^ 2 - (b / (u * s)) ^ 2) + of (2 * (u / s) * (b / (u * s))) * i := by
      rw [add_sq, mul_pow, hi2]
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      ring
    rw [hsq_exp]
    congr 1
    · congr 1
      field_simp [hu0, hs0]
      rw [hs2]
      calc u ^ 4 - b ^ 2 = (u ^ 2) ^ 2 - b ^ 2 := by ring
        _ = (r' + a) ^ 2 - b ^ 2 := by rw [hu2]
        _ = 2 * a * (r' + a) := by linear_combination hr'2
        _ = u ^ 2 * 2 * a := by rw [hu2]; ring
    · congr 2
      field_simp [hu0, hs0]
      rw [hs2]

private lemma adjoinRoot_no_deg_two_ext {R : Type*} [Field R] [IsRealClosed R]
    [Fact (Irreducible (X ^ 2 + 1 : R[X]))]
    {E : Type*} [Field E] [Algebra (AdjoinRoot (X ^ 2 + 1 : R[X])) E] :
    Module.finrank (AdjoinRoot (X ^ 2 + 1 : R[X])) E ≠ 2 := by
  let K := AdjoinRoot (X ^ 2 + 1 : R[X])
  intro hfin
  have : CharZero R := charZero_of_isSemireal R
  have : CharZero K := ⟨fun m n h => Nat.cast_injective (R := R) ((algebraMap R K).injective (by simpa using h))⟩
  have h1lt : 1 < Module.finrank K E := by rw [hfin]; norm_num
  have hex : ∃ α : E, α ∉ (⊥ : Subalgebra K E) := by
    by_contra h
    push Not at h
    have htop : (⊥ : Subalgebra K E).toSubmodule = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact h x
    have h1 : Module.finrank K E = 1 := by
      rw [← finrank_top K E, ← htop]
      exact Subalgebra.finrank_bot
    omega
  obtain ⟨α, hα⟩ := hex
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (by omega)
  let p := minpoly K α
  have hirr : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hp_dvd : p.natDegree ∣ Module.finrank K E :=
    minpoly.degree_dvd (Algebra.IsIntegral.isIntegral α)
  rw [hfin] at hp_dvd
  have hp_ne1 : p.natDegree ≠ 1 := by
    intro h1
    apply hα
    have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) α)
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
    have hlc : p.coeff 1 = 1 := by
      rw [← h1, ← Polynomial.leadingCoeff]; exact hmon.leadingCoeff
    rw [hlc, C_1, one_mul] at hlin
    have heval := minpoly.aeval K α
    change Polynomial.aeval α p = 0 at heval
    rw [hlin, map_add, aeval_X, aeval_C] at heval
    have hα_eq : α = algebraMap K E (-p.coeff 0) := by
      rw [map_neg]
      linear_combination heval
    rw [hα_eq]
    exact Subalgebra.algebraMap_mem _ _
  have hp_deg2 : p.natDegree = 2 := by
    have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)
    have hle : p.natDegree ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd
    omega
  have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) α)
  let b := p.coeff 1
  let c := p.coeff 0
  have hp_eq : p = X ^ 2 + C b * X + C c := by

    have hcoeff : p.natDegree ≤ 2 := le_of_eq hp_deg2
    ext k
    rcases lt_trichotomy k 2 with hk | rfl | hk
    · interval_cases k <;> simp [b, c, coeff_X_pow, coeff_C]
    · simp only [coeff_add, coeff_X_pow, ↓reduceIte, coeff_C_mul_X, coeff_C]
      have hlc : p.coeff 2 = 1 := by
        have h1 : p.coeff p.natDegree = 1 := hmon.leadingCoeff
        rwa [hp_deg2] at h1
      simp [hlc]
    · have : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this, coeff_X_pow, coeff_C, Nat.ne_of_gt hk, coeff_X, show (1 : ℕ) ≠ k by omega, show k ≠ 0 by omega]
  obtain ⟨w, hw⟩ := adjoinRoot_exists_sq (b ^ 2 - 4 * c)
  let r : K := (-b + w) / 2
  have hroot : p.IsRoot r := by
    rw [Polynomial.IsRoot, hp_eq]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    calc ((-b + w) / 2) ^ 2 + b * ((-b + w) / 2) + c
        = (w ^ 2 - (b ^ 2 - 4 * c)) / 4 := by field_simp [h2]; ring
      _ = 0 := by rw [hw, sub_self, zero_div]
  have hdvd : X - C r ∣ p := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hirr.dvd_iff.mp hdvd with hunit | hassoc
  · have hdeg0 : (X - C r).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hdeg1 : (X - C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    omega
  · obtain ⟨u, hu⟩ := hassoc
    have hdeg1 : p.natDegree = (X - C r).natDegree := by
      rw [← hu, Polynomial.natDegree_mul (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)) u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    have hdegX : (X - C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    omega

private lemma no_odd_finrank_gt_one {R : Type*} [Field R] [IsRealClosed R]
    {F : Type*} [Field F] [Algebra R F] (hodd : Odd (Module.finrank R F)) :
    Module.finrank R F = 1 := by
  have : CharZero R := charZero_of_isSemireal R
  have hpos : 0 < Module.finrank R F := Nat.pos_of_ne_zero (by
    intro h0
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd)
  have : FiniteDimensional R F := Module.finite_of_finrank_pos hpos
  obtain ⟨α, hα⟩ := Field.exists_primitive_element R F
  have hdeg : (minpoly R α).natDegree = Module.finrank R F := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := R) α)
    rw [hα, IntermediateField.finrank_top'] at h1
    exact h1.symm
  rw [← hdeg] at hodd ⊢
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
  have hirr := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := R) α)
  by_contra hne1
  have hgt1 : 1 < (minpoly R α).natDegree := by
    have := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := R) α)
    omega
  have hdvd : X - C r ∣ minpoly R α := Polynomial.dvd_iff_isRoot.mpr hr
  rcases hirr.dvd_iff.mp hdvd with hunit | hassoc
  · have hdeg0 : (X - C r).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hdeg1 : (X - C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    omega
  · obtain ⟨u, hu⟩ := hassoc
    have hdeg1 : (minpoly R α).natDegree = (X - C r).natDegree := by
      rw [← hu, Polynomial.natDegree_mul (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := R) α)) u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    have hdegX : (X - C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    omega

private lemma isAlgClosed_adjoinRoot {R : Type*} [Field R] [IsRealClosed R]
    [Fact (Irreducible (X ^ 2 + 1 : R[X]))] :
    IsAlgClosed (AdjoinRoot (X ^ 2 + 1 : R[X])) := by
  let K := AdjoinRoot (X ^ 2 + 1 : R[X])
  refine IsAlgClosed.of_exists_root _ fun f hdeg hirr => ?_
  have : CharZero R := charZero_of_isSemireal R
  have : CharZero K := ⟨fun m n h => Nat.cast_injective (R := R) ((algebraMap R K).injective (by simpa using h))⟩
  have hφ_eval : (X ^ 2 + 1 : R[X]).eval₂ (Algebra.ofId R K).toRingHom (-AdjoinRoot.root _) = 0 := by
    have h0 : (X ^ 2 + 1 : R[X]).eval₂ (AdjoinRoot.of _) (AdjoinRoot.root _) = 0 :=
      AdjoinRoot.eval₂_root _
    simpa using h0
  let φ : K →ₐ[R] K :=
    AdjoinRoot.liftAlgHom (X ^ 2 + 1 : R[X]) (Algebra.ofId R K) (-AdjoinRoot.root _) hφ_eval
  have hφ_root : φ (AdjoinRoot.root (X ^ 2 + 1 : R[X])) = -AdjoinRoot.root (X ^ 2 + 1 : R[X]) :=
    AdjoinRoot.lift_root (h := hφ_eval)
  have hφ_of (a : R) : φ (AdjoinRoot.of (X ^ 2 + 1 : R[X]) a) = AdjoinRoot.of (X ^ 2 + 1 : R[X]) a :=
    AdjoinRoot.lift_of (h := hφ_eval)
  have hφ_idem : φ.comp φ = AlgHom.id R K := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, hφ_root, map_neg, hφ_root, neg_neg, AlgHom.id_apply]
  let σ : K ≃ₐ[R] K := AlgEquiv.ofAlgHom φ φ hφ_idem hφ_idem
  have hσ_idem : ∀ z : K, σ (σ z) = z := fun z => AlgHom.congr_fun hφ_idem z
  let fσ := f.map σ.toRingHom
  let gK : K[X] := f * fσ
  have hgK_inv : gK.map σ.toRingHom = gK := by
    simp only [gK, fσ, Polynomial.map_mul, Polynomial.map_map]
    have hcomp : σ.toRingHom.comp σ.toRingHom = RingHom.id K := RingHom.ext fun z => hσ_idem z
    rw [hcomp, Polynomial.map_id, mul_comm]
  have hgK_mem : ∀ k : ℕ, ∃ c : R, gK.coeff k = algebraMap R K c := by
    intro k
    obtain ⟨a, b, hab⟩ := adjoinRoot_basis_repr (gK.coeff k)
    have hfix : σ (gK.coeff k) = gK.coeff k := by
      have := congrArg (fun p : K[X] => p.coeff k) hgK_inv
      simpa [Polynomial.coeff_map] using this
    rw [hab] at hfix
    have hσ_ab : σ (AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _) =
        AdjoinRoot.of _ a - AdjoinRoot.of _ b * AdjoinRoot.root _ := by
      change φ (AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _) = _
      rw [map_add, map_mul, hφ_of, hφ_of, hφ_root]
      ring
    rw [hσ_ab] at hfix
    have hdiff : AdjoinRoot.of (X ^ 2 + 1 : R[X]) (0 : R) +
        AdjoinRoot.of (X ^ 2 + 1 : R[X]) (2 * b) * AdjoinRoot.root (X ^ 2 + 1 : R[X]) = 0 := by
      simp only [map_zero, map_mul, map_ofNat, zero_add]
      linear_combination -hfix
    have hb0 : 2 * b = 0 := (adjoinRoot_of_inj_and_linear_indep hdiff).2
    have hb : b = 0 := (mul_eq_zero.mp hb0).resolve_left two_ne_zero
    refine ⟨a, ?_⟩
    rw [hab, hb, map_zero, zero_mul, add_zero]
    rfl
  let g : R[X] := ∑ k ∈ Finset.range (gK.natDegree + 1),
    C (hgK_mem k).choose * X ^ k
  have hg_map : g.map (algebraMap R K) = gK := by
    ext k
    simp only [g, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hk : k < gK.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]; exact (hgK_mem k).choose_spec.symm
      · intro j _ hjk; simp [hjk.symm]
      · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro j hj
        have hjk : j ≠ k := by
          intro heq; subst heq; exact hk (Finset.mem_range.mp hj)
        simp [hjk.symm]
  let h : R[X] := (X ^ 2 + 1 : R[X]) * g
  have hg_ne : g ≠ 0 := by
    intro h0
    have : gK = 0 := by rw [← hg_map, h0, Polynomial.map_zero]
    have hf0 : f = 0 := by
      rcases mul_eq_zero.mp this with h1 | h2
      · exact h1
      · have := congrArg (Polynomial.map σ.toRingHom) h2
        simpa [fσ, Polynomial.map_map, show σ.toRingHom.comp σ.toRingHom = RingHom.id K from
          RingHom.ext fun z => hσ_idem z] using this
    exact hirr.ne_zero hf0
  have hh_ne : h ≠ 0 := mul_ne_zero (x_sq_add_one_irreducible (R := R)).ne_zero hg_ne
  let L := Polynomial.SplittingField h
  have : IsGalois R L := {}
  have hhL_ne : h.map (algebraMap R L) ≠ 0 := Polynomial.map_ne_zero hh_ne
  have h_splits_L : ((X ^ 2 + 1 : R[X]).map (algebraMap R L)).Splits :=
    Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits h) hhL_ne
      (Polynomial.map_dvd (algebraMap R L) (dvd_mul_right _ _))
  obtain ⟨iL, hiL⟩ := Polynomial.Splits.exists_eval_eq_zero h_splits_L (by
    intro h0
    have h1 : ((X ^ 2 + 1 : R[X]).map (algebraMap R L)).natDegree = 0 := by
      rw [Polynomial.natDegree, h0]; rfl
    rw [Polynomial.natDegree_map] at h1
    have h2 : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
    omega)
  let embKL : K →ₐ[R] L := AdjoinRoot.liftAlgHom (X ^ 2 + 1 : R[X]) (Algebra.ofId R L) iL (by
    simpa [Polynomial.eval_map] using hiL)
  let _ : Algebra K L := embKL.toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' embKL.comp_algebraMap.symm
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite R K L
  have : IsGalois K L := IsGalois.tower_top_of_isGalois R K L
  let G := (L ≃ₐ[R] L)
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
  let F := IntermediateField.fixedField (P : Subgroup G)
  have hF_idx : Module.finrank R F = (P : Subgroup G).index := by
    have hmul1 : Module.finrank R F * Module.finrank F L = Module.finrank R L :=
      Module.finrank_mul_finrank R F L
    have hFL : Module.finrank F L = Nat.card (P : Subgroup G) :=
      IntermediateField.finrank_fixedField_eq_card (P : Subgroup G)
    have hRL : Module.finrank R L = Nat.card G := (IsGalois.card_aut_eq_finrank R L).symm
    have hmul2 : Nat.card (P : Subgroup G) * (P : Subgroup G).index = Nat.card G :=
      Subgroup.card_mul_index (P : Subgroup G)
    have hpos : 0 < Nat.card (P : Subgroup G) := by
      rw [← hFL]; exact Module.finrank_pos
    rw [hFL, hRL, ← hmul2] at hmul1
    exact Nat.mul_right_cancel hpos (by rw [hmul1, mul_comm])
  have hF_odd : Odd (Module.finrank R F) := by
    rw [hF_idx]
    exact Nat.not_even_iff_odd.mp (fun hev => P.not_dvd_index (even_iff_two_dvd.mp hev))
  have hG_2group : IsPGroup 2 G := by
    have hidx1 : (P : Subgroup G).index = 1 := by
      rw [← hF_idx]
      exact no_odd_finrank_gt_one hF_odd
    have hP_top : (P : Subgroup G) = ⊤ := Subgroup.index_eq_one.mp hidx1
    intro g
    obtain ⟨k, hk⟩ := P.isPGroup' ⟨g, hP_top ▸ Subgroup.mem_top g⟩
    exact ⟨k, Subtype.ext_iff.mp hk⟩
  let GK := (L ≃ₐ[K] L)
  let toG : GK →* G := AlgEquiv.restrictScalarsHom R
  have htoG_inj : Function.Injective toG := fun φ ψ h => by
    ext x; exact congrArg (fun f : G => f x) h
  have hGK_2group : IsPGroup 2 GK := hG_2group.of_injective toG htoG_inj
  have hfin_KL : Module.finrank K L = 1 := by
    by_contra hne1
    have h1lt : 1 < Module.finrank K L := by
      have := Module.finrank_pos (R := K) (M := L)
      omega
    have hcard_eq : Nat.card GK = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
    have h1lt_card : 1 < Nat.card GK := by omega
    obtain ⟨m, hm_card⟩ := hGK_2group.exists_card_eq
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm_card
      omega
    obtain ⟨H, hH_card⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card
      Nat.prime_two hGK_2group (n := m - 1) (by rw [hm_card]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1))
    let E := IntermediateField.fixedField H
    have hE_fin : Module.finrank K E = H.index := by
      have hmul1 : Module.finrank K E * Module.finrank E L = Module.finrank K L :=
        Module.finrank_mul_finrank K E L
      have hEL : Module.finrank E L = Nat.card H :=
        IntermediateField.finrank_fixedField_eq_card H
      have hKL : Module.finrank K L = Nat.card GK := hcard_eq.symm
      have hmul2 : Nat.card H * H.index = Nat.card GK := Subgroup.card_mul_index H
      have hpos : 0 < Nat.card H := by rw [← hEL]; exact Module.finrank_pos
      rw [hEL, hKL, ← hmul2] at hmul1
      exact Nat.mul_right_cancel hpos (by rw [hmul1, mul_comm])
    have hH_idx : H.index = 2 := by
      have hmul := Subgroup.card_mul_index H
      rw [hH_card, hm_card] at hmul
      have hm1 : m = (m - 1) + 1 := (Nat.succ_pred_eq_of_pos hm_pos).symm
      conv_rhs at hmul => rw [hm1, pow_succ]
      exact Nat.mul_left_cancel (pow_pos (by norm_num) (m - 1)) hmul
    rw [hH_idx] at hE_fin
    exact adjoinRoot_no_deg_two_ext hE_fin
  have hgL_splits : (g.map (algebraMap R L)).Splits :=
    Polynomial.Splits.of_dvd (Polynomial.SplittingField.splits h) hhL_ne
      (Polynomial.map_dvd (algebraMap R L) (dvd_mul_left _ _))
  have hfL_splits : (f.map (algebraMap K L)).Splits := by
    have hdvd : f.map (algebraMap K L) ∣ g.map (algebraMap R L) := by
      have : g.map (algebraMap R L) = gK.map (algebraMap K L) := by
        rw [← hg_map, Polynomial.map_map, IsScalarTower.algebraMap_eq R K L]
      rw [this]
      exact Polynomial.map_dvd (algebraMap K L) (dvd_mul_right f fσ)
    exact Polynomial.Splits.of_dvd hgL_splits (Polynomial.map_ne_zero hg_ne) hdvd
  have hfL_pos : 0 < (f.map (algebraMap K L)).natDegree := by
    simpa [Polynomial.natDegree_map] using hirr.natDegree_pos
  obtain ⟨rL, hrL⟩ := Polynomial.Splits.exists_eval_eq_zero hfL_splits (by
    intro h0
    have h1 : (f.map (algebraMap K L)).natDegree = 0 := by rw [Polynomial.natDegree, h0]; rfl
    omega)
  have hK_top : (⊥ : IntermediateField K L) = ⊤ := by
    have htop1 : Module.finrank K (⊤ : IntermediateField K L) = 1 := by
      rw [IntermediateField.finrank_top']
      exact hfin_KL
    exact ((IntermediateField.finrank_eq_one_iff).mp htop1).symm
  have hrL_mem : rL ∈ (⊥ : IntermediateField K L) := by rw [hK_top]; trivial
  obtain ⟨rK, rfl⟩ := IntermediateField.mem_bot.mp hrL_mem
  refine ⟨rK, ?_⟩
  have hev : (f.map (algebraMap K L)).eval (algebraMap K L rK) =
      algebraMap K L (f.eval rK) := by
    simp [Polynomial.eval_map]
  rw [hev] at hrL
  exact (algebraMap K L).injective (by simpa using hrL)

private lemma isRealClosed_of_adjoinRoot_isAlgClosed {R : Type*} [Field R] [IsSemireal R]
    [Fact (Irreducible (X ^ 2 + 1 : R[X]))]
    (hclosed : IsAlgClosed (AdjoinRoot (X ^ 2 + 1 : R[X]))) :
    IsRealClosed R where
  isSquare_or_isSquare_neg x := by
    let K := AdjoinRoot (X ^ 2 + 1 : R[X])
    have : CharZero R := charZero_of_isSemireal R
    have := hclosed
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ 2 - C (algebraMap R K x)) (by
      intro h0
      have h1 : (X ^ 2 - C (algebraMap R K x)).natDegree = 0 := by
        rw [Polynomial.natDegree, h0]; rfl
      have h2 : (X ^ 2 - C (algebraMap R K x)).natDegree = 2 := by compute_degree!
      omega)
    obtain ⟨a, b, rfl⟩ := adjoinRoot_basis_repr w
    let i := AdjoinRoot.root (X ^ 2 + 1 : R[X])
    let of := AdjoinRoot.of (X ^ 2 + 1 : R[X])
    have hi2 : i ^ 2 = -1 := by
      have h0 : (X ^ 2 + 1 : R[X]).eval₂ (AdjoinRoot.of _) i = 0 := AdjoinRoot.eval₂_root _
      have h1 : i ^ 2 + 1 = 0 := by simpa [i] using h0
      linear_combination h1
    have hw_eq : (of a + of b * i) ^ 2 = of x := by
      have h1 : (of a + of b * i) ^ 2 - algebraMap R K x = 0 := by simpa [of, i] using hw
      change (of a + of b * i) ^ 2 - of x = 0 at h1
      linear_combination h1
    have hdiff : of (a ^ 2 - b ^ 2 - x) + of (2 * a * b) * i = 0 := by
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      have h2 : (of a + of b * i) ^ 2 = of a ^ 2 - of b ^ 2 + 2 * of a * of b * i := by
        rw [add_sq, mul_pow, hi2]; ring
      linear_combination -h2 + hw_eq
    have ⟨hab1, hab2⟩ := adjoinRoot_of_inj_and_linear_indep hdiff
    rcases mul_eq_zero.mp hab2 with h2a | hb0
    · have ha0 : a = 0 := (mul_eq_zero.mp h2a).resolve_left two_ne_zero
      right
      refine ⟨b, ?_⟩
      rw [ha0] at hab1
      linear_combination hab1
    · left
      refine ⟨a, ?_⟩
      rw [hb0] at hab1
      linear_combination -hab1
  exists_isRoot_of_odd_natDegree {f} hf := by
    let K := AdjoinRoot (X ^ 2 + 1 : R[X])
    have := hclosed
    have hK_fin : Module.finrank R K = 2 := by
      have hmon : (X ^ 2 + 1 : R[X]).Monic := by
        rw [Polynomial.Monic, ← C_1, Polynomial.leadingCoeff_X_pow_add_C (by norm_num)]
      have h1 := (AdjoinRoot.powerBasis (f := (X ^ 2 + 1 : R[X])) hmon.ne_zero).finrank
      rw [AdjoinRoot.powerBasis_dim] at h1
      have hdeg : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
      rw [hdeg] at h1
      exact h1
    suffices ∀ n : ℕ, ∀ f : R[X], f.natDegree = n → Odd f.natDegree → ∃ x, f.IsRoot x from
      this f.natDegree f rfl hf
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hfn hf_odd
      by_cases hirr : Irreducible f
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero K f (by
          intro h0
          have h1 : f.natDegree = 0 := by rw [Polynomial.natDegree, h0]; rfl
          rw [h1] at hf_odd
          exact Nat.not_odd_zero hf_odd)
        have : FiniteDimensional R K := Module.finite_of_finrank_pos (by omega)
        have : Algebra.IsIntegral R K := Algebra.IsIntegral.of_finite R K
        have hdvd : (minpoly R z).natDegree ∣ Module.finrank R K :=
          minpoly.degree_dvd (Algebra.IsIntegral.isIntegral z)
        rw [hK_fin] at hdvd
        have hmin_dvd : minpoly R z ∣ f := minpoly.dvd R z hz
        have hmin_pos : 0 < (minpoly R z).natDegree :=
          minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral z)
        have hmin_eq : (minpoly R z).natDegree = f.natDegree := by
          rcases hirr.dvd_iff.mp hmin_dvd with hunit | hassoc
          · have : (minpoly R z).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
            omega
          · obtain ⟨u, hu⟩ := hassoc
            rw [← hu, Polynomial.natDegree_mul (fun h0 => by
                rw [h0, natDegree_zero] at hf_odd
                exact Nat.not_odd_zero hf_odd) u.ne_zero,
              Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
        have hmin_odd : Odd (minpoly R z).natDegree := hmin_eq ▸ hf_odd
        have hmin_le : (minpoly R z).natDegree ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have hmin_1 : (minpoly R z).natDegree = 1 := by
          rcases hmin_odd with ⟨k, hk⟩
          omega
        have hz_mem : z ∈ (⊥ : Subalgebra R K) := by
          have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := R) z)
          have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hmin_1)
          have hlc : (minpoly R z).coeff 1 = 1 := by
            rw [← hmin_1, ← Polynomial.leadingCoeff]; exact hmon.leadingCoeff
          rw [hlc, C_1, one_mul] at hlin
          have heval := minpoly.aeval R z
          rw [hlin, map_add, aeval_X, aeval_C] at heval
          have hz_eq : z = algebraMap R K (-(minpoly R z).coeff 0) := by
            rw [map_neg]; linear_combination heval
          rw [hz_eq]
          exact Subalgebra.algebraMap_mem _ _
        obtain ⟨r, rfl⟩ := hz_mem
        refine ⟨r, ?_⟩
        rw [Polynomial.IsRoot]
        have hz' : Polynomial.aeval (algebraMap R K r) f = 0 := hz
        have hev : Polynomial.aeval (algebraMap R K r) f = algebraMap R K (f.eval r) := by
          simp [Polynomial.aeval_algebraMap_apply]
        rw [hev] at hz'
        exact (algebraMap R K).injective (by simpa using hz')
      · have hf_pos : 0 < f.natDegree := by
          by_contra h0
          have : f.natDegree = 0 := by omega
          rw [this] at hf_odd
          exact Nat.not_odd_zero hf_odd
        have hf_nu : ¬ IsUnit f := fun hu => by
          have : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        have hnot := not_and_or.mp (irreducible_iff.not.mp hirr)
        have hex_mul : ¬ ∀ ⦃a b : R[X]⦄, f = a * b → IsUnit a ∨ IsUnit b :=
          hnot.resolve_left (not_not.mpr hf_nu)
        push Not at hex_mul
        obtain ⟨p, q, hpq, hp_nu, hq_nu⟩ := hex_mul
        have hp_ne : p ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hpq
          rw [hpq, natDegree_zero] at hf_odd
          exact Nat.not_odd_zero hf_odd
        have hq_ne : q ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hpq
          rw [hpq, natDegree_zero] at hf_odd
          exact Nat.not_odd_zero hf_odd
        have hdeg_add : f.natDegree = p.natDegree + q.natDegree := by
          rw [hpq, Polynomial.natDegree_mul hp_ne hq_ne]
        have hp_pos : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
          (Polynomial.degree_pos_of_ne_zero_of_nonunit hp_ne hp_nu)
        have hq_pos : 0 < q.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
          (Polynomial.degree_pos_of_ne_zero_of_nonunit hq_ne hq_nu)
        rw [hdeg_add] at hf_odd
        rcases Nat.even_or_odd p.natDegree with hp_even | hp_odd
        · have hq_odd : Odd q.natDegree := by
            rcases hp_even with ⟨a, ha⟩
            rcases hf_odd with ⟨b, hb⟩
            exact ⟨b - a, by omega⟩
          obtain ⟨r, hr⟩ := ih q.natDegree (by omega) q rfl hq_odd
          exact ⟨r, by rw [Polynomial.IsRoot, hpq, eval_mul, hr, mul_zero]⟩
        · obtain ⟨r, hr⟩ := ih p.natDegree (by omega) p rfl hp_odd
          exact ⟨r, by rw [Polynomial.IsRoot, hpq, eval_mul, hr, zero_mul]⟩

end OMA.P_mo_63777

theorem OMA.solution : type_of% @OMA.S_mo_63777.main :=
  ⟨fun {_} _ _ => OMA.P_mo_63777.x_sq_add_one_irreducible,
   fun {_} _ _ _ => OMA.P_mo_63777.isAlgClosed_adjoinRoot,
   fun {_} _ _ _ h => OMA.P_mo_63777.isRealClosed_of_adjoinRoot_isAlgClosed h⟩
