import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2_H1_R1

/-!
# Real Algebraic Hypersurface Transfer (`Erdos101.erdos_101.R20.H2.R3.H2.R1.H1.R2.H1.R1.H2`)
-/

namespace OMA.Erdos101RealAlgTransfer

open scoped Classical

private def AlgIndepOn {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) : Prop :=
  Function.Injective (MvPolynomial.aeval (R := ℚ) (fun i : S => u i.1))

private lemma mvPolynomial_eq_C_of_isEmpty {ι R : Type*} [CommSemiring R] [IsEmpty ι]
    (p : MvPolynomial ι R) : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
  | mul_X p i => exact isEmptyElim i

private lemma algIndepOn_empty {m : ℕ} (u : Fin m → ℝ) : AlgIndepOn u ∅ := by
  intro p₁ p₂ h
  have : IsEmpty (↥(∅ : Finset (Fin m))) := ⟨fun ⟨_, hi⟩ => Finset.notMem_empty _ hi⟩
  have hp₁ := mvPolynomial_eq_C_of_isEmpty p₁
  have hp₂ := mvPolynomial_eq_C_of_isEmpty p₂
  rw [hp₁, hp₂, MvPolynomial.aeval_C, MvPolynomial.aeval_C] at h
  have hcoeff : MvPolynomial.constantCoeff p₁ = MvPolynomial.constantCoeff p₂ :=
    (algebraMap ℚ ℝ).injective h
  rw [hp₁, hp₂, hcoeff]

private noncomputable def ratFuncField {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) :
    IntermediateField ℚ ℝ where
  carrier :=
    {x : ℝ | ∃ P Q : MvPolynomial S ℚ,
      MvPolynomial.aeval (fun i : S => u i.1) Q ≠ 0 ∧
      x = MvPolynomial.aeval (fun i : S => u i.1) P /
          MvPolynomial.aeval (fun i : S => u i.1) Q}
  algebraMap_mem' r := ⟨MvPolynomial.C r, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, ?_, ?_⟩
    · simp [hQ₁, hQ₂]
    · simp only [map_add, map_mul]
      field_simp
  mul_mem' := by
    rintro x y ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
    · simp [hQ₁, hQ₂]
    · simp only [map_mul]
      field_simp
  inv_mem' := by
    rintro x ⟨P, Q, hQ, rfl⟩
    by_cases hP : MvPolynomial.aeval (fun i : S => u i.1) P = 0
    · refine ⟨0, 1, by simp, ?_⟩
      simp [hP]
    · exact ⟨Q, P, hP, by rw [inv_div]⟩

private noncomputable def ratFuncHom {m : ℕ} (u : Fin m → ℝ) (S : Finset (Fin m)) :
    MvPolynomial S ℚ →+* ratFuncField u S where
  toFun P := ⟨MvPolynomial.aeval (fun i : S => u i.1) P, P, 1, by simp, by simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' P Q := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' P Q := Subtype.ext (by simp)

private lemma ratFuncHom_injective {m : ℕ} {u : Fin m → ℝ} {S : Finset (Fin m)}
    (hS : AlgIndepOn u S) : Function.Injective (ratFuncHom u S) := by
  intro P Q h
  exact hS (congrArg Subtype.val h)

private lemma mem_ratFuncField_of_mem {m : ℕ} (u : Fin m → ℝ) {S : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ S) : u i ∈ ratFuncField u S :=
  ⟨MvPolynomial.X ⟨i, hi⟩, 1, by simp, by simp⟩

private lemma clear_poly_denom {m : ℕ} {u : Fin m → ℝ} {S : Finset (Fin m)}
    (f : Polynomial (ratFuncField u S)) :
    ∃ (d : MvPolynomial S ℚ) (F : Polynomial (MvPolynomial S ℚ)),
      ratFuncHom u S d ≠ 0 ∧ Polynomial.C (ratFuncHom u S d) * f = F.map (ratFuncHom u S) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨dp, Fp, hdp, hFp⟩ := ihp
    obtain ⟨dq, Fq, hdq, hFq⟩ := ihq
    refine ⟨dp * dq, Polynomial.C dq * Fp + Polynomial.C dp * Fq, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hdp hdq
    · simp only [map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
      have h1 : Polynomial.C (ratFuncHom u S dq) * (Polynomial.C (ratFuncHom u S dp) * p) =
          Polynomial.C (ratFuncHom u S dq) * Fp.map (ratFuncHom u S) := by
        rw [hFp]
      have h2 : Polynomial.C (ratFuncHom u S dp) * (Polynomial.C (ratFuncHom u S dq) * q) =
          Polynomial.C (ratFuncHom u S dp) * Fq.map (ratFuncHom u S) := by
        rw [hFq]
      calc
        Polynomial.C (ratFuncHom u S dp) * Polynomial.C (ratFuncHom u S dq) * (p + q)
            = Polynomial.C (ratFuncHom u S dq) * (Polynomial.C (ratFuncHom u S dp) * p) +
              Polynomial.C (ratFuncHom u S dp) * (Polynomial.C (ratFuncHom u S dq) * q) := by
              ring
        _ = Polynomial.C (ratFuncHom u S dq) * Fp.map (ratFuncHom u S) +
              Polynomial.C (ratFuncHom u S dp) * Fq.map (ratFuncHom u S) := by
              rw [h1, h2]
  | monomial n c =>
    rcases c.2 with ⟨P, Q, hQ, hc⟩
    have hd : ratFuncHom u S Q ≠ 0 := fun h => hQ (congrArg Subtype.val h)
    refine ⟨Q, Polynomial.monomial n P, hd, ?_⟩
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    apply Subtype.ext
    change MvPolynomial.aeval (fun i : S => u i.1) Q * (c : ℝ) =
      MvPolynomial.aeval (fun i : S => u i.1) P
    rw [hc, mul_div_cancel₀ _ hQ]

private lemma isAlgebraic_of_max_algIndep {m : ℕ} {u : Fin m → ℝ} {S : Finset (Fin m)}
    (hS : AlgIndepOn u S) (hmax : ∀ T : Finset (Fin m), AlgIndepOn u T → T.card ≤ S.card)
    (j : Fin m) : IsAlgebraic (ratFuncField u S) (u j) := by
  by_cases hj : j ∈ S
  · let y : ratFuncField u S := ⟨u j, mem_ratFuncField_of_mem u hj⟩
    change IsAlgebraic (ratFuncField u S) (algebraMap (ratFuncField u S) ℝ y)
    exact isAlgebraic_algebraMap y
  · have hnot : ¬ AlgIndepOn u (insert j S) := by
      intro hind
      have hcard := hmax (insert j S) hind
      rw [Finset.card_insert_of_notMem hj] at hcard
      omega
    unfold AlgIndepOn Function.Injective at hnot
    push Not at hnot
    obtain ⟨p₁, p₂, heval, hne⟩ := hnot
    set p : MvPolynomial (↥(insert j S)) ℚ := p₁ - p₂
    have hp_ne : p ≠ 0 := sub_ne_zero.mpr hne
    have hp_eval : MvPolynomial.aeval (fun i : ↥(insert j S) => u i.1) p = 0 := by
      simp [p, heval]
    let e : ↥(insert j S) ≃ Option ↥S :=
      { toFun := fun x =>
          if hx : x.1 = j then none
          else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
        invFun := fun o => match o with
          | none => ⟨j, Finset.mem_insert_self j S⟩
          | some y => ⟨y.1, Finset.mem_insert_of_mem y.2⟩
        left_inv := fun ⟨x, hx⟩ => by
          dsimp
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun o => by
          dsimp
          cases o with
          | none => simp
          | some y =>
            have hy : y.1 ≠ j := fun h => hj (h ▸ y.2)
            simp [hy] }
    let toPoly : MvPolynomial (↥(insert j S)) ℚ →ₐ[ℚ] Polynomial (MvPolynomial S ℚ) :=
      (MvPolynomial.optionEquivLeft ℚ ↥S).toAlgHom.comp (MvPolynomial.renameEquiv ℚ e).toAlgHom
    have htoPoly_inj : Function.Injective toPoly :=
      (MvPolynomial.optionEquivLeft ℚ ↥S).injective.comp
        (MvPolynomial.renameEquiv ℚ e).injective
    let pPoly : Polynomial (MvPolynomial S ℚ) := toPoly p
    have hpPoly_ne : pPoly ≠ 0 := fun h => hp_ne (htoPoly_inj (by simpa [pPoly] using h))
    have heval_match : ∀ q₀ : MvPolynomial (↥(insert j S)) ℚ,
        Polynomial.aeval (u j) ((toPoly q₀).map (ratFuncHom u S)) =
          MvPolynomial.aeval (fun i : ↥(insert j S) => u i.1) q₀ := by
      intro q₀
      induction q₀ using MvPolynomial.induction_on with
      | C a =>
        change Polynomial.aeval (u j) (Polynomial.map (ratFuncHom u S)
          (MvPolynomial.optionEquivLeft ℚ ↥S (MvPolynomial.renameEquiv ℚ e (MvPolynomial.C a)))) =
          MvPolynomial.aeval (fun i : ↥(insert j S) => u i.1) (MvPolynomial.C a)
        rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C,
          Polynomial.map_C, Polynomial.aeval_C, MvPolynomial.aeval_C]
        change (ratFuncHom u S (MvPolynomial.C a) : ℝ) = algebraMap ℚ ℝ a
        simp only [ratFuncHom]
        exact MvPolynomial.aeval_C _ a
      | add a b iha ihb =>
        simp only [map_add, Polynomial.map_add, iha, ihb]
      | mul_X a x iha =>
        simp only [map_mul, Polynomial.map_mul, iha]
        congr 1
        by_cases hx : x.1 = j
        · have hex : e x = none := by simp [e, hx]
          simp [toPoly, hex, hx]
        · have hxS : x.1 ∈ S := (Finset.mem_insert.mp x.2).resolve_left hx
          have hex : e x = some ⟨x.1, hxS⟩ := by simp [e, hx]
          simp [toPoly, hex, ratFuncHom]
    refine ⟨pPoly.map (ratFuncHom u S), ?_, ?_⟩
    · intro h0
      exact hpPoly_ne (Polynomial.map_injective (ratFuncHom u S) (ratFuncHom_injective hS)
        (by simpa using h0))
    · rw [heval_match p, hp_eval]

private lemma exists_sign_change_of_hasDerivAt_ne_zero {f : ℝ → ℝ} {a d : ℝ}
    (hfa : f a = 0) (hd : d ≠ 0) (hf : HasDerivAt f d a) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ f t₁ * f t₂ < 0 := by
  have htend := hf.tendsto_slope_zero
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (|d| / 2) (by positivity)
  have hdist_pos : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hdist_neg : dist (-(δ / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  set s₁ := (-(δ / 2))⁻¹ * f (a + -(δ / 2))
  set s₂ := (δ / 2)⁻¹ * f (a + δ / 2)
  have hplus : |s₂ - d| < |d| / 2 := by
    have h1 := hδ (x := δ / 2) (Set.mem_compl_singleton_iff.mpr (half_pos hδ_pos).ne') hdist_pos
    simpa [Real.dist_eq, smul_eq_mul, hfa, sub_zero, s₂] using h1
  have hminus : |s₁ - d| < |d| / 2 := by
    have h1 := hδ (x := -(δ / 2)) (Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr (half_pos hδ_pos).ne')) hdist_neg
    simpa [Real.dist_eq, smul_eq_mul, hfa, sub_zero, s₁] using h1
  have hsame : ∀ s : ℝ, |s - d| < |d| / 2 → 0 < d * s := by
    intro s hs
    have h1 := abs_lt.mp hs
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · have habs : |d| = -d := abs_of_neg hneg
      rw [habs] at h1
      have hs_lt : s < d / 2 := by linarith [h1.2]
      nlinarith
    · have habs : |d| = d := abs_of_pos hpos
      rw [habs] at h1
      have hs_gt : d / 2 < s := by linarith [h1.1]
      nlinarith
  have hs₁_pos : 0 < d * s₁ := hsame s₁ hminus
  have hs₂_pos : 0 < d * s₂ := hsame s₂ hplus
  have hprod_slopes : 0 < s₁ * s₂ := by
    have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    have hmul : 0 < (d * s₁) * (d * s₂) := mul_pos hs₁_pos hs₂_pos
    have heq : (d * s₁) * (d * s₂) = d ^ 2 * (s₁ * s₂) := by ring
    rw [heq] at hmul
    exact (mul_pos_iff_of_pos_left hd2).mp hmul
  refine ⟨a - δ / 2, a + δ / 2, by linarith, ?_⟩
  have heq : f (a - δ / 2) * f (a + δ / 2) = -((δ / 2) ^ 2 * (s₁ * s₂)) := by
    dsimp only [s₁, s₂]
    field_simp [(half_pos hδ_pos).ne']
    ring
  rw [heq]
  have hden : 0 < (δ / 2) ^ 2 := sq_pos_of_ne_zero (half_pos hδ_pos).ne'
  exact neg_lt_zero.mpr (mul_pos hden hprod_slopes)

private noncomputable def mvEvalHom {ι : Type*} (x : ι → ℝ) : MvPolynomial ι ℚ →+* ℝ :=
  (MvPolynomial.aeval (R := ℚ) x).toRingHom

private lemma continuous_mvPolynomial_aeval {ι : Type*} (p : MvPolynomial ι ℚ) :
    Continuous (fun x : ι → ℝ => MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (continuous_apply i)

private lemma continuous_poly_map_aeval_eval {ι : Type*}
    (F : Polynomial (MvPolynomial ι ℚ)) (t : ℝ) :
    Continuous (fun x : ι → ℝ => (F.map (mvEvalHom x)).eval t) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n p =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
    change Continuous (fun x : ι → ℝ => MvPolynomial.aeval x p * t ^ n)
    exact (continuous_mvPolynomial_aeval p).mul continuous_const

private lemma isAlgebraic_of_mem_adjoin {β : ℝ} (hβ : IsAlgebraic ℚ β) :
    ∀ x ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ), IsAlgebraic ℚ x := by
  let E := IntermediateField.adjoin ℚ ({β} : Set ℝ)
  have : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin (fun _ hx => by
      rw [Set.mem_singleton_iff.mp hx]
      exact hβ.isIntegral)
  intro x hx
  let y : E := ⟨x, hx⟩
  have hy_int : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  refine ⟨minpoly ℚ y, minpoly.ne_zero hy_int, ?_⟩
  have heval : Polynomial.aeval (E.val y) (minpoly ℚ y) = E.val (Polynomial.aeval y (minpoly ℚ y)) :=
    Polynomial.aeval_algHom_apply E.val y (minpoly ℚ y)
  simpa [y, minpoly.aeval] using heval

private lemma eval_scaled_comp {m : ℕ} {S : Finset (Fin m)}
    (q : MvPolynomial (Fin m) ℚ) (c : MvPolynomial S ℚ) (A : Fin m → Polynomial (MvPolynomial S ℚ))
    (φ : MvPolynomial S ℚ →+* ℝ) (β : ℝ) (w : Fin m → ℝ)
    (hw : ∀ j, φ c * w j = ((A j).map φ).eval β) :
    let deg := q.totalDegree
    let Q_poly : Polynomial (MvPolynomial S ℚ) :=
      ∑ e ∈ q.support,
        Polynomial.C (MvPolynomial.C (q.coeff e) * c ^ (deg - e.sum (fun _ k => k))) *
          ∏ j : Fin m, A j ^ e j
    φ c ^ deg * MvPolynomial.aeval w q = (Q_poly.map φ).eval β := by
  intro deg Q_poly
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  simp only [Q_poly, Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_prod, Polynomial.map_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_le : e.sum (fun _ k => k) ≤ deg := MvPolynomial.le_totalDegree he
  have hsum_univ : e.sum (fun _ k => k) = ∑ j : Fin m, e j :=
    Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)
  have hsplit : φ c ^ deg = φ c ^ (deg - e.sum (fun _ k => k)) * (∏ j : Fin m, φ c ^ e j) := by
    rw [Finset.prod_pow_eq_pow_sum, ← hsum_univ, ← pow_add, Nat.sub_add_cancel he_le]
  have hmapC : φ (MvPolynomial.C (q.coeff e)) = algebraMap ℚ ℝ (q.coeff e) := by
    rw [← MvPolynomial.algebraMap_eq, ← RingHom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _
  calc
    φ c ^ deg * (algebraMap ℚ ℝ (q.coeff e) * ∏ j : Fin m, w j ^ e j)
        = (algebraMap ℚ ℝ (q.coeff e) * φ c ^ (deg - e.sum (fun _ k => k))) *
            ((∏ j : Fin m, φ c ^ e j) * (∏ j : Fin m, w j ^ e j)) := by
            rw [hsplit]; ring
    _ = φ (MvPolynomial.C (q.coeff e) * c ^ (deg - e.sum (fun _ k => k))) *
          ∏ j : Fin m, ((A j).map φ).eval β ^ e j := by
            congr 1
            · rw [map_mul, map_pow, hmapC]
            · rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← mul_pow, hw j]

end OMA.Erdos101RealAlgTransfer

open OMA.Erdos101RealAlgTransfer in
open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2_H1_R1.H2 := by
  intro m q ⟨u, hu⟩
  let cand := Finset.univ.powerset.filter (AlgIndepOn u)
  have hne : cand.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), algIndepOn_empty u⟩⟩
  obtain ⟨S, hScand, hSmax⟩ := Finset.exists_max_image cand Finset.card hne
  have hS_indep : AlgIndepOn u S := (Finset.mem_filter.mp hScand).2
  have hS_max : ∀ T : Finset (Fin m), AlgIndepOn u T → T.card ≤ S.card :=
    fun T hT => hSmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hT⟩)
  let K : IntermediateField ℚ ℝ := ratFuncField u S
  let ι : MvPolynomial S ℚ →+* K := ratFuncHom u S
  have hι_inj : Function.Injective ι := ratFuncHom_injective hS_indep
  have hι_val : ∀ p : MvPolynomial S ℚ, algebraMap K ℝ (ι p) = MvPolynomial.aeval (fun i : S => u i.1) p :=
    fun _ => rfl
  let L : IntermediateField K ℝ := IntermediateField.adjoin K (Set.range u)
  have hu_alg : ∀ j : Fin m, IsAlgebraic K (u j) :=
    isAlgebraic_of_max_algIndep hS_indep hS_max
  have hu_int_range : ∀ x ∈ Set.range u, IsIntegral K x := by
    rintro _ ⟨j, rfl⟩
    exact (hu_alg j).isIntegral
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin hu_int_range
  have : CharZero K := RingHom.charZero (algebraMap K ℝ)
  have : Algebra.IsSeparable K L := by
    refine ⟨fun x => ?_⟩
    have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have hirr : Irreducible (minpoly K x) := minpoly.irreducible hx_int
    refine (Polynomial.separable_iff_derivative_ne_zero hirr).mpr ?_
    have hpos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hx_int
    intro hder0
    have hcoeff : (minpoly K x).derivative.coeff ((minpoly K x).natDegree - 1) =
        ((minpoly K x).natDegree : K) * (minpoly K x).leadingCoeff := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, Nat.cast_pred hpos,
        sub_add_cancel, mul_comm, Polynomial.leadingCoeff]
    rw [hder0, Polynomial.coeff_zero] at hcoeff
    have hlead : (minpoly K x).leadingCoeff ≠ 0 :=
      (minpoly.monic hx_int).leadingCoeff.symm ▸ one_ne_zero
    have hnat : ((minpoly K x).natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    exact mul_ne_zero hnat hlead hcoeff.symm
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  let P : Polynomial K := minpoly K α
  have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hP_pos : 0 < P.natDegree := minpoly.natDegree_pos hα_int
  have hP_deriv_ne : Polynomial.aeval α P.derivative ≠ 0 := by
    intro h0
    have hdvd : P ∣ P.derivative := minpoly.dvd K α h0
    have hder_ne : P.derivative ≠ 0 := by
      intro hder0
      have hcoeff : P.derivative.coeff (P.natDegree - 1) =
          (P.natDegree : K) * P.leadingCoeff := by
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hP_pos, Nat.cast_pred hP_pos,
          sub_add_cancel, mul_comm, Polynomial.leadingCoeff]
      rw [hder0, Polynomial.coeff_zero] at hcoeff
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hP_pos.ne')
        ((minpoly.monic hα_int).leadingCoeff.symm ▸ one_ne_zero) hcoeff.symm
    have hdeg_le : P.natDegree ≤ P.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hder_ne
    have hdeg_lt : P.derivative.natDegree < P.natDegree :=
      Polynomial.natDegree_derivative_lt hP_pos.ne'
    omega
  obtain ⟨dP, G, hdP_ne, hG⟩ := clear_poly_denom P
  have hsub_adjoin : ∀ j : Fin m, ∃ a : Polynomial K,
      Polynomial.aeval α a = ⟨u j, IntermediateField.subset_adjoin K (Set.range u) ⟨j, rfl⟩⟩ := by
    intro j
    have hmem : (⟨u j, IntermediateField.subset_adjoin K (Set.range u) ⟨j, rfl⟩⟩ : L) ∈
        IntermediateField.adjoin K ({α} : Set L) := by
      rw [hα]
      trivial
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  choose aK haK using hsub_adjoin
  have hclear_a : ∀ j : Fin m, ∃ (d : MvPolynomial S ℚ) (F : Polynomial (MvPolynomial S ℚ)),
      ι d ≠ 0 ∧ Polynomial.C (ι d) * aK j = F.map ι :=
    fun j => clear_poly_denom (aK j)
  choose d₀ A₀ hd₀ hA₀ using hclear_a
  let c : MvPolynomial S ℚ := ∏ j : Fin m, d₀ j
  have hc_ne : ι c ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hd₀ j
  let A : Fin m → Polynomial (MvPolynomial S ℚ) := fun j =>
    Polynomial.C (∏ i ∈ Finset.univ.erase j, d₀ i) * A₀ j
  have hA_eq : ∀ j : Fin m, Polynomial.C (ι c) * aK j = (A j).map ι := by
    intro j
    have hc_fac : c = (∏ i ∈ Finset.univ.erase j, d₀ i) * d₀ j := by
      dsimp only [c]
      rw [← Finset.prod_erase_mul Finset.univ d₀ (Finset.mem_univ j), mul_comm]
    dsimp only [A]
    rw [hc_fac, map_mul, Polynomial.C_mul, mul_assoc, hA₀ j, Polynomial.map_mul, Polynomial.map_C]
  have hu_repr : ∀ j : Fin m, MvPolynomial.aeval (fun i : S => u i.1) c * u j =
      ((A j).map (mvEvalHom (fun i : S => u i.1))).eval (α : ℝ) := by
    intro j
    have hLval : L.val (Polynomial.aeval α (Polynomial.C (ι c) * aK j)) =
        algebraMap K ℝ (ι c) * u j := by
      rw [map_mul, Polynomial.aeval_C, haK j]
      rfl
    have hRval : L.val (Polynomial.aeval α ((A j).map ι)) =
        ((A j).map (mvEvalHom (fun i : S => u i.1))).eval (α : ℝ) := by
      have hcomp : (algebraMap K ℝ).comp ι = mvEvalHom (fun i : S => u i.1) :=
        RingHom.ext hι_val
      rw [← Polynomial.aeval_algHom_apply L.val α ((A j).map ι), Polynomial.aeval_def,
        Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      rfl
    change algebraMap K ℝ (ι c) * u j = ((A j).map (mvEvalHom (fun i : S => u i.1))).eval (α : ℝ)
    rw [← hLval, ← hRval, hA_eq j]
  let deg := q.totalDegree
  let Q_poly : Polynomial (MvPolynomial S ℚ) :=
    ∑ e ∈ q.support,
      Polynomial.C (MvPolynomial.C (q.coeff e) * c ^ (deg - e.sum (fun _ k => k))) *
        ∏ j : Fin m, A j ^ e j
  have hQ_eval_u : (Q_poly.map (mvEvalHom (fun i : S => u i.1))).eval (α : ℝ) = 0 := by
    have hsc := eval_scaled_comp q c A (mvEvalHom (fun i : S => u i.1)) (α : ℝ) u hu_repr
    dsimp only at hsc
    change mvEvalHom (fun i : S => u i.1) c ^ deg * MvPolynomial.aeval u q = _ at hsc
    rw [← hsc, hu, mul_zero]
  have hQ_aeval_L : Polynomial.aeval α (Q_poly.map ι) = 0 := by
    apply Subtype.ext
    have hcomp : (algebraMap K ℝ).comp ι = mvEvalHom (fun i : S => u i.1) :=
      RingHom.ext hι_val
    have hlhs : L.val (Polynomial.aeval α (Q_poly.map ι)) =
        (Q_poly.map (mvEvalHom (fun i : S => u i.1))).eval (α : ℝ) := by
      rw [← Polynomial.aeval_algHom_apply L.val α (Q_poly.map ι), Polynomial.aeval_def,
        Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      rfl
    rw [← hlhs] at hQ_eval_u
    exact hQ_eval_u
  obtain ⟨H_K, hHK⟩ := minpoly.dvd K α hQ_aeval_L
  obtain ⟨dH, H, hdH_ne, hH⟩ := clear_poly_denom H_K
  have hpoly_id : Polynomial.C (dH * dP) * Q_poly = H * G := by
    apply Polynomial.map_injective ι hι_inj
    simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
    calc
      Polynomial.C (ι dH) * Polynomial.C (ι dP) * Q_poly.map ι
          = Polynomial.C (ι dH) * (Polynomial.C (ι dP) * (H_K * P)) := by
            rw [hHK]; ring
      _ = (Polynomial.C (ι dH) * H_K) * (Polynomial.C (ι dP) * P) := by ring
      _ = H.map ι * G.map ι := by rw [hH, hG]
  let φ_u : MvPolynomial S ℚ →+* ℝ := mvEvalHom (fun i : S => u i.1)
  let g_u : Polynomial ℝ := G.map φ_u
  have hg_u_eq : g_u = Polynomial.C (φ_u dP) * (P.map (algebraMap K ℝ)) := by
    have hcomp : (algebraMap K ℝ).comp ι = φ_u := RingHom.ext hι_val
    have := congrArg (Polynomial.map (algebraMap K ℝ)) hG
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map] at this
    rw [hcomp] at this
    exact this.symm
  have hg_u_eval : g_u.eval (α : ℝ) = 0 := by
    rw [hg_u_eq, Polynomial.eval_mul, Polynomial.eval_C]
    have hP0 : (P.map (algebraMap K ℝ)).eval (α : ℝ) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      change Polynomial.aeval (L.val α) P = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    rw [hP0, mul_zero]
  have hg_u_deriv : g_u.derivative.eval (α : ℝ) ≠ 0 := by
    rw [hg_u_eq, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.derivative_map]
    have hdP_real : φ_u dP ≠ 0 := fun h => hdP_ne (Subtype.ext h)
    have hPder_real : (P.derivative.map (algebraMap K ℝ)).eval (α : ℝ) ≠ 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      change Polynomial.aeval (L.val α) P.derivative ≠ 0
      rw [Polynomial.aeval_algHom_apply]
      intro h0
      exact hP_deriv_ne (L.val.injective (by simpa using h0))
    exact mul_ne_zero hdP_real hPder_real
  obtain ⟨t₁, t₂, ht₁₂, hsign⟩ :=
    exists_sign_change_of_hasDerivAt_ne_zero hg_u_eval hg_u_deriv (g_u.hasDerivAt (α : ℝ))
  let U : Set (S → ℝ) :=
    {x | (G.map (mvEvalHom x)).eval t₁ * (G.map (mvEvalHom x)).eval t₂ < 0 ∧
         MvPolynomial.aeval x (c * dH * dP) ≠ 0}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {x : S → ℝ |
        (G.map (mvEvalHom x)).eval t₁ * (G.map (mvEvalHom x)).eval t₂ < 0} :=
      isOpen_lt ((continuous_poly_map_aeval_eval G t₁).mul (continuous_poly_map_aeval_eval G t₂))
        continuous_const
    have h2 : IsOpen {x : S → ℝ | MvPolynomial.aeval x (c * dH * dP) ≠ 0} :=
      (isClosed_eq (continuous_mvPolynomial_aeval (c * dH * dP)) continuous_const).isOpen_compl
    exact h1.inter h2
  have hu_mem : (fun i : S => u i.1) ∈ U := by
    refine ⟨hsign, ?_⟩
    have hmul : φ_u (c * dH * dP) = φ_u c * φ_u dH * φ_u dP := by simp [map_mul]
    change φ_u (c * dH * dP) ≠ 0
    rw [hmul]
    exact mul_ne_zero (mul_ne_zero (fun h => hc_ne (Subtype.ext h))
      (fun h => hdH_ne (Subtype.ext h))) (fun h => hdP_ne (Subtype.ext h))
  have hdense : DenseRange (fun (r : S → ℚ) (i : S) => (r i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨r, hrU⟩ := hdense.exists_mem_open hU_open ⟨_, hu_mem⟩
  set vS : S → ℝ := fun i => (r i : ℝ)
  have hvS_sign : (G.map (mvEvalHom vS)).eval t₁ *
      (G.map (mvEvalHom vS)).eval t₂ < 0 := hrU.1
  have hvS_denom : MvPolynomial.aeval vS (c * dH * dP) ≠ 0 := hrU.2
  let g_r : Polynomial ℚ := G.map (MvPolynomial.aeval (R := ℚ) r).toRingHom
  have hvS_comp : mvEvalHom vS = (algebraMap ℚ ℝ).comp (MvPolynomial.aeval (R := ℚ) r).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [mvEvalHom]) (fun i => by simp [mvEvalHom, vS])
  have hg_r_map : g_r.map (algebraMap ℚ ℝ) = G.map (mvEvalHom vS) := by
    rw [Polynomial.map_map, ← hvS_comp]
  have hg_r_ne : g_r ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hg_r_map
    have he := congrArg (fun p : Polynomial ℝ => p.eval t₁ * p.eval t₂) hg_r_map
    simp only [Polynomial.eval_zero, zero_mul] at he
    linarith
  have hivt : ∃ β ∈ Set.Icc t₁ t₂, (G.map (mvEvalHom vS)).eval β = 0 := by
    set e₁ := (G.map (mvEvalHom vS)).eval t₁
    set e₂ := (G.map (mvEvalHom vS)).eval t₂
    change e₁ * e₂ < 0 at hvS_sign
    have hcont : ContinuousOn (fun t : ℝ => (G.map (mvEvalHom vS)).eval t) (Set.Icc t₁ t₂) :=
      (G.map (mvEvalHom vS)).continuous.continuousOn
    rcases lt_or_gt_of_ne (show e₁ ≠ 0 from fun h => by
        rw [h, zero_mul] at hvS_sign; exact lt_irrefl 0 hvS_sign) with h1 | h1
    · have h2 : 0 < e₂ := by nlinarith
      exact intermediate_value_Icc ht₁₂.le hcont ⟨h1.le, h2.le⟩
    · have h2 : e₂ < 0 := by nlinarith
      exact intermediate_value_Icc' ht₁₂.le hcont ⟨h2.le, h1.le⟩
  obtain ⟨β, _, hβ_root⟩ := hivt
  have hβ_alg : IsAlgebraic ℚ β := by
    refine ⟨g_r, hg_r_ne, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hg_r_map]
    exact hβ_root
  let E := IntermediateField.adjoin ℚ ({β} : Set ℝ)
  have hβ_E : β ∈ E := IntermediateField.subset_adjoin ℚ ({β} : Set ℝ) rfl
  have hc_val_ne : MvPolynomial.aeval vS c ≠ 0 := by
    intro h0
    apply hvS_denom
    simp [map_mul, h0]
  let v : Fin m → ℝ := fun j => ((A j).map (mvEvalHom vS)).eval β / MvPolynomial.aeval vS c
  refine ⟨v, fun j => ?_, ?_⟩
  · apply isAlgebraic_of_mem_adjoin hβ_alg
    have hnum_mem : ((A j).map (mvEvalHom vS)).eval β ∈ E := by
      have heq : ((A j).map (mvEvalHom vS)).eval β =
          Polynomial.aeval β ((A j).map (MvPolynomial.aeval (R := ℚ) r).toRingHom) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hvS_comp, ← Polynomial.eval_map]
      rw [heq, Polynomial.aeval_eq_sum_range]
      exact E.sum_mem fun n _ => E.mul_mem (E.algebraMap_mem _) (E.pow_mem hβ_E n)
    have hden_mem : MvPolynomial.aeval vS c ∈ E := by
      change mvEvalHom vS c ∈ E
      rw [hvS_comp, RingHom.comp_apply]
      exact E.algebraMap_mem _
    exact E.div_mem hnum_mem hden_mem
  · have hv_repr : ∀ j : Fin m, mvEvalHom vS c * v j =
        ((A j).map (mvEvalHom vS)).eval β := by
      intro j
      dsimp only [v]
      exact mul_div_cancel₀ _ hc_val_ne
    have hsc := eval_scaled_comp q c A (mvEvalHom vS) β v hv_repr
    dsimp only at hsc
    have hmap_id := congrArg (Polynomial.eval β ∘ Polynomial.map (mvEvalHom vS)) hpoly_id
    simp only [Function.comp_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_C, hβ_root, mul_zero] at hmap_id
    rw [← hsc, ← mul_assoc] at hmap_id
    have hprod_ne : mvEvalHom vS (dH * dP) * mvEvalHom vS c ^ deg ≠ 0 := by
      apply mul_ne_zero
      · intro h0
        apply hvS_denom
        change mvEvalHom vS (c * dH * dP) = 0
        rw [map_mul, map_mul, mul_assoc, ← map_mul (mvEvalHom vS) dH dP, h0, mul_zero]
      · exact pow_ne_zero deg hc_val_ne
    exact (mul_eq_zero.mp hmap_id).resolve_left hprod_ne
