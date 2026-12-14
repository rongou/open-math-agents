-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_373168

open Polynomial MvPolynomial

namespace OMA_mo_373168

abbrev PlanePoly (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

section FieldSetup

universe u

abbrev BaseQ : Type u := ULift.{u} ℚ

abbrev CounterK : Type u := AlgebraicClosure (RatFunc (BaseQ.{u}))

noncomputable def polyToK : Polynomial (BaseQ.{u}) →+* CounterK.{u} :=
  (algebraMap (RatFunc (BaseQ.{u})) (CounterK.{u})).comp
    (algebraMap (Polynomial (BaseQ.{u})) (RatFunc (BaseQ.{u})))

lemma polyToK_injective : Function.Injective (polyToK.{u}) := by
  have h1 : Function.Injective (algebraMap (Polynomial (BaseQ.{u})) (RatFunc (BaseQ.{u}))) :=
    IsFractionRing.injective (Polynomial (BaseQ.{u})) (RatFunc (BaseQ.{u}))
  have h2 : Function.Injective (algebraMap (RatFunc (BaseQ.{u})) (CounterK.{u})) :=
    RingHom.injective _
  exact h2.comp h1

noncomputable def paramT : CounterK.{u} := polyToK.{u} Polynomial.X

lemma paramT_ne_zero : paramT.{u} ≠ 0 := by
  intro h
  have : (Polynomial.X : Polynomial (BaseQ.{u})) = 0 :=
    polyToK_injective.{u} (by simpa [paramT] using h)
  exact Polynomial.X_ne_zero this

lemma paramT_ne_four : paramT.{u} ≠ 4 := by
  intro h
  have h4 : (4 : CounterK.{u}) = polyToK.{u} 4 := by rw [map_ofNat]
  have hX : (Polynomial.X : Polynomial (BaseQ.{u})) = 4 :=
    polyToK_injective.{u} (by simpa [paramT, h4] using h)
  have hdeg := congr_arg Polynomial.natDegree hX
  simp at hdeg

lemma charZero_counterK : CharZero (CounterK.{u}) := by
  refine ⟨fun a b hab => ?_⟩
  have h1 : polyToK.{u} (Polynomial.C (a : BaseQ.{u})) =
      polyToK.{u} (Polynomial.C (b : BaseQ.{u})) := by
    rw [map_natCast, map_natCast, map_natCast, map_natCast]
    exact hab
  have h2 := polyToK_injective.{u} h1
  have h3 : (a : ℚ) = (b : ℚ) := by
    have hcoeff := congr_arg (fun p : Polynomial (BaseQ.{u}) => ULift.down (p.coeff 0)) h2
    simp only [Polynomial.coeff_C_zero] at hcoeff
    exact hcoeff
  exact Nat.cast_injective h3

lemma exists_valuationSubring_paramT :
    ∃ V : ValuationSubring (CounterK.{u}),
      ∃ ht : paramT.{u} ∈ V,
        IsLocalRing.residue V ⟨paramT.{u}, ht⟩ = 0 ∧
        CharZero (IsLocalRing.ResidueField V) := by
  let A₀ : Subring (CounterK.{u}) := polyToK.{u}.range
  let f : Polynomial (BaseQ.{u}) →+* A₀ := polyToK.{u}.rangeRestrict
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact polyToK_injective.{u} (congr_arg Subtype.val hab)
  let I : Ideal A₀ := Ideal.span {f Polynomial.X}
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    obtain ⟨c, hc⟩ := htop
    obtain ⟨q, hq⟩ := c.2
    have h1 : f (Polynomial.X * q) = f 1 := by
      rw [map_mul, map_one]
      have : f q = c := Subtype.ext hq
      rw [this, ← hc]
    have h2 : Polynomial.X * q = 1 := hf_inj h1
    have h0 := congr_arg (Polynomial.eval 0) h2
    simp at h0
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI_ne_top
  have ht : paramT.{u} ∈ V := hAV ⟨Polynomial.X, rfl⟩
  have ht_nonunit : paramT.{u} ∈ (V.nonunits : Set (CounterK.{u})) := by
    apply hIV
    exact ⟨f Polynomial.X, Ideal.subset_span rfl, rfl⟩
  have hres_t : IsLocalRing.residue V ⟨paramT.{u}, ht⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    rw [← V.image_maximalIdeal] at ht_nonunit
    obtain ⟨x, hx_mem, hx_eq⟩ := ht_nonunit
    have : x = ⟨paramT.{u}, ht⟩ := Subtype.ext hx_eq
    rwa [← this]
  have hchar : CharZero (IsLocalRing.ResidueField V) := by
    refine ⟨fun a b hab => ?_⟩
    by_contra hne
    have hdiff_q : (a : ℚ) - (b : ℚ) ≠ 0 := by
      intro h0
      exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
    let q : BaseQ.{u} := ULift.up ((a : ℚ) - (b : ℚ))
    have hdiff : q ≠ 0 := by
      intro h0
      exact hdiff_q (congr_arg ULift.down h0)
    have hq_mem : polyToK.{u} (Polynomial.C q) ∈ V := hAV ⟨Polynomial.C q, rfl⟩
    have hqinv_mem : polyToK.{u} (Polynomial.C q⁻¹) ∈ V := hAV ⟨Polynomial.C q⁻¹, rfl⟩
    have hprod : (⟨polyToK.{u} (Polynomial.C q), hq_mem⟩ : V) *
        ⟨polyToK.{u} (Polynomial.C q⁻¹), hqinv_mem⟩ = 1 := by
      apply Subtype.ext
      change polyToK.{u} (Polynomial.C q) * polyToK.{u} (Polynomial.C q⁻¹) = 1
      rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hdiff, map_one, map_one]
    have hzero : IsLocalRing.residue V ⟨polyToK.{u} (Polynomial.C q), hq_mem⟩ = 0 := by
      have hcast : (⟨polyToK.{u} (Polynomial.C q), hq_mem⟩ : V) = (a : V) - (b : V) := by
        apply Subtype.ext
        change polyToK.{u} (Polynomial.C q) = (a : CounterK.{u}) - (b : CounterK.{u})
        have hq_eq : q = (a : BaseQ.{u}) - (b : BaseQ.{u}) := by
          apply ULift.ext
          change (a : ℚ) - (b : ℚ) = (a : ℚ) - (b : ℚ)
          rfl
        rw [hq_eq, map_sub, map_sub, map_natCast, map_natCast, map_natCast, map_natCast]
      rw [hcast, map_sub, map_natCast, map_natCast, hab, sub_self]
    have h10 : (1 : IsLocalRing.ResidueField V) = 0 := by
      have := congr_arg (IsLocalRing.residue V) hprod
      rw [map_mul, map_one, hzero, zero_mul] at this
      exact this.symm
    exact one_ne_zero h10
  exact ⟨V, ht, hres_t, hchar⟩

lemma isAlgClosed_residueField {K : Type u} [Field K] [IsAlgClosed K] (V : ValuationSubring K) :
    IsAlgClosed (IsLocalRing.ResidueField V) := by
  let res : V →+* IsLocalRing.ResidueField V := IsLocalRing.residue V
  have hsurj : Function.Surjective res := Ideal.Quotient.mk_surjective
  refine IsAlgClosed.of_exists_root _ fun p hp_monic hp_irr => ?_
  have hdeg_pos : 0 < p.natDegree := by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    have hp_eq : p = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hlc : p.coeff 0 = 1 := by
        simpa [Polynomial.leadingCoeff, hdeg0] using hp_monic.leadingCoeff
      rw [hlc, map_one]
    exact hp_irr.not_isUnit (hp_eq ▸ isUnit_one)
  let lift : IsLocalRing.ResidueField V → V := Function.surjInv hsurj
  have hlift : ∀ c, res (lift c) = c := Function.surjInv_eq hsurj
  let d := p.natDegree
  let low : Polynomial V := ∑ i ∈ Finset.range d, Polynomial.C (lift (p.coeff i)) * Polynomial.X ^ i
  let P : Polynomial V := Polynomial.X ^ d + low
  have hlow_deg : low.degree < (d : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [low, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have : m ≠ i := by omega
    simp [this]
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add hlow_deg
  have hP_map : P.map res = p := by
    ext n
    simp only [P, low, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, hlift, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow]
    by_cases hlt : n < d
    · rw [Finset.sum_eq_single n]
      · simp [hlt.ne]
      · intro b _ hbn; simp [hbn.symm]
      · intro hn; exact (hn (Finset.mem_range.mpr hlt)).elim
    · rw [Finset.sum_eq_zero]
      · simp only [add_zero]
        by_cases heq : n = d
        · subst heq; simp [d, hp_monic.leadingCoeff]
        · have hgt : d < n := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          simp [heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      · intro b hb
        rw [Finset.mem_range] at hb
        have : n ≠ b := by omega
        simp [this]
  let PK : Polynomial K := P.map V.subtype
  have hPK_monic : PK.Monic := hP_monic.map V.subtype
  have hPK_deg : PK.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hPK_monic.ne_zero]
    have h1 : PK.natDegree = P.natDegree := hP_monic.natDegree_map V.subtype
    have h2 : p.natDegree = P.natDegree := by
      rw [← hP_map]
      exact hP_monic.natDegree_map res
    rw [h1, ← h2]
    intro h0
    exact hdeg_pos.ne' (WithBot.coe_injective h0)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root PK hPK_deg
  have hα_int : IsIntegral V.toSubring α := by
    refine ⟨P, hP_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    exact hα
  have hα_mem : α ∈ V := LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hα_int
  refine ⟨res ⟨α, hα_mem⟩, ?_⟩
  rw [← hP_map, Polynomial.eval_map_apply]
  have hPeval : P.eval ⟨α, hα_mem⟩ = 0 := by
    apply V.subtype_injective
    have : V.subtype (P.eval ⟨α, hα_mem⟩) = PK.eval α := by
      simpa [PK] using (Polynomial.eval_map_apply V.subtype ⟨α, hα_mem⟩).symm
    rw [this, hα, map_zero]
  rw [hPeval, map_zero]

lemma valuationSubring_exists_min_val {K : Type u} [Field K] (V : ValuationSubring K)
    (S : Finset K) (hS : S.Nonempty) (hS0 : ∀ a ∈ S, a ≠ 0) :
    ∃ c ∈ S, ∀ b ∈ S, b / c ∈ V := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine ⟨a, Finset.mem_singleton_self a, fun b hb => ?_⟩
    rw [Finset.mem_singleton.mp hb, div_self (hS0 a (Finset.mem_singleton_self a))]
    exact V.one_mem
  | cons a s has hs ih =>
    have hs0 : ∀ b ∈ s, b ≠ 0 := fun b hb => hS0 b (Finset.mem_cons_of_mem hb)
    have ha0 : a ≠ 0 := hS0 a (Finset.mem_cons_self a s)
    obtain ⟨c, hcs, hc⟩ := ih hs0
    have hc0 : c ≠ 0 := hs0 c hcs
    rcases V.mem_or_inv_mem (a / c) with hac | hca
    · refine ⟨c, Finset.mem_cons_of_mem hcs, fun b hb => ?_⟩
      rcases Finset.mem_cons.mp hb with rfl | hbs
      · exact hac
      · exact hc b hbs
    · have hca' : c / a ∈ V := by simpa [inv_div] using hca
      refine ⟨a, Finset.mem_cons_self a s, fun b hb => ?_⟩
      rcases Finset.mem_cons.mp hb with rfl | hbs
      · rw [div_self ha0]; exact V.one_mem
      · have : b / a = (b / c) * (c / a) := by field_simp [ha0, hc0]
        rw [this]
        exact mul_mem (hc b hbs) hca'

end FieldSetup

section PlanePolyEquivs

variable (R : Type*) [CommRing R]

noncomputable def toPolyY : PlanePoly R ≃ₐ[R] Polynomial (Polynomial R) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X])
    (Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X 0)) (MvPolynomial.X 1)
      (fun _ => Commute.all _ _))
    (by
      apply Polynomial.algHom_ext'
      · apply Polynomial.algHom_ext
        simp
      · simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)

@[simp] lemma toPolyY_X0 : toPolyY R (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [toPolyY]

@[simp] lemma toPolyY_X1 : toPolyY R (MvPolynomial.X 1) = Polynomial.X := by
  simp [toPolyY]

@[simp] lemma toPolyY_C (c : R) : toPolyY R (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  change (toPolyY R) (algebraMap R (PlanePoly R) c) = _
  rw [AlgEquiv.commutes]
  rfl

noncomputable def swapXY : PlanePoly R ≃ₐ[R] PlanePoly R :=
  MvPolynomial.renameEquiv R (Equiv.swap (0 : Fin 2) 1)

@[simp] lemma swapXY_X0 : swapXY R (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [swapXY]

@[simp] lemma swapXY_X1 : swapXY R (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simp [swapXY]

@[simp] lemma swapXY_C (c : R) : swapXY R (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [swapXY]

noncomputable def toPolyX : PlanePoly R ≃ₐ[R] Polynomial (Polynomial R) :=
  (swapXY R).trans (toPolyY R)

@[simp] lemma toPolyX_X0 : toPolyX R (MvPolynomial.X 0) = Polynomial.X := by
  simp [toPolyX]

@[simp] lemma toPolyX_X1 : toPolyX R (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  simp [toPolyX]

@[simp] lemma toPolyX_C (c : R) : toPolyX R (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  simp [toPolyX]

lemma toPolyY_map {S : Type*} [CommRing S] (φ : R →+* S) (p : PlanePoly R) :
    toPolyY S (MvPolynomial.map φ p) = (toPolyY R p).map (Polynomial.mapRingHom φ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp, Polynomial.map_C]

lemma toPolyX_map {S : Type*} [CommRing S] (φ : R →+* S) (p : PlanePoly R) :
    toPolyX S (MvPolynomial.map φ p) = (toPolyX R p).map (Polynomial.mapRingHom φ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp, Polynomial.map_C]

lemma eval_toPolyY (p : PlanePoly R) (x y : R) :
    ((toPolyY R p).map (Polynomial.evalRingHom x)).eval y = MvPolynomial.aeval ![x, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp]

lemma eval_toPolyX (p : PlanePoly R) (x y : R) :
    ((toPolyX R p).map (Polynomial.evalRingHom y)).eval x = MvPolynomial.aeval ![x, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp]

end PlanePolyEquivs

section CurveDef

noncomputable def curveF0 {R : Type*} [CommRing R] : PlanePoly R :=
  MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 ^ 4 - 6 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    6 * MvPolynomial.X 1 ^ 2 - 2 * MvPolynomial.X 0 ^ 2 + 9 * MvPolynomial.X 1

noncomputable def curveF {R : Type*} [CommRing R] (t : R) : PlanePoly R :=
  curveF0 + MvPolynomial.C t

noncomputable def curveCusp {R : Type*} [CommRing R] : PlanePoly R :=
  MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 ^ 4

noncomputable def curveScaled {R : Type*} [CommRing R] (pi t : R) : PlanePoly R :=
  MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 ^ 4 -
    6 * MvPolynomial.C (pi ^ 2) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
    6 * MvPolynomial.C (pi ^ 4) * MvPolynomial.X 1 ^ 2 -
    2 * MvPolynomial.C (pi ^ 6) * MvPolynomial.X 0 ^ 2 +
    9 * MvPolynomial.C (pi ^ 8) * MvPolynomial.X 1 +
    MvPolynomial.C (t * pi ^ 12)

lemma toPolyY_curveF {R : Type*} [CommRing R] (t : R) :
    toPolyY R (curveF t) =
      Polynomial.X ^ 3 + Polynomial.C 6 * Polynomial.X ^ 2 +
        Polynomial.C (9 - 6 * Polynomial.X ^ 2) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + Polynomial.C t) := by
  simp only [curveF, curveF0, map_add, map_sub, map_mul, map_pow, map_ofNat,
    toPolyY_X0, toPolyY_X1, toPolyY_C]
  ring

lemma toPolyX_curveF {R : Type*} [CommRing R] (t : R) :
    toPolyX R (curveF t) =
      Polynomial.X ^ 4 + Polynomial.C (-6 * Polynomial.X - 2) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 + 9 * Polynomial.X + Polynomial.C t) := by
  simp only [curveF, curveF0, map_add, map_sub, map_mul, map_pow, map_ofNat,
    toPolyX_X0, toPolyX_X1, toPolyX_C, Polynomial.C_neg]
  ring

lemma toPolyY_curveScaled {R : Type*} [CommRing R] (pi t : R) :
    toPolyY R (curveScaled pi t) =
      Polynomial.X ^ 3 + Polynomial.C (6 * Polynomial.C (pi ^ 4)) * Polynomial.X ^ 2 +
        Polynomial.C (9 * Polynomial.C (pi ^ 8) - 6 * Polynomial.C (pi ^ 2) * Polynomial.X ^ 2) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 4 - 2 * Polynomial.C (pi ^ 6) * Polynomial.X ^ 2 + Polynomial.C (t * pi ^ 12)) := by
  simp only [curveScaled, map_add, map_sub, map_mul, map_pow, map_ofNat,
    toPolyY_X0, toPolyY_X1, toPolyY_C]
  ring

lemma toPolyX_curveScaled {R : Type*} [CommRing R] (pi t : R) :
    toPolyX R (curveScaled pi t) =
      Polynomial.X ^ 4 +
        Polynomial.C (-6 * Polynomial.C (pi ^ 2) * Polynomial.X - 2 * Polynomial.C (pi ^ 6)) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.X ^ 3 + 6 * Polynomial.C (pi ^ 4) * Polynomial.X ^ 2 +
          9 * Polynomial.C (pi ^ 8) * Polynomial.X + Polynomial.C (t * pi ^ 12)) := by
  simp only [curveScaled, map_add, map_sub, map_mul, map_pow, map_ofNat,
    toPolyX_X0, toPolyX_X1, toPolyX_C, Polynomial.C_neg]
  ring

lemma monic_cubic {S : Type*} [CommRing S] (a b c : S) :
    (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).Monic := by
  rw [add_assoc, add_assoc]
  refine Polynomial.monic_X_pow_add ?_
  have h1 : (Polynomial.C a * Polynomial.X ^ 2).degree < (3 : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by decide)
  have h2 : (Polynomial.C b * Polynomial.X).degree < (3 : WithBot ℕ) := by
    have := Polynomial.degree_C_mul_X_pow_le 1 b
    rw [pow_one] at this
    exact lt_of_le_of_lt this (by decide)
  have h3 : (Polynomial.C c).degree < (3 : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt h1 (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h2 h3)))

lemma natDegree_cubic {S : Type*} [CommRing S] [Nontrivial S] (a b c : S) :
    (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X ^ 2 +
      Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree = 3 := by
  rw [add_assoc, add_assoc]
  have hlt : (Polynomial.C a * Polynomial.X ^ 2 + (Polynomial.C b * Polynomial.X + Polynomial.C c)).degree <
      (Polynomial.X ^ 3 : Polynomial S).degree := by
    rw [Polynomial.degree_X_pow]
    have h1 : (Polynomial.C a * Polynomial.X ^ 2).degree < (3 : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by decide)
    have h2 : (Polynomial.C b * Polynomial.X).degree < (3 : WithBot ℕ) := by
      have := Polynomial.degree_C_mul_X_pow_le 1 b
      rw [pow_one] at this
      exact lt_of_le_of_lt this (by decide)
    have h3 : (Polynomial.C c).degree < (3 : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt h1 (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h2 h3)))
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

lemma monic_quartic_even {S : Type*} [CommRing S] (a b : S) :
    (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).Monic := by
  rw [add_assoc]
  refine Polynomial.monic_X_pow_add ?_
  have h1 : (Polynomial.C a * Polynomial.X ^ 2).degree < (4 : WithBot ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by decide)
  have h2 : (Polynomial.C b).degree < (4 : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h1 h2)

lemma natDegree_quartic_even {S : Type*} [CommRing S] [Nontrivial S] (a b : S) :
    (Polynomial.X ^ 4 + Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).natDegree = 4 := by
  rw [add_assoc]
  have hlt : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b).degree <
      (Polynomial.X ^ 4 : Polynomial S).degree := by
    rw [Polynomial.degree_X_pow]
    have h1 : (Polynomial.C a * Polynomial.X ^ 2).degree < (4 : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by decide)
    have h2 : (Polynomial.C b).degree < (4 : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt h1 h2)
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

lemma monic_toPolyY_curveF {R : Type*} [CommRing R] (t : R) : (toPolyY R (curveF t)).Monic := by
  rw [toPolyY_curveF]; exact monic_cubic _ _ _

lemma natDegree_toPolyY_curveF {R : Type*} [CommRing R] [Nontrivial R] (t : R) :
    (toPolyY R (curveF t)).natDegree = 3 := by
  rw [toPolyY_curveF]; exact natDegree_cubic _ _ _

lemma monic_toPolyX_curveF {R : Type*} [CommRing R] (t : R) : (toPolyX R (curveF t)).Monic := by
  rw [toPolyX_curveF]; exact monic_quartic_even _ _

lemma natDegree_toPolyX_curveF {R : Type*} [CommRing R] [Nontrivial R] (t : R) :
    (toPolyX R (curveF t)).natDegree = 4 := by
  rw [toPolyX_curveF]; exact natDegree_quartic_even _ _

lemma monic_toPolyY_curveScaled {R : Type*} [CommRing R] (pi t : R) :
    (toPolyY R (curveScaled pi t)).Monic := by
  rw [toPolyY_curveScaled]; exact monic_cubic _ _ _

lemma natDegree_toPolyY_curveScaled {R : Type*} [CommRing R] [Nontrivial R] (pi t : R) :
    (toPolyY R (curveScaled pi t)).natDegree = 3 := by
  rw [toPolyY_curveScaled]; exact natDegree_cubic _ _ _

lemma monic_toPolyX_curveScaled {R : Type*} [CommRing R] (pi t : R) :
    (toPolyX R (curveScaled pi t)).Monic := by
  rw [toPolyX_curveScaled]; exact monic_quartic_even _ _

lemma natDegree_toPolyX_curveScaled {R : Type*} [CommRing R] [Nontrivial R] (pi t : R) :
    (toPolyX R (curveScaled pi t)).natDegree = 4 := by
  rw [toPolyX_curveScaled]; exact natDegree_quartic_even _ _

lemma curveF_no_poly_root {K : Type*} [Field K] (t : K) (r : Polynomial K) :
    (toPolyY K (curveF t)).eval r ≠ 0 := by
  rw [toPolyY_curveF]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  intro h0
  by_cases hr0 : r = 0
  · subst hr0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_add] at h0
    have hcoeff := congr_arg (fun p : Polynomial K => p.coeff 4) h0
    simp [Polynomial.coeff_X_pow] at hcoeff
  · by_cases hd : r.natDegree ≤ 1
    · have h1 : (r ^ 3).coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have := Polynomial.natDegree_pow_le (p := r) (n := 3); omega)
      have h2 : ((6 : Polynomial K) * r ^ 2).coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have := Polynomial.natDegree_mul_le (p := (6 : Polynomial K)) (q := r ^ 2)
        have := Polynomial.natDegree_pow_le (p := r) (n := 2)
        have h6 : (6 : Polynomial K).natDegree = 0 := Polynomial.natDegree_ofNat 6
        omega)
      have h3 : ((9 - 6 * Polynomial.X ^ 2) * r).coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have hmul := Polynomial.natDegree_mul_le (p := (9 - 6 * Polynomial.X ^ 2 : Polynomial K)) (q := r)
        have hsub : (9 - 6 * Polynomial.X ^ 2 : Polynomial K).natDegree ≤ 2 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
          refine le_trans (Polynomial.natDegree_mul_le) ?_
          simp
        omega)
      have h4 : (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + Polynomial.C t : Polynomial K).coeff 4 = 1 := by
        simp [Polynomial.coeff_X_pow]
      have hcoeff := congr_arg (fun p : Polynomial K => p.coeff 4) h0
      simp only [Polynomial.coeff_add, h1, h2, h3, h4, zero_add, Polynomial.coeff_zero] at hcoeff
      exact one_ne_zero hcoeff
    · have hge2 : 2 ≤ r.natDegree := by omega
      let d := r.natDegree
      have h1 : (r ^ 3).coeff (3 * d) = r.leadingCoeff ^ 3 := by
        have hnd : (r ^ 3).natDegree = 3 * d := Polynomial.natDegree_pow r 3
        rw [← hnd, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
      have h2 : ((6 : Polynomial K) * r ^ 2).coeff (3 * d) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have := Polynomial.natDegree_mul_le (p := (6 : Polynomial K)) (q := r ^ 2)
        have := Polynomial.natDegree_pow_le (p := r) (n := 2)
        have h6 : (6 : Polynomial K).natDegree = 0 := Polynomial.natDegree_ofNat 6
        omega)
      have h3 : ((9 - 6 * Polynomial.X ^ 2) * r).coeff (3 * d) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
        have hmul := Polynomial.natDegree_mul_le (p := (9 - 6 * Polynomial.X ^ 2 : Polynomial K)) (q := r)
        have hsub : (9 - 6 * Polynomial.X ^ 2 : Polynomial K).natDegree ≤ 2 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
          refine le_trans (Polynomial.natDegree_mul_le) ?_
          simp
        omega)
      have h4 : (Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + Polynomial.C t : Polynomial K).coeff (3 * d) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (by simp; omega))
          refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
          · simp; omega
          · refine lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
            simp; omega)
      have hcoeff := congr_arg (fun p : Polynomial K => p.coeff (3 * d)) h0
      simp only [Polynomial.coeff_add, h1, h2, h3, h4, add_zero, Polynomial.coeff_zero] at hcoeff
      exact pow_ne_zero 3 (Polynomial.leadingCoeff_ne_zero.mpr hr0) hcoeff

lemma irreducible_curveF {K : Type*} [Field K] (t : K) : Irreducible (curveF t) := by
  rw [← MulEquiv.irreducible_iff (toPolyY K).toMulEquiv]
  set P := toPolyY K (curveF t)
  change Irreducible P
  have hP_monic : P.Monic := monic_toPolyY_curveF t
  have hP_deg : P.natDegree = 3 := natDegree_toPolyY_curveF t
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by
      intro h; rw [h, zero_mul] at hab; exact hP_monic.ne_zero hab
    have hb0 : b ≠ 0 := by
      intro h; rw [h, mul_zero] at hab; exact hP_monic.ne_zero hab
    have hdeg_sum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hP_monic.leadingCoeff]
    have ha_lc_unit : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
    have hb_lc_unit : IsUnit b.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by rw [mul_comm]; exact hlc⟩
    by_cases ha_deg : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
      have : a.coeff 0 = a.leadingCoeff := by simp [Polynomial.leadingCoeff, ha_deg]
      rw [this]
      exact ha_lc_unit.map Polynomial.C
    · by_cases hb_deg : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
        have : b.coeff 0 = b.leadingCoeff := by simp [Polynomial.leadingCoeff, hb_deg]
        rw [this]
        exact hb_lc_unit.map Polynomial.C
      · exfalso
        have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases hlin with h1 | h1
        · obtain ⟨u, hu⟩ := ha_lc_unit
          let r : Polynomial K := -(u⁻¹ : (Polynomial K)ˣ).1 * a.coeff 0
          have ha_eval : a.eval r = 0 := by
            rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1.le]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            have hlc_a : a.coeff 1 = u.1 := by simpa [Polynomial.leadingCoeff, h1] using hu.symm
            rw [hlc_a]
            simp [r]
          have hP_eval : P.eval r = 0 := by rw [hab, Polynomial.eval_mul, ha_eval, zero_mul]
          exact curveF_no_poly_root t r hP_eval
        · obtain ⟨u, hu⟩ := hb_lc_unit
          let r : Polynomial K := -(u⁻¹ : (Polynomial K)ˣ).1 * b.coeff 0
          have hb_eval : b.eval r = 0 := by
            rw [Polynomial.eq_X_add_C_of_natDegree_le_one h1.le]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            have hlc_b : b.coeff 1 = u.1 := by simpa [Polynomial.leadingCoeff, h1] using hu.symm
            rw [hlc_b]
            simp [r]
          have hP_eval : P.eval r = 0 := by rw [hab, Polynomial.eval_mul, hb_eval, mul_zero]
          exact curveF_no_poly_root t r hP_eval

private lemma curveF_taylor_identity {R : Type*} [CommRing R] (x y t a b c f : R)
    (hf : f = y ^ 3 + x ^ 4 - 6 * x ^ 2 * y + 6 * y ^ 2 - 2 * x ^ 2 + 9 * y + t)
    (hbez : a * f + b * (4 * x ^ 3 - 12 * x * y - 4 * x) +
      c * (3 * y ^ 2 - 6 * x ^ 2 + 12 * y + 9) = 1) :
    (y - c * f) ^ 3 + (x - b * f) ^ 4 - 6 * (x - b * f) ^ 2 * (y - c * f) +
      6 * (y - c * f) ^ 2 - 2 * (x - b * f) ^ 2 + 9 * (y - c * f) + t =
      (a + (6 * b ^ 2 * x ^ 2 - 4 * b ^ 3 * x * f + b ^ 4 * f ^ 2 -
        6 * b ^ 2 * y - 12 * b * c * x + 6 * b ^ 2 * c * f - 2 * b ^ 2 +
        3 * c ^ 2 * y - c ^ 3 * f + 6 * c ^ 2)) * (f * f) := by
  have h1 : 1 - b * (4 * x ^ 3 - 12 * x * y - 4 * x) -
      c * (3 * y ^ 2 - 6 * x ^ 2 + 12 * y + 9) = a * f := by
    linear_combination -hbez
  have h2 : (y - c * f) ^ 3 + (x - b * f) ^ 4 - 6 * (x - b * f) ^ 2 * (y - c * f) +
      6 * (y - c * f) ^ 2 - 2 * (x - b * f) ^ 2 + 9 * (y - c * f) + t =
      (y ^ 3 + x ^ 4 - 6 * x ^ 2 * y + 6 * y ^ 2 - 2 * x ^ 2 + 9 * y + t) -
      f * (b * (4 * x ^ 3 - 12 * x * y - 4 * x) + c * (3 * y ^ 2 - 6 * x ^ 2 + 12 * y + 9)) +
      (6 * b ^ 2 * x ^ 2 - 4 * b ^ 3 * x * f + b ^ 4 * f ^ 2 -
        6 * b ^ 2 * y - 12 * b * c * x + 6 * b ^ 2 * c * f - 2 * b ^ 2 +
        3 * c ^ 2 * y - c ^ 3 * f + 6 * c ^ 2) * (f * f) := by
    ring
  rw [h2, ← hf]
  have h3 : f - f * (b * (4 * x ^ 3 - 12 * x * y - 4 * x) +
      c * (3 * y ^ 2 - 6 * x ^ 2 + 12 * y + 9)) =
      f * (1 - b * (4 * x ^ 3 - 12 * x * y - 4 * x) -
        c * (3 * y ^ 2 - 6 * x ^ 2 + 12 * y + 9)) := by ring
  rw [h3, h1]
  ring

lemma smooth_curveF {K : Type*} [Field K] [CharZero K] (t : K) (ht0 : t ≠ 0) (ht4 : t ≠ 4) :
    Algebra.Smooth K (PlanePoly K ⧸ Ideal.span {curveF t}) := by
  have hdenom : (48 : K) * t * (t - 4) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ht0) (sub_ne_zero.mpr ht4)
  set X : PlanePoly K := MvPolynomial.X 0
  set Y : PlanePoly K := MvPolynomial.X 1
  set f : PlanePoly K := curveF t
  set fx : PlanePoly K := 4 * X ^ 3 - 12 * X * Y - 4 * X
  set fy : PlanePoly K := 3 * Y ^ 2 - 6 * X ^ 2 + 12 * Y + 9
  set q : PlanePoly K := Y ^ 3 - Y ^ 2 - 5 * Y + 13
  set c1 : PlanePoly K := 4 * MvPolynomial.C t - (Y + 1) * q
  set c2 : PlanePoly K := (Y - 1) * q
  set invd : PlanePoly K := MvPolynomial.C ((48 * t * (t - 4))⁻¹)
  set A : PlanePoly K := invd * (12 * c1)
  set B : PlanePoly K := invd * (3 * c2 * X)
  set C : PlanePoly K := invd * (c1 * (2 * X ^ 2 + Y ^ 2 - 8 * Y - 1) + c2 * (2 * X ^ 2 + Y ^ 2 - 2 * Y + 1))
  have hbezout : A * f + B * fx + C * fy = 1 := by
    have hnum : (12 * c1) * f + (3 * c2 * X) * fx +
        (c1 * (2 * X ^ 2 + Y ^ 2 - 8 * Y - 1) + c2 * (2 * X ^ 2 + Y ^ 2 - 2 * Y + 1)) * fy =
        MvPolynomial.C (48 * t * (t - 4)) := by
      simp only [f, curveF, curveF0, fx, fy, c1, c2, q, X, Y, map_mul, map_sub, map_ofNat]
      ring
    calc A * f + B * fx + C * fy
        = invd * ((12 * c1) * f + (3 * c2 * X) * fx +
            (c1 * (2 * X ^ 2 + Y ^ 2 - 8 * Y - 1) + c2 * (2 * X ^ 2 + Y ^ 2 - 2 * Y + 1)) * fy) := by
            simp only [A, B, C]; ring
      _ = invd * MvPolynomial.C (48 * t * (t - 4)) := by rw [hnum]
      _ = MvPolynomial.C ((48 * t * (t - 4))⁻¹ * (48 * t * (t - 4))) := by
            simp only [invd, map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hdenom, map_one]
  let I : Ideal (PlanePoly K) := Ideal.span {f}
  let qmap : PlanePoly K →ₐ[K] PlanePoly K ⧸ I := Ideal.Quotient.mkₐ K I
  have hker : RingHom.ker qmap.toRingHom = I := Ideal.mk_ker
  let mk2 : PlanePoly K →ₐ[K] PlanePoly K ⧸ (RingHom.ker qmap.toRingHom ^ 2) :=
    Ideal.Quotient.mkₐ K (RingHom.ker qmap.toRingHom ^ 2)
  let shift : PlanePoly K →ₐ[K] PlanePoly K := MvPolynomial.aeval ![X - B * f, Y - C * f]
  let liftRaw : PlanePoly K →ₐ[K] PlanePoly K ⧸ (RingHom.ker qmap.toRingHom ^ 2) :=
    mk2.comp shift
  have hlift_f : liftRaw f = 0 := by
    rw [AlgHom.comp_apply]
    change Ideal.Quotient.mk (RingHom.ker qmap.toRingHom ^ 2) (shift f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hker, pow_two]
    have hshift_f : shift f =
        (Y - C * f) ^ 3 + (X - B * f) ^ 4 - 6 * (X - B * f) ^ 2 * (Y - C * f) +
          6 * (Y - C * f) ^ 2 - 2 * (X - B * f) ^ 2 + 9 * (Y - C * f) + MvPolynomial.C t := by
      have hX0 : shift X = X - B * f := MvPolynomial.aeval_X ![X - B * f, Y - C * f] 0
      have hX1 : shift Y = Y - C * f := MvPolynomial.aeval_X ![X - B * f, Y - C * f] 1
      have hCt : shift (MvPolynomial.C t) = MvPolynomial.C t := MvPolynomial.aeval_C _ t
      change shift (Y ^ 3 + X ^ 4 - 6 * X ^ 2 * Y + 6 * Y ^ 2 - 2 * X ^ 2 + 9 * Y + MvPolynomial.C t) = _
      rw [map_add, map_add, map_sub, map_add, map_sub, map_add, map_pow, map_pow, map_mul,
        map_mul, map_ofNat, map_pow, map_mul, map_ofNat, map_pow, map_mul, map_ofNat, map_pow,
        map_mul, map_ofNat, hX0, hX1, hCt]
    rw [hshift_f, curveF_taylor_identity X Y (MvPolynomial.C t) A B C f rfl hbezout]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span rfl))
  let sec : (PlanePoly K ⧸ I) →ₐ[K] PlanePoly K ⧸ (RingHom.ker qmap.toRingHom ^ 2) :=
    Ideal.Quotient.liftₐ I liftRaw (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨r, rfl⟩ := hp
      rw [map_mul, hlift_f, zero_mul])
  have hsec : qmap.kerSquareLift.comp sec = AlgHom.id K (PlanePoly K ⧸ I) := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change qmap.kerSquareLift (mk2 (shift X)) = qmap X
      have hX0 : shift X = X - B * f := MvPolynomial.aeval_X ![X - B * f, Y - C * f] 0
      rw [hX0]
      have hsq : qmap.kerSquareLift (mk2 (X - B * f)) = qmap (X - B * f) := rfl
      rw [hsq, map_sub, map_mul]
      have hf0 : qmap f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hf0, mul_zero, sub_zero]
    · change qmap.kerSquareLift (mk2 (shift Y)) = qmap Y
      have hX1 : shift Y = Y - C * f := MvPolynomial.aeval_X ![X - B * f, Y - C * f] 1
      rw [hX1]
      have hsq : qmap.kerSquareLift (mk2 (Y - C * f)) = qmap (Y - C * f) := rfl
      rw [hsq, map_sub, map_mul]
      have hf0 : qmap f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hf0, mul_zero, sub_zero]
  have hfs : Algebra.FormallySmooth K (PlanePoly K ⧸ I) :=
    Algebra.FormallySmooth.of_split qmap sec hsec
  have hfp : Algebra.FinitePresentation K (PlanePoly K ⧸ I) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton f)
  exact ⟨hfs, hfp⟩

end CurveDef

section NormPoly

variable {S : Type*} [CommRing S]

noncomputable def mulMatrix (p q : Polynomial S) (d : ℕ) : Matrix (Fin d) (Fin d) S :=
  Matrix.of fun i j => ((q * Polynomial.X ^ j.val) %ₘ p).coeff i.val

noncomputable def normPoly (p q : Polynomial S) (d : ℕ) : S :=
  (mulMatrix p q d).det

lemma modByMonic_eq_of_dvd_sub' {p a b : Polynomial S} (hp : p.Monic) (hdvd : p ∣ a - b) :
    a %ₘ p = b %ₘ p := by
  have h0 : (a - b) %ₘ p = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hp).mpr hdvd
  rw [Polynomial.sub_modByMonic] at h0
  exact sub_eq_zero.mp h0

lemma C_mul_modByMonic' [Nontrivial S] {p q : Polynomial S} (hp : p.Monic) (c : S) :
    (Polynomial.C c * q) %ₘ p = Polynomial.C c * (q %ₘ p) := by
  have hdeg : (Polynomial.C c * (q %ₘ p)).degree < p.degree := by
    calc (Polynomial.C c * (q %ₘ p)).degree
        ≤ (Polynomial.C c).degree + (q %ₘ p).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (q %ₘ p).degree := add_le_add Polynomial.degree_C_le le_rfl
      _ = (q %ₘ p).degree := zero_add _
      _ < p.degree := Polynomial.degree_modByMonic_lt q hp
  have hdiv := Polynomial.modByMonic_add_div q p
  have hmul : Polynomial.C c * q =
      Polynomial.C c * (q %ₘ p) + p * (Polynomial.C c * (q /ₘ p)) := by
    calc Polynomial.C c * q
        = Polynomial.C c * (q %ₘ p + p * (q /ₘ p)) := by rw [hdiv]
      _ = Polynomial.C c * (q %ₘ p) + p * (Polynomial.C c * (q /ₘ p)) := by ring
  exact (Polynomial.div_modByMonic_unique (Polynomial.C c * (q /ₘ p))
    (Polynomial.C c * (q %ₘ p)) hp ⟨hmul.symm, hdeg⟩).2

lemma map_normPoly {S' : Type*} [CommRing S'] (φ : S →+* S')
    {p q : Polynomial S} (hp : p.Monic) (d : ℕ) :
    φ (normPoly p q d) = normPoly (p.map φ) (q.map φ) d := by
  rw [normPoly, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mulMatrix, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic φ hp, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

lemma normPoly_modByMonic {p q : Polynomial S} (hp : p.Monic) (d : ℕ) :
    normPoly p (q %ₘ p) d = normPoly p q d := by
  unfold normPoly mulMatrix
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  have hmod : (q %ₘ p) * Polynomial.X ^ j.val %ₘ p = q * Polynomial.X ^ j.val %ₘ p := by
    refine modByMonic_eq_of_dvd_sub' hp ?_
    have h1 := Polynomial.modByMonic_add_div q p
    refine ⟨-(q /ₘ p) * Polynomial.X ^ j.val, ?_⟩
    linear_combination (Polynomial.X ^ j.val) * h1
  rw [hmod]

lemma normPoly_eq_of_dvd_sub {p q₁ q₂ : Polynomial S} (hp : p.Monic) (hdvd : p ∣ q₁ - q₂) (d : ℕ) :
    normPoly p q₁ d = normPoly p q₂ d := by
  rw [← normPoly_modByMonic hp, ← normPoly_modByMonic (q := q₂) hp,
    modByMonic_eq_of_dvd_sub' hp hdvd]

lemma normPoly_C_mul [Nontrivial S] {p q : Polynomial S} (hp : p.Monic) (c : S) (d : ℕ) :
    normPoly p (Polynomial.C c * q) d = c ^ d * normPoly p q d := by
  unfold normPoly
  have hm : mulMatrix p (Polynomial.C c * q) d = c • mulMatrix p q d := by
    ext i j
    simp only [mulMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_assoc, C_mul_modByMonic' hp, Polynomial.coeff_C_mul]
  rw [hm, Matrix.det_smul, Fintype.card_fin]

lemma normPoly_C [Nontrivial S] {p : Polynomial S} (hp : p.Monic) {d : ℕ}
    (hd : p.natDegree = d) (c : S) :
    normPoly p (Polynomial.C c) d = c ^ d := by
  unfold normPoly
  have hm : mulMatrix p (Polynomial.C c) d = Matrix.diagonal (fun _ : Fin d => c) := by
    ext i j
    simp only [mulMatrix, Matrix.of_apply, Matrix.diagonal_apply]
    have hdeg : (Polynomial.C c * Polynomial.X ^ j.val).degree < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp.ne_zero, hd]
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr j.isLt)
    rw [(Polynomial.modByMonic_eq_self_iff hp).mpr hdeg, Polynomial.coeff_C_mul_X_pow]
    by_cases hij : i = j
    · subst hij; simp
    · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, this]
  rw [hm, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma normPoly_eq_zero_of_common_root [IsDomain S] {p q : Polynomial S}
    (hp : p.Monic) {d : ℕ} (hd : p.natDegree = d) (hd0 : 0 < d)
    {y : S} (hpy : p.eval y = 0) (hqy : q.eval y = 0) :
    normPoly p q d = 0 := by
  rw [normPoly, ← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun i : Fin d => y ^ i.val, ?_, ?_⟩
  · intro hv
    have h0 := congr_fun hv ⟨0, hd0⟩
    simp at h0
  · ext j
    simp only [Matrix.vecMul, dotProduct, mulMatrix, Matrix.of_apply, Pi.zero_apply]
    let r : Polynomial S := (q * Polynomial.X ^ j.val) %ₘ p
    have hr_deg : r.degree < (d : WithBot ℕ) := by
      have := Polynomial.degree_modByMonic_lt (q * Polynomial.X ^ j.val) hp
      rwa [Polynomial.degree_eq_natDegree hp.ne_zero, hd] at this
    have hr_nd : r.natDegree < d := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]; exact hd0
      · have : (r.natDegree : WithBot ℕ) < (d : WithBot ℕ) := by
          rwa [← Polynomial.degree_eq_natDegree hr0]
        exact WithBot.coe_lt_coe.mp this
    have hsum : ∑ i : Fin d, y ^ i.val * r.coeff i.val = r.eval y := by
      rw [Polynomial.eval_eq_sum_range' hr_nd]
      rw [Fin.sum_univ_eq_sum_range (fun k => y ^ k * r.coeff k) d]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsum]
    have hdiv := Polynomial.modByMonic_add_div (q * Polynomial.X ^ j.val) p
    have heval := congr_arg (Polynomial.eval y) hdiv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      hpy, hqy, zero_mul, add_zero] at heval
    exact heval

lemma exists_mul_dvd_of_normPoly_eq_zero [IsDomain S] {p q : Polynomial S}
    (hp : p.Monic) {d : ℕ} (hd : p.natDegree = d) (hdet : normPoly p q d = 0) :
    ∃ r : Polynomial S, r ≠ 0 ∧ r.natDegree < d ∧ p ∣ q * r := by
  rw [normPoly, ← Matrix.exists_mulVec_eq_zero_iff] at hdet
  obtain ⟨w, hw_ne, hw_eq⟩ := hdet
  let r : Polynomial S := ∑ j : Fin d, Polynomial.C (w j) * Polynomial.X ^ j.val
  have hr_coeff : ∀ k : ℕ, r.coeff k = if hk : k < d then w ⟨k, hk⟩ else 0 := by
    intro k
    simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
        simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      intro j _
      have : k ≠ j.val := fun h => hk (h ▸ j.isLt)
      simp [this]
  have hr_ne : r ≠ 0 := by
    intro h0
    apply hw_ne
    ext j
    have := hr_coeff j.val
    rw [h0, Polynomial.coeff_zero, dif_pos j.isLt] at this
    exact this.symm
  have hr_deg : r.natDegree < d := by
    refine (Polynomial.natDegree_lt_iff_degree_lt hr_ne).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [hr_coeff m, dif_neg (not_lt.mpr hm)]
  have hmod0 : (q * r) %ₘ p = 0 := by
    have hqr_mod : (q * r) %ₘ p = ∑ j : Fin d, Polynomial.C (w j) * ((q * Polynomial.X ^ j.val) %ₘ p) := by
      have hmul : q * r = ∑ j : Fin d, Polynomial.C (w j) * (q * Polynomial.X ^ j.val) := by
        simp only [r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul]
      clear hmul
      induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
      | empty => simp [Polynomial.zero_modByMonic]
      | cons j s hj ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Polynomial.add_modByMonic, ih,
          C_mul_modByMonic' hp]
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < d
    · rw [hqr_mod, Polynomial.finsetSum_coeff]
      have hrow := congr_fun hw_eq ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct, mulMatrix, Matrix.of_apply, Pi.zero_apply] at hrow
      calc ∑ j : Fin d, (Polynomial.C (w j) * (q * Polynomial.X ^ j.val %ₘ p)).coeff k
          = ∑ j : Fin d, (q * Polynomial.X ^ j.val %ₘ p).coeff k * w j := by
              refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_C_mul, mul_comm]
        _ = 0 := hrow
    · have hlt := Polynomial.degree_modByMonic_lt (q * r) hp
      rw [Polynomial.degree_eq_natDegree hp.ne_zero, hd] at hlt
      by_cases hm0 : (q * r) %ₘ p = 0
      · rw [hm0, Polynomial.coeff_zero]
      · have hnd : ((q * r) %ₘ p).natDegree < d := by
          have : (((q * r) %ₘ p).natDegree : WithBot ℕ) < (d : WithBot ℕ) := by
            rwa [← Polynomial.degree_eq_natDegree hm0]
          exact WithBot.coe_lt_coe.mp this
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hnd (not_lt.mp hk))
  have hdvd : p ∣ q * r := (Polynomial.modByMonic_eq_zero_iff_dvd hp).mp hmod0
  exact ⟨r, hr_ne, hr_deg, hdvd⟩

lemma normPoly_ne_zero_of_not_dvd [IsDomain S] {p q : Polynomial S}
    (hp : p.Monic) {d : ℕ} (hd : p.natDegree = d)
    (hprime : ∀ r : Polynomial S, p ∣ q * r → p ∣ r) :
    normPoly p q d ≠ 0 := by
  intro h0
  obtain ⟨r, hr_ne, hr_deg, hdvd⟩ := exists_mul_dvd_of_normPoly_eq_zero hp hd h0
  have hpr : p ∣ r := hprime r hdvd
  have hle : p.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hpr hr_ne
  omega

lemma exists_common_root_of_normPoly_eq_zero {F : Type*} [Field F] [IsAlgClosed F]
    {p q : Polynomial F} (hp : p.Monic) {d : ℕ} (hd : p.natDegree = d)
    (hdet : normPoly p q d = 0) :
    ∃ y : F, p.eval y = 0 ∧ q.eval y = 0 := by
  obtain ⟨r, hr_ne, hr_deg, hdvd⟩ := exists_mul_dvd_of_normPoly_eq_zero hp hd hdet
  by_contra hno
  push Not at hno
  have hcop : IsCoprime p q := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := F) F]
    intro y
    by_cases hpy : p.eval y = 0
    · right; simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using hno y hpy
    · left; simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using hpy
  have hpr : p ∣ r := hcop.dvd_of_dvd_mul_left hdvd
  have hle : p.natDegree ≤ r.natDegree := Polynomial.natDegree_le_of_dvd hpr hr_ne
  omega

end NormPoly

section Reduction

lemma eq_C_mul_X_sub_C_pow_of_unique_root {F : Type*} [Field F] [IsAlgClosed F]
    {p : Polynomial F} (hp0 : p ≠ 0) {x0 : F}
    (hroot : p.eval x0 = 0) (huniq : ∀ x : F, p.eval x = 0 → x = x0) :
    ∃ lam : F, ∃ n : ℕ, lam ≠ 0 ∧ 1 ≤ n ∧ p = Polynomial.C lam * (Polynomial.X - Polynomial.C x0) ^ n := by
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hprod := hsplits.eq_prod_roots
  have hall : ∀ a ∈ p.roots, a = x0 := fun a ha => huniq a ((Polynomial.mem_roots hp0).mp ha)
  have hrep : p.roots = Multiset.replicate p.roots.card x0 := Multiset.eq_replicate_card.mpr hall
  have hcard : p.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hpos : 1 ≤ p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hroot hp0
    simp only [Polynomial.eval_C] at hroot
    rw [hroot, map_zero] at hp0
    exact hp0 rfl
  refine ⟨p.leadingCoeff, p.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hp0, hpos, ?_⟩
  conv_lhs => rw [hprod, hrep, Multiset.map_replicate, Multiset.prod_replicate, hcard]

lemma unified_reduction {K : Type*} [Field K] [IsAlgClosed K] (V : ValuationSubring K)
    (F : PlanePoly V)
    (hFY_monic : (toPolyY V F).Monic) (hFY_deg : (toPolyY V F).natDegree = 3)
    (hFX_monic : (toPolyX V F).Monic) (hFX_deg : (toPolyX V F).natDegree = 4)
    (hFK_irr : Irreducible (MvPolynomial.map V.subtype F))
    (hFκ_prime : ∀ a b : PlanePoly (IsLocalRing.ResidueField V),
      MvPolynomial.map (IsLocalRing.residue V) F ∣ a * b →
      MvPolynomial.map (IsLocalRing.residue V) F ∣ a ∨
      MvPolynomial.map (IsLocalRing.residue V) F ∣ b)
    (G : PlanePoly K) (x0 y0 : V)
    (hrad : (Ideal.span {MvPolynomial.map V.subtype F, G}).radical =
      MvPolynomial.vanishingIdeal K {![x0.1, y0.1]}) :
    ∃ (gBar : PlanePoly (IsLocalRing.ResidueField V))
      (lam mu : IsLocalRing.ResidueField V) (n m : ℕ),
      lam ≠ 0 ∧ mu ≠ 0 ∧ 1 ≤ n ∧ 1 ≤ m ∧
      normPoly (toPolyY _ (MvPolynomial.map (IsLocalRing.residue V) F)) (toPolyY _ gBar) 3 =
        Polynomial.C lam * (Polynomial.X - Polynomial.C (IsLocalRing.residue V x0)) ^ n ∧
      normPoly (toPolyX _ (MvPolynomial.map (IsLocalRing.residue V) F)) (toPolyX _ gBar) 4 =
        Polynomial.C mu * (Polynomial.X - Polynomial.C (IsLocalRing.residue V y0)) ^ m := by
  classical
  let κ := IsLocalRing.ResidueField V
  let res : V →+* κ := IsLocalRing.residue V
  let FK : PlanePoly K := MvPolynomial.map V.subtype F
  let Fκ : PlanePoly κ := MvPolynomial.map res F
  have hFKY_eq : toPolyY K FK = (toPolyY V F).map (Polynomial.mapRingHom V.subtype) :=
    toPolyY_map V V.subtype F
  have hFKX_eq : toPolyX K FK = (toPolyX V F).map (Polynomial.mapRingHom V.subtype) :=
    toPolyX_map V V.subtype F
  have hFKY_monic : (toPolyY K FK).Monic := hFKY_eq ▸ hFY_monic.map _
  have hFKY_deg : (toPolyY K FK).natDegree = 3 := hFKY_eq ▸ (hFY_monic.natDegree_map _).trans hFY_deg
  have hFKX_monic : (toPolyX K FK).Monic := hFKX_eq ▸ hFX_monic.map _
  have hFKX_deg : (toPolyX K FK).natDegree = 4 := hFKX_eq ▸ (hFX_monic.natDegree_map _).trans hFX_deg
  have hFκY_eq : toPolyY κ Fκ = (toPolyY V F).map (Polynomial.mapRingHom res) :=
    toPolyY_map V res F
  have hFκX_eq : toPolyX κ Fκ = (toPolyX V F).map (Polynomial.mapRingHom res) :=
    toPolyX_map V res F
  have hFκY_monic : (toPolyY κ Fκ).Monic := hFκY_eq ▸ hFY_monic.map _
  have hFκY_deg : (toPolyY κ Fκ).natDegree = 3 := hFκY_eq ▸ (hFY_monic.natDegree_map _).trans hFY_deg
  have hFκX_monic : (toPolyX κ Fκ).Monic := hFκX_eq ▸ hFX_monic.map _
  have hFκX_deg : (toPolyX κ Fκ).natDegree = 4 := hFκX_eq ▸ (hFX_monic.natDegree_map _).trans hFX_deg
  -- Step 1: FK does not divide G
  have hFK_prime : Prime FK := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFK_irr
  have hnot_dvd : ¬ (FK ∣ G) := by
    intro hdvd
    have hspan : Ideal.span {FK, G} = Ideal.span {FK} := by
      refine le_antisymm ?_ (Ideal.span_mono (by simp))
      rw [Ideal.span_le]
      rintro p (rfl | rfl)
      · exact Ideal.subset_span rfl
      · exact Ideal.mem_span_singleton.mpr hdvd
    have hprime_span : (Ideal.span {FK}).IsPrime :=
      (Ideal.span_singleton_prime hFK_prime.ne_zero).mpr hFK_prime
    have hrad_eq : Ideal.span {FK} = MvPolynomial.vanishingIdeal K {![x0.1, y0.1]} := by
      rw [← hprime_span.radical, ← hspan, hrad]
    have hx_mem : MvPolynomial.X 0 - MvPolynomial.C x0.1 ∈ Ideal.span {FK} := by
      rw [hrad_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have hdvd_x : FK ∣ MvPolynomial.X 0 - MvPolynomial.C x0.1 := Ideal.mem_span_singleton.mp hx_mem
    have hdvd_Y : toPolyY K FK ∣ Polynomial.C (Polynomial.X - Polynomial.C x0.1) := by
      obtain ⟨q, hq⟩ := hdvd_x
      refine ⟨toPolyY K q, ?_⟩
      have := congr_arg (toPolyY K) hq
      simpa [map_sub, map_mul] using this
    have hCne : (Polynomial.C (Polynomial.X - Polynomial.C x0.1) : Polynomial (Polynomial K)) ≠ 0 := by
      intro h0
      have := congr_arg (fun p => p.coeff 0) h0
      simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
      have hdeg := congr_arg Polynomial.natDegree this
      simp at hdeg
    have hle := Polynomial.natDegree_le_of_dvd hdvd_Y hCne
    simp [hFKY_deg] at hle
  -- Step 2: Reduce G mod toPolyY K FK and scale into PlanePoly V
  let rY : Polynomial (Polynomial K) := (toPolyY K G) %ₘ (toPolyY K FK)
  have hrY_ne : rY ≠ 0 := by
    intro h0
    have hdvdY : toPolyY K FK ∣ toPolyY K G := (Polynomial.modByMonic_eq_zero_iff_dvd hFKY_monic).mp h0
    obtain ⟨q, hq⟩ := hdvdY
    apply hnot_dvd
    refine ⟨(toPolyY K).symm q, ?_⟩
    apply (toPolyY K).injective
    simpa using hq
  let r : PlanePoly K := (toPolyY K).symm rY
  have hr_ne : r ≠ 0 := fun h => hrY_ne (by simpa [r] using congr_arg (toPolyY K) h)
  have hsupp_ne : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr_ne
  let coeffs : Finset K := r.support.image (fun m => r.coeff m)
  have hcoeffs_ne : coeffs.Nonempty := hsupp_ne.image _
  have hcoeffs_nz : ∀ a ∈ coeffs, a ≠ 0 := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    exact MvPolynomial.mem_support_iff.mp hm
  obtain ⟨c, hc_mem, hc_min⟩ := valuationSubring_exists_min_val V coeffs hcoeffs_ne hcoeffs_nz
  obtain ⟨m0, hm0_supp, hm0_eq⟩ := Finset.mem_image.mp hc_mem
  have hc0 : c ≠ 0 := hcoeffs_nz c hc_mem
  have hdiv_mem : ∀ m : Fin 2 →₀ ℕ, r.coeff m / c ∈ V := by
    intro m
    by_cases hm : m ∈ r.support
    · exact hc_min (r.coeff m) (Finset.mem_image_of_mem _ hm)
    · have : r.coeff m = 0 := not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hm)
      rw [this, zero_div]
      exact V.zero_mem
  let gV : PlanePoly V := ∑ m ∈ r.support, MvPolynomial.monomial m ⟨r.coeff m / c, hdiv_mem m⟩
  let gK : PlanePoly K := MvPolynomial.map V.subtype gV
  let gBar : PlanePoly κ := MvPolynomial.map res gV
  have hgK_eq : gK = MvPolynomial.C c⁻¹ * r := by
    ext m
    simp only [gK, gV, MvPolynomial.coeff_map, map_sum, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ r.support
    · rw [Finset.sum_eq_single m]
      · simp [div_eq_inv_mul]
      · intro b _ hbm; simp [hbm]
      · intro h; exact (h hm).elim
    · rw [Finset.sum_eq_zero]
      · have : r.coeff m = 0 := not_not.mp (by simpa [MvPolynomial.mem_support_iff] using hm)
        rw [this, mul_zero]
      · intro b hb
        have : b ≠ m := fun h => hm (h ▸ hb)
        simp [this]
  have hgV_coeff_m0 : gV.coeff m0 = 1 := by
    apply Subtype.ext
    simp only [gV, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp [hm0_eq, div_self hc0]
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm0_supp).elim
  have hgBar_ne : gBar ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun p => MvPolynomial.coeff m0 p) h0
    simp only [gBar, MvPolynomial.coeff_map, hgV_coeff_m0, map_one, MvPolynomial.coeff_zero] at h1
    exact one_ne_zero h1
  have hgBar_deg : ∀ k : ℕ, 3 ≤ k → (toPolyY κ gBar).coeff k = 0 := by
    intro k hk
    have hV0 : (toPolyY V gV).coeff k = 0 := by
      apply Polynomial.map_injective V.subtype V.subtype_injective
      rw [Polynomial.map_zero]
      change (Polynomial.mapRingHom V.subtype) ((toPolyY V gV).coeff k) = 0
      rw [← Polynomial.coeff_map, ← toPolyY_map V V.subtype gV]
      change (toPolyY K gK).coeff k = 0
      rw [hgK_eq, map_mul, toPolyY_C]
      have hr_toY : toPolyY K r = rY := (toPolyY K).apply_symm_apply rY
      rw [hr_toY, Polynomial.coeff_C_mul]
      have hlt : rY.degree < (3 : WithBot ℕ) := by
        have := Polynomial.degree_modByMonic_lt (toPolyY K G) hFKY_monic
        rwa [Polynomial.degree_eq_natDegree hFKY_monic.ne_zero, hFKY_deg] at this
      have hcoeff0 : rY.coeff k = 0 := (Polynomial.degree_lt_iff_coeff_zero rY 3).mp hlt k hk
      rw [hcoeff0, mul_zero]
    rw [toPolyY_map V res gV, Polynomial.coeff_map, hV0, map_zero]
  have hgBar_not_dvd : ¬ (Fκ ∣ gBar) := by
    intro hdvd
    have hdvdY : toPolyY κ Fκ ∣ toPolyY κ gBar := by
      obtain ⟨q, hq⟩ := hdvd
      exact ⟨toPolyY κ q, by rw [hq, map_mul]⟩
    have hgBarY_ne : toPolyY κ gBar ≠ 0 := fun h =>
      hgBar_ne ((toPolyY κ).injective (by simpa using h))
    have hle := Polynomial.natDegree_le_of_dvd hdvdY hgBarY_ne
    have hlt : (toPolyY κ gBar).natDegree < 3 := by
      refine (Polynomial.natDegree_lt_iff_degree_lt hgBarY_ne).mpr ?_
      exact (Polynomial.degree_lt_iff_coeff_zero (toPolyY κ gBar) 3).mpr hgBar_deg
    omega
  -- Step 3: Show Ideal.span {FK, gK} = Ideal.span {FK, G}
  have hFK_dvd_sub : FK ∣ G - r := by
    have hdiv := Polynomial.modByMonic_add_div (toPolyY K G) (toPolyY K FK)
    refine ⟨(toPolyY K).symm ((toPolyY K G) /ₘ (toPolyY K FK)), ?_⟩
    apply (toPolyY K).injective
    have hr_toY : toPolyY K r = rY := (toPolyY K).apply_symm_apply rY
    rw [map_sub, map_mul, hr_toY, (toPolyY K).apply_symm_apply]
    linear_combination -hdiv
  have hspan_eq : Ideal.span {FK, gK} = Ideal.span {FK, G} := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro p (hp | hp)
      · rw [hp]; exact Ideal.subset_span (by simp)
      · rw [hp, hgK_eq]
        refine Ideal.mul_mem_left _ _ ?_
        have hGr : r = G - (G - r) := by ring
        rw [hGr]
        refine Ideal.sub_mem _ (Ideal.subset_span (by simp)) ?_
        obtain ⟨q, hq⟩ := hFK_dvd_sub
        rw [hq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    · rw [Ideal.span_le]
      rintro p (hp | hp)
      · rw [hp]; exact Ideal.subset_span (by simp)
      · rw [hp]
        have hG : G = MvPolynomial.C c * gK + (G - r) := by
          rw [hgK_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
          ring
        rw [hG]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) ?_
        obtain ⟨q, hq⟩ := hFK_dvd_sub
        rw [hq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hrad_gK : (Ideal.span {FK, gK}).radical = MvPolynomial.vanishingIdeal K {![x0.1, y0.1]} := by
    rw [hspan_eq, hrad]
  have hFK_zero : MvPolynomial.aeval ![x0.1, y0.1] FK = 0 := by
    have hmem : FK ∈ MvPolynomial.vanishingIdeal K {![x0.1, y0.1]} := by
      rw [← hrad_gK]
      exact Ideal.le_radical (Ideal.subset_span (by simp))
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mp hmem
  have hgK_zero : MvPolynomial.aeval ![x0.1, y0.1] gK = 0 := by
    have hmem : gK ∈ MvPolynomial.vanishingIdeal K {![x0.1, y0.1]} := by
      rw [← hrad_gK]
      exact Ideal.le_radical (Ideal.subset_span (by simp))
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mp hmem
  have hcommon_uniq : ∀ x y : K, MvPolynomial.aeval ![x, y] FK = 0 →
      MvPolynomial.aeval ![x, y] gK = 0 → x = x0.1 ∧ y = y0.1 := by
    intro x y hfx hgx
    have hle : Ideal.span {FK, gK} ≤ MvPolynomial.vanishingIdeal K {![x, y]} := by
      rw [Ideal.span_le]
      rintro p (hp | hp)
      · rw [hp, SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_singleton_iff]; exact hfx
      · rw [hp, SetLike.mem_coe, MvPolynomial.mem_vanishingIdeal_singleton_iff]; exact hgx
    have hrad_le : MvPolynomial.vanishingIdeal K {![x0.1, y0.1]} ≤
        MvPolynomial.vanishingIdeal K {![x, y]} := by
      rw [← hrad_gK]
      exact (inferInstance : (MvPolynomial.vanishingIdeal K {![x, y]}).IsPrime).isRadical.radical_le_iff.mpr hle
    have hmax : (MvPolynomial.vanishingIdeal K {![x0.1, y0.1]}).IsMaximal := inferInstance
    have hne_top : (MvPolynomial.vanishingIdeal K {![x, y]}) ≠ ⊤ :=
      (inferInstance : (MvPolynomial.vanishingIdeal K {![x, y]}).IsMaximal).ne_top
    have heq : MvPolynomial.vanishingIdeal K {![x0.1, y0.1]} =
        MvPolynomial.vanishingIdeal K {![x, y]} := hmax.eq_of_le hne_top hrad_le
    have hx_eq : x = x0.1 := by
      have hm : MvPolynomial.X 0 - MvPolynomial.C x0.1 ∈ MvPolynomial.vanishingIdeal K {![x, y]} := by
        rw [← heq, MvPolynomial.mem_vanishingIdeal_singleton_iff]; simp
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
      simpa [sub_eq_zero] using hm
    have hy_eq : y = y0.1 := by
      have hm : MvPolynomial.X 1 - MvPolynomial.C y0.1 ∈ MvPolynomial.vanishingIdeal K {![x, y]} := by
        rw [← heq, MvPolynomial.mem_vanishingIdeal_singleton_iff]; simp
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
      simpa [sub_eq_zero] using hm
    exact ⟨hx_eq, hy_eq⟩
  have hgK_not_dvd : ¬ (FK ∣ gK) := by
    intro hdvd
    apply hnot_dvd
    have : G ∈ Ideal.span {FK, gK} := by rw [hspan_eq]; exact Ideal.subset_span (by simp)
    have hsp : Ideal.span {FK, gK} = Ideal.span {FK} := by
      refine le_antisymm ?_ (Ideal.span_mono (by simp))
      rw [Ideal.span_le]
      rintro p (rfl | rfl)
      · exact Ideal.subset_span rfl
      · exact Ideal.mem_span_singleton.mpr hdvd
    rw [hsp, Ideal.mem_span_singleton] at this
    exact this
  -- Step 4: X-norm over K, pull back to V, reduce to κ
  let NXV : Polynomial V := normPoly (toPolyY V F) (toPolyY V gV) 3
  let NXK : Polynomial K := normPoly (toPolyY K FK) (toPolyY K gK) 3
  let NXκ : Polynomial κ := normPoly (toPolyY κ Fκ) (toPolyY κ gBar) 3
  have hNXK_ne : NXK ≠ 0 := by
    refine normPoly_ne_zero_of_not_dvd hFKY_monic hFKY_deg fun q hq => ?_
    have hmul : FK ∣ gK * (toPolyY K).symm q := by
      obtain ⟨w, hw⟩ := hq
      refine ⟨(toPolyY K).symm w, ?_⟩
      apply (toPolyY K).injective
      simpa [map_mul] using hw
    rcases hFK_prime.dvd_or_dvd hmul with h1 | h2
    · exact (hgK_not_dvd h1).elim
    · obtain ⟨w, hw⟩ := h2
      refine ⟨toPolyY K w, ?_⟩
      have := congr_arg (toPolyY K) hw
      simpa [map_mul] using this
  have hNXK_root : NXK.eval x0.1 = 0 := by
    change (Polynomial.evalRingHom x0.1) (normPoly (toPolyY K FK) (toPolyY K gK) 3) = 0
    rw [map_normPoly (Polynomial.evalRingHom x0.1) hFKY_monic]
    refine normPoly_eq_zero_of_common_root (hFKY_monic.map _)
      ((hFKY_monic.natDegree_map _).trans hFKY_deg) (by decide) (y := y0.1) ?_ ?_
    · rw [eval_toPolyY]; exact hFK_zero
    · rw [eval_toPolyY]; exact hgK_zero
  have hNXK_uniq : ∀ x : K, NXK.eval x = 0 → x = x0.1 := by
    intro x hx
    change (Polynomial.evalRingHom x) (normPoly (toPolyY K FK) (toPolyY K gK) 3) = 0 at hx
    rw [map_normPoly (Polynomial.evalRingHom x) hFKY_monic] at hx
    obtain ⟨y, hfy, hgy⟩ := exists_common_root_of_normPoly_eq_zero (hFKY_monic.map _)
      ((hFKY_monic.natDegree_map _).trans hFKY_deg) hx
    rw [eval_toPolyY] at hfy hgy
    exact (hcommon_uniq x y hfy hgy).1
  obtain ⟨lamK, n, hlamK_ne, hn1, hNXK_eq⟩ :=
    eq_C_mul_X_sub_C_pow_of_unique_root hNXK_ne hNXK_root hNXK_uniq
  have hNXV_mapK : NXV.map V.subtype = NXK := by
    change (Polynomial.mapRingHom V.subtype) (normPoly (toPolyY V F) (toPolyY V gV) 3) = _
    rw [map_normPoly (Polynomial.mapRingHom V.subtype) hFY_monic,
      ← toPolyY_map V V.subtype F, ← toPolyY_map V V.subtype gV]
  let lamV : V := NXV.coeff n
  have hlamV_val : V.subtype lamV = lamK := by
    have hcoeff := congr_arg (fun p => p.coeff n) (hNXV_mapK.trans hNXK_eq)
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hcoeff
    have hmon : ((Polynomial.X - Polynomial.C x0.1) ^ n).coeff n = 1 := by
      have hm : ((Polynomial.X - Polynomial.C x0.1) ^ n).Monic := (Polynomial.monic_X_sub_C x0.1).pow n
      have hd : ((Polynomial.X - Polynomial.C x0.1) ^ n).natDegree = n := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      simpa [Polynomial.leadingCoeff, hd] using hm.leadingCoeff
    rw [hmon, mul_one] at hcoeff
    exact hcoeff
  have hNXV_eq : NXV = Polynomial.C lamV * (Polynomial.X - Polynomial.C x0) ^ n := by
    apply Polynomial.map_injective V.subtype V.subtype_injective
    rw [hNXV_mapK, hNXK_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hlamV_val]
    rfl
  have hNXκ_eq : NXκ = Polynomial.C (res lamV) * (Polynomial.X - Polynomial.C (res x0)) ^ n := by
    have hmap : NXV.map res = NXκ := by
      change (Polynomial.mapRingHom res) (normPoly (toPolyY V F) (toPolyY V gV) 3) = _
      rw [map_normPoly (Polynomial.mapRingHom res) hFY_monic,
        ← toPolyY_map V res F, ← toPolyY_map V res gV]
    rw [← hmap, hNXV_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hNXκ_ne : NXκ ≠ 0 := by
    refine normPoly_ne_zero_of_not_dvd hFκY_monic hFκY_deg fun q hq => ?_
    have hmul : Fκ ∣ gBar * (toPolyY κ).symm q := by
      obtain ⟨w, hw⟩ := hq
      refine ⟨(toPolyY κ).symm w, ?_⟩
      apply (toPolyY κ).injective
      simpa [map_mul] using hw
    rcases hFκ_prime gBar ((toPolyY κ).symm q) hmul with h1 | h2
    · exact (hgBar_not_dvd h1).elim
    · obtain ⟨w, hw⟩ := h2
      refine ⟨toPolyY κ w, ?_⟩
      have := congr_arg (toPolyY κ) hw
      simpa [map_mul] using this
  have hlamBar_ne : res lamV ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hNXκ_eq
    exact hNXκ_ne hNXκ_eq
  -- Step 5: Y-norm over K, pull back to V, reduce to κ
  let NYV : Polynomial V := normPoly (toPolyX V F) (toPolyX V gV) 4
  let NYK : Polynomial K := normPoly (toPolyX K FK) (toPolyX K gK) 4
  let NYκ : Polynomial κ := normPoly (toPolyX κ Fκ) (toPolyX κ gBar) 4
  have hNYK_ne : NYK ≠ 0 := by
    refine normPoly_ne_zero_of_not_dvd hFKX_monic hFKX_deg fun q hq => ?_
    have hmul : FK ∣ gK * (toPolyX K).symm q := by
      obtain ⟨w, hw⟩ := hq
      refine ⟨(toPolyX K).symm w, ?_⟩
      apply (toPolyX K).injective
      simpa [map_mul] using hw
    rcases hFK_prime.dvd_or_dvd hmul with h1 | h2
    · exact (hgK_not_dvd h1).elim
    · obtain ⟨w, hw⟩ := h2
      refine ⟨toPolyX K w, ?_⟩
      have := congr_arg (toPolyX K) hw
      simpa [map_mul] using this
  have hNYK_root : NYK.eval y0.1 = 0 := by
    change (Polynomial.evalRingHom y0.1) (normPoly (toPolyX K FK) (toPolyX K gK) 4) = 0
    rw [map_normPoly (Polynomial.evalRingHom y0.1) hFKX_monic]
    refine normPoly_eq_zero_of_common_root (hFKX_monic.map _)
      ((hFKX_monic.natDegree_map _).trans hFKX_deg) (by decide) (y := x0.1) ?_ ?_
    · rw [eval_toPolyX]; exact hFK_zero
    · rw [eval_toPolyX]; exact hgK_zero
  have hNYK_uniq : ∀ y : K, NYK.eval y = 0 → y = y0.1 := by
    intro y hy
    change (Polynomial.evalRingHom y) (normPoly (toPolyX K FK) (toPolyX K gK) 4) = 0 at hy
    rw [map_normPoly (Polynomial.evalRingHom y) hFKX_monic] at hy
    obtain ⟨x, hfx, hgx⟩ := exists_common_root_of_normPoly_eq_zero (hFKX_monic.map _)
      ((hFKX_monic.natDegree_map _).trans hFKX_deg) hy
    rw [eval_toPolyX] at hfx hgx
    exact (hcommon_uniq x y hfx hgx).2
  obtain ⟨muK, m, hmuK_ne, hm1, hNYK_eq⟩ :=
    eq_C_mul_X_sub_C_pow_of_unique_root hNYK_ne hNYK_root hNYK_uniq
  have hNYV_mapK : NYV.map V.subtype = NYK := by
    change (Polynomial.mapRingHom V.subtype) (normPoly (toPolyX V F) (toPolyX V gV) 4) = _
    rw [map_normPoly (Polynomial.mapRingHom V.subtype) hFX_monic,
      ← toPolyX_map V V.subtype F, ← toPolyX_map V V.subtype gV]
  let muV : V := NYV.coeff m
  have hmuV_val : V.subtype muV = muK := by
    have hcoeff := congr_arg (fun p => p.coeff m) (hNYV_mapK.trans hNYK_eq)
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hcoeff
    have hmon : ((Polynomial.X - Polynomial.C y0.1) ^ m).coeff m = 1 := by
      have hm : ((Polynomial.X - Polynomial.C y0.1) ^ m).Monic := (Polynomial.monic_X_sub_C y0.1).pow m
      have hd : ((Polynomial.X - Polynomial.C y0.1) ^ m).natDegree = m := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      simpa [Polynomial.leadingCoeff, hd] using hm.leadingCoeff
    rw [hmon, mul_one] at hcoeff
    exact hcoeff
  have hNYV_eq : NYV = Polynomial.C muV * (Polynomial.X - Polynomial.C y0) ^ m := by
    apply Polynomial.map_injective V.subtype V.subtype_injective
    rw [hNYV_mapK, hNYK_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hmuV_val]
    rfl
  have hNYκ_eq : NYκ = Polynomial.C (res muV) * (Polynomial.X - Polynomial.C (res y0)) ^ m := by
    have hmap : NYV.map res = NYκ := by
      change (Polynomial.mapRingHom res) (normPoly (toPolyX V F) (toPolyX V gV) 4) = _
      rw [map_normPoly (Polynomial.mapRingHom res) hFX_monic,
        ← toPolyX_map V res F, ← toPolyX_map V res gV]
    rw [← hmap, hNYV_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hNYκ_ne : NYκ ≠ 0 := by
    refine normPoly_ne_zero_of_not_dvd hFκX_monic hFκX_deg fun q hq => ?_
    have hmul : Fκ ∣ gBar * (toPolyX κ).symm q := by
      obtain ⟨w, hw⟩ := hq
      refine ⟨(toPolyX κ).symm w, ?_⟩
      apply (toPolyX κ).injective
      simpa [map_mul] using hw
    rcases hFκ_prime gBar ((toPolyX κ).symm q) hmul with h1 | h2
    · exact (hgBar_not_dvd h1).elim
    · obtain ⟨w, hw⟩ := h2
      refine ⟨toPolyX κ w, ?_⟩
      have := congr_arg (toPolyX κ) hw
      simpa [map_mul] using this
  have hmuBar_ne : res muV ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hNYκ_eq
    exact hNYκ_ne hNYκ_eq
  exact ⟨gBar, res lamV, res muV, n, m, hlamBar_ne, hmuBar_ne, hn1, hm1, hNXκ_eq, hNYκ_eq⟩

end Reduction

section Obstructions

lemma sum_three_distinct_deg_ne_zero {κ : Type*} [Field κ]
    {p0 p1 p2 : Polynomial κ}
    (h01 : p0 ≠ 0 → p1 ≠ 0 → p0.natDegree ≠ p1.natDegree)
    (h02 : p0 ≠ 0 → p2 ≠ 0 → p0.natDegree ≠ p2.natDegree)
    (h12 : p1 ≠ 0 → p2 ≠ 0 → p1.natDegree ≠ p2.natDegree)
    (hsum : p0 + p1 + p2 = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 := by
  by_contra hnot
  have h012 : p0 ≠ 0 ∨ p1 ≠ 0 ∨ p2 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot hall
  have hcases : (p0 ≠ 0 ∧ (p1 = 0 ∨ p1.natDegree < p0.natDegree) ∧ (p2 = 0 ∨ p2.natDegree < p0.natDegree)) ∨
      (p1 ≠ 0 ∧ (p0 = 0 ∨ p0.natDegree < p1.natDegree) ∧ (p2 = 0 ∨ p2.natDegree < p1.natDegree)) ∨
      (p2 ≠ 0 ∧ (p0 = 0 ∨ p0.natDegree < p2.natDegree) ∧ (p1 = 0 ∨ p1.natDegree < p2.natDegree)) := by
    by_cases hp0 : p0 = 0
    · by_cases hp1 : p1 = 0
      · have hp2 : p2 ≠ 0 := by rcases h012 with h | h | h <;> tauto
        right; right; exact ⟨hp2, Or.inl hp0, Or.inl hp1⟩
      · by_cases hp2 : p2 = 0
        · right; left; exact ⟨hp1, Or.inl hp0, Or.inl hp2⟩
        · have hne := h12 hp1 hp2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right; right; exact ⟨hp2, Or.inl hp0, Or.inr hlt⟩
          · right; left; exact ⟨hp1, Or.inl hp0, Or.inr hgt⟩
    · by_cases hp1 : p1 = 0
      · by_cases hp2 : p2 = 0
        · left; exact ⟨hp0, Or.inl hp1, Or.inl hp2⟩
        · have hne := h02 hp0 hp2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right; right; exact ⟨hp2, Or.inr hlt, Or.inl hp1⟩
          · left; exact ⟨hp0, Or.inl hp1, Or.inr hgt⟩
      · by_cases hp2 : p2 = 0
        · have hne := h01 hp0 hp1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right; left; exact ⟨hp1, Or.inr hlt, Or.inl hp2⟩
          · left; exact ⟨hp0, Or.inr hgt, Or.inl hp2⟩
        · have hne01 := h01 hp0 hp1
          have hne02 := h02 hp0 hp2
          have hne12 := h12 hp1 hp2
          rcases lt_or_gt_of_ne hne01 with hlt01 | hgt01
          · rcases lt_or_gt_of_ne hne12 with hlt12 | hgt12
            · right; right; exact ⟨hp2, Or.inr (lt_trans hlt01 hlt12), Or.inr hlt12⟩
            · right; left; exact ⟨hp1, Or.inr hlt01, Or.inr hgt12⟩
          · rcases lt_or_gt_of_ne hne02 with hlt02 | hgt02
            · right; right; exact ⟨hp2, Or.inr hlt02, Or.inr (lt_trans hgt01 hlt02)⟩
            · left; exact ⟨hp0, Or.inr hgt01, Or.inr hgt02⟩
  rcases hcases with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
  · have hc := congr_arg (fun q => q.coeff p0.natDegree) hsum
    have h1 : p1.coeff p0.natDegree = 0 := by
      rcases hB with rfl | hlt
      · simp
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have h2 : p2.coeff p0.natDegree = 0 := by
      rcases hC with rfl | hlt
      · simp
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    simp only [Polynomial.coeff_add, h1, h2, add_zero, Polynomial.coeff_zero] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hA hc
  · have hc := congr_arg (fun q => q.coeff p1.natDegree) hsum
    have h0 : p0.coeff p1.natDegree = 0 := by
      rcases hB with rfl | hlt
      · simp
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have h2 : p2.coeff p1.natDegree = 0 := by
      rcases hC with rfl | hlt
      · simp
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    simp only [Polynomial.coeff_add, h0, h2, zero_add, add_zero, Polynomial.coeff_zero] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hA hc
  · have hc := congr_arg (fun q => q.coeff p2.natDegree) hsum
    have h0 : p0.coeff p2.natDegree = 0 := by
      rcases hB with rfl | hlt
      · simp
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    have h1 : p1.coeff p2.natDegree = 0 := by
      rcases hC with rfl | hlt
      · simp
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    simp only [Polynomial.coeff_add, h0, h1, zero_add, Polynomial.coeff_zero] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hA hc

lemma param_ker_eq_dvd {κ : Type*} [Field κ] (F : PlanePoly κ)
    (hFY_monic : (toPolyY κ F).Monic) (hFY_deg : (toPolyY κ F).natDegree = 3)
    (px py : Polynomial κ) (hpx_deg : px.natDegree = 3) (hpy_deg : py.natDegree = 4)
    (hF_zero : MvPolynomial.aeval ![px, py] F = 0) (g : PlanePoly κ) :
    MvPolynomial.aeval ![px, py] g = 0 ↔ F ∣ g := by
  have hpx_ne : px ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hpx_deg; omega
  have hpy_ne : py ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hpy_deg; omega
  constructor
  · intro hgz
    let rY : Polynomial (Polynomial κ) := (toPolyY κ g) %ₘ (toPolyY κ F)
    have hrY_deg : rY.degree < (3 : WithBot ℕ) := by
      have := Polynomial.degree_modByMonic_lt (toPolyY κ g) hFY_monic
      rwa [Polynomial.degree_eq_natDegree hFY_monic.ne_zero, hFY_deg] at this
    let a := rY.coeff 0
    let b := rY.coeff 1
    let c := rY.coeff 2
    have hrY_eq : rY = Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2 := by
      ext k
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      match k with
      | 0 => simp [a]
      | 1 => simp [b]
      | 2 => simp [c]
      | k + 3 =>
        have h0 : rY.coeff (k + 3) = 0 :=
          (Polynomial.degree_lt_iff_coeff_zero rY 3).mp hrY_deg (k + 3) (by omega)
        simp [h0]
    have hdiv := Polynomial.modByMonic_add_div (toPolyY κ g) (toPolyY κ F)
    have haeval_toPolyY : ∀ p : PlanePoly κ,
        MvPolynomial.aeval ![px, py] p =
          Polynomial.eval₂ (Polynomial.compRingHom px) py (toPolyY κ p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C u => simp [Polynomial.compRingHom]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        fin_cases i <;> simp [hp, Polynomial.compRingHom]
    have hr_zero : a.comp px + b.comp px * py + c.comp px * py ^ 2 = 0 := by
      have h1 : Polynomial.eval₂ (Polynomial.compRingHom px) py (toPolyY κ g) = 0 := by
        rw [← haeval_toPolyY]; exact hgz
      have h2 : Polynomial.eval₂ (Polynomial.compRingHom px) py (toPolyY κ F) = 0 := by
        rw [← haeval_toPolyY]; exact hF_zero
      rw [← hdiv, Polynomial.eval₂_add, Polynomial.eval₂_mul, h2, zero_mul, add_zero] at h1
      change Polynomial.eval₂ (Polynomial.compRingHom px) py rY = 0 at h1
      rw [hrY_eq] at h1
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
        Polynomial.eval₂_pow] at h1
      change a.comp px + b.comp px * py + c.comp px * py ^ 2 = 0 at h1
      exact h1
    have hpx_not_C : px ≠ Polynomial.C (px.coeff 0) := by
      intro hC
      have := congr_arg Polynomial.natDegree hC
      rw [hpx_deg, Polynomial.natDegree_C] at this
      omega
    have hcomp_eq0 : ∀ h : Polynomial κ, h.comp px = 0 → h = 0 := by
      intro h hc
      rcases Polynomial.comp_eq_zero_iff.mp hc with rfl | ⟨_, hd0⟩
      · rfl
      · exact (hpx_not_C hd0).elim
    have hdeg0 : ∀ h : Polynomial κ, h ≠ 0 → (h.comp px).natDegree = h.natDegree * 3 := by
      intro h _; rw [Polynomial.natDegree_comp, hpx_deg]
    have hdeg1 : ∀ h : Polynomial κ, h ≠ 0 → (h.comp px * py).natDegree = h.natDegree * 3 + 4 := by
      intro h hh
      have hcomp_ne : h.comp px ≠ 0 := fun hc => hh (hcomp_eq0 h hc)
      rw [Polynomial.natDegree_mul hcomp_ne hpy_ne, hdeg0 h hh, hpy_deg]
    have hdeg2 : ∀ h : Polynomial κ, h ≠ 0 → (h.comp px * py ^ 2).natDegree = h.natDegree * 3 + 8 := by
      intro h hh
      have hcomp_ne : h.comp px ≠ 0 := fun hc => hh (hcomp_eq0 h hc)
      rw [Polynomial.natDegree_mul hcomp_ne (pow_ne_zero 2 hpy_ne), hdeg0 h hh,
        Polynomial.natDegree_pow, hpy_deg]
    have hcomp_nz : ∀ h : Polynomial κ, h.comp px ≠ 0 → h ≠ 0 := by
      intro h hc rfl; simp at hc
    have habc := sum_three_distinct_deg_ne_zero (p0 := a.comp px) (p1 := b.comp px * py)
      (p2 := c.comp px * py ^ 2)
      (fun h0 h1 => by
        have ha : a ≠ 0 := hcomp_nz a h0
        have hb : b ≠ 0 := hcomp_nz b (left_ne_zero_of_mul h1)
        rw [hdeg0 a ha, hdeg1 b hb]; omega)
      (fun h0 h2 => by
        have ha : a ≠ 0 := hcomp_nz a h0
        have hc : c ≠ 0 := hcomp_nz c (left_ne_zero_of_mul h2)
        rw [hdeg0 a ha, hdeg2 c hc]; omega)
      (fun h1 h2 => by
        have hb : b ≠ 0 := hcomp_nz b (left_ne_zero_of_mul h1)
        have hc : c ≠ 0 := hcomp_nz c (left_ne_zero_of_mul h2)
        rw [hdeg1 b hb, hdeg2 c hc]; omega)
      hr_zero
    have ha0 : a = 0 := hcomp_eq0 a habc.1
    have hb0 : b = 0 := hcomp_eq0 b ((mul_eq_zero.mp habc.2.1).resolve_right hpy_ne)
    have hc0 : c = 0 := hcomp_eq0 c ((mul_eq_zero.mp habc.2.2).resolve_right (pow_ne_zero 2 hpy_ne))
    have hrY0 : rY = 0 := by simp [hrY_eq, ha0, hb0, hc0]
    have hdvdY : toPolyY κ F ∣ toPolyY κ g := (Polynomial.modByMonic_eq_zero_iff_dvd hFY_monic).mp hrY0
    obtain ⟨q, hq⟩ := hdvdY
    refine ⟨(toPolyY κ).symm q, ?_⟩
    apply (toPolyY κ).injective
    simpa [map_mul] using hq
  · rintro ⟨q, rfl⟩
    rw [map_mul, hF_zero, zero_mul]

lemma param_prime {κ : Type*} [Field κ] (F : PlanePoly κ)
    (hFY_monic : (toPolyY κ F).Monic) (hFY_deg : (toPolyY κ F).natDegree = 3)
    (px py : Polynomial κ) (hpx_deg : px.natDegree = 3) (hpy_deg : py.natDegree = 4)
    (hF_zero : MvPolynomial.aeval ![px, py] F = 0)
    (a b : PlanePoly κ) (hab : F ∣ a * b) : F ∣ a ∨ F ∣ b := by
  have h0 : MvPolynomial.aeval ![px, py] (a * b) = 0 :=
    (param_ker_eq_dvd F hFY_monic hFY_deg px py hpx_deg hpy_deg hF_zero (a * b)).mpr hab
  rw [map_mul, mul_eq_zero] at h0
  exact h0.imp
    ((param_ker_eq_dvd F hFY_monic hFY_deg px py hpx_deg hpy_deg hF_zero a).mp)
    ((param_ker_eq_dvd F hFY_monic hFY_deg px py hpx_deg hpy_deg hF_zero b).mp)

lemma param_deriv_eval_eq_zero {κ : Type*} [Field κ] (px py : Polynomial κ) (w : κ)
    (hpx : (Polynomial.derivative px).eval w = 0) (hpy : (Polynomial.derivative py).eval w = 0)
    (g : PlanePoly κ) :
    (Polynomial.derivative (MvPolynomial.aeval ![px, py] g)).eval w = 0 := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp [Polynomial.derivative_C]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hp, zero_mul, zero_add]
    fin_cases i
    · simp [hpx]
    · simp [hpy]

lemma param_natDegree_pos {κ : Type*} [Field κ] (F : PlanePoly κ)
    (hFY_monic : (toPolyY κ F).Monic) (hFY_deg : (toPolyY κ F).natDegree = 3)
    (px py : Polynomial κ) (hpx_deg : px.natDegree = 3) (hpy_deg : py.natDegree = 4)
    (hF_zero : MvPolynomial.aeval ![px, py] F = 0)
    (g : PlanePoly κ) (lam x0 : κ) (n : ℕ) (hlam : lam ≠ 0) (hn : 1 ≤ n)
    (hnorm : normPoly (toPolyY κ F) (toPolyY κ g) 3 =
      Polynomial.C lam * (Polynomial.X - Polynomial.C x0) ^ n) :
    1 ≤ (MvPolynomial.aeval ![px, py] g).natDegree := by
  let h := MvPolynomial.aeval ![px, py] g
  by_contra hlt
  have hd0 : h.natDegree = 0 := by
    change ¬ 1 ≤ h.natDegree at hlt
    omega
  let α : κ := h.coeff 0
  have hh_eq : h = Polynomial.C α := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hdvd : F ∣ g - MvPolynomial.C α := by
    rw [← param_ker_eq_dvd F hFY_monic hFY_deg px py hpx_deg hpy_deg hF_zero]
    simp [h, hh_eq]
  have hdvdY : toPolyY κ F ∣ toPolyY κ g - Polynomial.C (Polynomial.C α) := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨toPolyY κ q, ?_⟩
    have := congr_arg (toPolyY κ) hq
    simpa [map_sub, map_mul] using this
  have hnorm_C : normPoly (toPolyY κ F) (toPolyY κ g) 3 = Polynomial.C (α ^ 3) := by
    rw [normPoly_eq_of_dvd_sub hFY_monic hdvdY 3, normPoly_C hFY_monic hFY_deg, ← map_pow]
  rw [hnorm_C] at hnorm
  have hdeg_lhs : (Polynomial.C (α ^ 3) : Polynomial κ).natDegree = 0 := Polynomial.natDegree_C _
  have hdeg_rhs : (Polynomial.C lam * (Polynomial.X - Polynomial.C x0) ^ n).natDegree = n := by
    have hmon : ((Polynomial.X - Polynomial.C x0) ^ n).Monic := (Polynomial.monic_X_sub_C x0).pow n
    rw [Polynomial.natDegree_C_mul hlam, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have := congr_arg Polynomial.natDegree hnorm
  rw [hdeg_lhs, hdeg_rhs] at this
  omega

lemma cusp_obstruction {κ : Type*} [Field κ] [IsAlgClosed κ] [CharZero κ]
    (g : PlanePoly κ) (y0 lam mu : κ) (n m : ℕ)
    (hy0 : y0 ^ 3 + 1 = 0) (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 1 ≤ n)
    (hNX : normPoly (toPolyY κ (curveCusp (R := κ))) (toPolyY κ g) 3 =
      Polynomial.C lam * (Polynomial.X - Polynomial.C 1) ^ n)
    (hNY : normPoly (toPolyX κ (curveCusp (R := κ))) (toPolyX κ g) 4 =
      Polynomial.C mu * (Polynomial.X - Polynomial.C y0) ^ m) : False := by
  let px : Polynomial κ := Polynomial.X ^ 3
  let py : Polynomial κ := -(Polynomial.X ^ 4)
  have hpx_deg : px.natDegree = 3 := by simp [px]
  have hpy_deg : py.natDegree = 4 := by simp [py]
  have hF_zero : MvPolynomial.aeval ![px, py] (curveCusp (R := κ)) = 0 := by
    simp [curveCusp, px, py]; ring
  have hFY_eq : toPolyY κ (curveCusp (R := κ)) =
      Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 4) := by
    simp [curveCusp]
  have hFY_monic : (toPolyY κ (curveCusp (R := κ))).Monic := hFY_eq ▸ monic_cubic _ _ _
  have hFY_deg : (toPolyY κ (curveCusp (R := κ))).natDegree = 3 := hFY_eq ▸ natDegree_cubic _ _ _
  have hFX_eq : toPolyX κ (curveCusp (R := κ)) =
      Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 3) := by
    simp [curveCusp, add_comm]
  have hFX_monic : (toPolyX κ (curveCusp (R := κ))).Monic := hFX_eq ▸ monic_quartic_even _ _
  have hFX_deg : (toPolyX κ (curveCusp (R := κ))).natDegree = 4 := hFX_eq ▸ natDegree_quartic_even _ _
  let h : Polynomial κ := MvPolynomial.aeval ![px, py] g
  have hh_deg : 1 ≤ h.natDegree :=
    param_natDegree_pos _ hFY_monic hFY_deg px py hpx_deg hpy_deg hF_zero g lam 1 n hlam hn hNX
  have hh_ne : h ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hh_deg; omega
  have hroot_uniq : ∀ s : κ, h.eval s = 0 → s = -y0 := by
    intro s hs
    have haeval_g : MvPolynomial.aeval ![s ^ 3, -(s ^ 4)] g = 0 := by
      have hcomp : MvPolynomial.aeval ![s ^ 3, -(s ^ 4)] g = (MvPolynomial.aeval ![px, py] g).eval s := by
        have h1 : MvPolynomial.aeval ![s ^ 3, -(s ^ 4)] =
            (Polynomial.aeval s).comp (MvPolynomial.aeval ![px, py]) := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [px, py]
        rw [h1, AlgHom.comp_apply]
        rfl
      rw [hcomp]; exact hs
    have haeval_F : MvPolynomial.aeval ![s ^ 3, -(s ^ 4)] (curveCusp (R := κ)) = 0 := by
      simp [curveCusp]; ring
    have hs3 : s ^ 3 = 1 := by
      have h0 : (normPoly (toPolyY κ (curveCusp (R := κ))) (toPolyY κ g) 3).eval (s ^ 3) = 0 := by
        change (Polynomial.evalRingHom (s ^ 3)) _ = 0
        rw [map_normPoly (Polynomial.evalRingHom (s ^ 3)) hFY_monic]
        refine normPoly_eq_zero_of_common_root (hFY_monic.map _)
          ((hFY_monic.natDegree_map _).trans hFY_deg) (by decide) (y := -(s ^ 4)) ?_ ?_
        · rw [eval_toPolyY]; exact haeval_F
        · rw [eval_toPolyY]; exact haeval_g
      rw [hNX, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at h0
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hlam))
    have hs4 : -(s ^ 4) = y0 := by
      have h0 : (normPoly (toPolyX κ (curveCusp (R := κ))) (toPolyX κ g) 4).eval (-(s ^ 4)) = 0 := by
        change (Polynomial.evalRingHom (-(s ^ 4))) _ = 0
        rw [map_normPoly (Polynomial.evalRingHom (-(s ^ 4))) hFX_monic]
        refine normPoly_eq_zero_of_common_root (hFX_monic.map _)
          ((hFX_monic.natDegree_map _).trans hFX_deg) (by decide) (y := s ^ 3) ?_ ?_
        · rw [eval_toPolyX]; exact haeval_F
        · rw [eval_toPolyX]; exact haeval_g
      rw [hNY, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at h0
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hmu))
    calc s = s * 1 := (mul_one s).symm
      _ = s * s ^ 3 := by rw [hs3]
      _ = s ^ 4 := by ring
      _ = -y0 := by linear_combination -hs4
  have hsplits := IsAlgClosed.splits h
  have hprod := hsplits.eq_prod_roots
  have hrep : h.roots = Multiset.replicate h.roots.card (-y0) :=
    Multiset.eq_replicate_card.mpr fun a ha => hroot_uniq a ((Polynomial.mem_roots hh_ne).mp ha)
  have hcard : h.roots.card = h.natDegree := hsplits.natDegree_eq_card_roots.symm
  let α : κ := h.leadingCoeff
  let k : ℕ := h.natDegree
  have hα : α ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  have hh_eq : h = Polynomial.C α * (Polynomial.X + Polynomial.C y0) ^ k := by
    rw [hprod, hrep, Multiset.map_replicate, Multiset.prod_replicate, hcard]
    simp [α, k, sub_neg_eq_add]
  have hderiv0 : (Polynomial.derivative h).eval 0 = 0 := by
    refine param_deriv_eval_eq_zero px py 0 ?_ ?_ g
    · simp [px, Polynomial.derivative_pow]
    · simp [py, Polynomial.derivative_neg, Polynomial.derivative_pow]
  have hderiv_calc : (Polynomial.derivative h).eval 0 = α * (k : κ) * y0 ^ (k - 1) := by
    rw [hh_eq, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
      Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]
    simp [mul_assoc]
  rw [hderiv_calc] at hderiv0
  have hy0_ne : y0 ≠ 0 := by
    intro h0; rw [h0] at hy0; norm_num at hy0
  have hk_ne : (k : κ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hα hk_ne) (pow_ne_zero (k - 1) hy0_ne) hderiv0

lemma natDegree_px {κ : Type*} [Field κ] :
    (Polynomial.X ^ 3 - 3 * Polynomial.X : Polynomial κ).natDegree = 3 := by
  have hlt : (3 * Polynomial.X : Polynomial κ).degree < (Polynomial.X ^ 3 : Polynomial κ).degree := by
    rw [Polynomial.degree_X_pow]
    have : (3 * Polynomial.X : Polynomial κ) = Polynomial.C 3 * Polynomial.X ^ 1 := by
      rw [pow_one, map_ofNat]
    rw [this]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 1 3) (by decide)
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

lemma natDegree_py {κ : Type*} [Field κ] :
    (2 * Polynomial.X ^ 2 - Polynomial.X ^ 4 : Polynomial κ).natDegree = 4 := by
  have hlt : (2 * Polynomial.X ^ 2 : Polynomial κ).degree < (Polynomial.X ^ 4 : Polynomial κ).degree := by
    rw [Polynomial.degree_X_pow]
    have : (2 * Polynomial.X ^ 2 : Polynomial κ) = Polynomial.C 2 * Polynomial.X ^ 2 := by
      rw [map_ofNat]
    rw [this]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 2) (by decide)
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [Polynomial.degree_sub_eq_right_of_degree_lt hlt, Polynomial.degree_X_pow]

lemma bicuspidal_obstruction {κ : Type*} [Field κ] [IsAlgClosed κ] [CharZero κ]
    (g : PlanePoly κ) (x0 y0 lam mu : κ) (n m : ℕ)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hn : 1 ≤ n)
    (hNX : normPoly (toPolyY κ (curveF0 (R := κ))) (toPolyY κ g) 3 =
      Polynomial.C lam * (Polynomial.X - Polynomial.C x0) ^ n)
    (hNY : normPoly (toPolyX κ (curveF0 (R := κ))) (toPolyX κ g) 4 =
      Polynomial.C mu * (Polynomial.X - Polynomial.C y0) ^ m) : False := by
  let px : Polynomial κ := Polynomial.X ^ 3 - 3 * Polynomial.X
  let py : Polynomial κ := 2 * Polynomial.X ^ 2 - Polynomial.X ^ 4
  have hpx_deg : px.natDegree = 3 := natDegree_px
  have hpy_deg : py.natDegree = 4 := natDegree_py
  have hF_zero : MvPolynomial.aeval ![px, py] (curveF0 (R := κ)) = 0 := by
    simp [curveF0, px, py]; ring
  have hF0_eq : curveF0 (R := κ) = curveF (0 : κ) := by simp [curveF]
  have hFY_monic : (toPolyY κ (curveF0 (R := κ))).Monic := hF0_eq ▸ monic_toPolyY_curveF 0
  have hFY_deg : (toPolyY κ (curveF0 (R := κ))).natDegree = 3 := hF0_eq ▸ natDegree_toPolyY_curveF 0
  have hFX_monic : (toPolyX κ (curveF0 (R := κ))).Monic := hF0_eq ▸ monic_toPolyX_curveF 0
  have hFX_deg : (toPolyX κ (curveF0 (R := κ))).natDegree = 4 := hF0_eq ▸ natDegree_toPolyX_curveF 0
  let h : Polynomial κ := MvPolynomial.aeval ![px, py] g
  have hh_deg : 1 ≤ h.natDegree :=
    param_natDegree_pos _ hFY_monic hFY_deg px py hpx_deg hpy_deg hF_zero g lam x0 n hlam hn hNX
  have hh_ne : h ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hh_deg; omega
  have hroot_phi : ∀ s : κ, h.eval s = 0 → s ^ 3 - 3 * s = x0 ∧ 2 * s ^ 2 - s ^ 4 = y0 := by
    intro s hs
    have haeval_g : MvPolynomial.aeval ![s ^ 3 - 3 * s, 2 * s ^ 2 - s ^ 4] g = 0 := by
      have hcomp : MvPolynomial.aeval ![s ^ 3 - 3 * s, 2 * s ^ 2 - s ^ 4] g =
          (MvPolynomial.aeval ![px, py] g).eval s := by
        have h1 : MvPolynomial.aeval ![s ^ 3 - 3 * s, 2 * s ^ 2 - s ^ 4] =
            (Polynomial.aeval s).comp (MvPolynomial.aeval ![px, py]) := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [px, py]
        rw [h1, AlgHom.comp_apply]
        rfl
      rw [hcomp]; exact hs
    have haeval_F : MvPolynomial.aeval ![s ^ 3 - 3 * s, 2 * s ^ 2 - s ^ 4] (curveF0 (R := κ)) = 0 := by
      simp [curveF0]; ring
    constructor
    · have h0 : (normPoly (toPolyY κ (curveF0 (R := κ))) (toPolyY κ g) 3).eval (s ^ 3 - 3 * s) = 0 := by
        change (Polynomial.evalRingHom (s ^ 3 - 3 * s)) _ = 0
        rw [map_normPoly (Polynomial.evalRingHom (s ^ 3 - 3 * s)) hFY_monic]
        refine normPoly_eq_zero_of_common_root (hFY_monic.map _)
          ((hFY_monic.natDegree_map _).trans hFY_deg) (by decide) (y := 2 * s ^ 2 - s ^ 4) ?_ ?_
        · rw [eval_toPolyY]; exact haeval_F
        · rw [eval_toPolyY]; exact haeval_g
      rw [hNX, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at h0
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hlam))
    · have h0 : (normPoly (toPolyX κ (curveF0 (R := κ))) (toPolyX κ g) 4).eval (2 * s ^ 2 - s ^ 4) = 0 := by
        change (Polynomial.evalRingHom (2 * s ^ 2 - s ^ 4)) _ = 0
        rw [map_normPoly (Polynomial.evalRingHom (2 * s ^ 2 - s ^ 4)) hFX_monic]
        refine normPoly_eq_zero_of_common_root (hFX_monic.map _)
          ((hFX_monic.natDegree_map _).trans hFX_deg) (by decide) (y := s ^ 3 - 3 * s) ?_ ?_
        · rw [eval_toPolyX]; exact haeval_F
        · rw [eval_toPolyX]; exact haeval_g
      rw [hNY, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at h0
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hmu))
  have hpair : ∀ u v : κ, h.eval u = 0 → h.eval v = 0 → u ≠ v → u ^ 2 = 3 ∧ v = -u := by
    intro u v hu hv huv
    obtain ⟨hux, huy⟩ := hroot_phi u hu
    obtain ⟨hvx, hvy⟩ := hroot_phi v hv
    have hx_diff : (u - v) * (u ^ 2 + u * v + v ^ 2 - 3) = 0 := by
      linear_combination hux - hvx
    have hy_diff : (u - v) * (u + v) * (2 - u ^ 2 - v ^ 2) = 0 := by
      linear_combination huy - hvy
    have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
    have h1 : u ^ 2 + u * v + v ^ 2 = 3 := sub_eq_zero.mp ((mul_eq_zero.mp hx_diff).resolve_left hsub_ne)
    have h2 : (u + v) * (2 - u ^ 2 - v ^ 2) = 0 := by
      have : (u - v) * ((u + v) * (2 - u ^ 2 - v ^ 2)) = 0 := by linear_combination hy_diff
      exact (mul_eq_zero.mp this).resolve_left hsub_ne
    rcases mul_eq_zero.mp h2 with hsum0 | hsq2
    · have hv_eq : v = -u := by linear_combination hsum0
      rw [hv_eq] at h1
      exact ⟨by linear_combination h1, hv_eq⟩
    · exfalso
      have hsq' : (u - v) ^ 2 = 3 * (u ^ 2 + v ^ 2 - 2) - 2 * (u ^ 2 + u * v + v ^ 2 - 3) := by ring
      have hsq0 : (u - v) ^ 2 = 0 := by
        rw [hsq']
        have hsq2' : u ^ 2 + v ^ 2 - 2 = 0 := by linear_combination -hsq2
        have h1' : u ^ 2 + u * v + v ^ 2 - 3 = 0 := by linear_combination h1
        rw [hsq2', h1']; ring
      exact hsub_ne (eq_zero_of_pow_eq_zero hsq0)
  have hderiv1 : (Polynomial.derivative h).eval 1 = 0 := by
    refine param_deriv_eval_eq_zero px py 1 ?_ ?_ g
    · simp [px, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_mul]
    · simp [py, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_mul]; norm_num
  have hderivm1 : (Polynomial.derivative h).eval (-1) = 0 := by
    refine param_deriv_eval_eq_zero px py (-1) ?_ ?_ g
    · simp [px, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_mul]
    · simp [py, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_mul]; norm_num
  have hsplits := IsAlgClosed.splits h
  have hprod := hsplits.eq_prod_roots
  have hcard : h.roots.card = h.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hroots_ne : h.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨r0, hr0_mem⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  let α : κ := h.leadingCoeff
  have hα : α ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  by_cases hall : ∀ s ∈ h.roots, s = r0
  · have hrep : h.roots = Multiset.replicate h.roots.card r0 := Multiset.eq_replicate_card.mpr hall
    let k : ℕ := h.natDegree
    have hh_eq : h = Polynomial.C α * (Polynomial.X - Polynomial.C r0) ^ k := by
      rw [hprod, hrep, Multiset.map_replicate, Multiset.prod_replicate, hcard]
    have hd_eval : ∀ w : κ, (Polynomial.derivative h).eval w = α * (k : κ) * (w - r0) ^ (k - 1) := by
      intro w
      rw [hh_eq, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      simp [mul_assoc]
    have h1 := hd_eval 1; rw [hderiv1] at h1
    have hm1 := hd_eval (-1); rw [hderivm1] at hm1
    have hk_ne : (k : κ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp1 : (1 - r0) ^ (k - 1) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hα hk_ne)
    have hpm1 : (-1 - r0) ^ (k - 1) = 0 := (mul_eq_zero.mp hm1.symm).resolve_left (mul_ne_zero hα hk_ne)
    by_cases hk1 : k = 1
    · rw [hk1, Nat.sub_self, pow_zero] at hp1
      exact one_ne_zero hp1
    · have hr1 : 1 - r0 = 0 := eq_zero_of_pow_eq_zero hp1
      have hrm1 : -1 - r0 = 0 := eq_zero_of_pow_eq_zero hpm1
      have h20 : (2 : κ) = 0 := by linear_combination hr1 - hrm1
      norm_num at h20
  · push Not at hall
    obtain ⟨r1, hr1_mem, hr1_ne⟩ := hall
    obtain ⟨hr0_sq, hr1_eq⟩ := hpair r0 r1 ((Polynomial.mem_roots hh_ne).mp hr0_mem)
      ((Polynomial.mem_roots hh_ne).mp hr1_mem) (Ne.symm hr1_ne)
    have hroots_two : ∀ s ∈ h.roots, s = r0 ∨ s = -r0 := by
      intro s hs
      by_cases hsr : s = r0
      · exact Or.inl hsr
      · exact Or.inr (hpair r0 s ((Polynomial.mem_roots hh_ne).mp hr0_mem)
          ((Polynomial.mem_roots hh_ne).mp hs) (Ne.symm hsr)).2
    classical
    let a : ℕ := h.roots.count r0
    let b : ℕ := h.roots.count (-r0)
    have hr0_ne_neg : r0 ≠ -r0 := by
      intro h0
      have : (2 : κ) * r0 = 0 := by linear_combination h0
      have hr0_0 : r0 = 0 := (mul_eq_zero.mp this).resolve_left (by norm_num)
      rw [hr0_0] at hr0_sq; norm_num at hr0_sq
    have hroots_eq : h.roots = Multiset.replicate a r0 + Multiset.replicate b (-r0) := by
      ext s
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases h1 : s = r0
      · subst h1; simp [a, hr0_ne_neg.symm]
      · by_cases h2 : s = -r0
        · subst h2; simp [b, hr0_ne_neg]
        · simp only [Ne.symm h1, Ne.symm h2, ↓reduceIte, add_zero]
          refine Multiset.count_eq_zero.mpr fun hs => ?_
          rcases hroots_two s hs with rfl | rfl
          · exact h1 rfl
          · exact h2 rfl
    have hab_sum : a + b = h.natDegree := by
      rw [← hcard, hroots_eq, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]
    have hh_eq : h = Polynomial.C α * (Polynomial.X - Polynomial.C r0) ^ a *
        (Polynomial.X + Polynomial.C r0) ^ b := by
      rw [hprod, hroots_eq, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.map_replicate,
        Multiset.prod_replicate, Multiset.prod_replicate]
      simp [α, sub_neg_eq_add, mul_assoc]
    have hdiff_id : (Polynomial.X ^ 2 - Polynomial.C 3) * Polynomial.derivative h =
        (Polynomial.C ((a : κ) + (b : κ)) * Polynomial.X +
          Polynomial.C (((a : κ) - (b : κ)) * r0)) * h := by
      have hfac : Polynomial.X ^ 2 - Polynomial.C (3 : κ) =
          (Polynomial.X - Polynomial.C r0) * (Polynomial.X + Polynomial.C r0) := by
        rw [← hr0_sq, map_pow]; ring
      rw [hfac, hh_eq]
      rw [Polynomial.derivative_mul, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, add_zero, mul_one, mul_one]
      have hpa : (Polynomial.X - Polynomial.C r0) * ((a : Polynomial κ) * (Polynomial.X - Polynomial.C r0) ^ (a - 1)) =
          (a : Polynomial κ) * (Polynomial.X - Polynomial.C r0) ^ a := by
        cases a with
        | zero => simp
        | succ a' => simp [pow_succ]; ring
      have hpb : (Polynomial.X + Polynomial.C r0) * ((b : Polynomial κ) * (Polynomial.X + Polynomial.C r0) ^ (b - 1)) =
          (b : Polynomial κ) * (Polynomial.X + Polynomial.C r0) ^ b := by
        cases b with
        | zero => simp
        | succ b' => simp [pow_succ]; ring
      simp only [map_add, map_sub, map_mul, map_natCast]
      calc (Polynomial.X - Polynomial.C r0) * (Polynomial.X + Polynomial.C r0) *
            (Polynomial.C α * ((a : Polynomial κ) * (Polynomial.X - Polynomial.C r0) ^ (a - 1)) *
              (Polynomial.X + Polynomial.C r0) ^ b +
            Polynomial.C α * (Polynomial.X - Polynomial.C r0) ^ a *
              ((b : Polynomial κ) * (Polynomial.X + Polynomial.C r0) ^ (b - 1)))
          = Polynomial.C α * ((Polynomial.X - Polynomial.C r0) *
              ((a : Polynomial κ) * (Polynomial.X - Polynomial.C r0) ^ (a - 1))) *
              (Polynomial.X + Polynomial.C r0) * (Polynomial.X + Polynomial.C r0) ^ b +
            Polynomial.C α * (Polynomial.X - Polynomial.C r0) ^ a * (Polynomial.X - Polynomial.C r0) *
              ((Polynomial.X + Polynomial.C r0) *
                ((b : Polynomial κ) * (Polynomial.X + Polynomial.C r0) ^ (b - 1))) := by ring
        _ = Polynomial.C α * ((a : Polynomial κ) * (Polynomial.X - Polynomial.C r0) ^ a) *
              (Polynomial.X + Polynomial.C r0) * (Polynomial.X + Polynomial.C r0) ^ b +
            Polynomial.C α * (Polynomial.X - Polynomial.C r0) ^ a * (Polynomial.X - Polynomial.C r0) *
              ((b : Polynomial κ) * (Polynomial.X + Polynomial.C r0) ^ b) := by rw [hpa, hpb]
        _ = (((a : Polynomial κ) + (b : Polynomial κ)) * Polynomial.X +
              ((a : Polynomial κ) - (b : Polynomial κ)) * Polynomial.C r0) *
            (Polynomial.C α * (Polynomial.X - Polynomial.C r0) ^ a * (Polynomial.X + Polynomial.C r0) ^ b) := by ring
    have hh_ne_pm : ∀ w : κ, w = 1 ∨ w = -1 → h.eval w ≠ 0 := by
      intro w hw
      rw [hh_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have hw1 : w - r0 ≠ 0 := by
        intro h0
        have hrw : r0 = w := by linear_combination -h0
        rw [hrw] at hr0_sq
        rcases hw with rfl | rfl <;> norm_num at hr0_sq
      have hw2 : w + r0 ≠ 0 := by
        intro h0
        have hrw : r0 = -w := by linear_combination h0
        rw [hrw] at hr0_sq
        rcases hw with rfl | rfl <;> norm_num at hr0_sq
      exact mul_ne_zero (mul_ne_zero hα (pow_ne_zero a hw1)) (pow_ne_zero b hw2)
    have hev1 := congr_arg (Polynomial.eval 1) hdiff_id
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hderiv1, mul_zero] at hev1
    have heq1 : ((a : κ) + (b : κ)) * 1 + ((a : κ) - (b : κ)) * r0 = 0 :=
      (mul_eq_zero.mp hev1.symm).resolve_right (hh_ne_pm 1 (Or.inl rfl))
    have hevm1 := congr_arg (Polynomial.eval (-1)) hdiff_id
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hderivm1, mul_zero] at hevm1
    have heqm1 : ((a : κ) + (b : κ)) * (-1) + ((a : κ) - (b : κ)) * r0 = 0 :=
      (mul_eq_zero.mp hevm1.symm).resolve_right (hh_ne_pm (-1) (Or.inr rfl))
    have h2ab : (2 : κ) * ((a : κ) + (b : κ)) = 0 := by linear_combination heq1 - heqm1
    have hab0 : ((a + b : ℕ) : κ) = 0 := by
      rw [Nat.cast_add]
      exact (mul_eq_zero.mp h2ab).resolve_left (by norm_num)
    have hab_nat0 : a + b = 0 := Nat.cast_eq_zero.mp hab0
    omega

end Obstructions

section MainDisproof

universe u

noncomputable def scaleAlgEquiv {K : Type*} [Field K] (pi : K) (hpi : pi ≠ 0) :
    PlanePoly K ≃ₐ[K] PlanePoly K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.C (pi⁻¹ ^ 3) * MvPolynomial.X 0,
      MvPolynomial.C (pi⁻¹ ^ 4) * MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.C (pi ^ 3) * MvPolynomial.X 0,
      MvPolynomial.C (pi ^ 4) * MvPolynomial.X 1])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      match i with
      | 0 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hpi, one_pow, map_one, one_mul]
      | 1 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hpi, one_pow, map_one, one_mul])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      match i with
      | 0 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hpi, one_pow, map_one, one_mul]
      | 1 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hpi, one_pow, map_one, one_mul])

lemma scaleAlgEquiv_X0 {K : Type*} [Field K] (pi : K) (hpi : pi ≠ 0) :
    scaleAlgEquiv pi hpi (MvPolynomial.X 0) = MvPolynomial.C (pi⁻¹ ^ 3) * MvPolynomial.X 0 := by
  simp [scaleAlgEquiv]

lemma scaleAlgEquiv_X1 {K : Type*} [Field K] (pi : K) (hpi : pi ≠ 0) :
    scaleAlgEquiv pi hpi (MvPolynomial.X 1) = MvPolynomial.C (pi⁻¹ ^ 4) * MvPolynomial.X 1 := by
  simp [scaleAlgEquiv]

lemma scaleAlgEquiv_C {K : Type*} [Field K] (pi : K) (hpi : pi ≠ 0) (a : K) :
    scaleAlgEquiv pi hpi (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [scaleAlgEquiv]

lemma scaleAlgEquiv_symm_X0 {K : Type*} [Field K] (pi : K) (hpi : pi ≠ 0) :
    (scaleAlgEquiv pi hpi).symm (MvPolynomial.X 0) = MvPolynomial.C (pi ^ 3) * MvPolynomial.X 0 := by
  simp [scaleAlgEquiv]

lemma scaleAlgEquiv_symm_X1 {K : Type*} [Field K] (pi : K) (hpi : pi ≠ 0) :
    (scaleAlgEquiv pi hpi).symm (MvPolynomial.X 1) = MvPolynomial.C (pi ^ 4) * MvPolynomial.X 1 := by
  simp [scaleAlgEquiv]

lemma curveScaled_eq_mul_scale {K : Type*} [Field K] (pi t : K) (hpi : pi ≠ 0) :
    curveScaled pi t = MvPolynomial.C (pi ^ 12) * scaleAlgEquiv pi hpi (curveF t) := by
  have hpow : ∀ k : ℕ, k ≤ 12 → pi ^ 12 * (pi⁻¹) ^ k = pi ^ (12 - k) := by
    intro k hk
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hpi), ← pow_add, Nat.sub_add_cancel hk]
  have hC12 : pi ^ 12 * (pi⁻¹) ^ 12 = 1 := by simpa using hpow 12 le_rfl
  have hC10 : pi ^ 12 * (pi⁻¹) ^ 10 = pi ^ 2 := by simpa using hpow 10 (by decide)
  have hC8 : pi ^ 12 * (pi⁻¹) ^ 8 = pi ^ 4 := by simpa using hpow 8 (by decide)
  have hC6 : pi ^ 12 * (pi⁻¹) ^ 6 = pi ^ 6 := by simpa using hpow 6 (by decide)
  have hC4 : pi ^ 12 * (pi⁻¹) ^ 4 = pi ^ 8 := by simpa using hpow 4 (by decide)
  have hterm : MvPolynomial.C (pi ^ 12) * scaleAlgEquiv pi hpi (curveF t) =
      MvPolynomial.C (pi ^ 12 * pi⁻¹ ^ 12) * MvPolynomial.X 1 ^ 3 +
      MvPolynomial.C (pi ^ 12 * pi⁻¹ ^ 12) * MvPolynomial.X 0 ^ 4 -
      6 * MvPolynomial.C (pi ^ 12 * pi⁻¹ ^ 10) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      6 * MvPolynomial.C (pi ^ 12 * pi⁻¹ ^ 8) * MvPolynomial.X 1 ^ 2 -
      2 * MvPolynomial.C (pi ^ 12 * pi⁻¹ ^ 6) * MvPolynomial.X 0 ^ 2 +
      9 * MvPolynomial.C (pi ^ 12 * pi⁻¹ ^ 4) * MvPolynomial.X 1 +
      MvPolynomial.C (t * pi ^ 12) := by
    simp only [curveF, curveF0, map_add, map_sub, map_mul, map_pow, map_ofNat,
      scaleAlgEquiv_X0, scaleAlgEquiv_X1, scaleAlgEquiv_C]
    ring
  unfold curveScaled
  rw [hterm, hC12, hC10, hC8, hC6, hC4, map_one, one_mul, one_mul]

lemma case_not_mem_V {K : Type*} [Field K] [IsAlgClosed K] (V : ValuationSubring K)
    [IsAlgClosed (IsLocalRing.ResidueField V)] [CharZero (IsLocalRing.ResidueField V)]
    (t : K) (htV : t ∈ V) (g : PlanePoly K) (x0 y0 : K) (hxV : x0 ∉ V)
    (hrad : (Ideal.span {curveF t, g}).radical = MvPolynomial.vanishingIdeal K {![x0, y0]}) :
    False := by
  let κ := IsLocalRing.ResidueField V
  let res : V →+* κ := IsLocalRing.residue V
  have hx0_ne : x0 ≠ 0 := fun h => hxV (h ▸ V.zero_mem)
  have hpoly_deg : (Polynomial.X ^ 3 - Polynomial.C x0⁻¹ : Polynomial K).degree ≠ 0 := by
    have hmon : (Polynomial.X ^ 3 - Polynomial.C x0⁻¹ : Polynomial K).Monic :=
      Polynomial.monic_X_pow_sub_C x0⁻¹ (by decide)
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.natDegree_X_pow_sub_C]
    decide
  obtain ⟨pi, hpi_root⟩ := IsAlgClosed.exists_root _ hpoly_deg
  have hpi3 : pi ^ 3 = x0⁻¹ := by simpa [sub_eq_zero] using hpi_root
  have hpi_ne : pi ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hpi3; exact inv_ne_zero hx0_ne hpi3.symm
  have hpi_inv_notV : pi⁻¹ ∉ V := by
    intro hmem
    have : x0 = (pi⁻¹) ^ 3 := by rw [inv_pow, hpi3, inv_inv]
    exact hxV (this ▸ V.pow_mem hmem 3)
  have hpiV : pi ∈ V := (V.mem_or_inv_mem pi).resolve_right hpi_inv_notV
  have hres_pi : res ⟨pi, hpiV⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have hinv : pi⁻¹ = (u⁻¹ : Vˣ).1.1 := by
      have hmul : (u : V) * (u⁻¹ : Vˣ) = 1 := Units.mul_inv u
      have hmul' : pi * (u⁻¹ : Vˣ).1.1 = 1 := by
        have := congr_arg Subtype.val hmul
        simpa [hu_eq] using this
      exact inv_eq_of_mul_eq_one_right hmul'
    exact hpi_inv_notV (hinv ▸ (u⁻¹ : Vˣ).1.2)
  let piV : V := ⟨pi, hpiV⟩
  let F1 : PlanePoly V := curveScaled piV ⟨t, htV⟩
  let σ : PlanePoly K ≃ₐ[K] PlanePoly K := scaleAlgEquiv pi hpi_ne
  have hF1K_eq : MvPolynomial.map V.subtype F1 = MvPolynomial.C (pi ^ 12) * σ (curveF t) := by
    have hmap : MvPolynomial.map V.subtype F1 = curveScaled pi t := by
      simp only [F1, curveScaled, map_add, map_sub, map_mul, map_pow, map_ofNat,
        MvPolynomial.map_X, MvPolynomial.map_C]
      rfl
    rw [hmap]
    exact curveScaled_eq_mul_scale pi t hpi_ne
  have hF1κ_eq : MvPolynomial.map res F1 = curveCusp (R := κ) := by
    have hres_pi' : res piV = 0 := hres_pi
    simp only [F1, curveScaled, curveCusp, map_add, map_sub, map_mul, map_pow, map_ofNat,
      MvPolynomial.map_X, MvPolynomial.map_C, hres_pi', map_zero]
    ring
  have hF1K_irr : Irreducible (MvPolynomial.map V.subtype F1) := by
    rw [hF1K_eq]
    have hirr : Irreducible (σ (curveF t)) :=
      (MulEquiv.irreducible_iff σ.toMulEquiv).mpr (irreducible_curveF t)
    have hu : IsUnit (MvPolynomial.C (pi ^ 12) : PlanePoly K) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 12 hpi_ne)).map MvPolynomial.C
    obtain ⟨u, hu_eq⟩ := hu
    rw [← hu_eq]
    refine ⟨fun h => hirr.not_isUnit (isUnit_of_mul_isUnit_right h), fun a b hab => ?_⟩
    have h' : σ (curveF t) = ((u⁻¹ : (PlanePoly K)ˣ) : PlanePoly K) * a * b := by
      rw [mul_assoc, ← hab, ← mul_assoc, Units.inv_mul, one_mul]
    rcases hirr.isUnit_or_isUnit h' with ha | hb
    · exact Or.inl (isUnit_of_mul_isUnit_right ha)
    · exact Or.inr hb
  let G1 : PlanePoly K := σ g
  let y1 : K := pi ^ 4 * y0
  have hpi3_x0 : pi ^ 3 * x0 = 1 := by rw [hpi3, inv_mul_cancel₀ hx0_ne]
  have hrad1 : (Ideal.span {MvPolynomial.map V.subtype F1, G1}).radical =
      MvPolynomial.vanishingIdeal K {![(1 : K), y1]} := by
    have hspan1 : Ideal.span {MvPolynomial.map V.subtype F1, G1} =
        (Ideal.span {curveF t, g}).map σ.toRingEquiv.toRingHom := by
      rw [Ideal.map_span, Set.image_pair, hF1K_eq]
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le]
        rintro p (hp | hp)
        · rw [hp]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
        · rw [hp]; exact Ideal.subset_span (Or.inr rfl)
      · rw [Ideal.span_le]
        rintro p (hp | hp)
        · rw [hp]
          change σ (curveF t) ∈ Ideal.span {MvPolynomial.C (pi ^ 12) * σ (curveF t), G1}
          have hmem : MvPolynomial.C (pi ^ 12) * σ (curveF t) ∈
              Ideal.span {MvPolynomial.C (pi ^ 12) * σ (curveF t), G1} :=
            Ideal.subset_span (Or.inl rfl)
          have hmul := Ideal.mul_mem_left _ (MvPolynomial.C ((pi ^ 12)⁻¹)) hmem
          rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 12 hpi_ne), map_one, one_mul] at hmul
        · rw [hp]; exact Ideal.subset_span (Or.inr rfl)
    rw [hspan1]
    ext p
    have hrad_map : p ∈ ((Ideal.span {curveF t, g}).map σ.toRingEquiv.toRingHom).radical ↔
        σ.symm p ∈ (Ideal.span {curveF t, g}).radical := by
      simp only [Ideal.mem_radical_iff]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hmem : σ.symm (p ^ k) ∈ Ideal.span {curveF t, g} := by
          rw [Ideal.mem_map_iff_of_surjective σ.toRingEquiv.toRingHom σ.surjective] at hk
          obtain ⟨q, hq, hqp⟩ := hk
          have : σ.symm (p ^ k) = q := by rw [← hqp]; exact σ.symm_apply_apply q
          rwa [this]
        simpa [map_pow] using hmem
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [Ideal.mem_map_iff_of_surjective σ.toRingEquiv.toRingHom σ.surjective]
        exact ⟨σ.symm p ^ k, hk, by change σ (σ.symm p ^ k) = p ^ k; simp⟩
    rw [hrad_map, hrad, MvPolynomial.mem_vanishingIdeal_singleton_iff,
      MvPolynomial.mem_vanishingIdeal_singleton_iff]
    have hcomp : MvPolynomial.aeval ![x0, y0] (σ.symm p) = MvPolynomial.aeval ![1, y1] p := by
      have h1 : (MvPolynomial.aeval ![x0, y0]).comp σ.symm.toAlgHom = MvPolynomial.aeval ![1, y1] := by
        apply MvPolynomial.algHom_ext
        intro i
        match i with
        | 0 =>
          rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
          change MvPolynomial.aeval ![x0, y0] ((scaleAlgEquiv pi hpi_ne).symm (MvPolynomial.X 0)) = 1
          rw [scaleAlgEquiv_symm_X0]
          simp [hpi3_x0]
        | 1 =>
          rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
          change MvPolynomial.aeval ![x0, y0] ((scaleAlgEquiv pi hpi_ne).symm (MvPolynomial.X 1)) = y1
          rw [scaleAlgEquiv_symm_X1]
          simp [y1]
      exact AlgHom.congr_fun h1 p
    rw [hcomp]
  have hF1_pt : MvPolynomial.aeval ![1, y1] (MvPolynomial.map V.subtype F1) = 0 := by
    have hmem : MvPolynomial.map V.subtype F1 ∈ MvPolynomial.vanishingIdeal K {![(1 : K), y1]} := by
      rw [← hrad1]
      exact Ideal.le_radical (Ideal.subset_span (Or.inl rfl))
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mp hmem
  have hy1V : y1 ∈ V := by
    let pyV : Polynomial V := (toPolyY V F1).map (Polynomial.evalRingHom 1)
    have hpyV_monic : pyV.Monic := (monic_toPolyY_curveScaled _ _).map _
    have hy_int : IsIntegral V.toSubring y1 := by
      refine ⟨pyV, hpyV_monic, ?_⟩
      rw [Polynomial.eval₂_eq_eval_map]
      change Polynomial.eval y1 (pyV.map V.subtype) = 0
      have hring : V.subtype.comp (Polynomial.evalRingHom (1 : V)) =
          (Polynomial.evalRingHom (1 : K)).comp (Polynomial.mapRingHom V.subtype) := by
        apply Polynomial.ringHom_ext
        · intro a; simp
        · simp
      have hmap_eq : pyV.map V.subtype =
          (toPolyY K (MvPolynomial.map V.subtype F1)).map (Polynomial.evalRingHom 1) := by
        simp only [pyV, toPolyY_map V V.subtype F1, Polynomial.map_map, hring]
      rw [hmap_eq, eval_toPolyY]
      exact hF1_pt
    exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hy_int
  have hF1κ_prime : ∀ a b : PlanePoly κ,
      MvPolynomial.map res F1 ∣ a * b → MvPolynomial.map res F1 ∣ a ∨ MvPolynomial.map res F1 ∣ b := by
    rw [hF1κ_eq]
    have hFY_eq : toPolyY κ (curveCusp (R := κ)) =
        Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
          Polynomial.C (Polynomial.X ^ 4) := by simp [curveCusp]
    exact param_prime (curveCusp (R := κ)) (hFY_eq ▸ monic_cubic _ _ _)
      (hFY_eq ▸ natDegree_cubic _ _ _) (Polynomial.X ^ 3) (-(Polynomial.X ^ 4))
      (by simp) (by simp) (by simp [curveCusp]; ring)
  obtain ⟨gBar, lam, mu, n, m, hlam, hmu, hn, _, hNX, hNY⟩ :=
    unified_reduction V F1 (monic_toPolyY_curveScaled _ _) (natDegree_toPolyY_curveScaled _ _)
      (monic_toPolyX_curveScaled _ _) (natDegree_toPolyX_curveScaled _ _)
      hF1K_irr hF1κ_prime G1 1 ⟨y1, hy1V⟩ hrad1
  rw [hF1κ_eq, map_one] at hNX
  rw [hF1κ_eq] at hNY
  have hy1_bar_eq : (res ⟨y1, hy1V⟩) ^ 3 + 1 = 0 := by
    have h0 : MvPolynomial.aeval ![(1 : V), ⟨y1, hy1V⟩] F1 = 0 := by
      apply V.subtype_injective
      have hcomp : V.subtype (MvPolynomial.aeval ![(1 : V), ⟨y1, hy1V⟩] F1) =
          MvPolynomial.aeval ![(1 : K), y1] (MvPolynomial.map V.subtype F1) := by
        have : V.subtype.comp (MvPolynomial.aeval ![(1 : V), ⟨y1, hy1V⟩]).toRingHom =
            (MvPolynomial.aeval ![(1 : K), y1]).toRingHom.comp (MvPolynomial.map V.subtype) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp
          · intro i; fin_cases i <;> simp
        exact RingHom.congr_fun this F1
      rw [hcomp, hF1_pt, map_zero]
    have h1 := congr_arg res h0
    have hcomp2 : res (MvPolynomial.aeval ![(1 : V), ⟨y1, hy1V⟩] F1) =
        MvPolynomial.aeval ![(1 : κ), res ⟨y1, hy1V⟩] (MvPolynomial.map res F1) := by
      have : res.comp (MvPolynomial.aeval ![(1 : V), ⟨y1, hy1V⟩]).toRingHom =
          (MvPolynomial.aeval ![(1 : κ), res ⟨y1, hy1V⟩]).toRingHom.comp (MvPolynomial.map res) := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun this F1
    rw [hcomp2, hF1κ_eq, map_zero] at h1
    simpa [curveCusp] using h1
  exact cusp_obstruction gBar (res ⟨y1, hy1V⟩) lam mu n m hy1_bar_eq hlam hmu hn hNX hNY

lemma no_single_intersection :
    ∀ g : PlanePoly (CounterK.{u}),
      ¬ (Ideal.span {curveF (paramT.{u}), g}).radical.IsMaximal := by
  intro g hmax
  obtain ⟨V, htV, hres_t, hchar⟩ := exists_valuationSubring_paramT.{u}
  let _ : IsAlgClosed (IsLocalRing.ResidueField V) := isAlgClosed_residueField V
  let _ : CharZero (IsLocalRing.ResidueField V) := hchar
  let κ := IsLocalRing.ResidueField V
  let res : V →+* κ := IsLocalRing.residue V
  have hres_t' : res ⟨paramT.{u}, htV⟩ = 0 := hres_t
  obtain ⟨pt, hrad⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).mp hmax
  let x0 : CounterK.{u} := pt 0
  let y0 : CounterK.{u} := pt 1
  have hpt_eq : pt = ![x0, y0] := by
    ext i; fin_cases i <;> rfl
  rw [hpt_eq] at hrad
  have hf_pt : MvPolynomial.aeval ![x0, y0] (curveF (paramT.{u})) = 0 := by
    have hmem : curveF (paramT.{u}) ∈ MvPolynomial.vanishingIdeal (CounterK.{u}) {![x0, y0]} := by
      rw [← hrad]
      exact Ideal.le_radical (Ideal.subset_span (by simp))
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mp hmem
  by_cases hxV : x0 ∈ V
  · -- Case II: x0 ∈ V
    let F : PlanePoly V := curveF ⟨paramT.{u}, htV⟩
    have hFK_eq : MvPolynomial.map V.subtype F = curveF (paramT.{u}) := by
      simp [F, curveF, curveF0]
    have hFκ_eq : MvPolynomial.map res F = curveF0 (R := κ) := by
      simp [F, curveF, curveF0, hres_t']
    have hyV : y0 ∈ V := by
      let pyV : Polynomial V := (toPolyY V F).map (Polynomial.evalRingHom ⟨x0, hxV⟩)
      have hpyV_monic : pyV.Monic := (monic_toPolyY_curveF _).map _
      have hy_int : IsIntegral V.toSubring y0 := by
        refine ⟨pyV, hpyV_monic, ?_⟩
        rw [Polynomial.eval₂_eq_eval_map]
        change Polynomial.eval y0 (pyV.map V.subtype) = 0
        have hmap_eq : pyV.map V.subtype =
            (toPolyY (CounterK.{u}) (curveF (paramT.{u}))).map (Polynomial.evalRingHom x0) := by
          simp only [pyV, ← hFK_eq, toPolyY_map V V.subtype F, Polynomial.map_map]
          congr 1
          ext a <;> simp
        rw [hmap_eq, eval_toPolyY]
        exact hf_pt
      exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring hy_int
    have hFκ_prime : ∀ a b : PlanePoly κ,
        MvPolynomial.map res F ∣ a * b → MvPolynomial.map res F ∣ a ∨ MvPolynomial.map res F ∣ b := by
      rw [hFκ_eq]
      let px : Polynomial κ := Polynomial.X ^ 3 - 3 * Polynomial.X
      let py : Polynomial κ := 2 * Polynomial.X ^ 2 - Polynomial.X ^ 4
      have hF0_eq : curveF0 (R := κ) = curveF (0 : κ) := by simp [curveF]
      exact param_prime (curveF0 (R := κ)) (hF0_eq ▸ monic_toPolyY_curveF 0)
        (hF0_eq ▸ natDegree_toPolyY_curveF 0) px py natDegree_px natDegree_py
        (by simp [curveF0, px, py]; ring)
    obtain ⟨gBar, lam, mu, n, m, hlam, hmu, hn, _, hNX, hNY⟩ :=
      unified_reduction V F (monic_toPolyY_curveF _) (natDegree_toPolyY_curveF _)
        (monic_toPolyX_curveF _) (natDegree_toPolyX_curveF _)
        (hFK_eq ▸ irreducible_curveF (paramT.{u})) hFκ_prime g ⟨x0, hxV⟩ ⟨y0, hyV⟩
        (hFK_eq ▸ hrad)
    rw [hFκ_eq] at hNX hNY
    exact bicuspidal_obstruction gBar (res ⟨x0, hxV⟩) (res ⟨y0, hyV⟩) lam mu n m hlam hmu hn hNX hNY
  · exact case_not_mem_V V (paramT.{u}) htV g x0 y0 hxV hrad

end MainDisproof

end OMA_mo_373168

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373168.main) := by
  intro hmain
  let _ := OMA_mo_373168.charZero_counterK
  have hsmooth : OMA.S_mo_373168.IsSmoothCurve
      (OMA_mo_373168.curveF OMA_mo_373168.paramT) :=
    ⟨OMA_mo_373168.irreducible_curveF _,
      OMA_mo_373168.smooth_curveF _
        OMA_mo_373168.paramT_ne_zero OMA_mo_373168.paramT_ne_four⟩
  obtain ⟨g, _, hmax⟩ := hmain OMA_mo_373168.CounterK
    (OMA_mo_373168.curveF OMA_mo_373168.paramT) hsmooth
  exact OMA_mo_373168.no_single_intersection g hmax
