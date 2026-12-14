import OMAStatements.S_mo_250851
import Mathlib

-- Problem: mo-250851
-- Upstream: https://mathoverflow.net/questions/250851
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_250851
open OMA.S_mo_250851
open PowerSeries

abbrev P := MvPolynomial ℕ ℚ
abbrev Q := MvPolynomial (ℕ ⊕ ℕ) ℚ

theorem left_counit (f : P) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => (0 : P))) (polyCoprod f) = f := by
  have h : (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => (0 : P)))).comp
      polyCoprod = AlgHom.id ℚ P := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [polyCoprod]
  exact DFunLike.congr_fun h f

theorem right_counit (f : P) :
    MvPolynomial.aeval (Sum.elim (fun _ => (0 : P)) MvPolynomial.X) (polyCoprod f) = f := by
  have h : (MvPolynomial.aeval (Sum.elim (fun _ => (0 : P)) MvPolynomial.X)).comp
      polyCoprod = AlgHom.id ℚ P := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [polyCoprod]
  exact DFunLike.congr_fun h f

theorem antipode_counit (f : P) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun m => polyAntipode (MvPolynomial.X m)))
      (polyCoprod f) = MvPolynomial.C (polyCounit f) := by
  have h : (MvPolynomial.aeval (Sum.elim MvPolynomial.X
      (fun m => polyAntipode (MvPolynomial.X m)))).comp polyCoprod =
      (Algebra.ofId ℚ P).comp polyCounit := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [polyCoprod, polyAntipode, polyCounit]
  exact DFunLike.congr_fun h f

theorem antipode_invol (f : P) : polyAntipode (polyAntipode f) = f := by
  have h : polyAntipode.comp polyAntipode = AlgHom.id ℚ P := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [polyAntipode]
  exact DFunLike.congr_fun h f

theorem contract_eq (m : ℕ) (f : P) :
    hopfContract m f = MvPolynomial.pderiv m f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [hopfContract, polyCoprod, MvPolynomial.algebraMap_eq]
  | add f g hf hg => simpa [hopfContract, map_add] using congrArg₂ (· + ·) hf hg
  | mul_X f i hf =>
      simp only [hopfContract, map_mul, MvPolynomial.pderiv_mul, map_add]
      rw [left_counit]
      rw [show MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => (0 : P)))
          (MvPolynomial.pderiv (Sum.inr m) (polyCoprod f)) = MvPolynomial.pderiv m f from hf,
        left_counit]
      simp [polyCoprod, MvPolynomial.pderiv_X, Pi.single_apply]

noncomputable def gen {A : Type*} [CommRing A] [Algebra ℚ A] (s : PowerSeries A) :
    PowerSeries A := subst s (exp A)

theorem gen_deriv {A : Type*} [CommRing A] [Algebra ℚ A] {s : PowerSeries A}
    (hs : constantCoeff s = 0) : derivative A (gen s) = gen s * derivative A s := by
  rw [gen, derivative_subst (HasSubst.of_constantCoeff_zero' hs), derivative_exp]

theorem gen_const {A : Type*} [CommRing A] [Algebra ℚ A] {s : PowerSeries A}
    (hs : constantCoeff s = 0) : constantCoeff (gen s) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, gen, coeff_subst' (HasSubst.of_constantCoeff_zero' hs),
    finsum_eq_single (a := 0)]
  · simp [coeff_exp]
  · intro b hb
    simp [coeff_zero_eq_constantCoeff, hs, zero_pow hb]

theorem ode_unique {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {u v w : PowerSeries A} (h0 : constantCoeff u = constantCoeff v)
    (hu : derivative A u = u * w) (hv : derivative A v = v * w) : u = v := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hh : coeff n (u * w) = coeff n (v * w) := by
        rw [coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [ih p.1 (by have hh : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
      rw [← hu, ← hv, coeff_derivative, coeff_derivative] at hh
      exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n : A) + 1 ≠ 0) hh

theorem gen_add {A : Type*} [CommRing A] [IsDomain A] [CharZero A] [Algebra ℚ A]
    {s t : PowerSeries A} (hs : constantCoeff s = 0) (ht : constantCoeff t = 0) :
    gen (s + t) = gen s * gen t := by
  have hst : constantCoeff (s + t) = 0 := by simp [hs, ht]
  apply ode_unique (w := derivative A (s + t))
  · simp [gen_const hst, gen_const hs, gen_const ht]
  · exact gen_deriv hst
  · rw [(derivative A).leibniz, gen_deriv hs, gen_deriv ht, map_add]
    simp only [smul_eq_mul]
    ring

theorem gen_map {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (F : A →ₐ[ℚ] B) {s : PowerSeries A} (hs : constantCoeff s = 0) :
    PowerSeries.map F.toRingHom (gen s) = gen (PowerSeries.map F.toRingHom s) := by
  change (MvPowerSeries.map F.toRingHom) (subst s (exp A)) =
    subst (MvPowerSeries.map F.toRingHom s) (exp B)
  rw [PowerSeries.map_subst (HasSubst.of_constantCoeff_zero' hs), map_exp]

theorem ogf_const : constantCoeff ogfSeries = 0 := by simp [ogfSeries]

theorem fact_choose {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) = n.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk



noncomputable def scale (r : ℕ → ℚ) : P →ₐ[ℚ] P :=
  MvPolynomial.aeval fun m => r m • MvPolynomial.X m

theorem scale_binomial (r : ℕ → ℚ) (n : ℕ) :
    polyCoprod (scale r (lahPoly n)) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) •
        (polyInl (scale r (lahPoly k)) * polyInr (scale r (lahPoly (n-k)))) := by
  let L := polyInl.comp (scale r)
  let R := polyInr.comp (scale r)
  let T := polyCoprod.comp (scale r)
  have hL : constantCoeff (PowerSeries.map L.toRingHom ogfSeries) = 0 := by
    simpa [← coeff_zero_eq_constantCoeff, coeff_map] using congrArg L ogf_const
  have hR : constantCoeff (PowerSeries.map R.toRingHom ogfSeries) = 0 := by
    simpa [← coeff_zero_eq_constantCoeff, coeff_map] using congrArg R ogf_const
  have he : PowerSeries.map T.toRingHom ogfSeries =
      PowerSeries.map L.toRingHom ogfSeries + PowerSeries.map R.toRingHom ogfSeries := by
    ext k
    simp only [coeff_map, map_add, ogfSeries, coeff_mk]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, L, R, T, scale, polyInl, polyInr, polyCoprod, smul_add]
  have hgen : PowerSeries.map T.toRingHom lahGenSeries =
      PowerSeries.map L.toRingHom lahGenSeries * PowerSeries.map R.toRingHom lahGenSeries := by
    change PowerSeries.map T.toRingHom (gen ogfSeries) =
      PowerSeries.map L.toRingHom (gen ogfSeries) * PowerSeries.map R.toRingHom (gen ogfSeries)
    rw [gen_map T ogf_const, gen_map L ogf_const, gen_map R ogf_const, he, gen_add hL hR]
  have hc := congrArg (coeff n) hgen
  rw [coeff_map, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [coeff_map] at hc
  change T (lahPoly n) = ∑ k ∈ Finset.range (n+1),
    (n.choose k : ℚ) • (L (lahPoly k) * R (lahPoly (n-k)))
  change T (coeff n lahGenSeries) = ∑ k ∈ Finset.range (n+1),
    L (coeff k lahGenSeries) * R (coeff (n-k) lahGenSeries) at hc
  simp only [lahPoly, AlgHom.map_smul_of_tower, hc, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_mul_smul_comm, smul_smul, ← mul_assoc, fact_choose (by simpa using hk)]

theorem scale_one : scale (fun _ => 1) = AlgHom.id ℚ P := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [scale]

noncomputable def dSeries (m : ℕ) (s : PowerSeries P) : PowerSeries P :=
  mk fun n => MvPolynomial.pderiv m (coeff n s)

theorem dSeries_add (m : ℕ) (s t : PowerSeries P) :
    dSeries m (s + t) = dSeries m s + dSeries m t := by
  ext n
  simp [dSeries]

theorem dSeries_mul (m : ℕ) (s t : PowerSeries P) :
    dSeries m (s * t) = dSeries m s * t + s * dSeries m t := by
  apply PowerSeries.ext
  intro n
  simp only [dSeries, coeff_mk, coeff_mul, map_add, map_sum, MvPolynomial.pderiv_mul, Finset.sum_add_distrib]

theorem dSeries_derivative (m : ℕ) (s : PowerSeries P) :
    derivative P (dSeries m s) = dSeries m (derivative P s) := by
  ext n
  simp [dSeries, coeff_derivative, mul_comm]

theorem dSeries_scaled_ogf (m : ℕ) (hm : m ≠ 0) (r : ℕ → ℚ) :
    dSeries m (PowerSeries.map (scale r).toRingHom ogfSeries) =
      r m • (X ^ m : PowerSeries P) := by
  classical
  ext n
  simp only [dSeries, coeff_mk, coeff_map, ogfSeries, coeff_smul, coeff_X_pow]
  by_cases hn : n = 0
  · simp [hn, hm.symm]
  · by_cases hnm : n = m
    · subst n
      simp [hm, scale]
    · simp [hn, hnm, scale]

theorem dSeries_gen (m : ℕ) (s : PowerSeries P) (hs : constantCoeff s = 0) :
    dSeries m (gen s) = gen s * dSeries m s := by
  let u := dSeries m (gen s)
  let v := gen s * dSeries m s
  have hu : derivative P u = u * derivative P s + gen s * derivative P (dSeries m s) := by
    dsimp [u]
    rw [dSeries_derivative, gen_deriv hs, dSeries_mul, ← dSeries_derivative]
  have hv : derivative P v = v * derivative P s + gen s * derivative P (dSeries m s) := by
    dsimp [v]
    rw [(derivative P).leibniz, gen_deriv hs]
    simp only [smul_eq_mul]
    ring
  have hzero : constantCoeff (u - v) = 0 := by
    simp [u, v, dSeries, gen_const hs,
      coeff_zero_eq_constantCoeff, hs]
  have hd : derivative P (u - v) = (u - v) * derivative P s := by
    rw [map_sub, hu, hv]
    ring
  have he : u - v = 0 := ode_unique hzero hd (by simp)
  exact sub_eq_zero.mp he

theorem scale_lower (r : ℕ → ℚ) (m n : ℕ) (hm : m ≠ 0) (hmn : m ≤ n) :
    MvPolynomial.pderiv m (scale r (lahPoly n)) =
      ((n.factorial : ℚ) / ((n-m).factorial : ℚ) * r m) • scale r (lahPoly (n-m)) := by
  let s := PowerSeries.map (scale r).toRingHom ogfSeries
  have hs : constantCoeff s = 0 := by
    simpa [s, ← coeff_zero_eq_constantCoeff, coeff_map] using congrArg (scale r) ogf_const
  have h := dSeries_gen m s hs
  rw [dSeries_scaled_ogf m hm r] at h
  have hmap : gen s = PowerSeries.map (scale r).toRingHom lahGenSeries :=
    (gen_map (scale r) ogf_const).symm
  rw [hmap] at h
  have hc := congrArg (coeff n) h
  simp only [dSeries, coeff_mk, coeff_map, Algebra.mul_smul_comm] at hc
  rw [coeff_smul, mul_comm, coeff_X_pow_mul',
    if_pos hmn, coeff_map] at hc
  change MvPolynomial.pderiv m (scale r (coeff n lahGenSeries)) = r m • scale r (coeff (n-m) lahGenSeries) at hc
  simp only [lahPoly, AlgHom.map_smul_of_tower, Derivation.map_smul, hc, smul_smul]
  congr 1
  field_simp

theorem scale_lower_zero (r : ℕ → ℚ) (m n : ℕ) (hm : m ≠ 0) (hmn : n < m) :
    MvPolynomial.pderiv m (scale r (lahPoly n)) = 0 := by
  let s := PowerSeries.map (scale r).toRingHom ogfSeries
  have hs : constantCoeff s = 0 := by
    simpa [s, ← coeff_zero_eq_constantCoeff, coeff_map] using congrArg (scale r) ogf_const
  have h := dSeries_gen m s hs
  rw [dSeries_scaled_ogf m hm r] at h
  have hmap : gen s = PowerSeries.map (scale r).toRingHom lahGenSeries :=
    (gen_map (scale r) ogf_const).symm
  rw [hmap] at h
  have hc := congrArg (coeff n) h
  simp only [dSeries, coeff_mk, coeff_map, Algebra.mul_smul_comm] at hc
  rw [coeff_smul, mul_comm, coeff_X_pow_mul', if_neg (not_le_of_gt hmn), smul_zero] at hc
  change MvPolynomial.pderiv m (scale r (coeff n lahGenSeries)) = 0 at hc
  simp only [lahPoly, AlgHom.map_smul_of_tower, Derivation.map_smul, hc, smul_zero]

theorem lah_const (n : ℕ) : polyCounit (lahPoly n) = if n = 0 then 1 else 0 := by
  have hz : PowerSeries.map polyCounit.toRingHom ogfSeries = 0 := by
    ext k
    simp only [coeff_map, ogfSeries, coeff_mk, map_zero]
    split_ifs <;> simp [polyCounit]
  have h := gen_map polyCounit ogf_const
  rw [hz] at h
  have hg : gen (0 : PowerSeries ℚ) = 1 := by
    apply ode_unique (w := 0)
    · simp [gen_const (map_zero constantCoeff)]
    · simp [gen_deriv (map_zero constantCoeff)]
    · simp
  rw [hg] at h
  have hc := congrArg (coeff n) h
  simp only [coeff_map] at hc
  change polyCounit (coeff n lahGenSeries) = _ at hc
  simp only [lahPoly, AlgHom.map_smul_of_tower, hc, coeff_one]
  split_ifs with hn
  · subst n; norm_num
  · simp


theorem const_subst {a u : PowerSeries ℚ} (ha : constantCoeff a = 0) :
    constantCoeff (subst a u) = constantCoeff u := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_single (a := 0)]
  · simp [coeff_zero_eq_constantCoeff]
  · intro b hb
    simp [coeff_zero_eq_constantCoeff, ha, zero_pow hb]

theorem diff_inv (f : PowerSeries ℚ) (hf : IsFormalDiff f) :
    ∃! finv : PowerSeries ℚ, IsFormalDiff finv ∧ subst finv f = X ∧ subst f finv = X := by
  let : Invertible (coeff 1 f) := (show IsUnit (coeff 1 f) by rw [hf.2]; exact isUnit_one).invertible
  let t := substInv f
  have ht : IsFormalDiff t := ⟨constantCoeff_substInv f, by
    dsimp [t]
    rw [coeff_one_substInv, invOf_eq_inv, hf.2, inv_one]⟩
  have hrt : subst t f = X := subst_substInv_right f hf.1
  have hlt : subst f t = X := subst_substInv_left f hf.1
  refine ⟨t, ⟨ht, hrt, hlt⟩, ?_⟩
  intro y hy
  calc
    y = subst y X := (subst_X (HasSubst.of_constantCoeff_zero' hy.1.1)).symm
    _ = subst y (subst f t) := by rw [hlt]
    _ = subst (subst y f) t := subst_comp_subst_apply
      (HasSubst.of_constantCoeff_zero' hf.1) (HasSubst.of_constantCoeff_zero' hy.1.1) t
    _ = t := by rw [hy.2.1, X_subst]

theorem lie_conjugate (f t g : PowerSeries ℚ) (_hf : IsFormalDiff f) (ht : IsFormalDiff t)
    (hrt : subst t f = X) (hg : g * derivative ℚ f = 1) (u : PowerSeries ℚ) :
    subst t (lieDeriv g u) = derivative ℚ (subst t u) := by
  have hts := HasSubst.of_constantCoeff_zero' ht.1
  have h1 := congrArg (derivative ℚ) hrt
  rw [derivative_subst hts, derivative_X] at h1
  have h2 := congrArg (fun x : PowerSeries ℚ => (subst t x : PowerSeries ℚ)) hg
  rw [subst_mul hts] at h2
  have hunit : subst t (1 : PowerSeries ℚ) = (1 : PowerSeries ℚ) := by
    rw [← coe_substAlgHom hts]
    exact map_one _
  rw [hunit] at h2
  have h3 : subst t g = derivative ℚ t := by
    calc
      subst t g = subst t g * 1 := by ring
      _ = subst t g * (subst t (derivative ℚ f) * derivative ℚ t) := by rw [h1]
      _ = derivative ℚ t := by rw [← mul_assoc, h2, one_mul]
  rw [lieDeriv, subst_mul hts, h3, derivative_subst hts, mul_comm]

theorem lie_iter (f t g : PowerSeries ℚ) (hf : IsFormalDiff f) (ht : IsFormalDiff t)
    (hrt : subst t f = X) (hg : g * derivative ℚ f = 1) (u : PowerSeries ℚ) (n : ℕ) :
    constantCoeff ((lieDeriv g)^[n] u) =
      (n.factorial : ℚ) * coeff n (subst t u) := by
  have h : subst t ((lieDeriv g)^[n] u) = ((derivative ℚ)^[n]) (subst t u) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        lie_conjugate f t g hf ht hrt hg, ih]
  rw [← const_subst (u := (lieDeriv g)^[n] u) ht.1, h, constantCoeff_iterate_derivative]

theorem group_cancel (f t a : PowerSeries ℚ) (hf : IsFormalDiff f) (_ht : IsFormalDiff t)
    (hlt : subst f t = X) (ha : constantCoeff a = 0) :
    subst (subst a f) t = a := by
  rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf.1)
    (HasSubst.of_constantCoeff_zero' ha), hlt, subst_X (HasSubst.of_constantCoeff_zero' ha)]

theorem group_eval (f t x y : PowerSeries ℚ) (hf : IsFormalDiff f) (ht : IsFormalDiff t)
    (hrt : subst t f = X) (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    subst (formalGroupLaw f t x y) f = subst x f + subst y f := by
  have hh : constantCoeff (subst x f + subst y f) = 0 := by
    simp [const_subst hx, const_subst hy, hf.1]
  rw [formalGroupLaw, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' ht.1)
    (HasSubst.of_constantCoeff_zero' hh), hrt, subst_X (HasSubst.of_constantCoeff_zero' hh)]

theorem group_assoc (f t x y z : PowerSeries ℚ) (hf : IsFormalDiff f) (ht : IsFormalDiff t)
    (hrt : subst t f = X) (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    (hz : constantCoeff z = 0) :
    formalGroupLaw f t (formalGroupLaw f t x y) z =
      formalGroupLaw f t x (formalGroupLaw f t y z) := by
  unfold formalGroupLaw
  change subst (subst (formalGroupLaw f t x y) f + subst z f) t =
    subst (subst x f + subst (formalGroupLaw f t y z) f) t
  rw [group_eval f t x y hf ht hrt hx hy, group_eval f t y z hf ht hrt hy hz, add_assoc]

end OMA.Aux_mo_250851

open OMA.S_mo_250851 OMA.Aux_mo_250851 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_250851.main := by
  refine ⟨⟨left_counit, right_counit, antipode_counit, antipode_invol, ?_, ?_, ?_⟩,
    ⟨contract_eq, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    simpa only [scale_one, AlgHom.id_apply] using scale_binomial (fun _ => 1) n
  · intro n
    exact scale_binomial (fun m => (m.factorial : ℚ)⁻¹) n
  · intro n
    exact scale_binomial (fun m => (m : ℚ)⁻¹) n
  · intro m k hm
    unfold dualPrim
    by_cases hmk : m ≤ k
    · have hh := scale_lower (fun _ => 1) m k (by omega) hmk
      simp only [scale_one, AlgHom.id_apply, mul_one] at hh
      rw [hh, AlgHom.map_smul_of_tower, lah_const]
      by_cases he : k = m
      · subst k
        simp
      · have hn : k - m ≠ 0 := by omega
        simp [he, hn]
    · have hh := scale_lower_zero (fun _ => 1) m k (by omega) (by omega)
      simp only [scale_one, AlgHom.id_apply] at hh
      rw [hh, map_zero, if_neg (by omega)]
  · intro n m hm hmn
    simpa only [scale_one, AlgHom.id_apply, mul_one] using scale_lower (fun _ => 1) m n (by omega) hmn
  · intro n m hm hmn
    change MvPolynomial.pderiv m (scale (fun m => (m.factorial : ℚ)⁻¹) (lahPoly n)) = _
    rw [scale_lower _ m n (by omega) hmn]
    change ((n.factorial : ℚ) / ((n-m).factorial : ℚ) * (m.factorial : ℚ)⁻¹) • bellPoly (n-m) = _
    congr 1
    have h := fact_choose hmn
    have h1 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have h2 : ((n-m).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-m)
    field_simp
    linarith only [h]
  · intro n m hm hmn
    change MvPolynomial.pderiv m (scale (fun m => (m : ℚ)⁻¹) (lahPoly n)) = _
    rw [scale_lower _ m n (by omega) hmn]
    change ((n.factorial : ℚ) / ((n-m).factorial : ℚ) * (m : ℚ)⁻¹) • cipPoly (n-m) = _
    congr 1
    rw [← div_eq_mul_inv, div_div, mul_comm ((n-m).factorial : ℚ)]
  · intro f hf
    refine ⟨diff_inv f hf, ?_⟩
    intro t g ht hrt hlt hg
    refine ⟨?_, hg, lie_iter f t g hf ht hrt hg, ?_, ?_⟩
    · intro u v
      unfold lieDeriv
      rw [(derivative ℚ).leibniz]
      simp only [smul_eq_mul]
      ring
    · intro n
      have hi := lie_iter f t g hf ht hrt hg X n
      rw [subst_X (HasSubst.of_constantCoeff_zero' ht.1)] at hi
      rw [hi, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]
    · intro x y z hx hy hz
      refine ⟨group_assoc f t x y z hf ht hrt hx hy hz, ?_, ?_,
        group_eval f t x y hf ht hrt hx hy⟩
      · unfold formalGroupLaw
        rw [subst_zero_of_constantCoeff_zero hf.1, add_zero, group_cancel f t x hf ht hlt hx]
      · unfold formalGroupLaw
        rw [subst_zero_of_constantCoeff_zero hf.1, zero_add, group_cancel f t y hf ht hlt hy]
