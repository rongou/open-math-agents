import OMAStatements.S_mo_151985

-- Crux. For every prime p > 2, every p-th cyclotomic number field K over ℚ,
-- and every primitive p-th root z in K, there are nonzero b_u in K indexed
-- by u in (ZMod p)ˣ with σ_v(b_u) = b_(v*u) for every v and u, where σ_v
-- sends z to z ^ (v : ZMod p).val.
-- Writing A_a = ∏_u b_u ^ (a * (↑u⁻¹)^2).val for a in ZMod p,
-- no x in K satisfies x^p = A_1, and A_a = A_c implies a = c for all
-- a and c in the image of the squaring map on (ZMod p)ˣ.

open Polynomial NumberField IsCyclotomicExtension
open scoped BigOperators

namespace OMA.Mo151985

noncomputable section

variable {p : ℕ} [Fact p.Prime]

private def radical {K : Type*} [CommMonoid K] (b : (ZMod p)ˣ → K) (a : ZMod p) : K :=
  ∏ u : (ZMod p)ˣ, b u ^ (a * (↑u⁻¹ : ZMod p)^2).val

private def truncPoly (p : ℕ) : (ZMod p)[X] := X ^ 3

private abbrev Trunc (p : ℕ) := AdjoinRoot (truncPoly p)

private def eps (p : ℕ) : Trunc p := AdjoinRoot.root _

private lemma eps_cube : eps p ^ 3 = 0 := by
  change AdjoinRoot.mk (truncPoly p) X ^ 3 = 0
  rw [← map_pow, AdjoinRoot.mk_eq_zero]
  exact dvd_rfl

private abbrev constTrunc (p : ℕ) : ZMod p →+* Trunc p := AdjoinRoot.of _

private def atZero : Trunc p →+* ZMod p :=
  AdjoinRoot.lift (RingHom.id _) 0 (by simp [truncPoly])

private lemma atZero_const (c : ZMod p) : atZero (constTrunc p c) = c := by
  simp [atZero]

private lemma atZero_eps : atZero (eps p) = 0 := by simp [atZero, eps]

private lemma quadratic_detect (c d : ZMod p)
    (h : constTrunc p c + constTrunc p d * eps p ^ 2 = 0) : d = 0 := by
  have he : AdjoinRoot.mk (truncPoly p) (C c + C d * X ^ 2) = 0 := by
    simpa [eps] using h
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp he
  have hc := congrArg (fun f : (ZMod p)[X] => f.coeff 2) hq
  simpa only [coeff_add, coeff_C, if_neg (by decide : (2 : ℕ) ≠ 0),
    zero_add, coeff_C_mul, coeff_X_pow, if_pos rfl, if_true, mul_one, truncPoly,
    coeff_X_pow_mul', if_neg (by decide : ¬(3 : ℕ) ≤ 2)] using hc

private lemma trunc_pow_const (hp : 2 < p) (y : Trunc p) :
    ∃ c : ZMod p, y ^ p = constTrunc p c := by
  letI : Nontrivial (Trunc p) := atZero.domain_nontrivial
  letI : CharP (Trunc p) p := (RingHom.charP_iff_charP (constTrunc p) p).mp inferInstance
  let f := AdjoinRoot.mk (truncPoly p)
  have he : eps p ^ p = 0 := pow_eq_zero_of_le (by omega) eps_cube
  have hh : (frobenius (Trunc p) p).comp f =
      (constTrunc p).comp (evalRingHom 0) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, f, AdjoinRoot.mk_C, coe_evalRingHom, eval_C]
      change (constTrunc p c)^p = constTrunc p c
      rw [← map_pow, ZMod.pow_card]
    · simpa [f, eps, frobenius_def] using he
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  exact ⟨g.eval 0, DFunLike.congr_fun hh g⟩

private lemma square_binomial (n : ℕ) :
    ((1 + eps p)^n - 1)^2 = constTrunc p (n : ZMod p)^2 * eps p^2 := by
  have he : ∀ n : ℕ, ∃ c : Trunc p,
      (1 + eps p)^n = 1 + constTrunc p (n : ZMod p) * eps p + c * eps p^2 := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + constTrunc p (n : ZMod p), ?_⟩
      rw [pow_succ, hc, Nat.cast_succ, map_add, map_one]
      linear_combination c * eps_cube (p := p)
  obtain ⟨c, hc⟩ := he n
  rw [hc]
  linear_combination (2 * constTrunc p (n : ZMod p) * c + c^2 * eps p) *
    eps_cube (p := p)

private lemma prod_quadratic {ι : Type*} (s : Finset ι) (k : ι → ZMod p) (n : ι → ℕ) :
    (∏ u ∈ s, (1 + constTrunc p (k u) * eps p^2)^n u) =
      1 + constTrunc p (∑ u ∈ s, (n u : ZMod p) * k u) * eps p^2 := by
  classical
  have hz : eps p^4 = 0 := by
    rw [show (4 : ℕ) = 3+1 by rfl, pow_add, eps_cube, zero_mul]
  have hpw (c : ZMod p) (j : ℕ) :
      (1 + constTrunc p c * eps p^2)^j =
        1 + constTrunc p ((j : ZMod p) * c) * eps p^2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul (↑j : ZMod p), one_mul, map_add]
      linear_combination constTrunc p ((j : ZMod p) * c) * constTrunc p c * hz
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu, hpw, ih, map_add]
    linear_combination constTrunc p ((n u : ZMod p) * k u) *
      constTrunc p (∑ j ∈ s, (n j : ZMod p) * k j) * hz

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

private def cycloAut (v : (ZMod p)ˣ) : K ≃ₐ[ℚ] K :=
  (IsCyclotomicExtension.Rat.galEquivZMod p K).symm v

private lemma cycloAut_zeta {z : K} (hz : IsPrimitiveRoot z p)
    (v : (ZMod p)ˣ) : cycloAut (K := K) v z = z ^ (v : ZMod p).val := by
  change (IsCyclotomicExtension.Rat.galEquivZMod p K).symm v z = _
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K _ hz.pow_eq_one,
    MulEquiv.apply_symm_apply]

private lemma cyclotomic_data (hp : 2 < p) {z : K} (hz : IsPrimitiveRoot z p) :
    ∃ b : (ZMod p)ˣ → K, (∀ u, b u ≠ 0) ∧
      (∀ v u, cycloAut v (b u) = b (v*u)) ∧
      (∀ x : K, x^p ≠ radical b 1) ∧
      (∀ u v : (ZMod p)ˣ, radical b (↑u^2) = radical b (↑v^2) →
        (↑u : ZMod p)^2 = (↑v : ZMod p)^2) := by
  classical
  by_cases h3 : p = 3
  · subst p
    let b : (ZMod 3)ˣ → K := fun _ => 2
    have hs (u : (ZMod 3)ˣ) : (u : ZMod 3)^2 = 1 := by
      exact ZMod.pow_card_sub_one_eq_one (Units.ne_zero u)
    have hA : radical b 1 = (4 : K) := by
      simp only [radical, b, hs, mul_one, ZMod.val_one, pow_one, Finset.prod_const,
        Finset.card_univ, ZMod.card_units_eq_totient]
      rw [show Nat.totient 3 = 2 by decide]
      norm_num
    refine ⟨b, fun _ => by norm_num [b], fun v u => map_ofNat (cycloAut (K := K) v) 2, ?_, ?_⟩
    · intro x hx
      rw [hA] at hx
      have hdim : Module.finrank ℚ K = 2 := by
        rw [IsCyclotomicExtension.Rat.finrank 3 K]
        decide
      have h := congrArg (Algebra.norm ℚ) hx
      rw [map_pow, show (4 : K) = ((4 : ℕ) : K) by norm_num,
        Algebra.norm_natCast, hdim] at h
      have hv := congrArg (padicValRat 2) h
      rw [padicValRat.pow, padicValRat.pow] at hv
      have hval : padicValRat 2 ((4 : ℕ) : ℚ) = 2 := by
        rw [show ((4 : ℕ) : ℚ) = ((2 : ℕ) : ℚ)^2 by norm_num, padicValRat.pow,
          padicValRat.self (by decide : 1 < 2)]
        norm_num
      rw [hval] at hv
      omega
    · intro u v _
      rw [hs, hs]
  have h5 : 4 ≤ p := by omega
  -- The integral power basis lets us send z to 1 + ε with ε³ = 0.
  let zI := hz.toInteger
  let B := hz.integralPowerBasis
  have hmin : minpoly ℤ B.gen = cyclotomic p ℤ := by
    rw [IsPrimitiveRoot.integralPowerBasis_gen]
    rw [← minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K) (x := zI)]
    · exact (cyclotomic_eq_minpoly hz (Fact.out : p.Prime).pos).symm
    · exact RingOfIntegers.coe_injective
  have hcycl : cyclotomic p (ZMod p) = (X-1)^(p-1) := by
    simpa using cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p)
      (n := 1) (p := p) (Nat.Prime.not_dvd_one Fact.out)
  have heval : aeval (1 + eps p) (minpoly ℤ B.gen) = 0 := by
    have hi : algebraMap ℤ (Trunc p) = (constTrunc p).comp (Int.castRingHom (ZMod p)) :=
      Subsingleton.elim _ _
    rw [hmin, aeval_def, hi, ← eval₂_map, map_cyclotomic_int, hcycl,
      eval₂_pow, eval₂_sub, eval₂_X, eval₂_one, add_sub_cancel_left]
    exact pow_eq_zero_of_le (by omega) eps_cube
  let f : 𝓞 K →ₐ[ℤ] Trunc p := B.lift (1 + eps p) heval
  have hfz : f zI = 1 + eps p := by
    have h := B.lift_gen (1 + eps p) heval
    rwa [IsPrimitiveRoot.integralPowerBasis_gen] at h
  let bI : (ZMod p)ˣ → 𝓞 K := fun u => 1 + (zI^(u : ZMod p).val - 1)^2
  let b : (ZMod p)ˣ → K := fun u => (bI u : K)
  have hb (u : (ZMod p)ˣ) : b u = 1 + (z^(u : ZMod p).val - 1)^2 := rfl
  have hf (u : (ZMod p)ˣ) :
      f (bI u) = 1 + constTrunc p ((u : ZMod p)^2) * eps p^2 := by
    simp only [bI, map_add, map_one, map_pow, map_sub, hfz, square_binomial,
      ZMod.natCast_zmod_val]
  -- Each unit contributes a to the quadratic coefficient, giving (p-1)a = -a.
  have hrad (a : ZMod p) :
      f (radical bI a) = 1 + constTrunc p (-a) * eps p^2 := by
    rw [radical, map_prod]
    simp_rw [map_pow, hf]
    rw [prod_quadratic]
    simp only [ZMod.natCast_zmod_val]
    have hh (u : (ZMod p)ˣ) :
        a * (↑u⁻¹ : ZMod p)^2 * (u : ZMod p)^2 = a := by
      rw [mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, mul_one]
    simp_rw [hh]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime Fact.out, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le,
      ZMod.natCast_self, Nat.cast_one, zero_sub, neg_one_mul]
  have hcoe (a : ZMod p) : ((radical bI a : 𝓞 K) : K) = radical b a := by
    change algebraMap (𝓞 K) K (radical bI a) = radical b a
    simp only [radical, map_prod, map_pow, b]
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro u h
    have hh : bI u = 0 := Subtype.ext h
    have he := congrArg (fun x => atZero (f x)) hh
    simp [hf, atZero_eps] at he
  · intro v u
    simp only [hb, map_add, map_one, map_pow, map_sub, cycloAut_zeta hz, ← pow_mul]
    congr 3
    rw [Units.val_mul, ZMod.val_mul]
    exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz.pow_eq_one).symm
  · intro x hx
    have hxI : IsIntegral ℤ x := IsIntegral.of_pow (Fact.out : p.Prime).pos (by
      rw [hx, ← hcoe]
      exact (radical bI 1).property)
    let xI : 𝓞 K := ⟨x, hxI⟩
    have hh : xI^p = radical bI 1 := Subtype.ext (hx.trans (hcoe 1).symm)
    have hh' := congrArg f hh
    rw [map_pow, hrad] at hh'
    obtain ⟨c, hc⟩ := trunc_pow_const hp (f xI)
    rw [hc] at hh'
    have he : constTrunc p (1-c) + constTrunc p (-(1 : ZMod p)) * eps p^2 = 0 := by
      rw [map_sub, map_one, sub_add_eq_add_sub, ← hh', sub_self]
    exact neg_ne_zero.mpr one_ne_zero (quadratic_detect _ _ he)
  · intro u v h
    have hh : radical bI (↑u^2) = radical bI (↑v^2) :=
      Subtype.ext ((hcoe _).trans (h.trans (hcoe _).symm))
    have he := congrArg f hh
    rw [hrad, hrad] at he
    apply neg_injective
    apply sub_eq_zero.mp
    apply quadratic_detect 0
    rw [map_zero, zero_add, map_sub, sub_mul, ← add_sub_add_left_eq_sub, he, sub_self]

private def squareUnits (p : ℕ) : Subgroup (ZMod p)ˣ :=
  (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range

private noncomputable instance : Fintype (squareUnits p) := Fintype.ofFinite _

private def squareVal (a : squareUnits p) : ZMod p := ((a : (ZMod p)ˣ) : ZMod p)

private lemma squareVal_injective : Function.Injective (squareVal (p := p)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

private def squareUnit (v : (ZMod p)ˣ) : squareUnits p :=
  ⟨v^2, ⟨v, rfl⟩⟩

private lemma card_square (hp : 2 < p) : Fintype.card (squareUnits p) = (p-1)/2 := by
  have hprime := (Fact.out : p.Prime)
  have hc : Nat.card (ZMod p)ˣ = p-1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hprime]
  have he : Even (p-1) := by
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two (by omega)
    exact ⟨k, by omega⟩
  rw [← Nat.card_eq_fintype_card]
  unfold squareUnits
  rw [IsCyclic.card_powMonoidHom_range, hc]
  rw [Nat.gcd_eq_right (even_iff_two_dvd.mp he)]

private def phase {E : Type*} [Monoid E] (z : E) (a : ZMod p) : E := z^a.val

private lemma phase_add {E : Type*} [Monoid E] {z : E} (hz : z^p = 1) (a b : ZMod p) :
    phase z (a+b) = phase z a * phase z b := by
  rw [phase, ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz, pow_add]
  rfl

private lemma phase_mul {E : Type*} [Monoid E] {z : E} (hz : z^p = 1) (a b : ZMod p) :
    phase z (a*b) = (phase z a)^b.val := by
  rw [phase, ZMod.val_mul, pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hz, pow_mul]
  rfl

private lemma phase_zero {E : Type*} [Monoid E] (z : E) : phase z (0 : ZMod p) = 1 := by
  simp [phase]

private lemma phase_injective {E : Type*} [CommMonoid E] {z : E} (hz : IsPrimitiveRoot z p) :
    Function.Injective (phase z : ZMod p → E) := by
  intro a b h
  exact ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

private lemma sum_phase {E : Type*} [Field E] {z : E} (hz : IsPrimitiveRoot z p) (a : ZMod p) :
    ∑ t : ZMod p, phase z (a*t) = if a = 0 then (p : E) else 0 := by
  classical
  split_ifs with h
  · simp [h, phase_zero, ZMod.card]
  · let s := ∑ t : ZMod p, phase z (a*t)
    have hh : s * phase z a = s := by
      simp only [s, Finset.sum_mul, ← phase_add hz.pow_eq_one]
      have he := Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun t => phase z (a*t))
      change (∑ t : ZMod p, phase z (a*(t+1))) = _ at he
      simpa only [mul_add, mul_one] using he
    have hne : phase z a ≠ 1 := fun he => h
      (phase_injective hz (he.trans (phase_zero z).symm))
    exact (mul_eq_zero.mp (show s * (phase z a - 1) = 0 by
      rw [mul_sub, hh, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hne)

private def waves {E : Type*} [Field E] (z : E) (r : squareUnits p → E) (t : ZMod p) : E :=
  ∑ a, r a * phase z (squareVal a * t)

private lemma fourier_waves {E : Type*} [Field E] {z : E} (hz : IsPrimitiveRoot z p)
    (r : squareUnits p → E) (n : ZMod p) :
    ∑ t : ZMod p, waves z r t * phase z (t*n) =
      ∑ a : squareUnits p, r a * (if squareVal a+n=0 then (p : E) else 0) := by
  classical
  have hphase (a : squareUnits p) (t : ZMod p) :
      squareVal a * t + t*n = (squareVal a+n)*t := by ring
  simp only [waves, Finset.sum_mul, mul_assoc, ← phase_add hz.pow_eq_one]
  simp_rw [hphase]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_phase hz]

private lemma fourier_at_square {E : Type*} [Field E] {z : E} (hz : IsPrimitiveRoot z p)
    (r : squareUnits p → E) (a : squareUnits p) :
    ∑ t : ZMod p, waves z r t * phase z (t*(-squareVal a)) = r a * (p : E) := by
  classical
  rw [fourier_waves hz, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have hh : squareVal b + -squareVal a ≠ 0 := by
      rw [← sub_eq_add_neg]
      exact sub_ne_zero.mpr (fun h => hb (squareVal_injective h))
    simp [hh]
  · simp

private lemma radical_map (b : (ZMod p)ˣ → K)
    (hb : ∀ v u, cycloAut v (b u) = b (v*u)) (v : (ZMod p)ˣ) (a : ZMod p) :
    cycloAut v (radical b a) = radical b ((v : ZMod p)^2*a) := by
  classical
  simp only [radical, map_prod, map_pow, hb]
  rw [← Equiv.prod_comp (Equiv.mulLeft v) (fun u : (ZMod p)ˣ =>
    b u ^ (((v : ZMod p)^2*a) * (↑u⁻¹ : ZMod p)^2).val)]
  apply Finset.prod_congr rfl
  intro u _
  change b (v*u) ^ (a * (↑u⁻¹ : ZMod p)^2).val =
    b (v*u) ^ (((v : ZMod p)^2*a) * (↑(v*u)⁻¹ : ZMod p)^2).val
  apply congrArg (fun e : ZMod p => b (v*u)^e.val)
  rw [mul_inv_rev, Units.val_mul, mul_pow]
  calc
    a * (↑u⁻¹ : ZMod p)^2 =
        a * (↑u⁻¹ : ZMod p)^2 * ((v : ZMod p) * ↑v⁻¹)^2 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
    _ = (v : ZMod p)^2 * a * ((↑u⁻¹ : ZMod p)^2 * (↑v⁻¹ : ZMod p)^2) := by ring

private def correction (b : (ZMod p)ˣ → K) (a : ZMod p) : K :=
  ∏ u : (ZMod p)ˣ, b u ^ (a.val * ((↑u⁻¹ : ZMod p)^2).val / p)

private lemma radical_power (b : (ZMod p)ˣ → K) (a : ZMod p) :
    radical b 1 ^ a.val = radical b a * correction b a ^ p := by
  classical
  simp only [radical, correction, one_mul, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← pow_mul, ← pow_add, ZMod.val_mul]
  apply Finset.prod_congr rfl
  intro u _
  congr 1
  rw [Nat.mul_comm a.val, Nat.add_comm, Nat.mul_comm (_ / p) p, Nat.div_add_mod]

private lemma correction_neg (b : (ZMod p)ˣ → K)
    (hb : ∀ v u, cycloAut v (b u) = b (v*u)) (a : ZMod p) :
    cycloAut (-1 : (ZMod p)ˣ) (correction b a) = correction b a := by
  classical
  simp only [correction, map_prod, map_pow, hb]
  rw [← Equiv.prod_comp (Equiv.mulLeft (-1 : (ZMod p)ˣ)) (fun u : (ZMod p)ˣ =>
    b u ^ (a.val * ((↑u⁻¹ : ZMod p)^2).val / p))]
  apply Finset.prod_congr rfl
  intro u _
  change b (-1*u) ^ (a.val * ((↑u⁻¹ : ZMod p)^2).val / p) =
    b (-1*u) ^ (a.val * ((↑(-1*u)⁻¹ : ZMod p)^2).val / p)
  have he : (↑(-1*u)⁻¹ : ZMod p)^2 = (↑u⁻¹ : ZMod p)^2 := by
    rw [mul_inv_rev, Units.val_mul, mul_pow]
    have hm : ((↑(-1 : (ZMod p)ˣ)⁻¹ : ZMod p)) = -1 := by simp
    rw [hm, neg_sq, one_pow, mul_one]
  rw [he]

private lemma normal_of_embeddings {E : Type*} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] (i : E →ₐ[ℚ] ℂ)
    (h : ∀ j : E →ₐ[ℚ] ℂ, ∃ g : E ≃ₐ[ℚ] E, i.comp g.toAlgHom = j) :
    Normal ℚ E := by
  refine normal_iff.mpr fun x => ⟨IsIntegral.of_finite ℚ x, ?_⟩
  apply Splits.of_splits_map i.toRingHom
  · exact IsAlgClosed.splits _
  · intro a ha
    have ha' : aeval a (minpoly ℚ x) = 0 := by
      have he := isRoot_of_mem_roots ha
      rw [map_map] at he
      have hc : i.toRingHom.comp (algebraMap ℚ E) = algebraMap ℚ ℂ := i.comp_algebraMap
      rwa [hc, IsRoot.def, eval_map_algebraMap] at he
    obtain ⟨j, hj⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun y : E => ⟨IsIntegral.of_finite ℚ y,
        IsAlgClosed.splits ((minpoly ℚ y).map (algebraMap ℚ ℂ))⟩) ha'
    obtain ⟨g, rfl⟩ := h j
    exact ⟨g x, hj⟩

private lemma orbit_polynomial {E ι : Type*} [Field E] [Algebra ℚ E] [Normal ℚ E]
    [Fintype ι] (x : E) (y : ι → E) (hy : Function.Injective y)
    (h : ∀ z : E, (∃ g : E ≃ₐ[ℚ] E, g x = z) ↔ z ∈ Set.range y) :
    (minpoly ℚ x).natDegree = Fintype.card ι ∧
      (minpoly ℚ x).map (algebraMap ℚ E) = ∏ t : ι, (X - C (y t)) := by
  classical
  let P := minpoly ℚ x
  obtain ⟨hi, hs⟩ := (inferInstance : Normal ℚ E).out x
  have hm := minpoly.monic hi
  have hn := nodup_roots ((minpoly.irreducible hi).separable.map (f := algebraMap ℚ E))
  have hr : (P.map (algebraMap ℚ E)).roots.toFinset = Finset.univ.image y := by
    ext z
    rw [← Finset.mem_coe, ← rootSet_def, mem_rootSet_of_ne hm.ne_zero]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change aeval z (minpoly ℚ x) = 0 ↔ z ∈ Set.range y
    rw [← h]
    constructor
    · intro hz
      have hz' := (minpoly.eq_iff_aeval_minpoly_eq_zero hi).mpr hz
      exact (Normal.minpoly_eq_iff_mem_orbit E).mp hz'.symm
    · intro hg
      exact (minpoly.eq_iff_aeval_minpoly_eq_zero hi).mp
        ((Normal.minpoly_eq_iff_mem_orbit E).mpr hg).symm
  have hval : (P.map (algebraMap ℚ E)).roots = (Finset.univ.image y).val := by
    rw [← hr]
    exact (Multiset.dedup_eq_self.mpr hn).symm
  have hp : P.map (algebraMap ℚ E) = ∏ t : ι, (X - C (y t)) := by
    rw [hs.eq_prod_roots_of_monic (hm.map _), hval]
    change (∏ z ∈ Finset.univ.image y, (X - C z)) = _
    rw [Finset.prod_image]
    exact fun _ _ _ _ e => hy e
  refine ⟨?_, hp⟩
  have hd := congrArg natDegree hp
  simpa [natDegree_prod, natDegree_X_sub_C] using hd

private lemma phase_roots {E : Type*} [Field E] {z x y : E}
    (hz : IsPrimitiveRoot z p) (hy : y ≠ 0) (h : x^p = y^p) :
    ∃ j : ZMod p, x = y * phase z j := by
  have hq : (x/y)^p = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hy)]
  obtain ⟨k, hk, he⟩ := hz.eq_pow_of_pow_eq_one hq
  refine ⟨(k : ZMod p), ?_⟩
  rw [phase, ZMod.val_natCast, Nat.mod_eq_of_lt hk, he, mul_div_cancel₀]
  exact hy

end

end OMA.Mo151985

open OMA.Mo151985

theorem OMA.solution : type_of% @OMA.S_mo_151985.main := by
  intro p hp h2
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let K := CyclotomicField p ℚ
  letI : IsCyclotomicExtension {p} ℚ K :=
    CyclotomicField.isCyclotomicExtension (n := p) (K := ℚ)
  letI : Normal ℚ K := (IsCyclotomicExtension.isGalois {p} ℚ K).to_normal
  letI : NumberField K := inferInstanceAs (NumberField (CyclotomicField p ℚ))
  let z : K := zeta p ℚ K
  have hz : IsPrimitiveRoot z p := zeta_spec p ℚ K
  obtain ⟨b, hb, hbmap, hnot, hdistinct⟩ := cyclotomic_data (K := K) h2 hz
  -- Adjoin one p-th root and express the others using the exponent carries.
  let A := radical b 1
  let f : K[X] := X^p - C A
  have hf : Irreducible f := X_pow_sub_C_irreducible_of_prime hp hnot
  letI : Fact (Irreducible f) := ⟨hf⟩
  let L := AdjoinRoot f
  let ι : K →ₐ[ℚ] L := AdjoinRoot.ofAlgHom ℚ f
  let α : L := AdjoinRoot.root f
  let Z : L := ι z
  have hZ : IsPrimitiveRoot Z p := hz.map_of_injective ι.injective
  have hα : α^p = ι A := root_X_pow_sub_C_pow p A
  letI : FiniteDimensional K L := (AdjoinRoot.powerBasis hf.ne_zero).finite
  letI : FiniteDimensional ℚ L := Module.Finite.trans K L
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let i : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let R (a : ZMod p) : L := α^a.val / ι (correction b a)
  have hB (a : ZMod p) : ι (correction b a) ≠ 0 := by
    intro hz
    have hne : correction b a ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (hb u)
    exact hne (ι.injective (hz.trans (map_zero ι).symm))
  have hA (a : ZMod p) : radical b a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (hb u)
  have hR (a : ZMod p) : (R a)^p = ι (radical b a) := by
    change (α^a.val / ι (correction b a))^p = _
    rw [div_pow, ← pow_mul, mul_comm a.val, pow_mul, hα, ← map_pow,
      radical_power, map_mul, map_pow, mul_div_cancel_right₀]
    exact pow_ne_zero _ (hB a)
  have hRn (a : ZMod p) : R a ≠ 0 := by
    intro he
    have hh := hR a
    rw [he, zero_pow hp.ne_zero] at hh
    exact hA a (ι.injective (hh.symm.trans (map_zero ι).symm))
  have hR1 : R 1 = α := by
    have hcor : correction b (1 : ZMod p) = 1 := by
      unfold correction
      simp only [ZMod.val_one, one_mul]
      exact Finset.prod_eq_one fun u _ => by rw [Nat.div_eq_of_lt (ZMod.val_lt _), pow_zero]
    simp [R, hcor, ZMod.val_one]
  have lift_eval (v : (ZMod p)ˣ) (r : L) (hr : r^p = ι (cycloAut v A)) :
      f.eval₂ (ι.comp (cycloAut v).toAlgHom) r = 0 := by
    simp [f, hr]
  let lift (v : (ZMod p)ˣ) (r : L)
      (hr : r^p = ι (cycloAut v A)) : L ≃ₐ[ℚ] L :=
    let g := AdjoinRoot.liftAlgHom f (ι.comp (cycloAut v).toAlgHom) r (lift_eval v r hr)
    AlgEquiv.ofBijective g g.bijective
  have lift_a (v : (ZMod p)ˣ) (r : L) (hr) : lift v r hr α = r := by
    exact AdjoinRoot.liftAlgHom_root f (ι.comp (cycloAut v).toAlgHom) r (lift_eval v r hr)
  have lift_k (v : (ZMod p)ˣ) (r : L) (hr) (k : K) :
      lift v r hr (ι k) = ι (cycloAut v k) := by
    exact AdjoinRoot.liftAlgHom_of f (ι.comp (cycloAut v).toAlgHom) r (lift_eval v r hr) k
  have lift_phase (v : (ZMod p)ˣ) (r : L) (hr) (t : ZMod p) :
      lift v r hr (phase Z t) = phase Z ((v : ZMod p)*t) := by
    rw [phase_mul hZ.pow_eq_one]
    simp only [phase, map_pow, Z, lift_k, cycloAut_zeta hz]
  have hRv (v : (ZMod p)ˣ) : (R ((v : ZMod p)^2))^p = ι (cycloAut v A) := by
    change (R ((v : ZMod p)^2))^p = ι (cycloAut v (radical b 1))
    rw [hR, radical_map b hbmap, mul_one]
  let g (v : (ZMod p)ˣ) := lift v (R ((v : ZMod p)^2)) (hRv v)
  have g_a (v : (ZMod p)ˣ) : g v α = R ((v : ZMod p)^2) := lift_a v _ (hRv v)
  have g_k (v : (ZMod p)ˣ) (k : K) : g v (ι k) = ι (cycloAut v k) := lift_k v _ (hRv v) k
  have g_phase (v : (ZMod p)ˣ) (t : ZMod p) : g v (phase Z t) = phase Z ((v : ZMod p)*t) :=
    lift_phase v _ (hRv v) t
  have c_one : cycloAut (K := K) (1 : (ZMod p)ˣ) = 1 :=
    (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_one
  let τ (j : ZMod p) : L ≃ₐ[ℚ] L :=
    lift 1 (α * phase Z j) (by
      have hh : cycloAut (K := K) (1 : (ZMod p)ˣ) = 1 := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_one
      rw [mul_pow, hα, phase, pow_right_comm, hZ.pow_eq_one, one_pow, mul_one, hh]
      rfl)
  have τ_k (j : ZMod p) (k : K) : τ j (ι k) = ι k := by
    simp only [τ, lift_k, c_one, AlgEquiv.one_apply]
  have τ_R (j a : ZMod p) : τ j (R a) = R a * phase Z (a*j) := by
    have hh : cycloAut (K := K) (1 : (ZMod p)ˣ) = 1 := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_one
    simp only [R, map_div₀, map_pow, τ, lift_a, lift_k, hh, AlgEquiv.one_apply, mul_pow]
    rw [mul_comm a j, phase_mul hZ.pow_eq_one]
    ring
  have τ_phase (j t : ZMod p) : τ j (phase Z t) = phase Z t := by
    simp [τ, lift_phase]
  -- The involution over -1 fixes each chosen radical and inverts the phases.
  let ν := g (-1)
  have ν_a : ν α = α := by
    simpa [ν, g, lift_a] using hR1
  have ν_R (a : ZMod p) : ν (R a) = R a := by
    simp only [R, map_div₀, map_pow, ν_a]
    change _ / g (-1) (ι (correction b a)) = _
    rw [g_k, correction_neg b hbmap]
  have ν_phase (t : ZMod p) : ν (phase Z t) = phase Z (-t) := by
    simpa [ν, g] using lift_phase (-1) (R (((-1 : (ZMod p)ˣ) : ZMod p)^2)) (hRv (-1)) t
  have commuteν (v : (ZMod p)ˣ) :
      ν.toAlgHom.comp (g v).toAlgHom = (g v).toAlgHom.comp ν.toAlgHom := by
    apply AdjoinRoot.algHom_ext'
    · ext k
      change ν (g v (ι k)) = g v (ν (ι k))
      simp only [ν, g, lift_k]
      have he := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.map_mul
      have hh : cycloAut (-1 : (ZMod p)ˣ) * cycloAut v =
          cycloAut (K := K) v * cycloAut (-1 : (ZMod p)ˣ) := by
        unfold cycloAut
        rw [← he, ← he, mul_comm]
      exact congrArg (fun h : K ≃ₐ[ℚ] K => ι (h k)) hh
    · change ν (g v α) = g v (ν α)
      rw [ν_a, g_a, ν_R]
  have g_R (v : (ZMod p)ˣ) (a : ZMod p) :
      g v (R a) = R ((v : ZMod p)^2*a) := by
    have hpow : (g v (R a))^p = (R ((v : ZMod p)^2*a))^p := by
      rw [← map_pow, hR, hR, g_k,
        radical_map b hbmap]
    obtain ⟨j, hj⟩ := phase_roots hZ (hRn _) hpow
    have he := DFunLike.congr_fun (commuteν v) (R a)
    change ν (g v (R a)) = g v (ν (R a)) at he
    rw [ν_R, hj, map_mul, ν_R, ν_phase, mul_right_inj' (hRn _)] at he
    have hj0 : j = 0 := by
      have hh := phase_injective hZ he
      have ht : (2 : ZMod p) ≠ 0 := by
        intro h
        have hv := congrArg ZMod.val h
        change ((2 : ℕ) : ZMod p).val = (0 : ZMod p).val at hv
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2, ZMod.val_zero] at hv
        omega
      have hm : (2 : ZMod p) * j = 0 := by linear_combination -hh
      exact (mul_eq_zero.mp hm).resolve_left ht
    rw [hj, hj0, phase_zero, mul_one]
  -- The restriction to K determines v, and the image of α determines the phase.
  have embed_factor (j : L →ₐ[ℚ] ℂ) :
      ∃ v : (ZMod p)ˣ, ∃ k : ZMod p,
        i.comp ((τ k).toAlgHom.comp (g v).toAlgHom) = j := by
    letI : Algebra K ℂ := (i.comp ι).toRingHom.toAlgebra
    letI : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun q =>
      ((i.comp ι).commutes q).symm
    let v := IsCyclotomicExtension.Rat.galEquivZMod p K (j.restrictNormal' K)
    have hv (a : K) : j (ι a) = i (ι (cycloAut v a)) := by
      simp only [v, cycloAut, MulEquiv.symm_apply_apply]
      exact (j.restrictNormal_commutes K a).symm
    have hroot : (j α)^p = (i (R ((v : ZMod p)^2)))^p := by
      rw [← map_pow, ← map_pow, hα, hRv, hv]
    obtain ⟨t, ht⟩ := phase_roots (hZ.map_of_injective i.injective)
      (fun hh => hRn _ (i.injective (hh.trans (map_zero _).symm))) hroot
    let k := t / (v : ZMod p)^2
    refine ⟨v, k, ?_⟩
    apply AdjoinRoot.algHom_ext'
    · ext a
      change i (τ k (g v (ι a))) = j (ι a)
      rw [g_k, τ_k, hv]
    · change i (τ k (g v α)) = j α
      rw [g_a, τ_R, map_mul, ht]
      have hk : (v : ZMod p)^2*k = t := by
        change (v : ZMod p)^2 * (t / (v : ZMod p)^2) = t
        rw [mul_div_cancel₀ _ (pow_ne_zero _ (Units.ne_zero v))]
      rw [hk]
      simp [phase]
  letI : Normal ℚ L := normal_of_embeddings i fun j => by
    obtain ⟨v, k, h⟩ := embed_factor j
    exact ⟨τ k * g v, h⟩
  have aut_factor (σ : L ≃ₐ[ℚ] L) :
      ∃ v : (ZMod p)ˣ, ∃ k : ZMod p, σ = τ k * g v := by
    obtain ⟨v, k, h⟩ := embed_factor (i.comp σ.toAlgHom)
    exact ⟨v, k, AlgEquiv.ext fun a => i.injective (DFunLike.congr_fun h a).symm⟩
  -- The square frequencies give the degree-p orbit under the translations.
  let r (a : squareUnits p) := R (squareVal a)
  let xL := waves Z r
  have τ_x (j t : ZMod p) : τ j (xL t) = xL (j+t) := by
    simp only [xL, waves, map_sum, map_mul, r, τ_R, τ_phase, mul_assoc,
      ← phase_add hZ.pow_eq_one, ← mul_add]
  have g_x (v : (ZMod p)ˣ) (t : ZMod p) :
      g v (xL t) = xL (t / (v : ZMod p)) := by
    change g v (∑ a : squareUnits p, r a * phase Z (squareVal a*t)) = _
    rw [map_sum]
    simp only [map_mul, r, g_R, g_phase]
    change _ = ∑ a : squareUnits p, R (squareVal a) *
      phase Z (squareVal a * (t / (v : ZMod p)))
    rw [← Equiv.sum_comp (Equiv.mulLeft (squareUnit v)) (fun a : squareUnits p =>
      R (squareVal a) * phase Z (squareVal a * (t / (v : ZMod p))))]
    apply Finset.sum_congr rfl
    intro a _
    have ha : squareVal (squareUnit v * a) = (v : ZMod p)^2 * squareVal a := by
      simp [squareVal, squareUnit]
    change _ = R (squareVal (squareUnit v * a)) *
      phase Z (squareVal (squareUnit v * a) * (t / (v : ZMod p)))
    rw [ha]
    congr 2
    field_simp [Units.ne_zero v]
  have hxL : Function.Injective xL := by
    intro t s h
    have hshift (a j : ZMod p) :
        xL (a+j) = waves Z (fun u => r u * phase Z (squareVal u*a)) j := by
      simp only [xL, waves, mul_add, phase_add hZ.pow_eq_one, mul_assoc]
    have hall (j : ZMod p) :
        waves Z (fun u => r u * phase Z (squareVal u*t)) j =
        waves Z (fun u => r u * phase Z (squareVal u*s)) j := by
      rw [← hshift, ← hshift, add_comm t, add_comm s, ← τ_x, ← τ_x, h]
    have he := congrArg
      (fun y : ZMod p → L => ∑ j : ZMod p, y j * phase Z (j * (-squareVal (1 : squareUnits p))))
      (funext hall)
    change (∑ j : ZMod p, waves Z _ j * phase Z (j * (-squareVal (1 : squareUnits p)))) =
      (∑ j : ZMod p, waves Z _ j * phase Z (j * (-squareVal (1 : squareUnits p)))) at he
    rw [fourier_at_square hZ, fourier_at_square hZ] at he
    have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply phase_injective hZ
    have he' := mul_right_cancel₀ hpL he
    have hne : r 1 ≠ 0 := hRn _
    simpa [squareVal] using mul_left_cancel₀ hne he'
  let P := minpoly ℚ (xL 0)
  have hxOrbit : ∀ y : L, (∃ σ : L ≃ₐ[ℚ] L, σ (xL 0) = y) ↔ y ∈ Set.range xL := by
    intro y
    constructor
    · rintro ⟨σ, rfl⟩
      obtain ⟨v, k, rfl⟩ := aut_factor σ
      refine ⟨k, ?_⟩
      change xL k = τ k (g v (xL 0))
      rw [g_x, τ_x, zero_div, add_zero]
    · rintro ⟨t, rfl⟩
      exact ⟨τ t, by rw [τ_x, add_zero]⟩
  obtain ⟨hPdeg, hPprod⟩ := orbit_polynomial (xL 0) xL hxL hxOrbit
  -- The nonzero resolvents form the orbit of p^p A.
  let Y (a : squareUnits p) : L := (p : L)^p * ι (radical b (squareVal a))
  have hYinj : Function.Injective Y := by
    intro a c h
    obtain ⟨u, hu⟩ := a.property
    obtain ⟨v, hv⟩ := c.property
    apply squareVal_injective
    have hh := ι.injective ((mul_right_inj' (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))).mp h)
    have ha : squareVal a = (u : ZMod p)^2 := by
      simpa [squareVal] using congrArg (fun e : (ZMod p)ˣ => (e : ZMod p)) hu.symm
    have hc : squareVal c = (v : ZMod p)^2 := by
      simpa [squareVal] using congrArg (fun e : (ZMod p)ˣ => (e : ZMod p)) hv.symm
    rw [ha, hc] at hh ⊢
    exact hdistinct u v hh
  have hpfix (σ : L ≃ₐ[ℚ] L) : σ (p : L) = (p : L) := map_natCast σ p
  have g_Y (v : (ZMod p)ˣ) : g v (Y 1) = Y (squareUnit v) := by
    simp only [Y, map_mul, map_pow, hpfix, g_k, radical_map b hbmap]
    simp [squareVal, squareUnit]
  have τ_Y (k : ZMod p) (a : squareUnits p) : τ k (Y a) = Y a := by
    simp only [Y, map_mul, map_pow, hpfix, τ_k]
  have hYOrbit : ∀ y : L, (∃ σ : L ≃ₐ[ℚ] L, σ (Y 1) = y) ↔ y ∈ Set.range Y := by
    intro y
    constructor
    · rintro ⟨σ, rfl⟩
      obtain ⟨v, k, rfl⟩ := aut_factor σ
      exact ⟨squareUnit v, by change _ = τ k (g v (Y 1)); rw [g_Y, τ_Y]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨v, hv⟩ := a.property
      have ha : squareUnit v = a := Subtype.ext hv
      exact ⟨g v, (g_Y v).trans (congrArg Y ha)⟩
  let Q := minpoly ℚ (Y 1)
  obtain ⟨hQdeg, hQprod⟩ := orbit_polynomial (Y 1) Y hYinj hYOrbit
  have hQzero : Q.eval 0 ≠ 0 := by
    intro h
    have hq : aeval (0 : L) Q = 0 := by
      rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, h, map_zero]
    have he := (minpoly.eq_iff_aeval_minpoly_eq_zero (IsIntegral.of_finite ℚ (Y 1))).mpr hq
    obtain ⟨a, ha⟩ := (hYOrbit 0).mp ((Normal.minpoly_eq_iff_mem_orbit L).mp he.symm)
    exact (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
      (fun hh => hA _ (ι.injective (hh.trans (map_zero _).symm)))) ha
  have hpSolvable : Group.IsSolvable P.Gal := by
    haveI : Group.IsSolvable (K ≃ₐ[ℚ] K) :=
      Group.isSolvable_of_isSolvable_injective (IsCyclotomicExtension.Rat.galEquivZMod p K).injective
    have hprim : (primitiveRoots p K).Nonempty :=
      ⟨z, (mem_primitiveRoots hp.pos).mpr hz⟩
    letI : IsSplittingField K L f := isSplittingField_AdjoinRoot_X_pow_sub_C hprim hf
    letI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_isSplittingField_X_pow_sub_C hprim hf L
    letI : Group.IsSolvable (L ≃ₐ[ℚ] L) := isSolvable_of_isScalarTower ℚ K L
    letI : Fact ((P.map (algebraMap ℚ L)).Splits) := ⟨(inferInstance : Normal ℚ L).splits _⟩
    exact Group.isSolvable_of_surjective (Polynomial.Gal.restrict_surjective P L)
  let ζ := i Z
  let x := waves ζ (fun a => i (r a))
  have hζ : IsPrimitiveRoot ζ p := hZ.map_of_injective i.injective
  have hx (t : ZMod p) : x t = i (xL t) := by
    simp [x, xL, waves, phase, ζ]
  have hxP (t : ZMod p) : aeval (x t) P = 0 := by
    rw [hx, aeval_algHom_apply]
    have ht : xL t = τ t (xL 0) := by rw [τ_x, add_zero]
    rw [ht, aeval_algHom_apply, show aeval (xL 0) P = 0 from minpoly.aeval ℚ _,
      map_zero, map_zero]
  have hc := card_square (p := p) h2
  have hp1 : Even (p-1) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k, by omega⟩
  let S (n : (ZMod p)ˣ) : Prop := -n ∈ squareUnits p
  let e : squareUnits p ≃ {n : (ZMod p)ˣ // S n} :=
    { toFun := fun a => ⟨-(a : (ZMod p)ˣ), by simpa [S] using a.property⟩
      invFun := fun n => ⟨-n.val, n.property⟩
      left_inv := fun a => Subtype.ext (neg_neg _)
      right_inv := fun a => Subtype.ext (neg_neg _) }
  let V (n : (ZMod p)ˣ) := OMA.S_mo_151985.resolvent ζ x n
  have hVs (a : squareUnits p) : V (e a).val = i (Y a) := by
    have hr := fourier_at_square hζ (fun a => i (r a)) a
    change (∑ t : ZMod p, x t * phase ζ (t * (-squareVal a))) = _ at hr
    have hn : ((e a).val : ZMod p) = -squareVal a := by simp [e, squareVal]
    change (∑ t : ZMod p, x t * phase ζ (t * ((e a).val : ZMod p)))^p = _
    rw [hn, hr, mul_pow, ← map_pow]
    change i ((R (squareVal a))^p) * (p : ℂ)^p = i (Y a)
    have hpmap : i (p : L) = (p : ℂ) := map_natCast i p
    simp only [hR, Y, map_mul, map_pow, hpmap]
    exact mul_comm _ _
  have hVz (n : (ZMod p)ˣ) (hn : ¬S n) : V n = 0 := by
    have hna (a : squareUnits p) : squareVal a + (n : ZMod p) ≠ 0 := by
      intro he
      apply hn
      have hc' : (a : (ZMod p)ˣ) = -n := Units.ext (by
        simpa [squareVal] using eq_neg_of_add_eq_zero_left he)
      change -n ∈ squareUnits p
      rw [← hc']
      exact a.property
    change (∑ t : ZMod p, waves ζ (fun a => i (r a)) t * phase ζ (t*(n : ZMod p)))^p = 0
    rw [fourier_waves hζ]
    simp [hna, hp.ne_zero]
  refine ⟨P, Q, ζ, x, minpoly.monic (IsIntegral.of_finite ℚ _),
    minpoly.irreducible (IsIntegral.of_finite ℚ _), hPdeg.trans (ZMod.card p), hpSolvable,
    hζ, fun a b h => hxL (i.injective ((hx a).symm.trans (h.trans (hx b)))),
    hxP, minpoly.monic (IsIntegral.of_finite ℚ _),
    minpoly.irreducible (IsIntegral.of_finite ℚ _), hQdeg.trans hc, hQzero, ?_⟩
  change (∏ n : (ZMod p)ˣ, (X - C (V n))) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype S]
  have hcard : Fintype.card {n : (ZMod p)ˣ // ¬S n} = (p-1)/2 := by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr e, hc,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
    obtain ⟨k, hk⟩ := hp1
    omega
  have hprod : (∏ n : {n : (ZMod p)ˣ // ¬S n}, (X - C (V n.val))) =
      (X : ℂ[X])^((p-1)/2) := by
    have hzero (n : {n : (ZMod p)ˣ // ¬S n}) : V n.val = 0 := hVz n.val n.property
    simp [hzero, hcard]
  rw [hprod, mul_comm]
  congr 1
  rw [← Equiv.prod_comp e]
  simp_rw [hVs]
  have h := congrArg (Polynomial.map i.toRingHom) hQprod
  simpa [Polynomial.map_map, i.comp_algebraMap, Polynomial.map_prod] using h.symm
