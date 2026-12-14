import OMAStatements.S_mo_52352
import Mathlib

-- Problem: mo-52352
-- Upstream: https://mathoverflow.net/questions/52352
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_52352
open OMA.S_mo_52352
open Polynomial

noncomputable def raw : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * raw l

theorem rawCoeff (l : List ℤ) (k : ℕ) : (raw l).coeff k = polyCoeff l k := by
  induction l generalizing k with
  | nil => simp [raw, polyCoeff]
  | cons a l ih =>
    cases k with
    | zero => simp [raw, polyCoeff]
    | succ k => rw [raw, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, ih]; rfl

theorem stripEq {l m : List ℤ} (h : ∀ k, polyCoeff l k = polyCoeff m k) :
    stripZeros l = stripZeros m := by
  induction l generalizing m with
  | nil =>
    induction m with
    | nil => rfl
    | cons b m ih =>
      have hb : b = 0 := (h 0).symm
      have ht := ih (fun k => h (k+1))
      simp [stripZeros, hb, ← ht]
  | cons a l ih =>
    cases m with
    | nil =>
      have ha : a = 0 := h 0
      have ht := ih (m := []) (fun k => h (k+1))
      simp [stripZeros, ha, ht]
    | cons b m =>
      have hab : a = b := h 0
      have ht := ih (m := m) (fun k => h (k+1))
      simp only [stripZeros, hab, ht]

theorem rawStrip (l : List ℤ) : raw (stripZeros l) = raw l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : stripZeros l with
    | nil =>
      have ht : raw l = 0 := by rw [← ih, h]; rfl
      by_cases ha : a = 0 <;> simp [stripZeros, h, ha, raw, ht]
    | cons b m =>
      rw [h] at ih
      simp only [stripZeros, h, raw]
      rw [← ih]
      rfl

theorem stripIdem (l : List ℤ) : stripZeros (stripZeros l) = stripZeros l := by
  apply stripEq
  intro k
  rw [← rawCoeff, rawStrip, rawCoeff]

theorem rawAdd (l m : List ℤ) : raw (listAdd l m) = raw l + raw m := by
  induction l generalizing m with
  | nil => simp [listAdd, raw]
  | cons a l ih =>
    cases m with
    | nil => simp [listAdd, raw]
    | cons b m => simp only [listAdd, raw, ih, map_add]; ring

theorem rawNeg (l : List ℤ) : raw (listNeg l) = -raw l := by
  induction l with
  | nil => simp [listNeg, raw]
  | cons a l ih => simp [listNeg, raw, ih, add_comm]

theorem rawScale (a : ℤ) (l : List ℤ) : raw (listScale a l) = C a * raw l := by
  induction l with
  | nil => simp [listScale, raw]
  | cons b l ih => simp only [listScale, raw, ih, map_mul]; ring

theorem rawMul (l m : List ℤ) : raw (listMul l m) = raw l * raw m := by
  induction l with
  | nil => simp [listMul, raw]
  | cons a l ih => simp only [listMul, rawAdd, rawScale, raw, ih, map_zero, zero_add]; ring

noncomputable def pol (p : IntPoly) : Polynomial ℤ := raw p.coeffs

theorem polCoeff (p : IntPoly) (k : ℕ) : (pol p).coeff k = polyCoeff p.coeffs k :=
  rawCoeff _ _

theorem polInj : Function.Injective pol := by
  intro p q h
  have he := stripEq (l := p.coeffs) (m := q.coeffs) (fun k => by
    rw [← polCoeff p, ← polCoeff q, h])
  rw [p.isNorm, q.isNorm] at he
  cases p
  cases q
  cases he
  rfl

theorem polAdd (p q : IntPoly) : pol (intPolyRing.add p q) = pol p + pol q :=
  (rawStrip _).trans (rawAdd _ _)
theorem polMul (p q : IntPoly) : pol (intPolyRing.mul p q) = pol p * pol q :=
  (rawStrip _).trans (rawMul _ _)
theorem polNeg (p : IntPoly) : pol (intPolyRing.neg p) = -pol p :=
  (rawStrip _).trans (rawNeg _)
theorem polZero : pol intPolyRing.zero = 0 := rfl
theorem polOne : pol intPolyRing.one = 1 := by simp [pol, intPolyRing, raw]
theorem polT1 : pol polyT = X := by simp [pol, polyT, raw]
theorem polT2' : pol polyT2 = X ^ 2 := by simp [pol, polyT2, raw, pow_two]
theorem polT3' : pol polyT3 = X ^ 3 := by simp [pol, polyT3, raw, pow_succ]; ring

theorem rawSurj (p : Polynomial ℤ) : ∃ l, raw l = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨l, rfl⟩ := hp
    obtain ⟨m, rfl⟩ := hq
    exact ⟨listAdd l m, rawAdd l m⟩
  | monomial n a =>
    induction n with
    | zero => exact ⟨[a], by simp [raw]⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨0 :: l, ?_⟩
      simp [raw, hl, X_mul_monomial]

theorem polSurj : Function.Surjective pol := by
  intro p
  obtain ⟨l, hl⟩ := rawSurj p
  exact ⟨⟨stripZeros l, stripIdem l⟩, (rawStrip l).trans hl⟩

noncomputable def unpol (p : Polynomial ℤ) : IntPoly := Classical.choose (polSurj p)

theorem polUnpol (p : Polynomial ℤ) : pol (unpol p) = p := Classical.choose_spec (polSurj p)

def A : Subring (Polynomial ℤ) where
  carrier := {p | p.coeff 1 = 0}
  zero_mem' := by simp
  one_mem' := by simp [coeff_one]
  add_mem' := by intro a b ha hb; change a.coeff 1 = 0 at ha; change b.coeff 1 = 0 at hb; simp [coeff_add, ha, hb]
  neg_mem' := by intro a ha; change a.coeff 1 = 0 at ha; simp [ha]
  mul_mem' := by
    intro a b ha hb
    change a.coeff 1 = 0 at ha
    change b.coeff 1 = 0 at hb
    change (a*b).coeff 1 = 0
    simp [coeff_mul, Finset.Nat.antidiagonal_succ, ha, hb]

noncomputable def cp (x : cuspRing.Carrier) : A := ⟨pol x.val, (polCoeff _ _).trans x.property⟩

theorem cpInj : Function.Injective cp := fun _ _ h => Subtype.ext (polInj (congrArg Subtype.val h))

noncomputable def uncp (a : A) : cuspRing.Carrier :=
  ⟨unpol a.val, by rw [← polCoeff, polUnpol]; exact a.property⟩

theorem cpUncp (a : A) : cp (uncp a) = a := Subtype.ext (polUnpol _)

end OMA.Aux_mo_52352

namespace OMA.Aux_mo_52352
open OMA.S_mo_52352
open Polynomial

noncomputable def aC : ℤ →+* A :=
  C.codRestrict A (fun z => by change (C z).coeff 1 = 0; exact coeff_C_succ)

noncomputable def aPow (n : ℕ) (hn : n ≠ 1) : A :=
  ⟨X ^ n, by change (X ^ n : Polynomial ℤ).coeff 1 = 0; simp [coeff_X_pow, Ne.symm hn]⟩

noncomputable def a2 : A := aPow 2 (by decide)
noncomputable def a3 : A := aPow 3 (by decide)

theorem aRel : a2 ^ 3 = a3 ^ 2 := by
  apply Subtype.ext
  change ((X : Polynomial ℤ)^2)^3 = (X^3)^2
  ring

theorem sqCube {K : Type*} [Field K] (a b : K) (h : a^3 = b^2) :
    ∃ t : K, t^2 = a ∧ t^3 = b := by
  by_cases ha : a = 0
  · have hb : b = 0 := by rw [ha, zero_pow (by decide : 3 ≠ 0)] at h; exact sq_eq_zero_iff.mp h.symm
    exact ⟨0, by simp [ha], by simp [hb]⟩
  · have ht : (b/a)^2 = a := by
      rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 2 ha)).mpr
      rw [← h]
      ring
    refine ⟨b/a, ht, ?_⟩
    rw [pow_succ, ht]
    field_simp

theorem sqCubeUnique {K : Type*} [Field K] {s t : K}
    (h2 : s^2 = t^2) (h3 : s^3 = t^3) : s = t := by
  by_cases ht : t = 0
  · rw [ht] at h2 ⊢
    exact sq_eq_zero_iff.mp (by simpa using h2)
  · rw [show s^3 = s^2*s by ring, show t^3 = t^2*t by ring, h2] at h3
    exact mul_left_cancel₀ (pow_ne_zero 2 ht) h3

theorem mapAPow {K : Type*} [Field K] (f : A →+* K) (t : K)
    (h2 : f a2 = t^2) (h3 : f a3 = t^3) (n : ℕ) (hn : n ≠ 1) :
    f (aPow n hn) = t^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · have hh : aPow 0 hn = 1 := Subtype.ext (by simp [aPow])
      rw [hh, map_one, pow_zero]
    by_cases hn2 : n + 1 = 2
    · have hn' : n = 1 := by omega
      subst n
      exact h2
    by_cases hn3 : n + 1 = 3
    · have hn' : n = 2 := by omega
      subst n
      exact h3
    have hk : (n+1)-2 ≠ 1 := by omega
    have he : aPow (n+1) hn = a2 * aPow ((n+1)-2) hk := by
      apply Subtype.ext
      change (X : Polynomial ℤ)^(n+1) = X^2 * X^(n+1-2)
      rw [← pow_add]
      congr 1
      omega
    rw [he, map_mul, h2, ih _ (by omega) hk, ← pow_add]
    congr 1
    omega

noncomputable def aTerm (p : A) (n : ℕ) : A :=
  if hn : n = 1 then 0 else aC (p.val.coeff n) * aPow n hn

theorem aTermVal (p : A) (n : ℕ) :
    (aTerm p n).val = C (p.val.coeff n) * X^n := by
  by_cases h : n = 1
  · subst n
    have hp : p.val.coeff 1 = 0 := p.property
    simp [aTerm, hp]
  · simp only [aTerm, h, ↓reduceDIte]
    rfl

theorem aSum (p : A) : ∑ n ∈ p.val.support, aTerm p n = p := by
  apply Subtype.ext
  change A.subtype (∑ n ∈ p.val.support, aTerm p n) = p.val
  rw [map_sum]
  simp only [Subring.subtype_apply, aTermVal]
  exact p.val.as_sum_support_C_mul_X_pow.symm

theorem extendA {K : Type*} [Field K] (f : A →+* K) :
    ∃ g : Polynomial ℤ →+* K, ∀ p : A, g p.val = f p := by
  have h : f a2 ^ 3 = f a3 ^ 2 := by rw [← map_pow, ← map_pow, aRel]
  obtain ⟨t, h2, h3⟩ := sqCube _ _ h
  let g : Polynomial ℤ →+* K := eval₂RingHom (Int.castRingHom K) t
  refine ⟨g, ?_⟩
  have he : ∀ p : A, (g.comp A.subtype) p = f p := by
    intro p
    rw [← aSum p, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : n ≠ 1 := by
      intro heq
      subst n
      exact (mem_support_iff.mp hn) p.property
    rw [show aTerm p n = aC (p.val.coeff n) * aPow n hn1 by simp [aTerm, hn1]]
    rw [map_mul, map_mul, mapAPow f t h2.symm h3.symm n hn1]
    change g (C (p.val.coeff n)) * g (X^n) = f (aC (p.val.coeff n)) * t^n
    have hc (z : ℤ) : f (aC z) = (z : K) := by
      rw [show aC z = (z : A) from map_intCast aC z, map_intCast]
    rw [hc, map_pow]
    simp [g]
  exact he

theorem uniqueA {K : Type*} [Field K] (g h : Polynomial ℤ →+* K)
    (he : ∀ p : A, g p.val = h p.val) : g = h := by
  apply Polynomial.ringHom_ext
  · intro z
    rw [show C z = (z : Polynomial ℤ) from map_intCast C z, map_intCast, map_intCast]
  · apply sqCubeUnique
    · rw [← map_pow, ← map_pow]
      exact he a2
    · rw [← map_pow, ← map_pow]
      exact he a3

end OMA.Aux_mo_52352

namespace OMA.Aux_mo_52352
open OMA.S_mo_52352
open Polynomial

theorem unpolPol (p : IntPoly) : unpol (pol p) = p := polInj (polUnpol _)
theorem uncpCp (p : cuspRing.Carrier) : uncp (cp p) = p := cpInj (cpUncp _)

noncomputable instance fieldOf (F : FieldStruct) : Field F.Carrier := by
  letI : Add F.Carrier := ⟨F.add⟩
  letI : Mul F.Carrier := ⟨F.mul⟩
  letI : Zero F.Carrier := ⟨F.zero⟩
  letI : One F.Carrier := ⟨F.one⟩
  letI : Neg F.Carrier := ⟨F.neg⟩
  classical
  letI : Inv F.Carrier := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  exact Field.ofMinimalAxioms _ F.add_assoc F.zero_add F.add_left_neg F.mul_assoc F.mul_comm
    F.one_mul (by
      intro x hx
      change x ≠ F.zero at hx
      change F.mul x (if x = F.zero then F.zero else F.inv x) = F.one
      rw [if_neg hx]
      exact F.mul_inv_cancel x hx)
    (by change (if F.zero = F.zero then F.zero else F.inv F.zero) = F.zero; simp)
    F.left_distrib ⟨F.zero, F.one, F.zero_ne_one⟩

theorem cpZero : cp cuspRing.zero = 0 := Subtype.ext polZero
theorem cpOne : cp cuspRing.one = 1 := Subtype.ext polOne
theorem cpAdd (p q : cuspRing.Carrier) : cp (cuspRing.add p q) = cp p + cp q :=
  Subtype.ext (polAdd _ _)
theorem cpMul (p q : cuspRing.Carrier) : cp (cuspRing.mul p q) = cp p * cp q :=
  Subtype.ext (polMul _ _)
theorem cpNeg (p : cuspRing.Carrier) : cp (cuspRing.neg p) = -cp p :=
  Subtype.ext (polNeg _)

noncomputable def liftPhi (F : FieldStruct) (phi : OMA.S_mo_52352.RingHom cuspRing F.toCommRing) :
    A →+* F.Carrier where
  toFun p := phi.toFun (uncp p)
  map_zero' := by
    change phi.toFun (uncp 0) = F.zero
    rw [show uncp 0 = cuspRing.zero by apply cpInj; rw [cpUncp, cpZero]]
    exact phi.map_zero
  map_one' := by
    change phi.toFun (uncp 1) = F.one
    rw [show uncp 1 = cuspRing.one by apply cpInj; rw [cpUncp, cpOne]]
    exact phi.map_one
  map_add' := by
    intro p q
    change phi.toFun (uncp (p+q)) = F.add (phi.toFun (uncp p)) (phi.toFun (uncp q))
    rw [show uncp (p+q) = cuspRing.add (uncp p) (uncp q) by
      apply cpInj; rw [cpUncp, cpAdd, cpUncp, cpUncp]]
    exact phi.map_add _ _
  map_mul' := by
    intro p q
    change phi.toFun (uncp (p*q)) = F.mul (phi.toFun (uncp p)) (phi.toFun (uncp q))
    rw [show uncp (p*q) = cuspRing.mul (uncp p) (uncp q) by
      apply cpInj; rw [cpUncp, cpMul, cpUncp, cpUncp]]
    exact phi.map_mul _ _

noncomputable def liftPsi (F : FieldStruct) (psi : OMA.S_mo_52352.RingHom intPolyRing F.toCommRing) :
    Polynomial ℤ →+* F.Carrier where
  toFun p := psi.toFun (unpol p)
  map_zero' := by
    change psi.toFun (unpol 0) = F.zero
    rw [show unpol 0 = intPolyRing.zero by apply polInj; rw [polUnpol, polZero]]
    exact psi.map_zero
  map_one' := by
    change psi.toFun (unpol 1) = F.one
    rw [show unpol 1 = intPolyRing.one by apply polInj; rw [polUnpol, polOne]]
    exact psi.map_one
  map_add' := by
    intro p q
    change psi.toFun (unpol (p+q)) = F.add (psi.toFun (unpol p)) (psi.toFun (unpol q))
    rw [show unpol (p+q) = intPolyRing.add (unpol p) (unpol q) by
      apply polInj; rw [polUnpol, polAdd, polUnpol, polUnpol]]
    exact psi.map_add _ _
  map_mul' := by
    intro p q
    change psi.toFun (unpol (p*q)) = F.mul (psi.toFun (unpol p)) (psi.toFun (unpol q))
    rw [show unpol (p*q) = intPolyRing.mul (unpol p) (unpol q) by
      apply polInj; rw [polUnpol, polMul, polUnpol, polUnpol]]
    exact psi.map_mul _ _

noncomputable def lowerPsi (F : FieldStruct) (g : Polynomial ℤ →+* F.Carrier) :
    OMA.S_mo_52352.RingHom intPolyRing F.toCommRing where
  toFun p := g (pol p)
  map_zero := by change g (pol intPolyRing.zero) = 0; rw [polZero, map_zero]
  map_one := by change g (pol intPolyRing.one) = 1; rw [polOne, map_one]
  map_add := by intro p q; change IntPoly at p q; change g (pol (intPolyRing.add p q)) = g (pol p) + g (pol q); rw [polAdd, map_add]
  map_mul := by intro p q; change IntPoly at p q; change g (pol (intPolyRing.mul p q)) = g (pol p) * g (pol q); rw [polMul, map_mul]
  map_neg := by intro p; change IntPoly at p; change g (pol (intPolyRing.neg p)) = -g (pol p); rw [polNeg, map_neg]

theorem fieldExt (F : FieldStruct) (phi : OMA.S_mo_52352.RingHom cuspRing F.toCommRing) :
    ∃ psi : OMA.S_mo_52352.RingHom intPolyRing F.toCommRing,
      ∀ x : cuspRing.Carrier, psi.toFun (cuspNorm.toFun x) = phi.toFun x := by
  obtain ⟨g, hg⟩ := extendA (liftPhi F phi)
  refine ⟨lowerPsi F g, ?_⟩
  intro x
  change g ((cp x).val) = phi.toFun x
  rw [hg (cp x)]
  change phi.toFun (uncp (cp x)) = phi.toFun x
  rw [uncpCp]

theorem fieldUniq (F : FieldStruct) (phi : OMA.S_mo_52352.RingHom cuspRing F.toCommRing)
    (psi1 psi2 : OMA.S_mo_52352.RingHom intPolyRing F.toCommRing)
    (h1 : ∀ x : cuspRing.Carrier, psi1.toFun (cuspNorm.toFun x) = phi.toFun x)
    (h2 : ∀ x : cuspRing.Carrier, psi2.toFun (cuspNorm.toFun x) = phi.toFun x)
    (p : IntPoly) : psi1.toFun p = psi2.toFun p := by
  have he : liftPsi F psi1 = liftPsi F psi2 := by
    apply uniqueA
    intro a
    have hh : cuspNorm.toFun (uncp a) = unpol a.val := rfl
    change psi1.toFun (unpol a.val) = psi2.toFun (unpol a.val)
    rw [← hh, h1, h2]
  have hp := DFunLike.congr_fun he (pol p)
  change psi1.toFun (unpol (pol p)) = psi2.toFun (unpol (pol p)) at hp
  rwa [unpolPol] at hp

end OMA.Aux_mo_52352

namespace OMA.Aux_mo_52352
open OMA.S_mo_52352
open Polynomial

theorem integralP (p : IntPoly) :
    ∃ r s : cuspRing.Carrier,
      intPolyRing.add
        (intPolyRing.add (intPolyRing.mul p p) (intPolyRing.mul (cuspNorm.toFun r) p))
        (cuspNorm.toFun s) = intPolyRing.zero := by
  let L : Polynomial ℤ := C ((pol p).coeff 1) * X
  let Q : A := ⟨pol p - L, by change (pol p - L).coeff 1 = 0; simp only [L, coeff_sub, coeff_C_mul_X]; simp⟩
  let L2 : A := ⟨L^2, by
    change (L^2).coeff 1 = 0
    rw [pow_two, mul_coeff_one]
    have hh : L.coeff 0 = 0 := by simp [L]
    rw [hh, zero_mul, mul_zero, add_zero]⟩
  let r : A := -(Q+Q)
  let s : A := Q^2 - L2
  refine ⟨uncp r, uncp s, polInj ?_⟩
  have hr : pol (cuspNorm.toFun (uncp r)) = r.val := polUnpol _
  have hs : pol (cuspNorm.toFun (uncp s)) = s.val := polUnpol _
  erw [polAdd, polAdd, polMul, polMul, hr, hs, polZero]
  change pol p * pol p + -( (pol p - L) + (pol p - L)) * pol p +
    ((pol p - L)^2 - L^2) = 0
  ring

theorem noRetr (rho : OMA.S_mo_52352.RingHom intPolyRing cuspRing) :
    ¬ (∀ x : cuspRing.Carrier, rho.toFun (cuspNorm.toFun x) = x) := by
  intro hr
  let x2 : cuspRing.Carrier := ⟨polyT2, rfl⟩
  let x3 : cuspRing.Carrier := ⟨polyT3, rfl⟩
  have h2 : rho.toFun polyT2 = x2 := hr x2
  have h3 : rho.toFun polyT3 = x3 := hr x3
  have he := rho.map_mul polyT polyT2
  have hp : intPolyRing.mul polyT polyT2 = polyT3 := rfl
  rw [hp, h2, h3] at he
  have hh := congrArg cp he
  rw [cpMul] at hh
  have hv := congrArg Subtype.val hh
  change pol polyT3 = pol (rho.toFun polyT).val * pol polyT2 at hv
  rw [polT3', polT2'] at hv
  have heq : pol (rho.toFun polyT).val = X := by
    apply mul_right_cancel₀ (pow_ne_zero 2 X_ne_zero)
    rw [← hv]
    ring
  have hcoef : (pol (rho.toFun polyT).val).coeff 1 = 0 := (polCoeff _ _).trans (rho.toFun polyT).property
  rw [heq, coeff_X_one] at hcoef
  norm_num at hcoef

theorem evalRaw (l : List ℤ) (c : ℤ) : (raw l).eval c = listEvalZ c l := by
  induction l with
  | nil => simp [raw, listEvalZ]
  | cons a l ih => simp [raw, listEvalZ, ih]

theorem noBeta (beta : OMA.S_mo_52352.RingHom intPolyRing cuspRing) :
    ¬ (∀ c : Int, polyEvalZ (cuspNorm.toFun (beta.toFun polyT)) c = c) := by
  intro hb
  have he : pol (beta.toFun polyT).val = X := by
    apply Polynomial.funext
    intro c
    change (raw (beta.toFun polyT).val.coeffs).eval c = X.eval c
    rw [evalRaw, eval_X]
    exact hb c
  have hc : (pol (beta.toFun polyT).val).coeff 1 = 0 := (polCoeff _ _).trans (beta.toFun polyT).property
  rw [he, coeff_X_one] at hc
  norm_num at hc

theorem factor (R : OMA.S_mo_52352.CommRing) (f_tilde : OMA.S_mo_52352.RingHom R intPolyRing) :
    ((∃ f : OMA.S_mo_52352.RingHom R cuspRing,
         ∀ r : R.Carrier, cuspNorm.toFun (f.toFun r) = f_tilde.toFun r) ↔
       (∀ r : R.Carrier, polyCoeff (f_tilde.toFun r).coeffs 1 = 0)) ∧
      (∀ f1 f2 : OMA.S_mo_52352.RingHom R cuspRing,
        (∀ r : R.Carrier, cuspNorm.toFun (f1.toFun r) = f_tilde.toFun r) →
        (∀ r : R.Carrier, cuspNorm.toFun (f2.toFun r) = f_tilde.toFun r) →
        ∀ r : R.Carrier, f1.toFun r = f2.toFun r) := by
  constructor
  · constructor
    · rintro ⟨f, hf⟩ r
      rw [← hf r]
      exact (f.toFun r).property
    · intro h
      let f : OMA.S_mo_52352.RingHom R cuspRing :=
        { toFun := fun r => ⟨f_tilde.toFun r, h r⟩
          map_zero := Subtype.ext f_tilde.map_zero
          map_one := Subtype.ext f_tilde.map_one
          map_add := fun x y => Subtype.ext (f_tilde.map_add x y)
          map_mul := fun x y => Subtype.ext (f_tilde.map_mul x y)
          map_neg := fun x => Subtype.ext (f_tilde.map_neg x) }
      exact ⟨f, fun _ => rfl⟩
  · intro f1 f2 h1 h2 r
    exact Subtype.ext ((h1 r).trans (h2 r).symm)

end OMA.Aux_mo_52352

open OMA.S_mo_52352 OMA.Aux_mo_52352 in
theorem OMA.solution : type_of% @OMA.S_mo_52352.main := by
  refine ⟨⟨?_, integralP⟩, ?_, ⟨noRetr, noBeta⟩, factor⟩
  · refine ⟨?_, rfl, rfl, rfl, rfl, by decide⟩
    intro h
    have hh := congrArg IntPoly.coeffs h
    cases hh
  · intro F phi
    exact ⟨fieldExt F phi, fieldUniq F phi⟩
