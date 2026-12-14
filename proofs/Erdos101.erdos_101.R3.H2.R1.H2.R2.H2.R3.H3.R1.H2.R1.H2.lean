import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R1_H2_R1
import Mathlib

/-! A real irreducible plane curve that splits over the complex numbers has only singular
real points, which can be counted by intersecting the curve with a nonzero partial derivative. -/

noncomputable section

namespace OMA.Erdos101RealZeros

open EuclideanGeometry MvPolynomial
open scoped Classical

private abbrev RealPoly := MvPolynomial (Fin 2) ℝ
private abbrev ComplexPoly := MvPolynomial (Fin 2) ℂ
private abbrev complexify : RealPoly →+* ComplexPoly := MvPolynomial.map (algebraMap ℝ ℂ)
private abbrev conjugate : ComplexPoly →+* ComplexPoly := MvPolynomial.map (starRingEnd ℂ)

private lemma complexify_injective : Function.Injective complexify :=
  MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective

private lemma conjugate_complexify (P : RealPoly) : conjugate (complexify P) = complexify P := by
  have h : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ :=
    RingHom.ext fun r => Complex.conj_ofReal r
  exact (MvPolynomial.map_map _ _ _).trans (congrArg (fun f => MvPolynomial.map f P) h)

private lemma conjugate_involution (P : ComplexPoly) : conjugate (conjugate P) = P := by
  ext m
  simp only [conjugate, coeff_map, Complex.conj_conj]

private lemma exists_real_of_fixed {P : ComplexPoly} (h : conjugate P = P) :
    ∃ Q : RealPoly, complexify Q = P := by
  classical
  refine ⟨∑ m ∈ P.support, monomial m (P.coeff m).re, ?_⟩
  ext m
  rw [coeff_map, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · have hc := congrArg (coeff m) h
    rw [coeff_map] at hc
    exact Complex.conj_eq_iff_re.mp hc
  · rw [notMem_support_iff.mp hm, map_zero]

private lemma real_factorization {G : RealPoly} {A B : ComplexPoly}
    (hA : conjugate A = A) (hn : A ≠ 0) (hG : complexify G = A * B) :
    ∃ a b : RealPoly, complexify a = A ∧ complexify b = B ∧ G = a * b := by
  have he := congrArg conjugate hG
  rw [conjugate_complexify, map_mul, hA] at he
  have hB : conjugate B = B := mul_left_cancel₀ hn (he.symm.trans hG)
  obtain ⟨a, ha⟩ := exists_real_of_fixed hA
  obtain ⟨b, hb⟩ := exists_real_of_fixed hB
  refine ⟨a, b, ha, hb, complexify_injective ?_⟩
  rw [map_mul, ha, hb, hG]

private lemma complexify_not_isUnit {G : RealPoly} (hG : Irreducible G) :
    ¬ IsUnit (complexify G) := by
  intro hu
  have h := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  change (complexify G).support.sup _ = 0 at h
  rw [support_map_of_injective G (algebraMap ℝ ℂ).injective] at h
  have hC := totalDegree_eq_zero_iff_eq_C.mp (show G.totalDegree = 0 from h)
  have hc : G.coeff 0 ≠ 0 := by
    intro hz
    exact hG.ne_zero (by simpa [hz] using hC)
  exact hG.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc).map C)

private lemma normalized_factor {F : ComplexPoly} (hF : Irreducible F) :
    ∃ H : ComplexPoly, ∃ m : Fin 2 →₀ ℕ, Associated F H ∧ H.coeff m = 1 := by
  classical
  obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty (support_nonempty.mpr hF.ne_zero).ne_empty
  have hn := mem_support_iff.mp hm
  let u := Units.map (C : ℂ →+* ComplexPoly).toMonoidHom (Units.mk0 (F.coeff m) hn)⁻¹
  refine ⟨F * (u : ComplexPoly), m, ⟨u, rfl⟩, ?_⟩
  change coeff m (F * C (F.coeff m)⁻¹) = 1
  rw [mul_comm, coeff_C_mul, inv_mul_cancel₀ hn]

private lemma fixed_of_associated_conjugate {H : ComplexPoly} {m : Fin 2 →₀ ℕ}
    (hm : H.coeff m = 1) (ha : Associated H (conjugate H)) : conjugate H = H := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hc, mul_comm H] at hu
  have hcoeff := congrArg (coeff m) hu
  rw [coeff_C_mul, coeff_map, hm, mul_one, map_one] at hcoeff
  simpa [hcoeff] using hu.symm

/-- A proper irreducible factor and its conjugate account for the whole complexification. -/
private lemma conjugate_factorization (G : RealPoly) (hG : Irreducible G)
    (hs : ¬ Irreducible (complexify G)) :
    ∃ H U : ComplexPoly, IsUnit U ∧ complexify G = (H * conjugate H) * U := by
  have hn : complexify G ≠ 0 := fun h =>
    hG.ne_zero (complexify_injective (h.trans complexify.map_zero.symm))
  obtain ⟨F, hF, hd⟩ := WfDvdMonoid.exists_irreducible_factor (complexify_not_isUnit hG) hn
  obtain ⟨H, m, hassoc, hm⟩ := normalized_factor hF
  have hH := hassoc.irreducible hF
  obtain ⟨J, hJ⟩ := hassoc.symm.dvd.trans hd
  have hJunit : ¬ IsUnit J := by
    intro hu
    exact hs ((show Associated H (complexify G) from ⟨hu.unit, by simpa using hJ.symm⟩).irreducible hH)
  have hna : ¬ Associated H (conjugate H) := by
    intro ha
    obtain ⟨a, b, ha', hb', hab⟩ :=
      real_factorization (fixed_of_associated_conjugate hm ha) hH.ne_zero hJ
    rcases hG.isUnit_or_isUnit hab with hu | hu
    · exact hH.not_isUnit (ha' ▸ hu.map complexify)
    · exact hJunit (hb' ▸ hu.map complexify)
  have hconjH : Irreducible (conjugate H) :=
    (MulEquiv.irreducible_iff (MvPolynomial.mapEquiv (Fin 2) (starRingAut : RingAut ℂ))).mpr hH
  have hcd : conjugate H ∣ complexify G := by
    simpa only [conjugate_complexify] using map_dvd conjugate (show H ∣ complexify G from ⟨J, hJ⟩)
  have hdJ : conjugate H ∣ J := by
    rw [hJ] at hcd
    exact ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hconjH).dvd_mul.mp hcd).resolve_left
      (fun hh => hna (hconjH.associated_of_dvd hH hh).symm)
  obtain ⟨U, hU⟩ := hdJ
  have hGU : complexify G = (H * conjugate H) * U := by rw [hJ, hU, mul_assoc]
  have hfixed : conjugate (H * conjugate H) = H * conjugate H := by
    rw [map_mul, conjugate_involution, mul_comm]
  obtain ⟨a, b, ha, hb, hab⟩ :=
    real_factorization hfixed (mul_ne_zero hH.ne_zero hconjH.ne_zero) hGU
  have hanu : ¬ IsUnit a := by
    intro hu
    exact hH.not_isUnit (isUnit_of_mul_isUnit_left (ha ▸ hu.map complexify))
  have hbu := ((hG.isUnit_or_isUnit hab).resolve_left hanu).map complexify
  exact ⟨H, U, hb ▸ hbu, hGU⟩

private lemma real_zero_is_singular {G : RealPoly} {H U : ComplexPoly} (hU : IsUnit U)
    (hG : complexify G = (H * conjugate H) * U) {p : ℝ²}
    (hp : eval (fun i => p i) G = 0) (i : Fin 2) : eval (fun j => p j) (pderiv i G) = 0 := by
  let z : Fin 2 → ℂ := fun j => (algebraMap ℝ ℂ) (p j)
  have heval (P : RealPoly) : eval z (complexify P) = (algebraMap ℝ ℂ) (eval (fun j => p j) P) := by
    rw [eval_map, eval₂_comp]
    rfl
  have hc : eval z (conjugate H) = (starRingEnd ℂ) (eval z H) := by
    rw [eval_map, eval₂_comp]
    have hz : ⇑(starRingEnd ℂ) ∘ z = z := funext fun j => Complex.conj_ofReal (p j)
    rw [hz]
  have hzero := heval G
  rw [hp, map_zero, hG, map_mul, map_mul, hc] at hzero
  have hUzero : eval z U ≠ 0 := (hU.map (eval z)).ne_zero
  have hH : eval z H = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hUzero) with h | h
    · exact h
    · exact (starRingEnd ℂ).injective (h.trans (map_zero _).symm)
  have hconjH : eval z (conjugate H) = 0 := by rw [hc, hH, map_zero]
  have hdiff : eval z (pderiv i (complexify G)) = 0 := by
    rw [hG, pderiv_mul, pderiv_mul]
    simp [hH, hconjH]
  rw [pderiv_map, heval, ← (algebraMap ℝ ℂ).map_zero] at hdiff
  exact (algebraMap ℝ ℂ).injective hdiff

private lemma exists_nonzero_pderiv {G : RealPoly} (hG : Irreducible G) :
    ∃ i : Fin 2, pderiv i G ≠ 0 := by
  classical
  by_contra! h
  have hC : G = C (G.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    have hi : ∃ i, m i ≠ 0 := by
      by_contra! hh
      exact hm (Finsupp.ext hh)
    obtain ⟨i, hi⟩ := hi
    let s : Fin 2 →₀ ℕ := Finsupp.single i 1
    have hs : s ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hcoeff := coeff_pderiv (i := i) G (m - s)
    change coeff (m - s) (pderiv i G) = coeff ((m - s) + s) G * (_ + 1) at hcoeff
    rw [h i, coeff_zero, tsub_add_cancel_of_le hs] at hcoeff
    have hpos : (0 : ℝ) < ((m - s) i : ℝ) + 1 := by positivity
    simpa [coeff_C, Ne.symm hm] using (mul_eq_zero.mp hcoeff.symm).resolve_right hpos.ne'
  have hc : G.coeff 0 ≠ 0 := by
    intro hz
    exact hG.ne_zero (by simpa [hz] using hC)
  exact hG.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc).map C)

private lemma pderiv_degree_lt {G : RealPoly} {i : Fin 2} (h : pderiv i G ≠ 0) :
    (pderiv i G).totalDegree < G.totalDegree := by
  classical
  have hle (m : Fin 2 →₀ ℕ) (hm : m ∈ (pderiv i G).support) :
      (m.sum fun _ e => e) + 1 ≤ G.totalDegree := by
    have hc : coeff (m + Finsupp.single i 1) G ≠ 0 := by
      intro hz
      exact (mem_support_iff.mp hm) (by rw [coeff_pderiv, hz, zero_mul])
    have hd := le_totalDegree (mem_support_iff.mpr hc)
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by rfl)] at hd
  obtain ⟨m, hm⟩ := support_nonempty.mpr h
  have hdpos : 0 < G.totalDegree := by have := hle m hm; omega
  suffices hh : (pderiv i G).totalDegree ≤ G.totalDegree - 1 by omega
  apply Finset.sup_le
  intro m hm
  have := hle m hm
  omega

end OMA.Erdos101RealZeros

-- The dimension argument for affine Bézout comes from
-- Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.
namespace Erdos101CurveIntersections

open EuclideanGeometry MvPolynomial
open scoped Classical

private abbrev Poly := MvPolynomial (Fin 2) ℝ
private abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

private lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def exponentEquiv (t : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
      (Σ k : Fin (t+1), Fin (k.val+1)) where
  toFun m :=
    ⟨⟨m.val 0 + m.val 1, by have := m.property; rw [exponent_sum] at this; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val-p.2.val], by
      rw [exponent_sum]
      change p.2.val + (p.1.val - p.2.val) ≤ t
      have := p.2.isLt
      have := p.1.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change m.val 0 + m.val 1 - m.val 0 = m.val 1
      omega
  right_inv p := by
    rcases p with ⟨⟨k,hk⟩,⟨j,hj⟩⟩
    change j < k+1 at hj
    have he : j + (k-j) = k := by omega
    apply Sigma.ext
    · exact Fin.ext he
    · exact (Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl

lemma twice_dimension (t : ℕ) :
    2 * Module.finrank ℝ (V t) = (t+1)*(t+2) := by
  classical
  change 2 * Module.finrank ℝ (restrictSupport ℝ {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ t}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  change 2 * Nat.card {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} = _
  rw [Nat.card_congr (exponentEquiv t), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith only [ih]

private lemma pair_indicator {p q : ℝ²} (hne : p ≠ q) :
    ∃ F : Poly, eval (fun i => p i) F = 1 ∧ eval (fun i => q i) F = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hne (by ext i; exact h i)
  exact ⟨C ((p i-q i)⁻¹) * (X i - C (q i)), by simp [sub_ne_zero.mpr hi], by simp⟩

private lemma indicator (S : Finset ℝ²) (p : S) :
    ∃ F : Poly, ∀ q : S, eval (fun i => q.val i) F = if p = q then 1 else 0 := by
  classical
  have factors (q : {q : S // q ≠ p}) :=
    pair_indicator (p := p.val) (q := q.val.val) (fun h => q.property (Subtype.ext h.symm))
  let L := fun q => (factors q).choose
  refine ⟨∏ q, L q, ?_⟩
  intro q
  rw [map_prod]
  by_cases he : p = q
  · subst q
    simp [show ∀ q, eval (fun i => p.val i) (L q) = 1 from fun q => (factors q).choose_spec.1]
  · rw [if_neg he]
    let j : {r : S // r ≠ p} := ⟨q, Ne.symm he⟩
    have hz : eval (fun i => q.val i) (L j) = 0 := (factors j).choose_spec.2
    exact Finset.prod_eq_zero (f := fun r => eval (fun i => q.val i) (L r)) (Finset.mem_univ j) hz

private def evaluation (S : Finset ℝ²) (n : ℕ) : V n →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi (fun p => (aeval (fun i => p.val i) : Poly →ₐ[ℝ] ℝ).toLinearMap.comp (V n).subtype)

private lemma interpolation (S : Finset ℝ²) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → Function.Surjective (evaluation S n) := by
  classical
  choose Q hQ using indicator S
  refine ⟨Finset.univ.sup (fun p => (Q p).totalDegree),?_⟩
  intro n hn f
  let P (p : S) : V n := ⟨Q p, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.le_sup (f := fun p => (Q p).totalDegree) (Finset.mem_univ p)).trans hn)⟩
  have hP (p q : S) : evaluation S n (P p) q = if p = q then 1 else 0 := hQ p q
  refine ⟨∑ p : S, f p • P p, ?_⟩
  ext q
  simp [map_sum,Finset.sum_apply,hP]

def multiples (F : Poly) (s n : ℕ) (h : F.totalDegree + s ≤ n) : V s →ₗ[ℝ] V n :=
  (((Algebra.lmul ℝ Poly) F).comp (V s).subtype).codRestrict (V n) (fun Q =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul F Q.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp Q.property) _).trans h)))

private lemma multiples_injective (F : Poly) (hF : F ≠ 0) (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    Function.Injective (multiples F s n h) := by
  intro A B he
  exact Subtype.ext (mul_left_cancel₀ hF (congrArg Subtype.val he))

private lemma multiples_vanish (S : Finset ℝ²) (F : Poly)
    (hzero : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    LinearMap.range (multiples F s n h) ≤ LinearMap.ker (evaluation S n) := by
  rintro _ ⟨Q,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext p
  change eval (fun i => p.val i) (F * Q.val) = 0
  simp [hzero p p.property]

/-- The affine Bézout bound on distinct real points. The first polynomial
is irreducible and does not divide the second. No general-position or
smoothness assumptions on the points are required. -/
theorem card_common_zeros_le (S : Finset ℝ²) (F G : MvPolynomial (Fin 2) ℝ)
    (hF : Irreducible F) (hdiv : ¬ F ∣ G)
    (hzF : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (hzG : ∀ p ∈ S, eval (fun i => p i) G = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨k,hk⟩ := interpolation S
  let d := F.totalDegree
  let e := G.totalDegree
  let t := d+e+k
  have hG : G ≠ 0 := by rintro rfl; exact hdiv (dvd_zero _)
  have hp : (F*G).totalDegree + k ≤ t := by
    rw [totalDegree_mul_of_isDomain hF.ne_zero hG]
  let f := multiples F (e+k) t (by dsimp [t,d]; omega)
  let g := multiples G (d+k) t (by dsimp [t,e]; omega)
  let j := multiples (F*G) k t hp
  have hinter : LinearMap.range f ⊓ LinearMap.range g ≤ LinearMap.range j := by
    rintro P ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    have hAB : F * A.val = G * B.val := congrArg Subtype.val (hA.trans hB.symm)
    have hFB : F ∣ G * B.val := ⟨A.val,hAB.symm⟩
    obtain ⟨R,hR⟩ := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hF).dvd_mul.mp hFB).resolve_left hdiv
    have hdegR : R.totalDegree ≤ k := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hdegB := (mem_restrictTotalDegree _ _ _).mp B.property
      rw [hR,totalDegree_mul_of_isDomain hF.ne_zero hR0] at hdegB
      exact Nat.le_of_add_le_add_left hdegB
    refine ⟨⟨R,(mem_restrictTotalDegree _ _ _).mpr hdegR⟩,Subtype.ext ?_⟩
    change (F*G)*R = P.val
    calc
      _ = G * B.val := by rw [hR]; ring
      _ = _ := congrArg Subtype.val hB
  have hker : LinearMap.range f ⊔ LinearMap.range g ≤ LinearMap.ker (evaluation S t) :=
    sup_le (multiples_vanish S F hzF ..) (multiples_vanish S G hzG ..)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  have hf : Function.Injective f := multiples_injective F hF.ne_zero ..
  have hg : Function.Injective g := multiples_injective G hG ..
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg] at hsum
  have heval := (evaluation S t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hk t (by dsimp [t]; omega)), finrank_top,
    Module.finrank_pi, Fintype.card_coe] at heval
  have hint := (Submodule.finrank_mono hinter).trans (LinearMap.finrank_range_le j)
  have hsub := Submodule.finrank_mono hker
  have hdim : S.card + Module.finrank ℝ (V (e+k)) + Module.finrank ℝ (V (d+k)) ≤
      Module.finrank ℝ (V t) + Module.finrank ℝ (V k) := by omega
  change S.card ≤ d*e
  dsimp [t] at hdim
  nlinarith only [hdim,twice_dimension (e+k),twice_dimension (d+k),twice_dimension (d+e+k),
    twice_dimension k]
end Erdos101CurveIntersections

open EuclideanGeometry MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R1_H2_R1.H2 := by
  intro d G hG hdeg hsplit S hS
  obtain ⟨H, U, hu, hGU⟩ := OMA.Erdos101RealZeros.conjugate_factorization G hG hsplit
  obtain ⟨i, hi⟩ := OMA.Erdos101RealZeros.exists_nonzero_pderiv hG
  have hd := OMA.Erdos101RealZeros.pderiv_degree_lt hi
  have hn : ¬ G ∣ pderiv i G := fun h =>
    (not_le_of_gt hd) (totalDegree_le_of_dvd_of_isDomain h hi)
  have hcard := Erdos101CurveIntersections.card_common_zeros_le S G (pderiv i G) hG hn hS
    (fun p hp => OMA.Erdos101RealZeros.real_zero_is_singular hu hGU (hS p hp) i)
  simpa only [pow_two] using hcard.trans (Nat.mul_le_mul hdeg (hd.le.trans hdeg))
