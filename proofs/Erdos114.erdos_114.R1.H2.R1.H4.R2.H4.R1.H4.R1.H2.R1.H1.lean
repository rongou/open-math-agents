import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.lean (LTS b8d53f3). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8d53f31c5dbe2b5e8a3663e58b2261549ee310a/proofs/Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.lean (via LTS Wiki)

/-!
Proof of `Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1`: the disk Crofton
(area) formula for the sampled slice count.

For `0 ≤ l ≤ k` the map `Phi l z = θ_l(z) + i Im(e^{-i θ_l(z)} z)`, with
`θ_l(z) = (l π - arg P(z)) / k`, is strictly differentiable where `P(z)` lies in the slit plane,
with Jacobian determinant `-(1/k) Im(e^{i θ_l} P'/P)`. A countable injective cover from the
inverse function theorem plus Mathlib's injective change of variables gives the area formula
with multiplicity. The fibres of the `Phi l` over `θ + i h` are exactly the zeros on the line,
and the set where `Im P = 0` is null, so the sum of the Jacobians is the stated integrand.
-/

open MeasureTheory Set Metric Topology Polynomial Real
open scoped ENNReal

namespace Erdos114CroftonDisk

theorem det_complex (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI]

theorem im_exp_mul (t : ℝ) (w : ℂ) :
    (Complex.exp (t * Complex.I) * w).im = ‖w‖ * Real.sin (t + Complex.arg w) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [show Complex.exp (t * Complex.I) * (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) =
      (‖w‖ : ℂ) * Complex.exp ((t + Complex.arg w : ℝ) * Complex.I) by
    push_cast
    rw [add_mul, Complex.exp_add]
    ring]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem volume_im_eq_zero : volume {y : ℂ | y.im = 0} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (s := (univ : Set ℝ) ×ˢ ({0} : Set ℝ)) (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet
  have hpre : Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) =
      {y : ℂ | y.im = 0} := by
    ext y
    simp [Complex.measurableEquivRealProd]
  rw [hpre] at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem poly_facts {n k : ℕ} (hkn : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n)
    {ξ : Fin (n - k) → ℂ}
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).roots) :
    (∀ z, (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval z =
      ∏ i, (z - ξ i)) ∧
    (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).derivative ≠ 0 ∧
    (∀ z, (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval z ≠ 0 →
      (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).derivative.eval z /
        (C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)).eval z =
        ∑ i, (z - ξ i)⁻¹) := by
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  have hkle : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkle).ne'
  have htop : (Polynomial.derivative^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hkle, ← hdG, hG.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hdeg : P.natDegree = n - k := by
    dsimp [P]
    rw [natDegree_C_mul (inv_ne_zero hdf_ne)]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa [hdG] using natDegree_iterate_derivative G k
    · rw [htop]; exact hdf_ne
  have hmonic : P.Monic := by
    change P.leadingCoeff = 1
    rw [← coeff_natDegree, hdeg]
    dsimp [P]
    rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf_ne]
  have hcard : P.roots.card = n - k := by
    rw [← hdeg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hprod : (P.roots.map fun a => X - C a).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hcard, hdeg])
  refine ⟨fun z => ?_, ?_, fun z hz => ?_⟩
  · rw [← hprod, eval_multiset_prod, Multiset.map_map, ← hξ]
    simp [List.map_ofFn, List.prod_ofFn]
  · intro h0
    have := derivative_eq_zero.1 h0
    omega
  · rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hz, ← hξ]
    simp [List.map_ofFn, List.sum_ofFn]


noncomputable def ang (Q : ℂ → ℂ) (k l : ℕ) (z : ℂ) : ℝ :=
  ((l : ℝ) * π - Complex.arg (Q z)) / k

noncomputable def Phi (Q : ℂ → ℂ) (k l : ℕ) (z : ℂ) : ℂ :=
  (ang Q k l z : ℂ) +
    ((Complex.exp (-(ang Q k l z : ℂ) * Complex.I) * z).im : ℂ) * Complex.I

def U (Q : ℂ → ℂ) (k l : ℕ) : Set ℂ :=
  Q ⁻¹' (Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo ((l : ℝ) * π - k * π) ((l : ℝ) * π))

theorem re_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

theorem im_mk (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

theorem Phi_eq_iff {Q : ℂ → ℂ} {k l : ℕ} {z : ℂ} {θ h : ℝ} :
    Phi Q k l z = (θ : ℂ) + (h : ℂ) * Complex.I ↔
      ang Q k l z = θ ∧ (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h := by
  constructor
  · intro H
    have h1 := congrArg Complex.re H
    have h2 := congrArg Complex.im H
    simp only [Phi, re_mk, im_mk] at h1 h2
    refine ⟨h1, ?_⟩
    rw [← h1]
    exact h2
  · rintro ⟨h1, h2⟩
    simp only [Phi, h1, h2]

theorem fibre_disjoint {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) (p : ℂ) {l l' : ℕ} (hll : l ≠ l') :
    Disjoint (Phi Q k l ⁻¹' {p}) (Phi Q k l' ⁻¹' {p}) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have H := congrArg Complex.re ((show Phi Q k l z = p from h1).trans
    (show Phi Q k l' z = p from h2).symm)
  simp only [Phi, re_mk, ang] at H
  have H2 := (div_left_inj' hkpos.ne').1 H
  have H3 : (l : ℝ) * π = l' * π := by linarith
  have H4 : (l : ℝ) = l' := mul_right_cancel₀ pi_ne_zero H3
  exact hll (by exact_mod_cast H4)

theorem encard_biUnion_range {α : Type*} (A : ℕ → Set α)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (N : ℕ) :
    (((⋃ l ∈ Finset.range N, A l).encard : ℕ∞) : ℝ≥0∞) =
      ∑ l ∈ Finset.range N, (((A l).encard : ℕ∞) : ℝ≥0∞) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.range_add_one, Finset.set_biUnion_insert, union_comm,
      encard_union_eq, ENat.toENNReal_add]
    exact Set.disjoint_iUnion₂_left.2 fun l hl => hd l N (by
      rw [Finset.mem_range] at hl
      omega)

theorem mem_fibre_iff {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) {T θ h : ℝ} (hθ : θ ∈ Ioo 0 π)
    (hs : Real.sin (k * θ) ≠ 0)
    (hzero : ∀ z, Q z = 0 → (Complex.exp (-(θ : ℂ) * Complex.I) * z).im ≠ h) (z : ℂ) :
    (z ∈ closedBall (0 : ℂ) T ∧ (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) * Q z).im = 0 ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h) ↔
    ∃ l ∈ Finset.range (k + 1), z ∈ Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I} ∩
      (closedBall (0 : ℂ) T ∩ U Q k l) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  · rintro ⟨hzb, hzq, hzh⟩
    have hQ0 : Q z ≠ 0 := fun h0 => hzero z h0 hzh
    have him := im_exp_mul ((k : ℝ) * θ) (Q z)
    rw [hzq] at him
    have hsin : Real.sin ((k : ℝ) * θ + Complex.arg (Q z)) = 0 := by
      have hn : ‖Q z‖ ≠ 0 := norm_ne_zero_iff.2 hQ0
      rcases mul_eq_zero.1 him.symm with h' | h'
      · exact absurd h' hn
      · exact h'
    have hslit : Q z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun hpi => ?_, hQ0⟩
      rw [hpi, Real.sin_add_pi] at hsin
      exact hs (neg_eq_zero.1 hsin)
    have hlt : Complex.arg (Q z) < π :=
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hslit).1
    have hgt := Complex.neg_pi_lt_arg (Q z)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
    have hkθ0 : 0 < (k : ℝ) * θ := mul_pos hkpos hθ.1
    have hkθ1 : (k : ℝ) * θ < k * π := mul_lt_mul_of_pos_left hθ.2 hkpos
    have hn0 : (0 : ℤ) ≤ n := by
      have h1 : (-1 : ℝ) < n := by
        by_contra hc
        rw [not_lt] at hc
        have : (n : ℝ) * π ≤ -1 * π := mul_le_mul_of_nonneg_right hc pi_pos.le
        linarith
      have h2 : (-1 : ℤ) < n := by exact_mod_cast h1
      omega
    have hnk : n ≤ (k : ℤ) := by
      have h1 : (n : ℝ) < k + 1 := by
        by_contra hc
        rw [not_lt] at hc
        have : ((k : ℝ) + 1) * π ≤ n * π := mul_le_mul_of_nonneg_right hc pi_pos.le
        nlinarith
      have h2 : n < (k : ℤ) + 1 := by exact_mod_cast h1
      omega
    have hl : ((n.toNat : ℕ) : ℝ) = n := by
      have := Int.toNat_of_nonneg hn0
      exact_mod_cast this
    refine ⟨n.toNat, Finset.mem_range.2 (by omega), ?_, hzb, hslit, ?_, ?_⟩
    · show Phi Q k n.toNat z = _
      rw [Phi_eq_iff]
      refine ⟨?_, hzh⟩
      rw [ang, hl, div_eq_iff hkpos.ne']
      have := mul_comm θ (k : ℝ)
      linarith
    · rw [hl]
      linarith
    · rw [hl]
      linarith
  · rintro ⟨l, -, hΦ, hzb, -, -, -⟩
    obtain ⟨hang, hh⟩ := Phi_eq_iff.1 hΦ
    refine ⟨hzb, ?_, hh⟩
    rw [im_exp_mul]
    have : (k : ℝ) * θ + Complex.arg (Q z) = l * π := by
      rw [← hang, ang]
      field_simp
      ring
    rw [this, Real.sin_nat_mul_pi, mul_zero]

theorem line_count {Q : ℂ → ℂ} {k : ℕ} (hk : 0 < k) {T θ h : ℝ} (hT : 0 ≤ T)
    (hθ : θ ∈ Ioo 0 π) (hs : Real.sin (k * θ) ≠ 0)
    (hzero : ∀ z, Q z = 0 → (Complex.exp (-(θ : ℂ) * Complex.I) * z).im ≠ h)
    (hfin : ∑ l ∈ Finset.range (k + 1), ((((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
      (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) < ⊤) :
    ENNReal.ofReal (({x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
      Q (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
        x ^ 2 + h ^ 2 ≤ T ^ 2}).ncard : ℝ) =
      ∑ l ∈ Finset.range (k + 1), ((((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
        (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) := by
  set A : ℕ → Set ℂ := fun l => (Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I}) ∩
    (closedBall (0 : ℂ) T ∩ U Q k l) with hA
  set Y : Set ℂ := {z : ℂ | z ∈ closedBall (0 : ℂ) T ∧
    (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) * Q z).im = 0 ∧
      (Complex.exp (-(θ : ℂ) * Complex.I) * z).im = h} with hYdef
  have hY : Y = ⋃ l ∈ Finset.range (k + 1), A l := by
    ext z
    simp only [mem_iUnion, exists_prop]
    exact mem_fibre_iff hk hθ hs hzero z
  have hYe : ((Y.encard : ℕ∞) : ℝ≥0∞) = ∑ l ∈ Finset.range (k + 1), (((A l).encard : ℕ∞) : ℝ≥0∞) := by
    rw [hY]
    exact encard_biUnion_range A (fun i j hij =>
      (fibre_disjoint hk _ hij).mono inter_subset_left inter_subset_left) (k + 1)
  have hYfin : Y.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    rw [hinf.encard_eq, ENat.toENNReal_top] at hYe
    rw [← hYe] at hfin
    exact lt_irrefl _ hfin
  have hexp1 : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
    intro t
    rw [← Complex.exp_add, show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have hnorm : ∀ t : ℝ, ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
    intro t
    rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsq : ∀ x : ℝ, ‖(x : ℂ) + (h : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + h ^ 2 := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hk' : Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  let φ : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1 := mul_left_cancel₀ (Complex.exp_ne_zero _) hxy
    have h2 := congrArg Complex.re h1
    simpa using h2
  have himg : φ '' {x : ℝ | (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
      Q (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
        x ^ 2 + h ^ 2 ≤ T ^ 2} = Y := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have := hsq x
        nlinarith [norm_nonneg ((x : ℂ) + (h : ℂ) * Complex.I)]
      · rw [← hk']
        exact hx1
      · simp only [φ]
        rw [← mul_assoc, mul_comm (Complex.exp (-(θ : ℂ) * Complex.I)), hexp1, one_mul]
        simp
    · rintro ⟨hzb, hzq, hzh⟩
      set w := Complex.exp (-(θ : ℂ) * Complex.I) * z with hwdef
      have hw : (w.re : ℂ) + (h : ℂ) * Complex.I = w := by
        rw [← hzh]
        exact Complex.re_add_im w
      have hφ : φ w.re = z := by
        simp only [φ]
        rw [hw, hwdef, ← mul_assoc, hexp1, one_mul]
      refine ⟨w.re, ⟨?_, ?_⟩, hφ⟩
      · change (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) * Q (φ w.re)).im = 0
        rw [hφ, hk']
        exact hzq
      · rw [← hsq, hw, hwdef, norm_mul, hnorm, one_mul]
        rw [mem_closedBall_zero_iff] at hzb
        exact pow_le_pow_left₀ (norm_nonneg _) hzb 2
  rw [← ncard_image_of_injective _ hinj, himg, ENNReal.ofReal_natCast, ← ENat.toENNReal_coe,
    hYfin.cast_ncard_eq, hYe]


theorem hasStrictFDerivAt_Phi {Q Q' : ℂ → ℂ} {k : ℕ} (l : ℕ) {z : ℂ}
    (hQ : HasStrictDerivAt Q (Q' z) z) (hz : Q z ∈ Complex.slitPlane) :
    ∃ D : ℂ →L[ℝ] ℂ, HasStrictFDerivAt (Phi Q k l) D z ∧
      D.det = -(1 / (k : ℝ)) *
        (Complex.exp ((ang Q k l z : ℂ) * Complex.I) * (Q' z / Q z)).im := by
  have hA := ((hQ.clog hz).hasStrictFDerivAt).restrictScalars ℝ
  have hθ0 := (Complex.imCLM.hasStrictFDerivAt.comp z hA)
  have hθ1 := (hθ0.const_mul (-(1 / (k : ℝ)))).const_add ((l : ℝ) * π / k)
  have hfun : ang Q k l = fun z => (l : ℝ) * π / k + -(1 / (k : ℝ)) * (Complex.log (Q z)).im := by
    funext w
    simp only [ang, Complex.log_im]
    ring
  have hθ : HasStrictFDerivAt (ang Q k l) (-(1 / (k : ℝ)) • (Complex.imCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (Q' z / Q z)).restrictScalars ℝ))) z := by
    rw [hfun]
    exact hθ1
  have hc := Complex.ofRealCLM.hasStrictFDerivAt.comp z hθ
  have he := ((hc.neg).mul_const Complex.I).cexp
  have hm := he.mul (hasStrictFDerivAt_id z)
  have hh := Complex.ofRealCLM.hasStrictFDerivAt.comp z (Complex.imCLM.hasStrictFDerivAt.comp z hm)
  have hΦ := hc.add (hh.mul_const Complex.I)
  refine ⟨_, hΦ, ?_⟩
  rw [det_complex]
  have e3 : Complex.exp (-((ang Q k l z : ℂ) * Complex.I)) = ⟨Real.cos (ang Q k l z), -Real.sin (ang Q k l z)⟩ := by
    have : -((ang Q k l z : ℂ) * Complex.I) = ((-ang Q k l z : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have e3b : Complex.exp (-(ang Q k l z : ℂ) * Complex.I) = ⟨Real.cos (ang Q k l z), -Real.sin (ang Q k l z)⟩ := by
    rw [neg_mul, e3]
  have e2 : Complex.exp ((ang Q k l z : ℂ) * Complex.I) = ⟨Real.cos (ang Q k l z), Real.sin (ang Q k l z)⟩ := by
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
  simp [Complex.mul_re, Complex.mul_im, e2, e3, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring


theorem area_formula {f : ℂ → ℂ} {f' : ℂ → ℂ →L[ℝ] ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hst : ∀ x ∈ s, (f' x).det ≠ 0 → HasStrictFDerivAt f (f' x) x) :
    ∃ g : ℂ → ℝ≥0∞, Measurable g ∧ (∀ᵐ y, g y = ((f ⁻¹' {y} ∩ s).encard : ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℂ
  have hbne : b.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hb.sUnion_eq
    rw [h, sUnion_empty] at this
    exact (empty_ne_univ this)
  obtain ⟨e, rfl⟩ := hbc.exists_eq_range hbne
  classical
  let W : ℕ → Set ℂ := fun n => if InjOn f (s ∩ e n) then e n else ∅
  let D := disjointed W
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    simp only [W]
    split_ifs
    · exact (hb.isOpen (mem_range_self n)).measurableSet
    · exact MeasurableSet.empty
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hWm
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed W
  have inj : ∀ n, InjOn f (s ∩ D n) := by
    intro n
    have hsub : D n ⊆ W n := disjointed_subset W n
    simp only [W] at hsub
    split_ifs at hsub with h
    · exact h.mono (inter_subset_inter_right _ hsub)
    · rw [subset_empty_iff] at hsub
      rw [hsub, inter_empty]
      exact injOn_empty f
  have cover : ∀ x ∈ s, (f' x).det ≠ 0 → x ∈ ⋃ n, D n := by
    intro x hx hdet
    rw [iUnion_disjointed]
    let L := LinearMap.equivOfDetNeZero (f' x : ℂ →ₗ[ℝ] ℂ) hdet
    let Lc : ℂ ≃L[ℝ] ℂ := L.toContinuousLinearEquiv
    have hL : (Lc : ℂ →L[ℝ] ℂ) = f' x := by
      ext v
      rfl
    have hst' : HasStrictFDerivAt f (Lc : ℂ →L[ℝ] ℂ) x := hL ▸ hst x hx hdet
    obtain ⟨v, ⟨n, rfl⟩, hxv, hvs⟩ := hb.exists_subset_of_mem_open
      hst'.mem_toOpenPartialHomeomorph_source (hst'.toOpenPartialHomeomorph f).open_source
    have hinj : InjOn f (s ∩ e n) := by
      have := (hst'.toOpenPartialHomeomorph f).injOn
      rw [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
      exact this.mono (inter_subset_right.trans hvs)
    refine mem_iUnion.2 ⟨n, ?_⟩
    simp only [W, if_pos hinj]
    exact hxv
  let s0 := s \ ⋃ n, D n
  have hs0 : ∀ x ∈ s0, (f' x).det = 0 := by
    intro x hx
    by_contra h
    exact hx.2 (cover x hx.1 h)
  have hnull : volume (f '' s0) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hd x hx.1).mono sdiff_subset) hs0
  have himm : ∀ n, MeasurableSet (f '' (s ∩ D n)) := fun n =>
    measurable_image_of_fderivWithin (hs.inter (hDm n))
      (fun x hx => (hd x hx.1).mono inter_subset_left) (inj n)
  refine ⟨fun y => ∑' n, (f '' (s ∩ D n)).indicator 1 y, ?_, ?_, ?_⟩
  · exact Measurable.tsum fun n => measurable_one.indicator (himm n)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
    have hpiece : ∀ n, ((f ⁻¹' {y} ∩ (s ∩ D n)).encard : ℝ≥0∞) =
        (f '' (s ∩ D n)).indicator 1 y := by
      intro n
      by_cases hyn : y ∈ f '' (s ∩ D n)
      · obtain ⟨x, hx, rfl⟩ := hyn
        have : f ⁻¹' {f x} ∩ (s ∩ D n) = {x} := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨hz, hzs⟩
            exact inj n hzs hx hz
          · rintro rfl
            exact ⟨rfl, hx⟩
        rw [this, indicator_of_mem (mem_image_of_mem f hx)]
        simp
      · have : f ⁻¹' {y} ∩ (s ∩ D n) = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]
          intro hz hzs hzD
          exact hyn ⟨z, ⟨hzs, hzD⟩, hz⟩
        rw [this, indicator_of_notMem hyn]
        simp
    have hfin : ∀ n, (f ⁻¹' {y} ∩ (s ∩ D n)).Finite := by
      intro n
      refine Set.Subsingleton.finite ?_
      intro a ha c hc
      exact inj n ha.2 hc.2 (ha.1.trans hc.1.symm)
    have hU : f ⁻¹' {y} ∩ s = ⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · rintro ⟨hxy, hxs⟩
        by_cases hx : x ∈ ⋃ n, D n
        · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
          exact ⟨n, hxy, hxs, hn⟩
        · exact absurd ⟨x, ⟨hxs, hx⟩, hxy⟩ hy
      · rintro ⟨n, hxy, hxs, -⟩
        exact ⟨hxy, hxs⟩
    have hUm : MeasurableSet (⋃ n, (f ⁻¹' {y} ∩ (s ∩ D n))) :=
      MeasurableSet.iUnion fun n => (hfin n).measurableSet
    rw [hU, ← Measure.count_apply hUm, measure_iUnion _ fun n => (hfin n).measurableSet]
    · refine tsum_congr fun n => ?_
      rw [Measure.count_apply (hfin n).measurableSet, hpiece]
    · intro i j hij
      exact (hDd hij).mono (fun z hz => hz.2.2) (fun z hz => hz.2.2)
  · rw [lintegral_tsum fun n => (measurable_one.indicator (himm n)).aemeasurable]
    simp_rw [lintegral_indicator_one (himm _)]
    rw [← lintegral_inter_add_sdiff _ s (MeasurableSet.iUnion hDm)]
    have h0 : ∫⁻ x in s \ ⋃ n, D n, ENNReal.ofReal |(f' x).det| = 0 := by
      rw [setLIntegral_congr_fun (hs.diff (MeasurableSet.iUnion hDm))
        (g := fun _ => 0) (fun x hx => by simp [hs0 x hx])]
      simp
    rw [h0, add_zero, inter_iUnion, lintegral_iUnion (fun n => hs.inter (hDm n))]
    · refine tsum_congr fun n => ?_
      rw [lintegral_abs_det_fderiv_eq_addHaar_image volume (hs.inter (hDm n))
        (fun x hx => (hd x hx.1).mono inter_subset_left) (inj n)]
    · intro i j hij
      exact (hDd hij).mono inter_subset_right inter_subset_right



theorem null_im {Q Q' : ℂ → ℂ} (hQ : ∀ z, HasStrictDerivAt Q (Q' z) z) (hQ'c : Continuous Q')
    (hQ'fin : {z | Q' z = 0}.Countable) : volume {z | (Q z).im = 0} = 0 := by
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQ z).hasDerivAt.continuousAt
  have hs : MeasurableSet {z | (Q z).im = 0} :=
    (isClosed_eq (Complex.continuous_im.comp hQc) continuous_const).measurableSet
  have hd : ∀ x, HasStrictFDerivAt Q
      ((ContinuousLinearMap.toSpanSingleton ℂ (Q' x)).restrictScalars ℝ) x := fun x =>
    (hQ x).hasStrictFDerivAt.restrictScalars ℝ
  obtain ⟨g, -, hgae, hgint⟩ := area_formula hs
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) (fun x _ _ => hd x)
  have hg0 : ∀ᵐ y, g y = 0 := by
    filter_upwards [hgae, measure_eq_zero_iff_ae_notMem.1 volume_im_eq_zero] with y h1 h2
    rw [h1]
    have : Q ⁻¹' {y} ∩ {z | (Q z).im = 0} = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_and]
      intro hz him
      exact h2 (by rw [← hz]; exact him)
    rw [this]
    simp
  have hdet : ∀ x, ((ContinuousLinearMap.toSpanSingleton ℂ (Q' x)).restrictScalars ℝ).det =
      Complex.normSq (Q' x) := by
    intro x
    rw [det_complex]
    simp [Complex.normSq_apply]
  have h0 : ∫⁻ x in {z | (Q z).im = 0}, ENNReal.ofReal |Complex.normSq (Q' x)| = 0 := by
    simp_rw [← hdet]
    rw [← hgint, lintegral_congr_ae hg0, lintegral_zero]
  have hmeas : Measurable fun x => ENNReal.ofReal |Complex.normSq (Q' x)| :=
    ENNReal.measurable_ofReal.comp
      ((Complex.continuous_normSq.comp hQ'c).abs.measurable)
  rw [lintegral_eq_zero_iff hmeas, Filter.EventuallyEq, ae_restrict_iff' hs] at h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0, hQ'fin.ae_notMem volume] with x hx1 hx2 hx3
  have := hx1 hx3
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff,
    Complex.normSq_eq_zero] at this
  exact hx2 this

theorem lintegral_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal ‖z‖⁻¹ = ENNReal.ofReal (2 * π * T) := by
  rw [← lintegral_indicator measurableSet_closedBall, ← Complex.lintegral_comp_polarCoord_symm]
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        (Metric.closedBall (0 : ℂ) T).indicator (fun z => ENNReal.ofReal ‖z‖⁻¹)
          (Complex.polarCoord.symm p))
      ((Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π).indicator fun _ => (1 : ℝ≥0∞))
      polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : (0 : ℝ) < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
    dsimp only
    by_cases hle : r ≤ T
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∈ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∈ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := ⟨⟨hr0, hle⟩, hθ⟩
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne', ENNReal.ofReal_one]
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∉ Metric.closedBall (0 : ℂ) T := by
        rw [Metric.mem_closedBall, dist_zero_right, hnorm]
        exact hle
      have hmem2 : (r, θ) ∉ Set.Ioc (0 : ℝ) T ×ˢ Set.Ioo (-π) π := fun h => hle h.1.2
      rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2, smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
    setLIntegral_indicator hmeas, setLIntegral_one, Set.inter_eq_left.mpr hsub,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
    sub_zero, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul hT, mul_comm]

theorem integrableOn_inv_norm_closedBall {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume := by
  refine ⟨continuous_norm.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : ∫⁻ z in Metric.closedBall (0 : ℂ) T, ‖‖z‖⁻¹‖ₑ =
      ∫⁻ z in Metric.closedBall (0 : ℂ) T, ENNReal.ofReal ‖z‖⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg z))]
  rw [hcongr, lintegral_inv_norm_closedBall hT]
  exact ENNReal.ofReal_lt_top

theorem integrableOn_inv_norm_sub_closedBall (a : ℂ) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun z : ℂ => ‖(z - a)⁻¹‖) (Metric.closedBall (0 : ℂ) T) volume := by
  have htrans : IntegrableOn (fun z : ℂ => ‖z - a‖⁻¹) (Metric.closedBall (0 : ℂ) T) volume ↔
      IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (Metric.closedBall (-a) T) volume := by
    have hmp := measurePreserving_sub_right (volume : Measure ℂ) a
    have hpre : (fun z : ℂ => z - a) ⁻¹' Metric.closedBall (-a) T =
        Metric.closedBall (0 : ℂ) T := by
      ext z
      simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel]
    have h := hmp.integrableOn_comp_preimage (Homeomorph.subRight a).measurableEmbedding
      (s := Metric.closedBall (-a) T) (f := fun w : ℂ => ‖w‖⁻¹)
    rw [hpre] at h
    exact h
  simp_rw [norm_inv]
  rw [htrans]
  set S₁ : Set ℂ := Metric.closedBall (-a) T
  set S₂ : Set ℂ := Metric.closedBall (0 : ℂ) T
  have hunion : S₁ = (S₁ ∩ S₂) ∪ (S₁ \ S₂) := (Set.inter_union_sdiff S₁ S₂).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_inv_norm_closedBall hT.le).mono_set Set.inter_subset_right
  · have hfin : volume (S₁ \ S₂) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_closedBall_lt_top
    refine (integrableOn_const (C := T⁻¹) hfin.ne).mono'
      continuous_norm.measurable.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)]
      with w hw
    have hgt : T < ‖w‖ := by
      have hnot : ¬ ‖w‖ ≤ T := by
        simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hw.2
      exact lt_of_not_ge hnot
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
    exact inv_anti₀ hT hgt.le

theorem ang_mem {Q : ℂ → ℂ} {k l : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ∈ U Q k l) :
    ang Q k l z ∈ Ioo 0 π := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨-, h1, h2⟩ := hz
  constructor
  · rw [ang]
    apply div_pos _ hkpos
    linarith
  · rw [ang, div_lt_iff₀ hkpos]
    linarith

theorem rhs_sum {k : ℕ} (a : ℝ) (ha1 : -π < a) (ha2 : a < π) (ha0 : a ≠ 0)
    (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) (hper : f k = f 0) (ind : ℕ → ℝ≥0∞)
    (hind : ∀ l, ind l =
      if a ∈ Ioo ((l : ℝ) * π - k * π) ((l : ℝ) * π) then ENNReal.ofReal (f l) else 0) :
    ∑ l ∈ Finset.range (k + 1), ind l = ENNReal.ofReal (∑ l ∈ Finset.range k, f l) := by
  rw [Finset.sum_congr rfl fun l _ => hind l, ENNReal.ofReal_sum_of_nonneg fun l _ => hf l]
  have hpi := pi_pos
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · rw [Finset.sum_range_succ, if_neg (fun h => by
      have := h.1
      linarith), add_zero]
    refine Finset.sum_congr rfl fun l hl => if_pos ⟨?_, ?_⟩
    · have hl' : (l : ℝ) + 1 ≤ k := by
        have := Finset.mem_range.1 hl
        exact_mod_cast this
      nlinarith
    · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith
  · rw [Finset.sum_range_succ', if_neg (fun h => by
      have := h.2
      simp only [Nat.cast_zero, zero_mul] at this
      linarith), add_zero]
    have hc : ∀ l ∈ Finset.range k,
        (if a ∈ Ioo (((l + 1 : ℕ) : ℝ) * π - k * π) (((l + 1 : ℕ) : ℝ) * π) then
          ENNReal.ofReal (f (l + 1)) else 0) = ENNReal.ofReal (f (l + 1)) := by
      intro l hl
      have hl' : ((l + 1 : ℕ) : ℝ) ≤ k := by
        have := Finset.mem_range.1 hl
        exact_mod_cast this
      have hl1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      refine if_pos ⟨?_, ?_⟩
      · nlinarith
      · nlinarith
    rw [Finset.sum_congr rfl hc]
    have h1 := Finset.sum_range_succ' (fun l => ENNReal.ofReal (f l)) k
    have h2 := Finset.sum_range_succ (fun l => ENNReal.ofReal (f l)) k
    rw [hper] at h2
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (h1.symm.trans h2)

theorem solution_aux :
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H1 := by
  intro n k hk hkn G hmon hdeg hcoef ξ hξ T hT
  obtain ⟨hPQ, hP'ne, hlogd⟩ := poly_facts hkn hmon hdeg hξ
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G) with hPdef
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℂ → ℂ, Q = fun z => ∏ i, (z - ξ i) := ⟨_, rfl⟩
  have hQz : ∀ z, ∏ i, (z - ξ i) = Q z := fun z => by rw [hQdef]
  have hPQ' : ∀ z, P.eval z = Q z := fun z => by rw [hPQ, hQz]
  simp_rw [hPQ']
  have hQzero : ∀ z, Q z = 0 → ∃ i, z = ξ i := by
    intro z hz
    rw [← hQz, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz
    exact ⟨i, sub_eq_zero.1 hi⟩
  set Q' : ℂ → ℂ := fun z => P.derivative.eval z with hQ'def
  have hQfun : (fun x => P.eval x) = Q := funext hPQ'
  have hQd : ∀ z, HasStrictDerivAt Q (Q' z) z := fun z => hQfun ▸ P.hasStrictDerivAt z
  have hQc : Continuous Q := hQfun ▸ P.continuous
  have hQ'c : Continuous Q' := P.derivative.continuous
  have hV : ∀ z, Q z ≠ 0 → Q' z / Q z = ∑ i, (z - ξ i)⁻¹ := by
    intro z hz
    have := hlogd z (by rwa [hPQ'])
    rwa [hPQ'] at this
  have hkpos : 0 < k := hk
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hnull : ∀ᵐ z, (Q z).im ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1
      (null_im hQd hQ'c (by exact (Polynomial.finite_setOfPred_isRoot hP'ne).countable))
  let F : ℕ → ℂ → ℂ →L[ℝ] ℂ := fun l z => fderiv ℝ (Phi Q k l) z
  have hderiv : ∀ l, ∀ z ∈ U Q k l, HasStrictFDerivAt (Phi Q k l) (F l z) z ∧
      (F l z).det = -(1 / (k : ℝ)) *
        (Complex.exp ((ang Q k l z : ℂ) * Complex.I) * (Q' z / Q z)).im := by
    intro l z hz
    obtain ⟨D, hD, hdet⟩ := hasStrictFDerivAt_Phi l (hQd z) hz.1
    have hF : F l z = D := hD.hasFDerivAt.fderiv
    rw [hF]
    exact ⟨hD, hdet⟩
  have hUo : ∀ l, IsOpen (U Q k l) := fun l =>
    (Complex.continuousOn_arg.isOpen_inter_preimage Complex.isOpen_slitPlane
      isOpen_Ioo).preimage hQc
  have hSm : ∀ l, MeasurableSet (closedBall (0 : ℂ) T ∩ U Q k l) := fun l =>
    measurableSet_closedBall.inter (hUo l).measurableSet
  have harea : ∀ l, ∃ g : ℂ → ℝ≥0∞, Measurable g ∧
      (∀ᵐ y, g y = (((Phi Q k l ⁻¹' {y} ∩ (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) :
        ℝ≥0∞)) ∧
      ∫⁻ y, g y = ∫⁻ x in closedBall (0 : ℂ) T ∩ U Q k l, ENNReal.ofReal |(F l x).det| :=
    fun l => area_formula (hSm l)
      (fun x hx => (hderiv l x hx.2).1.hasFDerivAt.hasFDerivWithinAt)
      (fun x hx _ => (hderiv l x hx.2).1)
  choose g hgm hgae hgint using harea
  set gs : ℂ → ℝ≥0∞ := fun y => ∑ l ∈ Finset.range (k + 1), g l y with hgs
  have hgsm : Measurable gs := Finset.measurable_sum _ fun l _ => hgm l
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℝ, R = fun z => ‖∑ j, (z - ξ j)⁻¹‖ *
      (1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
        Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))|) := ⟨_, rfl⟩
  have hpt : ∀ z, (Q z).im ≠ 0 → ∑ l ∈ Finset.range (k + 1),
      (U Q k l).indicator (fun x => ENNReal.ofReal |(F l x).det|) z = ENNReal.ofReal (R z) := by
    intro z hz
    have hQ0 : Q z ≠ 0 := fun h => hz (by rw [h]; rfl)
    have hslit : Q z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hz)
    have ha0 : Complex.arg (Q z) ≠ 0 := fun h => hz (Complex.arg_eq_zero_iff.1 h).2
    have ha1 : -π < Complex.arg (Q z) := Complex.neg_pi_lt_arg _
    have ha2 : Complex.arg (Q z) < π :=
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 hslit).1
    set V := ∑ i, (z - ξ i)⁻¹ with hVdef
    have hRz : R z = ∑ l ∈ Finset.range k, 1 / (k : ℝ) * ‖V‖ *
        |Real.sin (((k : ℝ) * Complex.arg V - Complex.arg (Q z) + (l : ℝ) * π) / k)| := by
      rw [hR]
      dsimp only
      rw [hQz, Fin.sum_univ_eq_sum_range (fun j => |Real.sin (((k : ℝ) * Complex.arg V -
        Complex.arg (Q z) + (j : ℝ) * π) / k)|) k, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hRz]
    apply rhs_sum (Complex.arg (Q z)) ha1 ha2 ha0
      (fun l => 1 / (k : ℝ) * ‖V‖ *
        |Real.sin (((k : ℝ) * Complex.arg V - Complex.arg (Q z) + (l : ℝ) * π) / k)|)
      (fun l => by positivity)
    · have : ((k : ℝ) * Complex.arg V - Complex.arg (Q z) + (k : ℝ) * π) / k =
          ((k : ℝ) * Complex.arg V - Complex.arg (Q z) + ((0 : ℕ) : ℝ) * π) / k + π := by
        field_simp
        ring
      rw [this, Real.sin_add_pi, abs_neg]
    · intro l
      by_cases hl : z ∈ U Q k l
      · rw [indicator_of_mem hl, if_pos (show Complex.arg (Q z) ∈ _ from hl.2), (hderiv l z hl).2, hV z hQ0, im_exp_mul]
        have hang : ang Q k l z + Complex.arg V =
            ((k : ℝ) * Complex.arg V - Complex.arg (Q z) + (l : ℝ) * π) / k := by
          simp only [ang]
          field_simp
          ring
        rw [hang, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / k), abs_mul,
          abs_of_nonneg (norm_nonneg _), mul_assoc]
      · rw [indicator_of_notMem hl, if_neg (show Complex.arg (Q z) ∉ _ from fun h => hl ⟨hslit, h⟩)]
  have hRmeas : Measurable R := by
    rw [hR]
    fun_prop
  have hRnn : ∀ z, 0 ≤ R z := by
    intro z
    rw [hR]
    positivity
  have hRint : IntegrableOn R (closedBall (0 : ℂ) T) := by
    have hdom : IntegrableOn (fun z => ∑ i, ‖(z - ξ i)⁻¹‖) (closedBall (0 : ℂ) T) :=
      integrable_finsetSum _ fun i _ =>
        (integrableOn_inv_norm_sub_closedBall (ξ i) (by linarith : (0 : ℝ) < T + 1)).mono_set
          (closedBall_subset_closedBall (by linarith))
    refine hdom.mono' hRmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hRnn z), hR]
    dsimp only
    have hs : 1 / (k : ℝ) * ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
        Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| ≤ 1 := by
      have h1 : ∑ j : Fin k, |Real.sin (((k : ℝ) * Complex.arg (∑ i, (z - ξ i)⁻¹) -
          Complex.arg (∏ i, (z - ξ i)) + ((j : ℕ) : ℝ) * π) / (k : ℝ))| ≤ ∑ _j : Fin k, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => Real.abs_sin_le_one _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h1
      calc 1 / (k : ℝ) * _ ≤ 1 / (k : ℝ) * k := by gcongr
        _ = 1 := by field_simp
    calc ‖∑ j, (z - ξ j)⁻¹‖ * _ ≤ ‖∑ j, (z - ξ j)⁻¹‖ * 1 :=
          mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ ≤ ∑ i, ‖(z - ξ i)⁻¹‖ := by
          rw [mul_one]
          exact norm_sum_le _ _
  have hlin : ∫⁻ y, gs y = ∫⁻ z in closedBall (0 : ℂ) T, ENNReal.ofReal (R z) := by
    rw [lintegral_finsetSum _ (fun l _ => hgm l)]
    simp_rw [hgint]
    have hdetm : ∀ l, Measurable fun x => ENNReal.ofReal |(F l x).det| := fun l =>
      ENNReal.measurable_ofReal.comp
        ((ContinuousLinearMap.continuous_det.measurable.comp
          (measurable_fderiv ℝ (Phi Q k l))).abs)
    have hind : ∀ l, ∫⁻ x in closedBall (0 : ℂ) T ∩ U Q k l, ENNReal.ofReal |(F l x).det| =
        ∫⁻ x in closedBall (0 : ℂ) T,
          (U Q k l).indicator (fun x => ENNReal.ofReal |(F l x).det|) x := by
      intro l
      rw [lintegral_indicator (hUo l).measurableSet,
        Measure.restrict_restrict (hUo l).measurableSet, inter_comm]
    simp_rw [hind]
    rw [← lintegral_finsetSum _ (fun l _ => (hdetm l).indicator (hUo l).measurableSet)]
    apply lintegral_congr_ae
    exact (ae_restrict_of_ae hnull).mono fun z hz => hpt z hz
  have hfin : ∫⁻ y, gs y ≠ ⊤ := by
    rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hRint (Filter.Eventually.of_forall hRnn)]
    exact ENNReal.ofReal_ne_top
  have hgsE : ∀ᵐ y, gs y = ∑ l ∈ Finset.range (k + 1),
      (((Phi Q k l ⁻¹' {y} ∩ (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) ∧
      gs y < ⊤ := by
    filter_upwards [ae_all_iff.2 hgae, ae_lt_top hgsm hfin] with y h1 h2
    exact ⟨Finset.sum_congr rfl fun l _ => h1 l, h2⟩
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hsymm : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd.symm p =
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    intro p
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  have hae2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      gs ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) = ∑ l ∈ Finset.range (k + 1),
      (((Phi Q k l ⁻¹' {(p.1 : ℂ) + (p.2 : ℂ) * Complex.I} ∩
        (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) ∧
      gs ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) < ⊤ := by
    rw [← Measure.volume_eq_prod]
    have := hmp.quasiMeasurePreserving.ae hgsE
    filter_upwards [this] with p hp
    rw [hsymm] at hp
    exact hp
  have hae3 := Measure.ae_ae_of_ae_prod hae2
  have hint : ∫⁻ y, gs y = ∫⁻ θ : ℝ, ∫⁻ h : ℝ, gs ((θ : ℂ) + (h : ℂ) * Complex.I) := by
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [hsymm]
    rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
    try rfl
  have hsinae : ∀ᵐ θ : ℝ, Real.sin (k * θ) ≠ 0 := by
    have hc : {θ : ℝ | Real.sin (k * θ) = 0}.Countable := by
      refine (countable_range fun n : ℤ => (n : ℝ) * π / k).mono ?_
      intro θ hθ
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hθ
      refine ⟨n, ?_⟩
      show (n : ℝ) * π / k = θ
      rw [div_eq_iff hkR.ne', hn]
      ring
    filter_upwards [hc.ae_notMem volume] with θ hθ
    exact hθ
  have hzeroae : ∀ θ : ℝ, ∀ᵐ h : ℝ,
      ∀ z, Q z = 0 → (Complex.exp (-(θ : ℂ) * Complex.I) * z).im ≠ h := by
    intro θ
    have hc : (range fun i => (Complex.exp (-(θ : ℂ) * Complex.I) * ξ i).im).Countable :=
      (finite_range _).countable
    filter_upwards [hc.ae_notMem volume] with h hh z hz heq
    obtain ⟨i, rfl⟩ := hQzero z hz
    exact hh ⟨i, heq⟩
  rw [hR.symm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ofReal_integral_eq_lintegral_ofReal hRint (Filter.Eventually.of_forall hRnn), ← hlin, hint]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [hae3, hsinae] with θ hθ1 hθ2
  by_cases hθI : θ ∈ Ioo 0 π
  · rw [indicator_of_mem hθI]
    apply lintegral_congr_ae
    filter_upwards [hθ1, hzeroae θ] with h hh1 hh2
    rw [hh1.1]
    exact line_count hkpos hT hθI hθ2 hh2 (hh1.1 ▸ hh1.2)
  · rw [indicator_of_notMem hθI]
    symm
    rw [lintegral_congr_ae (hθ1.mono fun h hh => hh.1)]
    have hE : ∀ h : ℝ, ∑ l ∈ Finset.range (k + 1),
        (((Phi Q k l ⁻¹' {(θ : ℂ) + (h : ℂ) * Complex.I} ∩
          (closedBall (0 : ℂ) T ∩ U Q k l)).encard : ℕ∞) : ℝ≥0∞) = 0 := by
      intro h
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Set.encard_eq_zero.2 ?_]
      · exact ENat.toENNReal_zero
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hz1, -, hz3⟩
        have := (Phi_eq_iff.1 hz1).1
        exact hθI (this ▸ ang_mem hkpos hz3)
    simp only [hE, lintegral_zero]

end Erdos114CroftonDisk

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H4_R1_H2_R1.H1 :=
  Erdos114CroftonDisk.solution_aux

