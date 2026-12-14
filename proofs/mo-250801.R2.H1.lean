import OMAReductions.R_mo_250801_R2

-- Credit: @RGerhardt-Pressmind.
-- A complete lattice proof of the short-vector step of MO 250801 R2.
open Set Submodule Matrix MeasureTheory Module Metric WithLp
open scoped ENNReal BigOperators
namespace EntangledLattice

private abbrev Z3 := Fin 3 → ℤ
private abbrev R3 := Fin 3 → ℝ
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem congruence_basis (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (r s t : ℤ) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℤ, 0 < B.det.natAbs ∧ B.det.natAbs ≤ a*b*c ∧
      ∀ v : Z3, let w := B.mulVec v
        (a : ℤ) ∣ w 1-r*w 2 ∧ (b : ℤ) ∣ w 2-s*w 0 ∧ (c : ℤ) ∣ w 0-t*w 1 := by
  classical
  let F : Z3 →+ (ZMod a × ZMod b × ZMod c) := {
    toFun := fun v => ((v 1-r*v 2 : ℤ), (v 2-s*v 0 : ℤ), (v 0-t*v 1 : ℤ))
    map_zero' := by simp
    map_add' := by intro x y; ext <;> simp [mul_add] <;> ring }
  have he : F.ker.index = Nat.card F.range := AddSubgroup.index_ker F
  have : F.ker.FiniteIndex := ⟨by rw [he]; exact Nat.card_pos.ne'⟩
  have rank : finrank ℤ F.ker=3 := by simp [AddSubgroup.finrank_eq_of_finiteIndex]
  let b₀ := Module.finBasisOfFinrankEq ℤ F.ker rank
  let A : Matrix (Fin 3) (Fin 3) ℤ := fun i j => (b₀ j : Z3) i
  have detA : F.ker.index=A.det.natAbs := by
    rw [AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin 3)) F.ker b₀]
    congr 1
  refine ⟨A, detA ▸ Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero, ?_, ?_⟩
  · rw [←detA,he]
    have h := Nat.card_le_card_of_injective (fun x : F.range => (x : ZMod a × ZMod b × ZMod c)) Subtype.val_injective
    simpa [Nat.card_prod, Nat.mul_assoc] using h
  · intro v
    let z : F.ker := ∑ j : Fin 3, v j • b₀ j
    have ze : (z : Z3) = A.mulVec v := by
      ext i
      simp [z, A, Matrix.mulVec, dotProduct, mul_comm]
    have h := z.property
    change F (z : Z3)=0 at h
    rw [ze] at h
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg Prod.fst h),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg (fun q : ZMod a × ZMod b × ZMod c => q.2.1) h),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg (fun q : ZMod a × ZMod b × ZMod c => q.2.2) h)⟩
private theorem matrix_short (M : Matrix (Fin 3) (Fin 3) ℝ) (hinv : M.det ≠ 0)
    (hdet : |M.det| ≤ 1) : ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      (∑ i, (M.mulVec (fun j => (v j : ℝ)) i)^2) < 2 := by
  classical
  let b := Pi.basisFun ℝ (Fin 3)
  let U := Metric.ball (0:E3) (Real.sqrt 2)
  let T : R3 ≃L[ℝ] E3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let C := T ⁻¹' U
  let K := M.toLin' ⁻¹' C
  have hU : MeasurableSet U := isOpen_ball.measurableSet
  have hC : MeasurableSet C := hU.preimage T.continuous.measurable
  have vC : volume C = volume U := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hU.nullMeasurableSet
  have vK : volume K = ENNReal.ofReal |M.det⁻¹| * volume C := by
    rw [← Measure.map_apply (M.toLin'.continuous_of_finiteDimensional.measurable) hC,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hinv]
    rfl
  have big : (8 : ℝ≥0∞) < volume C := by
    rw [vC,EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    have sr : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hh : (1:ℝ)<Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have he : (8:ℝ)<(Real.sqrt 2)^3*(Real.pi*4/3) := by
      rw [pow_succ,sr]; nlinarith [Real.pi_gt_three, mul_pos (sub_pos.mpr hh) Real.pi_pos]
    have hee := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ)≤8)).mpr he
    norm_num at hee ⊢
    exact hee
  have hK : volume C ≤ volume K := by
    rw [vK]
    apply le_mul_of_one_le_left' _
    have h : (1:ℝ) ≤ |M.det⁻¹| := by rw [abs_inv]; exact (one_le_inv₀ (abs_pos.mpr hinv)).mpr hdet
    simpa using ENNReal.ofReal_le_ofReal h
  have volF : volume (ZSpan.fundamentalDomain b)=1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]; simp
  have hsym : ∀ x ∈ K, -x ∈ K := by
    intro x hx
    change ‖T (M.toLin' (-x)) - 0‖ < Real.sqrt 2
    change ‖T (M.toLin' x) - 0‖ < Real.sqrt 2 at hx
    rw [map_neg, map_neg, sub_zero, norm_neg]
    simpa only [sub_zero] using hx
  have hconv : Convex ℝ K := (convex_ball (0:E3) _).linear_preimage T.toLinearMap |>.linear_preimage M.toLin'
  have : Countable (span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (span ℤ (Set.range b))
    infer_instance
  obtain ⟨x, hn, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsym hconv (by rw [volF]; norm_num; exact big.trans_le hK)
  have hint : ∀ i, ∃ z : ℤ, (z : ℝ) = (x : R3) i :=
    fun i => (b.mem_span_iff_repr_mem ℤ (x : R3)).mp x.property i
  choose v hv using hint
  have eqx : (fun i => (v i : ℝ)) = (x : R3) := funext hv
  refine ⟨v, ?_, ?_⟩
  · intro hz
    apply hn
    apply Subtype.ext
    change (x : R3) = (0 : R3)
    funext i
    simpa only [hz, Pi.zero_apply, Int.cast_zero] using (hv i).symm
  · rw [eqx]
    change ‖T (M.toLin' (x : R3)) - 0‖ < Real.sqrt 2 at hx
    rw [sub_zero] at hx
    have hs := sq_lt_sq' (by linarith [norm_nonneg (T (M.toLin' (x:R3))), Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)]) hx
    simpa [EuclideanSpace.real_norm_sq_eq, T, Matrix.toLin'_apply] using hs
private theorem rescale_short (short : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, M.det ≠ 0 →
    |M.det| ≤ 1 → ∃ v : Z3, v ≠ 0 ∧ (∑ i, (M.mulVec (fun j => (v j : ℝ)) i)^2) < 2)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (B : Matrix (Fin 3) (Fin 3) ℤ) (pdet : 0 < B.det.natAbs) (hdet : B.det.natAbs ≤ a*b*c) :
    ∃ v : Z3, B.mulVec v ≠ 0 ∧ let w := B.mulVec v
      (a:ℤ)*(w 0)^2 + b*(w 1)^2 + c*(w 2)^2 < 2*((a:ℤ)*b*c) := by
  have haR : (0:ℝ)<a := by exact_mod_cast ha
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hcR : (0:ℝ)<c := by exact_mod_cast hc
  let P : ℝ := a*b*c
  have hP : 0<P := by dsimp [P]; positivity
  let D := Real.sqrt P
  have hD : 0<D := Real.sqrt_pos.mpr hP
  have hDs : D^2=P := Real.sq_sqrt hP.le
  have hs : Real.sqrt a * Real.sqrt b * Real.sqrt c = D := by
    rw [← Real.sqrt_mul haR.le, ← Real.sqrt_mul (mul_nonneg haR.le hbR.le)]
  let W : Fin 3 → ℝ := ![Real.sqrt a/D, Real.sqrt b/D, Real.sqrt c/D]
  let C : Matrix (Fin 3) (Fin 3) ℝ := B.map Int.cast
  let M := Matrix.diagonal W * C
  have detC : C.det = (B.det:ℝ) := (Int.cast_det B).symm
  have hprod : ∏ i, W i = 1/P := by
    simp [Fin.prod_univ_succ,W]
    rw [← hDs]
    field_simp [hD.ne']
    nlinarith only [hs]
  have he : M.det=(B.det:ℝ)/P := by
    dsimp [M]
    rw [Matrix.det_mul,Matrix.det_diagonal,hprod,detC]
    ring
  have hn : B.det≠0 := by intro e; simp [e] at pdet
  have hbound : |(B.det:ℝ)| ≤ P := by
    dsimp [P]
    simpa [Nat.cast_natAbs,Int.cast_abs] using (show (B.det.natAbs:ℝ) ≤ ((a:ℝ)*b*c) by exact_mod_cast hdet)
  obtain ⟨v,hv,sv⟩ := short M (he ▸ div_ne_zero (Int.cast_ne_zero.mpr hn) hP.ne') (by
    rw [he,abs_div,abs_of_pos hP];exact (div_le_one hP).mpr hbound)
  have hw : B.mulVec v ≠ 0 := fun h => hn (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,h⟩)
  let w := B.mulVec v
  have cw (i : Fin 3) : C.mulVec (fun j => (v j:ℝ)) i = (w i:ℝ) := by
    simp [C,w,Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul]
  refine ⟨v,hw,?_⟩
  change ∑ i, ((Matrix.diagonal W * C).mulVec (fun j => (v j : ℝ)) i)^2 < 2 at sv
  simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, cw,Fin.sum_univ_succ,W] at sv
  simp at sv
  have out : (a:ℝ)*(w 0:ℝ)^2 + (b:ℝ)*(w 1:ℝ)^2 + (c:ℝ)*(w 2:ℝ)^2 < 2*P := by
    field_simp [hD.ne'] at sv
    nlinarith only [sv,congrArg (fun z : ℝ => 2*z) hDs,
      congrArg (fun z : ℝ => z*(w 0:ℝ)^2) (Real.sq_sqrt haR.le),
      congrArg (fun z : ℝ => z*(w 1:ℝ)^2) (Real.sq_sqrt hbR.le),
      congrArg (fun z : ℝ => z*(w 2:ℝ)^2) (Real.sq_sqrt hcR.le)]
  dsimp [P] at out
  exact_mod_cast out
theorem congruence_short : OMA.R_mo_250801_R2.H1 := by
  intro a b c ha hb hc r s t
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  haveI : NeZero c := ⟨hc.ne'⟩
  obtain ⟨B,hpos,hbound,hcong⟩ := congruence_basis a b c r s t
  obtain ⟨v,hv,small⟩ := rescale_short matrix_short a b c ha hb hc B hpos hbound
  let w := B.mulVec v
  have nw : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra! h
    apply hv
    ext i
    fin_cases i <;> simp_all [w]
  obtain ⟨h₁,h₂,h₃⟩ := hcong v
  exact ⟨w 0, w 1, w 2, nw, h₁, h₂, h₃, small⟩

end EntangledLattice

theorem OMA.solution : OMA.R_mo_250801_R2.H1 := EntangledLattice.congruence_short
