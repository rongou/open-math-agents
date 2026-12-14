import OMAStatements.S_mo_152833
import Mathlib
-- Credit: @pankajarm

namespace OMA.X152833

open OMA.S_mo_152833

theorem skew_entry {r : ℕ} {X : Mat r} (h : IsSkewHermitian X) (a b : Fin r) :
    starRingEnd ℂ (X b a) = - X a b := by
  have := congrFun (congrFun h a) b
  simpa [matConjTranspose] using this

theorem skew_of_entry {r : ℕ} {X : Mat r} (h : ∀ a b, starRingEnd ℂ (X b a) = - X a b) :
    IsSkewHermitian X := by
  funext a b
  simp [matConjTranspose, h a b]

theorem form01_apply {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) (v : RealCoord n) (a b : Fin r) :
    form01 α v a b = (1 / 2 : ℂ) * α v a b + (1 / 2 : ℂ) * (Complex.I * α (complexStruct n v) a b) := by
  simp [form01, Complex.real_smul]

theorem form10_apply {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) (v : RealCoord n) (a b : Fin r) :
    form10 α v a b = (1 / 2 : ℂ) * α v a b - (1 / 2 : ℂ) * (Complex.I * α (complexStruct n v) a b) := by
  simp [form10, Complex.real_smul]

theorem J_apply {n : ℕ} (v : RealCoord n) : complexStruct n v = (-v.2, v.1) := by
  simp [complexStruct]

theorem part1 (n r : ℕ) (A : ConnForm n r) (hA : IsUnitaryConn A) :
      IsUnitaryConn (connToReal A) ∧
      (∀ p v, A p v = conn10 A p v + conn01 A p v) ∧
      (∀ p v, conn10 A p v = -matConjTranspose (conn01 A p v)) ∧
      (∀ p v, A p v = conn01 A p v - matConjTranspose (conn01 A p v)) := by
  have h10 : ∀ p v, conn10 A p v = -matConjTranspose (conn01 A p v) := by
    intro p v
    funext a b
    have h1 := skew_entry (hA p v) a b
    have h2 := skew_entry (hA p (complexStruct n v)) a b
    simp only [conn10, conn01, Pi.neg_apply, matConjTranspose, form01_apply, form10_apply, map_add,
      map_mul, Complex.conj_I, h1, h2]
    simp only [map_div₀, map_one, map_ofNat]
    ring
  have hsum : ∀ p v, A p v = conn10 A p v + conn01 A p v := by
    intro p v
    funext a b
    simp only [conn10, conn01, Pi.add_apply, form01_apply, form10_apply]
    ring
  refine ⟨hA, hsum, h10, fun p v => ?_⟩
  rw [hsum p v, h10 p v]
  abel


/-- conjugate transpose as a real continuous linear map -/
noncomputable def ctL (r : ℕ) : Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := matConjTranspose
      map_add' := fun X Y => by funext a b; simp [matConjTranspose]
      map_smul' := fun c X => by funext a b; simp [matConjTranspose, Complex.real_smul] }

theorem ctL_apply {r : ℕ} (X : Mat r) : ctL r X = matConjTranspose X := rfl

theorem ct_ct {r : ℕ} (X : Mat r) : matConjTranspose (matConjTranspose X) = X := by
  funext a b; simp [matConjTranspose]

theorem part2 (n r : ℕ) (C : ConnForm n r)
    (hC : ∀ p v, C p (complexStruct n v) = -Complex.I • C p v) :
    ∃! A : ConnForm n r, IsUnitaryConn A ∧ conn01 A = C := by
  refine ⟨fun p => C p - (ctL r).comp (C p), ⟨?_, ?_⟩, ?_⟩
  · intro p v
    funext a b
    simp [matConjTranspose, ctL_apply]
  · funext p
    refine ContinuousLinearMap.ext (fun v => ?_)
    funext a b
    have h := congrFun (congrFun (hC p v) b) a
    have h' := congrFun (congrFun (hC p v) a) b
    simp only [Pi.smul_apply, smul_eq_mul] at h h'
    have e : ∀ w, (C p - (ctL r).comp (C p)) w a b = C p w a b - starRingEnd ℂ (C p w b a) := by
      intro w; simp [ctL_apply, matConjTranspose]
    show form01 (C p - (ctL r).comp (C p)) v a b = C p v a b
    rw [form01_apply, e, e, h, h']
    simp only [map_mul, map_neg, Complex.conj_I]
    linear_combination (-(1 / 2 : ℂ) * C p v a b - (1/2 : ℂ) * starRingEnd ℂ (C p v b a)) * Complex.I_sq
  · rintro A ⟨hA, hA01⟩
    funext p
    refine ContinuousLinearMap.ext (fun v => ?_)
    have := (part1 n r A hA).2.2.2 p v
    rw [this, hA01]
    rfl

theorem part6 (n r : ℕ) (A_re A_im : ConnForm n r) (h1 : IsUnitaryConn A_re)
    (h2 : IsUnitaryConn A_im) :
    (IsUnitaryConn (complexifiedFormEval A_re A_im) ↔ ∀ p v, A_im p v = 0) := by
  constructor
  · intro h p v
    funext a b
    have e := skew_entry (h p v) a b
    have e1 := skew_entry (h1 p v) a b
    have e2 := skew_entry (h2 p v) a b
    simp only [complexifiedFormEval, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.coe_id', id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul, Complex.conj_I, e1, e2] at e
    show A_im p v a b = 0
    linear_combination (-Complex.I / 2) * e + (A_im p v a b) * Complex.I_sq
  · intro h p v
    have : complexifiedFormEval A_re A_im p v = A_re p v := by
      simp [complexifiedFormEval, h p v]
    rw [this]; exact h1 p v


theorem frob_nonneg {r : ℕ} (X : Mat r) : 0 ≤ frobNormSq X :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))

theorem part7 (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
      ∃ A_re A_im : ConnForm n r,
        IsUnitaryConn A_re ∧ IsUnitaryConn A_im ∧
        (∀ p v, A_re p v = 0) ∧
        (∀ p, 0 < formNormSq (complexifiedFormEval A_re A_im p)) ∧
        ¬ IsUnitaryConn (complexifiedFormEval A_re A_im) := by
  let i0 : Fin n := ⟨0, hn⟩
  let a0 : Fin r := ⟨0, hr⟩
  let M : Mat r := fun a b => if a = a0 ∧ b = a0 then Complex.I else 0
  let c : RealCoord n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
  let Aim : ConnForm n r := fun _ => c.smulRight M
  let Are : ConnForm n r := fun _ => 0
  have hre : IsUnitaryConn Are := by
    intro p v; funext a b; simp [Are, matConjTranspose]
  have him : IsUnitaryConn Aim := by
    intro p v; funext a b
    simp only [Aim, matConjTranspose, ContinuousLinearMap.smulRight_apply, Pi.smul_apply,
      Pi.neg_apply, M, Complex.real_smul]
    by_cases ha : a = a0 <;> by_cases hb : b = a0 <;> simp [ha, hb]
  have hval : Aim 0 (stdBasisVec n (Sum.inl i0)) a0 a0 = Complex.I := by
    simp [Aim, c, M, stdBasisVec]
  refine ⟨Are, Aim, hre, him, fun _ _ => rfl, fun p => ?_, fun h => ?_⟩
  · have hv : complexifiedFormEval Are Aim p (stdBasisVec n (Sum.inl i0)) a0 a0 = -1 := by
      have : Aim p = Aim 0 := rfl
      simp only [complexifiedFormEval, Are]
      simp [this, hval]
    have h1 : Complex.normSq (complexifiedFormEval Are Aim p (stdBasisVec n (Sum.inl i0)) a0 a0)
        ≤ frobNormSq (complexifiedFormEval Are Aim p (stdBasisVec n (Sum.inl i0))) := by
      unfold frobNormSq
      refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b : Fin r, Complex.normSq
        (complexifiedFormEval Are Aim p (stdBasisVec n (Sum.inl i0)) a b))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)) (Finset.mem_univ a0))
      exact Finset.single_le_sum (f := fun b => Complex.normSq
        (complexifiedFormEval Are Aim p (stdBasisVec n (Sum.inl i0)) a0 b))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a0)
    have h2 : frobNormSq (complexifiedFormEval Are Aim p (stdBasisVec n (Sum.inl i0)))
        ≤ formNormSq (complexifiedFormEval Are Aim p) :=
      Finset.single_le_sum (f := fun e => frobNormSq (complexifiedFormEval Are Aim p (stdBasisVec n e)))
        (fun _ _ => frob_nonneg _) (Finset.mem_univ _)
    rw [hv] at h1
    simp at h1
    linarith
  · have := ((part6 n r Are Aim hre him).mp h) 0 (stdBasisVec n (Sum.inl i0))
    have h3 := congrFun (congrFun this a0) a0
    rw [hval] at h3
    exact Complex.I_ne_zero h3


/-- the skew-hermitian defect map -/
noncomputable def skL (n r : ℕ) : (RealCoord n →L[ℝ] Mat r) →L[ℝ] (RealCoord n →L[ℝ] Mat r) :=
  ContinuousLinearMap.compL ℝ (RealCoord n) (Mat r) (Mat r) (ctL r) + ContinuousLinearMap.id ℝ _

theorem skL_apply {n r : ℕ} (β : RealCoord n →L[ℝ] Mat r) (v : RealCoord n) :
    skL n r β v = matConjTranspose (β v) + β v := by
  simp [skL, ContinuousLinearMap.compL_apply, ctL_apply]

theorem skew_of_skL {n r : ℕ} (β : RealCoord n →L[ℝ] Mat r) (h : skL n r β = 0) (v : RealCoord n) :
    IsSkewHermitian (β v) := by
  have := congrArg (fun γ => γ v) h
  simp only [skL_apply, ContinuousLinearMap.zero_apply] at this
  unfold IsSkewHermitian
  exact eq_neg_of_add_eq_zero_left this

theorem skL_comp_zero {n r : ℕ} (A : ConnForm n r) (hA : IsUnitaryConn A) :
    (skL n r) ∘ A = fun _ => 0 := by
  funext p
  refine ContinuousLinearMap.ext (fun v => ?_)
  simp only [Function.comp_apply, skL_apply, ContinuousLinearMap.zero_apply]
  rw [hA p v]; simp

/-- the (0,1)-projection as a continuous linear map -/
noncomputable def F01L (n r : ℕ) : (RealCoord n →L[ℝ] Mat r) →L[ℝ] (RealCoord n →L[ℝ] Mat r) :=
  LinearMap.toContinuousLinearMap
    { toFun := form01
      map_add' := fun α β => by
        refine ContinuousLinearMap.ext (fun v => ?_); funext a b
        simp only [ContinuousLinearMap.add_apply, Pi.add_apply, form01_apply]; ring
      map_smul' := fun c α => by
        refine ContinuousLinearMap.ext (fun v => ?_); funext a b
        simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, form01_apply, RingHom.id_apply,
          Complex.real_smul]; ring }

/-- the (1,0)-projection as a continuous linear map -/
noncomputable def F10L (n r : ℕ) : (RealCoord n →L[ℝ] Mat r) →L[ℝ] (RealCoord n →L[ℝ] Mat r) :=
  LinearMap.toContinuousLinearMap
    { toFun := form10
      map_add' := fun α β => by
        refine ContinuousLinearMap.ext (fun v => ?_); funext a b
        simp only [ContinuousLinearMap.add_apply, Pi.add_apply, form10_apply]; ring
      map_smul' := fun c α => by
        refine ContinuousLinearMap.ext (fun v => ?_); funext a b
        simp only [ContinuousLinearMap.smul_apply, Pi.smul_apply, form10_apply, RingHom.id_apply,
          Complex.real_smul]; ring }

theorem F01L_apply {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) : F01L n r α = form01 α := rfl
theorem F10L_apply {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) : F10L n r α = form10 α := rfl

theorem frob_neg {r : ℕ} (X : Mat r) : frobNormSq (-X) = frobNormSq X := by
  simp [frobNormSq]

theorem frob_half {r : ℕ} (X Y Z : Mat r) (hX : IsSkewHermitian X) (hY : IsSkewHermitian Y)
    (hZ : ∀ a b, Z a b = (1 / 2 : ℂ) * X a b + (1 / 2 : ℂ) * (Complex.I * Y a b)) :
    frobNormSq Z = (1 / 4 : ℝ) * (frobNormSq X + frobNormSq Y) := by
  set t : Fin r → Fin r → ℝ := fun a b => (X a b).im * (Y a b).re - (X a b).re * (Y a b).im with ht
  have hanti : ∀ a b, t b a = - t a b := by
    intro a b
    have e1 := skew_entry hX a b
    have e2 := skew_entry hY a b
    have r1 := congrArg Complex.re e1
    have i1 := congrArg Complex.im e1
    have r2 := congrArg Complex.re e2
    have i2 := congrArg Complex.im e2
    simp only [Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] at r1 i1 r2 i2
    simp only [ht]
    rw [r1, r2, show (X b a).im = (X a b).im by linarith, show (Y b a).im = (Y a b).im by linarith]
    ring
  have hsum : ∑ a : Fin r, ∑ b : Fin r, t a b = 0 := by
    have h1 : ∑ a : Fin r, ∑ b : Fin r, t a b = ∑ a : Fin r, ∑ b : Fin r, t b a := Finset.sum_comm
    have h2 : ∑ a : Fin r, ∑ b : Fin r, t b a = - ∑ a : Fin r, ∑ b : Fin r, t a b := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun b _ => hanti a b)
    linarith
  have hpt : ∀ a b, Complex.normSq (Z a b) =
      (1 / 4 : ℝ) * (Complex.normSq (X a b) + Complex.normSq (Y a b)) + (1 / 2 : ℝ) * t a b := by
    intro a b
    rw [hZ a b]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, ht]
    norm_num
    ring
  unfold frobNormSq
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  ring

theorem J_inl {n : ℕ} (j : Fin n) :
    complexStruct n (stdBasisVec n (Sum.inl j)) = stdBasisVec n (Sum.inr j) := by
  simp [complexStruct, stdBasisVec]

theorem J_inr {n : ℕ} (j : Fin n) :
    complexStruct n (stdBasisVec n (Sum.inr j)) = -stdBasisVec n (Sum.inl j) := by
  simp [complexStruct, stdBasisVec]

theorem sumJ {n r : ℕ} (β : RealCoord n →L[ℝ] Mat r) :
    ∑ e : Fin n ⊕ Fin n, frobNormSq (β (complexStruct n (stdBasisVec n e))) = formNormSq β := by
  unfold formNormSq
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [J_inl, J_inr, map_neg, frob_neg]
  ring

theorem form01_norm {n r : ℕ} (β : RealCoord n →L[ℝ] Mat r) (hβ : ∀ v, IsSkewHermitian (β v)) :
    formNormSq (form01 β) = (1 / 2 : ℝ) * formNormSq β := by
  have : ∀ e, frobNormSq (form01 β (stdBasisVec n e)) = (1 / 4 : ℝ) * (frobNormSq (β (stdBasisVec n e)) +
      frobNormSq (β (complexStruct n (stdBasisVec n e)))) :=
    fun e => frob_half _ _ _ (hβ _) (hβ _) (fun a b => form01_apply _ _ _ _)
  unfold formNormSq
  simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sumJ]; unfold formNormSq; ring

theorem form10_norm {n r : ℕ} (β : RealCoord n →L[ℝ] Mat r) (hβ : ∀ v, IsSkewHermitian (β v)) :
    formNormSq (form10 β) = (1 / 2 : ℝ) * formNormSq β := by
  have hn : ∀ v, IsSkewHermitian ((-β) v) := by
    intro v
    refine skew_of_entry (fun a b => ?_)
    simp only [ContinuousLinearMap.neg_apply, Pi.neg_apply, map_neg, skew_entry (hβ v) a b]
  have : ∀ e, frobNormSq (form10 β (stdBasisVec n e)) = (1 / 4 : ℝ) * (frobNormSq (β (stdBasisVec n e)) +
      frobNormSq ((-β) (complexStruct n (stdBasisVec n e)))) :=
    fun e => frob_half _ _ _ (hβ _) (hn _) (fun a b => by
      rw [form10_apply]; simp only [ContinuousLinearMap.neg_apply, Pi.neg_apply]; ring)
  unfold formNormSq
  simp only [this, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sumJ]; unfold formNormSq
  simp only [ContinuousLinearMap.neg_apply, frob_neg]
  ring


theorem iter_skew {n r k : ℕ} (A : ConnForm n r) (hA : IsUnitaryConn A) (hC : ContDiff ℝ k A)
    (m : ℕ) (hm : m ≤ k) (p : RealCoord n) (vs : Fin m → RealCoord n) (v : RealCoord n) :
    IsSkewHermitian (iteratedFDeriv ℝ m A p vs v) := by
  have h := (skL n r).iteratedFDeriv_comp_left hC.contDiffAt (x := p) (i := m)
    (by exact_mod_cast hm)
  rw [skL_comp_zero A hA, iteratedFDeriv_fun_zero] at h
  have h2 := congrArg (fun T => T vs) h
  simp only [Pi.zero_apply, ContinuousMultilinearMap.zero_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at h2
  exact skew_of_skL _ h2.symm v

theorem iter01 {n r k : ℕ} (A : ConnForm n r) (hC : ContDiff ℝ k A)
    (m : ℕ) (hm : m ≤ k) (p : RealCoord n) (vs : Fin m → RealCoord n) :
    iteratedFDeriv ℝ m (conn01 A) p vs = form01 (iteratedFDeriv ℝ m A p vs) := by
  have e : conn01 A = (F01L n r) ∘ A := rfl
  rw [e, (F01L n r).iteratedFDeriv_comp_left hC.contDiffAt (by exact_mod_cast hm)]
  rfl

theorem iter10 {n r k : ℕ} (A : ConnForm n r) (hC : ContDiff ℝ k A)
    (m : ℕ) (hm : m ≤ k) (p : RealCoord n) (vs : Fin m → RealCoord n) :
    iteratedFDeriv ℝ m (conn10 A) p vs = form10 (iteratedFDeriv ℝ m A p vs) := by
  have e : conn10 A = (F10L n r) ∘ A := rfl
  rw [e, (F10L n r).iteratedFDeriv_comp_left hC.contDiffAt (by exact_mod_cast hm)]
  rfl

theorem part3 (n r k : ℕ) (A : ConnForm n r) (hA : IsUnitaryConn A) (hC : ContDiff ℝ k A) :
      (∀ m ≤ k, ∀ p,
        derivNormSq m (connToReal A) p = derivNormSq m A p ∧
        derivNormSq m (conn01 A) p = (1 / 2 : ℝ) * derivNormSq m A p ∧
        derivNormSq m (conn10 A) p = (1 / 2 : ℝ) * derivNormSq m A p) ∧
      (∀ (N q : ℕ) (pts : Fin N → RealCoord n) (wts : Fin N → ℝ),
        sobolevPow k q pts wts (connToReal A) = sobolevPow k q pts wts A ∧
        sobolevPow k q pts wts A =
          (Real.sqrt 2) ^ q * sobolevPow k q pts wts (conn01 A)) := by
  have h01 : ∀ m ≤ k, ∀ p, derivNormSq m (conn01 A) p = (1 / 2 : ℝ) * derivNormSq m A p := by
    intro m hm p
    unfold derivNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [iter01 A hC m hm, form01_norm _ (iter_skew A hA hC m hm p _)]
  refine ⟨fun m hm p => ⟨rfl, h01 m hm p, ?_⟩, fun N q pts wts => ⟨rfl, ?_⟩⟩
  · unfold derivNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [iter10 A hC m hm, form10_norm _ (iter_skew A hA hC m hm p _)]
  · unfold sobolevPow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [h01 m hm' (pts i)]
    have hn : 0 ≤ derivNormSq m A (pts i) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => frob_nonneg _))
    have : Real.sqrt (derivNormSq m A (pts i)) =
        Real.sqrt 2 * Real.sqrt (1 / 2 * derivNormSq m A (pts i)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    rw [this, mul_pow]
    ring


/-- view as a matrix -/
def toM {r : ℕ} (X : Mat r) : Matrix (Fin r) (Fin r) ℂ := Matrix.of X

theorem toM_inj {r : ℕ} {X Y : Mat r} (h : toM X = toM Y) : X = Y := by
  funext a b; exact congrFun (congrFun h a) b

theorem toM_mul {r : ℕ} (X Y : Mat r) : toM (matMul X Y) = toM X * toM Y := by
  ext a b; simp [toM, matMul, Matrix.mul_apply]

theorem toM_add {r : ℕ} (X Y : Mat r) : toM (X + Y) = toM X + toM Y := by
  ext a b; simp [toM]

theorem toM_sub {r : ℕ} (X Y : Mat r) : toM (X - Y) = toM X - toM Y := by
  ext a b; simp [toM]

theorem toM_neg {r : ℕ} (X : Mat r) : toM (-X) = -toM X := by
  ext a b; simp [toM]

theorem toM_zero {r : ℕ} : toM (0 : Mat r) = 0 := by
  ext a b; simp [toM]

theorem toM_smul {r : ℕ} (c : ℂ) (X : Mat r) : toM (c • X) = c • toM X := by
  ext a b; simp [toM]

theorem toM_rsmul {r : ℕ} (c : ℝ) (X : Mat r) : toM (c • X) = c • toM X := by
  ext a b; simp [toM]

theorem toM_ct {r : ℕ} (X : Mat r) : toM (matConjTranspose X) = Matrix.conjTranspose (toM X) := by
  ext a b; simp [toM, matConjTranspose]

theorem toM_id {r : ℕ} : toM (matId r) = 1 := by
  ext a b; simp [toM, matId, Matrix.one_apply]

theorem ct_mul {r : ℕ} (X Y : Mat r) :
    matConjTranspose (matMul X Y) = matMul (matConjTranspose Y) (matConjTranspose X) := by
  apply toM_inj; simp only [toM_ct, toM_mul, Matrix.conjTranspose_mul]

theorem ct_add {r : ℕ} (X Y : Mat r) :
    matConjTranspose (X + Y) = matConjTranspose X + matConjTranspose Y := by
  funext a b; simp [matConjTranspose]

theorem ct_sub {r : ℕ} (X Y : Mat r) :
    matConjTranspose (X - Y) = matConjTranspose X - matConjTranspose Y := by
  funext a b; simp [matConjTranspose]

theorem ct_neg {r : ℕ} (X : Mat r) : matConjTranspose (-X) = -matConjTranspose X := by
  funext a b; simp [matConjTranspose]

theorem skew_add {r : ℕ} {X Y : Mat r} (hX : IsSkewHermitian X) (hY : IsSkewHermitian Y) :
    IsSkewHermitian (X + Y) := by
  unfold IsSkewHermitian at *; rw [ct_add, hX, hY]; abel

theorem skew_sub {r : ℕ} {X Y : Mat r} (hX : IsSkewHermitian X) (hY : IsSkewHermitian Y) :
    IsSkewHermitian (X - Y) := by
  unfold IsSkewHermitian at *; rw [ct_sub, hX, hY]; abel

theorem skew_comm {r : ℕ} {X Y : Mat r} (hX : IsSkewHermitian X) (hY : IsSkewHermitian Y) :
    IsSkewHermitian (matMul X Y - matMul Y X) := by
  unfold IsSkewHermitian at *
  rw [ct_sub, ct_mul, ct_mul, hX, hY]
  apply toM_inj
  simp only [toM_sub, toM_neg, toM_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  abel

theorem fderiv_skew {n r : ℕ} (A : ConnForm n r) (hA : IsUnitaryConn A) (hD : Differentiable ℝ A)
    (p u v : RealCoord n) : IsSkewHermitian (fderiv ℝ A p u v) := by
  have h := ((skL n r).hasFDerivAt.comp p (hD p).hasFDerivAt).fderiv
  rw [skL_comp_zero A hA, fderiv_const_apply] at h
  have h2 := congrArg (fun T => T u) h
  simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply] at h2
  exact skew_of_skL _ h2.symm v

theorem curv_skew {n r : ℕ} (A : ConnForm n r) (hA : IsUnitaryConn A) (hD : Differentiable ℝ A)
    (p u v : RealCoord n) : IsSkewHermitian (curvature A p u v) := by
  unfold curvature
  rw [add_sub_assoc]
  exact skew_add (skew_sub (fderiv_skew A hA hD p u v) (fderiv_skew A hA hD p v u))
    (skew_comm (hA p u) (hA p v))

theorem part4 (n r : ℕ) (A : ConnForm n r) (hA : IsUnitaryConn A) (hD : Differentiable ℝ A) :
      (∀ p u v, IsSkewHermitian (curvature A p u v)) ∧
      (∀ p u v, curvature20 A p u v = -matConjTranspose (curvature02 A p u v)) ∧
      (IsIntegrableConn A →
        ∀ p u v, curvature A p (complexStruct n u) (complexStruct n v) = curvature A p u v) := by
  have h20 : ∀ p u v, curvature20 A p u v = -matConjTranspose (curvature02 A p u v) := by
    intro p u v
    funext a b
    have e1 := skew_entry (curv_skew A hA hD p u v) a b
    have e2 := skew_entry (curv_skew A hA hD p (complexStruct n u) (complexStruct n v)) a b
    have e3 := skew_entry (curv_skew A hA hD p (complexStruct n u) v) a b
    have e4 := skew_entry (curv_skew A hA hD p u (complexStruct n v)) a b
    simp only [curvature20, curvature02, matConjTranspose, Pi.neg_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul, map_mul, map_add, map_sub,
      Complex.conj_I, Complex.conj_ofReal, e1, e2, e3, e4]
    ring
  refine ⟨curv_skew A hA hD, h20, fun hI p u v => ?_⟩
  funext a b
  have e1 := congrFun (congrFun (hI p u v) a) b
  have e2 := congrFun (congrFun (h20 p u v) a) b
  rw [hI p u v] at e2
  simp only [curvature20, curvature02, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    Complex.real_smul, Pi.zero_apply] at e1 e2
  have e3 : matConjTranspose (0 : Mat r) = 0 := by funext a b; simp [matConjTranspose]
  rw [e3] at e2
  simp only [neg_zero, Pi.zero_apply] at e2
  push_cast at e1 e2
  linear_combination (-2 : ℂ) * e1 - 2 * e2


theorem mul_add_l {r : ℕ} (X Y Z : Mat r) : matMul (X + Y) Z = matMul X Z + matMul Y Z := by
  apply toM_inj; simp only [toM_mul, toM_add, Matrix.add_mul]

theorem mul_add_r {r : ℕ} (X Y Z : Mat r) : matMul X (Y + Z) = matMul X Y + matMul X Z := by
  apply toM_inj; simp only [toM_mul, toM_add, Matrix.mul_add]

theorem mul_smul_l {r : ℕ} (c : ℝ) (X Y : Mat r) : matMul (c • X) Y = c • matMul X Y := by
  apply toM_inj; simp only [toM_mul, toM_rsmul, Matrix.smul_mul]

theorem mul_smul_r {r : ℕ} (c : ℝ) (X Y : Mat r) : matMul X (c • Y) = c • matMul X Y := by
  apply toM_inj; simp only [toM_mul, toM_rsmul, Matrix.mul_smul]

/-- matrix multiplication as a continuous bilinear map -/
noncomputable def mulL (r : ℕ) : Mat r →L[ℝ] Mat r →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => LinearMap.toContinuousLinearMap
        { toFun := fun Y => matMul X Y
          map_add' := fun Y Z => mul_add_r X Y Z
          map_smul' := fun c Y => mul_smul_r c X Y }
      map_add' := fun X Y => by
        refine ContinuousLinearMap.ext (fun Z => ?_)
        exact mul_add_l X Y Z
      map_smul' := fun c X => by
        refine ContinuousLinearMap.ext (fun Z => ?_)
        exact mul_smul_l c X Z }

theorem mulL_apply {r : ℕ} (X Y : Mat r) : mulL r X Y = matMul X Y := rfl

theorem left_apply {r : ℕ} (M X : Mat r) : matMulLeftCLM M X = matMul M X := by
  funext a b
  simp [matMulLeftCLM, matMul]

theorem right_apply {r : ℕ} (M X : Mat r) : matMulRightCLM M X = matMul X M := by
  funext a b
  simp [matMulRightCLM, matMul, mul_comm]

theorem gauge_apply {n r : ℕ} (φ : RealCoord n → Mat r) (A : ConnForm n r) (p v : RealCoord n) :
    gaugeAct φ A p v = matMul (matMul (matConjTranspose (φ p)) (A p v)) (φ p) +
      matMul (matConjTranspose (φ p)) (fderiv ℝ φ p v) := by
  simp only [gaugeAct, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, left_apply,
    right_apply]

theorem gauge_eq {n r : ℕ} (φ : RealCoord n → Mat r) (A : ConnForm n r) :
    gaugeAct φ A = fun q => ((mulL r).flip (φ q)).comp ((mulL r (ctL r (φ q))).comp (A q)) +
      (mulL r (ctL r (φ q))).comp (fderiv ℝ φ q) := by
  funext q
  refine ContinuousLinearMap.ext (fun v => ?_)
  rw [gauge_apply]
  rfl

theorem gauge_diff {n r : ℕ} (φ : RealCoord n → Mat r) (A : ConnForm n r)
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (fderiv ℝ φ)) (hA : Differentiable ℝ A) :
    Differentiable ℝ (gaugeAct φ A) := by
  rw [gauge_eq]
  intro q
  have h1 : DifferentiableAt ℝ (fun q => (mulL r).flip (φ q)) q :=
    ((mulL r).flip.differentiableAt).comp q (hφ q)
  have h2 : DifferentiableAt ℝ (fun q => mulL r (ctL r (φ q))) q :=
    (mulL r).differentiableAt.comp q ((ctL r).differentiableAt.comp q (hφ q))
  have hA' : DifferentiableAt ℝ (fun q => A q) q := hA q
  exact (h1.clm_comp (h2.clm_comp hA')).add (h2.clm_comp (hφ' q))

theorem fd_apply {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : RealCoord n → (RealCoord n →L[ℝ] F)) (p : RealCoord n) (hB : DifferentiableAt ℝ B p)
    (v w : RealCoord n) : fderiv ℝ B p w v = fderiv ℝ (fun q => B q v) p w := by
  rw [fderiv_clm_apply hB (differentiableAt_const v), fderiv_const_apply]
  simp

theorem prod_hd {n r : ℕ} (f g : RealCoord n → Mat r) (p : RealCoord n)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q => matMul (f q) (g q)) p :=
  ((mulL r).hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

theorem prod_fd {n r : ℕ} (f g : RealCoord n → Mat r) (p : RealCoord n)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (w : RealCoord n) :
    fderiv ℝ (fun q => matMul (f q) (g q)) p w =
      matMul (fderiv ℝ f p w) (g p) + matMul (f p) (fderiv ℝ g p w) := by
  have h := ((mulL r).hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv
  have e : (fun q => matMul (f q) (g q)) = (fun q => mulL r (f q) (g q)) := rfl
  rw [e, h]
  simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL, mulL_apply, add_comm]

theorem ct_fd {n r : ℕ} (f : RealCoord n → Mat r) (p : RealCoord n)
    (hf : DifferentiableAt ℝ f p) (w : RealCoord n) :
    fderiv ℝ (fun q => matConjTranspose (f q)) p w = matConjTranspose (fderiv ℝ f p w) := by
  have h : fderiv ℝ (fun q => ctL r (f q)) p = (ctL r).comp (fderiv ℝ f p) :=
    ((ctL r).hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  exact congrArg (fun T => T w) h

theorem ct_hd {n r : ℕ} (f : RealCoord n → Mat r) (p : RealCoord n)
    (hf : DifferentiableAt ℝ f p) : DifferentiableAt ℝ (fun q => matConjTranspose (f q)) p :=
  ((ctL r).hasFDerivAt.comp p hf.hasFDerivAt).differentiableAt


theorem gauge_fd {n r : ℕ} (φ : RealCoord n → Mat r) (A : ConnForm n r)
    (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (fderiv ℝ φ)) (hA : Differentiable ℝ A)
    (p w v : RealCoord n) :
    fderiv ℝ (gaugeAct φ A) p w v =
      matMul (matMul (matConjTranspose (fderiv ℝ φ p w)) (A p v) +
          matMul (matConjTranspose (φ p)) (fderiv ℝ A p w v)) (φ p) +
        matMul (matMul (matConjTranspose (φ p)) (A p v)) (fderiv ℝ φ p w) +
      (matMul (matConjTranspose (fderiv ℝ φ p w)) (fderiv ℝ φ p v) +
        matMul (matConjTranspose (φ p)) (fderiv ℝ (fderiv ℝ φ) p w v)) := by
  rw [fd_apply _ p (gauge_diff φ A hφ hφ' hA p) v w]
  have e : (fun q => gaugeAct φ A q v) = fun q =>
      matMul (matMul (matConjTranspose (φ q)) (A q v)) (φ q) +
        matMul (matConjTranspose (φ q)) (fderiv ℝ φ q v) :=
    funext (fun q => gauge_apply φ A q v)
  rw [e]
  have dψ := ct_hd φ p (hφ p)
  have dAv : DifferentiableAt ℝ (fun q => A q v) p := (hA p).clm_apply (differentiableAt_const v)
  have dφv : DifferentiableAt ℝ (fun q => fderiv ℝ φ q v) p :=
    (hφ' p).clm_apply (differentiableAt_const v)
  have d1 := prod_hd _ _ p dψ dAv
  rw [fderiv_fun_add (prod_hd _ φ p d1 (hφ p)) (prod_hd _ _ p dψ dφv), ContinuousLinearMap.add_apply,
    prod_fd (fun q => matMul (matConjTranspose (φ q)) (A q v)) φ p d1 (hφ p),
    prod_fd (fun q => matConjTranspose (φ q)) (fun q => A q v) p dψ dAv,
    prod_fd (fun q => matConjTranspose (φ q)) (fun q => fderiv ℝ φ q v) p dψ dφv,
    ct_fd φ p (hφ p), ← fd_apply A p (hA p), ← fd_apply (fderiv ℝ φ) p (hφ' p)]

theorem core {R : Type*} [Ring R] (Φ Ψ X Y P Q Au Av Duv Dvu S : R) (h1 : Φ * Ψ = 1)
    (hP : P * Φ + Ψ * X = 0) (hQ : Q * Φ + Ψ * Y = 0) :
    ((P * Av + Ψ * Duv) * Φ + Ψ * Av * X + (P * Y + Ψ * S)) -
      ((Q * Au + Ψ * Dvu) * Φ + Ψ * Au * Y + (Q * X + Ψ * S)) +
      (Ψ * Au * Φ + Ψ * X) * (Ψ * Av * Φ + Ψ * Y) -
      (Ψ * Av * Φ + Ψ * Y) * (Ψ * Au * Φ + Ψ * X) =
    Ψ * (Duv - Dvu + Au * Av - Av * Au) * Φ := by
  have eP : P = -(Ψ * (X * Ψ)) := by
    calc P = P * (Φ * Ψ) := by rw [h1, mul_one]
      _ = (P * Φ) * Ψ := by rw [mul_assoc]
      _ = (-(Ψ * X)) * Ψ := by rw [eq_neg_of_add_eq_zero_left hP]
      _ = _ := by rw [neg_mul, mul_assoc]
  have eQ : Q = -(Ψ * (Y * Ψ)) := by
    calc Q = Q * (Φ * Ψ) := by rw [h1, mul_one]
      _ = (Q * Φ) * Ψ := by rw [mul_assoc]
      _ = (-(Ψ * Y)) * Ψ := by rw [eq_neg_of_add_eq_zero_left hQ]
      _ = _ := by rw [neg_mul, mul_assoc]
  have h1' : ∀ T, Φ * (Ψ * T) = T := fun T => by rw [← mul_assoc, h1, one_mul]
  subst eP eQ
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, neg_mul, mul_neg, h1', h1, mul_one]
  abel

theorem unit_deriv {n r : ℕ} (φ : RealCoord n → Mat r) (hU : ∀ p, IsUnitary (φ p))
    (hφ : Differentiable ℝ φ) (p w : RealCoord n) :
    matMul (matConjTranspose (fderiv ℝ φ p w)) (φ p) +
      matMul (matConjTranspose (φ p)) (fderiv ℝ φ p w) = 0 := by
  have e : (fun q => matMul (matConjTranspose (φ q)) (φ q)) = fun _ => matId r :=
    funext (fun q => (hU q).1)
  have h := prod_fd (fun q => matConjTranspose (φ q)) φ p (ct_hd φ p (hφ p)) (hφ p) w
  rw [e, fderiv_const_apply, ct_fd φ p (hφ p)] at h
  exact h.symm


theorem toM_form01 {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) (v : RealCoord n) :
    toM (form01 α v) = (1 / 2 : ℂ) • toM (α v) + ((1 / 2 : ℂ) * Complex.I) • toM (α (complexStruct n v)) := by
  ext a b
  simp only [toM, Matrix.of_apply, form01_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem part5 (n r : ℕ) (φ : RealCoord n → Mat r) (A : ConnForm n r)
    (hU : ∀ p, IsUnitary (φ p)) (hC : ContDiff ℝ 2 φ) (hA : IsUnitaryConn A) (hD : Differentiable ℝ A) :
      IsUnitaryConn (gaugeAct φ A) ∧
      (∀ p v, conn01 (gaugeAct φ A) p v =
        matMul (matMul (matConjTranspose (φ p)) (conn01 A p v)) (φ p) +
        matMul (matConjTranspose (φ p)) (form01 (fderiv ℝ φ p) v)) ∧
      (∀ p u v, curvature (gaugeAct φ A) p u v =
        matMul (matMul (matConjTranspose (φ p)) (curvature A p u v)) (φ p)) ∧
      (IsIntegrableConn A → IsIntegrableConn (gaugeAct φ A)) := by
  have hφ : Differentiable ℝ φ := hC.differentiable (by norm_num)
  have hφ' : Differentiable ℝ (fderiv ℝ φ) := (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsym : ∀ p v u, fderiv ℝ (fderiv ℝ φ) p v u = fderiv ℝ (fderiv ℝ φ) p u v := by
    intro p v u
    exact (hC.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) v u
  have hPd : ∀ p w, Matrix.conjTranspose (toM (fderiv ℝ φ p w)) * toM (φ p) +
      Matrix.conjTranspose (toM (φ p)) * toM (fderiv ℝ φ p w) = 0 := by
    intro p w
    have := congrArg toM (unit_deriv φ hU hφ p w)
    simpa only [toM_add, toM_mul, toM_ct, toM_zero] using this
  have hc : ∀ p u v, curvature (gaugeAct φ A) p u v =
      matMul (matMul (matConjTranspose (φ p)) (curvature A p u v)) (φ p) := by
    intro p u v
    unfold curvature
    rw [gauge_fd φ A hφ hφ' hD p u v, gauge_fd φ A hφ hφ' hD p v u, gauge_apply φ A p u,
      gauge_apply φ A p v, hsym p v u]
    have h1 : toM (φ p) * Matrix.conjTranspose (toM (φ p)) = 1 := by
      have := congrArg toM (hU p).2
      simpa only [toM_mul, toM_ct, toM_id] using this
    apply toM_inj
    simp only [toM_add, toM_sub, toM_mul, toM_ct]
    exact core _ _ _ _ _ _ _ _ _ _ _ h1 (hPd p u) (hPd p v)
  refine ⟨?_, ?_, hc, ?_⟩
  · intro p v
    unfold IsSkewHermitian
    rw [gauge_apply]
    apply toM_inj
    have hAv := congrArg toM (hA p v)
    simp only [toM_ct, toM_neg] at hAv
    simp only [toM_ct, toM_add, toM_mul, toM_neg, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hAv]
    rw [eq_neg_of_add_eq_zero_left (hPd p v)]
    noncomm_ring
  · intro p v
    apply toM_inj
    show toM (form01 (gaugeAct φ A p) v) = _
    rw [toM_form01, gauge_apply, gauge_apply]
    simp only [conn01, toM_add, toM_mul, toM_form01]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
    abel
  · intro hI p u v
    have h0 := congrArg toM (hI p u v)
    unfold curvature02 at h0 ⊢
    rw [hc p u v, hc p (complexStruct n u) (complexStruct n v), hc p (complexStruct n u) v,
      hc p u (complexStruct n v)]
    apply toM_inj
    simp only [toM_rsmul, toM_add, toM_sub, toM_smul, toM_mul, toM_zero] at h0 ⊢
    calc _ = toM (matConjTranspose (φ p)) * ((1 / 4 : ℝ) • (toM (curvature A p u v) -
          toM (curvature A p (complexStruct n u) (complexStruct n v)) +
          Complex.I • toM (curvature A p (complexStruct n u) v) +
          Complex.I • toM (curvature A p u (complexStruct n v)))) * toM (φ p) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [h0]; simp

end OMA.X152833

theorem OMA.solution : type_of% @OMA.S_mo_152833.main :=
  ⟨OMA.X152833.part1, OMA.X152833.part2, OMA.X152833.part3, OMA.X152833.part4,
    OMA.X152833.part5, OMA.X152833.part6, OMA.X152833.part7⟩
