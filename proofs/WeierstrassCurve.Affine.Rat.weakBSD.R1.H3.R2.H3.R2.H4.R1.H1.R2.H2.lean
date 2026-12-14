import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R2
import Mathlib

/-! Weight-two Fricke translation preserves the good-prime Hecke eigenvalues.

Credit: @MoistGavin.
The statement and its reduction are due to @max-otc in lefttosolve2/open-math-agents#156429.
-/

open Complex Function Matrix ModularForm UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace FrickeHeckePreservation

/-- The determinant-one normalization of the Fricke matrix, with
axis scale `c = 1 / √N` at level `N`. -/
noncomputable def fricke (c : ℝ) (hc : 0 < c) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -c; c⁻¹, 0] (by
    simp [Matrix.det_fin_two, hc.ne'])

@[simp] private theorem fricke_det {c : ℝ} (hc : 0 < c) : (fricke c hc).det.val = 1 := by
  change (!![0, -c; c⁻¹, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
  simp [Matrix.det_fin_two, hc.ne']

private def axis (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨Complex.I * (y : ℂ), by simpa using hy⟩

private theorem fricke_denom {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    denom (fricke c hc) (axis (c * t) (mul_pos hc ht)) = Complex.I * (t : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  change ((c⁻¹ : ℝ) : ℂ) * (Complex.I * ((c * t : ℝ) : ℂ)) + 0 = _
  push_cast
  field_simp
  simp

private theorem fricke_det_pos {c : ℝ} (hc : 0 < c) :
    0 < ((fricke c hc : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
  change 0 < (fricke c hc).det.val
  rw [fricke_det hc]
  exact zero_lt_one

private theorem fricke_axis {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    fricke c hc • axis (c * t) (mul_pos hc ht) =
      axis (c * t⁻¹) (mul_pos hc (inv_pos.mpr ht)) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (fricke_det_pos hc), fricke_denom hc ht]
  change ((0 : ℂ) * _ + ((-c : ℝ) : ℂ)) / (Complex.I * (t : ℂ)) =
    Complex.I * ((c * t⁻¹ : ℝ) : ℂ)
  simp only [zero_mul, zero_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp
  linear_combination -(c : ℂ) * Complex.I_sq

/-- A weight-two Fricke transform at scale `c` evaluates on the axis
as minus the reflected function divided by the square of the height parameter. -/
theorem fricke_axis_identity (g : ℍ → ℂ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    g (ofComplex (Complex.I * ((c * t⁻¹ : ℝ) : ℂ))) =
      (t : ℂ)^2 * (-(g ∣[(2 : ℤ)] fricke c hc) (ofComplex (Complex.I * ((c * t : ℝ) : ℂ)))) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let z := axis (c * t) (mul_pos hc ht)
  let w := axis (c * t⁻¹) (mul_pos hc (inv_pos.mpr ht))
  have h := ModularForm.slash_apply (k := (2 : ℤ)) g (fricke c hc) z
  rw [fricke_det hc, show fricke c hc • z = w from fricke_axis hc ht,
      show denom (fricke c hc) z = _ from fricke_denom hc ht] at h
  have hsq : (Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ)^2) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  norm_num [UpperHalfPlane.σ, fricke_det_pos hc, _root_.zpow_neg, hsq] at h
  have hz : ofComplex (Complex.I * ((c * t : ℝ) : ℂ)) = z := by
    exact ofComplex_apply z
  have hw : ofComplex (Complex.I * ((c * t⁻¹ : ℝ) : ℂ)) = w := by
    exact ofComplex_apply w
  rw [hz, hw]
  field_simp at h
  linear_combination h

abbrev W (M : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; M, 0]
abbrev A (p b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, b; 0, p]
abbrev B (p : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![p, 0; 0, 1]

/-- The zero translate and the other diagonal Hecke representative are exchanged. -/
theorem swap_diagonal (M p : ℤ) :
    W M * A p 0 = B p * W M ∧ W M * B p = A p 0 * W M := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- For a nonzero residue, `c` is the representative with `M*b*c ≡ -1 (mod p)`.
The correction matrix has determinant one and lower-left entry divisible by `M`. -/
theorem swap_nondiagonal (M p b c : ℤ) (h : p ∣ M * b * c + 1) :
    ∃ γ : SL(2, ℤ), M ∣ γ 1 0 ∧ W M * A p b = (γ : Matrix (Fin 2) (Fin 2) ℤ) * A p c * W M := by
  obtain ⟨q, hq⟩ := h
  let γ : SL(2, ℤ) := ⟨!![p, -c; -(M * b), q], by
    rw [Matrix.det_fin_two]
    change p * q - (-c) * (-(M * b)) = 1
    linear_combination -hq⟩
  refine ⟨γ, ⟨-b, by change -(M * b) = M * (-b); ring⟩, ?_⟩
  change W M * A p b = (!![p, -c; -(M * b), q] * A p c) * W M
  have hprod : !![p, -c; -(M * b), q] * A p c = !![p, 0; -(M * b), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination -hq
  rw [hprod]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The nonzero residues are matched with the involution `b ↦ -M⁻¹ b⁻¹`. -/
theorem residue_involution {p : ℕ} [Fact p.Prime] (M : ℤ)
    (hM : (M : ZMod p) ≠ 0) :
    Function.Involutive (fun b : ZMod p ↦ -(M : ZMod p)⁻¹ * b⁻¹) := by
  intro b
  by_cases hb : b = 0
  · simp [hb]
  · simp only [_root_.mul_inv_rev, inv_neg, inv_inv]
    field_simp

/-- The selected residue satisfies the divisibility in `swap_nondiagonal`. -/
theorem swap_residue {p : ℕ} [Fact p.Prime] (M : ℤ)
    (hM : (M : ZMod p) ≠ 0) (b : ZMod p) (hb : b ≠ 0) :
    (p : ℤ) ∣ M * (b.val : ℤ) * ((-(M : ZMod p)⁻¹ * b⁻¹).val : ℤ) + 1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  simp only [ZMod.natCast_zmod_val]
  field_simp
  ring


private noncomputable def liftGL (C : Matrix (Fin 2) (Fin 2) ℤ) (hC : C.det ≠ 0) :
    GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (C.map (Int.castRingHom ℝ)) (by
    change ((Int.castRingHom ℝ).mapMatrix C).det ≠ 0
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hC)

@[simp] private theorem liftGL_coe (C : Matrix (Fin 2) (Fin 2) ℤ) (hC : C.det ≠ 0) :
    ((liftGL C hC : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      C.map (Int.castRingHom ℝ) := rfl

noncomputable def frickeAt (M : ℕ) (hM : M ≠ 0) : GL (Fin 2) ℝ :=
  liftGL (W M) (by simpa [Matrix.det_fin_two] using hM)

theorem frickeAt_det (M : ℕ) (hM : M ≠ 0) :
    ((frickeAt M hM : Matrix (Fin 2) (Fin 2) ℝ)).det = (M : ℝ) := by
  change ((Int.castRingHom ℝ).mapMatrix (W M)).det = (M : ℝ)
  rw [← RingHom.map_det]
  simp [Matrix.det_fin_two]

private noncomputable def heckeRep (p : ℕ) [hp : Fact p.Prime] :
    Option (ZMod p) → GL (Fin 2) ℝ
  | none => liftGL (B p) (by simpa [Matrix.det_fin_two] using hp.out.ne_zero)
  | some b => liftGL (A p b.val) (by simpa [Matrix.det_fin_two] using hp.out.ne_zero)

private def swapIndex {p : ℕ} [Fact p.Prime] (M : ℤ) : Option (ZMod p) → Option (ZMod p)
  | none => some 0
  | some b => if b = 0 then none else some (-(M : ZMod p)⁻¹ * b⁻¹)

private theorem swapIndex_involutive {p : ℕ} [Fact p.Prime] (M : ℤ) (hM : (M : ZMod p) ≠ 0) :
    Function.Involutive (swapIndex (p := p) M) := by
  intro b
  cases b with
  | none => simp [swapIndex]
  | some b =>
    by_cases hb : b = 0
    · simp [swapIndex, hb]
    · have hc : -(M : ZMod p)⁻¹ * b⁻¹ ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hM)) (inv_ne_zero hb)
      simpa only [swapIndex, if_neg hb, if_neg hc, Option.some.injEq] using
        residue_involution M hM b

private theorem swap_rep (M p : ℕ) [Fact p.Prime] (hM : M ≠ 0)
    (hMp : ((M : ℤ) : ZMod p) ≠ 0) (i : Option (ZMod p)) :
    ∃ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 M ∧
      frickeAt M hM * heckeRep p i =
        Matrix.SpecialLinearGroup.mapGL ℝ γ * heckeRep p (swapIndex M i) * frickeAt M hM := by
  cases i with
  | none =>
    refine ⟨1, (CongruenceSubgroup.Gamma0 M).one_mem, ?_⟩
    simp only [swapIndex, heckeRep, ZMod.val_zero, Nat.cast_zero, map_one, one_mul]
    apply Units.ext
    simpa only [frickeAt, Matrix.GeneralLinearGroup.coe_mul, liftGL_coe, Matrix.map_mul] using
      congrArg (Matrix.map · (Int.castRingHom ℝ)) (swap_diagonal M p).2
  | some b =>
    by_cases hb : b = 0
    · subst b
      refine ⟨1, (CongruenceSubgroup.Gamma0 M).one_mem, ?_⟩
      simp only [swapIndex, if_true, heckeRep, ZMod.val_zero, Nat.cast_zero, map_one, one_mul]
      apply Units.ext
      simpa only [frickeAt, Matrix.GeneralLinearGroup.coe_mul, liftGL_coe, Matrix.map_mul] using
        congrArg (Matrix.map · (Int.castRingHom ℝ)) (swap_diagonal M p).1
    · obtain ⟨γ, hγ, h⟩ := swap_nondiagonal M p _ _ (swap_residue (M := (M : ℤ)) hMp b hb)
      refine ⟨γ, CongruenceSubgroup.Gamma0_mem.mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hγ), ?_⟩
      simp only [swapIndex, if_neg hb, heckeRep]
      apply Units.ext
      simpa only [frickeAt, Matrix.GeneralLinearGroup.coe_mul, liftGL_coe,
        Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.map_mul, algebraMap_int_eq] using
        congrArg (Matrix.map · (Int.castRingHom ℝ)) h

/-- At weight two the unweighted sum of the standard right-slash
representatives has the usual Hecke normalization. -/
noncomputable def heckeSum (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ i : Option (ZMod p), f ∣[(2 : ℤ)] heckeRep p i

theorem heckeSum_neg (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ) :
    heckeSum p (-f) = -heckeSum p f := by
  simp only [heckeSum, SlashAction.neg_slash, Finset.sum_neg_distrib]

/-- The good-prime Hecke sum and Fricke slash commute on Γ₀(M)-invariant
functions. This uses the permutation of right-slash representatives. -/
theorem fricke_heckeSum (M p : ℕ) [Fact p.Prime] (hM : M ≠ 0)
    (hMp : ((M : ℤ) : ZMod p) ≠ 0) {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 M →
      f ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = f) :
    heckeSum p (f ∣[(2 : ℤ)] frickeAt M hM) = heckeSum p f ∣[(2 : ℤ)] frickeAt M hM := by
  let e := (swapIndex_involutive (M : ℤ) hMp).toPerm
  unfold heckeSum
  rw [SlashAction.sum_slash]
  calc
    _ = ∑ i : Option (ZMod p), (f ∣[(2 : ℤ)] heckeRep p (e i)) ∣[(2 : ℤ)] frickeAt M hM := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨γ, hγ, h⟩ := swap_rep M p hM hMp i
      rw [← SlashAction.slash_mul, h, SlashAction.slash_mul, SlashAction.slash_mul, hf γ hγ]
      rfl
    _ = _ := Equiv.sum_comp e (fun j : Option (ZMod p) ↦
      (f ∣[(2 : ℤ)] heckeRep p j) ∣[(2 : ℤ)] frickeAt M hM)



private theorem heckeRep_none_matrix (p : ℕ) [Fact p.Prime] :
    (heckeRep p none : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1] := by
  rw [heckeRep, liftGL_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem heckeRep_some_matrix (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    (heckeRep p (some b) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (b.val : ℝ); 0, (p : ℝ)] := by
  rw [heckeRep, liftGL_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem heckeRep_det (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) :
    ((heckeRep p i : Matrix (Fin 2) (Fin 2) ℝ)).det = (p : ℝ) := by
  cases i with
  | none => simp [heckeRep_none_matrix, Matrix.det_fin_two]
  | some b => simp [heckeRep_some_matrix, Matrix.det_fin_two]

private theorem heckeRep_det_pos (p : ℕ) [hp : Fact p.Prime] (i : Option (ZMod p)) :
    0 < (heckeRep p i).det.val := by
  change 0 < ((heckeRep p i : Matrix (Fin 2) (Fin 2) ℝ)).det
  rw [heckeRep_det]
  exact_mod_cast hp.out.pos

private theorem heckeRep_none_smul (p : ℕ) [Fact p.Prime] (z : ℍ) :
    ((heckeRep p none • z : ℍ) : ℂ) = (p : ℂ) * (z : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (heckeRep_det_pos p none) z]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, heckeRep_none_matrix]

private theorem heckeRep_some_smul (p : ℕ) [Fact p.Prime] (b : ZMod p) (z : ℍ) :
    ((heckeRep p (some b) • z : ℍ) : ℂ) = ((z : ℂ) + (b.val : ℂ)) / (p : ℂ) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (heckeRep_det_pos p (some b)) z]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, heckeRep_some_matrix, -ZMod.natCast_val]

private theorem heckeRep_none_slash (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(2 : ℤ)] heckeRep p none) z = (p : ℂ) * f (heckeRep p none • z) := by
  rw [ModularForm.slash_apply]
  have hdet : (heckeRep p none).det.val = (p : ℝ) := heckeRep_det p none
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  norm_num [UpperHalfPlane.σ, hpos, hdet, UpperHalfPlane.denom, heckeRep_none_matrix, mul_comm]

private theorem heckeRep_some_slash (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ) (b : ZMod p) (z : ℍ) :
    (f ∣[(2 : ℤ)] heckeRep p (some b)) z = (p : ℂ)⁻¹ * f (heckeRep p (some b) • z) := by
  rw [ModularForm.slash_apply]
  have hdet : (heckeRep p (some b)).det.val = (p : ℝ) := heckeRep_det p (some b)
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  norm_num [UpperHalfPlane.σ, hpos, hdet, UpperHalfPlane.denom, heckeRep_some_matrix, _root_.zpow_neg]
  field_simp

private theorem heckeRep_none_qParam (p : ℕ) [Fact p.Prime] (z : ℍ) (n : ℕ) :
    Periodic.qParam 1 (↑(heckeRep p none • z) : ℂ) ^ n =
      Periodic.qParam 1 (z : ℂ) ^ (p * n) := by
  rw [heckeRep_none_smul]
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private theorem heckeRep_some_qParam (p : ℕ) [Fact p.Prime] (b : ZMod p) (z : ℍ) (n : ℕ) :
    Periodic.qParam 1 (↑(heckeRep p (some b) • z) : ℂ) ^ n =
      ZMod.stdAddChar ((n : ZMod p) * b) * Periodic.qParam p (z : ℂ) ^ n := by
  let j : ℤ := (n : ℤ) * (b.val : ℤ)
  have hj : (j : ZMod p) = (n : ZMod p) * b := by simp [j]
  rw [← hj, ZMod.stdAddChar_coe, heckeRep_some_smul]
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  dsimp only [j]
  push_cast
  ring

private theorem qParam_p_mul {p : ℕ} (hp : p ≠ 0) (n : ℕ) (z : ℍ) :
    Periodic.qParam p (z : ℂ) ^ (p * n) = Periodic.qParam 1 (z : ℂ) ^ n := by
  unfold Periodic.qParam
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem hasSum_at_multiples {p : ℕ} (hp : 0 < p)
    {b : ℕ → ℂ} {v : ℂ} (hb : ∀ n, ¬p ∣ n → b n = 0) :
    HasSum (fun n ↦ b (p * n)) v ↔ HasSum b v := by
  have hinj : Injective (fun n : ℕ ↦ p * n) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp h
  exact hinj.hasSum_iff (fun n hn ↦ hb n (fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩))

/-- A convergent width-one Fourier expansion gives the Fourier expansion
of the unbundled weight-two Hecke sum. -/
theorem hasSum_heckeSum {p : ℕ} [hp : Fact p.Prime] {f : ℍ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ z : ℍ, HasSum (fun n ↦ a n * Periodic.qParam 1 (z : ℂ) ^ n) (f z)) (z : ℍ) :
    HasSum (fun n ↦ (a (p * n) + (if p ∣ n then (p : ℂ) * a (n / p) else 0)) *
      Periodic.qParam 1 (z : ℂ) ^ n) (heckeSum p f z) := by
  let q := Periodic.qParam 1 (z : ℂ)
  let Q := Periodic.qParam p (z : ℂ)
  have hdiag : HasSum (fun n ↦ (if p ∣ n then (p : ℂ) * a (n / p) else 0) * q ^ n)
      ((f ∣[(2 : ℤ)] heckeRep p none) z) := by
    rw [heckeRep_none_slash]
    apply (hasSum_at_multiples (p := p) hp.out.pos (fun n hn ↦ ?_)).mp
    · refine ((ha (heckeRep p none • z)).mul_left (p : ℂ)).congr_fun fun n ↦ ?_
      simp [heckeRep_none_qParam, hp.out.pos, q, mul_assoc]
    · simp [hn]
  have htranslate (b : ZMod p) :
      HasSum (fun n ↦ (p : ℂ)⁻¹ * (a n * (ZMod.stdAddChar ((n : ZMod p) * b) * Q ^ n)))
        ((f ∣[(2 : ℤ)] heckeRep p (some b)) z) := by
    rw [heckeRep_some_slash]
    simpa only [heckeRep_some_qParam, Q] using
      (ha (heckeRep p (some b) • z)).mul_left (p : ℂ)⁻¹
  have htranslateSum : HasSum (fun n ↦ (if p ∣ n then a n else 0) * Q ^ n)
      (∑ b : ZMod p, (f ∣[(2 : ℤ)] heckeRep p (some b)) z) := by
    refine (hasSum_sum (s := Finset.univ) fun b _ ↦ htranslate b).congr_fun fun n ↦ ?_
    have horth := AddChar.sum_mulShift (n : ZMod p) (ZMod.isPrimitive_stdAddChar p)
    simp only [ZMod.natCast_eq_zero_iff, ZMod.card] at horth
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [show (∑ b : ZMod p, ZMod.stdAddChar ((n : ZMod p) * b)) = _ from
      by simpa only [mul_comm (n : ZMod p)] using horth]
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    by_cases hn : p ∣ n <;> simp [hn, hp', mul_assoc, mul_left_comm]
  have hsmall : HasSum (fun n ↦ a (p * n) * q ^ n)
      (∑ b : ZMod p, (f ∣[(2 : ℤ)] heckeRep p (some b)) z) := by
    apply (hasSum_at_multiples (p := p) hp.out.pos (fun n hn ↦ ?_)).mpr htranslateSum |>.congr_fun
    · intro n
      simp [qParam_p_mul hp.out.ne_zero, Q, q]
    · simp [hn]
  simpa only [heckeSum, Finset.sum_apply, Fintype.sum_option, add_mul, add_comm] using hsmall.add hdiag


/-- On weight-two cusp forms the slash-sum eigenvalue equation is equivalent
to the positive-index Hecke recurrence used in the Fricke reduction. -/
theorem heckeSum_eq_smul_iff {p N : ℕ} [Fact p.Prime] [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (l : ℂ) :
    heckeSum p (f : ℍ → ℂ) = l • (f : ℍ → ℂ) ↔
      ∀ n : ℕ, 1 ≤ n →
        (qExpansion 1 f).coeff (p * n) +
          (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n / p) else 0) =
            l * (qExpansion 1 f).coeff n := by
  let a (n : ℕ) := (qExpansion 1 f).coeff n
  let b (n : ℕ) := a (p * n) + (if p ∣ n then (p : ℂ) * a (n / p) else 0)
  let g : CuspForm (CongruenceSubgroup.Gamma0 N) 2 := l • f
  have hper : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  have ha (z : ℍ) : HasSum (fun n ↦ a n * Periodic.qParam 1 (z : ℂ) ^ n) (f z) :=
    ModularForm.hasSum_qExpansion f one_pos hper z
  have hb (z : ℍ) : HasSum (fun n ↦ b n * Periodic.qParam 1 (z : ℂ) ^ n)
      (heckeSum p (f : ℍ → ℂ) z) := hasSum_heckeSum ha z
  have hg (z : ℍ) : HasSum (fun n ↦ (l * a n) * Periodic.qParam 1 (z : ℂ) ^ n) (g z) := by
    change HasSum _ (l * f z)
    simpa only [mul_assoc] using (ha z).mul_left l
  constructor
  · intro heigen n _
    have hmap (z : ℍ) : HasSum (fun m ↦ b m • Periodic.qParam 1 (z : ℂ) ^ m) (g z) := by
      simpa only [smul_eq_mul, heigen, g, FunLike.coe_smul] using hb z
    have hbCoeff := ModularFormClass.qExpansion_coeff_unique (f := g) one_pos hper hmap n
    have hgCoeff := ModularFormClass.qExpansion_coeff_unique (f := g)
      (c := fun m ↦ l * a m) one_pos hper
      (fun z ↦ by simpa only [smul_eq_mul] using hg z) n
    exact hbCoeff.trans hgCoeff.symm
  · intro heigen
    have heq (n : ℕ) : b n = l * a n := by
      rcases eq_or_ne n 0 with rfl | hn
      · have hzero : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero f one_pos hper
        simp [b, hzero]
      · exact heigen n (Nat.one_le_iff_ne_zero.mpr hn)
    funext z
    exact ((hb z).congr_fun (fun n ↦ by rw [heq])).unique (hg z)

private theorem conjugate_integer (M : ℕ) (g : SL(2, ℤ)) (hg : g ∈ CongruenceSubgroup.Gamma0 M) :
    ∃ d : SL(2, ℤ), d ∈ CongruenceSubgroup.Gamma0 M ∧
      W M * (g : Matrix _ _ ℤ) = (d : Matrix _ _ ℤ) * W M ∧
      W M * (d : Matrix _ _ ℤ) = (g : Matrix _ _ ℤ) * W M := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hg)
  have hdet := g.property
  rw [Matrix.det_fin_two] at hdet
  let d : SL(2, ℤ) := ⟨!![g 1 1, -c; -(M : ℤ) * g 0 1, g 0 0], by
    rw [Matrix.det_fin_two]
    change g 1 1 * g 0 0 - (-c) * (-(M : ℤ) * g 0 1) = 1
    rw [hc] at hdet
    linear_combination hdet⟩
  refine ⟨d, CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ⟨-(g 0 1), by change -(M : ℤ) * g 0 1 = M * -(g 0 1); ring⟩), ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [d, W, Matrix.mul_apply, Fin.sum_univ_two, hc, mul_comm]

abbrev level (M : ℕ) :=
  (CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private theorem exchange (M : ℕ) (hM : M ≠ 0) (x : GL (Fin 2) ℝ) (hx : x ∈ level M) :
    ∃ y ∈ level M, frickeAt M hM * x = y * frickeAt M hM ∧
      frickeAt M hM * y = x * frickeAt M hM := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨d, hd, h₁, h₂⟩ := conjugate_integer M g hg
  refine ⟨_, ⟨d, hd, rfl⟩, ?_, ?_⟩
  all_goals
    apply Units.ext
    change (W (M : ℤ)).map (Int.castRingHom ℝ) * _ = _ * (W (M : ℤ)).map (Int.castRingHom ℝ)
    simp only [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, algebraMap_int_eq]
  · exact (Matrix.map_mul ..).symm.trans
      ((congrArg (Matrix.map · (Int.castRingHom ℝ)) h₁).trans (Matrix.map_mul ..))
  · exact (Matrix.map_mul ..).symm.trans
      ((congrArg (Matrix.map · (Int.castRingHom ℝ)) h₂).trans (Matrix.map_mul ..))

/-- The Fricke matrix normalizes the real image of the integral level group. -/
theorem normalizes (M : ℕ) (hM : M ≠ 0) :
    frickeAt M hM ∈ Subgroup.normalizer (level M) := by
  let w := frickeAt M hM
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy, _⟩ := exchange M hM x hx
    simpa [hxy] using (show y ∈ level M from hy)
  · intro hx
    obtain ⟨y, hy, _, hxy⟩ := exchange M hM _ hx
    have h : w * y = w * x := by simpa [w, mul_assoc] using hxy
    exact mul_left_cancel h ▸ hy

/-- Translate a cusp form by Fricke at the original level in any integral weight. -/
noncomputable def frickeCusp (M : ℕ) (hM : M ≠ 0) {k : ℤ}
    (f : CuspForm (CongruenceSubgroup.Gamma0 M) k) : CuspForm (CongruenceSubgroup.Gamma0 M) k :=
  (CuspForm.translate f (frickeAt M hM)).copy ((f : ℍ → ℂ) ∣[k] frickeAt M hM) rfl
    (by
      apply Eq.symm
      apply Subgroup.conjAct_pointwise_smul_eq_self
      apply Subgroup.inv_mem
      exact normalizes M hM)
@[simp] theorem coe_frickeCusp (M : ℕ) (hM : M ≠ 0) {k : ℤ}
    (f : CuspForm (CongruenceSubgroup.Gamma0 M) k) :
    (frickeCusp M hM f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[k] frickeAt M hM := rfl

private noncomputable def scalarGL (t : ℝ) (ht : 0 < t) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![t, 0; 0, t] (by simp [Matrix.det_fin_two, ht.ne'])

private theorem slash_scalar_two (t : ℝ) (ht : 0 < t) (f : ℍ → ℂ) :
    f ∣[(2 : ℤ)] scalarGL t ht = f := by
  have hd : (scalarGL t ht).det.val = t * t := by
    change (!![t, 0; 0, t] : Matrix (Fin 2) (Fin 2) ℝ).det = _
    simp [Matrix.det_fin_two]
  have hp : 0 < (scalarGL t ht).det.val := hd.symm ▸ mul_pos ht ht
  have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  funext z
  have hd' : denom (scalarGL t ht) z = (t : ℂ) := by
    change (0 : ℂ) * (z : ℂ) + (t : ℂ) = (t : ℂ)
    simp
  have hz : scalarGL t ht • z = z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hp, hd']
    change ((t : ℂ) * _ + 0) / t = _
    field_simp
    ring
  rw [ModularForm.slash_apply, hz, hd', hd]
  have hσ (x : ℂ) : σ (scalarGL t ht) x = x := by
    have hmatrix : 0 < ((scalarGL t ht).val).det := hp
    simp [UpperHalfPlane.σ, hmatrix]
  rw [hσ, abs_of_pos (mul_pos ht ht)]
  norm_num [_root_.zpow_neg, Complex.ofReal_mul]
  field_simp

/-- At weight two, the integral and the determinant-one normalizations of
Fricke have the same slash action. -/
theorem slash_normalized (M : ℕ) (hM : M ≠ 0) (f : ℍ → ℂ) :
    f ∣[(2 : ℤ)] fricke (Real.sqrt (M : ℝ))⁻¹ (by positivity) =
      f ∣[(2 : ℤ)] frickeAt M hM := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM
  let t := Real.sqrt (M : ℝ)
  have ht : 0 < t := Real.sqrt_pos.mpr hm
  have hsq : t * t = (M : ℝ) := Real.mul_self_sqrt hm.le
  have hw : fricke t⁻¹ (inv_pos.mpr ht) =
      scalarGL t⁻¹ (inv_pos.mpr ht) * frickeAt M hM := by
    apply Units.ext
    change !![0, -t⁻¹; (t⁻¹)⁻¹, 0] =
      !![t⁻¹, 0; 0, t⁻¹] * (W (M : ℤ)).map (Int.castRingHom ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fin.sum_univ_two, ← hsq, ht.ne']
  rw [hw, SlashAction.slash_mul, slash_scalar_two]

theorem coe_frickeCusp_normalized (M : ℕ) (hM : M ≠ 0)
    (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) :
    (frickeCusp M hM f : ℍ → ℂ) =
      (f : ℍ → ℂ) ∣[(2 : ℤ)] fricke (Real.sqrt (M : ℝ))⁻¹ (by positivity) :=
  (slash_normalized M hM f).symm

end FrickeHeckePreservation

open FrickeHeckePreservation

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R2.H2 := by
  intro M _ f l hEigen
  let hM : M ≠ 0 := NeZero.ne M
  let c : ℝ := (Real.sqrt (M : ℝ))⁻¹
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  let g₀ := frickeCusp M hM f
  let g := -g₀
  refine ⟨c, g, hc, ?_, ?_⟩
  · intro p hp hpM
    let : Fact p.Prime := ⟨hp⟩
    apply (heckeSum_eq_smul_iff (p := p) g (l p)).mp
    have hMp : ((M : ℤ) : ZMod p) ≠ 0 := by
      simpa only [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff] using hpM
    have hInv (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 M) :
        (f : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ = (f : ℍ → ℂ) :=
      f.slash_action_eq' _ ⟨γ, hγ, rfl⟩
    have hF : heckeSum p (f : ℍ → ℂ) = l p • (f : ℍ → ℂ) :=
      (heckeSum_eq_smul_iff (p := p) f (l p)).mpr (hEigen p hp hpM)
    have hPositive : 0 < ((frickeAt M hM : Matrix (Fin 2) (Fin 2) ℝ)).det := by
      rw [frickeAt_det]
      exact_mod_cast Nat.pos_of_ne_zero hM
    have hG : heckeSum p (g₀ : ℍ → ℂ) = l p • (g₀ : ℍ → ℂ) := by
      dsimp only [g₀]
      rw [coe_frickeCusp, fricke_heckeSum M p hM hMp hInv, hF, ModularForm.smul_slash]
      simp [UpperHalfPlane.σ, hPositive]
    simp only [g, FunLike.coe_neg, heckeSum_neg, hG, smul_neg]
  · intro t ht
    have h := fricke_axis_identity (f : ℍ → ℂ) hc ht
    simpa only [g, FunLike.coe_neg, Pi.neg_apply, g₀, coe_frickeCusp_normalized, c] using h

