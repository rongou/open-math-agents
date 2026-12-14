import OMAStatements.S_mo_182420
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-
Crux. For every natural number r there exist a type X in universe u, a Hausdorff
paracompact topology on X, a point x : X and a pair Q of complex vector bundles
on X with equal fiber ranks at x such that for every pair R of complex vector
bundles on X, [R] = [Q] in KGroup X implies r < finrank ℂ (R.1.val.Fiber x).
The sphere index integrates the odd alternating trace of the logarithmic
derivative of a clutching map. It vanishes when the degree exceeds the real
dimension of the matrix algebra. Clifford multiplication gives a clutching
map with nonzero index. The universal pair would impose a single rank bound
on every class of virtual rank zero by restriction to a point.
-/

open scoped BigOperators ContDiff Topology
open Set MeasureTheory Filter

noncomputable section

private def alternatingMatrixTrace (d r : ℕ) :
    Matrix (Fin r) (Fin r) ℂ [⋀^Fin d]→ₗ[ℝ] ℂ :=
  (Matrix.traceLinearMap (α := ℝ) (R := ℂ) (n := Fin r)).compAlternatingMap
    (MultilinearMap.mkPiAlgebraFin ℝ d (Matrix (Fin r) (Fin r) ℂ)).alternatization

private theorem alternatingMatrixTrace_zero (d r : ℕ) (h : 2 * r * r < d) :
    alternatingMatrixTrace d r = 0 := by
  ext a
  change alternatingMatrixTrace d r a = 0
  apply (alternatingMatrixTrace d r).map_linearDependent a
  intro hi
  have hc := hi.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Complex.finrank_real_complex] at hc
  have hm : r * r * 2 = 2 * r * r := by ring
  omega

private theorem alternatingMatrixTrace_apply (d r : ℕ)
    (a : Fin d → Matrix (Fin r) (Fin r) ℂ) :
    alternatingMatrixTrace d r a =
      ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • (List.ofFn (a ∘ σ)).prod.trace := by
  simp [alternatingMatrixTrace, MultilinearMap.alternatization_apply,
    MultilinearMap.mkPiAlgebraFin_apply, Matrix.traceLinearMap, Function.comp_def]

private theorem trace_rotate {m r : ℕ} (a : Fin (m + 1) → Matrix (Fin r) (Fin r) ℂ) :
    (List.ofFn (a ∘ finRotate (m + 1))).prod.trace = (List.ofFn a).prod.trace := by
  have hrot (i : Fin m) : finRotate (m + 1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  conv_rhs => rw [List.ofFn_succ]
  rw [List.ofFn_succ' (a ∘ finRotate (m + 1)), List.prod_concat, List.prod_cons]
  simp only [Function.comp_apply, hrot, finRotate_last]
  exact Matrix.trace_mul_comm _ _

private theorem alternatingMatrixTrace_even (m r : ℕ) (hm : Odd m) :
    alternatingMatrixTrace (m + 1) r = 0 := by
  ext a
  change alternatingMatrixTrace (m + 1) r a = 0
  rw [alternatingMatrixTrace_apply]
  let ρ := finRotate (m + 1)
  let F (σ : Equiv.Perm (Fin (m + 1))) : ℂ :=
    Equiv.Perm.sign σ • (List.ofFn (a ∘ σ)).prod.trace
  let e := Equiv.mulRight ρ
  have hρ : Equiv.Perm.sign ρ = -1 := by
    change Equiv.Perm.sign (finRotate (m + 1)) = -1
    rw [sign_finRotate, Nat.add_sub_cancel]
    exact hm.neg_one_pow
  have hF (σ : Equiv.Perm (Fin (m + 1))) : F (e σ) = -F σ := by
    change Equiv.Perm.sign (σ * ρ) • (List.ofFn (a ∘ ⇑(σ * ρ))).prod.trace = -F σ
    have hcomp : a ∘ ⇑(σ * ρ) = (a ∘ σ) ∘ ρ := rfl
    rw [hcomp, trace_rotate, map_mul, hρ]
    simp [F, mul_smul]
  change ∑ σ, F σ = 0
  have hsum : (∑ σ, F (e σ)) = ∑ σ, F σ := Equiv.sum_comp e F
  simp_rw [hF, Finset.sum_neg_distrib] at hsum
  linear_combination -(1 / 2 : ℂ) * hsum

open Equiv


private def insertPermutation (n : ℕ) :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) := by
  let e (q : Fin (n + 1) × Perm (Fin n)) : Perm (Fin (n + 1)) :=
    q.1.cycleRange.symm * Perm.decomposeFin.symm (0, q.2)
  refine Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · have e0 (q : Fin (n + 1) × Perm (Fin n)) : e q 0 = q.1 := by
      simp [e, Perm.mul_apply, Fin.cycleRange_symm_zero]
    intro p q hpq
    have hp : p.1 = q.1 := by
      rw [← e0 p, ← e0 q, hpq]
    have hq : p.2 = q.2 := by
      have h : p.1.cycleRange.symm * Perm.decomposeFin.symm (0, p.2) =
          p.1.cycleRange.symm * Perm.decomposeFin.symm (0, q.2) := by
        simpa [e, ← hp] using hpq
      have he : Perm.decomposeFin.symm (0, p.2) = Perm.decomposeFin.symm (0, q.2) :=
        mul_left_cancel h
      have hpairs : ((0 : Fin (n + 1)), p.2) = (0, q.2) :=
        Perm.decomposeFin.symm.injective he
      exact (Prod.mk.inj hpairs).2
    exact Prod.ext hp hq
  · exact Fintype.card_congr Perm.decomposeFin.symm

private theorem insertPermutation_zero {n : ℕ} (i : Fin (n + 1)) (σ : Perm (Fin n)) :
    insertPermutation n (i, σ) 0 = i := by
  change (i.cycleRange.symm * Perm.decomposeFin.symm (0, σ)) 0 = i
  simp [Perm.mul_apply, Fin.cycleRange_symm_zero]

private theorem insertPermutation_succ {n : ℕ} (i : Fin (n + 1)) (σ : Perm (Fin n))
    (j : Fin n) : insertPermutation n (i, σ) j.succ = i.succAbove (σ j) := by
  change (i.cycleRange.symm * Perm.decomposeFin.symm (0, σ)) j.succ = _
  simp [Perm.mul_apply, Fin.cycleRange_symm_succ]

private theorem insertPermutation_sign {n : ℕ} (i : Fin (n + 1)) (σ : Perm (Fin n)) :
    Perm.sign (insertPermutation n (i, σ)) = (-1 : ℤˣ) ^ i.val * Perm.sign σ := by
  change Perm.sign (i.cycleRange⁻¹ * Perm.decomposeFin.symm (0, σ)) = _
  simp [Fin.sign_cycleRange]

private theorem sum_insertPermutation {n : ℕ} {A B : Type*} [AddCommGroup B]
    (f : (Fin (n + 1) → A) → B) (v : Fin (n + 1) → A) :
    (∑ i : Fin (n + 1), (-1 : ℤˣ) ^ i.val •
      (∑ σ : Perm (Fin n), Perm.sign σ • f (Fin.cons (v i) ((i.removeNth v) ∘ σ)))) =
    ∑ τ : Perm (Fin (n + 1)), Perm.sign τ • f (v ∘ τ) := by
  let F (τ : Perm (Fin (n + 1))) : B := Perm.sign τ • f (v ∘ τ)
  change _ = ∑ τ, F τ
  rw [← Equiv.sum_comp (insertPermutation n) F, Fintype.sum_prod_type]
  simp only [Finset.smul_sum, F]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun σ hσ => ?_
  rw [insertPermutation_sign, mul_smul]
  apply congrArg (fun w => (-1 : ℤˣ) ^ i.val • (Perm.sign σ • f w))
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [insertPermutation_zero]
  · simp [Fin.removeNth, insertPermutation_succ]

private theorem sum_permutedAlternation {n : ℕ} {A B : Type*} [AddCommGroup B]
    (f : (Fin n → A) → B) (v : Fin n → A) (ρ : Perm (Fin n)) :
    (∑ σ : Perm (Fin n), Perm.sign σ • f (v ∘ σ ∘ ρ)) =
      Perm.sign ρ • ∑ σ : Perm (Fin n), Perm.sign σ • f (v ∘ σ) := by
  let e := Equiv.mulRight ρ
  let F (σ : Perm (Fin n)) := Perm.sign σ • f (v ∘ σ)
  have h (σ : Perm (Fin n)) :
      Perm.sign σ • f (v ∘ σ ∘ ρ) = Perm.sign ρ • F (e σ) := by
    change Perm.sign σ • f (v ∘ σ ∘ ρ) =
      Perm.sign ρ • (Perm.sign (σ * ρ) • f (v ∘ σ ∘ ρ))
    rw [map_mul, ← mul_smul]
    congr 1
    rw [mul_left_comm, ← pow_two, Int.units_pow_two, mul_one]
  simp_rw [h, ← Finset.smul_sum, Equiv.sum_comp e F, F]

private theorem rotateInsertMul {A : Type*} [Monoid A] (a : A) :
    ∀ {n : ℕ} (j : Fin n) (v : Fin n → A),
      (List.ofFn (Function.update v j (a * v j))).prod =
        (List.ofFn (Fin.cons a v ∘ j.castSucc.cycleRange)).prod
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, v => by
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.castSucc_zero, Fin.cycleRange_zero, Perm.coe_one, Function.comp_id,
        List.ofFn_cons, List.prod_cons]
      rw [List.ofFn_succ]
      simp only [List.prod_cons, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
      conv_rhs => rw [List.ofFn_succ (f := v), List.prod_cons]
      exact mul_assoc _ _ _
    · have hzero : (Fin.cons a v ∘ k.succ.castSucc.cycleRange) 0 = v 0 := by
        have hk : (0 : Fin (n + 2)) < k.succ.castSucc := Nat.zero_lt_succ _
        rw [Function.comp_apply, Fin.cycleRange_of_lt hk, zero_add, ← Fin.succ_zero_eq_one,
          Fin.cons_succ]
      have htail : (fun i : Fin (n + 1) => (Fin.cons a v ∘ k.succ.castSucc.cycleRange) i.succ)
          = Fin.cons a (fun i => v i.succ) ∘ k.castSucc.cycleRange := by
        funext i
        simp only [Function.comp_apply]
        by_cases hi : i = k.castSucc
        · subst i
          rw [show k.castSucc.succ = k.succ.castSucc from rfl]
          simp
        · rcases lt_or_gt_of_ne hi with hi | hi
          · have h' : i.succ < k.succ.castSucc := by simpa only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Nat.add_lt_add_iff_right] using hi
            rw [Fin.cycleRange_of_lt h', Fin.cycleRange_of_lt hi]
            have h₁ : i + 1 = (i.castLT (by omega : i.val < n)).succ := by
              apply Fin.ext
              rw [Fin.val_add_one_of_lt' (by
                simp only [Fin.lt_def, Fin.val_castSucc] at hi
                omega)]
              rfl
            have h₂ : i.succ + 1 = ((i.castLT (by omega : i.val < n)).succ).succ := by
              apply Fin.ext
              rw [Fin.val_add_one_of_lt' (by
                simp only [Fin.lt_def, Fin.val_castSucc] at hi
                simp only [Fin.val_succ]
                omega)]
              rfl
            rw [h₁, h₂, Fin.cons_succ, Fin.cons_succ]
          · have h' : k.succ.castSucc < i.succ := by simpa only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Nat.add_lt_add_iff_right] using hi
            rw [Fin.cycleRange_of_gt h', Fin.cycleRange_of_gt hi, Fin.cons_succ]
            obtain ⟨z, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hi))
            rfl
      have hup : (fun i : Fin n => Function.update v k.succ (a * v k.succ) i.succ) =
          Function.update (fun i : Fin n => v i.succ) k (a * v k.succ) := by
        funext i
        by_cases h : i = k
        · subst i
          simp
        · simp [Function.update_of_ne, h]
      rw [List.ofFn_succ, List.ofFn_succ (f := Fin.cons a v ∘ _), List.prod_cons, List.prod_cons,
        hzero, Function.update_of_ne (Fin.succ_ne_zero k).symm, hup]
      rw [htail, rotateInsertMul a k]

private theorem traceInsertionSum {m r : ℕ} (hm : Odd m)
    (v : Fin (m + 1) → Matrix (Fin r) (Fin r) ℂ) :
    (∑ i : Fin (m + 1), (-1 : ℤˣ) ^ i.val • ∑ j : Fin m,
      alternatingMatrixTrace m r
        (Function.update (i.removeNth v) j (v i * i.removeNth v j))) = 0 := by
  let M := Matrix (Fin r) (Fin r) ℂ
  let T (w : Fin (m + 1) → M) := (List.ofFn w).prod.trace
  have hi (i : Fin (m + 1)) :
      (∑ j : Fin m, alternatingMatrixTrace m r
        (Function.update (i.removeNth v) j (v i * i.removeNth v j))) =
      ∑ j : Fin m, ∑ σ : Perm (Fin m), Perm.sign σ •
        T (Fin.cons (v i) (i.removeNth v ∘ σ) ∘ j.castSucc.cycleRange) := by
    simp only [alternatingMatrixTrace_apply]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let w := i.removeNth v
    let F (j : Fin m) := Perm.sign σ •
      (List.ofFn (Function.update w j (v i * w j) ∘ σ)).prod.trace
    change (∑ j, F j) = _
    rw [← Equiv.sum_comp σ F]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, Function.update_comp_eq_of_injective w σ.injective, T]
    exact congrArg (fun x : M => Perm.sign σ • x.trace)
      (rotateInsertMul (v i) j (w ∘ σ))
  simp_rw [hi, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp_rw [← Finset.smul_sum]
  rw [sum_insertPermutation (fun w => T (w ∘ j.castSucc.cycleRange))]
  refine (sum_permutedAlternation T v j.castSucc.cycleRange).trans ?_
  change Perm.sign j.castSucc.cycleRange •
      (∑ τ : Perm (Fin (m + 1)), Perm.sign τ • (List.ofFn (v ∘ τ)).prod.trace) = 0
  rw [← alternatingMatrixTrace_apply, alternatingMatrixTrace_even _ _ hm]
  simp

open scoped Matrix.Norms.Operator
open ContinuousLinearMap

private abbrev CMat (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

private def continuousAltTrace (m r : ℕ) : CMat r [⋀^Fin m]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.alternatization
    (ContinuousLinearMap.compContinuousMultilinearMap
      ((Matrix.traceLinearMap (α := ℝ) (R := ℂ) (n := Fin r)).toContinuousLinearMap)
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ m (CMat r)))

private theorem continuousAltTrace_apply (m r : ℕ) (v : Fin m → CMat r) :
    continuousAltTrace m r v = alternatingMatrixTrace m r v := by
  simp [continuousAltTrace, ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, alternatingMatrixTrace_apply]

private def maurerTrace (m r : ℕ) (x : CMat r) : CMat r [⋀^Fin m]→L[ℝ] ℂ :=
  (continuousAltTrace m r).compContinuousLinearMap (ContinuousLinearMap.mul ℝ (CMat r) (Ring.inverse x))

private theorem maurerTrace_diff {m r : ℕ} (x : (CMat r)ˣ) :
    DifferentiableAt ℝ (maurerTrace m r) (x : CMat r) := by
  exact DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap (differentiableAt_const _)
    ((ContinuousLinearMap.mul ℝ (CMat r)).differentiableAt.comp _
      (hasFDerivAt_ringInverse x).differentiableAt)

private theorem maurerTrace_fderiv {m r : ℕ} (x : (CMat r)ˣ) (a : CMat r)
    (v : Fin m → CMat r) :
    fderiv ℝ (fun y => maurerTrace m r y v) (x : CMat r) a =
      - ∑ j, alternatingMatrixTrace m r
        (Function.update (fun i => (↑x⁻¹ : CMat r) * v i) j
          (((↑x⁻¹ : CMat r) * a) * ((↑x⁻¹ : CMat r) * v j))) := by
  have hf : fderiv ℝ (fun y => maurerTrace m r y v) (x : CMat r) a =
      fderiv ℝ (maurerTrace m r) (x : CMat r) a v :=
    fderiv_continuousAlternatingMap_apply_const_apply (maurerTrace_diff (m := m) x) v a
  refine hf.trans ?_
  let A := ContinuousLinearMap.mul ℝ (CMat r)
  have hA := A.hasFDerivAt.comp (x : CMat r) (hasFDerivAt_ringInverse (𝕜 := ℝ) x)
  let B := continuousAltTrace m r
  have hconst : HasFDerivAt (fun _ : CMat r => B)
      (0 : CMat r →L[ℝ] (CMat r [⋀^Fin m]→L[ℝ] ℂ)) (x : CMat r) :=
    hasFDerivAt_const _ _
  have hB := (hconst.continuousAlternatingMapCompContinuousLinearMap hA).fderiv
  erw [ContinuousLinearMap.comp_zero, zero_add] at hB
  have he := congrArg (fun D : CMat r →L[ℝ] (CMat r [⋀^Fin m]→L[ℝ] ℂ) => D a v) hB
  refine he.trans ?_
  change ((B.fderivCompContinuousLinearMap ((A ∘ Ring.inverse) ↑x))
    (A (-(((mulLeftRight ℝ (CMat r)) (↑x⁻¹ : CMat r)) (↑x⁻¹ : CMat r)) a))) v = _
  erw [ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
  simp only [Function.comp_apply, Ring.inverse_unit]
  have hAapply (y z : CMat r) : A y z = y * z := rfl
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let w := fun i => (↑x⁻¹ : CMat r) * v i
  let c := ((↑x⁻¹ : CMat r) * a) * ((↑x⁻¹ : CMat r) * v j)
  have hneg : B (Function.update w j (-c)) = -alternatingMatrixTrace m r (Function.update w j c) :=
    (B.toAlternatingMap.map_update_neg w j c).trans
      (congrArg Neg.neg (continuousAltTrace_apply m r (Function.update w j c)))
  refine Eq.trans ?_ hneg
  congr 1
  funext i
  by_cases h : i = j
  · subst i
    simp [w, c, hAapply, mul_assoc, mulLeftRight_apply, neg_apply]
  · simp [w, Function.update_of_ne, h, hAapply]



private theorem maurerTrace_closed (m r : ℕ) (hm : Odd m) (x : (CMat r)ˣ) :
    extDeriv (maurerTrace m r) (x : CMat r) = 0 := by
  ext v
  change extDeriv (maurerTrace m r) (x : CMat r) v = 0
  rw [extDeriv_apply (maurerTrace_diff x)]
  let w (i : Fin (m + 1)) := (↑x⁻¹ : CMat r) * v i
  calc
    _ = ∑ i : Fin (m + 1), (-1 : ℤ) ^ i.val • (- ∑ j : Fin m,
        alternatingMatrixTrace m r (Function.update (i.removeNth w) j
          (w i * i.removeNth w j))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact congrArg ((-1 : ℤ) ^ i.val • ·) (maurerTrace_fderiv x (v i) (i.removeNth v))
    _ = 0 := by
      simp_rw [smul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      have h := traceInsertionSum hm w
      simp only [Units.smul_def, Units.val_pow_eq_pow_val,
        show ((-1 : ℤˣ) : ℤ) = -1 from rfl] at h
      exact h

private theorem listProductSmooth {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {x : E} :
    ∀ {n : ℕ} (v : Fin n → E → A), (∀ i, ContDiffAt ℝ 1 (v i) x) →
       ContDiffAt ℝ 1 (fun y => (List.ofFn (fun i => v i y)).prod) x
  | 0, _, _ => by simpa using (contDiffAt_const (c := (1 : A)))
  | n+1, v, hv => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hv 0).mul (listProductSmooth (fun i : Fin n => v i.succ) (fun i => hv i.succ))

private theorem maurerTrace_eval_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {x : E} {g : E → CMat r} (hg : ContDiffAt ℝ 1 g x)
    (hunit : IsUnit (g x)) (v : Fin m → E → CMat r)
    (hv : ∀ i, ContDiffAt ℝ 1 (v i) x) :
    ContDiffAt ℝ 1 (fun y => maurerTrace m r (g y) (fun i => v i y)) x := by
  have hInv : ContDiffAt ℝ 1 (Ring.inverse ∘ g) x := by
    obtain ⟨u, hu⟩ := hunit
    exact (hu ▸ (contDiffAt_ringInverse ℝ u)).comp x hg
  have hformula (y : E) :
      maurerTrace m r (g y) (fun i => v i y) =
      ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
        (List.ofFn (fun i => Ring.inverse (g y) * v (σ i) y)).prod.trace := by
    change continuousAltTrace m r (fun i => Ring.inverse (g y) * v i y) = _
    rw [continuousAltTrace_apply, alternatingMatrixTrace_apply]
    rfl
  simp_rw [hformula]
  apply ContDiffAt.sum
  intro σ _
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  apply ContDiffAt.const_smul
  let T := ((Matrix.traceLinearMap (α := ℝ) (R := ℂ) (n := Fin r)).toContinuousLinearMap)
  exact T.contDiff.contDiffAt.comp x
    (listProductSmooth (fun i => (Ring.inverse ∘ g) * v (σ i)) fun i => hInv.mul (hv (σ i)))

private theorem maurerTrace_pullback_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {x : E} {g : E → CMat r} (hg : ContDiffAt ℝ 2 g x) (hunit : IsUnit (g x)) :
    DifferentiableAt ℝ (fun y => (maurerTrace m r (g y)).compContinuousLinearMap
      (fderiv ℝ g y)) x := by
  have hInv : DifferentiableAt ℝ (Ring.inverse ∘ g) x := by
    obtain ⟨u, hu⟩ := hunit
    exact (hu ▸ (hasFDerivAt_ringInverse u).differentiableAt).comp x
      (hg.differentiableAt (by decide))
  have hL : DifferentiableAt ℝ
      (fun y => ContinuousLinearMap.mul ℝ (CMat r) (Ring.inverse (g y))) x :=
    (ContinuousLinearMap.mul ℝ (CMat r)).differentiableAt.comp x hInv
  have hcomp : DifferentiableAt ℝ (fun y => maurerTrace m r (g y)) x :=
    DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap (differentiableAt_const _) hL
  exact hcomp.continuousAlternatingMapCompContinuousLinearMap
    (hg.fderiv_right_succ.differentiableAt (by decide : (1 : ℕ∞ω) ≠ 0))

private abbrev RVec (n : ℕ) := Fin n → ℝ

private def coordinateFrame (n : ℕ) (i : Fin n) : RVec n := Pi.single i 1

private def signedFaceCoefficient {n : ℕ}
    (form : RVec (n + 1) → RVec (n + 1) [⋀^Fin n]→L[ℝ] ℂ)
    (i : Fin (n + 1)) (x : RVec (n + 1)) : ℂ :=
  (-1 : ℝ) ^ i.val • form x (i.removeNth (coordinateFrame (n + 1)))

private theorem boxStokesOfFaceSmooth {n : ℕ} {a b : RVec (n + 1)} (hab : a ≤ b)
    (form : RVec (n + 1) → RVec (n + 1) [⋀^Fin n]→L[ℝ] ℂ)
    (hform : ∀ x ∈ Icc a b, DifferentiableAt ℝ form x)
    (hface : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (signedFaceCoefficient form i) x) :
    (∫ x in Icc a b, extDeriv form x (coordinateFrame (n + 1))) =
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          signedFaceCoefficient form i (i.insertNth (b i) x)) -
         ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          signedFaceCoefficient form i (i.insertNth (a i) x)) := by
  let f := signedFaceCoefficient form
  have hdiff (i : Fin (n + 1)) (x : RVec (n + 1)) (hx : x ∈ Icc a b) :
      ContDiffAt ℝ 1 (f i) x := hface i x hx
  have hcomponent (i : Fin (n + 1)) (x : RVec (n + 1)) (hx : x ∈ Icc a b) :
      fderiv ℝ (f i) x (coordinateFrame (n + 1) i) =
        (-1 : ℤ) ^ i.val •
          fderiv ℝ (fun y => form y (i.removeNth (coordinateFrame (n + 1)))) x
            (coordinateFrame (n + 1) i) := by
    unfold f signedFaceCoefficient
    rw [fderiv_fun_const_smul ((hform x hx).continuousAlternatingMap_apply_const _) ]
    rw [ContinuousLinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hdiv : EqOn
      (fun x => ∑ i, fderiv ℝ (f i) x (coordinateFrame (n + 1) i))
      (fun x => extDeriv form x (coordinateFrame (n + 1))) (Icc a b) := by
    intro x hx
    change (∑ i, fderiv ℝ (f i) x (coordinateFrame (n + 1) i)) =
      extDeriv form x (coordinateFrame (n + 1))
    rw [extDeriv_apply (hform x hx)]
    simp only [hcomponent _ _ hx]
  calc
    _ = ∫ x in Icc a b, ∑ i, fderiv ℝ (f i) x (coordinateFrame (n + 1) i) :=
      setIntegral_congr_fun measurableSet_Icc hdiv.symm
    _ = _ := by
      apply integral_divergence_of_hasFDerivAt_off_countable' a b hab f
        (fun i x => fderiv ℝ (f i) x) ∅ countable_empty
      · exact fun i x hx => (hdiff i x hx).continuousAt.continuousWithinAt
      · intro x hx i
        have hx' : x ∈ Icc a b := by
          have hx'' := hx.1
          rw [mem_Icc]
          exact ⟨fun i => (hx'' i (mem_univ i)).1.le, fun i => (hx'' i (mem_univ i)).2.le⟩
        exact ((hdiff i x hx').differentiableAt (by decide)).hasFDerivAt
      · apply ContinuousOn.integrableOn_Icc
        apply continuousOn_finset_sum
        intro i hi x hx
        exact (((hdiff i x hx).continuousAt_fderiv (by decide)).clm_apply
          continuousAt_const).continuousWithinAt

private theorem boxClosedSideCancellationOfFaceSmooth {n : ℕ} {a b : RVec (n + 1)} (hab : a ≤ b)
    (form : RVec (n + 1) → RVec (n + 1) [⋀^Fin n]→L[ℝ] ℂ)
    (hform : ∀ x ∈ Icc a b, DifferentiableAt ℝ form x)
    (hface : ∀ i x, x ∈ Icc a b → ContDiffAt ℝ 1 (signedFaceCoefficient form i) x)
    (hclosed : ∀ x ∈ Icc a b, extDeriv form x = 0)
    (hside : ∀ i : Fin (n + 1), i ≠ 0 →
      EqOn (fun x => signedFaceCoefficient form i (i.insertNth (b i) x))
        (fun x => signedFaceCoefficient form i (i.insertNth (a i) x))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) :
    (∫ x in Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0),
        form (Fin.insertNth 0 (b 0) x) (Fin.removeNth 0 (coordinateFrame (n + 1)))) =
      ∫ x in Icc (a ∘ Fin.succAbove 0) (b ∘ Fin.succAbove 0),
        form (Fin.insertNth 0 (a 0) x) (Fin.removeNth 0 (coordinateFrame (n + 1))) := by
  have h := boxStokesOfFaceSmooth hab form hform hface
  rw [show (∫ x in Icc a b, extDeriv form x (coordinateFrame (n + 1))) = 0 from by
    rw [setIntegral_congr_fun measurableSet_Icc (g := 0) (fun x hx => by simp [hclosed x hx]),
      Pi.zero_def, integral_zero]] at h
  rw [Finset.sum_eq_single 0] at h
  · exact sub_eq_zero.mp (by simpa [signedFaceCoefficient] using h.symm)
  · intro i hi hi0
    rw [setIntegral_congr_fun measurableSet_Icc (hside i hi0), sub_self]
  · simp

private def consZero (n : ℕ) : RVec n →L[ℝ] RVec (n + 1) :=
  ContinuousLinearMap.pi (Fin.cons 0 fun i => ContinuousLinearMap.proj i)

private theorem consZero_apply {n : ℕ} (z : RVec n) :
    consZero n z = Fin.cons 0 z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consZero]

private theorem consZero_frame {n : ℕ} (i : Fin n) :
    consZero n (coordinateFrame n i) = coordinateFrame (n + 1) i.succ := by
  rw [consZero_apply]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [coordinateFrame, Fin.succ_ne_zero]
  · simp [coordinateFrame, Pi.single_apply]

private theorem hasFDerivAt_cons {n : ℕ} (t : ℝ) (z : RVec n) :
    HasFDerivAt (fun w : RVec n => Fin.cons t w) (consZero n) z := by
  have h (w : RVec n) : Fin.cons t (0 : RVec n) + consZero n w = Fin.cons t w := by
    rw [consZero_apply]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  simpa only [h] using (consZero n).hasFDerivAt.const_add (Fin.cons t (0 : RVec n))

private theorem fderiv_on_time_face {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : RVec (n + 1) → E} {t : ℝ} {z : RVec n}
    (hf : DifferentiableAt ℝ f (Fin.cons t z)) (i : Fin n) :
    fderiv ℝ (fun w => f (Fin.cons t w)) z (coordinateFrame n i) =
      fderiv ℝ f (Fin.cons t z) (Fin.removeNth 0 (coordinateFrame (n + 1)) i) := by
  have h := (hf.hasFDerivAt.comp z (hasFDerivAt_cons t z)).fderiv
  refine (congrArg (fun L : RVec n →L[ℝ] E => L (coordinateFrame n i)) h).trans ?_
  change fderiv ℝ f (Fin.cons t z) (consZero n (coordinateFrame n i)) = _
  rw [consZero_frame]
  rfl

private theorem fderiv_of_time_factor {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : RVec (n + 1) → E} {g : ℝ → E} {z : RVec (n + 1)}
    (hf : f =ᶠ[𝓝 z] fun w => g (w 0)) (hg : DifferentiableAt ℝ g (z 0)) :
    fderiv ℝ f z = fderiv ℝ g (z 0) ∘L ContinuousLinearMap.proj 0 := by
  exact hf.fderiv_eq.trans
    ((hg.hasFDerivAt.comp z (ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt).fderiv)

private theorem face_time_eq {n : ℕ} (i : Fin (n + 1)) (h : i ≠ 0) (a b : ℝ) (z : RVec n) :
    @Fin.insertNth n (fun _ => ℝ) i a z 0 = @Fin.insertNth n (fun _ => ℝ) i b z 0 := by
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h.symm
  rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private def clutchIntegral {n r : ℕ} (g : RVec n → CMat r) : ℂ :=
  ∫ z in Icc (fun _ : Fin n => (-2 : ℝ)) (fun _ : Fin n => (2 : ℝ)),
    maurerTrace n r (g z) (fun i => fderiv ℝ g z (coordinateFrame n i))

private def cylinderLo (n : ℕ) : RVec (n + 1) := Fin.cons 0 (fun _ => -2)

private def cylinderHi (n : ℕ) : RVec (n + 1) := Fin.cons 1 (fun _ => 2)

private theorem cylinderLe (n : ℕ) : cylinderLo n ≤ cylinderHi n := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    norm_num [cylinderLo, cylinderHi]

private theorem face_mem_cylinder {n : ℕ} (i : Fin (n + 1)) (c : ℝ)
    (hc : c ∈ Icc (cylinderLo n i) (cylinderHi n i)) (z : RVec n)
    (hz : z ∈ Icc (cylinderLo n ∘ i.succAbove) (cylinderHi n ∘ i.succAbove)) :
    i.insertNth c z ∈ Icc (cylinderLo n) (cylinderHi n) := by
  rw [mem_Icc]
  constructor <;> intro j <;> by_cases hj : j = i
  · subst j
    simpa only [Fin.insertNth_apply_same] using hc.1
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [Fin.insertNth_apply_succAbove]
    exact hz.1 k
  · subst j
    simpa only [Fin.insertNth_apply_same] using hc.2
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [Fin.insertNth_apply_succAbove]
    exact hz.2 k

-- Stokes gives equality of the two end integrals because the side terms vanish.
private theorem clutchIntegral_of_cylinder {n r : ℕ} (hn : Odd n)
    (f : RVec (n + 1) → CMat r)
    (hf : ∀ z ∈ Icc (cylinderLo n) (cylinderHi n), ContDiffAt ℝ 2 f z)
    (hunit : ∀ z ∈ Icc (cylinderLo n) (cylinderHi n), IsUnit (f z))
    (g : ℝ → CMat r)
    (hside : ∀ z ∈ Icc (cylinderLo n) (cylinderHi n),
      (∃ i : Fin (n + 1), i ≠ 0 ∧ |z i| = 2) →
        (f =ᶠ[𝓝 z] fun w => g (w 0)) ∧ DifferentiableAt ℝ g (z 0)) :
    clutchIntegral (fun w => f (Fin.cons 1 w)) =
      clutchIntegral (fun w => f (Fin.cons 0 w)) := by
  let form (z : RVec (n + 1)) := (maurerTrace n r (f z)).compContinuousLinearMap (fderiv ℝ f z)
  have hform (z) (hz : z ∈ Icc (cylinderLo n) (cylinderHi n)) :
      DifferentiableAt ℝ form z := maurerTrace_pullback_diff (hf z hz) (hunit z hz)
  have hface (i) (z) (hz : z ∈ Icc (cylinderLo n) (cylinderHi n)) :
      ContDiffAt ℝ 1 (signedFaceCoefficient form i) z := by
    let v := i.removeNth (coordinateFrame (n + 1))
    have hv (j : Fin n) : ContDiffAt ℝ 1 (fun w => fderiv ℝ f w (v j)) z :=
      (hf z hz).fderiv_right_succ.clm_apply contDiffAt_const
    exact (maurerTrace_eval_smooth ((hf z hz).of_le (by decide)) (hunit z hz)
      (fun j w => fderiv ℝ f w (v j)) hv).const_smul _
  have hclose (z) (hz : z ∈ Icc (cylinderLo n) (cylinderHi n)) : extDeriv form z = 0 := by
    obtain ⟨u, hu⟩ := hunit z hz
    have hdiff : DifferentiableAt ℝ (maurerTrace n r) (f z) := hu ▸ maurerTrace_diff u
    have hzero : extDeriv (maurerTrace n r) (f z) = 0 := hu ▸ maurerTrace_closed n r hn u
    calc
      _ = (extDeriv (maurerTrace n r) (f z)).compContinuousLinearMap (fderiv ℝ f z) :=
        extDeriv_pullback hdiff (hf z hz) (by norm_num [minSmoothness])
      _ = _ := by
        rw [hzero]
        ext v
        rfl
  have hs (i : Fin (n + 1)) (hi : i ≠ 0) :
      EqOn (fun z => signedFaceCoefficient form i (i.insertNth (cylinderHi n i) z))
        (fun z => signedFaceCoefficient form i (i.insertNth (cylinderLo n i) z))
        (Icc (cylinderLo n ∘ i.succAbove) (cylinderHi n ∘ i.succAbove)) := by
    intro z hz
    have hhi : cylinderHi n i = 2 := by obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi; rfl
    have hlo : cylinderLo n i = -2 := by obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi; rfl
    let u : RVec (n + 1) := i.insertNth (cylinderHi n i) z
    let l : RVec (n + 1) := i.insertNth (cylinderLo n i) z
    have hu := face_mem_cylinder i (cylinderHi n i)
      ⟨cylinderLe n i, le_rfl⟩ z hz
    have hl := face_mem_cylinder i (cylinderLo n i)
      ⟨le_rfl, cylinderLe n i⟩ z hz
    have huf := hside u hu ⟨i, hi, by norm_num [u, Fin.insertNth_apply_same, hhi]⟩
    have hlf := hside l hl ⟨i, hi, by norm_num [l, Fin.insertNth_apply_same, hlo]⟩
    have htime : u 0 = l 0 := face_time_eq _ hi _ _ _
    have hvalue : f u = f l := huf.1.self_of_nhds.trans
      ((congrArg g htime).trans hlf.1.self_of_nhds.symm)
    let pr : RVec (n + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin (n + 1))
    have hderiv : fderiv ℝ f u = fderiv ℝ f l :=
      (fderiv_of_time_factor huf.1 huf.2).trans
        ((congrArg (fun t => fderiv ℝ g t ∘L pr) htime).trans
          (fderiv_of_time_factor hlf.1 hlf.2).symm)
    change signedFaceCoefficient form i u = signedFaceCoefficient form i l
    simp only [signedFaceCoefficient, form, hvalue, hderiv]
  have hb := boxClosedSideCancellationOfFaceSmooth (cylinderLe n) form hform hface hclose hs
  simp only [cylinderLo, cylinderHi, Fin.cons_zero, Fin.succAbove_zero, Fin.insertNth_zero'] at hb
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : RVec n)
      (hz : z ∈ Icc (fun _ : Fin n => (-2 : ℝ)) (fun _ : Fin n => (2 : ℝ))) :
      form (Fin.cons t z) (Fin.removeNth 0 (coordinateFrame (n + 1))) =
        maurerTrace n r (f (Fin.cons t z))
          (fun i => fderiv ℝ (fun w => f (Fin.cons t w)) z (coordinateFrame n i)) := by
    have hmem : Fin.cons t z ∈ Icc (cylinderLo n) (cylinderHi n) := by
      simpa only [Fin.insertNth_zero'] using
        (face_mem_cylinder (n := n) 0 t ht z hz)
    change maurerTrace n r (f (Fin.cons t z))
      (fun i => fderiv ℝ f (Fin.cons t z) (Fin.removeNth 0 (coordinateFrame (n + 1)) i)) = _
    congr 1
    funext i
    exact (fderiv_on_time_face ((hf _ hmem).differentiableAt (by decide)) i).symm
  exact (setIntegral_congr_fun measurableSet_Icc (hpoint 1 (by simp))).symm.trans
    (hb.trans (setIntegral_congr_fun measurableSet_Icc (hpoint 0 (by simp))))

open scoped BigOperators Topology ContDiff
open Set Filter

noncomputable section

private abbrev RealCoords (n : ℕ) := Fin n → ℝ

private def coordNormSq {n : ℕ} (z : RealCoords n) : ℝ := ∑ i, z i ^ 2

private theorem coordNormSq_nonneg {n : ℕ} (z : RealCoords n) : 0 ≤ coordNormSq z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem coordNormSq_ge {n : ℕ} (z : RealCoords n) (i : Fin n) :
    z i ^ 2 ≤ coordNormSq z :=
  Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)

private theorem coordNormSq_smooth {n : ℕ} : ContDiff ℝ ∞ (coordNormSq (n := n)) := by
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

private def radialBump {n : ℕ} (z : RealCoords n) : ℝ :=
  expNegInvGlue (1 - coordNormSq z)

private theorem radialBump_smooth {n : ℕ} : ContDiff ℝ ∞ (radialBump (n := n)) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub coordNormSq_smooth)

private theorem radialBump_add_sq_pos {n : ℕ} (z : RealCoords n) :
    0 < radialBump z ^ 2 + coordNormSq z := by
  by_cases h : coordNormSq z < 1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr h)))
      (coordNormSq_nonneg z)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (lt_of_lt_of_le zero_lt_one (le_of_not_gt h))

private def ballSphereParam {n : ℕ} (z : RealCoords n) : RealCoords (n + 1) :=
  let b := radialBump z
  let s := coordNormSq z
  Fin.cons ((b ^ 2 - s) / (b ^ 2 + s)) (fun i => (2 * b * z i) / (b ^ 2 + s))

private theorem ballSphereParam_smooth {n : ℕ} : ContDiff ℝ ∞ (ballSphereParam (n := n)) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [ballSphereParam, Fin.cons_zero]
    exact ((radialBump_smooth.pow 2).sub coordNormSq_smooth).div
      ((radialBump_smooth.pow 2).add coordNormSq_smooth) fun z =>
        (radialBump_add_sq_pos z).ne'
  · simp only [ballSphereParam, Fin.cons_succ]
    exact ((contDiff_const.mul radialBump_smooth).mul (contDiff_apply ℝ ℝ j)).div
      ((radialBump_smooth.pow 2).add coordNormSq_smooth) fun z =>
        (radialBump_add_sq_pos z).ne'

private theorem ballSphereParam_normSq {n : ℕ} (z : RealCoords n) :
    coordNormSq (ballSphereParam z) = 1 := by
  let b := radialBump z
  let s := coordNormSq z
  have hpos : 0 < b ^ 2 + s := radialBump_add_sq_pos z
  simp only [coordNormSq, Fin.sum_univ_succ, ballSphereParam, Fin.cons_zero, Fin.cons_succ]
  change ((b ^ 2 - s) / (b ^ 2 + s)) ^ 2 +
    ∑ i, (2 * b * z i / (b ^ 2 + s)) ^ 2 = 1
  have hterm (i : Fin n) :
      (2 * b * z i / (b ^ 2 + s)) ^ 2 = (2 * b / (b ^ 2 + s)) ^ 2 * z i ^ 2 := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  change ((b ^ 2 - s) / (b ^ 2 + s)) ^ 2 + (2 * b / (b ^ 2 + s)) ^ 2 * s = 1
  field_simp
  ring

private def sphereSouth {n : ℕ} : RealCoords (n + 1) := Fin.cons (-1) (fun _ => 0)

private theorem ballSphereParam_outside {n : ℕ} {z : RealCoords n}
    (hz : 1 ≤ coordNormSq z) : ballSphereParam z = sphereSouth := by
  have hb : radialBump z = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz)
  have hne : coordNormSq z ≠ 0 := (zero_lt_one.trans_le hz).ne'
  simp [ballSphereParam, sphereSouth, hb, hne]

private theorem ballSphereParam_const_near_face {n : ℕ} {z : RealCoords n} {i : Fin n}
    (hz : 2 ≤ |z i|) :
    ballSphereParam =ᶠ[𝓝 z] fun _ => sphereSouth := by
  have hstrict : 1 < coordNormSq z := by
    have hsq := coordNormSq_ge z i
    have hfour : 4 ≤ z i ^ 2 := by
      rcases abs_cases (z i) with ⟨hh, h⟩ | ⟨hh, h⟩
      · rw [hh] at hz
        nlinarith
      · rw [hh] at hz
        nlinarith
    linarith
  filter_upwards [continuousAt_const.eventually_lt
    (coordNormSq_smooth.continuous.continuousAt) hstrict] with y hy
  exact ballSphereParam_outside hy.le

private def dot {n : ℕ} (x y : RealCoords n) : ℝ := ∑ i, x i * y i

private theorem dot_self {n : ℕ} (x : RealCoords n) : dot x x = coordNormSq x := by
  simp [dot, coordNormSq, pow_two]

private theorem dot_comm {n : ℕ} (x y : RealCoords n) : dot x y = dot y x := by
  simp [dot, mul_comm]

@[simp] private theorem dot_cons {n : ℕ} (s t : ℝ) (u v : RealCoords n) :
    dot (Fin.cons s u) (Fin.cons t v) = s * t + dot u v := by
  simp [dot, Fin.sum_univ_succ]

@[simp] private theorem dot_smul_left {n : ℕ} (s : ℝ) (u v : RealCoords n) :
    dot (s • u) v = s * dot u v := by
  simp [dot, Finset.mul_sum, mul_assoc]

@[simp] private theorem dot_smul_right {n : ℕ} (s : ℝ) (u v : RealCoords n) :
    dot u (s • v) = s * dot u v := by rw [dot_comm, dot_smul_left, dot_comm v]

@[simp] private theorem dot_sub_left {n : ℕ} (u v w : RealCoords n) :
    dot (u - v) w = dot u w - dot v w := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

@[simp] private theorem dot_sub_right {n : ℕ} (u v w : RealCoords n) :
    dot u (v - w) = dot u v - dot u w := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private def chartFrame (n : ℕ) (i : Fin n) : RealCoords n := Pi.single i 1

@[simp] private theorem dot_frame_right {n : ℕ} (u : RealCoords n) (i : Fin n) :
    dot u (chartFrame n i) = u i := by
  classical
  simp [dot, chartFrame, Pi.single, Function.update, mul_ite]

@[simp] private theorem dot_frame_left {n : ℕ} (u : RealCoords n) (i : Fin n) :
    dot (chartFrame n i) u = u i := by rw [dot_comm, dot_frame_right]

private def stereo {n : ℕ} (y : RealCoords n) : RealCoords (n + 1) :=
  let a := 1 + coordNormSq y
  Fin.cons ((1 - coordNormSq y) / a) ((2 / a) • y)

private def stereoFrame {n : ℕ} (y : RealCoords n) (i : Fin n) : RealCoords (n + 1) :=
  let c := 2 * y i / (1 + coordNormSq y)
  Fin.cons (-c) (chartFrame n i - c • y)

private theorem stereoDen_pos {n : ℕ} (y : RealCoords n) : 0 < 1 + coordNormSq y :=
  add_pos_of_pos_of_nonneg one_pos (coordNormSq_nonneg y)

private theorem stereo_norm {n : ℕ} (y : RealCoords n) : dot (stereo y) (stereo y) = 1 := by
  have h := (stereoDen_pos y).ne'
  simp only [stereo, dot_cons, dot_smul_left, dot_smul_right]
  rw [dot_self]
  field_simp
  ring

private theorem stereoFrame_tangent {n : ℕ} (y : RealCoords n) (i : Fin n) :
    dot (stereo y) (stereoFrame y i) = 0 := by
  have h := (stereoDen_pos y).ne'
  simp only [stereo, stereoFrame, dot_cons, dot_smul_left, dot_sub_right, dot_frame_right,
    dot_smul_right, dot_self, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem stereoFrame_dot {n : ℕ} (y : RealCoords n) (i j : Fin n) :
    dot (stereoFrame y i) (stereoFrame y j) = if i = j then 1 else 0 := by
  have h := (stereoDen_pos y).ne'
  simp only [stereoFrame, dot_cons, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right,
    dot_frame_left, dot_frame_right, dot_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hh : chartFrame n i j = if i = j then (1 : ℝ) else 0 := by
    simp [chartFrame, Pi.single, Function.update, eq_comm]
  rw [hh]
  field_simp
  ring

private theorem continuous_fin_cons {X : Type*} [TopologicalSpace X] {n : ℕ}
    {a : X → ℝ} {b : X → RealCoords n} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => @Fin.cons n (fun _ => ℝ) (a x) (b x)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ha
  · exact (continuous_apply j).comp hb

private theorem stereo_continuous {n : ℕ} : Continuous (stereo (n := n)) := by
  let s := coordNormSq (n := n)
  have hs : Continuous s := coordNormSq_smooth.continuous
  have ha : Continuous (fun x => 1 + s x) := continuous_const.add hs
  exact continuous_fin_cons ((continuous_const.sub hs).div ha (fun y => (stereoDen_pos y).ne'))
    ((continuous_const.div ha (fun y => (stereoDen_pos y).ne')).smul continuous_id)

private theorem stereoFrame_continuous {n : ℕ} (i : Fin n) :
    Continuous (fun y => stereoFrame y i) := by
  have hc : Continuous (fun y : RealCoords n => 2 * y i / (1 + coordNormSq y)) :=
    (continuous_const.mul (continuous_apply i)).div
      (continuous_const.add coordNormSq_smooth.continuous) (fun y => (stereoDen_pos y).ne')
  exact continuous_fin_cons hc.neg (continuous_const.sub (hc.smul continuous_id))

private def radialExpand {n : ℕ} (z : RealCoords n) : RealCoords n := (radialBump z)⁻¹ • z

private theorem ballSphereParam_eq_stereo {n : ℕ} (z : RealCoords n) (hz : coordNormSq z < 1) :
    ballSphereParam z = stereo (radialExpand z) := by
  let b := radialBump z
  let s := coordNormSq z
  have hb : b ≠ 0 := (expNegInvGlue.pos_of_pos (sub_pos.mpr hz)).ne'
  have hs : b ^ 2 + s ≠ 0 := (radialBump_add_sq_pos z).ne'
  have hcoord : coordNormSq (radialExpand z) = b⁻¹ ^ 2 * s := by
    rw [← dot_self, radialExpand, dot_smul_left, dot_smul_right, dot_self]
    change b⁻¹ * (b⁻¹ * s) = _
    ring
  have hd := (stereoDen_pos (radialExpand z)).ne'
  rw [hcoord] at hd
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [ballSphereParam, stereo, Fin.cons_zero, hcoord]
    change (b ^ 2 - s) / (b ^ 2 + s) = (1 - b⁻¹ ^ 2 * s) / (1 + b⁻¹ ^ 2 * s)
    field_simp
  · simp only [ballSphereParam, stereo, Fin.cons_succ, hcoord, Pi.smul_apply, smul_eq_mul]
    change 2 * b * z j / (b ^ 2 + s) = 2 / (1 + b⁻¹ ^ 2 * s) * (b⁻¹ * z j)
    field_simp

open ContinuousLinearMap


private theorem realFDerivInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {D : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f D x) (hx : f x ≠ 0) :
    HasFDerivAt (fun y => (f y)⁻¹) (-(f x ^ 2)⁻¹ • D) x :=
  (hasDerivAt_inv hx).comp_hasFDerivAt x hf

private theorem realFDerivDiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {D D' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f D x)
    (hg : HasFDerivAt g D' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y)
      (f x • (-(g x ^ 2)⁻¹ • D') + (g x)⁻¹ • D) x := by
  change HasFDerivAt (fun y => f y * (g y)⁻¹) _ x
  exact hf.mul (realFDerivInv hg hx)

private def dotCLM {n : ℕ} (y : RealCoords n) : RealCoords n →L[ℝ] ℝ :=
  ∑ i, y i • ContinuousLinearMap.proj i

private theorem dotCLM_apply {n : ℕ} (y v : RealCoords n) : dotCLM y v = dot y v := by
  simp [dotCLM, dot]

private theorem hasFDerivAt_coordNormSq {n : ℕ} (y : RealCoords n) :
    HasFDerivAt coordNormSq (2 • dotCLM y) y := by
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
      i).hasFDerivAt.pow 2 (x := y))
  change HasFDerivAt coordNormSq _ y at hd
  have he : (∑ i, (2 • y i ^ (2 - 1)) •
      (ContinuousLinearMap.proj i : RealCoords n →L[ℝ] ℝ)) = 2 • dotCLM y := by
    ext v
    simp [dotCLM, Finset.mul_sum, mul_assoc]
  rwa [← he]

private theorem hasFDerivAt_radialBump {n : ℕ} (z : RealCoords n) :
    HasFDerivAt radialBump
      ((-((1 - coordNormSq z)⁻¹ ^ 2 * radialBump z) * 2) • dotCLM z) z := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 - coordNormSq z)
  have hh : HasDerivAt expNegInvGlue ((1 - coordNormSq z)⁻¹ ^ 2 * radialBump z)
      (1 - coordNormSq z) := by
    simpa [radialBump] using h
  have hd := hh.comp_hasFDerivAt z ((hasFDerivAt_const (1 : ℝ) z).sub
    (hasFDerivAt_coordNormSq z))
  change HasFDerivAt radialBump _ z at hd
  have he : ((1 - coordNormSq z)⁻¹ ^ 2 * radialBump z) • ((0 : RealCoords n →L[ℝ] ℝ) -
    2 • dotCLM z) = (-((1 - coordNormSq z)⁻¹ ^ 2 * radialBump z) * 2) • dotCLM z := by
    ext v
    simp [two_nsmul]
    ring
  rwa [he] at hd

private def radialDiff {n : ℕ} (z : RealCoords n) : RealCoords n →L[ℝ] RealCoords n :=
  (radialBump z)⁻¹ • (ContinuousLinearMap.id ℝ _ +
    (2 / (1 - coordNormSq z)^2) • (dotCLM z).smulRight z)

private theorem hasFDerivAt_radialExpand {n : ℕ} (z : RealCoords n) (hz : coordNormSq z < 1) :
    HasFDerivAt radialExpand (radialDiff z) z := by
  have hb : radialBump z ≠ 0 := (expNegInvGlue.pos_of_pos (sub_pos.mpr hz)).ne'
  have hu : 1 - coordNormSq z ≠ 0 := (sub_pos.mpr hz).ne'
  have hd := (realFDerivInv (hasFDerivAt_radialBump z) hb).smul (hasFDerivAt_id z)
  change HasFDerivAt radialExpand _ z at hd
  refine hd.congr_fderiv ?_
  ext v i
  simp only [radialDiff, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, hasFDerivAt_id, dotCLM_apply, mul_assoc]
  simp only [id_eq]
  field_simp

private theorem fderiv_stereo_frame {n : ℕ} (y : RealCoords n) (i : Fin n) :
    fderiv ℝ stereo y (chartFrame n i) = (2 / (1 + coordNormSq y)) • stereoFrame y i := by
  have hd := hasFDerivAt_coordNormSq y
  have h₁ := (hasFDerivAt_const (1 : ℝ) y).add hd
  have hnon := (stereoDen_pos y).ne'
  have hdiff : DifferentiableAt ℝ stereo y := by
    apply differentiableAt_pi.mpr
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact (realFDerivDiv ((hasFDerivAt_const (1 : ℝ) y).sub hd) h₁ hnon).differentiableAt
    · exact ((realFDerivDiv (hasFDerivAt_const (2 : ℝ) y) h₁ hnon).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).hasFDerivAt).differentiableAt
  funext j
  have he := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ)
    j).hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
  change fderiv ℝ (fun z => stereo z j) y = _ at he
  have hav := congrArg (fun L : RealCoords n →L[ℝ] ℝ => L (chartFrame n i)) he
  change fderiv ℝ (fun z => stereo z j) y (chartFrame n i) =
    fderiv ℝ stereo y (chartFrame n i) j at hav
  rw [← hav]
  revert hav he
  refine Fin.cases ?_ (fun l => ?_) j <;> intro _ _
  · change fderiv ℝ (fun z => (1 - coordNormSq z) / (1 + coordNormSq z)) y (chartFrame n i) = _
    have he := (realFDerivDiv ((hasFDerivAt_const (1 : ℝ) y).sub hd) h₁ hnon).fderiv
    change fderiv ℝ (fun z => (1 - coordNormSq z) / (1 + coordNormSq z)) y = _ at he
    rw [he]
    simp [stereoFrame, dotCLM_apply]
    field_simp
    ring
  · change fderiv ℝ (fun z => (2 / (1 + coordNormSq z)) * z l) y (chartFrame n i) = _
    have he := ((realFDerivDiv (hasFDerivAt_const (2 : ℝ) y) h₁ hnon).mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).hasFDerivAt).fderiv
    change fderiv ℝ (fun z => (2 / (1 + coordNormSq z)) * z l) y = _ at he
    rw [he]
    simp [stereoFrame, dotCLM_apply]
    field_simp
    ring

private theorem dBall_outside {n : ℕ} (z : RealCoords n) (hz : 1 ≤ coordNormSq z) :
    fderiv ℝ ballSphereParam z = 0 := by
  have hb : radialBump z = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hz)
  have hd := hasFDerivAt_radialBump z
  rw [hb, mul_zero, neg_zero, zero_mul, zero_smul] at hd
  have hs := hasFDerivAt_coordNormSq z
  have ha := (hd.pow 2).add hs
  have hpos := (radialBump_add_sq_pos z).ne'
  have hdiff := (ballSphereParam_smooth (n := n)).differentiable (by simp) z
  ext v j
  have he := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ)
    j).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
  change fderiv ℝ (fun w => ballSphereParam w j) z = _ at he
  have hav := congrArg (fun L : RealCoords n →L[ℝ] ℝ => L v) he
  change fderiv ℝ (fun w => ballSphereParam w j) z v = fderiv ℝ ballSphereParam z v j at hav
  change fderiv ℝ ballSphereParam z v j = 0
  rw [← hav]
  revert hav he
  refine Fin.cases ?_ (fun l => ?_) j <;> intro _ _
  · change fderiv ℝ (fun w => (radialBump w ^ 2 - coordNormSq w) /
        (radialBump w ^ 2 + coordNormSq w)) z v = _
    have he := (realFDerivDiv ((hd.pow 2).sub hs) ha hpos).fderiv
    change fderiv ℝ (fun w => (radialBump w ^ 2 - coordNormSq w) /
        (radialBump w ^ 2 + coordNormSq w)) z = _ at he
    rw [he]
    have hsne : coordNormSq z ≠ 0 := (zero_lt_one.trans_le hz).ne'
    simp [hb, dotCLM_apply, mul_comm]
    field_simp
    ring
  · change fderiv ℝ (fun w => (2 * radialBump w * w l) /
        (radialBump w ^ 2 + coordNormSq w)) z v = _
    have he := (realFDerivDiv (((hasFDerivAt_const (2 : ℝ) z).mul hd).mul (ContinuousLinearMap.proj
      (R := ℝ) (φ := fun _ : Fin n => ℝ) l).hasFDerivAt) ha hpos).fderiv
    change fderiv ℝ (fun w => (2 * radialBump w * w l) /
        (radialBump w ^ 2 + coordNormSq w)) z = _ at he
    rw [he]
    simp [hb]

private theorem radialDiff_det_pos {n : ℕ} (z : RealCoords n) (hz : coordNormSq z < 1) :
    0 < LinearMap.det (radialDiff z).toLinearMap := by
  let c : ℝ := 2 / (1 - coordNormSq z)^2
  let A : Matrix (Fin n) (Fin n) ℝ :=
    1 + Matrix.replicateCol Unit (c • z) * Matrix.replicateRow Unit z
  have he : LinearMap.toMatrix' (radialDiff z).toLinearMap = (radialBump z)⁻¹ • A := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (radialDiff z) (chartFrame n j) i = _
    simp only [radialDiff, A, c, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, dotCLM_apply, dot_frame_right,
      Pi.smul_apply, Pi.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Fintype.sum_unique, smul_eq_mul]
    have hf : chartFrame n j i = if i = j then 1 else 0 := by simp [chartFrame, Pi.single, Function.update, eq_comm]
    rw [hf]
    ring
  rw [← LinearMap.det_toMatrix' (radialDiff z).toLinearMap, he, Matrix.det_smul,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hnon : 0 ≤ z ⬝ᵥ (c • z) := by
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ z i * (c * z i)
    have hc : 0 ≤ c := div_nonneg (by norm_num) (sq_nonneg _)
    nlinarith [mul_nonneg hc (sq_nonneg (z i))]
  exact mul_pos (pow_pos (inv_pos.mpr (expNegInvGlue.pos_of_pos (sub_pos.mpr hz))) _)
    (add_pos_of_pos_of_nonneg one_pos hnon)

private theorem dBall_inside {n : ℕ} (z : RealCoords n) (hz : coordNormSq z < 1) :
    fderiv ℝ ballSphereParam z = fderiv ℝ stereo (radialExpand z) ∘L radialDiff z := by
  have hdiff : DifferentiableAt ℝ stereo (radialExpand z) := by
    apply differentiableAt_pi.mpr
    intro j
    let y := radialExpand z
    have hd := hasFDerivAt_coordNormSq y
    have h₁ := (hasFDerivAt_const (1 : ℝ) y).add hd
    have hnon := (stereoDen_pos y).ne'
    refine Fin.cases ?_ (fun l => ?_) j
    · exact (realFDerivDiv ((hasFDerivAt_const (1 : ℝ) y).sub hd) h₁ hnon).differentiableAt
    · exact ((realFDerivDiv (hasFDerivAt_const (2 : ℝ) y) h₁ hnon).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) l).hasFDerivAt).differentiableAt
  apply ((hdiff.hasFDerivAt.comp z (hasFDerivAt_radialExpand z hz)).congr_of_eventuallyEq ?_).fderiv
  filter_upwards [coordNormSq_smooth.continuous.continuousAt.eventually_lt continuousAt_const hz]
    with w hw
  exact ballSphereParam_eq_stereo w hw

open Matrix
open scoped Matrix Kronecker

noncomputable section

private abbrev spinIndex : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin 2 × spinIndex n

private instance spinFintype : (n : ℕ) → Fintype (spinIndex n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => by
    haveI := spinFintype n
    exact inferInstanceAs (Fintype (Fin 2 × spinIndex n))

private instance spinDecidableEq : (n : ℕ) → DecidableEq (spinIndex n)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | n + 1 => by
    haveI := spinDecidableEq n
    exact inferInstanceAs (DecidableEq (Fin 2 × spinIndex n))

private abbrev SpinMatrix (n : ℕ) := Matrix (spinIndex n) (spinIndex n) ℂ

private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
private def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

@[simp] private theorem neg_kroneckerC {a b c d : Type*} (A : Matrix a b ℂ) (B : Matrix c d ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext
  simp

@[simp] private theorem kronecker_negC {a b c d : Type*} (A : Matrix a b ℂ) (B : Matrix c d ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext
  simp

private theorem pauliX_sq : pauliX * pauliX = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]

private theorem pauliY_sq : pauliY * pauliY = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem pauliXY : pauliX * pauliY = (-Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliYX : pauliY * pauliX = -(pauliX * pauliY) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliXZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliYZ : pauliY * pauliZ = -(pauliZ * pauliY) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliX_star : pauliXᴴ = -pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

private theorem pauliY_star : pauliYᴴ = -pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY]

private theorem pauliZ_star : pauliZᴴ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

private def spinMatrices : (n : ℕ) → List (SpinMatrix n)
  | 0 => [Complex.I • 1]
  | n + 1 => (spinMatrices n).map (fun A => pauliZ ⊗ₖ A) ++
      [pauliX ⊗ₖ (1 : SpinMatrix n), pauliY ⊗ₖ (1 : SpinMatrix n)]

private theorem spinMatrices_length (n : ℕ) : (spinMatrices n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spinMatrices, ih]; omega

private theorem spinMatrices_sq (n : ℕ) : ∀ A ∈ spinMatrices n, A * A = -1 := by
  induction n with
  | zero =>
    intro A h
    simp only [spinMatrices, List.mem_singleton] at h
    subst A
    rw [smul_mul_smul, one_mul, Complex.I_mul_I, neg_one_smul]
  | succ n ih =>
    intro A h
    simp only [spinMatrices, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with ⟨A, hA, rfl⟩ | rfl | rfl
    · change (pauliZ ⊗ₖ A) * (pauliZ ⊗ₖ A) = -1
      rw [← mul_kronecker_mul, pauliZ_sq, ih A hA]
      simp [Matrix.one_kronecker_one]
    · change (pauliX ⊗ₖ (1 : SpinMatrix n)) * (pauliX ⊗ₖ (1 : SpinMatrix n)) = -1
      rw [← mul_kronecker_mul, pauliX_sq, one_mul]
      simp [Matrix.one_kronecker_one]
    · change (pauliY ⊗ₖ (1 : SpinMatrix n)) * (pauliY ⊗ₖ (1 : SpinMatrix n)) = -1
      rw [← mul_kronecker_mul, pauliY_sq, one_mul]
      simp [Matrix.one_kronecker_one]

private theorem spinMatrices_star (n : ℕ) : ∀ A ∈ spinMatrices n, Aᴴ = -A := by
  induction n with
  | zero =>
    intro A h
    simp only [spinMatrices, List.mem_singleton] at h
    subst A
    simp
  | succ n ih =>
    intro A h
    simp only [spinMatrices, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with ⟨A, hA, rfl⟩ | rfl | rfl
    · change (pauliZ ⊗ₖ A)ᴴ = -(pauliZ ⊗ₖ A)
      rw [conjTranspose_kronecker, pauliZ_star, ih A hA]
      simp
    · change (pauliX ⊗ₖ (1 : SpinMatrix n))ᴴ = -(pauliX ⊗ₖ (1 : SpinMatrix n))
      simp [conjTranspose_kronecker, pauliX_star]
    · change (pauliY ⊗ₖ (1 : SpinMatrix n))ᴴ = -(pauliY ⊗ₖ (1 : SpinMatrix n))
      simp [conjTranspose_kronecker, pauliY_star]

private theorem spinMatrices_pairwise (n : ℕ) :
    (spinMatrices n).Pairwise (fun A B => B * A = -(A * B)) := by
  induction n with
  | zero => simp [spinMatrices]
  | succ n ih =>
    rw [spinMatrices, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact ih.imp (fun {A B} h => by
        change (pauliZ ⊗ₖ B) * (pauliZ ⊗ₖ A) = -((pauliZ ⊗ₖ A) * (pauliZ ⊗ₖ B))
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, h]
        simp)
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq]
      refine ⟨?_, by simp⟩
      change (pauliY ⊗ₖ (1 : SpinMatrix n)) * (pauliX ⊗ₖ (1 : SpinMatrix n)) =
        -((pauliX ⊗ₖ (1 : SpinMatrix n)) * (pauliY ⊗ₖ (1 : SpinMatrix n)))
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, pauliYX]
      simp
    · intro A hA B hB
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · change (pauliX ⊗ₖ (1 : SpinMatrix n)) * (pauliZ ⊗ₖ A) =
          -((pauliZ ⊗ₖ A) * (pauliX ⊗ₖ (1 : SpinMatrix n)))
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, pauliXZ]
        simp
      · change (pauliY ⊗ₖ (1 : SpinMatrix n)) * (pauliZ ⊗ₖ A) =
          -((pauliZ ⊗ₖ A) * (pauliY ⊗ₖ (1 : SpinMatrix n)))
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, pauliYZ]
        simp

private theorem pauliZ_kronecker_list_prod {n : ℕ} (L : List (SpinMatrix n)) :
    (L.map (fun A => pauliZ ⊗ₖ A)).prod = (pauliZ ^ L.length) ⊗ₖ L.prod := by
  induction L with
  | nil => simp [one_kronecker_one]
  | cons A L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    rw [← mul_kronecker_mul, pow_succ']

private theorem spinMatrices_prod (n : ℕ) :
    (spinMatrices n).prod = (Complex.I * (-Complex.I) ^ n) • 1 := by
  induction n with
  | zero => simp [spinMatrices]
  | succ n ih =>
    have hpow : pauliZ ^ (spinMatrices n).length = pauliZ := by
      rw [spinMatrices_length, pow_succ, pow_mul, pow_two pauliZ, pauliZ_sq, one_pow, one_mul]
    change ((spinMatrices n).map (fun A => pauliZ ⊗ₖ A) ++
      [pauliX ⊗ₖ (1 : SpinMatrix n), pauliY ⊗ₖ (1 : SpinMatrix n)]).prod = _
    rw [List.prod_append, pauliZ_kronecker_list_prod, hpow, ih]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_kronecker_mul, pauliXY, ← mul_kronecker_mul]
    simp [Matrix.smul_kronecker, Matrix.kronecker_smul, pauliZ_sq, pow_succ, smul_smul,
      mul_comm (-Complex.I), mul_assoc]

private abbrev spinSize (k : ℕ) : ℕ := Fintype.card (spinIndex k)

private instance spinNonempty : (n : ℕ) → Nonempty (spinIndex n)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | n + 1 => by
    haveI := spinNonempty n
    exact inferInstanceAs (Nonempty (Fin 2 × spinIndex n))

private def spinReindex (k : ℕ) : SpinMatrix k ≃ₐ[ℂ] CMat (spinSize k) :=
  Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (spinIndex k))

private def spinΓ (k : ℕ) (i : Fin (2 * k + 1)) : CMat (spinSize k) :=
  spinReindex k ((spinMatrices k).get (i.cast (spinMatrices_length k).symm))

private theorem spinΓ_sq (k : ℕ) (i : Fin (2 * k + 1)) : spinΓ k i * spinΓ k i = -1 := by
  simp only [spinΓ, ← map_mul, spinMatrices_sq _ _ (List.get_mem ..), map_neg, map_one]

private theorem spinΓ_star (k : ℕ) (i : Fin (2 * k + 1)) : (spinΓ k i)ᴴ = -(spinΓ k i) := by
  ext a b
  exact congrArg (fun A : SpinMatrix k => A ((Fintype.equivFin _).symm a)
      ((Fintype.equivFin _).symm b)) (spinMatrices_star _ _ (List.get_mem ..))

private theorem spinΓ_anti (k : ℕ) (i j : Fin (2 * k + 1)) (h : i ≠ j) :
    spinΓ k i * spinΓ k j = -(spinΓ k j * spinΓ k i) := by
  have hp := List.pairwise_iff_get.mp (spinMatrices_pairwise k)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have he := hp (i.cast (spinMatrices_length k).symm)
      (j.cast (spinMatrices_length k).symm) hlt
    simp only [spinΓ, ← map_mul, ← map_neg]
    rw [he, neg_neg]
  · have he := hp (j.cast (spinMatrices_length k).symm)
      (i.cast (spinMatrices_length k).symm) hgt
    simp only [spinΓ, ← map_mul, ← map_neg]
    rw [he]

private theorem spinΓ_prod (k : ℕ) :
    (List.ofFn (spinΓ k)).prod = (Complex.I * (-Complex.I) ^ k) • 1 := by
  have hlist : List.ofFn (spinΓ k) = (spinMatrices k).map (spinReindex k) := by
    apply List.ext_get
    · simp [spinMatrices_length]
    · intro i hi hj
      rw [List.get_ofFn]
      simp only [List.get_eq_getElem, List.getElem_map]
      rfl
  rw [hlist, ← map_list_prod, spinMatrices_prod, map_smul, map_one]

private theorem weightedCliffordSquare {A : Type*} [Ring A] [Algebra ℝ A] {m : ℕ}
    (a : Fin m → ℝ) (v : Fin m → A) (hs : ∀ i, v i * v i = -1)
    (ha : ∀ i j, i ≠ j → v i * v j = -(v j * v i)) :
    (∑ i, a i • v i) * (∑ i, a i • v i) = -(∑ i, (a i)^2) • (1 : A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let w := ∑ i : Fin m, a i.succ • v i.succ
    let b := a 0 • v 0
    have hbs : b * b = -(a 0)^2 • (1 : A) := by
      rw [show b = a 0 • v 0 from rfl, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        hs, smul_smul, smul_neg, neg_smul, pow_two]
    have hw : w * w = -(∑ i : Fin m, a i.succ ^ 2) • (1 : A) :=
      ih (a ∘ Fin.succ) (v ∘ Fin.succ) (fun i => hs i.succ)
        (fun i j hij => ha i.succ j.succ (Fin.succ_injective _ |>.ne hij))
    have hbw : b * w = -(w * b) := by
      simp only [b, w, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      rw [ha 0 i.succ (Fin.succ_ne_zero i).symm, mul_comm (a 0), smul_neg]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    change (b + w) * (b + w) = _ 
    rw [add_mul, mul_add, mul_add, hbw, hbs, hw, neg_add, add_smul]
    abel

private def cliffordMap (k : ℕ) : (Fin (2 * k + 2) → ℝ) →ₗ[ℝ] CMat (spinSize k) where
  toFun z := z 0 • 1 + ∑ i : Fin (2 * k + 1), z i.succ • spinΓ k i
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum, smul_smul]

private theorem cliffordMap_apply (k : ℕ) (z : Fin (2 * k + 2) → ℝ) :
    cliffordMap k z = z 0 • 1 + ∑ i : Fin (2 * k + 1), z i.succ • spinΓ k i := rfl

private theorem cliffordMap_norm (k : ℕ) (z : Fin (2 * k + 2) → ℝ) :
    (cliffordMap k z)ᴴ * cliffordMap k z = (∑ i, z i ^ 2) • 1 := by
  let W := ∑ i : Fin (2 * k + 1), z i.succ • spinΓ k i
  have hreal (a : ℝ) (M : CMat (spinSize k)) : (a • M)ᴴ = a • Mᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply, Complex.real_smul]
  have hW : Wᴴ = -W := by
    simp only [W, Matrix.conjTranspose_sum, hreal, spinΓ_star, smul_neg, Finset.sum_neg_distrib]
  have hs : W * W = -(∑ i : Fin (2 * k + 1), z i.succ ^ 2) • 1 :=
    weightedCliffordSquare _ _ (spinΓ_sq k) (spinΓ_anti k)
  change (z 0 • 1 + W)ᴴ * (z 0 • 1 + W) = _
  rw [Fin.sum_univ_succ]
  rw [conjTranspose_add, hreal, conjTranspose_one, hW, add_mul, mul_add, mul_add,
    neg_mul, neg_mul, hs]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    smul_smul, neg_smul, neg_neg, add_smul, pow_two]
  abel

private theorem cliffordMap_norm' (k : ℕ) (z : Fin (2 * k + 2) → ℝ) :
    cliffordMap k z * (cliffordMap k z)ᴴ = (∑ i, z i ^ 2) • 1 := by
  let s := ∑ i, z i ^ 2
  have h₀ : (cliffordMap k z)ᴴ * cliffordMap k z = s • 1 := cliffordMap_norm k z
  by_cases hs : s = 0
  · have hz (i) : z i = 0 := by
      have hi : z i ^ 2 ≤ s :=
        Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      rw [hs] at hi
      nlinarith
    rw [show z = 0 by funext i; exact hz i, map_zero]
    simp
  · have h₁ : (s⁻¹ • (cliffordMap k z)ᴴ) * cliffordMap k z = 1 := by
      rw [Algebra.smul_mul_assoc, h₀, smul_smul, inv_mul_cancel₀ hs, one_smul]
    have hh := congrArg (fun A : CMat (spinSize k) => s • A) (mul_eq_one_comm.mp h₁)
    rw [Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hs, one_smul] at hh
    exact hh

private theorem cliffordMap_north (k : ℕ) :
    cliffordMap k (Fin.cons 1 (fun _ => 0)) = 1 := by simp [cliffordMap_apply]

private theorem cliffordMap_frame (k : ℕ) (i : Fin (2 * k + 1)) :
    cliffordMap k (Fin.cons 0 (Pi.single i 1)) = spinΓ k i := by
  classical
  rw [cliffordMap_apply]
  simp only [Fin.cons_zero, zero_smul, zero_add, Fin.cons_succ, Pi.single, Function.update,
    Pi.zero_apply, ite_smul]
  simp
private theorem dot_add_self {n : ℕ} (x y : RVec n) :
    dot (x + y) (x + y) = dot x x + dot y y + 2 * dot x y := by
  simp only [dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem cliffordPolarization {n r : ℕ} (G : RVec n →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ)
    (hG : ∀ z, (G z)ᴴ * G z = dot z z • 1) (x y : RVec n) :
    (G x)ᴴ * G y + (G y)ᴴ * G x = (2 * dot x y) • 1 := by
  calc
    _ = (G (x + y))ᴴ * G (x + y) - (G x)ᴴ * G x - (G y)ᴴ * G y := by
      simp only [map_add, conjTranspose_add, add_mul, mul_add]
      abel
    _ = _ := by
      rw [hG, hG, hG, dot_add_self]
      module

private theorem cliffordTangentMul {n r : ℕ} (G : RVec n →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ)
    (hG : ∀ z, (G z)ᴴ * G z = dot z z • 1)
    {x u v : RVec n} (hx : dot x x = 1) (hu : dot x u = 0) :
    ((G x)ᴴ * G u) * ((G x)ᴴ * G v) = -((G u)ᴴ * G v) := by
  have h1 : (G x)ᴴ * G x = 1 := by rw [hG, hx, one_smul]
  have h2 : G x * (G x)ᴴ = 1 := mul_eq_one_comm.mp h1
  have hp := cliffordPolarization G hG x u
  rw [hu, mul_zero, zero_smul] at hp
  have hneg : (G x)ᴴ * G u = -((G u)ᴴ * G x) := eq_neg_of_add_eq_zero_left hp
  conv_lhs => rw [hneg]
  rw [neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (G x), h2, Matrix.one_mul]

private theorem cliffordTangentSquare {n r : ℕ} (G : RVec n →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ)
    (hG : ∀ z, (G z)ᴴ * G z = dot z z • 1)
    {x u : RVec n} (hx : dot x x = 1) (hu : dot x u = 0) (hu₁ : dot u u = 1) :
    ((G x)ᴴ * G u) * ((G x)ᴴ * G u) = -1 := by
  rw [cliffordTangentMul G hG hx hu, hG, hu₁, one_smul]

private theorem cliffordTangentAnti {n r : ℕ} (G : RVec n →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ)
    (hG : ∀ z, (G z)ᴴ * G z = dot z z • 1)
    {x u v : RVec n} (hx : dot x x = 1) (hu : dot x u = 0)
    (hv : dot x v = 0) (huv : dot u v = 0) :
    ((G x)ᴴ * G u) * ((G x)ᴴ * G v) = -(((G x)ᴴ * G v) * ((G x)ᴴ * G u)) := by
  rw [cliffordTangentMul G hG hx hu, cliffordTangentMul G hG hx hv, neg_neg]
  have hp := cliffordPolarization G hG u v
  rw [huv, mul_zero, zero_smul] at hp
  exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hp)

open Set

noncomputable section

private theorem mul_int_smul {A : Type*} [Ring A] (a b : A) (n : ℤ) :
    a * (n • b) = n • (a * b) := (AddMonoidHom.mulLeft a).map_zsmul n b

private theorem int_smul_mul {A : Type*} [Ring A] (a b : A) (n : ℤ) :
    (n • a) * b = n • (a * b) := (AddMonoidHom.mulRight b).map_zsmul n a

private theorem product_mul_anticommute {A : Type*} [Ring A] (x : A) (L : List A)
    (h : ∀ a ∈ L, x * a = -(a * x)) :
    L.prod * x = (-1 : ℤ) ^ L.length • (x * L.prod) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a * x = -(x * a) := neg_eq_iff_eq_neg.mp (h a (List.mem_cons_self)).symm
    rw [List.prod_cons, List.length_cons, mul_assoc,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      mul_int_smul, ← mul_assoc, ha, neg_mul, smul_neg, ← neg_smul, pow_succ]
    simp [mul_assoc]

private theorem square_anticommuting_product {A : Type*} [Ring A] (L : List A)
    (h : L.Pairwise (fun a b => a * b = -(b * a)))
    (hs : ∀ a ∈ L, a * a = -1) :
    L.prod * L.prod = (-1 : ℤ) ^ ((L.length + 1).choose 2) • (1 : A) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hp⟩ := List.pairwise_cons.mp h
    have hprod := ih hp (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    rw [List.prod_cons, List.length_cons]
    calc
      (a * L.prod) * (a * L.prod) = (a * (L.prod * a)) * L.prod := by simp [mul_assoc]
      _ = (-1 : ℤ) ^ L.length • ((a * a) * (L.prod * L.prod)) := by
        rw [product_mul_anticommute a L ha, mul_int_smul, int_smul_mul]
        simp [mul_assoc]
      _ = _ := by
        rw [hs a (List.mem_cons_self), neg_one_mul, hprod, ← neg_smul, smul_smul,
          ← neg_one_mul ((-1 : ℤ) ^ (L.length + 1).choose 2), ← pow_succ', ← pow_add]
        congr 2
        calc
          L.length + ((L.length + 1).choose 2 + 1) =
              (L.length + 1).choose 2 + (L.length + 1) := by omega
          _ = (L.length + 1 + 1).choose 2 := by
            rw [Nat.choose_succ_succ' (L.length + 1) 1, Nat.choose_one_right, show 1 + 1 = 2 by rfl]
            omega

open scoped Topology in
private theorem constant_scalar_branch {A X : Type*} [NormedRing A] [CompleteSpace A]
    [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → A) (c : A) (hf : Continuous f) (hc : IsUnit (c + c))
    (hcomm : ∀ x, Commute (f x) c) (hsq : ∀ x, f x * f x = c * c)
    (x₀ : X) (h₀ : f x₀ = c) : ∀ x, f x = c := by
  have heq : {x | f x = c} = {x | IsUnit (f x + c)} := by
    ext x
    constructor
    · intro h
      change f x = c at h
      simpa only [mem_setOf_eq, h] using hc
    · intro h
      change f x = c
      change IsUnit (f x + c) at h
      have hz : (f x - c) * (f x + c) = 0 := by
        rw [sub_mul, mul_add, mul_add, hsq x, (hcomm x).eq]
        rw [add_comm (c * f x), sub_self]
      obtain ⟨u, hu⟩ := h
      apply sub_eq_zero.mp
      rw [← hu] at hz
      exact u.mul_left_eq_zero.mp hz
  have hopen : IsOpen {x | f x = c} := by
    rw [heq]
    exact Units.isOpen.preimage (hf.add continuous_const)
  have hclosed : IsClosed {x | f x = c} := isClosed_eq hf continuous_const
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x₀, h₀⟩
  intro x
  change x ∈ {x | f x = c}
  rw [hall]
  exact mem_univ x

private theorem product_removeNth_anti {A : Type*} [Ring A] {n : ℕ} (v : Fin (n+1) → A)
    (ha : ∀ i j, i ≠ j → v i * v j = -(v j * v i)) (i : Fin (n+1)) :
    v i * (List.ofFn (i.removeNth v)).prod =
      (-1 : ℤ) ^ i.val • (List.ofFn v).prod := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst i
    rw [List.ofFn_succ]
    simp
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [List.ofFn_succ]
      simp [Fin.tail]
    · let w := v ∘ Fin.succ
      have hv : Fin.cons (v 0) w = v := by
        funext k
        exact Fin.cases rfl (fun _ => rfl) k
      have hrest : j.succ.removeNth v = Fin.cons (v 0) (j.removeNth w) := by
        rw [← hv]
        exact Fin.cons_comp_succ_succAbove (v 0) w j
      rw [hrest, List.ofFn_cons, List.prod_cons, ← mul_assoc,
        ha j.succ 0 (Fin.succ_ne_zero _), neg_mul, mul_assoc]
      change -(v 0 * (w j * (List.ofFn (j.removeNth w)).prod)) = _
      rw [ih w (fun a b hab => ha a.succ b.succ ((Fin.succ_injective _).ne hab)) j, mul_int_smul,
        ← neg_smul, show j.succ.val = j.val + 1 from rfl, pow_succ, mul_neg_one]
      congr 1
      exact (congrArg List.prod (congrArg List.ofFn hv)).symm.trans
        (by rw [List.ofFn_cons, List.prod_cons]) |>.symm

private theorem product_perm_anti {A : Type*} [Ring A] {n : ℕ} (v : Fin n → A)
    (ha : ∀ i j, i ≠ j → v i * v j = -(v j * v i)) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (v ∘ σ)).prod = Equiv.Perm.sign σ • (List.ofFn v).prod := by
  induction n with
  | zero =>
    have h : σ = 1 := Subsingleton.elim _ _
    simp [h]
  | succ n ih =>
    obtain ⟨⟨i, τ⟩, rfl⟩ := (insertPermutation n).surjective σ
    have hv : v ∘ insertPermutation n (i, τ) = Fin.cons (v i) (i.removeNth v ∘ τ) := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp [insertPermutation_zero]
      · simp [insertPermutation_succ, Fin.removeNth]
    have hrem (a b : Fin n) (hab : a ≠ b) :
        i.removeNth v a * i.removeNth v b = -(i.removeNth v b * i.removeNth v a) :=
      ha (i.succAbove a) (i.succAbove b) (Fin.succAbove_right_injective.ne hab)
    rw [hv, List.ofFn_succ, List.prod_cons]
    change v i * (List.ofFn (i.removeNth v ∘ τ)).prod = _
    rw [ih (i.removeNth v) hrem τ, insertPermutation_sign]
    change v i * ((Equiv.Perm.sign τ : ℤ) • (List.ofFn (i.removeNth v)).prod) =
      (((-1 : ℤˣ) ^ i.val * Equiv.Perm.sign τ : ℤˣ) : ℤ) • (List.ofFn v).prod
    rw [mul_int_smul, product_removeNth_anti v ha, smul_smul, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, mul_comm]

private theorem alternatingMatrixTrace_anti {n r : ℕ} (v : Fin n → CMat r)
    (ha : ∀ i j, i ≠ j → v i * v j = -(v j * v i)) :
    alternatingMatrixTrace n r v = n.factorial • (List.ofFn v).prod.trace := by
  rw [alternatingMatrixTrace_apply]
  have h (σ : Equiv.Perm (Fin n)) :
      Equiv.Perm.sign σ • (List.ofFn (v ∘ σ)).prod.trace = (List.ofFn v).prod.trace := by
    rw [product_perm_anti v ha]
    change (Equiv.Perm.sign σ : ℤ) •
      (Matrix.traceLinearMap (α := ℝ) (R := ℂ) (n := Fin r)
        ((Equiv.Perm.sign σ : ℤ) • (List.ofFn v).prod)) = _
    rw [map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    rfl
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

open Matrix

private theorem adjoint_inverse {r : ℕ} (A : CMat r) (h : Aᴴ * A = 1) :
    IsUnit A ∧ Ring.inverse A = Aᴴ := by
  let U : (CMat r)ˣ := ⟨A, Aᴴ, mul_eq_one_comm.mp h, h⟩
  exact ⟨U.isUnit, Ring.inverse_unit U⟩

private def cliffordFrame (k : ℕ) (y : RealCoords (2*k+1)) (i : Fin (2*k+1)) :
    CMat (spinSize k) :=
  (cliffordMap k (stereo y))ᴴ * cliffordMap k (stereoFrame y i)

private theorem clifford_dot_norm (k : ℕ) (z : RealCoords (2*k+2)) :
    (cliffordMap k z)ᴴ * cliffordMap k z = dot z z • 1 := by
  rw [dot_self]
  exact cliffordMap_norm k z

private theorem cliffordFrame_sq (k : ℕ) (y : RealCoords (2*k+1)) (i : Fin (2*k+1)) :
    cliffordFrame k y i * cliffordFrame k y i = -1 :=
  cliffordTangentSquare (cliffordMap k) (clifford_dot_norm k) (stereo_norm y)
    (stereoFrame_tangent y i) (by simp [stereoFrame_dot])

private theorem cliffordFrame_anti (k : ℕ) (y : RealCoords (2*k+1))
    (i j : Fin (2*k+1)) (hij : i ≠ j) :
    cliffordFrame k y i * cliffordFrame k y j = -(cliffordFrame k y j * cliffordFrame k y i) :=
  cliffordTangentAnti (cliffordMap k) (clifford_dot_norm k) (stereo_norm y)
    (stereoFrame_tangent y i) (stereoFrame_tangent y j) (by simp [stereoFrame_dot, hij])

private theorem cliffordFrame_zero (k : ℕ) (i : Fin (2*k+1)) :
    cliffordFrame k 0 i = spinΓ k i := by
  have hs : stereo (0 : RealCoords (2*k+1)) = Fin.cons 1 (fun _ => 0) := by
    simp [stereo, coordNormSq]
    rfl
  have ht : stereoFrame (0 : RealCoords (2*k+1)) i = Fin.cons 0 (Pi.single i 1) := by
    simp [stereoFrame, chartFrame]
  rw [cliffordFrame, hs, ht, cliffordMap_north, conjTranspose_one, Matrix.one_mul, cliffordMap_frame]

private theorem continuous_ofFn_prod {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A]
    [Monoid A] [ContinuousMul A] {n : ℕ} (f : Fin n → Y → A)
    (h : ∀ i, Continuous (f i)) : Continuous (fun y => (List.ofFn fun i => f i y).prod) := by
  induction n with
  | zero => simpa using (continuous_const (y := (1 : A)))
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (ih (fun i => f i.succ) fun i => h i.succ)

private def spinScalar (k : ℕ) : ℂ := Complex.I * (-Complex.I)^k

private theorem spinScalar_ne (k : ℕ) : spinScalar k ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))

private theorem cliffordFrame_prod (k : ℕ) (y : RealCoords (2*k+1)) :
    (List.ofFn (cliffordFrame k y)).prod = spinScalar k • 1 := by
  let P (y : RealCoords (2*k+1)) := (List.ofFn (cliffordFrame k y)).prod
  let c : CMat (spinSize k) := spinScalar k • 1
  have h₀ : P 0 = c := by
    change (List.ofFn (cliffordFrame k 0)).prod = c
    rw [show cliffordFrame k 0 = spinΓ k from funext (cliffordFrame_zero k), spinΓ_prod]
    rfl
  have hs (y) : P y * P y = (-1 : ℤ) ^ ((2*k+1 + 1).choose 2) • (1 : CMat (spinSize k)) := by
    have hp := square_anticommuting_product (List.ofFn (cliffordFrame k y))
      (List.pairwise_ofFn.mpr fun i j hij => cliffordFrame_anti k y i j hij.ne)
      (fun A hA => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
        exact cliffordFrame_sq k y i)
    simpa only [List.length_ofFn] using hp
  have hC : Continuous P := by
    apply continuous_ofFn_prod (fun i y => cliffordFrame k y i)
    intro i
    have hG := (cliffordMap k).continuous_of_finiteDimensional
    exact ((hG.comp stereo_continuous).matrix_conjTranspose).mul
      (hG.comp (stereoFrame_continuous i))
  have hccomm (y) : Commute (P y) c := by
    change Commute (P y) (spinScalar k • 1)
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commutes _ _).symm
  have hunit : IsUnit (c + c) := by
    change IsUnit (spinScalar k • (1 : CMat (spinSize k)) + spinScalar k • 1)
    rw [← Algebra.algebraMap_eq_smul_one]
    rw [← map_add]
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) (spinScalar_ne k)
  exact constant_scalar_branch P c hC hunit hccomm
    (fun z => (hs z).trans (by simpa only [h₀] using (hs 0).symm)) 0 h₀ y

private def cliffordTraceConstant (k : ℕ) : ℂ :=
  (2*k+1).factorial • ((spinScalar k • (1 : CMat (spinSize k))).trace)

private theorem cliffordTraceConstant_ne (k : ℕ) : cliffordTraceConstant k ≠ 0 := by
  unfold cliffordTraceConstant
  have h : 0 < spinSize k := Fintype.card_pos
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (mul_ne_zero (spinScalar_ne k) (Nat.cast_ne_zero.mpr h.ne'))

private theorem altMap_det_factor {n : ℕ} (A : RealCoords n [⋀^Fin n]→ₗ[ℝ] ℂ)
    (D : RealCoords n →ₗ[ℝ] RealCoords n) :
    A (fun i => D (chartFrame n i)) = LinearMap.det D • A (chartFrame n) := by
  let e := Pi.basisFun ℝ (Fin n)
  have he : (e : Fin n → RealCoords n) = chartFrame n := by
    funext i
    exact Pi.basisFun_apply _ _ i
  rw [← he]
  let B : ℝ →ₗ[ℝ] ℂ := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (A e)
  have h : A = B.compAlternatingMap e.det := by
    apply e.ext_alternating
    intro j hj
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
    change A (e ∘ σ) = (B.compAlternatingMap e.det) (e ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [B, Module.Basis.det_self]
  have h₁ (v : Fin n → RealCoords n) : A v = e.det v • A e :=
    DFunLike.congr_fun h v
  rw [h₁, show (fun i => D (e i)) = D ∘ e from rfl, Module.Basis.det_comp, Module.Basis.det_self, mul_one]

private def cliffordIntegrand (k : ℕ) (z : RealCoords (2*k+1)) : ℂ :=
  let F := cliffordMap k ∘ ballSphereParam
  maurerTrace _ _ (F z) (fun i => fderiv ℝ F z (chartFrame _ i))

private theorem cliffordIntegrand_inside (k : ℕ) (z : RealCoords (2*k+1))
    (hz : coordNormSq z < 1) :
    cliffordIntegrand k z =
      (LinearMap.det (radialDiff z).toLinearMap * (2 / (1 + coordNormSq (radialExpand z))) ^ (2*k+1))
        • cliffordTraceConstant k := by
  let y := radialExpand z
  let G := (cliffordMap k).toContinuousLinearMap
  have hG : (G (stereo y))ᴴ * G (stereo y) = 1 := by
    change (cliffordMap k (stereo y))ᴴ * cliffordMap k (stereo y) = _
    rw [clifford_dot_norm, stereo_norm, one_smul]
  have hD := (G.hasFDerivAt.comp z
    (ballSphereParam_smooth.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (cliffordMap k ∘ ballSphereParam) z = _ at hD
  unfold cliffordIntegrand
  dsimp only
  rw [hD, dBall_inside z hz]
  change maurerTrace _ _ (cliffordMap k (ballSphereParam z)) _ = _
  rw [ballSphereParam_eq_stereo z hz]
  let A := (maurerTrace (2*k+1) (spinSize k) (G (stereo y))).toAlternatingMap.compLinearMap
    (G.toLinearMap.comp (fderiv ℝ stereo y).toLinearMap)
  change A (fun i => (radialDiff z) (chartFrame _ i)) = _
  change A (fun i => (radialDiff z).toLinearMap (chartFrame _ i)) = _
  rw [altMap_det_factor A (radialDiff z).toLinearMap]
  have hAe : A (chartFrame _) =
      (2 / (1 + coordNormSq y)) ^ (2*k+1) • cliffordTraceConstant k := by
    change continuousAltTrace (2*k+1) (spinSize k)
      (fun i => Ring.inverse (G (stereo y)) * G (fderiv ℝ stereo y (chartFrame _ i))) = _
    simp_rw [fderiv_stereo_frame, map_smul, Algebra.mul_smul_comm, (adjoint_inverse _ hG).2]
    change continuousAltTrace (2*k+1) (spinSize k)
      (fun i => (2 / (1 + coordNormSq y)) • cliffordFrame k y i) = _
    rw [continuousAltTrace_apply, AlternatingMap.map_smul_univ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, alternatingMatrixTrace_anti _ (cliffordFrame_anti k y),
      cliffordFrame_prod]
    rfl
  rw [hAe, smul_smul]

private theorem cliffordIntegrand_outside (k : ℕ) (z : RealCoords (2*k+1))
    (hz : 1 ≤ coordNormSq z) : cliffordIntegrand k z = 0 := by
  let G := (cliffordMap k).toContinuousLinearMap
  have hD := (G.hasFDerivAt.comp z
    (ballSphereParam_smooth.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (cliffordMap k ∘ ballSphereParam) z = _ at hD
  unfold cliffordIntegrand
  dsimp only
  rw [hD, dBall_outside z hz]
  have he : (fun i =>
      (G ∘SL (0 : RealCoords (2*k+1) →L[ℝ] RealCoords ((2*k+1)+1)))
        (chartFrame (2*k+1) i)) = 0 := by
    funext i
    change G 0 = 0
    exact G.map_zero
  let A := maurerTrace (2*k+1) (spinSize k) ((cliffordMap k ∘ ballSphereParam) z)
  exact (congrArg (fun v => A v) he).trans A.map_zero

private theorem cliffordIntegral_ne (k : ℕ) :
    clutchIntegral (cliffordMap k ∘ ballSphereParam) ≠ 0 := by
  let n := 2*k+1
  let C := cliffordTraceConstant k
  let F : RealCoords n → CMat (spinSize k) := cliffordMap k ∘ ballSphereParam
  have hF : ContDiff ℝ ∞ F :=
    (cliffordMap k).toContinuousLinearMap.contDiff.comp ballSphereParam_smooth
  have hU (z : RealCoords n) : IsUnit (F z) := by
    apply (adjoint_inverse _ ?_).1
    change (cliffordMap k (ballSphereParam z))ᴴ * cliffordMap k (ballSphereParam z) = 1
    rw [clifford_dot_norm, dot_self, ballSphereParam_normSq, one_smul]
  have hcont : Continuous (cliffordIntegrand k) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (maurerTrace_eval_smooth (hF.contDiffAt.of_le (by decide)) (hU z)
      (fun i x => fderiv ℝ F x (chartFrame n i)) (fun i =>
        (hF.contDiffAt.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).fderiv_right_succ.clm_apply
          contDiffAt_const)).continuousAt
  let q (z : RealCoords n) : ℝ := (C⁻¹ * cliffordIntegrand k z).re
  have hq : Continuous q := Complex.continuous_re.comp (continuous_const.mul hcont)
  have hqf (z : RealCoords n) (hz : coordNormSq z < 1) :
      q z = LinearMap.det (radialDiff z).toLinearMap *
        (2 / (1 + coordNormSq (radialExpand z))) ^ n := by
    change (C⁻¹ * cliffordIntegrand k z).re = _
    rw [cliffordIntegrand_inside k z hz, Complex.real_smul, ← mul_assoc,
      mul_comm C⁻¹, mul_assoc, inv_mul_cancel₀ (cliffordTraceConstant_ne k),
      mul_one, Complex.ofReal_re]
  have hn : 0 ≤ q := by
    intro z
    by_cases hz : coordNormSq z < 1
    · rw [hqf z hz]
      exact (mul_pos (radialDiff_det_pos z hz)
        (pow_pos (div_pos (by norm_num) (stereoDen_pos _)) _)).le
    · simp [q, cliffordIntegrand_outside k z (le_of_not_gt hz)]
  have hq0 : q 0 ≠ 0 := by
    have hz : coordNormSq (0 : RealCoords n) < 1 := by simp [coordNormSq]
    rw [hqf 0 hz]
    exact (mul_pos (radialDiff_det_pos _ hz)
      (pow_pos (div_pos (by norm_num) (stereoDen_pos _)) _)).ne'
  let B : Set (RealCoords n) := Icc (fun _ => -2) (fun _ => 2)
  have hB : IsCompact B := isCompact_Icc
  have hpos : 0 < ∫ z in B, q z := by
    apply (integral_pos_iff_support_of_nonneg (μ := volume.restrict B) hn (show IntegrableOn q B volume from hq.continuousOn.integrableOn_Icc)).mpr
    rw [Measure.restrict_apply hq.isOpen_support.measurableSet]
    refine (IsOpen.measure_pos volume (hq.isOpen_support.inter isOpen_interior) ?_).trans_le
      (measure_mono (inter_subset_inter_right _ interior_subset))
    refine ⟨0, hq0, ?_⟩
    have hb : Metric.ball (0 : RealCoords n) 1 ⊆ B := by
      intro x hx
      have hm (i : Fin n) : |x i| < 1 := by
        have hh := dist_le_pi_dist x 0 i
        simpa [Real.dist_eq, dist_zero_right] using hh.trans_lt (Metric.mem_ball.mp hx)
      exact ⟨fun i => by have := abs_lt.mp (hm i); linarith,
        fun i => by have := abs_lt.mp (hm i); linarith⟩
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds _ one_pos) hb)
  intro hz
  have hInt : IntegrableOn (fun z => C⁻¹ * cliffordIntegrand k z) B :=
    (continuous_const.mul hcont).continuousOn.integrableOn_Icc
  have hh : ∫ z in B, q z = 0 := by
    change (∫ z in B, (C⁻¹ * cliffordIntegrand k z).re) = 0
    change (∫ z in B, RCLike.re (C⁻¹ * cliffordIntegrand k z)) = 0
    rw [integral_re hInt, integral_const_mul]
    change (C⁻¹ * clutchIntegral F).re = 0
    rw [hz, mul_zero, Complex.zero_re]
  exact hpos.ne' hh


open Set Metric Filter
open scoped ContDiff Topology

noncomputable section

private theorem smoothApproxCompact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} (hK : IsCompact K) (f : C(K, F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x : K, dist (g x.val) (f x) < ε := by
  letI : TietzeExtension F := TietzeExtension.of_tvs ℝ
  obtain ⟨F₀, h₀⟩ := f.exists_restrict_eq hK.isClosed
  have hU : UniformContinuousOn F₀ (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous F₀.continuous.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hU (ε / 2) (half_pos hε)
  obtain ⟨g, hg, hbound⟩ := F₀.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min one_pos hδ)
  refine ⟨g, hg, fun x => ?_⟩
  have hEq : F₀ x.val = f x := DFunLike.congr_fun h₀ x
  rw [← hEq]
  apply (hbound _ (ε / 2) ?_).trans_lt (half_lt_self hε)
  intro y hy
  have hy' : dist y x.val < min 1 δ := hy
  exact (hclose y (mem_cthickening_of_dist_le _ x.val _ _ x.property (lt_min_iff.mp hy').1.le)
    x.val (self_subset_cthickening _ x.property) (lt_min_iff.mp hy').2).le

private theorem segmentInOpenOfUniformClose
    {E F : Type*} [TopologicalSpace E] [CompactSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set F} (hU : IsOpen U) {f : E → F} (hf : Continuous f) (hfU : ∀ x, f x ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (g h : E → F),
      (∀ x, dist (g x) (f x) < ε) → (∀ x, dist (h x) (f x) < ε) →
      ∀ x, segment ℝ (g x) (h x) ⊆ U := by
  have hr : IsCompact (Set.range f) := isCompact_range hf
  obtain ⟨ε, hε, hsub⟩ := hr.exists_thickening_subset_open hU (range_subset_iff.mpr hfU)
  refine ⟨ε, hε, fun g h hg hh x => ?_⟩
  have hball : ball (f x) ε ⊆ thickening ε (Set.range f) := by
    intro y hy
    exact mem_thickening_iff.mpr ⟨f x, mem_range_self x, hy⟩
  exact ((convex_ball (f x) ε).segment_subset (hg x) (hh x)).trans (hball.trans hsub)


private theorem clutchIntegral_zero_dimension {n r : ℕ} (h : 2 * r * r < n)
    (f : RVec n → CMat r) : clutchIntegral f = 0 := by
  have hev (z : RVec n) :
      maurerTrace n r (f z) (fun i => fderiv ℝ f z (coordinateFrame n i)) = 0 := by
    change continuousAltTrace n r (fun i =>
      Ring.inverse (f z) * fderiv ℝ f z (coordinateFrame n i)) = 0
    exact (continuousAltTrace_apply n r _).trans
      (congrArg (fun L : CMat r [⋀^Fin n]→ₗ[ℝ] ℂ => L _) (alternatingMatrixTrace_zero n r h))
  simp only [clutchIntegral, hev, integral_zero]

private theorem clutchIntegral_constant {n r : ℕ} (h : 0 < n) (c : CMat r) :
    clutchIntegral (fun _ : RVec n => c) = 0 := by
  letI : Nonempty (Fin n) := ⟨⟨0, h⟩⟩
  have hev (z : RVec n) :
      maurerTrace n r c (fun i => fderiv ℝ (fun _ : RVec n => c) z (coordinateFrame n i)) = 0 := by
    rw [show fderiv ℝ (fun _ : RVec n => c) z = 0 from fderiv_const_apply c]
    exact (maurerTrace n r c).map_zero
  simp only [clutchIntegral, hev, integral_zero]


open Metric unitInterval


private def coordSphereSet (n : ℕ) : Set (RVec (n + 1)) := {z | coordNormSq z = 1}
private abbrev CoordSphere (n : ℕ) := ↥(coordSphereSet n)

private theorem coordSphereSet_compact (n : ℕ) : IsCompact (coordSphereSet n) := by
  apply (isCompact_Icc (α := RVec (n + 1)) (a := fun _ => -1) (b := fun _ => 1)).of_isClosed_subset
  · exact isClosed_eq coordNormSq_smooth.continuous continuous_const
  · intro x hx
    change coordNormSq x = 1 at hx
    have h (i : Fin (n+1)) := coordNormSq_ge x i
    rw [hx] at h
    exact ⟨fun i => by nlinarith [h i], fun i => by nlinarith [h i]⟩

private instance coordSphereCompact (n : ℕ) : CompactSpace (CoordSphere n) :=
  isCompact_iff_compactSpace.mp (coordSphereSet_compact n)

private def chartToSphere {n : ℕ} (x : RVec n) : CoordSphere n :=
  ⟨ballSphereParam x, ballSphereParam_normSq x⟩

private abbrev ClutchMap (n r : ℕ) := C(CoordSphere n, (CMat r)ˣ)

private def unitsMap {Y : Type*} [TopologicalSpace Y] {r : ℕ} (f : Y → CMat r)
    (hf : Continuous f) (hu : ∀ x, IsUnit (f x)) : C(Y, (CMat r)ˣ) :=
  ⟨fun x => (hu x).unit, Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr (by
    have he : ((↑) : (CMat r)ˣ → CMat r) ∘ (fun x => (hu x).unit) = f :=
      funext fun x => (hu x).unit_spec
    rw [he]
    exact hf)⟩

@[simp] private theorem unitsMap_val {Y : Type*} [TopologicalSpace Y] {r : ℕ} (f : Y → CMat r)
    (hf : Continuous f) (hu : ∀ x, IsUnit (f x)) (x : Y) :
    ((unitsMap f hf hu x : (CMat r)ˣ) : CMat r) = f x := (hu x).unit_spec

private def smoothSphereMap {n r : ℕ} (f : RVec (n+1) → CMat r)
    (hf : ContDiff ℝ ∞ f) (hu : ∀ z : CoordSphere n, IsUnit (f z)) : ClutchMap n r :=
  unitsMap (fun z => f z) (hf.continuous.comp continuous_subtype_val) hu

@[simp] private theorem smoothSphereMap_val {n r : ℕ} (f : RVec (n+1) → CMat r)
    (hf : ContDiff ℝ ∞ f) (hu : ∀ z : CoordSphere n, IsUnit (f z)) (z : CoordSphere n) :
    ((smoothSphereMap f hf hu z : (CMat r)ˣ) : CMat r) = f z :=
  unitsMap_val _ _ _ _

private theorem smoothCylinderIndex {n r : ℕ} (hn : Odd n)
    (F : ℝ × RVec (n+1) → CMat r) (hF : ContDiff ℝ ∞ F)
    (hU : ∀ t : I, ∀ z : CoordSphere n, IsUnit (F (t, z))) :
    clutchIntegral (fun z => F (1, ballSphereParam z)) =
      clutchIntegral (fun z => F (0, ballSphereParam z)) := by
  let L : RVec (n+1) →L[ℝ] RVec n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  let f (w : RVec (n+1)) := F (w 0, ballSphereParam (L w))
  have hL (w : RVec (n+1)) (i : Fin n) : L w i = w i.succ := rfl
  have hsm : ContDiff ℝ ∞ f := hF.comp
    ((contDiff_apply ℝ ℝ 0).prodMk (ballSphereParam_smooth.comp L.contDiff))
  have hside (z : RVec (n+1)) (i : Fin (n+1)) (hi : i ≠ 0) (hz : |z i| = 2) :
      (f =ᶠ[𝓝 z] fun w => F (w 0, sphereSouth)) := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    have h := ballSphereParam_const_near_face (z := L z) (i := j) (by rw [hL, hz])
    filter_upwards [L.continuous.continuousAt.eventually h] with w hw
    change F (w 0, ballSphereParam (L w)) = F (w 0, sphereSouth)
    rw [hw]
  apply clutchIntegral_of_cylinder hn f (fun z _ => hsm.contDiffAt.of_le (by decide)) ?_
    (fun t => F (t, sphereSouth)) ?_
  · intro z hz
    exact hU ⟨z 0, hz.1 0, hz.2 0⟩ (chartToSphere (L z))
  · intro z _ ⟨i, hi, hz⟩
    exact ⟨hside z i hi hz, (hF.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) (z 0)⟩

private def linearCylinder {E : Type*} {r : ℕ} (f g : E → CMat r)
    (p : ℝ × E) : CMat r := (1 - p.1) • f p.2 + p.1 • g p.2

private theorem linearCylinder_mem {E : Type*} {r : ℕ} (f g : E → CMat r)
    (x : E) (t : I) : linearCylinder f g (t, x) ∈ segment ℝ (f x) (g x) := by
  exact ⟨1 - (t : ℝ), t, sub_nonneg.mpr t.property.2, t.property.1, by ring, rfl⟩

private theorem linearCylinder_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {f g : E → CMat r} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (linearCylinder f g) :=
  ((contDiff_const.sub contDiff_fst).smul (hf.comp contDiff_snd)).add
    (contDiff_fst.smul (hg.comp contDiff_snd))

private theorem linearCylinderIndex {n r : ℕ} (hn : Odd n)
    {f g : RVec (n+1) → CMat r} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hU : ∀ z : CoordSphere n, segment ℝ (f z) (g z) ⊆ {y | IsUnit y}) :
    clutchIntegral (g ∘ ballSphereParam) = clutchIntegral (f ∘ ballSphereParam) := by
  simpa [linearCylinder, Function.comp_def] using
    (smoothCylinderIndex hn (linearCylinder f g) (linearCylinder_smooth hf hg)
      (fun t z => hU z (linearCylinder_mem f g z.val t)))

private def cylinderFromSubset {n : ℕ}
    (p : ↥(Icc (0 : ℝ) 1 ×ˢ coordSphereSet n)) : I × CoordSphere n :=
  (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)

private theorem smoothSphereIndex_homotopic {n r : ℕ} (hn : Odd n)
    {f g : RVec (n+1) → CMat r} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfu : ∀ z : CoordSphere n, IsUnit (f z)) (hgu : ∀ z : CoordSphere n, IsUnit (g z))
    (H : (smoothSphereMap f hf hfu).Homotopy (smoothSphereMap g hg hgu)) :
    clutchIntegral (f ∘ ballSphereParam) = clutchIntegral (g ∘ ballSphereParam) := by
  have hc : Continuous (cylinderFromSubset (n := n)) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let h (p : I × CoordSphere n) : CMat r := H p
  have hh : Continuous h := Units.continuous_val.comp H.continuous
  obtain ⟨ε, hε, hlarge⟩ := segmentInOpenOfUniformClose
    (U := {y : CMat r | IsUnit y}) Units.isOpen hh (fun p => (H p).isUnit)
  let L : C(↥(Icc (0 : ℝ) 1 ×ˢ coordSphereSet n), CMat r) := ⟨h ∘ cylinderFromSubset, hh.comp hc⟩
  obtain ⟨G, hG, hclose⟩ := smoothApproxCompact
    (isCompact_Icc.prod (coordSphereSet_compact n)) L hε
  have hclose' (p : I × CoordSphere n) : dist (G (p.1, p.2)) (h p) < ε :=
    hclose ⟨(p.1, p.2), p.1.property, p.2.property⟩
  have hseg (t : I) (z : CoordSphere n) :
      segment ℝ (G (t, z)) (h (t, z)) ⊆ {y | IsUnit y} :=
    hlarge (fun p => G (p.1, p.2)) h hclose' (fun _ => by simpa using hε) (t, z)
  have h0 (z : CoordSphere n) : h (0, z) = f z := by
    change ((H (0, z) : (CMat r)ˣ) : CMat r) = _
    rw [H.apply_zero]
    exact unitsMap_val .. 
  have h1 (z : CoordSphere n) : h (1, z) = g z := by
    change ((H (1, z) : (CMat r)ˣ) : CMat r) = _
    rw [H.apply_one]
    exact unitsMap_val ..
  have hG0 : ContDiff ℝ ∞ (fun z : RVec (n+1) => G (0, z)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  have hG1 : ContDiff ℝ ∞ (fun z : RVec (n+1) => G (1, z)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  have h0' (z : CoordSphere n) : segment ℝ (G (0, z)) (f z) ⊆ {y | IsUnit y} := by
    have h := hseg 0 z
    rw [h0] at h
    exact h
  have h1' (z : CoordSphere n) : segment ℝ (G (1, z)) (g z) ⊆ {y | IsUnit y} := by
    have h := hseg 1 z
    rw [h1] at h
    exact h
  have hGu (t : I) (z : CoordSphere n) : IsUnit (G (t, z)) :=
    hseg t z (left_mem_segment ℝ _ _)
  exact (linearCylinderIndex hn hG0 hf h0').trans
    ((smoothCylinderIndex hn G hG hGu).symm.trans (linearCylinderIndex hn hG1 hg h1').symm)

private theorem clutchMap_smoothRepresentative {n r : ℕ} (g : ClutchMap n r) :
    ∃ f : RVec (n+1) → CMat r, ∃ hf : ContDiff ℝ ∞ f, ∃ hu : ∀ z : CoordSphere n, IsUnit (f z),
      g.Homotopic (smoothSphereMap f hf hu) := by
  let g₀ : C(CoordSphere n, CMat r) := ⟨fun z => g z, Units.continuous_val.comp g.continuous⟩
  obtain ⟨ε, hε, hseg⟩ := segmentInOpenOfUniformClose Units.isOpen g₀.continuous
    (fun z => (g z).isUnit)
  obtain ⟨f, hf, hclose⟩ := smoothApproxCompact (coordSphereSet_compact n) g₀ hε
  have hU := hseg g₀ (fun z => f z) (fun _ => by simpa using hε) hclose
  have hfu (z : CoordSphere n) : IsUnit (f z) := hU z (right_mem_segment ℝ _ _)
  let q (z : I × CoordSphere n) := linearCylinder g₀ (fun x => f x) (z.1, z.2)
  have hq : Continuous q := by
    dsimp [q, linearCylinder]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (g₀.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (hf.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  let U := unitsMap q hq (fun z => hU z.2 (linearCylinder_mem g₀ (fun x => f x) z.2 z.1))
  exact ⟨f, hf, hfu, ⟨{
    toContinuousMap := U
    map_zero_left := fun z => Units.ext (by simp [U, q, linearCylinder, g₀])
    map_one_left := fun z => Units.ext (by
      change (↑(U (1,z)) : CMat r) = ↑(smoothSphereMap f hf hfu z)
      rw [show (↑(U (1,z)) : CMat r) = q (1,z) from unitsMap_val _ _ _ _, smoothSphereMap_val]
      simp [q, linearCylinder])
  }⟩⟩

private def sphereIndex {n r : ℕ} (g : ClutchMap n r) : ℂ :=
  clutchIntegral ((clutchMap_smoothRepresentative g).choose ∘ ballSphereParam)

private theorem sphereIndex_of_rep {n r : ℕ} (hn : Odd n) (g : ClutchMap n r)
    (f : RVec (n+1) → CMat r) (hf : ContDiff ℝ ∞ f)
    (hfu : ∀ z : CoordSphere n, IsUnit (f z))
    (h : g.Homotopic (smoothSphereMap f hf hfu)) :
    sphereIndex g = clutchIntegral (f ∘ ballSphereParam) := by
  let e := (clutchMap_smoothRepresentative g)
  obtain ⟨H₀⟩ := e.choose_spec.choose_spec.choose_spec
  obtain ⟨H₁⟩ := h
  exact smoothSphereIndex_homotopic hn e.choose_spec.choose hf
    e.choose_spec.choose_spec.choose hfu (H₀.symm.trans H₁)

private theorem sphereIndex_homotopic {n r : ℕ} (hn : Odd n) {g g' : ClutchMap n r}
    (h : g.Homotopic g') : sphereIndex g = sphereIndex g' := by
  let e := (clutchMap_smoothRepresentative g')
  exact sphereIndex_of_rep hn g e.choose e.choose_spec.choose e.choose_spec.choose_spec.choose
    (h.trans e.choose_spec.choose_spec.choose_spec)

private theorem sphereIndex_zero_dimension {n r : ℕ} (h : 2 * r * r < n) (g : ClutchMap n r) :
    sphereIndex g = 0 :=
  clutchIntegral_zero_dimension h _


open Matrix

private def blockRingHom (r s : ℕ) : CMat r × CMat s →+* CMat (r+s) :=
  (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv).toRingHom.comp <|
  { toFun := fun p => Matrix.fromBlocks p.1 0 0 p.2
    map_one' := Matrix.fromBlocks_one
    map_mul' := fun p q => by
      rw [Matrix.fromBlocks_multiply]
      simp
    map_zero' := by ext (i | i) (j | j) <;> rfl
    map_add' := by intro p q; ext (i | i) (j | j) <;> simp }

private def blockCLM (r s : ℕ) : CMat r × CMat s →L[ℝ] CMat (r+s) :=
  LinearMap.toContinuousLinearMap
    { (blockRingHom r s).toAddMonoidHom with
      map_smul' := by
        intro c p
        change Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
          (Matrix.fromBlocks (c • p.1) 0 0 (c • p.2)) =
          c • Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks p.1 0 0 p.2)
        ext i j
        simp only [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
        cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp }

private theorem block_trace {r s : ℕ} (p : CMat r × CMat s) :
    (blockRingHom r s p).trace = p.1.trace + p.2.trace := by
  change (Matrix.reindex _ _ (Matrix.fromBlocks p.1 0 0 p.2)).trace = _
  unfold Matrix.trace Matrix.diag
  rw [← Fintype.sum_equiv finSumFinEquiv (fun i => Matrix.fromBlocks p.1 0 0 p.2 i i) _ (by simp)]
  simp [Fintype.sum_sum_type]

private theorem block_alt {n r s : ℕ} (f : Fin n → CMat r × CMat s) :
    alternatingMatrixTrace n (r+s) (fun i => blockRingHom r s (f i)) =
      alternatingMatrixTrace n r (fun i => (f i).1) + alternatingMatrixTrace n s (fun i => (f i).2) := by
  rw [alternatingMatrixTrace_apply, alternatingMatrixTrace_apply, alternatingMatrixTrace_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun perm _ => ?_
  change Equiv.Perm.sign perm • (List.ofFn (blockRingHom r s ∘ (f ∘ perm))).prod.trace = _
  rw [← List.map_ofFn, ← map_list_prod, block_trace, smul_add]
  congr 2
  · apply congrArg Matrix.trace
    change _ = (List.ofFn (Prod.fst ∘ (f ∘ perm))).prod
    exact (map_list_prod (MonoidHom.fst (CMat r) (CMat s)) _).trans
      (congrArg List.prod (List.ofFn_comp' (f ∘ perm) Prod.fst).symm)
  · apply congrArg Matrix.trace
    change _ = (List.ofFn (Prod.snd ∘ (f ∘ perm))).prod
    exact (map_list_prod (MonoidHom.snd (CMat r) (CMat s)) _).trans
      (congrArg List.prod (List.ofFn_comp' (f ∘ perm) Prod.snd).symm)

private theorem clutchIntegrand_continuous {n r : ℕ} {f : RVec n → CMat r}
    (hf : ContDiff ℝ ∞ f) (hu : ∀ z, IsUnit (f z)) :
    Continuous (fun z => maurerTrace n r (f z) (fun i => fderiv ℝ f z (coordinateFrame n i))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (maurerTrace_eval_smooth (hf.contDiffAt.of_le (by decide)) (hu z) _
    (fun i => (hf.contDiffAt.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).fderiv_right_succ.clm_apply
      contDiffAt_const)).continuousAt

private theorem clutchIntegral_block {n r s : ℕ} {f : RVec n → CMat r} {g : RVec n → CMat s}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfu : ∀ z, IsUnit (f z))
    (hgu : ∀ z, IsUnit (g z)) :
    clutchIntegral (fun z => blockRingHom r s (f z, g z)) = clutchIntegral f + clutchIntegral g := by
  let L := blockCLM r s
  have hD (z : RVec n) := (L.hasFDerivAt.comp z (((hf.differentiable (by simp) z).hasFDerivAt).prodMk
    ((hg.differentiable (by simp) z).hasFDerivAt))).fderiv
  have hA (z : RVec n) :
      maurerTrace n (r+s) (blockRingHom r s (f z, g z))
        (fun i => fderiv ℝ (fun x => blockRingHom r s (f x, g x)) z (coordinateFrame n i)) =
      maurerTrace n r (f z) (fun i => fderiv ℝ f z (coordinateFrame n i)) +
      maurerTrace n s (g z) (fun i => fderiv ℝ g z (coordinateFrame n i)) := by
    obtain ⟨a, ha⟩ := hfu z
    obtain ⟨b, hb⟩ := hgu z
    let c : (CMat r × CMat s)ˣ := MulEquiv.prodUnits.symm (a, b)
    have hc : c.val = (f z, g z) := Prod.ext ha hb
    have hi : Ring.inverse (blockRingHom r s (f z, g z)) =
        blockRingHom r s (Ring.inverse (f z), Ring.inverse (g z)) := by
      rw [← hc, ← ha, ← hb, Ring.inverse_unit, Ring.inverse_unit]
      exact Ring.inverse_unit (Units.map (blockRingHom r s).toMonoidHom c)
    have hDz := hD z
    change fderiv ℝ (fun x => blockRingHom r s (f x, g x)) z = _ at hDz
    rw [hDz]
    change continuousAltTrace n (r+s) (fun i =>
      Ring.inverse (blockRingHom r s (f z, g z)) * blockRingHom r s
        (fderiv ℝ f z (coordinateFrame n i), fderiv ℝ g z (coordinateFrame n i))) =
      continuousAltTrace n r (fun i => Ring.inverse (f z) * fderiv ℝ f z (coordinateFrame n i)) +
      continuousAltTrace n s (fun i => Ring.inverse (g z) * fderiv ℝ g z (coordinateFrame n i))
    simp only [continuousAltTrace_apply, hi, ← map_mul]
    exact block_alt (fun i =>
      (Ring.inverse (f z) * fderiv ℝ f z (coordinateFrame n i),
        Ring.inverse (g z) * fderiv ℝ g z (coordinateFrame n i)))
  simp only [clutchIntegral, hA]
  exact integral_add ((clutchIntegrand_continuous hf hfu).continuousOn.integrableOn_Icc)
    ((clutchIntegrand_continuous hg hgu).continuousOn.integrableOn_Icc)

private def blockMap {Y : Type*} [TopologicalSpace Y] {r s : ℕ}
    (f : C(Y, (CMat r)ˣ)) (g : C(Y, (CMat s)ˣ)) : C(Y, (CMat (r+s))ˣ) :=
  unitsMap (fun z => blockRingHom r s (f z, g z))
    ((blockCLM r s).continuous.comp
      ((Units.continuous_val.comp f.continuous).prodMk (Units.continuous_val.comp g.continuous)))
    (fun z => (MulEquiv.prodUnits.symm (f z, g z)).isUnit.map (blockRingHom r s))

@[simp] private theorem blockMap_val {Y : Type*} [TopologicalSpace Y] {r s : ℕ}
    (f : C(Y, (CMat r)ˣ)) (g : C(Y, (CMat s)ˣ)) (z : Y) :
    ((blockMap f g z : (CMat (r+s))ˣ) : CMat (r+s)) = blockRingHom r s (f z, g z) :=
  unitsMap_val _ _ _ _

private theorem sphereIndex_block {n r s : ℕ} (hn : Odd n) (g : ClutchMap n r) (h : ClutchMap n s) :
    sphereIndex (blockMap g h) = sphereIndex g + sphereIndex h := by
  obtain ⟨f, hf, hfu, ⟨H⟩⟩ := clutchMap_smoothRepresentative g
  obtain ⟨b, hb, hbu, ⟨J⟩⟩ := clutchMap_smoothRepresentative h
  let B (z : RVec (n+1)) := blockRingHom r s (f z, b z)
  have hB : ContDiff ℝ ∞ B := (blockCLM r s).contDiff.comp (hf.prodMk hb)
  have hBu (z : CoordSphere n) : IsUnit (B z) := (Prod.isUnit_iff.mpr ⟨hfu z, hbu z⟩).map (blockRingHom r s)
  have hcon : (blockMap g h).Homotopic (smoothSphereMap B hB hBu) := ⟨{
    toContinuousMap := blockMap H.toContinuousMap J.toContinuousMap
    map_zero_left := fun z => Units.ext (by
      change (↑(blockMap H.toContinuousMap J.toContinuousMap (0,z)) : CMat (r+s)) = ↑(blockMap g h z)
      rw [blockMap_val, blockMap_val]
      change blockRingHom r s (H (0,z), J (0,z)) = _
      rw [H.apply_zero, J.apply_zero])
    map_one_left := fun z => Units.ext (by
      change (↑(blockMap H.toContinuousMap J.toContinuousMap (1,z)) : CMat (r+s)) = ↑(smoothSphereMap B hB hBu z)
      rw [blockMap_val, smoothSphereMap_val]
      change blockRingHom r s (H (1,z), J (1,z)) = _
      rw [H.apply_one, J.apply_one, smoothSphereMap_val, smoothSphereMap_val])
  }⟩
  rw [sphereIndex_of_rep hn _ _ hB hBu hcon, sphereIndex_of_rep hn g _ hf hfu ⟨H⟩,
    sphereIndex_of_rep hn h _ hb hbu ⟨J⟩]
  exact clutchIntegral_block (hf.comp ballSphereParam_smooth) (hb.comp ballSphereParam_smooth)
    (fun z => hfu (chartToSphere z)) (fun z => hbu (chartToSphere z))
private theorem listProd_conj {r : ℕ} (H : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (l : List (Matrix (Fin r) (Fin r) ℂ)) :
    (l.map (fun M => (↑H : CMat r) * M * (↑H⁻¹ : CMat r))).prod =
      (↑H : CMat r) * l.prod * (↑H⁻¹ : CMat r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      calc
        _ = ((↑H * a) * ((↑H⁻¹ : Matrix (Fin r) (Fin r) ℂ) * ↑H)) * l.prod * ↑H⁻¹ := by
          simp only [mul_assoc]
        _ = _ := by simp [mul_assoc]

private theorem alternatingMatrixTrace_conj {d r : ℕ} (H : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (a : Fin d → Matrix (Fin r) (Fin r) ℂ) :
    alternatingMatrixTrace d r (fun i => (↑H : CMat r) * a i * (↑H⁻¹ : CMat r)) = alternatingMatrixTrace d r a := by
  simp only [alternatingMatrixTrace_apply]
  apply Finset.sum_congr rfl
  intro perm _
  congr 1
  change (List.ofFn fun i => (↑H : CMat r) * a (perm i) * (↑H⁻¹ : CMat r)).prod.trace = _
  have h := List.ofFn_comp' (a ∘ perm) (fun M => (↑H : CMat r) * M * (↑H⁻¹ : CMat r))
  exact (congrArg (fun L : List (CMat r) => L.prod.trace) h).trans (by
    rw [listProd_conj, Matrix.trace_mul_comm]
    simp [← mul_assoc])

private theorem clutchIntegral_mul_left {n r : ℕ} (a : (CMat r)ˣ)
    {g : RVec n → CMat r} (hg : Differentiable ℝ g) (hgu : ∀ z, IsUnit (g z)) :
    clutchIntegral (fun z => (a : CMat r) * g z) = clutchIntegral g := by
  unfold clutchIntegral
  congr 1
  funext z
  obtain ⟨b, hb⟩ := hgu z
  have hi : Ring.inverse ((a : CMat r) * g z) = (b⁻¹ : (CMat r)ˣ) * (a⁻¹ : (CMat r)ˣ) := by
    rw [← hb]
    exact Ring.inverse_unit (a * b)
  have hd := ((hg z).hasFDerivAt.const_mul (a : CMat r)).fderiv
  change fderiv ℝ (fun w => (a : CMat r) * g w) z = _ at hd
  rw [hd]
  change continuousAltTrace n r (fun i =>
    Ring.inverse ((a : CMat r) * g z) * ((a : CMat r) * fderiv ℝ g z (coordinateFrame n i))) = _
  change _ = continuousAltTrace n r (fun i => Ring.inverse (g z) * fderiv ℝ g z (coordinateFrame n i))
  rw [hi]
  simp [← hb, Ring.inverse_unit, ← mul_assoc, mul_assoc (↑b⁻¹ : CMat r)]

private theorem clutchIntegral_mul_right {n r : ℕ} (a : (CMat r)ˣ)
    {g : RVec n → CMat r} (hg : Differentiable ℝ g) (hgu : ∀ z, IsUnit (g z)) :
    clutchIntegral (fun z => g z * (a : CMat r)) = clutchIntegral g := by
  unfold clutchIntegral
  congr 1
  funext z
  obtain ⟨b, hb⟩ := hgu z
  have hi : Ring.inverse (g z * (a : CMat r)) = (a⁻¹ : (CMat r)ˣ) * (b⁻¹ : (CMat r)ˣ) := by
    rw [← hb]
    exact Ring.inverse_unit (b * a)
  have hd := ((hg z).hasFDerivAt.mul_const' (a : CMat r)).fderiv
  change fderiv ℝ (fun w => g w * (a : CMat r)) z = _ at hd
  rw [hd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply, smul_zero, zero_add]
  change continuousAltTrace n r (fun i =>
    Ring.inverse (g z * (a : CMat r)) * (fderiv ℝ g z (coordinateFrame n i) * (a : CMat r))) = _
  change _ = continuousAltTrace n r (fun i => Ring.inverse (g z) * fderiv ℝ g z (coordinateFrame n i))
  have hbi : Ring.inverse (g z) = (↑b⁻¹ : CMat r) := by
    rw [← hb]
    exact Ring.inverse_unit b
  simp only [continuousAltTrace_apply, hi, hbi]
  rw [← alternatingMatrixTrace_conj a⁻¹ (fun i => (↑(b⁻¹) : CMat r) *
    fderiv ℝ g z (coordinateFrame n i))]
  simp [mul_assoc]

private def frameAdjusted {Y : Type*} [TopologicalSpace Y] {r : ℕ}
    (a b g : C(Y, (CMat r)ˣ)) : C(Y, (CMat r)ˣ) :=
  ⟨fun z => a z * g z * b z, (a.continuous.mul g.continuous).mul b.continuous⟩

private theorem sphereIndex_adjust_constant {n r : ℕ} (hn : Odd n) (a b : (CMat r)ˣ)
    (g : ClutchMap n r) :
    sphereIndex (frameAdjusted (ContinuousMap.const _ a) (ContinuousMap.const _ b) g) =
      sphereIndex g := by
  obtain ⟨f, hf, hfu, ⟨H⟩⟩ := clutchMap_smoothRepresentative g
  let F (z : RVec (n+1)) := (a : CMat r) * f z * (b : CMat r)
  have hF : ContDiff ℝ ∞ F := (contDiff_const.mul hf).mul contDiff_const
  have hFu (z : CoordSphere n) : IsUnit (F z) := (a.isUnit.mul (hfu z)).mul b.isUnit
  have hH : (frameAdjusted (ContinuousMap.const _ a) (ContinuousMap.const _ b) g).Homotopic
      (smoothSphereMap F hF hFu) := ⟨{
    toContinuousMap := frameAdjusted (ContinuousMap.const _ a) (ContinuousMap.const _ b) H.toContinuousMap
    map_zero_left := fun z => by simp [frameAdjusted, H.apply_zero]
    map_one_left := fun z => Units.ext (by
      change (a : CMat r) * ↑(H (1,z)) * (b : CMat r) = ↑(smoothSphereMap F hF hFu z)
      rw [H.apply_one, smoothSphereMap_val, smoothSphereMap_val])
  }⟩
  have hfs := hf.comp (ballSphereParam_smooth (n := n))
  rw [sphereIndex_of_rep hn _ _ hF hFu hH, sphereIndex_of_rep hn g _ hf hfu ⟨H⟩]
  calc
    _ = clutchIntegral (fun z => (a : CMat r) * f (ballSphereParam z)) :=
      clutchIntegral_mul_right b ((contDiff_const.mul hfs).differentiable (by simp))
        (fun z => a.isUnit.mul (hfu (chartToSphere z)))
    _ = _ := clutchIntegral_mul_left a (hfs.differentiable (by simp))
      (fun z => hfu (chartToSphere z))

private theorem sphereIndex_constant {n r : ℕ} (hn : Odd n) (a : (CMat r)ˣ) :
    sphereIndex (ContinuousMap.const (CoordSphere n) a) = 0 := by
  let g : RVec (n+1) → CMat r := fun _ => a
  have hg : smoothSphereMap g contDiff_const (fun _ => a.isUnit) =
      ContinuousMap.const (CoordSphere n) a := by
    apply ContinuousMap.ext
    intro z
    apply Units.ext
    exact unitsMap_val ..
  rw [← hg, sphereIndex_of_rep hn _ _ contDiff_const (fun _ => a.isUnit) (.refl _)]
  exact clutchIntegral_constant (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)) _

open Bundle Set
open OMA.S_mo_182420
open scoped Topology InnerProductSpace

universe u v

noncomputable section

private abbrev fiberRank {X : Type u} (E : BundleFamily X) (x : X) : ℕ :=
  Module.finrank ℂ (E.Fiber x)

private theorem fiberFinite {X : Type u} [TopologicalSpace X] (E : ComplexBundle X)
    (x : X) : FiniteDimensional ℂ (E.val.Fiber x) := by
  obtain ⟨n, e, hx, he⟩ := E.property x
  obtain ⟨l, _⟩ := he x hx
  exact l.symm.finiteDimensional

private theorem continuousRank {X : Type u} [TopologicalSpace X] (E : ComplexBundle X) :
    Continuous (fiberRank E.val) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨n, e, hx, he⟩ := E.property x
  have hr (y : X) (hy : y ∈ e.baseSet) : fiberRank E.val y = n := by
    obtain ⟨l, _⟩ := he y hy
    simpa [Module.finrank_pi] using l.finrank_eq
  apply ContinuousAt.congr (continuousAt_const (y := fiberRank E.val x))
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact (hr x hx).trans (hr y hy).symm

private theorem rankIso {X : Type u} {E F : BundleFamily X}
    (h : E.Isomorphic F) (x : X) : fiberRank E x = fiberRank F x := by
  obtain ⟨l, _⟩ := h
  exact (l x).finrank_eq

private theorem rankSum {X : Type u} (E F : BundleFamily X) (x : X)
    [FiniteDimensional ℂ (E.Fiber x)] [FiniteDimensional ℂ (F.Fiber x)] :
    fiberRank (E.sum F) x = fiberRank E x + fiberRank F x := by
  exact Module.finrank_prod

private theorem virtualRankEq {X : Type u} [TopologicalSpace X] (P Q : BundlePair X)
    (x : X) (h : (Quot.mk SameVirtualBundle P : KGroup X) = Quot.mk SameVirtualBundle Q) :
    (fiberRank P.1.val x : ℤ) - fiberRank P.2.val x =
    (fiberRank Q.1.val x : ℤ) - fiberRank Q.2.val x := by
  refine congrArg (Quot.lift (fun W : BundlePair X =>
    (fiberRank W.1.val x : ℤ) - fiberRank W.2.val x) ?_) h
  intro A B hab
  obtain ⟨G, hG⟩ := hab
  letI := fiberFinite A.1 x
  letI := fiberFinite A.2 x
  letI := fiberFinite B.1 x
  letI := fiberFinite B.2 x
  letI := fiberFinite G x
  have hfin₁ : FiniteDimensional ℂ ((A.1.val.sum B.2.val).Fiber x) := by
    change FiniteDimensional ℂ (A.1.val.Fiber x × B.2.val.Fiber x)
    infer_instance
  have hfin₂ : FiniteDimensional ℂ ((B.1.val.sum A.2.val).Fiber x) := by
    change FiniteDimensional ℂ (B.1.val.Fiber x × A.2.val.Fiber x)
    infer_instance
  have hd := rankIso hG x
  simp only [rankSum] at hd
  omega

private def trivialBundle (X : Type u) [TopologicalSpace X] (n : ℕ) : ComplexBundle X := by
  let equiv : TotalSpace Unit (fun _ : X => Fin n → ℂ) ≃ X × (Fin n → ℂ) := {
    toFun z := (z.proj, z.snd)
    invFun z := ⟨z.1, z.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  letI : TopologicalSpace (TotalSpace Unit (fun _ : X => Fin n → ℂ)) :=
    TopologicalSpace.induced equiv inferInstance
  let E : BundleFamily X := {
    Fiber := fun _ => Fin n → ℂ
    fiberGroup := fun _ => inferInstance
    fiberModule := fun _ => inferInstance
    topology := inferInstance
  }
  let homeo : TotalSpace Unit (fun _ : X => Fin n → ℂ) ≃ₜ X × (Fin n → ℂ) :=
    equiv.toHomeomorphOfIsInducing ⟨rfl⟩
  let e : Trivialization (Fin n → ℂ)
      (TotalSpace.proj (F := Unit) (E := fun _ : X => Fin n → ℂ)) := {
    toOpenPartialHomeomorph := homeo.toOpenPartialHomeomorph
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := rfl
    target_eq := univ_prod_univ.symm
    proj_toFun _ _ := rfl
  }
  exact ⟨E, fun x => ⟨n, e, mem_univ x, fun _ _ => ⟨LinearEquiv.refl ℂ _, fun _ => rfl⟩⟩⟩

private def fiberwiseEquiv {X : Type u} {E F : BundleFamily X}
    (l : ∀ x, E.Fiber x ≃ₗ[ℂ] F.Fiber x) : TotalSpace Unit E.Fiber ≃ TotalSpace Unit F.Fiber where
  toFun z := ⟨z.proj, l z.proj z.snd⟩
  invFun z := ⟨z.proj, (l z.proj).symm z.snd⟩
  left_inv := by rintro ⟨x, w⟩; simp
  right_inv := by rintro ⟨x, w⟩; simp

private theorem isoRefl {X : Type u} (E : BundleFamily X) : E.Isomorphic E :=
  ⟨fun _ => LinearEquiv.refl ℂ _, (Homeomorph.refl _).isHomeomorph⟩

private theorem isoSum {X : Type u} {E F G H : BundleFamily X}
    (h : E.Isomorphic F) (k : G.Isomorphic H) : (E.sum G).Isomorphic (F.sum H) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := k
  let pr (A B : BundleFamily X) (z : TotalSpace Unit (A.sum B).Fiber) :
      TotalSpace Unit A.Fiber × TotalSpace Unit B.Fiber :=
    (⟨z.proj, z.snd.1⟩, ⟨z.proj, z.snd.2⟩)
  have hpr (A B : BundleFamily X) : Topology.IsInducing (pr A B) := ⟨rfl⟩
  let p := fiberwiseEquiv (E := E.sum G) (F := F.sum H) (fun x => (l x).prodCongr (m x))
  have hp : Topology.IsInducing p := (hpr F H).of_comp_iff.mp <| by
    change Topology.IsInducing ((Prod.map (fiberwiseEquiv l) (fiberwiseEquiv m)) ∘ pr E G)
    exact ((hl.prodMap hm).isInducing).comp (hpr E G)
  exact ⟨fun x => (l x).prodCongr (m x), (p.toHomeomorphOfIsInducing hp).isHomeomorph⟩

private theorem isoPoint {X : Type u} [TopologicalSpace X] [Subsingleton X]
    (x : X) (E F : ComplexBundle X) (hr : fiberRank E.val x = fiberRank F.val x) :
    E.val.Isomorphic F.val := by
  obtain ⟨n, e, hx, he⟩ := E.property x
  obtain ⟨m, f, hy, hf⟩ := F.property x
  have he' : ∀ y, y ∈ e.baseSet := fun y => Subsingleton.elim x y ▸ hx
  have hf' : ∀ y, y ∈ f.baseSet := fun y => Subsingleton.elim x y ▸ hy
  have hn : n = m := by
    obtain ⟨a, _⟩ := he x hx
    obtain ⟨b, _⟩ := hf x hy
    have ha : fiberRank E.val x = n := by simpa [Module.finrank_pi] using a.finrank_eq
    have hb : fiberRank F.val x = m := by simpa [Module.finrank_pi] using b.finrank_eq
    exact ha.symm.trans (hr.trans hb)
  subst m
  choose a ha using fun y => he y (he' y)
  choose b hb using fun y => hf y (hf' y)
  let global {A : BundleFamily X} (t : Trivialization (Fin n → ℂ)
      (TotalSpace.proj (F := Unit) (E := A.Fiber))) (ht : ∀ y, y ∈ t.baseSet) :=
    t.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
      (by rw [t.source_eq, eq_univ_of_forall ht, preimage_univ])
      (by rw [t.target_eq, eq_univ_of_forall ht, univ_prod_univ])
  let l (y : X) := (a y).trans (b y).symm
  refine ⟨l, ?_⟩
  let h := (global e he').trans (global f hf').symm
  convert h.isHomeomorph using 1
  funext z
  apply (global f hf').injective
  change f ⟨z.proj, l z.proj z.snd⟩ = (global f hf') (h z)
  rw [show (global f hf') (h z) = global e he' z from (global f hf').apply_symm_apply _]
  change f ⟨z.proj, l z.proj z.snd⟩ = e z
  rcases z with ⟨y, w⟩
  apply Prod.ext
  · rw [f.coe_fst' (hf' y), e.coe_fst' (he' y)]
  · rw [hb, ha]
    exact (b y).apply_symm_apply (a y w)

private theorem isoSumComm {X : Type u} (E F : BundleFamily X) :
    (E.sum F).Isomorphic (F.sum E) := by
  let pr (A B : BundleFamily X) (z : TotalSpace Unit (A.sum B).Fiber) :
      TotalSpace Unit A.Fiber × TotalSpace Unit B.Fiber :=
    (⟨z.proj, z.snd.1⟩, ⟨z.proj, z.snd.2⟩)
  have hpr (A B : BundleFamily X) : Topology.IsInducing (pr A B) := ⟨rfl⟩
  let p := fiberwiseEquiv (E := E.sum F) (F := F.sum E) (fun x => .prodComm ℂ _ _)
  have hp : Topology.IsInducing p := (hpr F E).of_comp_iff.mp <| by
    change Topology.IsInducing (Prod.swap ∘ pr E F)
    exact (Homeomorph.prodComm _ _).isInducing.comp (hpr E F)
  exact ⟨fun x => .prodComm ℂ _ _, (p.toHomeomorphOfIsInducing hp).isHomeomorph⟩

private theorem zeroPointClass {X : Type u} [TopologicalSpace X] [Subsingleton X]
    (x : X) (Q : BundlePair X) (hr : fiberRank Q.1.val x = fiberRank Q.2.val x)
    (T : ComplexBundle X) :
    (Quot.mk SameVirtualBundle Q : KGroup X) = Quot.mk SameVirtualBundle (T, T) := by
  have h := isoPoint x Q.1 Q.2 hr
  have hdiag : (Quot.mk SameVirtualBundle Q : KGroup X) =
      Quot.mk SameVirtualBundle (Q.2, Q.2) :=
    Quot.sound ⟨T, isoSum (isoSum h (isoRefl _)) (isoRefl _)⟩
  exact hdiag.trans (Quot.sound ⟨T, isoSum (isoSumComm Q.2.val T.val) (isoRefl _)⟩)

section
variable {X : Type u} [TopologicalSpace X]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private def imageFamily (P : X → (V →L[ℂ] V)) : BundleFamily X where
  Fiber x := LinearMap.range (P x).toLinearMap
  fiberGroup _ := inferInstance
  fiberModule _ := inferInstance
  topology := TopologicalSpace.induced
    (fun z : TotalSpace Unit (fun x => LinearMap.range (P x).toLinearMap) =>
      (z.proj, (z.snd : V))) inferInstance

private abbrev imageIncl (P : X → (V →L[ℂ] V)) :
    TotalSpace Unit (imageFamily P).Fiber → X × V := fun z => (z.proj, z.snd.val)

private theorem imageInducing (P : X → (V →L[ℂ] V)) :
    Topology.IsInducing (imageIncl P) := ⟨rfl⟩

private def intertwiner (p q : V →L[ℂ] V) : V →L[ℂ] V :=
  q * p + (1 - q) * (1 - p)

private theorem intertwiner_self (p : V →L[ℂ] V) (hp : p * p = p) :
    intertwiner p p = 1 := by
  simp only [intertwiner, sub_mul, mul_sub, one_mul, mul_one, hp, sub_self, sub_zero]
  abel

private theorem intertwiner_comm (p q : V →L[ℂ] V)
    (hp : p * p = p) (hq : q * q = q) :
    intertwiner p q * p = q * intertwiner p q := by
  have h₁ : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h₂ : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
  rw [intertwiner, add_mul, mul_add, mul_assoc _ (1 - p), ← mul_assoc q (1 - q),
    h₁, h₂, mul_zero, zero_mul, add_zero, add_zero, mul_assoc, hp, ← mul_assoc, hq]

private theorem imageIso {P Q : X → (V →L[ℂ] V)}
    (U : X → (V →L[ℂ] V)ˣ) (hU : Continuous (fun x => (U x : V →L[ℂ] V)))
    (hC : ∀ x, (U x).val * P x = Q x * (U x).val) :
    (imageFamily P).Isomorphic (imageFamily Q) := by
  let e (x : X) := (ContinuousLinearEquiv.ofUnit (U x)).toLinearEquiv
  have he (x : X) : (LinearMap.range (P x).toLinearMap).map (e x).toLinearMap =
      LinearMap.range (Q x).toLinearMap := by
    rw [← LinearMap.range_comp]
    have h : (e x).toLinearMap.comp (P x).toLinearMap =
        (Q x).toLinearMap.comp (e x).toLinearMap :=
      congrArg ContinuousLinearMap.toLinearMap (hC x)
    rw [h, LinearMap.range_comp, LinearMap.range_eq_top.mpr (e x).surjective, Submodule.map_top]
  let l (x : X) := (e x).ofSubmodules _ _ (he x)
  let h : TotalSpace Unit (imageFamily P).Fiber ≃ TotalSpace Unit (imageFamily Q).Fiber := {
    toFun z := ⟨z.proj, l z.proj z.snd⟩
    invFun z := ⟨z.proj, (l z.proj).symm z.snd⟩
    left_inv := by
      rintro ⟨x, w⟩
      change (⟨x, (l x).symm (l x w)⟩ : TotalSpace Unit (imageFamily P).Fiber) = ⟨x, w⟩
      exact congrArg (fun z : (imageFamily P).Fiber x => (⟨x, z⟩ : TotalSpace Unit (imageFamily P).Fiber))
        ((l x).symm_apply_apply w)
    right_inv := by
      rintro ⟨x, w⟩
      change (⟨x, l x ((l x).symm w)⟩ : TotalSpace Unit (imageFamily Q).Fiber) = ⟨x, w⟩
      exact congrArg (fun z : (imageFamily Q).Fiber x => (⟨x, z⟩ : TotalSpace Unit (imageFamily Q).Fiber))
        ((l x).apply_symm_apply w)
  }
  have hUi : Continuous (fun x => (↑((U x)⁻¹) : V →L[ℂ] V)) :=
    Units.continuous_val.comp (continuous_inv.comp
      (Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr hU))
  have hc : Continuous h := (imageInducing Q).continuous_iff.mpr <| by
    change Continuous (fun z => ((imageIncl P z).1, (U z.proj).val (imageIncl P z).2))
    exact (continuous_fst.comp (imageInducing P).continuous).prodMk
      ((hU.comp (continuous_fst.comp (imageInducing P).continuous)).clm_apply
        (continuous_snd.comp (imageInducing P).continuous))
  have hi : Continuous h.symm := (imageInducing P).continuous_iff.mpr <| by
    change Continuous (fun z => ((imageIncl Q z).1, (↑((U z.proj)⁻¹) : V →L[ℂ] V) (imageIncl Q z).2))
    exact (continuous_fst.comp (imageInducing Q).continuous).prodMk
      ((hUi.comp (continuous_fst.comp (imageInducing Q).continuous)).clm_apply
        (continuous_snd.comp (imageInducing Q).continuous))
  exact ⟨l, (Homeomorph.mk h hc hi).isHomeomorph⟩

private theorem imageIso_near [CompactSpace X] {T : Type v} [TopologicalSpace T]
    (P : T × X → (V →L[ℂ] V)) (hP : Continuous P) (hId : ∀ z, P z * P z = P z)
    (t : T) :
    ∀ᶠ s in 𝓝 t, (imageFamily (fun x => P (t, x))).Isomorphic
      (imageFamily (fun x => P (s, x))) := by
  let U (z : T × X) := intertwiner (P (t, z.2)) (P z)
  have hU : Continuous U := by
    have hp : Continuous (fun z : T × X => P (t, z.2)) :=
      hP.comp (continuous_const.prodMk continuous_snd)
    exact (hP.mul hp).add ((continuous_const.sub hP).mul (continuous_const.sub hp))
  let W : Set (T × X) := {z | IsUnit (U z)}
  have hW : IsOpen W := Units.isOpen.preimage hU
  have hsub : {t} ×ˢ (univ : Set X) ⊆ W := by
    rintro ⟨s, x⟩ ⟨hs, _⟩
    have hst : s = t := hs
    subst s
    show IsUnit (intertwiner (P (t, x)) (P (t, x)))
    rw [intertwiner_self _ (hId _)]
    exact isUnit_one
  obtain ⟨A, B, hoA, _, ht, hB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW hsub
  filter_upwards [hoA.mem_nhds (ht (mem_singleton t))] with s hs
  have hu (x : X) : IsUnit (U (s, x)) := hAB ⟨hs, hB (mem_univ x)⟩
  choose a ha using hu
  refine imageIso a ?_ ?_
  · simp_rw [ha]
    exact hU.comp (continuous_const.prodMk continuous_id)
  · intro x
    rw [show (a x).val = U (s, x) from ha x]
    exact intertwiner_comm _ _ (hId _) (hId _)

private theorem bundleIsoSymm {E F : BundleFamily X} (h : E.Isomorphic F) :
    F.Isomorphic E := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.mp hl
  refine ⟨fun x => (l x).symm, ?_⟩
  have he' : (fun z : TotalSpace Unit F.Fiber => (⟨z.proj, (l z.proj).symm z.snd⟩ :
      TotalSpace Unit E.Fiber)) = ⇑e.symm := by
    funext z
    apply e.injective
    rw [e.apply_symm_apply]
    change (⇑e) _ = _
    rw [he]
    rcases z with ⟨x, w⟩
    change (⟨x, l x ((l x).symm w)⟩ : TotalSpace Unit F.Fiber) = ⟨x, w⟩
    rw [LinearEquiv.apply_symm_apply]
  rw [he']
  exact e.symm.isHomeomorph

private theorem bundleIsoTrans {E F G : BundleFamily X} (h : E.Isomorphic F)
    (k : F.Isomorphic G) : E.Isomorphic G := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := k
  exact ⟨fun x => (l x).trans (m x), hm.comp hl⟩

private theorem imageIso_of_preconnected [CompactSpace X]
    {T : Type v} [TopologicalSpace T] [PreconnectedSpace T]
    (P : T × X → (V →L[ℂ] V)) (hP : Continuous P) (hId : ∀ z, P z * P z = P z)
    (s t : T) : (imageFamily (fun x => P (s, x))).Isomorphic
      (imageFamily (fun x => P (t, x))) := by
  let G (t : T) := imageFamily (fun x => P (t, x))
  let f (t : T) : Prop := (G s).Isomorphic (G t)
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr fun t =>
    (imageIso_near P hP hId t).mono fun u hu => propext
      ⟨fun h => bundleIsoTrans h (bundleIsoSymm hu), fun h => bundleIsoTrans h hu⟩
  have h := hloc.apply_eq_of_preconnectedSpace s t
  have hs : f s := ⟨fun _ => LinearEquiv.refl ℂ _, (Homeomorph.refl _).isHomeomorph⟩
  change f t
  exact h ▸ hs


private theorem bundleProjContinuous {X : Type u} [TopologicalSpace X] (E : ComplexBundle X) :
    Continuous (TotalSpace.proj (F := Unit) (E := E.val.Fiber)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨n, e, hx, he⟩ := E.property z.proj
  have hz : z ∈ e.source := e.mem_source.mpr hx
  apply (continuous_fst.continuousAt.comp (e.toOpenPartialHomeomorph.continuousAt hz)).congr
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  exact e.proj_toFun w hw

private theorem compactBundleProjection {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (E : ComplexBundle X) :
    ∃ (n : ℕ) (l : ∀ x : X, E.val.Fiber x →ₗ[ℂ] (Fin n → ℂ)),
      ∃ q : ∀ x : X, (Fin n → ℂ) →ₗ[ℂ] E.val.Fiber x,
        (∀ x, (q x).comp (l x) = LinearMap.id) ∧
        Topology.IsEmbedding (fun z : TotalSpace Unit E.val.Fiber => (z.proj, l z.proj z.snd)) ∧
        Continuous (fun xu : X × (Fin n → ℂ) => l xu.1 (q xu.1 xu.2)) := by
  classical
  choose rank chart atPoint coords using E.property
  let U (x : X) := (chart x).baseSet
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun x => (chart x).open_baseSet)
    (fun x _ => mem_iUnion.mpr ⟨x, atPoint x⟩)
  let selected := {x : X // x ∈ s}
  letI : Fintype selected := inferInstance
  have hU : (univ : Set X) ⊆ ⋃ i : selected, U i.val := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, his⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : selected => U i.val) (fun i => (chart i.val).open_baseSet) hU
  choose coord hcoord using coords
  let a (i : selected) (x : X) : E.val.Fiber x →ₗ[ℂ] (Fin (rank i.val) → ℂ) :=
    if h : x ∈ U i.val then (ρ i x : ℂ) • (coord i.val x h).toLinearMap else 0
  have Ha (i : selected) : Continuous (fun z : TotalSpace Unit E.val.Fiber => a i z.proj z.snd) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z.proj ∈ U i.val
    · have hzs : z ∈ (chart i.val).source := (chart i.val).mem_source.mpr hz
      have hp : ContinuousAt (fun w : TotalSpace Unit E.val.Fiber => (ρ i w.proj : ℂ)) z :=
        (Complex.continuous_ofReal.comp ((ρ i).continuous.comp (bundleProjContinuous E))).continuousAt
      have hq := continuous_snd.continuousAt.comp
        ((chart i.val).toOpenPartialHomeomorph.continuousAt hzs)
      apply (hp.smul hq).congr
      filter_upwards [(chart i.val).open_source.mem_nhds hzs] with w hw
      have hw' := (chart i.val).mem_source.mp hw
      rw [show a i w.proj = (ρ i w.proj : ℂ) • (coord i.val w.proj hw').toLinearMap by
        exact dif_pos hw']
      change (ρ i w.proj : ℂ) • ((chart i.val) w).2 =
        (ρ i w.proj : ℂ) • coord i.val w.proj hw' w.snd
      exact congrArg (fun b => (ρ i w.proj : ℂ) • b) (hcoord i.val w.proj hw' w.snd)
    · have hp : z.proj ∉ tsupport (ρ i) := fun h => hz (hρ i h)
      have ho : IsOpen (tsupport (ρ i))ᶜ := isClosed_closure.isOpen_compl
      have hzp : z ∈ TotalSpace.proj ⁻¹' (tsupport (ρ i))ᶜ := hp
      apply (continuousAt_const (y := (0 : Fin (rank i.val) → ℂ))).congr
      filter_upwards [(ho.preimage (bundleProjContinuous E)).mem_nhds hzp] with w hw
      have hw' : ρ i w.proj = 0 := notMem_tsupport_iff_eventuallyEq.mp hw |>.eq_of_nhds
      by_cases hws : w.proj ∈ U i.val <;> simp [a, hws, hw']
  let J := (i : selected) × Fin (rank i.val)
  let f (x : X) : E.val.Fiber x →ₗ[ℂ] (J → ℂ) :=
    LinearMap.pi (fun j => (LinearMap.proj j.2).comp (a j.1 x))
  have Hf : Continuous (fun z : TotalSpace Unit E.val.Fiber => f z.proj z.snd) :=
    continuous_pi fun j => (continuous_apply j.2).comp (Ha j.1)
  let s (i : selected) (x : X) : (J → ℂ) →ₗ[ℂ] E.val.Fiber x :=
    if h : x ∈ U i.val then (ρ i x : ℂ) •
      (coord i.val x h).symm.toLinearMap.comp (LinearMap.pi fun j => LinearMap.proj (⟨i, j⟩ : J))
    else 0
  have hsf (i : selected) (x : X) (v : E.val.Fiber x) :
      s i x (f x v) = ((ρ i x : ℂ) ^ 2) • v := by
    by_cases h : x ∈ U i.val
    · rw [show s i x = _ from dif_pos h]
      have hf : (fun j => f x v ⟨i, j⟩) = (ρ i x : ℂ) • coord i.val x h v := by
        funext j
        simp [f, a, h]
      change (ρ i x : ℂ) • (coord i.val x h).symm (fun j => f x v ⟨i, j⟩) = _
      rw [hf, map_smul, LinearEquiv.symm_apply_apply, smul_smul, pow_two]
    · have hzero : ρ i x = 0 := by
        by_contra h'
        exact h (hρ i (subset_tsupport _ h'))
      simp [s, h, hzero]
  let S (x : X) : ℂ := ∑ i : selected, (ρ i x : ℂ) ^ 2
  have hS (x : X) : S x ≠ 0 := by
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
    have hpos : 0 < ∑ j : selected, ρ j x ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_pos hi⟩
    change (∑ j : selected, (ρ j x : ℂ) ^ 2) ≠ 0
    exact_mod_cast (show (∑ j : selected, (ρ j x) ^ 2) ≠ (0 : ℝ) from hpos.ne')
  let q (x : X) : (J → ℂ) →ₗ[ℂ] E.val.Fiber x := (S x)⁻¹ • ∑ i : selected, s i x
  have hq (x : X) : (q x).comp (f x) = LinearMap.id := by
    ext v
    change (S x)⁻¹ • (∑ i : selected, s i x) (f x v) = v
    simp_rw [LinearMap.sum_apply, hsf]
    rw [← Finset.sum_smul, smul_smul, inv_mul_cancel₀ (hS x), one_smul]
  have hcomp (i : selected) : Continuous (fun z : X × (J → ℂ) => f z.1 (s i z.1 z.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let p (z : X × (J → ℂ)) : X × (Fin (rank i.val) → ℂ) :=
      (z.1, fun j => z.2 ⟨i, j⟩)
    have hp : Continuous p :=
      continuous_fst.prodMk (continuous_pi fun j => (continuous_apply _).comp continuous_snd)
    by_cases hz : z.1 ∈ U i.val
    · have hzt : p z ∈ (chart i.val).target := by
        rw [(chart i.val).target_eq]
        exact ⟨hz, mem_univ _⟩
      have hsmooth := (chart i.val).toOpenPartialHomeomorph.continuousAt_symm hzt
      have hprod : ContinuousAt (fun w : X × (J → ℂ) =>
          (ρ i w.1 : ℂ) • f ((chart i.val).toOpenPartialHomeomorph.symm (p w)).proj
            ((chart i.val).toOpenPartialHomeomorph.symm (p w)).snd) z :=
        ((Complex.continuous_ofReal.comp ((ρ i).continuous.comp continuous_fst)).continuousAt).smul
          (Hf.continuousAt.comp (hsmooth.comp hp.continuousAt))
      apply hprod.congr
      filter_upwards [((chart i.val).open_baseSet.preimage continuous_fst).mem_nhds hz] with w hw
      have hw' : p w ∈ (chart i.val).target := by
        rw [(chart i.val).target_eq]
        exact ⟨hw, mem_univ _⟩
      have hsrc := (chart i.val).map_target hw'
      have hc := hcoord i.val w.1 hw
      have heq : (chart i.val).toOpenPartialHomeomorph.symm (p w) =
          TotalSpace.mk' Unit w.1 ((coord i.val w.1 hw).symm (p w).2) := by
        let y := TotalSpace.mk' Unit w.1 ((coord i.val w.1 hw).symm (p w).2)
        have hy : y ∈ (chart i.val).source := (chart i.val).mem_source.mpr hw
        apply (chart i.val).injOn hsrc hy
        change (chart i.val) ((chart i.val).toOpenPartialHomeomorph.symm (p w)) = (chart i.val) y
        rw [(chart i.val).apply_symm_apply hw']
        apply Prod.ext
        · exact ((chart i.val).proj_toFun _ hy).symm
        · change (p w).2 = ((chart i.val) y).2
          rw [show y = TotalSpace.mk' Unit w.1 ((coord i.val w.1 hw).symm (p w).2) from rfl,
            hc, LinearEquiv.apply_symm_apply]
      rw [heq]
      change (ρ i w.1 : ℂ) • f w.1 ((coord i.val w.1 hw).symm (p w).2) = f w.1 (s i w.1 w.2)
      rw [← map_smul]
      congr 1
      rw [show s i w.1 = _ from dif_pos hw]
      rfl
    · have hzp : z.1 ∉ tsupport (ρ i) := fun h => hz (hρ i h)
      apply (continuousAt_const (y := (0 : J → ℂ))).congr
      have ho : IsOpen (tsupport (ρ i))ᶜ := isClosed_closure.isOpen_compl
      filter_upwards [(ho.preimage continuous_fst).mem_nhds hzp] with w hw
      have hw' : ρ i w.1 = 0 := notMem_tsupport_iff_eventuallyEq.mp hw |>.eq_of_nhds
      by_cases hws : w.1 ∈ U i.val <;> simp [s, hws, hw']
  have hproj : Continuous (fun z : X × (J → ℂ) => f z.1 (q z.1 z.2)) := by
    have hs : Continuous S := continuous_finset_sum _ fun i _ =>
      ((Complex.continuous_ofReal.comp (ρ i).continuous).pow 2)
    have hsum : Continuous (fun z : X × (J → ℂ) => ∑ i : selected, f z.1 (s i z.1 z.2)) :=
      continuous_finset_sum _ fun i _ => hcomp i
    convert ((hs.comp continuous_fst).inv₀ (fun z => hS z.1)).smul hsum using 1
    funext z
    simp [q, map_sum]
  let F (z : TotalSpace Unit E.val.Fiber) : X × (J → ℂ) := (z.proj, f z.proj z.snd)
  have hF : Continuous F := (bundleProjContinuous E).prodMk Hf
  have hinj : Function.Injective F := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    have hxy : x = y := congrArg Prod.fst h
    subst y
    have h' : f x v = f x w := congrArg Prod.snd h
    have hv : v = w := by
      have hv := congrArg (q x) h'
      simpa only [← LinearMap.comp_apply, hq x, LinearMap.id_apply] using hv
    rw [hv]
  let eF := Equiv.ofInjective F hinj
  have hinv : Continuous eF.symm := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ z.val.1)
    have hρi : (ρ i z.val.1 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hi)
    let p (w : Set.range F) : X × (Fin (rank i.val) → ℂ) :=
      (w.val.1, fun j => (ρ i w.val.1 : ℂ)⁻¹ * w.val.2 ⟨i, j⟩)
    have hc : Continuous (fun w : Set.range F => (ρ i w.val.1 : ℂ)) :=
      Complex.continuous_ofReal.comp ((ρ i).continuous.comp (continuous_fst.comp continuous_subtype_val))
    have hp : ContinuousAt p z :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.prodMk
        (continuousAt_pi.mpr fun j => (hc.continuousAt.inv₀ hρi).mul
          ((continuous_apply (⟨i, j⟩ : J)).comp (continuous_snd.comp continuous_subtype_val)).continuousAt)
    have hzt : p z ∈ (chart i.val).target := by
      rw [(chart i.val).target_eq]
      exact ⟨hρ i (subset_tsupport _ (ne_of_gt hi)), mem_univ _⟩
    apply (((chart i.val).toOpenPartialHomeomorph.continuousAt_symm hzt).comp hp).congr
    filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds hρi] with w hw
    have hwc : (ρ i w.val.1 : ℂ) ≠ 0 := hw
    have hwρ : ρ i w.val.1 ≠ 0 := by
      intro h
      apply hwc
      simp [h]
    obtain ⟨v, rfl⟩ := eF.surjective w
    have hv : v.proj ∈ U i.val := hρ i (subset_tsupport _ hwρ)
    have hvs := (chart i.val).mem_source.mpr hv
    have hEq : p (eF v) = (chart i.val) v := by
      apply Prod.ext
      · exact ((chart i.val).proj_toFun _ hvs).symm
      · funext j
        change (ρ i v.proj : ℂ)⁻¹ * (f v.proj v.snd) ⟨i, j⟩ = ((chart i.val) v).2 j
        rw [hcoord i.val v.proj hv]
        have hcoord' : (f v.proj v.snd) ⟨i, j⟩ =
            (ρ i v.proj : ℂ) * (coord i.val v.proj hv v.snd) j := by
          simp [f, a, hv]
        have hwc' : (ρ i v.proj : ℂ) ≠ 0 := hwc
        rw [hcoord', ← mul_assoc, inv_mul_cancel₀ hwc', one_mul]
    change (chart i.val).toOpenPartialHomeomorph.symm (p (eF v)) = eF.symm (eF v)
    rw [hEq, Equiv.symm_apply_apply]
    exact (chart i.val).toOpenPartialHomeomorph.left_inv hvs
  let hF' : TotalSpace Unit E.val.Fiber ≃ₜ Set.range F :=
    ⟨eF, hF.subtype_mk _, hinv⟩
  have hEmb : Topology.IsEmbedding F := Topology.IsEmbedding.subtypeVal.comp hF'.isEmbedding
  let e := Fintype.equivFin J
  let L := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  refine ⟨Fintype.card J, fun x => L.toLinearMap.comp (f x),
    fun x => (q x).comp L.symm.toLinearMap, ?_, ?_, ?_⟩
  · intro x
    ext v
    change q x (L.symm (L (f x v))) = v
    simpa using DFunLike.congr_fun (hq x) v
  · let H : (J → ℂ) ≃ₜ (Fin (Fintype.card J) → ℂ) :=
      ⟨L.toEquiv, continuous_pi (fun j => continuous_apply (e.symm j)),
        continuous_pi (fun j => continuous_apply (e j))⟩
    exact ((Homeomorph.refl X).prodCongr H).isEmbedding.comp hEmb
  · have hL : Continuous L := continuous_pi fun j => continuous_apply (e.symm j)
    have hL' : Continuous L.symm := continuous_pi fun j => continuous_apply (e j)
    exact hL.comp (hproj.comp (continuous_fst.prodMk (hL'.comp continuous_snd)))

private theorem compactBundleImage {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] (E : ComplexBundle Y) :
    ∃ (n : ℕ) (P : Y → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))),
      Continuous P ∧ (∀ x, P x * P x = P x) ∧ E.val.Isomorphic (imageFamily P) := by
  obtain ⟨n, l, q, hq, hl, hc⟩ := compactBundleProjection E
  classical
  let V := Fin n → ℂ
  let P (x : Y) : V →L[ℂ] V := LinearMap.toContinuousLinearMap ((l x).comp (q x))
  refine ⟨n, P, ?_, ?_, ?_⟩
  · let M (x : Y) : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (P x).toLinearMap
    have hM : Continuous M := continuous_matrix fun i j => by
      change Continuous (fun x => (l x (q x (Pi.single j 1))) i)
      exact (continuous_apply i).comp (hc.comp (continuous_id.prodMk continuous_const))
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (V →L[ℂ] V) :=
      LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.toMatrix').symm.toLinearMap
    have hL : Continuous L := L.continuous_of_finiteDimensional
    have hEq : (fun x => L (M x)) = P := by
      funext x
      change LinearMap.toContinuousLinearMap (LinearMap.toMatrix'.symm (LinearMap.toMatrix'
        (P x).toLinearMap)) = P x
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [← hEq]
    exact hL.comp hM
  · intro x
    apply ContinuousLinearMap.ext
    intro v
    change l x (q x (l x (q x v))) = l x (q x v)
    exact congrArg (l x) (DFunLike.congr_fun (hq x) (q x v))
  · let e (x : Y) : E.val.Fiber x ≃ₗ[ℂ] (imageFamily P).Fiber x :=
      LinearEquiv.ofLinear
        ((l x).codRestrict (LinearMap.range (P x).toLinearMap) fun w =>
          ⟨l x w, congrArg (l x) (DFunLike.congr_fun (hq x) w)⟩)
        ((q x).comp (LinearMap.range (P x).toLinearMap).subtype)
        (by
          ext w
          rcases w.property with ⟨v, hv⟩
          exact Subtype.ext (by
            change P x w.val = w.val
            rw [← hv]
            change l x (q x (l x (q x v))) = l x (q x v)
            exact congrArg (l x) (DFunLike.congr_fun (hq x) (q x v))))
        (by
          ext w
          exact DFunLike.congr_fun (hq x) w)
    let h : TotalSpace Unit E.val.Fiber ≃ TotalSpace Unit (imageFamily P).Fiber := {
      toFun z := ⟨z.proj, e z.proj z.snd⟩
      invFun z := ⟨z.proj, (e z.proj).symm z.snd⟩
      left_inv := by
        rintro ⟨x,w⟩
        exact congrArg (fun v : E.val.Fiber x => (⟨x,v⟩ : TotalSpace Unit E.val.Fiber))
          ((e x).symm_apply_apply w)
      right_inv := by
        rintro ⟨x,w⟩
        exact congrArg (fun v : (imageFamily P).Fiber x =>
          (⟨x,v⟩ : TotalSpace Unit (imageFamily P).Fiber)) ((e x).apply_symm_apply w)
    }
    have hh : Topology.IsInducing h := (imageInducing P).of_comp_iff.mp hl.isInducing
    exact ⟨e, (h.toHomeomorphOfIsInducing hh).isHomeomorph⟩
end

open Bundle Set unitInterval


private def coordDiskSet (n : ℕ) : Set (RVec (n+1)) := {z | coordNormSq z ≤ 1}
private abbrev CoordDisk (n : ℕ) := ↥(coordDiskSet n)

private instance coordDiskCompact (n : ℕ) : CompactSpace (CoordDisk n) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (α := RVec (n+1)) (a := fun _ => -1) (b := fun _ => 1)).of_isClosed_subset
  · exact isClosed_le coordNormSq_smooth.continuous continuous_const
  · intro x hx
    change coordNormSq x ≤ 1 at hx
    exact ⟨fun i => by nlinarith [coordNormSq_ge x i], fun i => by nlinarith [coordNormSq_ge x i]⟩

private def equatorDisk {n : ℕ} (z : CoordSphere n) : CoordDisk n := ⟨z.val, z.property.le⟩

private def diskShrink {n : ℕ} (p : I × CoordDisk n) : CoordDisk n := by
  refine ⟨(p.1 : ℝ) • p.2.val, ?_⟩
  have hv : 0 ≤ coordNormSq p.2.val := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht : (p.1 : ℝ)^2 ≤ 1 := by nlinarith [mul_nonneg p.1.property.1 (sub_nonneg.mpr p.1.property.2)]
  change coordNormSq ((p.1 : ℝ) • p.2.val) ≤ 1
  have h (t : ℝ) (x : RVec (n+1)) : coordNormSq (t • x) = t^2 * coordNormSq x := by
    simp [coordNormSq, Pi.smul_apply, mul_pow, Finset.mul_sum]
  rw [h]
  exact (mul_le_of_le_one_left hv ht).trans p.2.property

private theorem diskShrink_continuous (n : ℕ) : Continuous (diskShrink (n := n)) :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def diskZero (n : ℕ) : CoordDisk n := ⟨0, by simp [coordDiskSet, coordNormSq]⟩

private theorem diskShrink_zero {n : ℕ} (z : CoordDisk n) : diskShrink (0, z) = diskZero n := by
  apply Subtype.ext
  change (0 : ℝ) • z.val = 0
  exact zero_smul _ _

private theorem diskShrink_one {n : ℕ} (z : CoordDisk n) : diskShrink (1, z) = z := by
  apply Subtype.ext
  change (1 : ℝ) • z.val = z.val
  exact one_smul _ _

private abbrev SphereBase (n : ℕ) : Type u := ULift.{u} (CoordSphere (n+1))

private def hemiCoord {n : ℕ} (b : Bool) (z : CoordDisk n) : ℝ :=
  (if b then 1 else -1) * Real.sqrt (1 - coordNormSq z.val)

private def hemisphere {n : ℕ} (b : Bool) (z : CoordDisk n) : SphereBase.{u} n :=
  ⟨⟨Fin.cons (hemiCoord b z) z.val, by
    change coordNormSq (Fin.cons (hemiCoord b z) z.val) = 1
    unfold coordNormSq
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hemiCoord, mul_pow]
    have h : Real.sqrt (1 - coordNormSq z.val)^2 = 1 - coordNormSq z.val :=
      Real.sq_sqrt (sub_nonneg.mpr z.property)
    unfold coordNormSq at h
    cases b <;> simp [coordNormSq, h]⟩⟩

private theorem hemisphere_continuous {n : ℕ} (b : Bool) : Continuous (hemisphere.{u} (n := n) b) := by
  apply Homeomorph.ulift.symm.continuous.comp
  refine (continuous_pi fun i => Fin.cases ?_ (fun j => ?_) i).subtype_mk _
  · exact continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (coordNormSq_smooth.continuous.comp continuous_subtype_val)))
  · exact (continuous_apply j).comp continuous_subtype_val

private theorem hemisphere_equator {n : ℕ} (b : Bool) (z : CoordSphere n) :
    hemisphere.{u} b (equatorDisk z) = hemisphere.{u} true (equatorDisk z) := by
  apply ULift.ext
  apply Subtype.ext
  have h : coordNormSq z.val = 1 := z.property
  cases b <;> simp [hemisphere, hemiCoord, equatorDisk, h]

private def pbIncl {X : Type u} {Y : Type v} [TopologicalSpace X]
    (E : BundleFamily Y) (f : X → Y) :
    TotalSpace Unit (E.pullback f).Fiber → X × TotalSpace Unit E.Fiber :=
  fun z => (z.proj, ⟨f z.proj, z.snd⟩)

private theorem pbInducing {X : Type u} {Y : Type v} [TopologicalSpace X]
    (E : BundleFamily Y) (f : X → Y) : Topology.IsInducing (pbIncl E f) :=
  inducing_pullbackTotalSpaceEmbedding Unit E.Fiber f

private theorem bundleIsoPullback {X : Type u} {Y : Type v} [TopologicalSpace X]
    {E F : BundleFamily Y} (h : E.Isomorphic F) (f : X → Y) :
    (E.pullback f).Isomorphic (F.pullback f) := by
  obtain ⟨l, hl⟩ := h
  let e := fiberwiseEquiv (E := E.pullback f) (F := F.pullback f) fun x => l (f x)
  have hI : Topology.IsInducing e := (pbInducing F f).of_comp_iff.mp <| by
    change Topology.IsInducing ((Prod.map id
      (fiberwiseEquiv (E := E) (F := F) l)) ∘ pbIncl E f)
    exact ((Homeomorph.refl X).isHomeomorph.prodMap hl).isInducing.comp (pbInducing E f)
  exact ⟨fun x => l (f x), (e.toHomeomorphOfIsInducing hI).isHomeomorph⟩

private theorem pullbackImage {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (P : Y → (V →L[ℂ] V)) (f : C(X, Y)) :
    ((imageFamily P).pullback f).Isomorphic (imageFamily (P ∘ f)) := by
  let e := fiberwiseEquiv (E := (imageFamily P).pullback f) (F := imageFamily (P ∘ f))
    (fun _ => LinearEquiv.refl ℂ _)
  have hforward : Continuous e := (imageInducing (P ∘ f)).continuous_iff.mpr <| by
    let i := pbIncl (imageFamily P) f
    change Continuous (fun z => ((i z).1, (imageIncl P (i z).2).2))
    exact (continuous_fst.comp (pbInducing _ _).continuous).prodMk
      (continuous_snd.comp ((imageInducing P).continuous.comp
        (continuous_snd.comp (pbInducing _ _).continuous)))
  have hreverse : Continuous e.symm := (pbInducing _ _).continuous_iff.mpr <| by
    let i := imageIncl (P ∘ f)
    have hi := (imageInducing (P ∘ f)).continuous
    change Continuous (fun z => ((i z).1, (⟨f (i z).1, (e.symm z).snd⟩ : TotalSpace Unit (imageFamily P).Fiber)))
    apply Continuous.prodMk (continuous_fst.comp hi)
    apply (imageInducing P).continuous_iff.mpr
    change Continuous (fun z => (f (i z).1, (i z).2))
    exact (f.continuous.comp (continuous_fst.comp hi)).prodMk (continuous_snd.comp hi)
  exact ⟨fun _ => LinearEquiv.refl ℂ _, (Homeomorph.mk e hforward hreverse).isHomeomorph⟩

private def hemisphereMap {n : ℕ} (b : Bool) : C(CoordDisk n, SphereBase.{u} n) :=
  ⟨hemisphere b, hemisphere_continuous b⟩

private theorem pullbackDiskTrivial {n : ℕ} (E : ComplexBundle (SphereBase.{u} n))
    (b : Bool) (z₀ : CoordSphere n) :
    (E.val.pullback (hemisphere b)).Isomorphic
      (trivialBundle (CoordDisk n) (fiberRank E.val (hemisphere true (equatorDisk z₀)))).val := by
  let f : C(CoordDisk n, SphereBase n) := hemisphereMap b
  obtain ⟨s, P, hP, hId, hE⟩ := compactBundleImage E
  let Q (p : I × CoordDisk n) := P (f (diskShrink p))
  have hQ : Continuous Q := hP.comp (f.continuous.comp (diskShrink_continuous n))
  have h := imageIso_of_preconnected Q hQ (fun p => hId _) (1 : I) (0 : I)
  have h₁ : (fun x => Q (1, x)) = P ∘ f := funext fun x => congrArg (P ∘ f) (diskShrink_one x)
  have h₀ : (fun x => Q (0, x)) = fun _ => P (f (diskZero n)) :=
    funext fun x => congrArg (P ∘ f) (diskShrink_zero x)
  rw [h₁, h₀] at h
  have e := bundleIsoTrans (bundleIsoTrans (bundleIsoPullback hE f) (pullbackImage P f)) h
  let R := LinearMap.range (P (f (diskZero n))).toLinearMap
  let j := fiberRank E.val (hemisphere true (equatorDisk z₀))
  have heq : Module.finrank ℂ R = j := by
    have he := (rankIso e (equatorDisk z₀)).symm
    change Module.finrank ℂ R = fiberRank E.val (hemisphere b (equatorDisk z₀)) at he
    rwa [hemisphere_equator] at he
  let l : R ≃L[ℂ] (Fin j → ℂ) :=
    (LinearEquiv.ofFinrankEq R (Fin j → ℂ) (by simpa [Module.finrank_pi] using heq)).toContinuousLinearEquiv
  let F := imageFamily (fun _ : CoordDisk n => P (f (diskZero n)))
  have hT : F.Isomorphic (trivialBundle (CoordDisk n) j).val := by
    let e' := fiberwiseEquiv (E := F) (F := (trivialBundle (CoordDisk n) j).val)
      (fun _ => l.toLinearEquiv)
    have he : Topology.IsInducing (fun z : TotalSpace Unit F.Fiber => (z.proj, (z.snd : R))) := by
      apply ((Homeomorph.refl (CoordDisk n)).isInducing.prodMap Topology.IsInducing.subtypeVal).of_comp_iff.mp
      exact imageInducing _
    have hproj : Topology.IsInducing (fun z : TotalSpace Unit (trivialBundle (CoordDisk n) j).val.Fiber =>
        (z.proj, z.snd)) := ⟨rfl⟩
    have hi : Topology.IsInducing e' := hproj.of_comp_iff.mp
      (((Homeomorph.refl (CoordDisk n)).prodCongr l.toHomeomorph).isInducing.comp he)
    exact ⟨fun _ => l.toLinearEquiv, (e'.toHomeomorphOfIsInducing hi).isHomeomorph⟩
  exact bundleIsoTrans e hT

open Matrix

private abbrev CVec (r : ℕ) := Fin r → ℂ

private structure BundleFrame {X Y : Type*} [TopologicalSpace X]
    (E : BundleFamily Y) (f : X → Y) (r : ℕ) where
  lin : ∀ x, CVec r ≃ₗ[ℂ] E.Fiber (f x)
  forward : Continuous (fun p : X × CVec r => (⟨f p.1, lin p.1 p.2⟩ : TotalSpace Unit E.Fiber))
  backward : Continuous (fun z : TotalSpace Unit (E.pullback f).Fiber => (lin z.proj).symm z.snd)

private def BundleFrame.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {E : BundleFamily Z} {f : Y → Z} {r : ℕ} (a : BundleFrame E f r) (b : C(X, Y)) :
    BundleFrame E (f ∘ b) r where
  lin x := a.lin (b x)
  forward := a.forward.comp (b.continuous.prodMap continuous_id)
  backward := by
    let g (z : TotalSpace Unit (E.pullback (f ∘ b)).Fiber) : TotalSpace Unit (E.pullback f).Fiber :=
      ⟨b z.proj, z.snd⟩
    have hg : Continuous g := (pbInducing E f).continuous_iff.mpr
      ((b.continuous.comp (continuous_fst.comp (pbInducing E (f ∘ b)).continuous)).prodMk
        (continuous_snd.comp (pbInducing E (f ∘ b)).continuous))
    exact a.backward.comp hg

private def BundleFrame.ofIso {X Y : Type*} [TopologicalSpace X]
    {E : BundleFamily Y} {f : X → Y} {r : ℕ}
    (h : (E.pullback f).Isomorphic (trivialBundle X r).val) : BundleFrame E f r := by
  obtain ⟨m, hm⟩ := Classical.indefiniteDescription _ h
  let e := fiberwiseEquiv (E := E.pullback f) (F := (trivialBundle X r).val) m
  let H := e.toHomeomorphOfIsInducing hm.isInducing
  refine ⟨fun x => (m x).symm, ?_, ?_⟩
  · have hi : Continuous (fun p : X × CVec r =>
        (⟨p.1, p.2⟩ : TotalSpace Unit (trivialBundle X r).val.Fiber)) := by
      have hi : Topology.IsInducing (fun z : TotalSpace Unit (trivialBundle X r).val.Fiber =>
          (z.proj, z.snd)) := ⟨rfl⟩
      apply hi.continuous_iff.mpr
      exact continuous_id
    exact (continuous_snd.comp (pbInducing E f).continuous).comp (H.symm.continuous.comp hi)
  · have hc : Continuous (fun z : TotalSpace Unit (trivialBundle X r).val.Fiber => z.snd) :=
      continuous_snd.comp (show Topology.IsInducing (fun z : TotalSpace Unit (trivialBundle X r).val.Fiber =>
        (z.proj, z.snd)) from ⟨rfl⟩).continuous
    exact hc.comp hm.continuous

private def BundleFrame.map {X Y : Type*} [TopologicalSpace X]
    {E F : BundleFamily Y} {f : X → Y} {r : ℕ} (a : BundleFrame E f r)
    (h : E.Isomorphic F) : BundleFrame F f r := by
  let m := h.choose
  let hM := h.choose_spec
  let e := fiberwiseEquiv (E := E) (F := F) m
  let H := e.toHomeomorphOfIsInducing hM.isInducing
  refine ⟨fun x => (a.lin x).trans (m (f x)), H.continuous.comp a.forward, ?_⟩
  let g (z : TotalSpace Unit (F.pullback f).Fiber) : TotalSpace Unit (E.pullback f).Fiber :=
    ⟨z.proj, (m (f z.proj)).symm z.snd⟩
  have hg : Continuous g := (pbInducing E f).continuous_iff.mpr
    ((continuous_fst.comp (pbInducing F f).continuous).prodMk
      (H.symm.continuous.comp (continuous_snd.comp (pbInducing F f).continuous)))
  exact a.backward.comp hg

private def matrixLinUnit {r : ℕ} (e : CVec r ≃ₗ[ℂ] CVec r) : (CMat r)ˣ :=
  ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]⟩

private theorem matrixLinUnit_trans {r : ℕ} (a b : CVec r ≃ₗ[ℂ] CVec r) :
    matrixLinUnit (a.trans b) = matrixLinUnit b * matrixLinUnit a := by
  apply Units.ext
  exact LinearMap.toMatrix'_comp _ _

private def frameChange {X Y : Type*} [TopologicalSpace X]
    {E : BundleFamily Y} {f : X → Y} {r : ℕ} (a b : BundleFrame E f r) : C(X, (CMat r)ˣ) := by
  refine ⟨fun x => matrixLinUnit ((a.lin x).trans (b.lin x).symm), ?_⟩
  apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  have hc : Continuous (fun x : X => (⟨x, a.lin x (Pi.single j 1)⟩ :
      TotalSpace Unit (E.pullback f).Fiber)) :=
    (pbInducing E f).continuous_iff.mpr
      (continuous_id.prodMk (a.forward.comp (continuous_id.prodMk continuous_const)))
  change Continuous (fun x => (LinearMap.toMatrix' ((a.lin x).trans (b.lin x).symm).toLinearMap) i j)
  simp only [LinearMap.toMatrix'_apply]
  exact (continuous_apply i).comp (b.backward.comp hc)

private theorem frameChange_trans {X Y : Type*} [TopologicalSpace X]
    {E : BundleFamily Y} {f : X → Y} {r : ℕ} (a b c : BundleFrame E f r) (x : X) :
    frameChange a c x = frameChange b c x * frameChange a b x := by
  change matrixLinUnit ((a.lin x).trans (c.lin x).symm) =
    matrixLinUnit ((b.lin x).trans (c.lin x).symm) * matrixLinUnit ((a.lin x).trans (b.lin x).symm)
  rw [← matrixLinUnit_trans]
  congr 1
  ext w
  simp

private def equatorMap {n : ℕ} : C(CoordSphere n, CoordDisk n) :=
  ⟨equatorDisk, continuous_subtype_val.subtype_mk _⟩

private theorem hemiEq {n : ℕ} (b : Bool) :
    hemisphere.{u} b ∘ (equatorDisk (n := n)) = hemisphere.{u} true ∘ equatorDisk :=
  funext (hemisphere_equator b)

private def equatorialFrame {n r : ℕ} {E : BundleFamily (SphereBase.{u} n)}
    {b : Bool} (a : BundleFrame E (hemisphere b) r) :
    BundleFrame E (hemisphere true ∘ equatorDisk) r :=
  (hemiEq b) ▸ (show BundleFrame E (hemisphere b ∘ equatorDisk) r from a.comp equatorMap)

private theorem equatorialFrame_change {n r : ℕ} {E : BundleFamily (SphereBase.{u} n)}
    {b : Bool} (a c : BundleFrame E (hemisphere b) r) (z : CoordSphere n) :
    frameChange (equatorialFrame a) (equatorialFrame c) z = frameChange a c (equatorDisk z) := by
  have cast_change {f g : CoordSphere n → SphereBase.{u} n} (h : f = g)
      (v w : BundleFrame E f r) (x : CoordSphere n) :
      frameChange (h ▸ v) (h ▸ w) x = frameChange v w x := by subst g; rfl
  exact cast_change (hemiEq b) (a.comp equatorMap) (c.comp equatorMap) z

private structure HemisphereFrames {n : ℕ} (E : BundleFamily (SphereBase.{u} n)) (r : ℕ) where
  north : BundleFrame E (hemisphere true) r
  south : BundleFrame E (hemisphere false) r

private def HemisphereFrames.clutch {n r : ℕ} {E : BundleFamily (SphereBase.{u} n)}
    (F : HemisphereFrames E r) : ClutchMap n r :=
  frameChange (equatorialFrame F.north) (equatorialFrame F.south)

private def HemisphereFrames.ofBundle {n : ℕ} (E : ComplexBundle (SphereBase.{u} n))
    (z₀ : CoordSphere n) :
    HemisphereFrames E.val (fiberRank E.val (hemisphere true (equatorDisk z₀))) :=
  ⟨BundleFrame.ofIso (pullbackDiskTrivial E true z₀),
    BundleFrame.ofIso (pullbackDiskTrivial E false z₀)⟩

private theorem hemisphereFrames_independent {n r : ℕ} (hn : Odd n)
    {E : BundleFamily (SphereBase.{u} n)} (F G : HemisphereFrames E r) :
    sphereIndex F.clutch = sphereIndex G.clutch := by
  let a := frameChange F.south G.south
  let b := frameChange G.north F.north
  have heq : G.clutch = frameAdjusted (a.comp equatorMap) (b.comp equatorMap) F.clutch := by
    apply ContinuousMap.ext
    intro z
    change frameChange (equatorialFrame G.north) (equatorialFrame G.south) z =
      a (equatorDisk z) * F.clutch z * b (equatorDisk z)
    rw [frameChange_trans _ (equatorialFrame F.south),
      frameChange_trans (equatorialFrame G.north) (equatorialFrame F.north),
      ← equatorialFrame_change F.south G.south, ← equatorialFrame_change G.north F.north]
    simp only [HemisphereFrames.clutch, a, b, mul_assoc]
  let H (p : I × CoordSphere n) := diskShrink (p.1, equatorDisk p.2)
  have hH : Continuous H := (diskShrink_continuous n).comp (continuous_fst.prodMk
    (equatorMap.continuous.comp continuous_snd))
  let K : (frameAdjusted (ContinuousMap.const _ (a (diskZero n)))
      (ContinuousMap.const _ (b (diskZero n))) F.clutch).Homotopy G.clutch := {
    toContinuousMap := frameAdjusted ⟨a ∘ H, a.continuous.comp hH⟩ ⟨b ∘ H, b.continuous.comp hH⟩
      (F.clutch.comp ⟨Prod.snd, continuous_snd⟩)
    map_zero_left := fun z => by simp [frameAdjusted, H, diskShrink_zero]
    map_one_left := fun z => by
      rw [heq]
      change a (H (1,z)) * F.clutch z * b (H (1,z)) =
        a (equatorDisk z) * F.clutch z * b (equatorDisk z)
      rw [show H (1,z) = equatorDisk z from diskShrink_one _]
  }
  exact (sphereIndex_adjust_constant hn _ _ _).symm.trans (sphereIndex_homotopic hn ⟨K⟩)

private def clutchOperator {n : ℕ} (t : ℂ) (A B : CVec n →L[ℂ] CVec n) :
    (CVec n × CVec n) →L[ℂ] (CVec n × CVec n) :=
  let fst := ContinuousLinearMap.fst ℂ (CVec n) (CVec n)
  let snd := ContinuousLinearMap.snd ℂ (CVec n) (CVec n)
  (1 / 2 : ℂ) • (((1 + t) • fst + B ∘L snd).prod (A ∘L fst + (1 - t) • snd))

private theorem clutchOperator_apply {n : ℕ} (t : ℂ) (A B : CVec n →L[ℂ] CVec n)
    (u v : CVec n) :
    clutchOperator t A B (u, v) =
      ((1 / 2 : ℂ) • ((1 + t) • u + B v), (1 / 2 : ℂ) • (A u + (1 - t) • v)) := rfl

private theorem clutchOperator_continuous {n : ℕ} {X : Type*} [TopologicalSpace X]
    {t : X → ℂ} {A B : X → (CVec n →L[ℂ] CVec n)}
    (ht : Continuous t) (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => clutchOperator (t x) (A x) (B x)) := by
  let fst := ContinuousLinearMap.fst ℂ (CVec n) (CVec n)
  let snd := ContinuousLinearMap.snd ℂ (CVec n) (CVec n)
  let inl := ContinuousLinearMap.inl ℂ (CVec n) (CVec n)
  let inr := ContinuousLinearMap.inr ℂ (CVec n) (CVec n)
  have h (x : X) : clutchOperator (t x) (A x) (B x) =
      (1 / 2 : ℂ) • ((inl ∘L ((1 + t x) • fst + B x ∘L snd)) +
        inr ∘L (A x ∘L fst + (1 - t x) • snd)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    simp [clutchOperator_apply, fst, snd, inl, inr]
  simp_rw [h]
  fun_prop

private theorem clutchOperator_idem {n : ℕ} (t : ℂ) (A B : CVec n →L[ℂ] CVec n)
    (hAB : A * B = (1 - t ^ 2) • 1) (hBA : B * A = (1 - t ^ 2) • 1) :
    clutchOperator t A B * clutchOperator t A B = clutchOperator t A B := by
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  have hABv : A (B v) = (1 - t ^ 2) • v :=
    congrArg (fun L : CVec n →L[ℂ] CVec n => L v) hAB
  have hBAu : B (A u) = (1 - t ^ 2) • u :=
    congrArg (fun L : CVec n →L[ℂ] CVec n => L u) hBA
  change clutchOperator t A B (clutchOperator t A B (u, v)) = _
  simp only [clutchOperator_apply]
  apply Prod.ext <;> simp only [map_smul, map_add, hABv, hBAu] <;> module

private theorem clutchOperator_graph {n : ℕ} (t : ℂ) (A B : CVec n →L[ℂ] CVec n)
    (hBA : B * A = (1 - t ^ 2) • 1) (ht : 1 + t ≠ 0) (u v : CVec n) :
    clutchOperator t A B (u, v) = (u, v) ↔ v = (1 + t)⁻¹ • A u := by
  constructor
  · intro h
    have hy := congrArg Prod.snd ((clutchOperator_apply t A B u v).symm.trans h)
    change (1 / 2 : ℂ) • (A u + (1 - t) • v) = v at hy
    have hy' := congrArg (fun w : CVec n => (2 : ℂ) • w) hy
    have hsolve : (1 + t) • v = A u := by
      rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 from by norm_num, one_smul] at hy'
      calc
        _ = (2 : ℂ) • v - (1 - t) • v := by module
        _ = _ := (eq_sub_of_add_eq hy').symm
    calc
      v = (1 + t)⁻¹ • ((1 + t) • v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = _ := congrArg ((1 + t)⁻¹ • ·) hsolve
  · rintro rfl
    have hBAu : B (A u) = (1 - t ^ 2) • u :=
      congrArg (fun L : CVec n →L[ℂ] CVec n => L u) hBA
    have hinv : (1 + t)⁻¹ * (1 + t) = 1 := inv_mul_cancel₀ ht
    rw [clutchOperator_apply]
    apply Prod.ext
    · simp only [map_smul, hBAu]
      match_scalars
      linear_combination ((1 - t) / 2) * hinv
    · match_scalars
      linear_combination -(1 / 2 : ℂ) * hinv

private theorem clutchOperator_graph' {n : ℕ} (t : ℂ) (A B : CVec n →L[ℂ] CVec n)
    (hAB : A * B = (1 - t ^ 2) • 1) (ht : 1 - t ≠ 0) (u v : CVec n) :
    clutchOperator t A B (u, v) = (u, v) ↔ u = (1 - t)⁻¹ • B v := by
  have hht : 1 + -t ≠ 0 := by simpa only [sub_eq_add_neg] using ht
  have hhAB : A * B = (1 - (-t) ^ 2) • 1 := by simpa using hAB
  have h := clutchOperator_graph (-t) B A hhAB hht v u
  simp only [clutchOperator_apply, ← sub_eq_add_neg (1 : ℂ) t, sub_neg_eq_add, Prod.mk.injEq] at h ⊢
  rw [and_comm, add_comm (A u), add_comm ((1 + t) • u)]
  exact h


private def finSumLinear (r s : ℕ) : CVec (r+s) ≃ₗ[ℂ] CVec r × CVec s :=
  { ((Equiv.arrowCongr finSumFinEquiv.symm (.refl ℂ)).trans
      (Equiv.sumArrowEquivProdArrow (Fin r) (Fin s) ℂ)) with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def BundleFrame.sum {X Y : Type*} [TopologicalSpace X]
    {E F : BundleFamily Y} {f : X → Y} {r s : ℕ}
    (a : BundleFrame E f r) (b : BundleFrame F f s) : BundleFrame (E.sum F) f (r+s) := by
  let L := (finSumLinear r s).toContinuousLinearEquiv
  refine ⟨fun x => (finSumLinear r s).trans ((a.lin x).prodCongr (b.lin x)), ?_, ?_⟩
  · let pr (z : TotalSpace Unit (E.sum F).Fiber) :
        TotalSpace Unit E.Fiber × TotalSpace Unit F.Fiber :=
      (⟨z.proj, z.snd.1⟩, ⟨z.proj, z.snd.2⟩)
    have hp : Topology.IsInducing pr := ⟨rfl⟩
    exact hp.continuous_iff.mpr
      ((a.forward.comp (continuous_fst.prodMk ((continuous_fst.comp L.continuous).comp continuous_snd))).prodMk
        (b.forward.comp (continuous_fst.prodMk ((continuous_snd.comp L.continuous).comp continuous_snd))))
  · apply L.symm.continuous.comp
    have hp := (pbInducing (E.sum F) f).continuous
    have h₀ : Continuous (fun z : TotalSpace Unit (E.sum F).Fiber =>
        (⟨z.proj, z.snd.1⟩ : TotalSpace Unit E.Fiber)) :=
      continuous_fst.comp (show Topology.IsInducing (fun z : TotalSpace Unit (E.sum F).Fiber =>
        ((⟨z.proj, z.snd.1⟩ : TotalSpace Unit E.Fiber),
          (⟨z.proj, z.snd.2⟩ : TotalSpace Unit F.Fiber))) from ⟨rfl⟩).continuous
    have h₁ : Continuous (fun z : TotalSpace Unit (E.sum F).Fiber =>
        (⟨z.proj, z.snd.2⟩ : TotalSpace Unit F.Fiber)) :=
      continuous_snd.comp (show Topology.IsInducing (fun z : TotalSpace Unit (E.sum F).Fiber =>
        ((⟨z.proj, z.snd.1⟩ : TotalSpace Unit E.Fiber),
          (⟨z.proj, z.snd.2⟩ : TotalSpace Unit F.Fiber))) from ⟨rfl⟩).continuous
    let p₀ (z : TotalSpace Unit ((E.sum F).pullback f).Fiber) :
        TotalSpace Unit (E.pullback f).Fiber := ⟨z.proj, z.snd.1⟩
    let p₁ (z : TotalSpace Unit ((E.sum F).pullback f).Fiber) :
        TotalSpace Unit (F.pullback f).Fiber := ⟨z.proj, z.snd.2⟩
    have hc₀ : Continuous p₀ := (pbInducing E f).continuous_iff.mpr
      ((continuous_fst.comp hp).prodMk (h₀.comp (continuous_snd.comp hp)))
    have hc₁ : Continuous p₁ := (pbInducing F f).continuous_iff.mpr
      ((continuous_fst.comp hp).prodMk (h₁.comp (continuous_snd.comp hp)))
    exact (a.backward.comp hc₀).prodMk (b.backward.comp hc₁)

set_option maxHeartbeats 800000 in
private theorem matrixLinUnit_sum_val {r s : ℕ} (a : CVec r ≃ₗ[ℂ] CVec r)
    (b : CVec s ≃ₗ[ℂ] CVec s) :
    (matrixLinUnit ((finSumLinear r s).trans ((a.prodCongr b).trans (finSumLinear r s).symm)) :
      CMat (r+s)) = blockRingHom r s ((matrixLinUnit a : CMat r), (matrixLinUnit b : CMat s)) := by
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective j
  have h (v : Sum (Fin r) (Fin s)) :
      (fun w => (Pi.single (M := fun _ : Fin (r+s) => ℂ) (finSumFinEquiv v) 1) (finSumFinEquiv w)) = Pi.single v 1 := by
    funext w
    by_cases hw : w = v
    · subst w; simp
    · simp [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne (finSumFinEquiv.injective.ne hw)]
  change LinearMap.toMatrix' (((finSumLinear r s).trans
    ((a.prodCongr b).trans (finSumLinear r s).symm)).toLinearMap)
      (finSumFinEquiv i) (finSumFinEquiv j) = _
  rw [LinearMap.toMatrix'_apply]
  change (finSumLinear r s).symm ((a.prodCongr b)
    (finSumLinear r s (Pi.single (finSumFinEquiv j) 1))) (finSumFinEquiv i) =
    Matrix.fromBlocks (LinearMap.toMatrix' a.toLinearMap) 0 0 (LinearMap.toMatrix' b.toLinearMap)
      (finSumFinEquiv.symm (finSumFinEquiv i)) (finSumFinEquiv.symm (finSumFinEquiv j))
  simp only [Equiv.symm_apply_apply]
  have hsplit : (finSumLinear r s) (Pi.single (finSumFinEquiv j) (1 : ℂ)) =
      ((Pi.single j 1) ∘ Sum.inl, (Pi.single j 1) ∘ Sum.inr) := by
    exact congrArg (fun f => (f ∘ Sum.inl, f ∘ Sum.inr)) (h j)
  rw [hsplit]
  cases i <;> cases j <;>
    simp [finSumLinear, LinearMap.toMatrix'_apply, Equiv.arrowCongr,
      Equiv.sumArrowEquivProdArrow, Pi.single, Function.update, eq_comm]

private theorem frameChange_sum {X Y : Type*} [TopologicalSpace X]
    {E F : BundleFamily Y} {f : X → Y} {r s : ℕ}
    (a a' : BundleFrame E f r) (b b' : BundleFrame F f s) :
    frameChange (a.sum b) (a'.sum b') = blockMap (frameChange a a') (frameChange b b') := by
  apply ContinuousMap.ext
  intro x
  apply Units.ext
  rw [show ((blockMap (frameChange a a') (frameChange b b') x : (CMat (r+s))ˣ) : CMat (r+s)) =
    blockRingHom r s (frameChange a a' x, frameChange b b' x) from unitsMap_val ..]
  exact matrixLinUnit_sum_val ((a.lin x).trans (a'.lin x).symm) ((b.lin x).trans (b'.lin x).symm)

private theorem equatorialFrame_sum {n r s : ℕ} {E F : BundleFamily (SphereBase.{u} n)}
    {b : Bool} (a : BundleFrame E (hemisphere b) r) (c : BundleFrame F (hemisphere b) s) :
    equatorialFrame (a.sum c) = (equatorialFrame a).sum (equatorialFrame c) := by
  have cast_sum {f g : CoordSphere n → SphereBase.{u} n} (h : f = g)
      (v : BundleFrame E f r) (w : BundleFrame F f s) :
      (h ▸ v.sum w : BundleFrame (E.sum F) g (r+s)) = (h ▸ v : BundleFrame E g r).sum
        (h ▸ w : BundleFrame F g s) := by subst g; rfl
  exact cast_sum (hemiEq b) (a.comp equatorMap) (c.comp equatorMap)

private def HemisphereFrames.sum {n r s : ℕ} {E F : BundleFamily (SphereBase.{u} n)}
    (a : HemisphereFrames E r) (b : HemisphereFrames F s) : HemisphereFrames (E.sum F) (r+s) :=
  ⟨a.north.sum b.north, a.south.sum b.south⟩

private theorem hemisphereFrames_sum_index {n r s : ℕ} (hn : Odd n)
    {E F : BundleFamily (SphereBase.{u} n)} (a : HemisphereFrames E r) (b : HemisphereFrames F s) :
    sphereIndex (a.sum b).clutch = sphereIndex a.clutch + sphereIndex b.clutch := by
  change sphereIndex (frameChange (equatorialFrame (a.north.sum b.north))
    (equatorialFrame (a.south.sum b.south))) = _
  rw [equatorialFrame_sum, equatorialFrame_sum, frameChange_sum]
  exact sphereIndex_block hn _ _

private theorem hemisphereFrames_iso_index {n r : ℕ} (hn : Odd n)
    {E F : BundleFamily (SphereBase.{u} n)} (h : E.Isomorphic F)
    (a : HemisphereFrames E r) (b : HemisphereFrames F r) :
    sphereIndex a.clutch = sphereIndex b.clutch := by
  let T : HemisphereFrames F r := ⟨a.north.map h, a.south.map h⟩
  have hc : T.clutch = a.clutch := by
    apply ContinuousMap.ext
    intro z
    have comm {f g : CoordSphere n → SphereBase.{u} n} (e : f = g) (v : BundleFrame E f r) :
        (e ▸ v.map h : BundleFrame F g r) = (e ▸ v : BundleFrame E g r).map h := by subst g; rfl
    change frameChange (equatorialFrame (a.north.map h)) (equatorialFrame (a.south.map h)) z = _
    have hmap (b : Bool) (v : BundleFrame E (hemisphere b) r) :
        equatorialFrame (v.map h) = (equatorialFrame v).map h :=
      comm (hemiEq b) (v.comp equatorMap)
    rw [hmap, hmap]
    change matrixLinUnit ((((equatorialFrame a.north).lin z).trans (h.choose _)).trans
      (((equatorialFrame a.south).lin z).trans (h.choose _)).symm) = _
    congr 1
    apply LinearEquiv.ext
    intro w
    simp
  rw [← hc]
  exact hemisphereFrames_independent hn T b

private def bundleSphereIndex {n : ℕ} (z₀ : CoordSphere n) (E : ComplexBundle (SphereBase.{u} n)) : ℂ :=
  sphereIndex (HemisphereFrames.ofBundle E z₀).clutch

-- Additivity and invariance under isomorphism cancel the stabilizing bundle.
private def virtualSphereIndex {n : ℕ} (hn : Odd n) (z₀ : CoordSphere n) : KGroup (SphereBase.{u} n) → ℂ :=
  Quot.lift (fun Q => bundleSphereIndex z₀ Q.1 - bundleSphereIndex z₀ Q.2) (by
    intro A B hab
    obtain ⟨G, hG⟩ := hab
    let a₁ := HemisphereFrames.ofBundle A.1 z₀
    let a₂ := HemisphereFrames.ofBundle A.2 z₀
    let b₁ := HemisphereFrames.ofBundle B.1 z₀
    let b₂ := HemisphereFrames.ofBundle B.2 z₀
    let c := HemisphereFrames.ofBundle G z₀
    let x := hemisphere true (equatorDisk z₀)
    letI := fiberFinite A.1 x
    letI := fiberFinite A.2 x
    letI := fiberFinite B.1 x
    letI := fiberFinite B.2 x
    letI := fiberFinite G x
    have hfin₁ : FiniteDimensional ℂ ((A.1.val.sum B.2.val).Fiber x) := by
      change FiniteDimensional ℂ (A.1.val.Fiber x × B.2.val.Fiber x)
      infer_instance
    have hfin₂ : FiniteDimensional ℂ ((B.1.val.sum A.2.val).Fiber x) := by
      change FiniteDimensional ℂ (B.1.val.Fiber x × A.2.val.Fiber x)
      infer_instance
    have hr := rankIso hG x
    simp only [rankSum] at hr
    have he (F H : BundleFamily (SphereBase.{u} n)) {a b : ℕ} (hr : a = b)
        (h : F.Isomorphic H) (v : HemisphereFrames F a) (w : HemisphereFrames H b) :
        sphereIndex v.clutch = sphereIndex w.clutch := by
      subst b
      exact hemisphereFrames_iso_index hn h v w
    have hv := he _ _ hr hG ((a₁.sum b₂).sum c) ((b₁.sum a₂).sum c)
    simp only [hemisphereFrames_sum_index hn] at hv
    change sphereIndex a₁.clutch - sphereIndex a₂.clutch =
      sphereIndex b₁.clutch - sphereIndex b₂.clutch
    linear_combination hv)

open ContinuousLinearMap Bundle Matrix

private structure ProjectionChart {X : Type*} [TopologicalSpace X] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (P : X → V →L[ℂ] V) (r : ℕ) where
  carrier : Set X
  open_carrier : IsOpen carrier
  coord : V →L[ℂ] CVec r
  graph : X → CVec r →ₗ[ℂ] V
  continuous_graph : ContinuousOn (fun p : X × CVec r => graph p.1 p.2) (carrier ×ˢ univ)
  coord_graph : ∀ x w, coord (graph x w) = w
  fixed : ∀ x ∈ carrier, ∀ v, P x v = v ↔ graph x (coord v) = v

private def ProjectionChart.linear {X : Type*} [TopologicalSpace X] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {P : X → V →L[ℂ] V} {r : ℕ} (A : ProjectionChart P r)
    (hp : ∀ x, P x * P x = P x) (x : X) (hx : x ∈ A.carrier) :
    CVec r ≃ₗ[ℂ] (imageFamily P).Fiber x := by
  let l := (A.graph x).codRestrict (LinearMap.range (P x).toLinearMap) fun w =>
    ⟨A.graph x w, (A.fixed x hx _).mpr (by rw [A.coord_graph])⟩
  let q := A.coord.toLinearMap.comp (LinearMap.range (P x).toLinearMap).subtype
  refine LinearEquiv.ofLinear l q ?_ ?_
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    change A.graph x (A.coord v.val) = v.val
    exact (A.fixed x hx v.val).mp (by
      obtain ⟨w, hw⟩ := v.property
      rw [← hw]
      exact congrArg (fun L : V →L[ℂ] V => L w) (hp x))
  · apply LinearMap.ext
    exact A.coord_graph x

private def ProjectionChart.triv {X : Type*} [TopologicalSpace X] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {P : X → V →L[ℂ] V} {r : ℕ} (A : ProjectionChart P r)
    (hp : ∀ x, P x * P x = P x) :
    Trivialization (CVec r) (TotalSpace.proj (F := Unit) (E := (imageFamily P).Fiber)) := by
  classical
  let E := imageFamily P
  let G (v : X × CVec r) : TotalSpace Unit E.Fiber :=
    if h : v.1 ∈ A.carrier then ⟨v.1, A.linear hp v.1 h v.2⟩ else ⟨v.1, 0⟩
  let L (z : TotalSpace Unit E.Fiber) := (z.proj, A.coord z.snd.val)
  refine {
    toOpenPartialHomeomorph := {
      toFun := L
      invFun := G
      source := TotalSpace.proj ⁻¹' A.carrier
      target := A.carrier ×ˢ univ
      map_source' := fun z hz => ⟨hz, mem_univ _⟩
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := A.open_carrier.preimage (continuous_fst.comp (imageInducing P).continuous)
      open_target := A.open_carrier.prod isOpen_univ
      continuousOn_toFun := ((continuous_fst.comp (imageInducing P).continuous).prodMk
        (A.coord.continuous.comp (continuous_snd.comp (imageInducing P).continuous))).continuousOn
      continuousOn_invFun := ?_
    }
    baseSet := A.carrier
    open_baseSet := A.open_carrier
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl
  }
  · intro z hz
    simpa [G, dif_pos hz.1] using hz.1
  · rintro ⟨x, v⟩ hx
    change x ∈ A.carrier at hx
    change G (x, A.coord v.val) = ⟨x, v⟩
    dsimp only [G]
    rw [dif_pos hx]
    exact congrArg (fun w : E.Fiber x => (⟨x, w⟩ : TotalSpace Unit E.Fiber))
      ((A.linear hp x hx).apply_symm_apply v)
  · rintro ⟨x,v⟩ hx
    change L (G (x, v)) = (x,v)
    dsimp only [G]
    rw [dif_pos hx.1]
    exact Prod.ext rfl (A.coord_graph x v)
  · apply (imageInducing P).continuousOn_iff.mpr
    exact (continuous_fst.continuousOn.prodMk A.continuous_graph).congr fun z hz => by
      have hc : z.1 ∈ A.carrier := hz.1
      dsimp only [Function.comp_apply, G]
      rw [dif_pos hc]
      rfl

private def ProjectionChart.frame {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {P : Y → V →L[ℂ] V} {r : ℕ} (A : ProjectionChart P r)
    (hp : ∀ x, P x * P x = P x) (f : C(X,Y)) (hf : ∀ x, f x ∈ A.carrier) :
    BundleFrame (imageFamily P) f r where
  lin x := A.linear hp (f x) (hf x)
  forward := (imageInducing P).continuous_iff.mpr <|
    (f.continuous.comp continuous_fst).prodMk
      (A.continuous_graph.comp_continuous (f.continuous.prodMap continuous_id) (fun p => ⟨hf p.1, mem_univ _⟩))
  backward := A.coord.continuous.comp
    (continuous_snd.comp ((imageInducing P).continuous.comp (continuous_snd.comp (pbInducing _ _).continuous)))

private def matrixOp {r : ℕ} : CMat r ≃ₐ[ℂ] (CVec r →ₗ[ℂ] CVec r) :=
  Matrix.toLinAlgEquiv'

private def matrixCLM {r : ℕ} : CMat r →L[ℂ] (CVec r →L[ℂ] CVec r) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp matrixOp.toLinearMap).toContinuousLinearMap

private def witnessHeight {k : ℕ} (x : SphereBase.{u} (2*k+1)) : ℂ := x.down.val 0

private def witnessA {k : ℕ} (x : SphereBase.{u} (2*k+1)) : CMat (spinSize k) :=
  cliffordMap k (x.down.val ∘ Fin.succ)

private def witnessP (k : ℕ) (x : SphereBase.{u} (2*k+1)) :
    (CVec (spinSize k) × CVec (spinSize k)) →L[ℂ] (CVec (spinSize k) × CVec (spinSize k)) :=
  clutchOperator (witnessHeight x) (matrixCLM (witnessA x)) (matrixCLM (witnessA x)ᴴ)

private theorem witnessAB {k : ℕ} (x : SphereBase.{u} (2*k+1)) :
    let a := matrixCLM (witnessA x)
    let b := matrixCLM (witnessA x)ᴴ
    a * b = (1 - witnessHeight x ^ 2) • 1 ∧ b * a = (1 - witnessHeight x ^ 2) • 1 := by
  have h : coordNormSq (x.down.val ∘ Fin.succ) = 1 - (x.down.val 0)^2 := by
    have hh : coordNormSq x.down.val = 1 := x.down.property
    unfold coordNormSq at *
    rw [Fin.sum_univ_succ] at hh
    simp only [Function.comp_apply]
    linarith
  have hcast : (↑(coordNormSq (x.down.val ∘ Fin.succ)) : ℂ) = 1 - witnessHeight x ^ 2 := by
    simpa only [witnessHeight, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
      using congrArg Complex.ofReal h
  have hM : witnessA x * (witnessA x)ᴴ = (1 - witnessHeight x ^ 2) • (1 : CMat (spinSize k)) ∧
      (witnessA x)ᴴ * witnessA x = (1 - witnessHeight x ^ 2) • (1 : CMat (spinSize k)) := by
    constructor
    · rw [witnessA, cliffordMap_norm']
      change coordNormSq (x.down.val ∘ Fin.succ) • (1 : CMat (spinSize k)) = _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact congrArg (fun a : ℂ => a • (1 : CMat (spinSize k))) hcast
    · rw [witnessA, cliffordMap_norm]
      change coordNormSq (x.down.val ∘ Fin.succ) • (1 : CMat (spinSize k)) = _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact congrArg (fun a : ℂ => a • (1 : CMat (spinSize k))) hcast
  constructor
  · apply ContinuousLinearMap.coe_injective
    change matrixOp _ * matrixOp _ = _
    rw [← map_mul, hM.1, map_smul, map_one]
    rfl
  · apply ContinuousLinearMap.coe_injective
    change matrixOp _ * matrixOp _ = _
    rw [← map_mul, hM.2, map_smul, map_one]
    rfl

private theorem witnessP_idem (k : ℕ) (x : SphereBase.{u} (2*k+1)) :
    witnessP k x * witnessP k x = witnessP k x :=
  clutchOperator_idem _ _ _ (witnessAB x).1 (witnessAB x).2

private theorem witnessHeight_continuous (k : ℕ) : Continuous (witnessHeight.{u} (k := k)) :=
  Complex.continuous_ofReal.comp ((continuous_apply 0).comp
    (continuous_subtype_val.comp Homeomorph.ulift.continuous))

private theorem witnessA_continuous (k : ℕ) : Continuous (witnessA.{u} (k := k)) :=
  (cliffordMap k).continuous_of_finiteDimensional.comp (continuous_pi fun i =>
    (continuous_apply i.succ).comp (continuous_subtype_val.comp Homeomorph.ulift.continuous))

set_option maxHeartbeats 800000 in
private def witnessNorth (k : ℕ) : ProjectionChart (witnessP.{u} k) (spinSize k) where
  carrier := {x | 1 + witnessHeight x ≠ 0}
  open_carrier := isOpen_ne_fun (continuous_const.add (witnessHeight_continuous k)) continuous_const
  coord := ContinuousLinearMap.fst ℂ _ _
  graph x := LinearMap.id.prod ((1 + witnessHeight x)⁻¹ • (matrixCLM (witnessA x)).toLinearMap)
  continuous_graph := by
    let W := SphereBase.{u} (2*k+1) × CVec (spinSize k)
    let s : Set W := {x | 1 + witnessHeight x ≠ 0} ×ˢ univ
    let a : W → ℂ := fun p => 1 + witnessHeight p.1
    let L : W → CVec (spinSize k) →L[ℂ] CVec (spinSize k) :=
      fun p => matrixCLM (witnessA p.1)
    have ha : Continuous a :=
      continuous_const.add ((witnessHeight_continuous k).comp continuous_fst)
    have hL : Continuous L :=
      (matrixCLM.continuous.comp (witnessA_continuous k)).comp continuous_fst
    have hi : ContinuousOn (fun p => (a p)⁻¹) s :=
      ha.continuousOn.inv₀ fun _ hp => hp.1
    have hv : ContinuousOn (fun p : W => L p p.2) s :=
      (hL.clm_apply continuous_snd).continuousOn
    change ContinuousOn (fun p : W => (p.2, (a p)⁻¹ • L p p.2)) s
    exact continuous_snd.continuousOn.prodMk (hi.smul hv)
  coord_graph := fun _ _ => rfl
  fixed := by
    rintro x hx ⟨v,w⟩
    let t := witnessHeight x
    let A := matrixCLM (witnessA x)
    let B := matrixCLM (witnessA x)ᴴ
    change clutchOperator t A B (v,w) = (v,w) ↔ (v, (1+t)⁻¹ • A v) = (v,w)
    rw [clutchOperator_graph t A B (witnessAB x).2 hx, Prod.mk.injEq]
    simp only [eq_self, true_and]
    exact eq_comm

set_option maxHeartbeats 800000 in
private def witnessSouth (k : ℕ) : ProjectionChart (witnessP.{u} k) (spinSize k) where
  carrier := {x | 1 - witnessHeight x ≠ 0}
  open_carrier := isOpen_ne_fun (continuous_const.sub (witnessHeight_continuous k)) continuous_const
  coord := ContinuousLinearMap.snd ℂ _ _
  graph x := ((1 - witnessHeight x)⁻¹ • (matrixCLM (witnessA x)ᴴ).toLinearMap).prod LinearMap.id
  continuous_graph := by
    let W := SphereBase.{u} (2*k+1) × CVec (spinSize k)
    let s : Set W := {x | 1 - witnessHeight x ≠ 0} ×ˢ univ
    let a : W → ℂ := fun p => 1 - witnessHeight p.1
    let L : W → CVec (spinSize k) →L[ℂ] CVec (spinSize k) :=
      fun p => matrixCLM (witnessA p.1)ᴴ
    have ha : Continuous a :=
      continuous_const.sub ((witnessHeight_continuous k).comp continuous_fst)
    have hL : Continuous L :=
      (matrixCLM.continuous.comp (witnessA_continuous k).matrix_conjTranspose).comp continuous_fst
    have hi : ContinuousOn (fun p => (a p)⁻¹) s :=
      ha.continuousOn.inv₀ fun _ hp => hp.1
    have hv : ContinuousOn (fun p : W => L p p.2) s :=
      (hL.clm_apply continuous_snd).continuousOn
    change ContinuousOn (fun p : W => ((a p)⁻¹ • L p p.2, p.2)) s
    exact (hi.smul hv).prodMk continuous_snd.continuousOn
  coord_graph := fun _ _ => rfl
  fixed := by
    rintro x hx ⟨v,w⟩
    let t := witnessHeight x
    let A := matrixCLM (witnessA x)
    let B := matrixCLM (witnessA x)ᴴ
    change clutchOperator t A B (v,w) = (v,w) ↔ ((1-t)⁻¹ • B w, w) = (v,w)
    rw [clutchOperator_graph' t A B (witnessAB x).1 hx, Prod.mk.injEq]
    simp only [eq_self, and_true]
    exact eq_comm

private def witnessBundle (k : ℕ) : ComplexBundle (SphereBase.{u} (2*k+1)) :=
  ⟨imageFamily (witnessP k), fun x => by
    have h (A : ProjectionChart (witnessP k) (spinSize k)) (hx : x ∈ A.carrier) :
        ∃ (n : ℕ) (e : Trivialization (Fin n → ℂ)
          (TotalSpace.proj (F := Unit) (E := (imageFamily (witnessP k)).Fiber))),
          x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, ∃ l : (imageFamily (witnessP k)).Fiber y ≃ₗ[ℂ] (Fin n → ℂ),
            ∀ w, (e (TotalSpace.mk' Unit y w)).2 = l w :=
      ⟨spinSize k, A.triv (witnessP_idem k), hx,
        fun y hy => ⟨(A.linear (witnessP_idem k) y hy).symm, fun _ => rfl⟩⟩
    by_cases hx : 1 + witnessHeight x = 0
    · apply h (witnessSouth k)
      change 1 - witnessHeight x ≠ 0
      intro hy
      have hc : (2 : ℂ) = 0 := by linear_combination hx + hy
      norm_num at hc
    · exact h (witnessNorth k) hx⟩

private def witnessFrames (k : ℕ) :
    HemisphereFrames (witnessBundle.{u} k).val (spinSize k) := by
  refine ⟨(witnessNorth k).frame (witnessP_idem k) (hemisphereMap true) ?_,
    (witnessSouth k).frame (witnessP_idem k) (hemisphereMap false) ?_⟩
  · intro z
    change (1 : ℂ) + ↑(hemiCoord true z) ≠ 0
    exact_mod_cast (show (1 : ℝ) + hemiCoord true z ≠ 0 by
      simp only [hemiCoord, if_true, one_mul]
      positivity)
  · intro z
    change (1 : ℂ) - ↑(hemiCoord false z) ≠ 0
    exact_mod_cast (show (1 : ℝ) - hemiCoord false z ≠ 0 by
      change 1 - (-1 * Real.sqrt (1 - coordNormSq z.val)) ≠ 0
      rw [neg_one_mul, sub_neg_eq_add]
      positivity)

private theorem frameTransport_val {X Y : Type*} [TopologicalSpace X]
    {E : BundleFamily Y} {r : ℕ} {f g : X → Y} (h : f = g) (a : BundleFrame E f r)
    (x : X) (w : CVec r) :
    (⟨g x, (h ▸ a : BundleFrame E g r).lin x w⟩ : TotalSpace Unit E.Fiber) =
      ⟨f x, a.lin x w⟩ := by subst g; rfl

private theorem cliffordMap_isUnit (k : ℕ) (z : CoordSphere (2*k+1)) :
    IsUnit ((cliffordMap k).toContinuousLinearMap z.val) := by
  change IsUnit (cliffordMap k z.val)
  exact (adjoint_inverse _ (by
    rw [cliffordMap_norm]
    change coordNormSq z.val • _ = _
    rw [z.property, one_smul])).1

private def cliffordSphere (k : ℕ) : ClutchMap (2*k+1) (spinSize k) :=
  smoothSphereMap (cliffordMap k).toContinuousLinearMap
    (cliffordMap k).toContinuousLinearMap.contDiff (cliffordMap_isUnit k)

private theorem witnessFrames_clutch (k : ℕ) : (witnessFrames.{u} k).clutch = cliffordSphere k := by
  apply ContinuousMap.ext
  intro z
  apply Units.ext
  change LinearMap.toMatrix' _ = _
  have hcliff : ((cliffordSphere k z : (CMat (spinSize k))ˣ) : CMat (spinSize k)) =
      cliffordMap k z.val := by
    unfold cliffordSphere smoothSphereMap
    exact unitsMap_val _ _ _ _
  rw [hcliff]
  apply LinearMap.toMatrix'.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change (((equatorialFrame (witnessFrames k).north).lin z).trans
      ((equatorialFrame (witnessFrames k).south).lin z).symm).toLinearMap =
    matrixOp (cliffordMap k z.val)
  apply LinearMap.ext
  intro w
  let E := imageFamily (witnessP k)
  let x := hemisphere true (equatorDisk z)
  let a := (equatorialFrame (witnessFrames.{u} k).north).lin z
  let b := (equatorialFrame (witnessFrames.{u} k).south).lin z
  have hval (o : Bool) (F : BundleFrame E (hemisphere o) (spinSize k)) (v : CVec (spinSize k)) :
      (imageIncl (witnessP k) ⟨x, (equatorialFrame F).lin z v⟩).2 =
        (imageIncl (witnessP k) ⟨hemisphere o (equatorDisk z), F.lin (equatorDisk z) v⟩).2 :=
    congrArg (fun w => (imageIncl (witnessP k) w).2) (frameTransport_val (hemiEq o) (F.comp equatorMap) z v)
  have hh (o : Bool) : witnessHeight (hemisphere o (equatorDisk z) : SphereBase.{u} (2*k+1)) = 0 := by
    change ((hemiCoord o (equatorDisk z) : ℝ) : ℂ) = 0
    have hz : coordNormSq z.val = 1 := z.property
    cases o <;> simp [hemiCoord, equatorDisk, hz]
  have hA (o : Bool) : witnessA (hemisphere o (equatorDisk z) : SphereBase.{u} (2*k+1)) =
      cliffordMap k z.val := by
    rfl
  have ha (v : CVec (spinSize k)) : ((a v).val).2 = matrixOp (cliffordMap k z.val) v := by
    have h := congrArg Prod.snd (hval true (witnessFrames k).north v)
    change ((a v).val).2 = _ at h
    refine h.trans ?_
    change (1 + witnessHeight (hemisphere true (equatorDisk z)))⁻¹ •
      matrixCLM (witnessA (hemisphere true (equatorDisk z))) v = _
    simp [hh, hA, matrixCLM]
  have hb (v : CVec (spinSize k)) : ((b v).val).2 = v :=
    congrArg Prod.snd (hval false (witnessFrames k).south v)
  change b.symm (a w) = _
  have he := hb (b.symm (a w))
  rw [b.apply_symm_apply] at he
  exact he.symm.trans (ha w)

private def trivialFrame {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ} (f : C(X,Y)) : BundleFrame (trivialBundle Y r).val f r := by
  let E := (trivialBundle Y r).val
  let h : Topology.IsInducing (fun z : TotalSpace Unit E.Fiber => (z.proj, z.snd)) := ⟨rfl⟩
  refine ⟨fun _ => LinearEquiv.refl ℂ _, ?_, ?_⟩
  · exact h.continuous_iff.mpr ((f.continuous.comp continuous_fst).prodMk continuous_snd)
  · exact continuous_snd.comp (h.continuous.comp (continuous_snd.comp (pbInducing E f).continuous))

private theorem trivialFrames_index {n r : ℕ} (hn : Odd n) :
    sphereIndex ((⟨trivialFrame (hemisphereMap true), trivialFrame (hemisphereMap false)⟩ :
      HemisphereFrames (trivialBundle (SphereBase.{u} n) r).val r).clutch) = 0 := by
  let a : HemisphereFrames (trivialBundle (SphereBase.{u} n) r).val r :=
    ⟨trivialFrame (hemisphereMap true), trivialFrame (hemisphereMap false)⟩
  have h : a.clutch = ContinuousMap.const _ 1 := by
    apply ContinuousMap.ext
    intro z
    apply Units.ext
    change LinearMap.toMatrix' _ = 1
    rw [← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro w
    let a₁ := (equatorialFrame a.north).lin z
    let a₂ := (equatorialFrame a.south).lin z
    have h₁ : a₁ w = w := congrArg (fun v : TotalSpace Unit (trivialBundle _ r).val.Fiber => v.snd)
      (frameTransport_val (hemiEq true) (a.north.comp equatorMap) z w)
    have h₂ : a₂ w = w := congrArg (fun v : TotalSpace Unit (trivialBundle _ r).val.Fiber => v.snd)
      (frameTransport_val (hemiEq false) (a.south.comp equatorMap) z w)
    change a₂.symm (a₁ w) = w
    exact a₂.symm_apply_eq.mpr (h₁.trans h₂.symm)
  change sphereIndex a.clutch = 0
  rw [h, sphereIndex_constant hn]

private theorem bundleSphereIndex_of_frames {n r : ℕ} (hn : Odd n) (z₀ : CoordSphere n)
    (E : ComplexBundle (SphereBase.{u} n)) (F : HemisphereFrames E.val r) :
    bundleSphereIndex z₀ E = sphereIndex F.clutch := by
  have hr : r = fiberRank E.val (hemisphere true (equatorDisk z₀)) := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using (F.north.lin (equatorDisk z₀)).finrank_eq
  subst r
  exact hemisphereFrames_independent hn _ _

private theorem unboundedRankSphere (r : ℕ) :
    ∃ (X : Type u) (t : TopologicalSpace X) (_ : @T2Space X t) (_ : @ParacompactSpace X t),
      ∃ (x : X) (Q : @BundlePair X t),
        fiberRank Q.1.val x = fiberRank Q.2.val x ∧
        ∀ R : @BundlePair X t,
          (Quot.mk (@SameVirtualBundle X t) R : @KGroup X t) =
            Quot.mk (@SameVirtualBundle X t) Q → r < fiberRank R.1.val x := by
  let k := r*r+1
  let n := 2*k+1
  have hn : Odd n := ⟨k, rfl⟩
  let Y := SphereBase.{u} n
  let z₀ : CoordSphere n := chartToSphere 0
  let x : Y := hemisphere true (equatorDisk z₀)
  let Q : BundlePair Y := (witnessBundle k, trivialBundle Y (spinSize k))
  have hQ : fiberRank Q.1.val x = fiberRank Q.2.val x :=
    (witnessFrames k).north.lin (equatorDisk z₀) |>.finrank_eq.symm
  refine ⟨Y, inferInstance, inferInstance, inferInstance, x, Q, hQ, ?_⟩
  intro R hR
  by_contra! ha
  have hb : fiberRank R.2.val x ≤ r := by
    have hv := virtualRankEq R Q x hR
    omega
  have hdim (m : ℕ) (hm : m ≤ r) : 2*m*m < n := by
    have h := Nat.mul_le_mul hm hm
    dsimp [n,k]
    nlinarith
  have hleft : bundleSphereIndex z₀ R.1 = 0 :=
    sphereIndex_zero_dimension (hdim _ ha) _
  have hright : bundleSphereIndex z₀ R.2 = 0 :=
    sphereIndex_zero_dimension (hdim _ hb) _
  have hquant := congrArg (virtualSphereIndex hn z₀) hR
  change bundleSphereIndex z₀ R.1 - bundleSphereIndex z₀ R.2 =
    bundleSphereIndex z₀ Q.1 - bundleSphereIndex z₀ Q.2 at hquant
  have hw : bundleSphereIndex z₀ Q.1 ≠ 0 := by
    rw [bundleSphereIndex_of_frames hn z₀ _ (witnessFrames k), witnessFrames_clutch]
    intro h
    have he := sphereIndex_of_rep hn (cliffordSphere k)
      (cliffordMap k).toContinuousLinearMap (cliffordMap k).toContinuousLinearMap.contDiff
      (cliffordMap_isUnit k) (.refl _)
    exact cliffordIntegral_ne k (he.symm.trans h)
  have hz : bundleSphereIndex z₀ Q.2 = 0 := by
    rw [bundleSphereIndex_of_frames hn z₀ _
      (⟨trivialFrame (hemisphereMap true), trivialFrame (hemisphereMap false)⟩ :
        HemisphereFrames Q.2.val (spinSize k))]
    exact trivialFrames_index hn
  apply hw
  simpa [hleft, hright, hz] using hquant.symm

private theorem representClass {X : Type u} [TopologicalSpace X]
    (e : HomotopyClasses X Fredholm ≃ KGroup X) (k : KGroup X) :
    ∃ f : C(X, Fredholm), e (Quot.mk ContinuousMap.Homotopic f) = k := by
  obtain ⟨f, hf⟩ := Quot.exists_rep (e.symm k)
  exact ⟨f, by rw [hf, e.apply_symm_apply]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182420.main) := by
  rintro ⟨P, hP⟩
  let Z := PUnit
  let z : Z := PUnit.unit
  let T := trivialBundle Z 0
  let zero : KGroup Z := Quot.mk SameVirtualBundle (T, T)
  obtain ⟨ez, hez⟩ := hP Z
  obtain ⟨f₀, hf₀⟩ := representClass ez zero
  obtain ⟨X, t, hT2, hPC, x, Q, hQ, hMin⟩ :=
    unboundedRankSphere (fiberRank P.1.val (f₀ z))
  let k : KGroup X := Quot.mk SameVirtualBundle Q
  obtain ⟨e, he⟩ := hP X
  obtain ⟨f, hf⟩ := representClass e k
  obtain ⟨R, hR, h₁, h₂⟩ := (he f k).mp hf
  have hr : fiberRank R.1.val x = fiberRank R.2.val x := by
    have h := virtualRankEq R Q x hR
    omega
  let g : C(Z, Fredholm) := ContinuousMap.const Z (f x)
  let kg := ez (Quot.mk ContinuousMap.Homotopic g)
  obtain ⟨S, hS, hs₁, hs₂⟩ := (hez g kg).mp rfl
  have h₁' : fiberRank P.1.val (f x) = fiberRank R.1.val x := rankIso h₁ x
  have h₂' : fiberRank P.2.val (f x) = fiberRank R.2.val x := rankIso h₂ x
  have hs₁' : fiberRank P.1.val (f x) = fiberRank S.1.val z := rankIso hs₁ z
  have hs₂' : fiberRank P.2.val (f x) = fiberRank S.2.val z := rankIso hs₂ z
  have hs : fiberRank S.1.val z = fiberRank S.2.val z := by omega
  have hg : kg = zero := hS.symm.trans (zeroPointClass z S hs T)
  have hquot := ez.injective (hf₀.trans hg.symm)
  have hhom := ContinuousMap.Homotopic.equivalence.eqvGen_iff.mp (Quot.eqvGen_exact hquot)
  obtain ⟨H⟩ := hhom
  let p := H.evalAt z
  have hsame : fiberRank P.1.val (p 0) = fiberRank P.1.val (p 1) :=
    PreconnectedSpace.constant inferInstance ((continuousRank P.1).comp p.continuous)
  rw [p.source, p.target] at hsame
  exact (ne_of_lt (hMin R hR)) (hsame.trans h₁')

