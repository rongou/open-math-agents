import OMAStatements.S_mo_284560
import Mathlib.NumberTheory.NumberField.ClassNumber

open scoped NumberField nonZeroDivisors
open NumberField NumberField.InfinitePlace OMA.S_mo_284560

variable {K : Type*} [Field K] [NumberField K]
variable {d : ℕ}

private theorem minimum_spec (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧ idealNorm K I = classMinimum K C := by
  classical
  unfold classMinimum
  exact Nat.find_spec (p := fun n => ∃ I : (Ideal (𝓞 K))⁰,
    ClassGroup.mk0 I = C ∧ idealNorm K I = n) _

private theorem minimum_le {C : ClassGroup (𝓞 K)} (I : (Ideal (𝓞 K))⁰)
    (hI : ClassGroup.mk0 I = C) : classMinimum K C ≤ idealNorm K I := by
  classical
  unfold classMinimum
  exact Nat.find_min' _ ⟨I, hI, rfl⟩

private theorem element_of_inverse_class (I J : (Ideal (𝓞 K))⁰)
    (h : ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹) :
    ∃ x : 𝓞 K, x ∈ (J : Ideal (𝓞 K)) ∧ 0 < elementNorm K x ∧
      elementNorm K x = idealNorm K I * idealNorm K J := by
  obtain ⟨x, _, hIJ⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp h
  have hnorm : idealNorm K I * idealNorm K J = elementNorm K x := by
    simpa only [map_mul, Ideal.absNorm_span_singleton, idealNorm, elementNorm] using
      congrArg (Ideal.absNorm : Ideal (𝓞 K) → ℕ) hIJ
  have hxJ : x ∈ (J : Ideal (𝓞 K)) := by
    apply Ideal.mul_le_right (I := (I : Ideal (𝓞 K)))
    rw [hIJ]
    exact Ideal.mem_span_singleton_self x
  have hpos := Nat.mul_pos (Ideal.absNorm_pos_of_nonZeroDivisors I)
    (Ideal.absNorm_pos_of_nonZeroDivisors J)
  exact ⟨x, hxJ, hnorm ▸ hpos, hnorm.symm⟩

private theorem inverse_class_of_element (J : (Ideal (𝓞 K))⁰) {x : 𝓞 K}
    (hx : x ∈ (J : Ideal (𝓞 K))) (hnorm : 0 < elementNorm K x) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ ∧
      elementNorm K x = idealNorm K I * idealNorm K J := by
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  have hN : elementNorm K x = Ideal.absNorm I * idealNorm K J := by
    simpa only [map_mul, Ideal.absNorm_span_singleton, idealNorm, elementNorm, mul_comm] using
      congrArg (Ideal.absNorm : Ideal (𝓞 K) → ℕ) hI
  have hIpos : 0 < Ideal.absNorm I := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hN, hzero, zero_mul] at hnorm
    exact (Nat.lt_irrefl 0) hnorm
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [elementNorm] at hnorm
  refine ⟨⟨I, Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp hIpos⟩, ?_, hN⟩
  exact ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x, hx0, (mul_comm I _).trans hI.symm⟩

private theorem signature_eq (hd : 0 < d) (hdegree : Module.finrank ℚ K = 2)
    (hdiscr : discr K = -(d : ℤ)) : nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 := by
  have hdeg := card_add_two_mul_card_eq_rank K
  rw [hdegree] at hdeg
  have hsign := sign_discr K
  have hneg : discr K < 0 := by omega
  rw [Int.sign_eq_neg_one_of_neg hneg] at hsign
  have hnot : nrComplexPlaces K ≠ 0 := by
    intro h
    rw [h, pow_zero] at hsign
    norm_num at hsign
  omega

private theorem member_elementsUpTo {B : ℕ} (hreal : nrRealPlaces K = 0)
    (hcomplex : nrComplexPlaces K = 1) {x : 𝓞 K}
    (hB : elementNorm K x ≤ B) : x ∈ elementsUpTo K B := by
  classical
  have hcard : Fintype.card (InfinitePlace K) = 1 := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hreal, hcomplex, zero_add]
  have : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  unfold elementsUpTo
  apply (Set.Finite.mem_toFinset _).mpr
  change IsIntegral ℤ (x : K) ∧ ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ (B : ℝ)
  refine ⟨x.2, fun φ => ?_⟩
  let w : InfinitePlace K := mk φ
  have hnr : ¬ IsReal w := by
    intro hw
    have : Nonempty {v : InfinitePlace K // IsReal v} := ⟨⟨w, hw⟩⟩
    have hpos : 0 < nrRealPlaces K := Fintype.card_pos
    omega
  have hu : (Finset.univ : Finset (InfinitePlace K)) = {w} := by
    ext z
    simp [Subsingleton.elim z w]
  have hprod := prod_eq_abs_norm (x : K)
  rw [hu, Finset.prod_singleton, mult, if_neg hnr] at hprod
  change ‖φ (x : K)‖ ^ 2 = _ at hprod
  have hnorm : ‖φ (x : K)‖ ^ 2 = (elementNorm K x : ℝ) := by
    rw [hprod, ← Algebra.coe_norm_int, ← Int.cast_abs, Rat.cast_intCast]
    exact (Nat.cast_natAbs _).symm
  have hB' : (elementNorm K x : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hBsq : (B : ℝ) ≤ (B : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) B
  exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
    (hnorm.trans_le (hB'.trans hBsq))

private theorem mem_normTest_iff {J : (Ideal (𝓞 K))⁰} {n : ℕ} {x : 𝓞 K}
    (hreal : nrRealPlaces K = 0) (hcomplex : nrComplexPlaces K = 1) :
    x ∈ normTest K J n ↔
      x ∈ (J : Ideal (𝓞 K)) ^ 4 ∧ 0 < elementNorm K x ∧
      elementNorm K x ≤ n * (idealNorm K J) ^ 4 := by
  classical
  unfold normTest
  rw [Finset.mem_filter]
  exact and_iff_right_of_imp fun hx => member_elementsUpTo hreal hcomplex hx.2.2

private theorem first_norm_iff (hreal : nrRealPlaces K = 0)
    (hcomplex : nrComplexPlaces K = 1) (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    ((normTest K J n).Nonempty ∧
      ∀ x ∈ normTest K J n, elementNorm K x = n * (idealNorm K J) ^ 4) ↔
    classMinimum K ((ClassGroup.mk0 (J ^ 4))⁻¹) = n := by
  let P := J ^ 4
  have hPnorm : idealNorm K P = (idealNorm K J) ^ 4 := by
    simp [P, idealNorm, SubmonoidClass.coe_pow]
  change ((normTest K J n).Nonempty ∧
      ∀ x ∈ normTest K J n, elementNorm K x = n * (idealNorm K J) ^ 4) ↔
    classMinimum K ((ClassGroup.mk0 P)⁻¹) = n
  rw [← hPnorm]
  have ht (x : 𝓞 K) : x ∈ normTest K J n ↔
      x ∈ (P : Ideal (𝓞 K)) ∧ 0 < elementNorm K x ∧
      elementNorm K x ≤ n * idealNorm K P := by
    rw [hPnorm]
    simpa only [P, SubmonoidClass.coe_pow] using
      (mem_normTest_iff (J := J) (n := n) (x := x) hreal hcomplex)
  have hPpos : 0 < idealNorm K P := Ideal.absNorm_pos_of_nonZeroDivisors P
  obtain ⟨I₀, hI₀, hnorm₀⟩ := minimum_spec ((ClassGroup.mk0 P)⁻¹)
  obtain ⟨y, hyP, hypos, hyN⟩ := element_of_inverse_class I₀ P hI₀
  rw [hnorm₀] at hyN
  constructor
  · rintro ⟨⟨x, hx⟩, hall⟩
    obtain ⟨hxP, hxpos, _⟩ := (ht x).mp hx
    obtain ⟨I, hI, hxN⟩ := inverse_class_of_element P hxP hxpos
    have hEq : idealNorm K I * idealNorm K P = n * idealNorm K P :=
      hxN.symm.trans (hall x hx)
    have hIn : idealNorm K I = n := Nat.eq_of_mul_eq_mul_right hPpos hEq
    have hle : classMinimum K ((ClassGroup.mk0 P)⁻¹) ≤ n := hIn ▸ minimum_le I hI
    have hyTest := (ht y).mpr ⟨hyP, hypos, hyN.trans_le (Nat.mul_le_mul_right _ hle)⟩
    exact Nat.eq_of_mul_eq_mul_right hPpos (hyN.symm.trans (hall y hyTest))
  · intro hn
    rw [hn] at hyN
    refine ⟨⟨y, (ht y).mpr ⟨hyP, hypos, hyN.le⟩⟩, fun x hx => ?_⟩
    obtain ⟨hxP, hxpos, hxle⟩ := (ht x).mp hx
    obtain ⟨I, hI, hxN⟩ := inverse_class_of_element P hxP hxpos
    have hmin : n ≤ idealNorm K I := hn ▸ minimum_le I hI
    exact le_antisymm hxle ((Nat.mul_le_mul_right _ hmin).trans_eq hxN.symm)

private theorem exists_bounded_ideal (hdegree : Module.finrank ℚ K = 2)
    (hdiscr : discr K = -(d : ℤ)) (hcomplex : nrComplexPlaces K = 1)
    (C : ClassGroup (𝓞 K)) :
    ∃ J ∈ idealsUpTo K d, ClassGroup.mk0 J = C := by
  obtain ⟨J, hJ, hBound⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  norm_num [hdegree, hcomplex, hdiscr] at hBound
  have hdsq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) d
  have hsqrt : Real.sqrt d ≤ d :=
    (Real.sqrt_le_sqrt hdsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  have hπ : (4 : ℝ) / Real.pi * (1 / 2) ≤ 1 := by
    have hp := Real.pi_gt_three
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    linarith
  have hJd : (idealNorm K J : ℝ) ≤ d := by
    refine hBound.trans ?_
    have h := (mul_le_mul_of_nonneg_right hπ (Real.sqrt_nonneg (d : ℝ))).trans
      (show 1 * Real.sqrt d ≤ d by simpa only [one_mul] using hsqrt)
    simpa only [mul_assoc] using h
  refine ⟨J, (Set.Finite.mem_toFinset _).mpr ?_, hJ⟩
  exact_mod_cast hJd

theorem OMA.solution : type_of% @OMA.S_mo_284560.main := by
  classical
  intro K _ _ d hd hdegree hdiscr
  obtain ⟨hreal, hcomplex⟩ := signature_eq hd hdegree hdiscr
  unfold cardinalityFormula
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨C, hn, hcut⟩
    obtain ⟨I, _, hI⟩ := minimum_spec (C ^ 4)
    have hnpos : 0 < n := (hI.trans hn) ▸ Ideal.absNorm_pos_of_nonZeroDivisors I
    have hnd : n ≤ d := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans hcut
    obtain ⟨J, hJ, hclass⟩ := exists_bounded_ideal hdegree hdiscr hcomplex C⁻¹
    refine ⟨⟨hnpos, hnd⟩, hcut, J, hJ, (first_norm_iff hreal hcomplex J n).mpr ?_⟩
    simpa only [map_pow, hclass, ← inv_pow, inv_inv] using hn
  · rintro ⟨_, hcut, J, _, htest⟩
    refine ⟨(ClassGroup.mk0 J)⁻¹, ?_, hcut⟩
    simpa only [map_pow, inv_pow] using (first_norm_iff hreal hcomplex J n).mp htest
