import OMAStatements.S_mo_336967
import Mathlib

/-!
# Disproof of mo-336967 (Homogeneous regular sequence)

Counterexample in `R = ℚ[x, y, z]` with `ℤ`-grading `deg(x) = 1`, `deg(y) = -1`, `deg(z) = 0`:
`f₁ = z * (z - 1)`, `f₂ = x * (z - 1) + y * z`, and `I = (f₁, f₂)`.

1. `I = (x * y, x * (z - 1), y * z, z * (z - 1))` is homogeneous.
2. `[f₁, f₂]` is a regular sequence on `R`.
3. Any homogeneous generating list `gs` of `I` contains nonzero elements of degrees `0`, `1`,
   and `-1`, hence has length `≥ 3`.
4. Any regular sequence `gs` generating `I` localizes at `P = (x, z)` to a regular sequence
   generating the maximal ideal `(x, z)` of `R_P`, hence has length `≤ 2`.
-/

namespace OMA.Mo336967Proof

open scoped TensorProduct

abbrev R := MvPolynomial (Fin 3) ℚ

noncomputable def x : R := MvPolynomial.X 0
noncomputable def y : R := MvPolynomial.X 1
noncomputable def z : R := MvPolynomial.X 2

def w : Fin 3 → ℤ := ![1, -1, 0]

noncomputable def f1 : R := z * (z - 1)
noncomputable def f2 : R := x * (z - 1) + y * z
noncomputable def I : Ideal R := Ideal.ofList [f1, f2]

private lemma weight_eq (m : Fin 3 →₀ ℕ) :
    Finsupp.weight w m = (m 0 : ℤ) - (m 1 : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_three, w]
  ring

private lemma f1_mem_I : f1 ∈ I :=
  Ideal.subset_span (by simp)

private lemma f2_mem_I : f2 ∈ I :=
  Ideal.subset_span (by simp)

private lemma yz_mem_I : y * z ∈ I := by
  have h : y * z = z * f2 - (x + y) * f1 := by simp only [f1, f2]; ring
  rw [h]
  exact I.sub_mem (I.mul_mem_left z f2_mem_I) (I.mul_mem_left (x + y) f1_mem_I)

private lemma xz1_mem_I : x * (z - 1) ∈ I := by
  have h : x * (z - 1) = f2 - y * z := by simp only [f2]; ring
  rw [h]
  exact I.sub_mem f2_mem_I yz_mem_I

private lemma xy_mem_I : x * y ∈ I := by
  have h : x * y = x * (y * z) - y * (x * (z - 1)) := by ring
  rw [h]
  exact I.sub_mem (I.mul_mem_left x yz_mem_I) (I.mul_mem_left y xz1_mem_I)

private lemma I_eq_hom_span :
    I = Ideal.span ({x * y, x * (z - 1), y * z, z * (z - 1)} : Set R) := by
  apply le_antisymm
  · rw [I, Ideal.ofList, Ideal.span_le]
    intro p hp
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Ideal.subset_span (by simp [f1])
    · exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact xy_mem_I
    · exact xz1_mem_I
    · exact yz_mem_I
    · exact f1_mem_I

private lemma I_isHomogeneous : OMA.S_mo_336967.IsWeightedHomogeneousIdeal w I := by
  unfold OMA.S_mo_336967.IsWeightedHomogeneousIdeal
  let _ := MvPolynomial.weightedGradedAlgebra ℚ w
  rw [I_eq_hom_span]
  apply Ideal.homogeneous_span
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have hx : MvPolynomial.IsWeightedHomogeneous w x 1 := MvPolynomial.isWeightedHomogeneous_X ℚ w 0
  have hy : MvPolynomial.IsWeightedHomogeneous w y (-1) := MvPolynomial.isWeightedHomogeneous_X ℚ w 1
  have hz : MvPolynomial.IsWeightedHomogeneous w z 0 := MvPolynomial.isWeightedHomogeneous_X ℚ w 2
  have h1 : MvPolynomial.IsWeightedHomogeneous w (1 : R) 0 := MvPolynomial.isWeightedHomogeneous_one ℚ w
  have hz1 : MvPolynomial.IsWeightedHomogeneous w (z - 1) 0 := by
    simpa [sub_eq_add_neg] using hz.add h1.neg
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨0, by simpa using hx.mul hy⟩
  · exact ⟨1, by simpa using hx.mul hz1⟩
  · exact ⟨-1, by simpa using hy.mul hz⟩
  · exact ⟨0, by simpa using hz.mul hz1⟩

-- Part 2: [f1, f2] is a regular sequence on R.

private lemma eval_zero_mem_I {p : R} (hp : p ∈ I) :
    MvPolynomial.eval ![0, 0, 0] p = 0 := by
  have hle : I ≤ RingHom.ker (MvPolynomial.eval ![0, 0, 0]) := by
    rw [I, Ideal.ofList, Ideal.span_le]
    intro q hq
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [RingHom.mem_ker, f1, f2, x, y, z]
  exact hle hp

private lemma eval_001_mem_I {p : R} (hp : p ∈ I) :
    MvPolynomial.eval ![0, 0, 1] p = 0 := by
  have hle : I ≤ RingHom.ker (MvPolynomial.eval ![0, 0, 1]) := by
    rw [I, Ideal.ofList, Ideal.span_le]
    intro q hq
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [RingHom.mem_ker, f1, f2, x, y, z]
  exact hle hp

private noncomputable def toPolyZ : R ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 2) ℚ) :=
  (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 3) 2)).trans (MvPolynomial.finSuccEquiv ℚ 2)

private lemma toPolyZ_x : toPolyZ x = Polynomial.C (MvPolynomial.X 1) := by
  simp only [toPolyZ, x, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change (MvPolynomial.finSuccEquiv ℚ 2) (MvPolynomial.X (Fin.succ 1)) = _
  exact MvPolynomial.finSuccEquiv_X_succ

private lemma toPolyZ_y : toPolyZ y = Polynomial.C (MvPolynomial.X 0) := by
  simp only [toPolyZ, y, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  change (MvPolynomial.finSuccEquiv ℚ 2) (MvPolynomial.X (Fin.succ 0)) = _
  exact MvPolynomial.finSuccEquiv_X_succ

private lemma toPolyZ_z : toPolyZ z = Polynomial.X := by
  simp [toPolyZ, z, MvPolynomial.finSuccEquiv_X_zero]

private lemma f1_dvd_of_f1_dvd_f2_mul {h : R} (hdvd : f1 ∣ f2 * h) : f1 ∣ h := by
  rcases hdvd with ⟨q, hq⟩
  have hq' := congrArg toPolyZ hq
  simp only [map_mul, map_add, map_sub, map_one, f1, f2, toPolyZ_x, toPolyZ_y, toPolyZ_z] at hq'
  have hev0 : Polynomial.eval 0 (toPolyZ h) = 0 := by
    have h0 := congrArg (Polynomial.eval 0) hq'
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub, mul_neg, mul_one, mul_zero, add_zero] at h0
    have hx1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
      MvPolynomial.X_ne_zero 1
    exact (mul_eq_zero.mp (by simpa [neg_mul] using h0)).resolve_left hx1
  have hd0 : Polynomial.X ∣ toPolyZ h := by
    simpa [Polynomial.IsRoot] using Polynomial.dvd_iff_isRoot.mpr hev0
  rcases hd0 with ⟨r, hr⟩
  have hr1 : Polynomial.eval 1 r = 0 := by
    rw [hr] at hq'
    have h1 := congrArg (Polynomial.eval 1) hq'
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero, zero_add, mul_one, one_mul] at h1
    have hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
      MvPolynomial.X_ne_zero 0
    exact (mul_eq_zero.mp h1).resolve_left hx0
  have hd1 : Polynomial.X - 1 ∣ r := by
    simpa [Polynomial.IsRoot] using Polynomial.dvd_iff_isRoot.mpr hr1
  rcases hd1 with ⟨s, hs⟩
  refine ⟨toPolyZ.symm s, ?_⟩
  apply toPolyZ.injective
  simp only [map_mul, map_sub, map_one, f1, toPolyZ_z, AlgEquiv.apply_symm_apply]
  rw [hr, hs]
  ring

private lemma fs_isRegular : RingTheory.Sequence.IsRegular R [f1, f2] := by
  have hf1_ne : f1 ≠ 0 := by
    intro h
    have h2 := congrArg (MvPolynomial.eval ![0, 0, 2]) h
    simp [f1, z] at h2
    norm_num at h2
  have hreg1 : IsSMulRegular R f1 := fun a b hab =>
    mul_left_cancel₀ hf1_ne hab
  have hreg2 : IsSMulRegular (QuotSMulTop f1 R) f2 := by
    intro a b hab
    induction a using Submodule.Quotient.induction_on with | _ a =>
    induction b using Submodule.Quotient.induction_on with | _ b =>
    rw [← sub_eq_zero] at hab ⊢
    rw [← smul_sub, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at hab
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mem_smul_pointwise_iff_exists] at hab ⊢
    rcases hab with ⟨q, -, hq⟩
    have hdvd : f1 ∣ f2 * (a - b) := ⟨q, by simpa [smul_eq_mul, mul_comm] using hq.symm⟩
    rcases f1_dvd_of_f1_dvd_f2_mul hdvd with ⟨s, hs⟩
    exact ⟨s, trivial, by simp [smul_eq_mul, hs]⟩
  have htop : (⊤ : Submodule R R) ≠ Ideal.ofList [f1, f2] • ⊤ := by
    intro h
    have h1 : (1 : R) ∈ Ideal.ofList [f1, f2] • (⊤ : Submodule R R) := by
      rw [← h]; trivial
    rw [Ideal.smul_top_eq_map] at h1
    have h1' : (1 : R) ∈ I := by simpa [I] using h1
    have h0 := eval_zero_mem_I h1'
    simp at h0
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨?_, htop⟩
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  exact ⟨hreg1, hreg2⟩

-- Part 3: Any homogeneous generating list of I has length >= 3.

private lemma eval_002_eq_zero_of_deg_ne_zero {g : R} {d : ℤ}
    (hg : MvPolynomial.IsWeightedHomogeneous w g d) (hd : d ≠ 0) :
    MvPolynomial.eval ![0, 0, 2] g = 0 := by
  rw [MvPolynomial.eval_eq']
  apply Finset.sum_eq_zero
  intro m hm
  have hwm : (m 0 : ℤ) - (m 1 : ℤ) = d := by
    rw [← weight_eq m]
    exact hg (MvPolynomial.mem_support_iff.mp hm)
  have h01 : m 0 ≠ 0 ∨ m 1 ≠ 0 := by omega
  rcases h01 with h0 | h1
  · simp [Fin.prod_univ_three, zero_pow h0]
  · simp [Fin.prod_univ_three, zero_pow h1]

private lemma exists_deg_zero {gs : List R} (hgen : Ideal.ofList gs = I)
    (hhom : ∀ g ∈ gs, ∃ d : ℤ, MvPolynomial.IsWeightedHomogeneous w g d) :
    ∃ g ∈ gs, g ≠ 0 ∧ MvPolynomial.IsWeightedHomogeneous w g 0 := by
  by_contra hall
  push Not at hall
  have hle : I ≤ RingHom.ker (MvPolynomial.eval ![0, 0, 2]) := by
    rw [← hgen, Ideal.ofList, Ideal.span_le]
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    by_cases hg0 : g = 0
    · simp [hg0]
    · obtain ⟨d, hd⟩ := hhom g hg
      have hd0 : d ≠ 0 := fun h0 => hall g hg hg0 (h0 ▸ hd)
      exact eval_002_eq_zero_of_deg_ne_zero hd hd0
  have hf1 : MvPolynomial.eval ![0, 0, 2] f1 = 0 := hle f1_mem_I
  simp [f1, z] at hf1
  norm_num at hf1

private lemma X_sq_dvd_of_coeff_zero_one {p : Polynomial ℚ}
    (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0) : Polynomial.X ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
  have hq0 : q.coeff 0 = 0 := by simpa using h1
  obtain ⟨r, rfl⟩ := Polynomial.X_dvd_iff.mpr hq0
  exact ⟨r, by ring⟩

private noncomputable def evX : R →+* Polynomial ℚ :=
  (MvPolynomial.aeval ![Polynomial.X, 0, 0]).toRingHom

private lemma evX_coeff_zero (p : R) :
    (evX p).coeff 0 = MvPolynomial.eval ![0, 0, 0] p := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [evX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp]

private lemma evX_coeff_one_eq_zero_of_deg_ne_one {g : R} {d : ℤ}
    (hg : MvPolynomial.IsWeightedHomogeneous w g d) (hd : d ≠ 1) :
    (evX g).coeff 1 = 0 := by
  have hsum : evX g = ∑ m ∈ g.support,
      Polynomial.C (MvPolynomial.coeff m g) *
        (Polynomial.X ^ m 0 * (0 : Polynomial ℚ) ^ m 1 * (0 : Polynomial ℚ) ^ m 2) := by
    simp only [evX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_eq', Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, mul_assoc]
    rfl
  rw [hsum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  by_cases hm1 : m 1 = 0
  · by_cases hm2 : m 2 = 0
    · have hwm : (m 0 : ℤ) - (m 1 : ℤ) = d := by
        rw [← weight_eq m]; exact hg (MvPolynomial.mem_support_iff.mp hm)
      have hm0 : m 0 ≠ 1 := by omega
      simp [hm1, hm2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hm0.symm]
    · simp [zero_pow hm2]
  · simp [zero_pow hm1]

private lemma exists_deg_one {gs : List R} (hgen : Ideal.ofList gs = I)
    (hhom : ∀ g ∈ gs, ∃ d : ℤ, MvPolynomial.IsWeightedHomogeneous w g d) :
    ∃ g ∈ gs, g ≠ 0 ∧ MvPolynomial.IsWeightedHomogeneous w g 1 := by
  by_contra hall
  push Not at hall
  have hle : I ≤ Ideal.comap evX (Ideal.span {Polynomial.X ^ 2}) := by
    rw [← hgen, Ideal.ofList, Ideal.span_le]
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    simp only [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    have hgI : g ∈ I := hgen ▸ Ideal.subset_span hg
    have hc0 : (evX g).coeff 0 = 0 := by rw [evX_coeff_zero]; exact eval_zero_mem_I hgI
    have hc1 : (evX g).coeff 1 = 0 := by
      by_cases hg0 : g = 0
      · simp [hg0]
      · obtain ⟨d, hd⟩ := hhom g hg
        exact evX_coeff_one_eq_zero_of_deg_ne_one hd (fun h1 => hall g hg hg0 (h1 ▸ hd))
    exact X_sq_dvd_of_coeff_zero_one hc0 hc1
  have hf2 : Polynomial.X ^ 2 ∣ evX f2 := by
    simpa [Ideal.mem_comap, Ideal.mem_span_singleton] using hle f2_mem_I
  have hf2_eq : evX f2 = -Polynomial.X := by
    simp [evX, f2, x, y, z]
  rw [hf2_eq] at hf2
  rcases hf2 with ⟨q, hq⟩
  have h1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hq
  rw [pow_two, mul_assoc] at h1
  simp at h1

private noncomputable def evY : R →+* Polynomial ℚ :=
  (MvPolynomial.aeval ![0, Polynomial.X, 1]).toRingHom

private lemma evY_coeff_zero (p : R) :
    (evY p).coeff 0 = MvPolynomial.eval ![0, 0, 1] p := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [evY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp]

private lemma evY_coeff_one_eq_zero_of_deg_ne_neg_one {g : R} {d : ℤ}
    (hg : MvPolynomial.IsWeightedHomogeneous w g d) (hd : d ≠ -1) :
    (evY g).coeff 1 = 0 := by
  have hsum : evY g = ∑ m ∈ g.support,
      Polynomial.C (MvPolynomial.coeff m g) *
        ((0 : Polynomial ℚ) ^ m 0 * Polynomial.X ^ m 1 * (1 : Polynomial ℚ) ^ m 2) := by
    simp only [evY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_eq', Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, mul_assoc]
    rfl
  rw [hsum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  by_cases hm0 : m 0 = 0
  · have hwm : (m 0 : ℤ) - (m 1 : ℤ) = d := by
      rw [← weight_eq m]; exact hg (MvPolynomial.mem_support_iff.mp hm)
    have hm1 : m 1 ≠ 1 := by omega
    simp [hm0, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hm1.symm]
  · simp [zero_pow hm0]

private lemma exists_deg_neg_one {gs : List R} (hgen : Ideal.ofList gs = I)
    (hhom : ∀ g ∈ gs, ∃ d : ℤ, MvPolynomial.IsWeightedHomogeneous w g d) :
    ∃ g ∈ gs, g ≠ 0 ∧ MvPolynomial.IsWeightedHomogeneous w g (-1) := by
  by_contra hall
  push Not at hall
  have hle : I ≤ Ideal.comap evY (Ideal.span {Polynomial.X ^ 2}) := by
    rw [← hgen, Ideal.ofList, Ideal.span_le]
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    simp only [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    have hgI : g ∈ I := hgen ▸ Ideal.subset_span hg
    have hc0 : (evY g).coeff 0 = 0 := by rw [evY_coeff_zero]; exact eval_001_mem_I hgI
    have hc1 : (evY g).coeff 1 = 0 := by
      by_cases hg0 : g = 0
      · simp [hg0]
      · obtain ⟨d, hd⟩ := hhom g hg
        exact evY_coeff_one_eq_zero_of_deg_ne_neg_one hd (fun h1 => hall g hg hg0 (h1 ▸ hd))
    exact X_sq_dvd_of_coeff_zero_one hc0 hc1
  have hf2 : Polynomial.X ^ 2 ∣ evY f2 := by
    simpa [Ideal.mem_comap, Ideal.mem_span_singleton] using hle f2_mem_I
  have hf2_eq : evY f2 = Polynomial.X := by
    simp [evY, f2, x, y, z]
  rw [hf2_eq] at hf2
  rcases hf2 with ⟨q, hq⟩
  have h1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hq
  rw [pow_two, mul_assoc] at h1
  simp at h1

private lemma length_ge_three {gs : List R} (hgen : Ideal.ofList gs = I)
    (hhom : ∀ g ∈ gs, ∃ d : ℤ, MvPolynomial.IsWeightedHomogeneous w g d) :
    3 ≤ gs.length := by
  classical
  obtain ⟨g0, hg0_mem, hg0_ne, hg0_hom⟩ := exists_deg_zero hgen hhom
  obtain ⟨g1, hg1_mem, hg1_ne, hg1_hom⟩ := exists_deg_one hgen hhom
  obtain ⟨g2, hg2_mem, hg2_ne, hg2_hom⟩ := exists_deg_neg_one hgen hhom
  have h01 : g0 ≠ g1 := fun h => by
    have := hg0_hom.inj_right hg0_ne (h ▸ hg1_hom); omega
  have h02 : g0 ≠ g2 := fun h => by
    have := hg0_hom.inj_right hg0_ne (h ▸ hg2_hom); omega
  have h12 : g1 ≠ g2 := fun h => by
    have := hg1_hom.inj_right hg1_ne (h ▸ hg2_hom); omega
  have hsub : ({g0, g1, g2} : Finset R) ⊆ gs.toFinset := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rw [List.mem_toFinset]
    rcases hg with rfl | rfl | rfl <;> assumption
  have hcard : ({g0, g1, g2} : Finset R).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  calc
    3 = ({g0, g1, g2} : Finset R).card := hcard.symm
    _ ≤ gs.toFinset.card := Finset.card_le_card hsub
    _ ≤ gs.length := List.toFinset_card_le gs

-- Part 4: Any regular sequence generating I has length <= 2.

private noncomputable def P : Ideal R := Ideal.span {x, z}

private noncomputable def piY : R →+* Polynomial ℚ :=
  (MvPolynomial.aeval ![0, Polynomial.X, 0]).toRingHom

private lemma P_eq_ker_piY : P = RingHom.ker piY := by
  apply le_antisymm
  · rw [P, Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> simp [RingHom.mem_ker, piY, x, z]
  · intro p hp
    rw [RingHom.mem_ker] at hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro m hm
    by_cases hm0 : m 0 ≠ 0
    · have hm_eq : Finsupp.single (0 : Fin 3) 1 + (m - Finsupp.single 0 1) = m := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp; omega
        · simp [hi]
      have hmdvd : x ∣ MvPolynomial.monomial m (MvPolynomial.coeff m p) := by
        refine ⟨MvPolynomial.monomial (m - Finsupp.single 0 1) (MvPolynomial.coeff m p), ?_⟩
        rw [x, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hm_eq]
      rcases hmdvd with ⟨q, hq⟩
      rw [hq]
      exact P.mul_mem_right q (Ideal.subset_span (by simp))
    · by_cases hm2 : m 2 ≠ 0
      · have hm_eq : Finsupp.single (2 : Fin 3) 1 + (m - Finsupp.single 2 1) = m := by
          ext i
          by_cases hi : i = 2
          · subst hi; simp; omega
          · simp [hi]
        have hmdvd : z ∣ MvPolynomial.monomial m (MvPolynomial.coeff m p) := by
          refine ⟨MvPolynomial.monomial (m - Finsupp.single 2 1) (MvPolynomial.coeff m p), ?_⟩
          rw [z, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hm_eq]
        rcases hmdvd with ⟨q, hq⟩
        rw [hq]
        exact P.mul_mem_right q (Ideal.subset_span (by simp))
      · push Not at hm0 hm2
        exfalso
        have hsum : piY p = ∑ k ∈ p.support,
            Polynomial.C (MvPolynomial.coeff k p) *
              ((0 : Polynomial ℚ) ^ k 0 * Polynomial.X ^ k 1 * (0 : Polynomial ℚ) ^ k 2) := by
          simp only [piY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def,
            MvPolynomial.eval₂_eq', Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, mul_assoc]
          rfl
        have hcoeff := congrArg (fun q : Polynomial ℚ => q.coeff (m 1)) hp
        rw [Polynomial.coeff_zero, hsum, Polynomial.finsetSum_coeff] at hcoeff
        have hsingle : ∑ k ∈ p.support,
            (Polynomial.C (MvPolynomial.coeff k p) *
              ((0 : Polynomial ℚ) ^ k 0 * Polynomial.X ^ k 1 * (0 : Polynomial ℚ) ^ k 2)).coeff
              (m 1) = MvPolynomial.coeff m p := by
          rw [Finset.sum_eq_single m]
          · simp [hm0, hm2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          · intro k _ hkm
            by_cases hk0 : k 0 = 0
            · by_cases hk2 : k 2 = 0
              · have hk1 : k 1 ≠ m 1 := by
                  intro heq
                  apply hkm
                  ext i
                  fin_cases i <;> simp [hk0, hk2, hm0, hm2, heq]
                simp [hk0, hk2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk1.symm]
              · simp [zero_pow hk2]
            · simp [zero_pow hk0]
          · intro hm'; exact absurd hm hm'
        rw [hsingle] at hcoeff
        exact MvPolynomial.mem_support_iff.mp hm hcoeff

private instance P_isPrime : P.IsPrime := by
  rw [P_eq_ker_piY]
  exact RingHom.ker_isPrime piY

private lemma not_mem_ofList_sup_sq_of_isRegular {A : Type*} [CommRing A] [IsLocalRing A]
    {l : List A} {a : A}
    (hreg : RingTheory.Sequence.IsRegular A (l ++ [a]))
    (hgen : Ideal.ofList (l ++ [a]) = IsLocalRing.maximalIdeal A)
    (ha : a ∈ Ideal.ofList l ⊔ IsLocalRing.maximalIdeal A * IsLocalRing.maximalIdeal A) :
    False := by
  set J : Ideal A := Ideal.ofList l
  set m : Ideal A := IsLocalRing.maximalIdeal A
  have hm_eq : m = J ⊔ Ideal.span {a} := by
    rw [← hgen, Ideal.ofList_append, Ideal.ofList_singleton]
  have hmsq : m * m ≤ J ⊔ Ideal.span {a * a} := by
    rw [Ideal.mul_le]
    intro u hu v hv
    rw [hm_eq, Submodule.mem_sup] at hu hv
    rcases hu with ⟨j1, hj1, u', hu', rfl⟩
    rcases hv with ⟨j2, hj2, v', hv', rfl⟩
    rw [Ideal.mem_span_singleton] at hu' hv'
    rcases hu' with ⟨r1, rfl⟩
    rcases hv' with ⟨r2, rfl⟩
    rw [Submodule.mem_sup]
    refine ⟨j1 * j2 + j1 * (a * r2) + a * r1 * j2, ?_, (a * a) * (r1 * r2), ?_, by ring⟩
    · exact J.add_mem (J.add_mem (J.mul_mem_right _ hj1) (J.mul_mem_right _ hj1))
        (J.mul_mem_left _ hj2)
    · exact Ideal.mem_span_singleton.mpr ⟨r1 * r2, rfl⟩
  have ha' : a ∈ J ⊔ Ideal.span {a * a} :=
    (sup_le le_sup_left hmsq) ha
  rw [Submodule.mem_sup] at ha'
  rcases ha' with ⟨j, hj, t, ht, hjt⟩
  rw [Ideal.mem_span_singleton] at ht
  rcases ht with ⟨r, rfl⟩
  have hprod : a * (1 - r * a) = j := by linear_combination -hjt
  have hweak := (RingTheory.Sequence.isWeaklyRegular_append_iff A l [a]).mp hreg.toIsWeaklyRegular
  have hsmul : IsSMulRegular (A ⧸ (J • ⊤ : Submodule A A)) a :=
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ a).mp hweak.2
  have hJtop : (J • ⊤ : Submodule A A) = J := by simp
  have hzero : a • Submodule.Quotient.mk (p := (J • ⊤ : Submodule A A)) (1 - r * a) = a • 0 := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hJtop]
    simpa [smul_eq_mul, hprod] using hj
  have h1ra : 1 - r * a ∈ J := by
    have := hsmul hzero
    rwa [Submodule.Quotient.mk_eq_zero, hJtop] at this
  have hJle : J ≤ m := by
    rw [hm_eq]; exact le_sup_left
  have ham : a ∈ m := by
    rw [hm_eq]; exact Submodule.mem_sup_right (Ideal.subset_span rfl)
  have h1m : (1 : A) ∈ m := by
    have := m.add_mem (hJle h1ra) (m.mul_mem_left r ham)
    simpa using this
  exact IsLocalRing.maximalIdeal.isMaximal A |>.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)

private lemma length_le_two_of_isRegular_two_gen {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {x' z' : A}
    (hm : IsLocalRing.maximalIdeal A = Ideal.span {x', z'})
    {as : List A} (hreg : RingTheory.Sequence.IsRegular A as)
    (hgen : Ideal.ofList as = IsLocalRing.maximalIdeal A) :
    as.length ≤ 2 := by
  classical
  have hmax : (Ideal.ofList as).IsMaximal := hgen ▸ IsLocalRing.maximalIdeal.isMaximal A
  have hdim0 : ringKrullDim (A ⧸ Ideal.ofList as) = 0 :=
    ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax)
  have hspan : Ideal.span (({x', z'} : Finset A) : Set A) = IsLocalRing.maximalIdeal A := by
    rw [hm]; simp
  have hq : ringKrullDim (A ⧸ Ideal.span (({x', z'} : Finset A) : Set A)) = 0 := by
    rw [hspan]
    exact ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
        (IsLocalRing.maximalIdeal.isMaximal A))
  have hdim2 : ringKrullDim A ≤ ((2 : ℕ) : WithBot ℕ∞) := by
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card ({x', z'} : Finset A) (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha
      rw [hm]
      rcases ha with rfl | rfl <;> exact Ideal.subset_span (by simp))
    have hcard : ({x', z'} : Finset A).card ≤ 2 := by
      simpa using Finset.card_insert_le x' ({z'} : Finset A)
    calc ringKrullDim A
        ≤ ringKrullDim (A ⧸ Ideal.span (({x', z'} : Finset A) : Set A)) +
            (({x', z'} : Finset A).card : WithBot ℕ∞) := h
      _ = 0 + (({x', z'} : Finset A).card : WithBot ℕ∞) := by rw [hq]
      _ ≤ 0 + ((2 : ℕ) : WithBot ℕ∞) := by gcongr
      _ = ((2 : ℕ) : WithBot ℕ∞) := by norm_num
  have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular (R := A) as hreg
  rw [hdim0, zero_add] at h
  have hle : ((as.length : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) := by
    rw [h]; exact hdim2
  exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle)

private lemma length_le_two {gs : List R}
    (hreg : RingTheory.Sequence.IsRegular R gs) (hgen : Ideal.ofList gs = I) :
    gs.length ≤ 2 := by
  let A := Localization.AtPrime P
  let φ : R →+* A := algebraMap R A
  have hI_le_P : I ≤ P := by
    rw [I, Ideal.ofList, Ideal.span_le]
    intro p hp
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact P.mul_mem_right (z - 1) (Ideal.subset_span (by simp))
    · exact P.add_mem (P.mul_mem_right (z - 1) (Ideal.subset_span (by simp)))
        (P.mul_mem_left y (Ideal.subset_span (by simp)))
  have hz1_not_P : z - 1 ∉ P := by
    rw [P_eq_ker_piY, RingHom.mem_ker]
    simp [piY, z]
  have hz1_unit : IsUnit (φ (z - 1)) :=
    IsLocalization.map_units A (⟨z - 1, hz1_not_P⟩ : P.primeCompl)
  have hm_eq_mapP : IsLocalRing.maximalIdeal A = Ideal.map φ P :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal P A).symm
  have hm_eq_span : IsLocalRing.maximalIdeal A = Ideal.span {φ x, φ z} := by
    rw [hm_eq_mapP, show Ideal.map φ P = Ideal.map φ (Ideal.span {x, z}) from rfl,
      Ideal.map_span, Set.image_pair]
  have hmapI : Ideal.map φ I = IsLocalRing.maximalIdeal A := by
    apply le_antisymm
    · rw [hm_eq_mapP]; exact Ideal.map_mono hI_le_P
    · rw [hm_eq_span, Ideal.span_le]
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · rcases hz1_unit with ⟨u, hu⟩
        have hmem : φ x * φ (z - 1) ∈ Ideal.map φ I := by
          rw [← map_mul]; exact Ideal.mem_map_of_mem φ xz1_mem_I
        have := (Ideal.map φ I).mul_mem_right ((u⁻¹ : Aˣ) : A) hmem
        simpa [← hu, mul_assoc] using this
      · rcases hz1_unit with ⟨u, hu⟩
        have hmem : φ z * φ (z - 1) ∈ Ideal.map φ I := by
          rw [← map_mul]; exact Ideal.mem_map_of_mem φ f1_mem_I
        have := (Ideal.map φ I).mul_mem_right ((u⁻¹ : Aˣ) : A) hmem
        simpa [← hu, mul_assoc] using this
  have hgen' : Ideal.ofList (gs.map φ) = IsLocalRing.maximalIdeal A := by
    rw [← Ideal.map_ofList, hgen, hmapI]
  have hweak_A : RingTheory.Sequence.IsWeaklyRegular A (gs.map φ) := by
    have h1 : RingTheory.Sequence.IsWeaklyRegular (A ⊗[R] R) gs :=
      hreg.toIsWeaklyRegular.isWeaklyRegular_lTensor
    have h2 : RingTheory.Sequence.IsWeaklyRegular A gs :=
      ((TensorProduct.rid R A).isWeaklyRegular_congr gs).mp h1
    exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff A A gs).mpr h2
  have hreg' : RingTheory.Sequence.IsRegular A (gs.map φ) :=
    RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal A
      (fun a ha => hgen' ▸ Ideal.subset_span ha) hweak_A
  have hlen := length_le_two_of_isRegular_two_gen hm_eq_span hreg' hgen'
  simpa using hlen

end OMA.Mo336967Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336967.main) := by
  intro h
  obtain ⟨gs, hreg, hgen, hhom⟩ :=
    h ℚ 3 OMA.Mo336967Proof.w OMA.Mo336967Proof.I OMA.Mo336967Proof.I_isHomogeneous
      ⟨[OMA.Mo336967Proof.f1, OMA.Mo336967Proof.f2], OMA.Mo336967Proof.fs_isRegular, rfl⟩
  have h3 := OMA.Mo336967Proof.length_ge_three hgen hhom
  have h2 := OMA.Mo336967Proof.length_le_two hreg hgen
  omega
