import OMAStatements.S_arxiv_1810_09509

open Polynomial
open OMA.S_arxiv_1810_09509
open scoped BigOperators

namespace OMA

private lemma scale_ι {k : Type*} [Field k] (a : k) (i : Fin 2) :
    theta a (FreeAlgebra.ι k i) = (if i = 0 then a else 1) • FreeAlgebra.ι k i := by
  fin_cases i <;> simp [theta]

private lemma scale_word {k : Type*} [Field k] (a : k) (w : List (Fin 2)) :
    theta a (w.map (FreeAlgebra.ι k)).prod = a ^ w.count 0 • (w.map (FreeAlgebra.ι k)).prod := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, scale_ι, ih]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    by_cases hx : x = 0 <;> simp [hx, pow_succ']

private lemma scale_P {k : Type*} [Field k] (a : k) (j i : ℕ) :
    theta a (P k j i) = a ^ i • P k j i := by
  classical
  rw [P, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  simpa [List.map_ofFn, Function.comp_def, (Finset.mem_filter.mp hw).2] using
    scale_word a (List.ofFn w)

private lemma coeff_rescale {k : Type*} [Field k] (g : k[X]) (a : k) (i : ℕ) :
    (g.comp (C a * X)).coeff i = g.coeff i * a ^ i := by
  exact Polynomial.comp_C_mul_X_coeff

private lemma scale_sigma {k : Type*} [Field k] (g : k[X]) (a : k) (ha : a ≠ 0)
    (j : ℕ) (hd : (g.comp (C a * X)).natDegree = g.natDegree) :
    sigma (g.comp (C a * X)) j = (a ^ j) • theta a (sigma g j) := by
  classical
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  simp only [sigma, hd, coeff_rescale, map_sub, map_sum, map_smul, scale_P, map_pow,
    scale_ι, h1, if_false, one_smul, smul_sub, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [smul_smul]
    have hji := (Finset.mem_Icc.mp hi).1
    have hp : a ^ j * a ^ (i-j) = a ^ i := by
      rw [← pow_add, Nat.add_sub_of_le hji]
    rw [mul_left_comm, hp]
  · rw [smul_smul, mul_comm]

private noncomputable def scaleEquiv {k : Type*} [Field k] (a : k) (ha : a ≠ 0) :
    FreeAlgebra k (Fin 2) ≃ₐ[k] FreeAlgebra k (Fin 2) :=
  AlgEquiv.ofAlgHom (theta a) (theta a⁻¹)
    (by ext i; fin_cases i <;> simp [scale_ι, smul_smul, ha])
    (by ext i; fin_cases i <;> simp [scale_ι, smul_smul, ha])

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09509.main := by
  intro k _ g _ _ a ha
  classical
  let e := scaleEquiv a ha
  let g' := g.comp (C a * X)
  have hd : g'.natDegree = g.natDegree := by
    simp only [g']
    rw [natDegree_comp, natDegree_C_mul_X _ ha, mul_one]
  let I := Ig g
  let J := Ig g'
  have smul_mem (K : TwoSidedIdeal (FreeAlgebra k (Fin 2))) (q : k)
      {u : FreeAlgebra k (Fin 2)} (hu : u ∈ K) : q • u ∈ K := by
    rw [Algebra.smul_def]
    exact K.mul_mem_left _ _ hu
  have hIJ : I = J.comap e := by
    apply le_antisymm
    · apply TwoSidedIdeal.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change sigma g j ∈ J.comap e
      rw [TwoSidedIdeal.mem_comap]
      have H : sigma g' j ∈ J := TwoSidedIdeal.subset_span ⟨j, by simpa [hd] using hj, rfl⟩
      have hh := smul_mem J (a ^ j)⁻¹ H
      rw [scale_sigma g a ha j hd, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ha), one_smul] at hh
      exact hh
    · have hJI : J ≤ I.comap e.symm := by
        apply TwoSidedIdeal.span_le.mpr
        rintro _ ⟨j, hj, rfl⟩
        change sigma g' j ∈ I.comap e.symm
        rw [TwoSidedIdeal.mem_comap]
        have H : sigma g j ∈ I := TwoSidedIdeal.subset_span ⟨j, by simpa [hd] using hj, rfl⟩
        rw [scale_sigma g a ha j hd, map_smul]
        change a ^ j • e.symm (e (sigma g j)) ∈ I
        rw [e.symm_apply_apply]
        exact smul_mem I _ H
      intro y hy
      change y ∈ J.comap e at hy
      rw [TwoSidedIdeal.mem_comap] at hy
      have hm := hJI hy
      change e y ∈ I.comap e.symm at hm
      simpa only [TwoSidedIdeal.mem_comap, e.symm_apply_apply] using hm
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y ∈ I at hy
      change e y ∈ J
      rwa [hIJ, TwoSidedIdeal.mem_comap] at hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change e.symm x ∈ I
      rw [hIJ, TwoSidedIdeal.mem_comap, e.apply_symm_apply]
      exact hx
  · exact ⟨RingCon.congrₐ k e (congrArg TwoSidedIdeal.ringCon hIJ), fun _ => rfl⟩

