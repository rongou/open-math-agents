import OMAStatements.S_mo_258891
import Mathlib

-- Problem: mo-258891
-- Upstream: https://mathoverflow.net/questions/258891
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_258891

open scoped BigOperators Matrix
open Matrix Finset
open OMA.S_mo_258891

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma char_corr (hF : ringChar F ≠ 2) (a b : F) :
    (∑ x : F, (quadraticChar F (x-a)) * quadraticChar F (x-b)) =
      if a = b then (Fintype.card F : ℤ) - 1 else -1 := by
  classical
  by_cases hab : a = b
  · subst b
    calc
      _ = ∑ x : F, if x = a then (0 : ℤ) else 1 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : x = a
        · simp [h]
        · rw [if_neg h, ← pow_two, quadraticChar_sq_one (sub_ne_zero.mpr h)]
      _ = _ := by
        simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem]
        have := Fintype.card_pos (α := F)
        omega
  · rw [if_neg hab]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)]
    simp only [sub_self, quadraticChar_zero, mul_zero, add_zero]
    have he : ∑ x ∈ (Finset.univ : Finset F).erase b,
        quadraticChar F (x-a) * quadraticChar F (x-b) =
        ∑ y ∈ (Finset.univ : Finset F).erase 1, quadraticChar F y := by
      refine Finset.sum_bij (fun x _ => (x-a)/(x-b)) ?_ ?_ ?_ ?_
      · intro x hx
        have hxb := (Finset.mem_erase.mp hx).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h
        have hh := (div_eq_iff (sub_ne_zero.mpr hxb)).mp h
        simp at hh
        exact hab hh
      · intro x hx y hy hxy
        have hx' := sub_ne_zero.mpr (Finset.mem_erase.mp hx).1
        have hy' := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1
        have h := (div_eq_div_iff hx' hy').mp hxy
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp (show (x-y)*(a-b) = 0 by linear_combination h)).resolve_right
        exact sub_ne_zero.mpr hab
      · intro y hy
        have hy' := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1
        let x := (y*b-a)/(y-1)
        have hx : x ≠ b := by
          intro hx
          have h := (div_eq_iff hy').mp hx
          exact hab (by linear_combination -h)
        refine ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, ?_⟩
        apply (div_eq_iff (sub_ne_zero.mpr hx)).mpr
        have h : x * (y-1) = y*b-a := (div_mul_cancel₀ _ hy')
        linear_combination -h
      · intro x hx
        have hxb := sub_ne_zero.mpr (Finset.mem_erase.mp hx).1
        have hsq := quadraticChar_sq_one hxb
        have h := quadraticChar_dichotomy hxb
        have hm : quadraticChar F ((x-a)/(x-b)) * quadraticChar F (x-b) =
            quadraticChar F (x-a) := by
          rw [← map_mul, div_mul_cancel₀ _ hxb]
        rcases h with h | h <;> rw [h] at hm ⊢ <;> linarith
    rw [he]
    have hz := quadraticChar_sum_zero hF
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : F)), map_one] at hz
    linarith


noncomputable def charRect (S : Finset F) : Matrix F S ℝ :=
  Matrix.of fun x a => (quadraticChar F (x - (a : F)) : ℝ)

lemma gram (hF : ringChar F ≠ 2) (S : Finset F) :
    (charRect S)ᵀ * charRect S =
      (Fintype.card F : ℝ) • (1 : Matrix S S ℝ) - Matrix.of (fun _ _ => 1) := by
  ext a b
  have h := congrArg (fun z : ℤ => (z : ℝ)) (char_corr hF (a : F) (b : F))
  push_cast at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, charRect, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst b
    simpa using h
  · have hab' : (a : F) ≠ (b : F) := fun h => hab (Subtype.ext h)
    simpa [hab, hab'] using h

lemma char_entry (S : Finset F) (a b : S) :
    charRect S (a : F) b =
      2 * paleyInducedAdj S a b + (if a = b then 1 else 0) - 1 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [charRect, paleyInducedAdj]
  · have hab' : (a : F) ≠ (b : F) := fun h => hab (Subtype.ext h)
    by_cases hs : IsSquare ((a : F) - (b : F))
    · have h := (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hab')).mpr hs
      simp only [charRect, Matrix.of_apply, h]
      norm_num [paleyInducedAdj, hab, hs]
    · have h := quadraticChar_neg_one_iff_not_isSquare.mpr hs
      simp only [charRect, Matrix.of_apply, h]
      norm_num [paleyInducedAdj, hab, hs]

lemma adjHermitian (hcard : Fintype.card F % 4 = 1) (S : Finset F) :
    (paleyInducedAdj S).IsHermitian := by
  classical
  have hs : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)
  have hsq (x y : F) : IsSquare (x-y) ↔ IsSquare (y-x) := by
    constructor <;> intro h
    · have := hs.mul h
      rwa [show (-1 : F)*(x-y) = y-x by ring] at this
    · have := hs.mul h
      rwa [show (-1 : F)*(y-x) = x-y by ring] at this
  apply Matrix.IsHermitian.ext
  intro a b
  simp only [star_trivial, paleyInducedAdj, Matrix.of_apply]
  apply if_congr (and_congr (ne_comm) (hsq _ _)) <;> simp

lemma dotSelf (ι : Type) [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma char_bound (hcard : Fintype.card F % 4 = 1) (S : Finset F)
    (x : S → ℝ) (hx : ∑ a, x a = 0) :
    let y := (2 : ℝ) • (paleyInducedAdj S *ᵥ x) + x
    y ⬝ᵥ y ≤ (Fintype.card F : ℝ) * (x ⬝ᵥ x) := by
  classical
  dsimp only
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    omega
  let M := charRect S
  let y := M *ᵥ x
  have hy (a : S) : y (a : F) = (2 : ℝ) * (paleyInducedAdj S *ᵥ x) a + x a := by
    change (∑ b, charRect S (a : F) b * x b) = _
    simp_rw [char_entry, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simp [Matrix.mulVec, dotProduct]
    exact hx
  have hle : (∑ a : S, y (a : F) * y (a : F)) ≤ y ⬝ᵥ y := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun a => y a * y a)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => mul_self_nonneg _
  have heq : y ⬝ᵥ y = (Fintype.card F : ℝ) * (x ⬝ᵥ x) := by
    change (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = _
    calc
      _ = x ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ x)) := by
        symm
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = _ := ?_
    dsimp only [M]
    rw [Matrix.mulVec_mulVec, gram hF S, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hzero : (Matrix.of (fun _ _ : S => (1 : ℝ))) *ᵥ x = 0 := by
      ext a
      simp [Matrix.mulVec, dotProduct]
      exact hx
    rw [hzero, sub_zero, dotProduct_smul]
    rfl
  rw [heq] at hle
  simpa only [hy, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hle


lemma pair_dot {ι : Type} [Fintype ι] (u v : ι → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0)
    (c d : ℝ) :
    (c • u + d • v) ⬝ᵥ (c • u + d • v) = c^2 + d^2 := by
  have hvu : v ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    hu, hv, huv, hvu, smul_eq_mul]
  ring

lemma spec_bound (hcard : Fintype.card F % 4 = 1) (S : Finset F) :
    SecondEigBounded S (Real.sqrt (Fintype.card F : ℝ)) := by
  classical
  let hH := adjHermitian hcard S
  refine ⟨hH, ?_⟩
  apply Finset.card_le_one.mpr
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  by_contra hij
  let A := paleyInducedAdj S
  let u : S → ℝ := ⇑(hH.eigenvectorBasis i)
  let v : S → ℝ := ⇑(hH.eigenvectorBasis j)
  let l := hH.eigenvalues i
  let m := hH.eigenvalues j
  have hu : u ⬝ᵥ u = 1 := by
    have h := (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) i i
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, if_pos rfl, if_true, u] using h
  have hv : v ⬝ᵥ v = 1 := by
    have h := (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) j j
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, if_pos rfl, if_true, v] using h
  have huv : u ⬝ᵥ v = 0 := by
    have h := (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal) j i
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, if_neg (Ne.symm hij), u, v] using h
  have heu : A *ᵥ u = l • u := hH.mulVec_eigenvectorBasis i
  have hev : A *ᵥ v = m • v := hH.mulVec_eigenvectorBasis j
  obtain ⟨c, d, hcd, hsum⟩ :
      ∃ c d : ℝ, 0 < c^2 + d^2 ∧ c * (∑ a, u a) + d * (∑ a, v a) = 0 := by
    by_cases h : (∑ a, u a) = 0
    · exact ⟨1, 0, by norm_num, by simp only [one_mul, zero_mul, add_zero, h]⟩
    · refine ⟨∑ a, v a, -(∑ a, u a), ?_, by ring⟩
      have hp : 0 < (∑ a, u a)^2 := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (∑ a, v a)]
  let x := c • u + d • v
  have hx : ∑ a, x a = 0 := by
    simpa only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] using hsum
  have hb := char_bound hcard S x hx
  change ((2 : ℝ) • (A *ᵥ x) + x) ⬝ᵥ ((2 : ℝ) • (A *ᵥ x) + x) ≤
    (Fintype.card F : ℝ) * (x ⬝ᵥ x) at hb
  have hvec : (2 : ℝ) • (A *ᵥ x) + x =
      (c * (2*l+1)) • u + (d * (2*m+1)) • v := by
    rw [show x = c • u + d • v from rfl, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, heu, hev]
    ext a
    dsimp
    ring
  rw [hvec, pair_dot u v hu hv huv, show x = c • u + d • v from rfl,
    pair_dot u v hu hv huv] at hb
  have hq : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (Fintype.card_pos (α := F))
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (Fintype.card F : ℝ) := by
    simpa using Real.sqrt_le_sqrt hq
  have hsq := Real.sq_sqrt (show 0 ≤ (Fintype.card F : ℝ) by positivity)
  have hlarge (z : ℝ) (hz : Real.sqrt (Fintype.card F : ℝ) < |z|) :
      (Fintype.card F : ℝ) < (2*z+1)^2 := by
    rcases le_or_gt 0 z with h | h
    · rw [abs_of_nonneg h] at hz
      nlinarith [sq_nonneg (2*z+1-Real.sqrt (Fintype.card F : ℝ)),
        mul_pos (show 0 < 2*z+1-Real.sqrt (Fintype.card F : ℝ) by linarith)
          (show 0 < 2*z+1+Real.sqrt (Fintype.card F : ℝ) by linarith)]
    · rw [abs_of_neg h] at hz
      nlinarith [mul_pos (show 0 < -2*z-1-Real.sqrt (Fintype.card F : ℝ) by linarith)
          (show 0 < -2*z-1+Real.sqrt (Fintype.card F : ℝ) by linarith)]
  have hl := hlarge l hi
  have hm := hlarge m hj
  have hpos : 0 < c^2 * ((2*l+1)^2 - Fintype.card F) +
      d^2 * ((2*m+1)^2 - Fintype.card F) := by
    have hc := sq_nonneg c
    have hd := sq_nonneg d
    rcases lt_or_eq_of_le hc with hc | hc
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sub_pos.mpr hl))
        (mul_nonneg hd (sub_nonneg.mpr hm.le))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hl.le))
        (mul_pos (by linarith) (sub_pos.mpr hm))
  nlinarith only [hb, hpos]

end OMA.Aux_mo_258891

theorem OMA.solution : type_of% @OMA.S_mo_258891.main := by
  classical
  intro p hp hp1
  refine ⟨(Real.sqrt p)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hp), ?_⟩
  intro ε hε
  refine ⟨0, ?_⟩
  intro F _ _ _ hcard _
  have hscale : (Real.sqrt p)⁻¹ * Real.sqrt (p * (Fintype.card F : ℝ)) =
      Real.sqrt (Fintype.card F : ℝ) := by
    rw [Real.sqrt_mul hp.le, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne', one_mul]
  rw [hscale]
  unfold OMA.S_mo_258891.probSecondEigBounded
  have hfilter : (Finset.univ : Finset (Finset F)).filter
      (fun S => OMA.S_mo_258891.SecondEigBounded S (Real.sqrt (Fintype.card F : ℝ))) =
      Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact OMA.Aux_mo_258891.spec_bound hcard S
  rw [hfilter, Fintype.sum_pow_mul_eq_add_pow]
  rw [show p + (1-p) = 1 by ring, one_pow]
  linarith
