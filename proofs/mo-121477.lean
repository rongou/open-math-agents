import OMAStatements.S_mo_121477
import Mathlib

open Matrix in
theorem OMA.W235.quad (A H : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) = x ⬝ᵥ x - x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply,
    Matrix.sub_apply]
  ring

open Matrix in
theorem OMA.W235.scale (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (c : ℝ) :
    (c • x) ⬝ᵥ (M *ᵥ (c • x)) = c ^ 2 * (x ⬝ᵥ (M *ᵥ x)) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

open Matrix in
theorem OMA.W235.part1 (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.mulVec '' OMA.S_mo_121477.ellipse 1 ⊆ OMA.S_mo_121477.ellipse H) ↔
      (1 - Aᵀ * H * A).PosSemidef := by
  constructor
  · intro hsub
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · have hh : (Aᵀ * H * A).IsHermitian := by
        have := Matrix.isHermitian_conjTranspose_mul_mul A hH.1
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
      exact Matrix.isHermitian_one.sub hh
    · intro x
      simp only [star_trivial]
      have hs : 0 ≤ x ⬝ᵥ x := by
        simp only [dotProduct, Fin.sum_univ_two]; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
      by_cases h0 : x ⬝ᵥ x = 0
      · have : x = 0 := dotProduct_self_eq_zero.mp h0
        subst this; simp
      · set t := Real.sqrt (x ⬝ᵥ x) with ht
        have htpos : 0 < t := Real.sqrt_pos.mpr (lt_of_le_of_ne hs (Ne.symm h0))
        have ht2 : t ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hs
        have hy : (t⁻¹ • x) ⬝ᵥ (t⁻¹ • x) = 1 := by
          rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← ht2]
          field_simp
        have hmem : t⁻¹ • x ∈ OMA.S_mo_121477.ellipse 1 := by
          simp only [OMA.S_mo_121477.ellipse, Set.mem_ofPred_eq, Matrix.one_mulVec]
          rw [hy]
        have h2 := hsub ⟨_, hmem, rfl⟩
        simp only [OMA.S_mo_121477.ellipse, Set.mem_ofPred_eq] at h2
        rw [OMA.W235.quad, hy, OMA.W235.scale] at h2
        have : 0 ≤ (t⁻¹) ^ 2 * (x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x)) := by linarith
        have hp : 0 < (t⁻¹) ^ 2 := by positivity
        exact nonneg_of_mul_nonneg_right (by linarith) hp
  · intro hpsd y hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [OMA.S_mo_121477.ellipse, Set.mem_ofPred_eq, Matrix.one_mulVec] at hx ⊢
    rw [OMA.W235.quad]
    have := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at this
    linarith

open Matrix in
theorem OMA.W235.part2 (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    MeasureTheory.volume (OMA.S_mo_121477.ellipse H) =
      ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * MeasureTheory.volume (OMA.S_mo_121477.ellipse 1) := by
  have hsym : H 1 0 = H 0 1 := by
    have := hH.1.apply 0 1
    simpa using this
  have ha : 0 < H 0 0 := hH.diag_pos
  have hdet : 0 < H.det := hH.det_pos
  rw [Matrix.det_fin_two, hsym] at hdet ⊢
  set a := H 0 0 with hadef
  set b := H 0 1 with hbdef
  set c := H 1 1 with hcdef
  have hd' : 0 < c - b ^ 2 / a := by
    rw [sub_pos, div_lt_iff₀ ha]; nlinarith
  set r := Real.sqrt a with hr
  set s := Real.sqrt (c - b ^ 2 / a) with hs
  have hr0 : 0 < r := Real.sqrt_pos.mpr ha
  have hs0 : 0 < s := Real.sqrt_pos.mpr hd'
  have hr2 : r ^ 2 = a := Real.sq_sqrt ha.le
  have hs2 : s ^ 2 = c - b ^ 2 / a := Real.sq_sqrt hd'.le
  set B : Matrix (Fin 2) (Fin 2) ℝ := !![r, b / r; 0, s] with hB
  have hpre : OMA.S_mo_121477.ellipse H = (Matrix.toLin' B) ⁻¹' OMA.S_mo_121477.ellipse 1 := by
    ext x
    simp only [OMA.S_mo_121477.ellipse, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.one_mulVec,
      Matrix.toLin'_apply]
    have key : x ⬝ᵥ (H *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, hB, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      rw [hsym, ← hadef, ← hbdef, ← hcdef]
      field_simp
      rw [hr2]
      have has : a * s ^ 2 = a * c - b ^ 2 := by rw [hs2]; field_simp
      linear_combination (-(x 1) ^ 2) * has
    rw [key]
  have hdetB : LinearMap.det (Matrix.toLin' B) = r * s := by
    rw [LinearMap.det_toLin', hB, Matrix.det_fin_two_of]; ring
  rw [hpre, MeasureTheory.Measure.addHaar_preimage_linearMap _ (by rw [hdetB]; positivity), hdetB]
  congr 2
  rw [abs_of_pos (by positivity)]
  congr 1
  rw [hr, hs, ← Real.sqrt_mul ha.le]
  congr 1
  field_simp

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  exact ⟨OMA.W235.part1 H hH, OMA.W235.part2 H hH⟩

