import OMAReductions.R_mo_244490_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_244490 (Cell Rotation box pieces move)

namespace CubeCross

private theorem mem_box (p : Cell) : p ∈ box ↔ ∀ i, 0 ≤ p i ∧ p i ≤ 3 := by
  simp only [box, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩ i
    change 0 ≤ ((x i).val : ℤ) ∧ ((x i).val : ℤ) ≤ 3
    have h := (x i).isLt
    omega
  · intro h
    refine ⟨fun i => ⟨(p i).toNat, ?_⟩, ?_⟩
    · have := h i
      omega
    · ext i
      change ((p i).toNat : ℤ) = p i
      exact Int.toNat_of_nonneg (h i).1

private theorem transpose_mul (R : Rotation) : R.val.transpose * R.val = 1 := by
  have h := Matrix.mem_specialOrthogonalGroup_iff.mp R.property
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    using Matrix.mem_unitaryGroup_iff'.mp h.1

private def inverse (R : Rotation) : Rotation :=
  ⟨R.val.transpose, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose] using transpose_mul R),
      by simpa using (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).2⟩⟩

private theorem comp (R S : Rotation) (t u : Cell) (s : Finset Cell) :
    move S u (move R t s) = move (S * R) (S.val.mulVec t + u) s := by
  simp [move, Finset.image_image, Function.comp_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, add_assoc]

private theorem row_norm (R : Rotation) (i : Fin 3) :
    (R.val i 0)^2 + (R.val i 1)^2 + (R.val i 2)^2 = 1 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M i i) (transpose_mul (inverse R))
  simpa [inverse, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, pow_two] using h

private theorem small_coord (a b c : ℤ) (h : a^2 + b^2 + c^2 = 1) :
    a = -1 ∨ a = 0 ∨ a = 1 := by
  by_contra hn
  push Not at hn
  have h' : a ≤ -2 ∨ 2 ≤ a := by omega
  rcases h' with hl | hr
  · nlinarith [sq_nonneg (a+1), sq_nonneg b, sq_nonneg c]
  · nlinarith [sq_nonneg (a-1), sq_nonneg b, sq_nonneg c]

private theorem row_form (a b c : ℤ) (h : a^2 + b^2 + c^2 = 1) :
    (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = -1 ∧ b = 0 ∧ c = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = -1 ∧ c = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 0 ∧ c = -1) := by
  have ha := small_coord a b c h
  have hb := small_coord b c a (by linarith)
  have hc := small_coord c a b (by linarith)
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> norm_num at h <;> norm_num

private def offset (R : Rotation) : Cell :=
  fun i => if ∃ j, R.val i j = -1 then 3 else 0

private theorem preserves_box (R : Rotation) : move R (offset R) box = box := by
  have hf : Function.Injective (fun p : Cell => R.val.mulVec p + offset R) := by
    intro p q h
    have h' : R.val.mulVec p = R.val.mulVec q := add_right_cancel h
    have h'' := congrArg (fun x => R.val.transpose.mulVec x) h'
    simpa only [Matrix.mulVec_mulVec, transpose_mul R, Matrix.one_mulVec] using h''
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hb := (mem_box q).1 hq
    apply (mem_box _).2
    intro i
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have row := row_form _ _ _ (row_norm R i)
    change 0 ≤ (R.val.mulVec q) i + offset R i ∧
      (R.val.mulVec q) i + offset R i ≤ 3
    rcases row with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, offset,
        Fin.exists_fin_succ, a, b, c] <;> omega
  · exact (Finset.card_image_of_injective _ hf).ge

private def cross (v : Cell) : Finset Cell := move 1 v (pieces 4)

private theorem cross_bounds (v : Cell) (h : cross v ⊆ box) :
    (0 ≤ v 0 ∧ v 0 ≤ 1) ∧ (0 ≤ v 1 ∧ v 1 ≤ 1) ∧ (0 ≤ v 2 ∧ v 2 ≤ 3) := by
  have hb (p : Cell) (hp : p ∈ pieces 4) (i : Fin 3) :
      0 ≤ p i + v i ∧ p i + v i ≤ 3 := by
    have hp' : p + v ∈ cross v := by
      apply Finset.mem_image.mpr
      exact ⟨p, hp, by simp [Matrix.one_mulVec]⟩
    exact (mem_box _).mp (h hp') i
  have h0 := hb ![0,1,0] (by decide) 0
  have h1 := hb ![2,1,0] (by decide) 0
  have h2 := hb ![1,0,0] (by decide) 1
  have h3 := hb ![1,2,0] (by decide) 1
  have h4 := hb ![1,1,0] (by decide) 2
  simp at h0 h1 h2 h3 h4
  omega

private def sign (a : Fin 2) : ℤ := if a = 0 then 1 else -1

-- Flip just the axes that need it. When this reverses orientation, also
-- swap the first two axes, which leaves the marked cross unchanged.
private def smallMat (a b c : Fin 2) : Matrix (Fin 3) (Fin 3) ℤ :=
  if (a.val + b.val + c.val) % 2 = 0 then
    !![sign a, 0, 0; 0, sign b, 0; 0, 0, sign c]
  else
    !![0, sign b, 0; sign a, 0, 0; 0, 0, sign c]

private theorem smallMat_mem (a b c : Fin 2) :
    smallMat a b c ∈ Matrix.specialOrthogonalGroup (Fin 3) ℤ := by
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private def smallRot (a b c : Fin 2) : Rotation := ⟨smallMat a b c, smallMat_mem a b c⟩

private def high (d : Fin 4) : Fin 2 := if d.val < 2 then 0 else 1

private def layer (d : Fin 4) : Fin 2 := if d.val = 0 ∨ d.val = 3 then 0 else 1

set_option maxHeartbeats 2000000 in
private theorem normalize_small (a b : Fin 2) (d : Fin 4) :
    move (smallRot a b (high d)) (offset (smallRot a b (high d)))
      (cross ![(a : ℤ), (b : ℤ), (d : ℤ)]) = cross ![0, 0, (layer d : ℤ)] := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> decide

private theorem normalize_shift (v : Cell) (h : cross v ⊆ box) :
    ∃ (z : Fin 2) (R : Rotation) (t : Cell),
      move R t box = box ∧ move R t (cross v) = cross ![0, 0, (z : ℤ)] := by
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, hc, hc'⟩ := cross_bounds v h
  let a : Fin 2 := ⟨(v 0).toNat, by omega⟩
  let b : Fin 2 := ⟨(v 1).toNat, by omega⟩
  let d : Fin 4 := ⟨(v 2).toNat, by omega⟩
  have hv : ![(a : ℤ), (b : ℤ), (d : ℤ)] = v := by
    ext i
    fin_cases i <;> simp [a, b, d, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hc]
  refine ⟨layer d, smallRot a b (high d), _, preserves_box _, ?_⟩
  rw [← hv]
  exact normalize_small a b d

theorem normalize : OMA.R_mo_244490_R1.H1 := by
  rintro s hs ⟨R, t, rfl⟩
  let S := inverse R
  let u := offset S
  have hbox : move S u box = box := preserves_box S
  have hSR : S * R = 1 := Subtype.ext (transpose_mul R)
  let v := S.val.mulVec t + u
  have he : move S u (move R t (pieces 4)) = cross v := by
    rw [comp, hSR]
    rfl
  have hv : cross v ⊆ box := by
    rw [← he, ← hbox]
    exact Finset.image_subset_image hs
  obtain ⟨z, T, w, hb, hx⟩ := normalize_shift v hv
  refine ⟨z, T * S, T.val.mulVec u + w, ?_, ?_⟩
  · rw [← comp, hbox, hb]
  · rw [← comp, he, hx]
    simp [cross, move, Matrix.one_mulVec]

end CubeCross

theorem OMA.solution : OMA.R_mo_244490_R1.H1 := CubeCross.normalize
