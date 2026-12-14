import OMAReductions.R_mo_244490_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_244490 (Cell Rotation box pieces move)

namespace MarkedCross

private def sign (b : Bool) : ℤ := if b then -1 else 1

private def entry (j : Fin 3) (b : Bool) (k : Fin 3) : ℤ :=
  if j = k then sign b else 0

private def offset (b : Bool) : ℤ := if b then 3 else 0

private theorem unit_row (a b c : ℤ) (h : a * a + b * b + c * c = 1) :
    ∃ (j : Fin 3) (s : Bool), ∀ k, (![a, b, c] : Cell) k = entry j s k := by
  have ha : -1 ≤ a ∧ a ≤ 1 := abs_le_of_sq_le_sq' (b := 1)
    (by nlinarith only [h, sq_nonneg b, sq_nonneg c]) (by norm_num)
  have hb : -1 ≤ b ∧ b ≤ 1 := abs_le_of_sq_le_sq' (b := 1)
    (by nlinarith only [h, sq_nonneg a, sq_nonneg c]) (by norm_num)
  have hc : -1 ≤ c ∧ c ≤ 1 := abs_le_of_sq_le_sq' (b := 1)
    (by nlinarith only [h, sq_nonneg a, sq_nonneg b]) (by norm_num)
  obtain ⟨_, _⟩ := ha
  obtain ⟨_, _⟩ := hb
  obtain ⟨_, _⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at h <;> decide

private theorem rotation_row (R : Rotation) (i : Fin 3) :
    ∃ (j : Fin 3) (s : Bool), ∀ k, R.val i k = entry j s k := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).1
  have horth : R.val * R.val.transpose = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.mem_unitaryGroup_iff.mp h
  have hii := congrFun (congrFun horth i) i
  simp [Matrix.mul_apply, Fin.sum_univ_three] at hii
  obtain ⟨j, s, hs⟩ := unit_row _ _ _ hii
  refine ⟨j, s, fun k => ?_⟩
  have hk : R.val i k = (![R.val i 0, R.val i 1, R.val i 2] : Cell) k := by
    fin_cases k <;> rfl
  exact hk.trans (hs k)

private theorem box_coord {p : Cell} (hp : p ∈ box) (i : Fin 3) :
    0 ≤ p i ∧ p i ≤ 3 := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
  have hi := (x i).isLt
  change 0 ≤ ((x i).val : ℤ) ∧ ((x i).val : ℤ) ≤ 3
  omega

private theorem row_offset (R : Rotation) (t : Cell) (hb : move R t box = box)
    (i j : Fin 3) (b : Bool) (hr : ∀ k, R.val i k = entry j b k) :
    t i = offset b := by
  have lin (p : Cell) : (R.val.mulVec p) i = sign b * p j := by
    simp [Matrix.mulVec, dotProduct, hr, entry, ite_mul]
  have bounded (p : Cell) (hp : p ∈ box) :
      0 ≤ sign b * p j + t i ∧ sign b * p j + t i ≤ 3 := by
    have hm : R.val.mulVec p + t ∈ move R t box := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rw [hb] at hm
    simpa only [Pi.add_apply, lin] using box_coord hm i
  have h0 := bounded (fun _ => 0) (Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩)
  have h3 := bounded (fun _ => 3) (Finset.mem_image.mpr ⟨fun _ => 3, Finset.mem_univ _, rfl⟩)
  cases b <;> simp [sign, offset] at h0 h3 ⊢ <;> omega

private def crossBase (k : Fin 5) : Cell :=
  ![![1, 1, 0], ![0, 1, 0], ![2, 1, 0], ![1, 0, 0], ![1, 2, 0]] k

private def cross (z : Fin 2) (k : Fin 5) : Cell := crossBase k + ![0, 0, (z : ℤ)]

private theorem cross_image (z : Fin 2) :
    (Finset.univ.image (cross z)) = (pieces 4).image (fun p => p + ![0, 0, (z : ℤ)]) := by
  have h : Finset.univ.image crossBase = pieces 4 := by decide
  rw [← h, Finset.image_image]
  rfl

private def rowMatrix (j : Fin 3 → Fin 3) (b : Fin 3 → Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i => entry (j i) (b i)

private def formula (A : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
  A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

private def transform (j : Fin 3 → Fin 3) (b : Fin 3 → Bool) (p : Cell) : Cell :=
  fun i => sign (b i) * p (j i) + offset (b i)

-- Check the possible signed coordinate choices and the two marked layers.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem finite_check :
    ∀ (z w : Fin 2) (j₀ j₁ j₂ : Fin 3) (b₀ b₁ b₂ : Bool),
    let j := ![j₀, j₁, j₂]
    let b := ![b₀, b₁, b₂]
    formula (rowMatrix j b) = 1 →
    (∀ k : Fin 5, ∃ l : Fin 5, ∀ i : Fin 3, transform j b (cross z k) i = cross w l i) →
    z = w ∧ ∀ i : Fin 3, j i = i ∧ b i = false := by
  decide

end MarkedCross

open MarkedCross

theorem OMA.solution : OMA.R_mo_244490_R1.H2 := by
  intro z w R t hb hx
  choose j b h using rotation_row R
  have hR : R.val = rowMatrix j b := funext fun i => funext (h i)
  have ht (i : Fin 3) : t i = offset (b i) := row_offset R t hb i (j i) (b i) (h i)
  have ha (p : Cell) : R.val.mulVec p + t = transform j b p := by
    funext i
    simp [Matrix.mulVec, dotProduct, hR, rowMatrix, entry, ite_mul, ht, transform]
  have hd : formula (rowMatrix j b) = 1 := by
    rw [← hR]
    exact (Matrix.det_fin_three R.val).symm.trans
      (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).2
  have hx' (k : Fin 5) : ∃ l : Fin 5, ∀ i : Fin 3, transform j b (cross z k) i = cross w l i := by
    rw [← cross_image, ← cross_image] at hx
    have hk : R.val.mulVec (cross z k) + t ∈ move R t (Finset.univ.image (cross z)) :=
      Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hx, ha] at hk
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hk
    exact ⟨l, fun i => congrFun hl.symm i⟩
  have hj : (![j 0, j 1, j 2] : Fin 3 → Fin 3) = j := by
    funext i
    fin_cases i <;> rfl
  have hs : (![b 0, b 1, b 2] : Fin 3 → Bool) = b := by
    funext i
    fin_cases i <;> rfl
  have hf := finite_check z w (j 0) (j 1) (j 2) (b 0) (b 1) (b 2)
  dsimp only at hf
  rw [hj, hs] at hf
  obtain ⟨he, hi⟩ := hf hd hx'
  refine ⟨he, Subtype.ext ?_, ?_⟩
  · ext i k
    change R.val i k = (1 : Matrix (Fin 3) (Fin 3) ℤ) i k
    rw [h i k, (hi i).1, (hi i).2]
    simp [entry, sign, Matrix.one_apply]
  · funext i
    simp [ht, (hi i).2, offset]
