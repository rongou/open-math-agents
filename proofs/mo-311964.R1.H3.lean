import OMAReductions.R_mo_311964_R1

-- Credit: @mrcoven94
/-!
For MathOverflow 311964 at dimension 15, the regular pentagon gives a sharp bound
on the far minors. In star order, three cycles of length five force every
far minor of a minimizer to equal $-(1 + \sqrt{5})/2$.
-/

open OMA.S_mo_311964
open Real (goldenRatio goldenRatio_pos goldenRatio_sq)

namespace Fifteen

private noncomputable def D (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

private lemma skew (x y : ℝ × ℝ) : D x y = - D y x := by unfold D; ring

private lemma self_det (x : ℝ × ℝ) : D x x = 0 := by unfold D; ring

private lemma shift {n : ℕ} [NeZero n] (f : Fin n → ℝ) (k : Fin n) :
    ∑ i, f (i + k) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight k) f

-- Since 8m is even, the sign from reducing 8m modulo 15 is the parity
-- of its residue. Interchanging the two rows reverses orientation.
private def idx (i : Fin 15) := 8 * i

private def chord (i k : Fin 15) :=
  (min (idx i) (idx (i + k)), max (idx i) (idx (i + k)))

private noncomputable def signOf (j : Fin 15) : ℝ :=
  if j.val % 2 = 0 then 1 else -1

private noncomputable def starCols (A : Matrix (Fin 2) (Fin 15) ℝ) (i : Fin 15) :=
  (signOf (idx i) * A 1 (idx i), signOf (idx i) * A 0 (idx i))

private lemma star_det (A : Matrix (Fin 2) (Fin 15) ℝ) (i k : Fin 15) :
    D (starCols A i) (starCols A (i + k)) =
      (if idx i ≤ idx (i + k) then -1 else 1) *
      signOf (idx i) * signOf (idx (i + k)) * pluckerCoordinate A (chord i k) := by
  unfold D starCols chord pluckerCoordinate
  by_cases h : idx i ≤ idx (i + k)
  · simp only [if_pos h, min_eq_left h, max_eq_right h]
    ring
  · simp only [if_neg h, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    ring

private lemma star_near (A : Matrix (Fin 2) (Fin 15) ℝ) (i : Fin 15) :
    D (starCols A i) (starCols A (i + 2)) = pluckerCoordinate A (chord i 2) := by
  have h : ∀ m : Fin 15, idx m ≤ idx (m + 2) ↔
      (idx m).val % 2 ≠ (idx (m + 2)).val % 2 := by decide
  simp only [star_det, h]
  unfold signOf
  split_ifs <;> first | ring1 | omega

private lemma star_far (A : Matrix (Fin 2) (Fin 15) ℝ) (i : Fin 15) :
    D (starCols A i) (starCols A (i + 1)) = -pluckerCoordinate A (chord i 1) := by
  have h : ∀ m : Fin 15, idx m ≤ idx (m + 1) ↔
      (idx m).val % 2 = (idx (m + 1)).val % 2 := by decide
  simp only [star_det, h]
  unfold signOf
  split_ifs <;> first | ring1 | omega

private lemma near_mem : ∀ i, chord i 2 ∈ chordPairs 15 1 := by decide
private lemma far_mem : ∀ i, chord i 1 ∈ chordPairs 15 7 := by decide

set_option maxRecDepth 5000 in
private lemma near_cover : ∀ p ∈ chordPairs 15 1, ∃ i, chord i 2 = p := by decide

set_option maxRecDepth 5000 in
private lemma far_cover : ∀ p ∈ chordPairs 15 7, ∃ i, chord i 1 = p := by decide

private noncomputable def pentagon : Fin 5 → ℝ × ℝ :=
  ![(1, 0), (0, goldenRatio), (-1, 1), (1 - goldenRatio, -1),
    (goldenRatio - 1, -goldenRatio)]

private lemma pentagon_det (j : Fin 5) :
    D (pentagon j) (pentagon (j + 1)) = goldenRatio ∧
    D (pentagon j) (pentagon (j + 2)) = 1 := by
  fin_cases j
  · change 1 * goldenRatio - 0 * 0 = goldenRatio ∧ (1 : ℝ) * 1 - 0 * (-1) = 1
    simp
  · change 0 * 1 - goldenRatio * (-1) = goldenRatio ∧
      0 * (-1) - goldenRatio * (1 - goldenRatio) = 1
    constructor <;> linarith only [goldenRatio_sq]
  · change (-1) * (-1) - 1 * (1 - goldenRatio) = goldenRatio ∧
      (-1) * (-goldenRatio) - 1 * (goldenRatio - 1) = 1
    constructor <;> ring
  · change (1 - goldenRatio) * (-goldenRatio) - (-1) * (goldenRatio - 1) = goldenRatio ∧
      (1 - goldenRatio) * 0 - (-1) * 1 = 1
    constructor <;> linarith only [goldenRatio_sq]
  · change (goldenRatio - 1) * 0 - (-goldenRatio) * 1 = goldenRatio ∧
      (goldenRatio - 1) * goldenRatio - (-goldenRatio) * 0 = 1
    constructor <;> linarith only [goldenRatio_sq]

private def residue (i : Fin 15) : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩

private noncomputable def reg15 : Matrix (Fin 2) (Fin 15) ℝ :=
  fun r j => signOf j * (if r = 0 then (pentagon (residue (2 * j))).2
    else (pentagon (residue (2 * j))).1)

private lemma star_reg (i : Fin 15) : starCols reg15 i = pentagon (residue i) := by
  have h : ∀ m : Fin 15, 2 * idx m = m := by decide
  simp only [starCols, reg15, h, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  unfold signOf
  split <;> simp

private lemma reg_near : nearNormalized reg15 := by
  intro p hp
  obtain ⟨i, rfl⟩ := near_cover p hp
  have h : ∀ m : Fin 15, residue (m + 2) = residue m + 2 := by decide
  rw [← star_near, star_reg, star_reg, h]
  exact (pentagon_det _).2

private lemma reg_far (p) (hp : p ∈ chordPairs 15 7) :
    pluckerCoordinate reg15 p = -goldenRatio := by
  obtain ⟨i, rfl⟩ := far_cover p hp
  have h : ∀ m : Fin 15, residue (m + 1) = residue m + 1 := by decide
  have e := star_far reg15 i
  rw [star_reg, star_reg, h, (pentagon_det _).1] at e
  exact neg_eq_iff_eq_neg.mp e.symm

private lemma reg_max : IsGreatest (farValues 7 reg15) (-goldenRatio) := by
  refine ⟨⟨chord 0 1, far_mem 0, reg_far _ (far_mem 0)⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (reg_far p hp).le

-- Projecting the three-vector identity against an arbitrary v gives
-- the recurrence simultaneously for both coordinates and all minors.
private lemma three (v a b c : ℝ × ℝ) :
    D b c * D v a + D a b * D v c = D a c * D v b := by
  unfold D
  ring

private noncomputable def weight (t : Fin 15 → ℝ) (i : Fin 15) :=
  t (i + 1) / (t i * t (i + 2) - 1)

private noncomputable def diag (t : Fin 15 → ℝ) (i : Fin 15) :=
  1 / (t (i - 1) * t i) + weight t (i - 3) / t (i - 1) + weight t i / t i

private lemma gap {a b : ℝ} (ha : goldenRatio ≤ a) (hb : goldenRatio ≤ b) :
    0 < a * b - 1 := by
  have h := mul_le_mul ha hb goldenRatio_pos.le (goldenRatio_pos.trans_le ha).le
  linarith only [h, goldenRatio_sq, goldenRatio_pos]

section
variable {t : Fin 15 → ℝ} (ht : ∀ i, goldenRatio ≤ t i)
include ht

private lemma t_pos (i : Fin 15) : 0 < t i := goldenRatio_pos.trans_le (ht i)

private lemma w_pos (i : Fin 15) : 0 < weight t i :=
  div_pos (t_pos ht _) (gap (ht _) (ht _))

private lemma diag_pos (i : Fin 15) : 0 < diag t i :=
  add_pos (add_pos (one_div_pos.mpr (mul_pos (t_pos ht _) (t_pos ht _)))
    (div_pos (w_pos ht _) (t_pos ht _))) (div_pos (w_pos ht _) (t_pos ht _))

variable {y : Fin 15 → ℝ × ℝ} (h₁ : ∀ i, D (y i) (y (i + 1)) = t i)
  (h₂ : ∀ i, D (y i) (y (i + 2)) = 1)
include h₁ h₂

private lemma step_det (i : Fin 15) :
    weight t i * D (y i) (y (i + 3)) = -1 := by
  have e := three (y i) (y (i + 1)) (y (i + 2)) (y (i + 3))
  have a := h₁ (i + 1)
  have b := h₁ (i + 2)
  have c := h₂ (i + 1)
  simp only [add_assoc, Fin.reduceAdd] at a b c
  rw [a, b, c, h₁, h₂] at e
  unfold weight
  rw [div_mul_eq_mul_div, div_eq_iff (gap (ht i) (ht (i + 2))).ne']
  linarith only [e]

private lemma bridges (v : ℝ × ℝ) (i : Fin 15) :
    weight t i * (D v (y i) + t i * D v (y (i + 3))) + D v (y (i + 1)) = 0 ∧
    weight t i * (t (i + 2) * D v (y i) + D v (y (i + 3))) + D v (y (i + 2)) = 0 := by
  have e := step_det ht h₁ h₂ i
  have first := three v (y i) (y (i + 1)) (y (i + 3))
  have second := three v (y i) (y (i + 2)) (y (i + 3))
  have a := h₂ (i + 1)
  have b := h₁ (i + 2)
  rw [show i + 1 + 2 = i + 3 by omega] at a
  rw [show i + 2 + 1 = i + 3 by omega] at b
  rw [a, h₁] at first
  rw [b, h₂] at second
  constructor
  · linear_combination weight t i * first + D v (y (i + 1)) * e
  · linear_combination weight t i * second + D v (y (i + 2)) * e

private lemma recurrence (v : ℝ × ℝ) (i : Fin 15) :
    weight t (i - 3) * D v (y (i - 3)) + diag t i * D v (y i) +
      weight t i * D v (y (i + 3)) = 0 := by
  have left := (bridges ht h₁ h₂ v (i - 3)).2
  rw [show i - 3 + 2 = i - 1 by omega, sub_add_cancel] at left
  have right := (bridges ht h₁ h₂ v i).1
  have mid := three v (y (i - 1)) (y i) (y (i + 1))
  have a := h₁ (i - 1)
  have b := h₂ (i - 1)
  rw [sub_add_cancel] at a
  rw [show i - 1 + 2 = i + 1 by omega] at b
  rw [h₁, a, b] at mid
  apply mul_left_cancel₀ (mul_pos (t_pos ht (i - 1)) (t_pos ht i)).ne'
  unfold diag
  have ha := (t_pos ht (i - 1)).ne'
  have hb := (t_pos ht i).ne'
  field_simp
  linear_combination t i * left + t (i - 1) * right - mid

end

-- Symmetric form on a five-cycle.
private noncomputable def H (a b x : Fin 5 → ℝ) (j : Fin 5) :=
  b (j - 1) * x (j - 1) + a j * x j + b j * x (j + 1)

private noncomputable def form (a b x y : Fin 5 → ℝ) :=
  ∑ j, (a j * x j * y j + b j * (x j * y (j + 1) + x (j + 1) * y j))

private lemma form_kernel (a b x y : Fin 5 → ℝ) (hy : ∀ j, H a b y j = 0) :
    form a b x y = 0 := by
  have e : ∑ j, x j * H a b y j = 0 := by simp [hy]
  unfold H at e
  simp only [mul_add, Finset.sum_add_distrib] at e
  rw [← shift (fun j => x j * (b (j - 1) * y (j - 1))) 1] at e
  simp only [add_sub_cancel_right] at e
  rw [← e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold form
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma form_sub (a b x g : Fin 5 → ℝ) (hg : ∀ j, H a b g j = 0) (c : ℝ) :
    form a b x x = form a b (fun j => x j - c * g j) (fun j => x j - c * g j) := by
  calc
    _ = form a b x x - form a b (fun j => 2 * c * x j - c ^ 2 * g j) g := by
      rw [form_kernel _ _ _ _ hg, sub_zero]
    _ = _ := by
      unfold form
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

private lemma form_squares (a b f u : Fin 5 → ℝ) (hf : ∀ j, H a b f j = 0) :
    form a b (fun j => f j * u j) (fun j => f j * u j) =
      ∑ j, -b j * f j * f (j + 1) * (u j - u (j + 1)) ^ 2 := by
  rw [← sub_zero (form _ _ _ _), ← form_kernel a b (fun j => f j * u j ^ 2) f hf]
  unfold form
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma form_nonneg (a b : Fin 5 → ℝ) (z : Fin 5 → ℝ × ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hd : ∀ j, b j * D (z j) (z (j + 1)) = -1)
    (hk : ∀ v j, H a b (fun k => D v (z k)) j = 0) (x : Fin 5 → ℝ) :
    0 ≤ form a b x x := by
  have neg (j) : D (z j) (z (j + 1)) < 0 := by
    apply neg_of_mul_neg_right _ (hb j).le
    rw [hd]
    norm_num
  have pos (j) : 0 < D (z j) (z (j + 2)) := by
    have e := hk (z j) (j + 1)
    dsimp only [H] at e
    rw [add_sub_cancel_right, self_det, show j + 1 + 1 = j + 2 by omega] at e
    apply pos_of_mul_pos_right _ (hb (j + 1)).le
    linarith only [e, mul_neg_of_pos_of_neg (ha (j + 1)) (neg j)]
  let f (j) := D (z 0) (z j)
  let g (j) := D (z 1) (z j)
  have g0 : 0 < g 0 := by
    unfold g
    rw [skew]
    exact neg_pos.mpr (neg 0)
  have f1 : f 1 < 0 := neg 0
  have f2 : 0 < f 2 := pos 0
  have f3 : f 3 < 0 := by
    unfold f
    rw [skew]
    exact neg_neg_of_pos (pos 3)
  have f4 : 0 < f 4 := by
    unfold f
    rw [skew]
    exact neg_pos.mpr (neg 4)
  -- Subtract a kernel vector to make v vanish at the only zero of f.
  let v (j) := x j - x 0 / g 0 * g j
  let u (j) := v j / f j
  have factor : v = fun j => f j * u j := by
    funext j
    by_cases h : j = 0
    · subst j
      simp [u, v, g0.ne']
    have ne : f j ≠ 0 := by
      fin_cases j
      · exact (h rfl).elim
      · exact f1.ne
      · exact f2.ne'
      · exact f3.ne
      · exact f4.ne'
    exact (mul_div_cancel₀ _ ne).symm
  have alt (j : Fin 5) : f j * f (j + 1) ≤ 0 := by
    have f0 : f 0 = 0 := self_det _
    fin_cases j
    · change f 0 * f 1 ≤ 0
      rw [f0, zero_mul]
    · exact mul_nonpos_of_nonpos_of_nonneg f1.le f2.le
    · exact mul_nonpos_of_nonneg_of_nonpos f2.le f3.le
    · exact mul_nonpos_of_nonpos_of_nonneg f3.le f4.le
    · change f 4 * f 0 ≤ 0
      rw [f0, mul_zero]
  rw [form_sub a b x g (hk (z 1)) (x 0 / g 0)]
  change 0 ≤ form a b v v
  rw [factor, form_squares a b f u (hk (z 0))]
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg _ (sq_nonneg _)
  rw [mul_assoc]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hb j).le) (alt j)

private noncomputable def wave : Fin 5 → ℝ := ![0, 1, -goldenRatio, goldenRatio, -1]

private lemma sum_five (f : Fin 5 → ℝ) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

-- Average each edge over the five shifts before summing over the cycle.
private lemma average_term (a b s t : ℝ) (j : Fin 5) :
    ∑ l, (a * (s * wave (l + j)) * (s * wave (l + j)) +
      b * ((s * wave (l + j)) * (t * wave (l + (j + 1))) +
        (t * wave (l + (j + 1))) * (s * wave (l + j)))) =
    (2 + 2 * goldenRatio ^ 2) * (a * s ^ 2 - goldenRatio * b * s * t) := by
  let term (x y : ℝ) := a * (s * x) * (s * x) + b * ((s * x) * (t * y) + (t * y) * (s * x))
  simp only [← add_assoc]
  rw [shift (fun k => term (wave k) (wave (k + 1))) j, sum_five]
  change term 0 1 + (term 1 (-goldenRatio) +
    (term (-goldenRatio) goldenRatio + (term goldenRatio (-1) + term (-1) 0))) = _
  unfold term
  linear_combination 2 * goldenRatio * b * s * t * goldenRatio_sq

private lemma average (a b s : Fin 5 → ℝ) (h : ∀ x, 0 ≤ form a b x x) :
    0 ≤ ∑ j, (a j * s j ^ 2 - goldenRatio * b j * s j * s (j + 1)) := by
  let x (l j : Fin 5) := s j * wave (l + j)
  have e : 0 ≤ ∑ l, form a b (x l) (x l) :=
    Finset.sum_nonneg fun l _ => h (x l)
  unfold form at e
  rw [Finset.sum_comm] at e
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2 + 2 * goldenRatio ^ 2 by positivity)
  rw [Finset.mul_sum]
  exact e.trans_eq (Finset.sum_congr rfl fun j _ => average_term _ _ _ _ j)

-- Partition the fifteen indices into the three orbits of addition by 3.
private def orbit (r : Fin 3) (j : Fin 5) : Fin 15 :=
  ⟨r.val + 3 * j.val, by omega⟩

private def partition : Fin 3 × Fin 5 ≃ Fin 15 where
  toFun p := orbit p.1 p.2
  invFun i := (⟨i.val % 3, by omega⟩, ⟨i.val / 3, by omega⟩)
  left_inv := by intro p; ext <;> simp only [orbit] <;> omega
  right_inv := by intro i; ext; simp only [orbit]; omega

private lemma test_bound {t : Fin 15 → ℝ} (ht : ∀ i, goldenRatio ≤ t i)
    {y : Fin 15 → ℝ × ℝ} (h₁ : ∀ i, D (y i) (y (i + 1)) = t i)
    (h₂ : ∀ i, D (y i) (y (i + 2)) = 1) (s : Fin 15 → ℝ) :
    0 ≤ ∑ i, (diag t i * s i ^ 2 - goldenRatio * weight t i * s i * s (i + 3)) := by
  have next : ∀ r j, orbit r (j + 1) = orbit r j + 3 := by decide
  have prev : ∀ r j, orbit r (j - 1) = orbit r j - 3 := by decide
  rw [← Equiv.sum_comp partition, Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro r _
  have h := average (diag t ∘ orbit r) (weight t ∘ orbit r) (s ∘ orbit r)
    (form_nonneg _ _ (y ∘ orbit r) (fun _ => diag_pos ht _) (fun _ => w_pos ht _)
      (by
        intro j
        simp only [Function.comp_apply, next]
        exact step_det ht h₁ h₂ _)
      (by
        intro v j
        simp only [H, Function.comp_apply, prev, next]
        exact recurrence ht h₁ h₂ v _))
  simp only [Function.comp_apply, next] at h
  exact h

-- The minimum of the two adjacent determinants controls both ratios.
private noncomputable def amp (t : Fin 15 → ℝ) (i : Fin 15) :=
  min (t (i - 1)) (t i)

private noncomputable def L (t : Fin 15 → ℝ) (i : Fin 15) := amp t i / t (i - 1)
private noncomputable def R (t : Fin 15 → ℝ) (i : Fin 15) := amp t i / t i

private noncomputable def energy (t : Fin 15 → ℝ) (i : Fin 15) :=
  weight t i * (goldenRatio * amp t i * amp t (i + 3) -
    amp t i ^ 2 / t i - amp t (i + 3) ^ 2 / t (i + 2))

private lemma ratio_bound {u v : ℝ} (hu : u ≤ 1 / goldenRatio) (hv : v ≤ 1 / goldenRatio) :
    1 - u * v ≤ goldenRatio * (goldenRatio - u - v) := by
  have e : 1 / goldenRatio = goldenRatio - 1 := by
    rw [div_eq_iff goldenRatio_pos.ne']
    linarith only [goldenRatio_sq]
  have a : 1 ≤ goldenRatio - u := by linarith only [hu, e]
  have b : 1 ≤ goldenRatio - v := by linarith only [hv, e]
  linarith only [one_le_mul_of_one_le_of_one_le a b, goldenRatio_sq]

private lemma edge_bound {a b m s t : ℝ} (hs : goldenRatio ≤ s) (ht : goldenRatio ≤ t)
    (ha : s ≤ a) (hb : t ≤ b) (hm : goldenRatio ≤ m) :
    s / a * (t / b) * (m / goldenRatio) ≤
      m / (a * b - 1) * (goldenRatio * s * t - s ^ 2 / a - t ^ 2 / b) := by
  have hp := goldenRatio_pos
  have sp := hp.trans_le hs
  have tp := hp.trans_le ht
  have ap := sp.trans_le ha
  have bp := tp.trans_le hb
  have mp := hp.trans_le hm
  have gp := gap (hs.trans ha) (ht.trans hb)
  let u := s / a / t
  let v := t / b / s
  have hu : u ≤ 1 / goldenRatio :=
    div_le_div₀ zero_le_one ((div_le_one ap).mpr ha) hp ht
  have hv : v ≤ 1 / goldenRatio :=
    div_le_div₀ zero_le_one ((div_le_one bp).mpr hb) hp hs
  let k := m * s * t / ((a * b - 1) * goldenRatio)
  have kp : 0 < k := by unfold k; positivity
  calc
    _ = k * (1 - u * v) := by
      unfold k u v
      field_simp
    _ ≤ k * (goldenRatio * (goldenRatio - u - v)) :=
      mul_le_mul_of_nonneg_left (ratio_bound hu hv) kp.le
    _ = _ := by
      unfold k u v
      field_simp

section
variable {t : Fin 15 → ℝ} (ht : ∀ i, goldenRatio ≤ t i)
include ht

private lemma amp_bound (i : Fin 15) : goldenRatio ≤ amp t i := le_min (ht _) (ht _)

private lemma ratios (i : Fin 15) : L t i ≤ 1 ∧ R t i ≤ 1 ∧ L t i * R t i = L t i + R t i - 1 := by
  refine ⟨(div_le_one (t_pos ht _)).mpr (min_le_left _ _),
    (div_le_one (t_pos ht _)).mpr (min_le_right _ _), ?_⟩
  unfold L R amp
  rcases le_total (t (i - 1)) (t i) with h | h
  · rw [min_eq_left h, div_self (t_pos ht _).ne']
    ring
  · rw [min_eq_right h, div_self (t_pos ht _).ne']
    ring

private lemma energy_bound (i : Fin 15) :
    R t i * L t (i + 3) * (t (i + 1) / goldenRatio) ≤ energy t i := by
  have e := edge_bound (amp_bound ht i) (amp_bound ht (i + 3))
    (show amp t i ≤ t i from min_le_right _ _)
    (show amp t (i + 3) ≤ t (i + 3 - 1) from min_le_left _ _) (ht (i + 1))
  unfold R L energy weight
  rw [show i + 3 - 1 = i + 2 by omega] at e ⊢
  exact e

private lemma cross_bound :
    ∑ i, L t i * R t i ≤ ∑ i, R t i * L t (i + 3) := by
  calc
    _ = ∑ i, (L t i * R t i + L t (i + 3) - L t i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, shift (L t) 3, add_sub_cancel_right]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have e := mul_nonneg (sub_nonneg.mpr (ratios ht i).2.1)
        (sub_nonneg.mpr (ratios ht (i + 3)).1)
      linarith only [e, (ratios ht i).2.2]

end

private lemma energy_sum {t : Fin 15 → ℝ} (ht : ∀ i, goldenRatio ≤ t i)
    {y : Fin 15 → ℝ × ℝ} (h₁ : ∀ i, D (y i) (y (i + 1)) = t i)
    (h₂ : ∀ i, D (y i) (y (i + 2)) = 1) :
    ∑ i, energy t i ≤ ∑ i, L t i * R t i := by
  let incoming (i : Fin 15) := weight t (i - 3) / t (i - 1) * amp t i ^ 2
  apply sub_nonneg.mp
  calc
    0 ≤ _ := test_bound ht h₁ h₂ (amp t)
    _ = ∑ i, (L t i * R t i - energy t i + (incoming i - incoming (i + 3))) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold L R energy diag incoming
      rw [add_sub_cancel_right, show i + 3 - 1 = i + 2 by omega]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        shift incoming 3, sub_self, add_zero]

private lemma rigidity (y : Fin 15 → ℝ × ℝ)
    (near : ∀ i, D (y i) (y (i + 2)) = 1)
    (lower : ∀ i, goldenRatio ≤ D (y i) (y (i + 1))) :
    ∀ i, D (y i) (y (i + 1)) = goldenRatio := by
  let t (i : Fin 15) := D (y i) (y (i + 1))
  have ht : ∀ i, goldenRatio ≤ t i := lower
  let cross (i : Fin 15) := R t i * L t (i + 3)
  have cp (i) : 0 < cross i :=
    mul_pos (div_pos (goldenRatio_pos.trans_le (amp_bound ht i)) (t_pos ht _))
      (div_pos (goldenRatio_pos.trans_le (amp_bound ht (i + 3))) (t_pos ht _))
  have upper : ∑ i, energy t i ≤ ∑ i, cross i :=
    (energy_sum ht (y := y) (fun _ => rfl) near).trans (cross_bound ht)
  have le (i) : cross i ≤ energy t i :=
    (le_mul_of_one_le_right (cp i).le ((one_le_div goldenRatio_pos).mpr (ht (i + 1)))).trans
      (energy_bound ht i)
  -- Equality of the sums forces equality at every edge.
  have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => le i)).mp
    (le_antisymm (Finset.sum_le_sum fun i _ => le i) upper)
  intro i
  apply le_antisymm _ (ht i)
  by_contra! h
  have hrat : 1 < t (i - 1 + 1) / goldenRatio := by
    rw [sub_add_cancel]
    exact (one_lt_div goldenRatio_pos).mpr h
  have strict : cross (i - 1) < energy t (i - 1) :=
    (lt_mul_of_one_lt_right (cp (i - 1)) hrat).trans_le (energy_bound ht _)
  exact strict.ne (eq _ (Finset.mem_univ _))

end Fifteen

open Fifteen

theorem OMA.solution : OMA.R_mo_311964_R1.H3 := by
  intro A hA
  obtain ⟨hn, e, he, least⟩ := hA
  have best := least reg15 reg_near _ reg_max
  have near (i) : D (starCols A i) (starCols A (i + 2)) = 1 := by
    rw [star_near]
    exact hn _ (near_mem i)
  have lower (i) : goldenRatio ≤ D (starCols A i) (starCols A (i + 1)) := by
    have h : pluckerCoordinate A (chord i 1) ≤ -goldenRatio :=
      (he.2 ⟨_, far_mem i, rfl⟩).trans best
    rw [star_far]
    exact le_neg.mpr h
  refine ⟨-goldenRatio, ?_⟩
  intro p hp
  obtain ⟨i, rfl⟩ := far_cover p hp
  have eq := rigidity (starCols A) near lower i
  rw [star_far] at eq
  exact neg_eq_iff_eq_neg.mp eq

