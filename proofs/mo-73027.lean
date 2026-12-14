import OMAStatements.S_mo_73027
import Mathlib

namespace OMA.P_mo_73027

open Matrix

private lemma dotProduct_fin3 (x y : Fin 3 → ℝ) :
    dotProduct x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma cauchy_schwarz_fin3 (x y : Fin 3 → ℝ) :
    (dotProduct x y) ^ 2 ≤ dotProduct x x * dotProduct y y := by
  rw [dotProduct_fin3, dotProduct_fin3, dotProduct_fin3]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
    sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

private lemma so3_from_e0 (w : Fin 3 → ℝ) (hw : dotProduct w w = 1) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R.mulVec ![1, 0, 0] = w := by
  rw [dotProduct_fin3] at hw
  by_cases h12 : w 1 ^ 2 + w 2 ^ 2 = 0
  · have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    have hw0 : w 0 = 1 ∨ w 0 = -1 := sq_eq_one_iff.mp (by nlinarith)
    rcases hw0 with h0 | h0
    · refine ⟨1, one_mem _, ?_⟩
      ext i; fin_cases i <;> simp [h0, hw1, hw2]
    · refine ⟨!![-1, 0, 0; 0, -1, 0; 0, 0, 1], ?_, ?_⟩
      · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
        constructor
        · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
        · simp [Matrix.det_fin_three]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, hw1, hw2]
  · have hpos : 0 < w 1 ^ 2 + w 2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h12)
    set r : ℝ := Real.sqrt (w 1 ^ 2 + w 2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    have hnorm : w 0 ^ 2 + r ^ 2 = 1 := by linarith
    let R : Matrix (Fin 3) (Fin 3) ℝ :=
      !![w 0, 0, r;
         w 1, -w 2 / r, -w 0 * w 1 / r;
         w 2, w 1 / r, -w 0 * w 2 / r]
    refine ⟨R, ?_, ?_⟩
    · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [R, Matrix.mul_apply, Fin.sum_univ_three]
        · linarith
        · field_simp; ring
        · field_simp; rw [hr_sq]; ring
        · field_simp; ring
        · field_simp; linarith
        · field_simp; ring
        · field_simp; rw [hr_sq]; ring
        · field_simp; ring
        · field_simp; nlinarith
      · simp only [R, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        field_simp
        nlinarith
    · ext i
      fin_cases i <;>
        simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma so3_transitive (u v : Fin 3 → ℝ)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R.mulVec u = v := by
  obtain ⟨Ru, hRu, hRue⟩ := so3_from_e0 u hu
  obtain ⟨Rv, hRv, hRve⟩ := so3_from_e0 v hv
  have h1 : Ruᵀ * Ru = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hRu.1
  have hRuT : Ruᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hRu ⊢
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose, Matrix.det_transpose]
    exact ⟨h1, hRu.2⟩
  refine ⟨Rv * Ruᵀ, mul_mem hRv hRuT, ?_⟩
  rw [← hRue, Matrix.mulVec_mulVec, Matrix.mul_assoc, h1, mul_one, hRve]

private lemma so3_dotProduct (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    dotProduct (R.mulVec x) (R.mulVec y) = dotProduct x y := by
  have h1 : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1
  calc dotProduct (R.mulVec x) (R.mulVec y)
      = dotProduct (R.mulVec x ᵥ* R) y := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (Rᵀ.mulVec (R.mulVec x)) y := by rw [Matrix.mulVec_transpose]
    _ = dotProduct ((Rᵀ * R).mulVec x) y := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct x y := by rw [h1, Matrix.one_mulVec]

private lemma cap_disjoint (u v p : Fin 3 → ℝ) (D : ℝ)
    (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) (hp : dotProduct p p = 1)
    (hD0 : 0 ≤ D) (hDpi : D ≤ Real.pi)
    (huv : dotProduct u v ≤ Real.cos D)
    (hup : Real.cos (D / 2) < dotProduct u p)
    (hvp : Real.cos (D / 2) < dotProduct v p) : False := by
  have hcos_nonneg : 0 ≤ Real.cos (D / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsum_gt : 2 * Real.cos (D / 2) < dotProduct (u + v) p := by
    rw [add_dotProduct]
    linarith
  have hcs := cauchy_schwarz_fin3 (u + v) p
  rw [hp, mul_one] at hcs
  have hnorm_uv : dotProduct (u + v) (u + v) = 2 + 2 * dotProduct u v := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hu, hv, dotProduct_comm v u]
    ring
  have hcosD : Real.cos D = 2 * Real.cos (D / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (D / 2)
    have h2 : 2 * (D / 2) = D := by ring
    rw [h2] at this
    exact this
  nlinarith

private lemma cos_le_cos_of_angle_in_band (α θ : ℝ)
    (hα0 : 0 ≤ α) (hθ1 : α ≤ θ) (hθ2 : θ ≤ 2 * Real.pi - α) :
    Real.cos θ ≤ Real.cos α := by
  by_cases h : θ ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hα0 h hθ1
  · push Not at h
    have h2 : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
      rw [Real.cos_two_pi_sub]
    rw [h2]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith) (by linarith)

private lemma abs_cos_le_cos_of_band (α θ : ℝ)
    (hα0 : 0 ≤ α)
    (hband : (α ≤ θ ∧ θ ≤ Real.pi - α) ∨ (Real.pi + α ≤ θ ∧ θ ≤ 2 * Real.pi - α)) :
    |Real.cos θ| ≤ Real.cos α := by
  rw [abs_le]
  rcases hband with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · have hpi : -Real.cos α = Real.cos (Real.pi - α) := by rw [Real.cos_pi_sub]
      rw [hpi]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith) h1
  · have h2pi : Real.cos θ = Real.cos (2 * Real.pi - θ) := by rw [Real.cos_two_pi_sub]
    rw [h2pi]
    constructor
    · have hpi : -Real.cos α = Real.cos (Real.pi - α) := by rw [Real.cos_pi_sub]
      rw [hpi]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hα0 (by linarith) (by linarith)

private def meridianIdx (n : ℕ) (idx : ℕ) : ℕ :=
  if Even n then
    if idx < n / 2 - 1 then idx + 1 else idx + 2
  else
    if idx < (n - 3) / 2 then idx + 1 else idx + 3

private lemma meridianIdx_lt (n idx : ℕ) (hn : 2 ≤ n)
    (hidx : idx < (if Even n then 2 * n - 2 else 2 * n - 3) - n) :
    meridianIdx n idx < n := by
  unfold meridianIdx
  split_ifs at hidx ⊢ <;> omega

private lemma meridianIdx_strictMono (n i j : ℕ) (h : i < j) :
    meridianIdx n i < meridianIdx n j := by
  unfold meridianIdx
  split_ifs <;> omega

private lemma meridianIdx_band (n idx : ℕ) (hn : 2 ≤ n)
    (hidx : idx < (if Even n then 2 * n - 2 else 2 * n - 3) - n) :
    4 ≤ n ∧
    ((1 ≤ meridianIdx n idx ∧ 2 * meridianIdx n idx + 2 ≤ n) ∨
     (n + 2 ≤ 2 * meridianIdx n idx ∧ meridianIdx n idx + 1 ≤ n)) := by
  unfold meridianIdx
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at hidx ⊢
    obtain ⟨m, rfl⟩ := he
    split_ifs <;> omega
  · simp only [he, ↓reduceIte] at hidx ⊢
    have hodd : n % 2 = 1 := by
      rcases Nat.even_or_odd n with h | ⟨m, rfl⟩
      · exact absurd h he
      · omega
    split_ifs <;> omega

private noncomputable def center (n : ℕ) (i : Fin (if Even n then 2 * n - 2 else 2 * n - 3)) :
    Fin 3 → ℝ :=
  if i.val < n then
    ![Real.cos (2 * Real.pi * (i.val : ℝ) / n), Real.sin (2 * Real.pi * (i.val : ℝ) / n), 0]
  else
    let j := meridianIdx n (i.val - n)
    ![Real.cos (2 * Real.pi * (j : ℝ) / n), 0, Real.sin (2 * Real.pi * (j : ℝ) / n)]

private lemma center_unit (n : ℕ) (i : Fin (if Even n then 2 * n - 2 else 2 * n - 3)) :
    dotProduct (center n i) (center n i) = 1 := by
  by_cases h1 : i.val < n
  · simp only [center, h1, ↓reduceIte, dotProduct_fin3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    have h := Real.cos_sq_add_sin_sq (2 * Real.pi * (i.val : ℝ) / n)
    linarith
  · simp only [center, h1, ↓reduceIte, dotProduct_fin3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    have h := Real.cos_sq_add_sin_sq (2 * Real.pi * (meridianIdx n (i.val - n) : ℝ) / n)
    linarith

private lemma same_circle_dot_le (n a b : ℕ) (hn : 2 ≤ n) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    Real.cos (2 * Real.pi * (a : ℝ) / n) * Real.cos (2 * Real.pi * (b : ℝ) / n) +
    Real.sin (2 * Real.pi * (a : ℝ) / n) * Real.sin (2 * Real.pi * (b : ℝ) / n) ≤
      Real.cos (2 * Real.pi / n) := by
  have hsub := Real.cos_sub (2 * Real.pi * (a : ℝ) / n) (2 * Real.pi * (b : ℝ) / n)
  rw [← hsub]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα0 : 0 ≤ 2 * Real.pi / n := by positivity
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hcos_neg : Real.cos (2 * Real.pi * (a : ℝ) / n - 2 * Real.pi * (b : ℝ) / n) =
        Real.cos (2 * Real.pi * ((b - a : ℕ) : ℝ) / n) := by
      rw [← Real.cos_neg]
      congr 1
      rw [Nat.cast_sub (le_of_lt hlt)]
      ring
    rw [hcos_neg]
    apply cos_le_cos_of_angle_in_band (2 * Real.pi / n) _ hα0
    · have h1 : (1 : ℝ) ≤ (b - a : ℕ) := by exact_mod_cast (show 1 ≤ b - a by omega)
      rw [div_le_div_iff_of_pos_right hn_pos]
      nlinarith
    · have h2 : ((b - a : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have : b - a + 1 ≤ n := by omega
        have : ((b - a + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this
        linarith
      have hrew : 2 * Real.pi - 2 * Real.pi / n = 2 * Real.pi * ((n : ℝ) - 1) / n := by
        field_simp
      rw [hrew, div_le_div_iff_of_pos_right hn_pos]
      nlinarith
  · have hcos_eq : Real.cos (2 * Real.pi * (a : ℝ) / n - 2 * Real.pi * (b : ℝ) / n) =
        Real.cos (2 * Real.pi * ((a - b : ℕ) : ℝ) / n) := by
      congr 1
      rw [Nat.cast_sub (le_of_lt hgt)]
      ring
    rw [hcos_eq]
    apply cos_le_cos_of_angle_in_band (2 * Real.pi / n) _ hα0
    · have h1 : (1 : ℝ) ≤ (a - b : ℕ) := by exact_mod_cast (show 1 ≤ a - b by omega)
      rw [div_le_div_iff_of_pos_right hn_pos]
      nlinarith
    · have h2 : ((a - b : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have : a - b + 1 ≤ n := by omega
        have : ((a - b + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this
        linarith
      have hrew : 2 * Real.pi - 2 * Real.pi / n = 2 * Real.pi * ((n : ℝ) - 1) / n := by
        field_simp
      rw [hrew, div_le_div_iff_of_pos_right hn_pos]
      nlinarith

private lemma cross_circle_dot_le (n k idx : ℕ) (hn : 2 ≤ n)
    (hidx : idx < (if Even n then 2 * n - 2 else 2 * n - 3) - n) :
    Real.cos (2 * Real.pi * (k : ℝ) / n) *
    Real.cos (2 * Real.pi * (meridianIdx n idx : ℝ) / n) ≤
      Real.cos (2 * Real.pi / n) := by
  have ⟨_, hband⟩ := meridianIdx_band n idx hn hidx
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα0 : 0 ≤ 2 * Real.pi / n := by positivity
  set j := meridianIdx n idx
  have habs_j : |Real.cos (2 * Real.pi * (j : ℝ) / n)| ≤ Real.cos (2 * Real.pi / n) := by
    apply abs_cos_le_cos_of_band (2 * Real.pi / n) _ hα0
    rcases hband with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      constructor
      · have h1r : (1 : ℝ) ≤ j := by exact_mod_cast h1
        rw [div_le_div_iff_of_pos_right hn_pos]
        nlinarith
      · have h2r : 2 * (j : ℝ) + 2 ≤ n := by exact_mod_cast h2
        rw [le_sub_iff_add_le]
        have hrew : 2 * Real.pi * (j : ℝ) / n + 2 * Real.pi / n =
            Real.pi * (2 * (j : ℝ) + 2) / n := by ring
        rw [hrew, div_le_iff₀ hn_pos]
        nlinarith
    · right
      constructor
      · have h1r : (n : ℝ) + 2 ≤ 2 * (j : ℝ) := by exact_mod_cast h1
        have : Real.pi + 2 * Real.pi / n = Real.pi * ((n : ℝ) + 2) / n := by field_simp
        rw [this, div_le_div_iff_of_pos_right hn_pos]
        nlinarith
      · have h2r : (j : ℝ) + 1 ≤ n := by exact_mod_cast h2
        have : 2 * Real.pi - 2 * Real.pi / n = 2 * Real.pi * ((n : ℝ) - 1) / n := by field_simp
        rw [this, div_le_div_iff_of_pos_right hn_pos]
        nlinarith
  calc Real.cos (2 * Real.pi * (k : ℝ) / n) * Real.cos (2 * Real.pi * (j : ℝ) / n)
      ≤ |Real.cos (2 * Real.pi * (k : ℝ) / n) * Real.cos (2 * Real.pi * (j : ℝ) / n)| :=
        le_abs_self _
    _ = |Real.cos (2 * Real.pi * (k : ℝ) / n)| * |Real.cos (2 * Real.pi * (j : ℝ) / n)| :=
        abs_mul _ _
    _ ≤ 1 * |Real.cos (2 * Real.pi * (j : ℝ) / n)| :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |Real.cos (2 * Real.pi * (j : ℝ) / n)| := one_mul _
    _ ≤ Real.cos (2 * Real.pi / n) := habs_j

private lemma center_dot_le (n : ℕ) (hn : 2 ≤ n)
    (i₁ i₂ : Fin (if Even n then 2 * n - 2 else 2 * n - 3)) (hne : i₁ ≠ i₂) :
    dotProduct (center n i₁) (center n i₂) ≤ Real.cos (2 * Real.pi / n) := by
  have hval_ne : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
  by_cases h1 : i₁.val < n <;> by_cases h2 : i₂.val < n
  · simp only [center, h1, h2, ↓reduceIte, dotProduct_fin3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      mul_zero, add_zero]
    exact same_circle_dot_le n i₁.val i₂.val hn h1 h2 hval_ne
  · simp only [center, h1, h2, ↓reduceIte, dotProduct_fin3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      mul_zero, zero_mul, add_zero]
    exact cross_circle_dot_le n i₁.val (i₂.val - n) hn (by omega)
  · simp only [center, h1, h2, ↓reduceIte, dotProduct_fin3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      mul_zero, zero_mul, add_zero]
    rw [mul_comm]
    exact cross_circle_dot_le n i₂.val (i₁.val - n) hn (by omega)
  · simp only [center, h1, h2, ↓reduceIte, dotProduct_fin3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      mul_zero, add_zero]
    have hidx1 : i₁.val - n < (if Even n then 2 * n - 2 else 2 * n - 3) - n := by omega
    have hidx2 : i₂.val - n < (if Even n then 2 * n - 2 else 2 * n - 3) - n := by omega
    have hne_idx : i₁.val - n ≠ i₂.val - n := by omega
    have hne_j : meridianIdx n (i₁.val - n) ≠ meridianIdx n (i₂.val - n) := by
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact ne_of_lt (meridianIdx_strictMono n _ _ hlt)
      · exact ne_of_gt (meridianIdx_strictMono n _ _ hgt)
    exact same_circle_dot_le n _ _ hn
      (meridianIdx_lt n _ hn hidx1) (meridianIdx_lt n _ hn hidx2) hne_j

end OMA.P_mo_73027

theorem OMA.solution : type_of% @OMA.S_mo_73027.main := by
  intro n hn D hD0 hDn C hC ⟨v, hv, hcap⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2pin_le_pi : 2 * Real.pi / n ≤ Real.pi := by
    rw [div_le_iff₀ hn_pos]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hDpi : D ≤ Real.pi := le_trans hDn h2pin_le_pi
  have hcos_le : Real.cos (2 * Real.pi / n) ≤ Real.cos D :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hD0) h2pin_le_pi hDn
  have hR_ex : ∀ i : Fin (if Even n then 2 * n - 2 else 2 * n - 3),
      ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        R.mulVec v = OMA.P_mo_73027.center n i :=
    fun i => OMA.P_mo_73027.so3_transitive v (OMA.P_mo_73027.center n i)
      hv (OMA.P_mo_73027.center_unit n i)
  choose R hR_so3 hR_map using hR_ex
  refine ⟨R, ?_, hR_so3, ?_⟩
  · intro i j hij
    by_contra hne
    have hdot := le_trans (OMA.P_mo_73027.center_dot_le n hn i j hne) hcos_le
    have hsame : OMA.P_mo_73027.center n i = OMA.P_mo_73027.center n j := by
      rw [← hR_map i, ← hR_map j, hij]
    rw [hsame, OMA.P_mo_73027.center_unit] at hdot
    have hlt : Real.cos D < 1 := by
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
        ⟨le_of_lt hD0, hDpi⟩ hD0
      simpa using this
    linarith
  · intro i j hne
    rw [Set.disjoint_left]
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
    have hx_unit : dotProduct ((R i).mulVec p) ((R i).mulVec p) = 1 := by
      rw [OMA.P_mo_73027.so3_dotProduct (R i) (hR_so3 i), hC p hp]
    have h1 : Real.cos (D / 2) < dotProduct (OMA.P_mo_73027.center n i) ((R i).mulVec p) := by
      rw [← hR_map i, OMA.P_mo_73027.so3_dotProduct (R i) (hR_so3 i)]
      exact hcap p hp
    have h2 : Real.cos (D / 2) < dotProduct (OMA.P_mo_73027.center n j) ((R i).mulVec p) := by
      rw [← hEq, ← hR_map j, OMA.P_mo_73027.so3_dotProduct (R j) (hR_so3 j)]
      exact hcap q hq
    exact OMA.P_mo_73027.cap_disjoint (OMA.P_mo_73027.center n i) (OMA.P_mo_73027.center n j)
      ((R i).mulVec p) D (OMA.P_mo_73027.center_unit n i) (OMA.P_mo_73027.center_unit n j)
      hx_unit (le_of_lt hD0) hDpi
      (le_trans (OMA.P_mo_73027.center_dot_le n hn i j hne) hcos_le) h1 h2
