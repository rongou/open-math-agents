import FormalConjectures.ErdosProblems.«1129»

/-! The Lebesgue constant of three nodes is minimized uniquely by equal gaps. -/

open Erdos1129

theorem OMA.solution : type_of% @Erdos1129.erdos_1129.variants.three_nodes := by
  let l₀ (x : Fin 3 → ℝ) (t : ℝ) := (t - x 1) * (t - x 2) / ((x 0 - x 1) * (x 0 - x 2))
  let l₁ (x : Fin 3 → ℝ) (t : ℝ) := (t - x 0) * (t - x 2) / ((x 1 - x 0) * (x 1 - x 2))
  let l₂ (x : Fin 3 → ℝ) (t : ℝ) := (t - x 0) * (t - x 1) / ((x 2 - x 0) * (x 2 - x 1))
  have H (x : Fin 3 → ℝ) (t : ℝ) : lebesgueFunction x t =
      |l₀ x t| + |l₁ x t| + |l₂ x t| := by
    rw [lebesgueFunction_eq, Fin.sum_univ_three,
      show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
      show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
      show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp only [l₀, l₁, l₂, div_mul_div_comm]
  have I (x : Fin 3 → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      lebesgueFunction x t ≤ lebesgueConstant x :=
    le_csSup (isCompact_Icc.image (by unfold lebesgueFunction; fun_prop)).bddAbove ⟨t, ht, rfl⟩
  have g (x : Fin 3 → ℝ) (hx : IsNodeSet x) :
      1 + (x 1 - x 0) ^ 2 / (2 * ((x 1 - x 0) + (x 2 - x 1)) * (x 2 - x 1)) ≤ lebesgueConstant x ∧
      1 + (x 2 - x 1) ^ 2 / (2 * ((x 2 - x 1) + (x 1 - x 0)) * (x 1 - x 0)) ≤ lebesgueConstant x := by
    have a : x 0 < x 1 := hx.1 (by decide)
    have b : x 1 < x 2 := hx.1 (by decide)
    have d {p q : ℝ} (h : p < q) : p - q ≠ 0 ∧ q - p ≠ 0 := ⟨sub_ne_zero.2 h.ne, sub_ne_zero.2 h.ne'⟩
    obtain ⟨_, _⟩ := d a; obtain ⟨_, _⟩ := d b; obtain ⟨_, _⟩ := d (a.trans b)
    have m : x 1 - x 0 + (x 2 - x 1) ≠ 0 := by linarith
    have n : x 2 - x 1 + (x 1 - x 0) ≠ 0 := by linarith
    have ⟨p, q⟩ := hx.2 0; have ⟨r, s⟩ := hx.2 1; have ⟨t, u⟩ := hx.2 2
    refine ⟨le_trans ?_ (I x (t := (x 0 + x 1) / 2) ⟨by linarith, by linarith⟩),
            le_trans ?_ (I x (t := (x 1 + x 2) / 2) ⟨by linarith, by linarith⟩)⟩
    · rw [H]; set t := (x 0 + x 1) / 2
      have e : 1 + (x 1 - x 0) ^ 2 / (2 * (x 1 - x 0 + (x 2 - x 1)) * (x 2 - x 1)) =
          l₀ x t + l₁ x t - l₂ x t := by
        dsimp [t, l₀, l₁, l₂]; field_simp; ring
      linarith [le_abs_self (l₀ x t), le_abs_self (l₁ x t), neg_le_abs (l₂ x t)]
    · rw [H]; set t := (x 1 + x 2) / 2
      have e : 1 + (x 2 - x 1) ^ 2 / (2 * (x 2 - x 1 + (x 1 - x 0)) * (x 1 - x 0)) =
          -l₀ x t + l₁ x t + l₂ x t := by
        dsimp [t, l₀, l₁, l₂]; field_simp; ring
      linarith [neg_le_abs (l₀ x t), le_abs_self (l₁ x t), le_abs_self (l₂ x t)]
  have k (u v : ℝ) (a : 0 < u) (b : 0 < v) :
      (1 + u ^ 2 / (2 * (u + v) * v) ≤ 5 / 4 → u ≤ v) ∧ (v ≤ u → 5 / 4 ≤ 1 + u ^ 2 / (2 * (u + v) * v)) := by
    have e : 1 + u ^ 2 / (2 * (u + v) * v) - 5 / 4 = (u - v) * (2 * u + v) / (4 * (u + v) * v) := by
      field_simp [b.ne', (add_pos a b).ne']; ring
    constructor
    · intro h; rw [← sub_nonpos, e, div_le_iff₀ (by positivity)] at h; nlinarith
    · intro h; rw [← sub_nonneg, e, le_div_iff₀ (by positivity)]; nlinarith
  have f (t : ℝ) : lebesgueFunction (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) t =
      |t * (t - 1) / 2| + |1 - t ^ 2| + |t * (t + 1) / 2| := by
    rw [H]; simp only [l₀, l₁, l₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    congr 1; · congr 1 <;> congr 1 <;> ring
    · congr 1; ring
  have c : lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 := by
    refine le_antisymm (csSup_le ⟨_, 0, by norm_num, rfl⟩ ?_)
      ((by rw [f]; norm_num : 5 / 4 = lebesgueFunction _ (1 / 2)).trans_le (I _ (by norm_num)))
    rintro _ ⟨t, ⟨a, b⟩, rfl⟩
    have e : 0 ≤ 1 - t ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 b) (show (0 : ℝ) ≤ 1 + t by linarith)]
    rw [f, abs_of_nonneg e]
    by_cases h : t ≤ 0
    · rw [abs_of_nonneg (by nlinarith), abs_of_nonpos (by nlinarith)]
      nlinarith [sq_nonneg (t + 1 / 2)]
    · rw [abs_of_nonpos (by nlinarith), abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (t - 1 / 2)]
  have K : IsCanonical (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) :=
    ⟨⟨fun i j hij => by fin_cases i <;> fin_cases j <;> norm_num at *, fun i => by fin_cases i <;> norm_num⟩, ⟨0, rfl⟩, ⟨2, rfl⟩⟩
  have P {y : Fin 3 → ℝ} (hy : IsNodeSet y) : 0 < y 1 - y 0 ∧ 0 < y 2 - y 1 :=
    ⟨sub_pos.2 (hy.1 (by decide)), sub_pos.2 (hy.1 (by decide))⟩
  refine ⟨?_, c⟩
  ext x; change (IsCanonical x ∧ IsMinimiser x) ↔ x ∈ ({![(-1 : ℝ), 0, 1]} : Set (Fin 3 → ℝ))
  rw [Set.mem_singleton_iff]; constructor
  · rintro ⟨h, m⟩
    have a : x 0 = -1 := by
      obtain ⟨i, hi⟩ := h.2.1; exact le_antisymm (hi ▸ h.1.1.monotone (Fin.zero_le i)) (h.1.2 0).1
    have b : x 2 = 1 := by
      obtain ⟨i, hi⟩ := h.2.2; exact le_antisymm (h.1.2 2).2 (hi ▸ h.1.1.monotone (by fin_cases i <;> decide))
    have l : lebesgueConstant x ≤ 5 / 4 := c ▸ m.2 _ K.1
    obtain ⟨e, f⟩ := g x h.1
    obtain ⟨u, v⟩ := P h.1
    have := (k _ _ u v).1 (e.trans l); have := (k _ _ v u).1 (f.trans l)
    funext i; fin_cases i <;> simp [a, b] <;> linarith
  · rintro rfl; refine ⟨K, K.1, fun y hy => ?_⟩
    obtain ⟨e, f⟩ := g y hy
    obtain ⟨u, v⟩ := P hy
    rw [c]
    rcases le_total (y 1 - y 0) (y 2 - y 1) with h | h
    · exact ((k _ _ v u).2 h).trans f
    · exact ((k _ _ u v).2 h).trans e
