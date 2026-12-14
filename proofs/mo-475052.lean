import OMAStatements.S_mo_475052

open OMA.S_mo_475052

namespace OMA.P_mo_475052

/-! ## Elementary `foldl` and polynomial evaluation helpers -/

private lemma foldl_add_const {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ)
    (hf : ∀ x ∈ l, f x = 0) :
    l.foldl (fun acc x => acc + f x) init = init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [hf a (by simp), add_zero]
    exact ih init (fun x hx => hf x (by simp [hx]))

private lemma foldl_add_shift {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ) :
    l.foldl (fun acc x => acc + f x) init =
      init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a), add_assoc]

private lemma foldl_add_congr {α : Type*} (l : List α) (f g : α → ℝ) (init : ℝ)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) init = l.foldl (fun acc x => acc + g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, h a (by simp)]
    exact ih _ (fun x hx => h x (by simp [hx]))

private lemma foldl_add_add {α : Type*} (l : List α) (f g : α → ℝ) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift t (fun x => f x + g x), foldl_add_shift t f, foldl_add_shift t g, ih]
    ring

private lemma foldl_add_single (n i₀ : ℕ) (f : ℕ → ℝ) (hi₀ : i₀ < n)
    (hf : ∀ i < n, i ≠ i₀ → f i = 0) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = f i₀ := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : i₀ = m
    · subst h
      have h0 : (List.range i₀).foldl (fun acc i => acc + f i) 0 = 0 :=
        foldl_add_const _ _ _ (fun i hi => by
          rw [List.mem_range] at hi
          exact hf i (by omega) (by omega))
      rw [h0, zero_add]
    · rw [hf m (by omega) (Ne.symm h), add_zero]
      exact ih (by omega) (fun i hi hne => hf i (by omega) hne)

private lemma poly1Eval_zero_step (a : ℕ → ℝ) (t : ℝ) :
    poly1Eval 0 a t = a 0 := by
  simp [poly1Eval]

private lemma poly1Eval_succ (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    poly1Eval (d + 1) a t = poly1Eval d a t + a (d + 1) * t ^ (d + 1) := by
  unfold poly1Eval
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma poly1Eval_at_zero (d : ℕ) (a : ℕ → ℝ) :
    poly1Eval d a 0 = a 0 := by
  induction d with
  | zero => exact poly1Eval_zero_step a 0
  | succ m ih =>
    rw [poly1Eval_succ, ih, zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero]

private lemma poly1Eval_lin_comb_right (d : ℕ) (a b : ℕ → ℝ) (c₁ c₂ t : ℝ) :
    poly1Eval d (fun i => a i * c₁ + b i * c₂) t =
      poly1Eval d a t * c₁ + poly1Eval d b t * c₂ := by
  induction d with
  | zero => simp [poly1Eval_zero_step]
  | succ m ih => rw [poly1Eval_succ, poly1Eval_succ, poly1Eval_succ, ih]; ring

private lemma poly1Eval_lin_comb_left (d : ℕ) (a b : ℕ → ℝ) (c₁ c₂ t : ℝ) :
    poly1Eval d (fun i => c₁ * a i + c₂ * b i) t =
      c₁ * poly1Eval d a t + c₂ * poly1Eval d b t := by
  induction d with
  | zero => simp [poly1Eval_zero_step]
  | succ m ih => rw [poly1Eval_succ, poly1Eval_succ, poly1Eval_succ, ih]; ring

private lemma poly2Eval_at_y_zero (d : ℕ) (c : ℕ → ℕ → ℝ) (x : ℝ) :
    poly2Eval d c x 0 = poly1Eval d (fun i => c i 0) x := by
  unfold poly2Eval poly1Eval
  apply foldl_add_congr
  intro i _
  rw [foldl_add_single (d + 1) 0 _ (by omega)]
  · simp
  · intro j _ hne
    rw [zero_pow hne, mul_zero]

private lemma poly2Eval_at_x_zero (d : ℕ) (c : ℕ → ℕ → ℝ) (y : ℝ) :
    poly2Eval d c 0 y = poly1Eval d (fun j => c 0 j) y := by
  unfold poly2Eval poly1Eval
  rw [foldl_add_single (d + 1) 0 _ (by omega)]
  · apply foldl_add_congr
    intro j _
    simp
  · intro i _ hne
    apply foldl_add_const
    intro j _
    rw [zero_pow hne, mul_zero, zero_mul]

private lemma poly2Eval_at_origin (d : ℕ) (c : ℕ → ℕ → ℝ) :
    poly2Eval d c 0 0 = c 0 0 := by
  rw [poly2Eval_at_y_zero, poly1Eval_at_zero]

private lemma poly2Eval_derivX_origin (d : ℕ) (c : ℕ → ℕ → ℝ) :
    poly2Eval d (poly2DerivX d c) 0 0 = if 0 < d then c 1 0 else 0 := by
  rw [poly2Eval_at_origin]
  unfold poly2DerivX
  split_ifs <;> simp

private lemma poly2Eval_derivY_origin (d : ℕ) (c : ℕ → ℕ → ℝ) :
    poly2Eval d (poly2DerivY d c) 0 0 = if 0 < d then c 0 1 else 0 := by
  rw [poly2Eval_at_origin]
  unfold poly2DerivY
  split_ifs <;> simp

private lemma poly1Eval_shift_decomp (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    poly1Eval d a t =
      a 0 + t * (if d = 0 then 0 else poly1Eval (d - 1) (fun i => a (i + 1)) t) := by
  induction d with
  | zero =>
    simp [poly1Eval_zero_step]
  | succ m ih =>
    rw [poly1Eval_succ, ih]
    cases m with
    | zero =>
      simp [poly1Eval_zero_step]
      ring
    | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [poly1Eval_succ]
      ring

private lemma abs_pow_le_abs {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) :
    |t ^ (n + 1)| ≤ |t| := by
  rw [abs_pow, pow_succ']
  have hpow : |t| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  calc
    |t| * |t| ^ n ≤ |t| * 1 := mul_le_mul_of_nonneg_left hpow (abs_nonneg t)
    _ = |t| := mul_one _

private lemma poly1Eval_lipschitz_zero (d : ℕ) (a : ℕ → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 → |poly1Eval d a t - a 0| ≤ M * |t| := by
  induction d with
  | zero =>
    refine ⟨0, le_refl 0, fun t _ => ?_⟩
    simp [poly1Eval_zero_step]
  | succ m ih =>
    rcases ih with ⟨M, hM, hbound⟩
    refine ⟨M + |a (m + 1)|, add_nonneg hM (abs_nonneg _), fun t ht => ?_⟩
    rw [poly1Eval_succ]
    have hsplit : poly1Eval m a t + a (m + 1) * t ^ (m + 1) - a 0 =
        (poly1Eval m a t - a 0) + a (m + 1) * t ^ (m + 1) := by ring
    rw [hsplit]
    calc
      |(poly1Eval m a t - a 0) + a (m + 1) * t ^ (m + 1)|
          ≤ |poly1Eval m a t - a 0| + |a (m + 1) * t ^ (m + 1)| := abs_add_le _ _
      _ = |poly1Eval m a t - a 0| + |a (m + 1)| * |t ^ (m + 1)| := by rw [abs_mul]
      _ ≤ M * |t| + |a (m + 1)| * |t| :=
            add_le_add (hbound t ht) (mul_le_mul_of_nonneg_left (abs_pow_le_abs ht m) (abs_nonneg _))
      _ = (M + |a (m + 1)|) * |t| := by ring

private lemma poly1Eval_abs_bound (d : ℕ) (a : ℕ → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 → |poly1Eval d a t| ≤ B := by
  rcases poly1Eval_lipschitz_zero d a with ⟨M, hM, hlip⟩
  refine ⟨|a 0| + M, add_nonneg (abs_nonneg _) hM, fun t ht => ?_⟩
  have h1 : poly1Eval d a t = a 0 + (poly1Eval d a t - a 0) := by ring
  rw [h1]
  calc
    |a 0 + (poly1Eval d a t - a 0)|
        ≤ |a 0| + |poly1Eval d a t - a 0| := abs_add_le _ _
    _ ≤ |a 0| + M * |t| := add_le_add (le_refl _) (hlip t ht)
    _ ≤ |a 0| + M * 1 := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht hM)
    _ = |a 0| + M := by ring

private lemma eq_of_abs_sub_le_mul {x y C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → |x - y| ≤ C * t) : x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hden : 0 < 2 * (C + 1) := by
    have : (0 : ℝ) < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
    exact mul_pos two_pos this
  set t := min 1 (|x - y| / (2 * (C + 1)))
  have htpos : 0 < t := lt_min zero_lt_one (div_pos hpos hden)
  have htle1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ |x - y| / (2 * (C + 1)) := min_le_right _ _
  have hbound : |x - y| ≤ C * t := h t htpos htle1
  have hC1 : C * t ≤ C * (|x - y| / (2 * (C + 1))) := mul_le_mul_of_nonneg_left ht2 hC
  have hC2 : C * (|x - y| / (2 * (C + 1))) < |x - y| := by
    have hlt : C < 2 * (C + 1) := by
      have : 0 < C + 2 := add_pos_of_nonneg_of_pos hC two_pos
      have heq : 2 * (C + 1) = C + (C + 2) := by ring
      rw [heq]
      exact lt_add_of_pos_right C this
    have hmul : C * |x - y| < 2 * (C + 1) * |x - y| := mul_lt_mul_of_pos_right hlt hpos
    have hdiv : C * (|x - y| / (2 * (C + 1))) = (C * |x - y|) / (2 * (C + 1)) := by ring
    rw [hdiv, div_lt_iff₀ hden]
    calc
      C * |x - y| < 2 * (C + 1) * |x - y| := hmul
      _ = |x - y| * (2 * (C + 1)) := by ring
  exact lt_irrefl |x - y| (lt_of_le_of_lt (le_trans hbound hC1) hC2)

private lemma poly1Eval_eq_origin_of_eq_on_pos {d₁ d₂ : ℕ} {a₁ a₂ : ℕ → ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → poly1Eval d₁ a₁ t = poly1Eval d₂ a₂ t) :
    a₁ 0 = a₂ 0 := by
  rcases poly1Eval_lipschitz_zero d₁ a₁ with ⟨M₁, hM₁, h1⟩
  rcases poly1Eval_lipschitz_zero d₂ a₂ with ⟨M₂, hM₂, h2⟩
  apply eq_of_abs_sub_le_mul (add_nonneg hM₁ hM₂)
  intro t htpos htle1
  have habs : |t| = t := abs_of_pos htpos
  have ht1 : |t| ≤ 1 := by rwa [habs]
  have heq : a₁ 0 - a₂ 0 = (a₁ 0 - poly1Eval d₁ a₁ t) + (poly1Eval d₂ a₂ t - a₂ 0) := by
    rw [h t htpos htle1]; ring
  rw [heq]
  calc
    |(a₁ 0 - poly1Eval d₁ a₁ t) + (poly1Eval d₂ a₂ t - a₂ 0)|
        ≤ |a₁ 0 - poly1Eval d₁ a₁ t| + |poly1Eval d₂ a₂ t - a₂ 0| := abs_add_le _ _
    _ = |poly1Eval d₁ a₁ t - a₁ 0| + |poly1Eval d₂ a₂ t - a₂ 0| := by rw [abs_sub_comm]
    _ ≤ M₁ * |t| + M₂ * |t| := add_le_add (h1 t ht1) (h2 t ht1)
    _ = (M₁ + M₂) * t := by rw [habs]; ring

/-! ## Part 1: Friedland–Milnor elementary & affine automorphisms and shear reduction -/

private lemma part1_friedland_milnor :
    (∀ (a b c : ℝ) (d : ℕ) (p : ℕ → ℝ), a ≠ 0 → b ≠ 0 →
      let E : ℝ × ℝ → ℝ × ℝ := fun z => (a * z.1 + poly1Eval d p z.2, b * z.2 + c)
      let Einv : ℝ × ℝ → ℝ × ℝ := fun w =>
        (a⁻¹ * (w.1 - poly1Eval d p (b⁻¹ * (w.2 - c))), b⁻¹ * (w.2 - c))
      (∀ z, Einv (E z) = z) ∧ (∀ w, E (Einv w) = w) ∧ a * b ≠ 0) ∧
    (∀ (a b c d e f : ℝ), a * d - b * c ≠ 0 →
      let Δ := a * d - b * c
      let A : ℝ × ℝ → ℝ × ℝ := fun z => (a * z.1 + b * z.2 + e, c * z.1 + d * z.2 + f)
      let Ainv : ℝ × ℝ → ℝ × ℝ := fun w =>
        ((d * (w.1 - e) - b * (w.2 - f)) / Δ, (-c * (w.1 - e) + a * (w.2 - f)) / Δ)
      (∀ z, Ainv (A z) = z) ∧ (∀ w, A (Ainv w) = w)) ∧
    (∀ (d : ℕ) (q : ℕ → ℝ) (y : ℝ),
      let p := fun i => -(poly1Antideriv q i)
      1 * poly1Eval d q y + poly1Eval d (poly1Deriv p) y = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d p ha hb
    dsimp only
    refine ⟨?_, ?_, mul_ne_zero ha hb⟩
    · intro ⟨x, y⟩
      have hy : b⁻¹ * (b * y + c - c) = y := by
        calc
          b⁻¹ * (b * y + c - c) = (b⁻¹ * b) * y := by ring
          _ = 1 * y := by rw [inv_mul_cancel₀ hb]
          _ = y := one_mul y
      apply Prod.ext
      · dsimp only
        rw [hy]
        calc
          a⁻¹ * (a * x + poly1Eval d p y - poly1Eval d p y) = (a⁻¹ * a) * x := by ring
          _ = 1 * x := by rw [inv_mul_cancel₀ ha]
          _ = x := one_mul x
      · exact hy
    · intro ⟨u, v⟩
      apply Prod.ext
      · dsimp only
        calc
          a * (a⁻¹ * (u - poly1Eval d p (b⁻¹ * (v - c)))) + poly1Eval d p (b⁻¹ * (v - c))
              = (a * a⁻¹) * (u - poly1Eval d p (b⁻¹ * (v - c))) + poly1Eval d p (b⁻¹ * (v - c)) := by ring
          _ = 1 * (u - poly1Eval d p (b⁻¹ * (v - c))) + poly1Eval d p (b⁻¹ * (v - c)) := by rw [mul_inv_cancel₀ ha]
          _ = u := by ring
      · dsimp only
        calc
          b * (b⁻¹ * (v - c)) + c = (b * b⁻¹) * (v - c) + c := by ring
          _ = 1 * (v - c) + c := by rw [mul_inv_cancel₀ hb]
          _ = v := by ring
  · intro a b c d e f hΔ
    dsimp only
    constructor
    · intro ⟨x, y⟩
      apply Prod.ext
      · dsimp only
        have hnum : d * (a * x + b * y + e - e) - b * (c * x + d * y + f - f) =
            x * (a * d - b * c) := by ring
        rw [hnum, mul_div_cancel_right₀ x hΔ]
      · dsimp only
        have hnum : -c * (a * x + b * y + e - e) + a * (c * x + d * y + f - f) =
            y * (a * d - b * c) := by ring
        rw [hnum, mul_div_cancel_right₀ y hΔ]
    · intro ⟨u, v⟩
      apply Prod.ext
      · dsimp only
        have h1 : a * ((d * (u - e) - b * (v - f)) / (a * d - b * c)) +
            b * ((-c * (u - e) + a * (v - f)) / (a * d - b * c)) + e =
            ((u - e) * (a * d - b * c)) / (a * d - b * c) + e := by ring
        rw [h1, mul_div_cancel_right₀ (u - e) hΔ]
        ring
      · dsimp only
        have h2 : c * ((d * (u - e) - b * (v - f)) / (a * d - b * c)) +
            d * ((-c * (u - e) + a * (v - f)) / (a * d - b * c)) + f =
            ((v - f) * (a * d - b * c)) / (a * d - b * c) + f := by ring
        rw [h2, mul_div_cancel_right₀ (v - f) hΔ]
        ring
  · intro d q y
    dsimp only
    rw [one_mul]
    unfold poly1Eval
    rw [← foldl_add_add]
    apply foldl_add_const
    intro i _
    unfold poly1Deriv poly1Antideriv
    have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hcancel : ((i + 1 : ℕ) : ℝ) * -(q i / ((i + 1 : ℕ) : ℝ)) = -q i := by
      rw [mul_neg, mul_div_cancel₀ _ hne]
    rw [hcancel]
    ring

/-! ## Part 2: Polynomial conjugacy invariants at the origin for linear vector fields -/

private lemma part2_linear_invariants :
    ∀ (d : ℕ) (cF cG : ℕ → ℕ → ℝ) (v11 v12 v21 v22 w11 w12 w21 w22 : ℝ),
      isPolyConjugate d cF cG (linVF v11 v12 v21 v22) (linVF w11 w12 w21 w22) →
      poly2Eval d cF 0 0 = 0 → poly2Eval d cG 0 0 = 0 →
      v11 + v22 = w11 + w22 ∧ v11 * v22 - v12 * v21 = w11 * w22 - w12 * w21 := by
  intro d cF cG v11 v12 v21 v22 w11 w12 w21 w22 ⟨hdet, hconj⟩ hF0 hG0
  have hcF0 : cF 0 0 = 0 := by rwa [poly2Eval_at_origin] at hF0
  have hcG0 : cG 0 0 = 0 := by rwa [poly2Eval_at_origin] at hG0
  set Fx0 := poly2Eval d (poly2DerivX d cF) 0 0
  set Fy0 := poly2Eval d (poly2DerivY d cF) 0 0
  set Gx0 := poly2Eval d (poly2DerivX d cG) 0 0
  set Gy0 := poly2Eval d (poly2DerivY d cG) 0 0
  have hΔ : Fx0 * Gy0 - Fy0 * Gx0 ≠ 0 := hdet 0 0
  have hdpos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hFx : Fx0 = 0 := by simp [Fx0, poly2Eval_derivX_origin]
    have hFy : Fy0 = 0 := by simp [Fy0, poly2Eval_derivY_origin]
    exact hΔ (by rw [hFx, hFy]; ring)
  have hFx0_eq : Fx0 = cF 1 0 := by simp [Fx0, poly2Eval_derivX_origin, hdpos]
  have hFy0_eq : Fy0 = cF 0 1 := by simp [Fy0, poly2Eval_derivY_origin, hdpos]
  have hGx0_eq : Gx0 = cG 1 0 := by simp [Gx0, poly2Eval_derivX_origin, hdpos]
  have hGy0_eq : Gy0 = cG 0 1 := by simp [Gy0, poly2Eval_derivY_origin, hdpos]
  have hdne : d ≠ 0 := Nat.pos_iff_ne_zero.mp hdpos
  have hcol1_1 : Fx0 * v11 + Fy0 * v21 = w11 * Fx0 + w12 * Gx0 := by
    have heq := poly1Eval_eq_origin_of_eq_on_pos
      (d₁ := d) (d₂ := d - 1)
      (a₁ := fun i => poly2DerivX d cF i 0 * v11 + poly2DerivY d cF i 0 * v21)
      (a₂ := fun i => w11 * cF (i + 1) 0 + w12 * cG (i + 1) 0)
      (fun t htpos _ => by
        have htne : t ≠ 0 := ne_of_gt htpos
        have h1 := (hconj t 0).1
        dsimp only [linVF] at h1
        rw [poly2Eval_at_y_zero, poly2Eval_at_y_zero, poly2Eval_at_y_zero, poly2Eval_at_y_zero] at h1
        have hFshift : poly1Eval d (fun i => cF i 0) t =
            t * poly1Eval (d - 1) (fun i => cF (i + 1) 0) t := by
          rw [poly1Eval_shift_decomp, hcF0, zero_add, if_neg hdne]
        have hGshift : poly1Eval d (fun i => cG i 0) t =
            t * poly1Eval (d - 1) (fun i => cG (i + 1) 0) t := by
          rw [poly1Eval_shift_decomp, hcG0, zero_add, if_neg hdne]
        rw [hFshift, hGshift] at h1
        rw [poly1Eval_lin_comb_right, poly1Eval_lin_comb_left]
        apply mul_left_cancel₀ htne
        have hl : poly1Eval d (fun i => poly2DerivX d cF i 0) t * (v11 * t + v12 * 0) +
            poly1Eval d (fun i => poly2DerivY d cF i 0) t * (v21 * t + v22 * 0) =
            t * (poly1Eval d (fun i => poly2DerivX d cF i 0) t * v11 +
              poly1Eval d (fun i => poly2DerivY d cF i 0) t * v21) := by ring
        have hr : w11 * (t * poly1Eval (d - 1) (fun i => cF (i + 1) 0) t) +
            w12 * (t * poly1Eval (d - 1) (fun i => cG (i + 1) 0) t) =
            t * (w11 * poly1Eval (d - 1) (fun i => cF (i + 1) 0) t +
              w12 * poly1Eval (d - 1) (fun i => cG (i + 1) 0) t) := by ring
        rw [← hl, ← hr]
        exact h1)
    simpa only [poly2DerivX, poly2DerivY, hdpos, ↓reduceIte, zero_add, Nat.cast_one, one_mul,
      hFx0_eq, hFy0_eq, hGx0_eq] using heq
  have hcol1_2 : Gx0 * v11 + Gy0 * v21 = w21 * Fx0 + w22 * Gx0 := by
    have heq := poly1Eval_eq_origin_of_eq_on_pos
      (d₁ := d) (d₂ := d - 1)
      (a₁ := fun i => poly2DerivX d cG i 0 * v11 + poly2DerivY d cG i 0 * v21)
      (a₂ := fun i => w21 * cF (i + 1) 0 + w22 * cG (i + 1) 0)
      (fun t htpos _ => by
        have htne : t ≠ 0 := ne_of_gt htpos
        have h2 := (hconj t 0).2
        dsimp only [linVF] at h2
        rw [poly2Eval_at_y_zero, poly2Eval_at_y_zero, poly2Eval_at_y_zero, poly2Eval_at_y_zero] at h2
        have hFshift : poly1Eval d (fun i => cF i 0) t =
            t * poly1Eval (d - 1) (fun i => cF (i + 1) 0) t := by
          rw [poly1Eval_shift_decomp, hcF0, zero_add, if_neg hdne]
        have hGshift : poly1Eval d (fun i => cG i 0) t =
            t * poly1Eval (d - 1) (fun i => cG (i + 1) 0) t := by
          rw [poly1Eval_shift_decomp, hcG0, zero_add, if_neg hdne]
        rw [hFshift, hGshift] at h2
        rw [poly1Eval_lin_comb_right, poly1Eval_lin_comb_left]
        apply mul_left_cancel₀ htne
        have hl : poly1Eval d (fun i => poly2DerivX d cG i 0) t * (v11 * t + v12 * 0) +
            poly1Eval d (fun i => poly2DerivY d cG i 0) t * (v21 * t + v22 * 0) =
            t * (poly1Eval d (fun i => poly2DerivX d cG i 0) t * v11 +
              poly1Eval d (fun i => poly2DerivY d cG i 0) t * v21) := by ring
        have hr : w21 * (t * poly1Eval (d - 1) (fun i => cF (i + 1) 0) t) +
            w22 * (t * poly1Eval (d - 1) (fun i => cG (i + 1) 0) t) =
            t * (w21 * poly1Eval (d - 1) (fun i => cF (i + 1) 0) t +
              w22 * poly1Eval (d - 1) (fun i => cG (i + 1) 0) t) := by ring
        rw [← hl, ← hr]
        exact h2)
    simpa only [poly2DerivX, poly2DerivY, hdpos, ↓reduceIte, zero_add, Nat.cast_one, one_mul,
      hFx0_eq, hGx0_eq, hGy0_eq] using heq
  have hcol2_1 : Fx0 * v12 + Fy0 * v22 = w11 * Fy0 + w12 * Gy0 := by
    have heq := poly1Eval_eq_origin_of_eq_on_pos
      (d₁ := d) (d₂ := d - 1)
      (a₁ := fun j => poly2DerivX d cF 0 j * v12 + poly2DerivY d cF 0 j * v22)
      (a₂ := fun j => w11 * cF 0 (j + 1) + w12 * cG 0 (j + 1))
      (fun t htpos _ => by
        have htne : t ≠ 0 := ne_of_gt htpos
        have h1 := (hconj 0 t).1
        dsimp only [linVF] at h1
        rw [poly2Eval_at_x_zero, poly2Eval_at_x_zero, poly2Eval_at_x_zero, poly2Eval_at_x_zero] at h1
        have hFshift : poly1Eval d (fun j => cF 0 j) t =
            t * poly1Eval (d - 1) (fun j => cF 0 (j + 1)) t := by
          rw [poly1Eval_shift_decomp, hcF0, zero_add, if_neg hdne]
        have hGshift : poly1Eval d (fun j => cG 0 j) t =
            t * poly1Eval (d - 1) (fun j => cG 0 (j + 1)) t := by
          rw [poly1Eval_shift_decomp, hcG0, zero_add, if_neg hdne]
        rw [hFshift, hGshift] at h1
        rw [poly1Eval_lin_comb_right, poly1Eval_lin_comb_left]
        apply mul_left_cancel₀ htne
        have hl : poly1Eval d (fun j => poly2DerivX d cF 0 j) t * (v11 * 0 + v12 * t) +
            poly1Eval d (fun j => poly2DerivY d cF 0 j) t * (v21 * 0 + v22 * t) =
            t * (poly1Eval d (fun j => poly2DerivX d cF 0 j) t * v12 +
              poly1Eval d (fun j => poly2DerivY d cF 0 j) t * v22) := by ring
        have hr : w11 * (t * poly1Eval (d - 1) (fun j => cF 0 (j + 1)) t) +
            w12 * (t * poly1Eval (d - 1) (fun j => cG 0 (j + 1)) t) =
            t * (w11 * poly1Eval (d - 1) (fun j => cF 0 (j + 1)) t +
              w12 * poly1Eval (d - 1) (fun j => cG 0 (j + 1)) t) := by ring
        rw [← hl, ← hr]
        exact h1)
    simpa only [poly2DerivX, poly2DerivY, hdpos, ↓reduceIte, zero_add, Nat.cast_one, one_mul,
      hFx0_eq, hFy0_eq, hGy0_eq] using heq
  have hcol2_2 : Gx0 * v12 + Gy0 * v22 = w21 * Fy0 + w22 * Gy0 := by
    have heq := poly1Eval_eq_origin_of_eq_on_pos
      (d₁ := d) (d₂ := d - 1)
      (a₁ := fun j => poly2DerivX d cG 0 j * v12 + poly2DerivY d cG 0 j * v22)
      (a₂ := fun j => w21 * cF 0 (j + 1) + w22 * cG 0 (j + 1))
      (fun t htpos _ => by
        have htne : t ≠ 0 := ne_of_gt htpos
        have h2 := (hconj 0 t).2
        dsimp only [linVF] at h2
        rw [poly2Eval_at_x_zero, poly2Eval_at_x_zero, poly2Eval_at_x_zero, poly2Eval_at_x_zero] at h2
        have hFshift : poly1Eval d (fun j => cF 0 j) t =
            t * poly1Eval (d - 1) (fun j => cF 0 (j + 1)) t := by
          rw [poly1Eval_shift_decomp, hcF0, zero_add, if_neg hdne]
        have hGshift : poly1Eval d (fun j => cG 0 j) t =
            t * poly1Eval (d - 1) (fun j => cG 0 (j + 1)) t := by
          rw [poly1Eval_shift_decomp, hcG0, zero_add, if_neg hdne]
        rw [hFshift, hGshift] at h2
        rw [poly1Eval_lin_comb_right, poly1Eval_lin_comb_left]
        apply mul_left_cancel₀ htne
        have hl : poly1Eval d (fun j => poly2DerivX d cG 0 j) t * (v11 * 0 + v12 * t) +
            poly1Eval d (fun j => poly2DerivY d cG 0 j) t * (v21 * 0 + v22 * t) =
            t * (poly1Eval d (fun j => poly2DerivX d cG 0 j) t * v12 +
              poly1Eval d (fun j => poly2DerivY d cG 0 j) t * v22) := by ring
        have hr : w21 * (t * poly1Eval (d - 1) (fun j => cF 0 (j + 1)) t) +
            w22 * (t * poly1Eval (d - 1) (fun j => cG 0 (j + 1)) t) =
            t * (w21 * poly1Eval (d - 1) (fun j => cF 0 (j + 1)) t +
              w22 * poly1Eval (d - 1) (fun j => cG 0 (j + 1)) t) := by ring
        rw [← hl, ← hr]
        exact h2)
    simpa only [poly2DerivX, poly2DerivY, hdpos, ↓reduceIte, zero_add, Nat.cast_one, one_mul,
      hFy0_eq, hGx0_eq, hGy0_eq] using heq
  constructor
  · apply mul_left_cancel₀ hΔ
    have htr : (Fx0 * Gy0 - Fy0 * Gx0) * (v11 + v22) - (Fx0 * Gy0 - Fy0 * Gx0) * (w11 + w22) =
        Gy0 * ((Fx0 * v11 + Fy0 * v21) - (w11 * Fx0 + w12 * Gx0)) -
        Fy0 * ((Gx0 * v11 + Gy0 * v21) - (w21 * Fx0 + w22 * Gx0)) -
        Gx0 * ((Fx0 * v12 + Fy0 * v22) - (w11 * Fy0 + w12 * Gy0)) +
        Fx0 * ((Gx0 * v12 + Gy0 * v22) - (w21 * Fy0 + w22 * Gy0)) := by ring
    rw [hcol1_1, hcol1_2, hcol2_1, hcol2_2] at htr
    have h0 : (Fx0 * Gy0 - Fy0 * Gx0) * (v11 + v22) - (Fx0 * Gy0 - Fy0 * Gx0) * (w11 + w22) = 0 := by
      rw [htr]; ring
    exact sub_eq_zero.mp h0
  · apply mul_left_cancel₀ hΔ
    have h1 : (Fx0 * Gy0 - Fy0 * Gx0) * (v11 * v22 - v12 * v21) =
        (Fx0 * v11 + Fy0 * v21) * (Gx0 * v12 + Gy0 * v22) -
        (Fx0 * v12 + Fy0 * v22) * (Gx0 * v11 + Gy0 * v21) := by ring
    have h2 : (w11 * Fx0 + w12 * Gx0) * (w21 * Fy0 + w22 * Gy0) -
        (w11 * Fy0 + w12 * Gy0) * (w21 * Fx0 + w22 * Gx0) =
        (Fx0 * Gy0 - Fy0 * Gx0) * (w11 * w22 - w12 * w21) := by ring
    rw [h1, hcol1_1, hcol1_2, hcol2_1, hcol2_2, h2]

/-! ## Part 3: Real vs. complex splitting & uncountably many linear classes -/

private lemma part3_real_vs_complex_splitting :
    (∀ x y : ℝ,
      let uRe := x; let uIm := y
      let vRe := x; let vIm := -y
      (-y = -uIm ∧ x = uRe) ∧ (-y = vIm ∧ -x = -vRe)) ∧
    (∀ (d : ℕ) (cF cG : ℕ → ℕ → ℝ),
      ¬ isPolyConjugate d cF cG (linVF 0 (-1) 1 0) (linVF 1 0 0 (-1))) ∧
    (∀ (lam mu : ℝ), 0 < lam → 0 < mu → lam ≠ mu →
      ∀ (d : ℕ) (cF cG : ℕ → ℕ → ℝ),
        ¬ isPolyConjugate d cF cG (linVF 0 (-lam) lam 0) (linVF 0 (-mu) mu 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro d cF cG hconj
    have h0 := hconj.2 0 0
    dsimp only [linVF] at h0
    have hF0 : poly2Eval d cF 0 0 = 0 := by
      have h1 := h0.1
      have : (poly2Eval d (poly2DerivX d cF) 0 0 * (0 * 0 + -1 * 0) +
          poly2Eval d (poly2DerivY d cF) 0 0 * (1 * 0 + 0 * 0)) = 0 := by ring
      rw [this] at h1
      have h2 : 1 * poly2Eval d cF 0 0 + 0 * poly2Eval d cG 0 0 = poly2Eval d cF 0 0 := by ring
      rw [h2] at h1
      exact h1.symm
    have hG0 : poly2Eval d cG 0 0 = 0 := by
      have h1 := h0.2
      have : (poly2Eval d (poly2DerivX d cG) 0 0 * (0 * 0 + -1 * 0) +
          poly2Eval d (poly2DerivY d cG) 0 0 * (1 * 0 + 0 * 0)) = 0 := by ring
      rw [this] at h1
      have h2 : 0 * poly2Eval d cF 0 0 + -1 * poly2Eval d cG 0 0 = -poly2Eval d cG 0 0 := by ring
      rw [h2] at h1
      exact neg_eq_zero.mp h1.symm
    have hdet := (part2_linear_invariants d cF cG 0 (-1) 1 0 1 0 0 (-1) hconj hF0 hG0).2
    have h2 : (2 : ℝ) = 0 := by
      have : (2 : ℝ) = (0 * 0 - -1 * 1) - (1 * -1 - 0 * 0) := by ring
      rw [this, hdet, sub_self]
    exact two_ne_zero h2
  · intro lam mu hlam hmu hne d cF cG hconj
    have h0 := hconj.2 0 0
    dsimp only [linVF] at h0
    have hmu_ne : mu ≠ 0 := ne_of_gt hmu
    have hG0 : poly2Eval d cG 0 0 = 0 := by
      have h1 := h0.1
      have : (poly2Eval d (poly2DerivX d cF) 0 0 * (0 * 0 + -lam * 0) +
          poly2Eval d (poly2DerivY d cF) 0 0 * (lam * 0 + 0 * 0)) = 0 := by ring
      rw [this] at h1
      have h2 : 0 * poly2Eval d cF 0 0 + -mu * poly2Eval d cG 0 0 = -(mu * poly2Eval d cG 0 0) := by ring
      rw [h2] at h1
      have h3 : mu * poly2Eval d cG 0 0 = 0 := neg_eq_zero.mp h1.symm
      exact (mul_eq_zero.mp h3).resolve_left hmu_ne
    have hF0 : poly2Eval d cF 0 0 = 0 := by
      have h1 := h0.2
      have : (poly2Eval d (poly2DerivX d cG) 0 0 * (0 * 0 + -lam * 0) +
          poly2Eval d (poly2DerivY d cG) 0 0 * (lam * 0 + 0 * 0)) = 0 := by ring
      rw [this] at h1
      have h2 : mu * poly2Eval d cF 0 0 + 0 * poly2Eval d cG 0 0 = mu * poly2Eval d cF 0 0 := by ring
      rw [h2] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hmu_ne
    have hdet := (part2_linear_invariants d cF cG 0 (-lam) lam 0 0 (-mu) mu 0 hconj hF0 hG0).2
    have hprod : (lam - mu) * (lam + mu) = 0 := by
      have : (lam - mu) * (lam + mu) = (0 * 0 - -lam * lam) - (0 * 0 - -mu * mu) := by ring
      rw [this, hdet, sub_self]
    have hsum_ne : lam + mu ≠ 0 := ne_of_gt (add_pos hlam hmu)
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hsum_ne))

/-! ## Part 4: Compact-level-set complete real Hamiltonian family -/

private lemma part4_hamiltonian_family :
    ∀ (d : ℕ), 1 ≤ d →
      (∀ x y : ℝ,
        ((2 * d : ℕ) * x ^ (2 * d - 1)) * (hamVF d (x, y)).1 +
          ((2 * d : ℕ) * y ^ (2 * d - 1)) * (hamVF d (x, y)).2 = 0) ∧
      (∀ x y : ℝ, x ^ (2 * d) ≤ hamPoly d (x, y) ∧ y ^ (2 * d) ≤ hamPoly d (x, y)) ∧
      (∀ x y : ℝ, hamVF d (x, y) = (0, 0) ↔ x = 0 ∧ y = 0) := by
  intro d hd
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold hamVF
    ring
  · intro x y
    unfold hamPoly
    have hx : 0 ≤ x ^ (2 * d) := by
      rw [mul_comm, pow_mul]
      exact sq_nonneg _
    have hy : 0 ≤ y ^ (2 * d) := by
      rw [mul_comm, pow_mul]
      exact sq_nonneg _
    exact ⟨le_add_of_nonneg_right hy, le_add_of_nonneg_left hx⟩
  · intro x y
    unfold hamVF
    have h2d : ((2 * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    constructor
    · intro h
      have h1 : ((2 * d : ℕ) : ℝ) * y ^ (2 * d - 1) = 0 := congrArg Prod.fst h
      have h2 : -(((2 * d : ℕ) : ℝ) * x ^ (2 * d - 1)) = 0 := congrArg Prod.snd h
      have hy0 : y ^ (2 * d - 1) = 0 := (mul_eq_zero.mp h1).resolve_left h2d
      have hx0 : x ^ (2 * d - 1) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left h2d
      exact ⟨by by_contra hx; exact pow_ne_zero _ hx hx0, by by_contra hy; exact pow_ne_zero _ hy hy0⟩
    · rintro ⟨rfl, rfl⟩
      have hne : 2 * d - 1 ≠ 0 := by omega
      simp [zero_pow hne]

/-! ## Part 5: Pairwise non-conjugacy of all `V_d` (`d ≥ 1`) under all of `Aut(ℝ²)` -/

private lemma part5_hamiltonian_nonconjugate :
    ∀ (d₁ d₂ : ℕ), 1 ≤ d₁ → d₁ < d₂ →
      ∀ (D : ℕ) (cF cG : ℕ → ℕ → ℝ),
        ¬ isPolyConjugate D cF cG (hamVF d₁) (hamVF d₂) := by
  intro d₁ d₂ hd₁ hlt D cF cG ⟨hdet, hconj⟩
  have hd₂ : 1 ≤ d₂ := by omega
  -- Origin maps to origin since (0, 0) is the unique equilibrium of V_{d₁} and V_{d₂}
  have h0 := hconj 0 0
  have hV1_0 : hamVF d₁ (0, 0) = (0, 0) :=
    ((part4_hamiltonian_family d₁ hd₁).2.2 0 0).mpr ⟨rfl, rfl⟩
  have hV2_0 : hamVF d₂ (poly2Eval D cF 0 0, poly2Eval D cG 0 0) = (0, 0) := by
    apply Prod.ext
    · have h1 := h0.1
      rw [hV1_0] at h1
      simpa using h1.symm
    · have h2 := h0.2
      rw [hV1_0] at h2
      simpa using h2.symm
  have hFG0 := ((part4_hamiltonian_family d₂ hd₂).2.2 _ _).mp hV2_0
  have hcF0 : cF 0 0 = 0 := by rw [← poly2Eval_at_origin D cF]; exact hFG0.1
  have hcG0 : cG 0 0 = 0 := by rw [← poly2Eval_at_origin D cG]; exact hFG0.2
  -- Show Fy(0, 0) = 0 and Gy(0, 0) = 0 by dividing the (t, 0) conjugacy equations by t^{2d₁ - 1}
  set qF : ℝ → ℝ := fun t => if D = 0 then 0 else poly1Eval (D - 1) (fun i => cF (i + 1) 0) t
  set qG : ℝ → ℝ := fun t => if D = 0 then 0 else poly1Eval (D - 1) (fun i => cG (i + 1) 0) t
  have hqF_bound : ∃ BF : ℝ, 0 ≤ BF ∧ ∀ t : ℝ, |t| ≤ 1 → |qF t| ≤ BF := by
    by_cases hD : D = 0
    · exact ⟨0, le_refl 0, fun t _ => by simp [qF, hD]⟩
    · rcases poly1Eval_abs_bound (D - 1) (fun i => cF (i + 1) 0) with ⟨B, hB, hb⟩
      exact ⟨B, hB, fun t ht => by simp only [qF, hD, ↓reduceIte]; exact hb t ht⟩
  have hqG_bound : ∃ BG : ℝ, 0 ≤ BG ∧ ∀ t : ℝ, |t| ≤ 1 → |qG t| ≤ BG := by
    by_cases hD : D = 0
    · exact ⟨0, le_refl 0, fun t _ => by simp [qG, hD]⟩
    · rcases poly1Eval_abs_bound (D - 1) (fun i => cG (i + 1) 0) with ⟨B, hB, hb⟩
      exact ⟨B, hB, fun t ht => by simp only [qG, hD, ↓reduceIte]; exact hb t ht⟩
  rcases hqF_bound with ⟨BF, hBF, hqFb⟩
  rcases hqG_bound with ⟨BG, hBG, hqGb⟩
  rcases poly1Eval_lipschitz_zero D (fun i => poly2DerivY D cF i 0) with ⟨MF, hMF, hFylip⟩
  rcases poly1Eval_lipschitz_zero D (fun i => poly2DerivY D cG i 0) with ⟨MG, hMG, hGylip⟩
  have h2d1_ne : ((2 * d₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2d1_pos : (0 : ℝ) ≤ ((2 * d₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2d2_pos : (0 : ℝ) ≤ ((2 * d₂ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hexp : 2 * d₂ - 1 = (2 * d₁ - 1) + (2 * (d₂ - d₁) - 1 + 1) := by omega
  have hFy0 : poly2Eval D (poly2DerivY D cF) 0 0 = 0 := by
    have hmul0 : poly2Eval D (poly2DerivY D cF) 0 0 * ((2 * d₁ : ℕ) : ℝ) = 0 := by
      apply eq_of_abs_sub_le_mul (add_nonneg (mul_nonneg hMF h2d1_pos)
        (mul_nonneg h2d2_pos (pow_nonneg hBG _)))
      intro t htpos htle1
      have habs : |t| = t := abs_of_pos htpos
      have ht1 : |t| ≤ 1 := by rwa [habs]
      have htpow_ne : t ^ (2 * d₁ - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt htpos)
      have h1 := (hconj t 0).1
      unfold hamVF at h1
      dsimp only at h1
      rw [zero_pow (by omega), mul_zero, mul_zero, zero_add] at h1
      rw [poly2Eval_at_y_zero, poly2Eval_at_y_zero] at h1
      have hGshift : poly1Eval D (fun i => cG i 0) t = t * qG t := by
        rw [poly1Eval_shift_decomp, hcG0, zero_add]
      rw [hGshift, mul_pow, hexp, pow_add] at h1
      have hcancel : -(poly1Eval D (fun i => poly2DerivY D cF i 0) t * ((2 * d₁ : ℕ) : ℝ)) =
          ((2 * d₂ : ℕ) : ℝ) * (t ^ (2 * (d₂ - d₁) - 1 + 1) * qG t ^ (2 * d₂ - 1)) := by
        apply mul_left_cancel₀ htpow_ne
        have hl : t ^ (2 * d₁ - 1) *
            (-(poly1Eval D (fun i => poly2DerivY D cF i 0) t * ((2 * d₁ : ℕ) : ℝ))) =
            poly1Eval D (fun i => poly2DerivY D cF i 0) t *
              -(((2 * d₁ : ℕ) : ℝ) * t ^ (2 * d₁ - 1)) := by ring
        have hr : t ^ (2 * d₁ - 1) *
            (((2 * d₂ : ℕ) : ℝ) * (t ^ (2 * (d₂ - d₁) - 1 + 1) * qG t ^ (2 * d₂ - 1))) =
            ((2 * d₂ : ℕ) : ℝ) * (t ^ (2 * d₁ - 1) * t ^ (2 * (d₂ - d₁) - 1 + 1) *
              qG t ^ (2 * d₂ - 1)) := by ring
        rw [hl, hr, h1]
        rw [← hexp]
      rw [sub_zero, poly2Eval_at_origin]
      have hsplit : poly2DerivY D cF 0 0 * ((2 * d₁ : ℕ) : ℝ) =
          (poly2DerivY D cF 0 0 - poly1Eval D (fun i => poly2DerivY D cF i 0) t) * ((2 * d₁ : ℕ) : ℝ) +
          poly1Eval D (fun i => poly2DerivY D cF i 0) t * ((2 * d₁ : ℕ) : ℝ) := by ring
      rw [hsplit]
      have hterm2 : |poly1Eval D (fun i => poly2DerivY D cF i 0) t * ((2 * d₁ : ℕ) : ℝ)| ≤
          ((2 * d₂ : ℕ) : ℝ) * BG ^ (2 * d₂ - 1) * t := by
        rw [← abs_neg, hcancel, abs_mul, abs_mul, abs_of_nonneg h2d2_pos, abs_pow, abs_pow]
        have htp : |t| ^ (2 * (d₂ - d₁) - 1 + 1) ≤ t := by
          have h := abs_pow_le_abs ht1 (2 * (d₂ - d₁) - 1)
          rw [abs_pow, habs] at h
          rwa [habs]
        have hqgp : |qG t| ^ (2 * d₂ - 1) ≤ BG ^ (2 * d₂ - 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (hqGb t ht1) _
        have hprod : |t| ^ (2 * (d₂ - d₁) - 1 + 1) * |qG t| ^ (2 * d₂ - 1) ≤
            t * BG ^ (2 * d₂ - 1) :=
          mul_le_mul htp hqgp (pow_nonneg (abs_nonneg _) _) (le_of_lt htpos)
        calc
          ((2 * d₂ : ℕ) : ℝ) * (|t| ^ (2 * (d₂ - d₁) - 1 + 1) * |qG t| ^ (2 * d₂ - 1))
              ≤ ((2 * d₂ : ℕ) : ℝ) * (t * BG ^ (2 * d₂ - 1)) :=
                mul_le_mul_of_nonneg_left hprod h2d2_pos
          _ = ((2 * d₂ : ℕ) : ℝ) * BG ^ (2 * d₂ - 1) * t := by ring
      calc
        |(poly2DerivY D cF 0 0 - poly1Eval D (fun i => poly2DerivY D cF i 0) t) * ((2 * d₁ : ℕ) : ℝ) +
            poly1Eval D (fun i => poly2DerivY D cF i 0) t * ((2 * d₁ : ℕ) : ℝ)|
            ≤ |(poly2DerivY D cF 0 0 - poly1Eval D (fun i => poly2DerivY D cF i 0) t) * ((2 * d₁ : ℕ) : ℝ)| +
              |poly1Eval D (fun i => poly2DerivY D cF i 0) t * ((2 * d₁ : ℕ) : ℝ)| := abs_add_le _ _
        _ = |poly1Eval D (fun i => poly2DerivY D cF i 0) t - poly2DerivY D cF 0 0| * ((2 * d₁ : ℕ) : ℝ) +
              |poly1Eval D (fun i => poly2DerivY D cF i 0) t * ((2 * d₁ : ℕ) : ℝ)| := by
              rw [abs_mul, abs_sub_comm, abs_of_nonneg h2d1_pos]
        _ ≤ (MF * t) * ((2 * d₁ : ℕ) : ℝ) + ((2 * d₂ : ℕ) : ℝ) * BG ^ (2 * d₂ - 1) * t := by
              have hl := hFylip t ht1
              rw [habs] at hl
              exact add_le_add (mul_le_mul_of_nonneg_right hl h2d1_pos) hterm2
        _ = (MF * ((2 * d₁ : ℕ) : ℝ) + ((2 * d₂ : ℕ) : ℝ) * BG ^ (2 * d₂ - 1)) * t := by ring
    exact (mul_eq_zero.mp hmul0).resolve_right h2d1_ne
  have hGy0 : poly2Eval D (poly2DerivY D cG) 0 0 = 0 := by
    have hmul0 : poly2Eval D (poly2DerivY D cG) 0 0 * ((2 * d₁ : ℕ) : ℝ) = 0 := by
      apply eq_of_abs_sub_le_mul (add_nonneg (mul_nonneg hMG h2d1_pos)
        (mul_nonneg h2d2_pos (pow_nonneg hBF _)))
      intro t htpos htle1
      have habs : |t| = t := abs_of_pos htpos
      have ht1 : |t| ≤ 1 := by rwa [habs]
      have htpow_ne : t ^ (2 * d₁ - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt htpos)
      have h2 := (hconj t 0).2
      unfold hamVF at h2
      dsimp only at h2
      rw [zero_pow (by omega), mul_zero, mul_zero, zero_add] at h2
      rw [poly2Eval_at_y_zero, poly2Eval_at_y_zero] at h2
      have hFshift : poly1Eval D (fun i => cF i 0) t = t * qF t := by
        rw [poly1Eval_shift_decomp, hcF0, zero_add]
      rw [hFshift, mul_pow, hexp, pow_add] at h2
      have hcancel : poly1Eval D (fun i => poly2DerivY D cG i 0) t * ((2 * d₁ : ℕ) : ℝ) =
          ((2 * d₂ : ℕ) : ℝ) * (t ^ (2 * (d₂ - d₁) - 1 + 1) * qF t ^ (2 * d₂ - 1)) := by
        apply mul_left_cancel₀ htpow_ne
        have hl : t ^ (2 * d₁ - 1) *
            (poly1Eval D (fun i => poly2DerivY D cG i 0) t * ((2 * d₁ : ℕ) : ℝ)) =
            -(poly1Eval D (fun i => poly2DerivY D cG i 0) t *
              -(((2 * d₁ : ℕ) : ℝ) * t ^ (2 * d₁ - 1))) := by ring
        have hr : t ^ (2 * d₁ - 1) *
            (((2 * d₂ : ℕ) : ℝ) * (t ^ (2 * (d₂ - d₁) - 1 + 1) * qF t ^ (2 * d₂ - 1))) =
            -(-(((2 * d₂ : ℕ) : ℝ) * (t ^ (2 * d₁ - 1) * t ^ (2 * (d₂ - d₁) - 1 + 1) *
              qF t ^ (2 * d₂ - 1)))) := by ring
        rw [hl, hr, h2]
        rw [← hexp]
      rw [sub_zero, poly2Eval_at_origin]
      have hsplit : poly2DerivY D cG 0 0 * ((2 * d₁ : ℕ) : ℝ) =
          (poly2DerivY D cG 0 0 - poly1Eval D (fun i => poly2DerivY D cG i 0) t) * ((2 * d₁ : ℕ) : ℝ) +
          poly1Eval D (fun i => poly2DerivY D cG i 0) t * ((2 * d₁ : ℕ) : ℝ) := by ring
      rw [hsplit]
      have hterm2 : |poly1Eval D (fun i => poly2DerivY D cG i 0) t * ((2 * d₁ : ℕ) : ℝ)| ≤
          ((2 * d₂ : ℕ) : ℝ) * BF ^ (2 * d₂ - 1) * t := by
        rw [hcancel, abs_mul, abs_mul, abs_of_nonneg h2d2_pos, abs_pow, abs_pow]
        have htp : |t| ^ (2 * (d₂ - d₁) - 1 + 1) ≤ t := by
          have h := abs_pow_le_abs ht1 (2 * (d₂ - d₁) - 1)
          rw [abs_pow, habs] at h
          rwa [habs]
        have hqfp : |qF t| ^ (2 * d₂ - 1) ≤ BF ^ (2 * d₂ - 1) :=
          pow_le_pow_left₀ (abs_nonneg _) (hqFb t ht1) _
        have hprod : |t| ^ (2 * (d₂ - d₁) - 1 + 1) * |qF t| ^ (2 * d₂ - 1) ≤
            t * BF ^ (2 * d₂ - 1) :=
          mul_le_mul htp hqfp (pow_nonneg (abs_nonneg _) _) (le_of_lt htpos)
        calc
          ((2 * d₂ : ℕ) : ℝ) * (|t| ^ (2 * (d₂ - d₁) - 1 + 1) * |qF t| ^ (2 * d₂ - 1))
              ≤ ((2 * d₂ : ℕ) : ℝ) * (t * BF ^ (2 * d₂ - 1)) :=
                mul_le_mul_of_nonneg_left hprod h2d2_pos
          _ = ((2 * d₂ : ℕ) : ℝ) * BF ^ (2 * d₂ - 1) * t := by ring
      calc
        |(poly2DerivY D cG 0 0 - poly1Eval D (fun i => poly2DerivY D cG i 0) t) * ((2 * d₁ : ℕ) : ℝ) +
            poly1Eval D (fun i => poly2DerivY D cG i 0) t * ((2 * d₁ : ℕ) : ℝ)|
            ≤ |(poly2DerivY D cG 0 0 - poly1Eval D (fun i => poly2DerivY D cG i 0) t) * ((2 * d₁ : ℕ) : ℝ)| +
              |poly1Eval D (fun i => poly2DerivY D cG i 0) t * ((2 * d₁ : ℕ) : ℝ)| := abs_add_le _ _
        _ = |poly1Eval D (fun i => poly2DerivY D cG i 0) t - poly2DerivY D cG 0 0| * ((2 * d₁ : ℕ) : ℝ) +
              |poly1Eval D (fun i => poly2DerivY D cG i 0) t * ((2 * d₁ : ℕ) : ℝ)| := by
              rw [abs_mul, abs_sub_comm, abs_of_nonneg h2d1_pos]
        _ ≤ (MG * t) * ((2 * d₁ : ℕ) : ℝ) + ((2 * d₂ : ℕ) : ℝ) * BF ^ (2 * d₂ - 1) * t := by
              have hl := hGylip t ht1
              rw [habs] at hl
              exact add_le_add (mul_le_mul_of_nonneg_right hl h2d1_pos) hterm2
        _ = (MG * ((2 * d₁ : ℕ) : ℝ) + ((2 * d₂ : ℕ) : ℝ) * BF ^ (2 * d₂ - 1)) * t := by ring
    exact (mul_eq_zero.mp hmul0).resolve_right h2d1_ne
  have hdet0 := hdet 0 0
  rw [hFy0, hGy0] at hdet0
  exact hdet0 (by ring)

end OMA.P_mo_475052

theorem OMA.solution : type_of% @OMA.S_mo_475052.main :=
  ⟨OMA.P_mo_475052.part1_friedland_milnor,
   OMA.P_mo_475052.part2_linear_invariants,
   OMA.P_mo_475052.part3_real_vs_complex_splitting,
   OMA.P_mo_475052.part4_hamiltonian_family,
   OMA.P_mo_475052.part5_hamiltonian_nonconjugate⟩
