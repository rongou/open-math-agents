import OMAStatements.S_mo_396285
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_396285

theorem OMA.x396_ind_dot (x : ℕ → ℤ) (i : ℕ) : ∀ n : ℕ,
    dotN x (fun k => if k = i then 1 else 0) n = if i < n then x i else 0 := by
  intro n
  induction n with
  | zero => simp [dotN]
  | succ n ih =>
    rw [dotN, ih]
    by_cases h : i < n
    · have h1 : i < n + 1 := by omega
      have h2 : n ≠ i := by omega
      simp [h, h1, h2]
    · by_cases h' : i = n
      · subst h'; simp
      · have h1 : ¬ i < n + 1 := by omega
        have h2 : n ≠ i := by omega
        simp [h, h1, h2]

theorem OMA.x396_ind_sq (i : ℕ) : ∀ n : ℕ,
    sumSq (fun k => if k = i then (1 : ℤ) else 0) n = if i < n then 1 else 0 := by
  intro n
  induction n with
  | zero => simp [sumSq]
  | succ n ih =>
    rw [sumSq, ih]
    by_cases h : i < n
    · have h1 : i < n + 1 := by omega
      have h2 : n ≠ i := by omega
      simp [h, h1, h2]
    · by_cases h' : i = n
      · subst h'; simp
      · have h1 : ¬ i < n + 1 := by omega
        have h2 : n ≠ i := by omega
        simp [h, h1, h2]

theorem OMA.x396_zero_dot (x : ℕ → ℤ) : ∀ n : ℕ, dotN x (fun _ => 0) n = 0 := by
  intro n; induction n with
  | zero => simp [dotN]
  | succ n ih => simp [dotN, ih]

theorem OMA.x396_zero_sq : ∀ n : ℕ, sumSq (fun _ => (0 : ℤ)) n = 0 := by
  intro n; induction n with
  | zero => simp [sumSq]
  | succ n ih => simp [sumSq, ih]

theorem OMA.x396_odd_dvd (x : ℕ → ℤ) (u : ℕ → ℤ) : ∀ n : ℕ,
    (∀ i, i < n → ∃ m : ℤ, x i = 2 * m + 1) → 2 ∣ dotN x u n - sumSq u n := by
  intro n
  induction n with
  | zero => intro _; simp [dotN, sumSq]
  | succ n ih =>
    intro h
    obtain ⟨c, hc⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨m, hm⟩ := h n (by omega)
    rw [dotN, sumSq]
    rcases Int.even_or_odd (u n) with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨c + 2 * m * a + a - 2 * a ^ 2, by rw [hm, ha]; linear_combination hc⟩
    · exact ⟨c + (2 * a + 1) * (m - a), by rw [hm, ha]; linear_combination hc⟩

theorem OMA.x396_sq_nonneg (x : ℕ → ℤ) : ∀ n : ℕ, 0 ≤ sumSq x n := by
  intro n; induction n with
  | zero => simp [sumSq]
  | succ n ih => rw [sumSq]; nlinarith [sq_nonneg (x n)]

theorem OMA.x396_sq_le (x : ℕ → ℤ) (i : ℕ) : ∀ n : ℕ, i < n → x i ^ 2 ≤ sumSq x n := by
  intro n; induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    rw [sumSq]
    by_cases h' : i < n
    · nlinarith [ih h', sq_nonneg (x n)]
    · have : i = n := by omega
      subst this
      nlinarith [OMA.x396_sq_nonneg x i]

theorem OMA.x396_abs_le (a B : ℤ) (h : a ^ 2 ≤ B) : -B ≤ a ∧ a ≤ B := by
  constructor
  · rcases le_or_gt 0 a with h1 | h1 <;> nlinarith
  · rcases le_or_gt a 0 with h1 | h1 <;> nlinarith

theorem OMA.x396_tail1 (v y : ℕ → ℤ) (hv : ∀ j, 1 ≤ j → v j = y j) : ∀ n : ℕ,
    sumSq v (n + 1) - v 0 ^ 2 = sumSq y (n + 1) - y 0 ^ 2 := by
  intro n; induction n with
  | zero => simp [sumSq]
  | succ n ih =>
    rw [sumSq.eq_2 v (n + 1), sumSq.eq_2 y (n + 1), hv (n + 1) (by omega)]
    linear_combination ih

theorem OMA.x396_tail2 (v y : ℕ → ℤ) (hv : ∀ j, 2 ≤ j → v j = y j) : ∀ n : ℕ,
    sumSq v (n + 2) - v 0 ^ 2 - v 1 ^ 2 = sumSq y (n + 2) - y 0 ^ 2 - y 1 ^ 2 := by
  intro n; induction n with
  | zero => simp [sumSq]
  | succ n ih =>
    rw [sumSq.eq_2 v (n + 2), sumSq.eq_2 y (n + 2), hv (n + 2) (by omega)]
    linear_combination ih

theorem OMA.x396_tail2d (w v y : ℕ → ℤ) (hv : ∀ j, 2 ≤ j → v j = y j) : ∀ n : ℕ,
    dotN w v (n + 2) - w 0 * v 0 - w 1 * v 1 = dotN w y (n + 2) - w 0 * y 0 - w 1 * y 1 := by
  intro n; induction n with
  | zero => simp [dotN]
  | succ n ih =>
    rw [dotN.eq_2 w v (n + 2), dotN.eq_2 w y (n + 2), hv (n + 2) (by omega)]
    linear_combination ih

theorem OMA.x396_char (bp bm : ℕ) (x y : ℕ → ℤ) :
    isCharacteristic bp bm x y ↔ allOdd bp bm x y := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have := h (fun k => if k = i then 1 else 0) (fun _ => 0)
      simp only [interPair, interSq, OMA.x396_ind_dot, OMA.x396_ind_sq, OMA.x396_zero_dot,
        OMA.x396_zero_sq, hi, if_true] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by linarith⟩
    · have := h (fun _ => 0) (fun k => if k = j then 1 else 0)
      simp only [interPair, interSq, OMA.x396_ind_dot, OMA.x396_ind_sq, OMA.x396_zero_dot,
        OMA.x396_zero_sq, hj, if_true] at this
      obtain ⟨c, hc⟩ := this
      exact ⟨-c, by linarith⟩
  · rintro ⟨hx, hy⟩ u w
    obtain ⟨a, ha⟩ := OMA.x396_odd_dvd x u bp hx
    obtain ⟨b, hb⟩ := OMA.x396_odd_dvd y w bm hy
    exact ⟨a - b, by simp only [interPair, interSq]; linear_combination ha - hb⟩

theorem OMA.x396_thr (A b T : ℤ) : ∃ k : ℤ, A - 4 * k * b - 4 * k ^ 2 < T := by
  refine ⟨|A| + |b| + |T| + 1, ?_⟩
  have h1 := le_abs_self A
  have h2 := neg_abs_le b
  have h3 := neg_abs_le T
  have h4 := abs_nonneg A
  have h5 := abs_nonneg b
  have h6 := abs_nonneg T
  nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ |A| + |b| + |T| + 1) (by linarith : (0:ℤ) ≤ b + |b|)]

theorem OMA.solution : type_of% @OMA.S_mo_396285.main := by
  refine ⟨OMA.x396_char, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro bp bm x y B D hB hD
    have hsx := OMA.x396_sq_nonneg x bp
    have hsy := OMA.x396_sq_nonneg y bm
    simp only [swVirtDim4, interSq] at hD
    refine ⟨by linarith, by simp only [totalEnergy]; linarith, fun i hi => ?_, fun j hj => ?_⟩
    · have := OMA.x396_sq_le x i bp hi
      exact ⟨by linarith, OMA.x396_abs_le _ _ (by linarith)⟩
    · have := OMA.x396_sq_le y j bm hj
      exact ⟨by linarith, OMA.x396_abs_le _ _ (by linarith)⟩
  · intro bp x y B hB
    refine ⟨rfl, fun i hi => ?_⟩
    have := OMA.x396_sq_le x i bp hi
    exact ⟨by linarith, OMA.x396_abs_le _ _ (by linarith)⟩
  · intro bp bm hbm x₀ y₀ B hc hB
    obtain ⟨n, rfl⟩ : ∃ n, bm = n + 1 := ⟨bm - 1, by omega⟩
    have hsq : ∀ k : ℤ, interSq bp (n + 1) x₀ (shiftASD0 y₀ k) =
        interSq bp (n + 1) x₀ y₀ - 4 * k * y₀ 0 - 4 * k ^ 2 := by
      intro k
      have := OMA.x396_tail1 (shiftASD0 y₀ k) y₀ (fun j hj => by
        simp [shiftASD0, show j ≠ 0 by omega]) n
      simp only [interSq]
      simp only [shiftASD0, if_true] at this
      linear_combination -this
    refine ⟨fun k => ?_, fun k₁ k₂ h => ?_, hsq, fun T => ?_⟩
    · rw [OMA.x396_char] at hc ⊢
      refine ⟨hc.1, fun j hj => ?_⟩
      obtain ⟨m, hm⟩ := hc.2 j hj
      by_cases h0 : j = 0
      · subst h0; exact ⟨m + k, by simp [shiftASD0, hm]; ring⟩
      · exact ⟨m, by simp [shiftASD0, h0, hm]⟩
    · have := congrFun h 0
      simp [shiftASD0] at this
      linarith
    · obtain ⟨k, hk⟩ := OMA.x396_thr (interSq bp (n + 1) x₀ y₀ - (4 + 5 * (bp : ℤ) - ((n + 1 : ℕ) : ℤ)))
        (y₀ 0) T
      refine ⟨k, ?_⟩
      simp only [swVirtDim4]
      rw [hsq]
      linarith
  · intro bp bm hbp hbm x₀ y₀ ωp ωm α hc
    obtain ⟨n, rfl⟩ : ∃ n, bm = n + 2 := ⟨bm - 2, by omega⟩
    have hsq : ∀ k : ℤ, interSq bp (n + 2) x₀ (kahlerTwistASD y₀ k) =
        interSq bp (n + 2) x₀ y₀ - 4 * k * (y₀ 0 - y₀ 1) - 8 * k ^ 2 := by
      intro k
      have := OMA.x396_tail2 (kahlerTwistASD y₀ k) y₀ (fun j hj => by
        simp [kahlerTwistASD, show j ≠ 0 by omega, show j ≠ 1 by omega]) n
      simp only [interSq]
      simp only [kahlerTwistASD, if_true, one_ne_zero, if_false] at this
      linear_combination -this
    refine ⟨fun k => ?_, fun k₁ k₂ h => ?_, fun k => ?_, hsq, fun T => ?_⟩
    · rw [OMA.x396_char] at hc ⊢
      refine ⟨hc.1, fun j hj => ?_⟩
      obtain ⟨m, hm⟩ := hc.2 j hj
      by_cases h0 : j = 0
      · subst h0; exact ⟨m + k, by simp [kahlerTwistASD, hm]; ring⟩
      · by_cases h1 : j = 1
        · subst h1; exact ⟨m - k, by simp [kahlerTwistASD, hm]; ring⟩
        · exact ⟨m, by simp [kahlerTwistASD, h0, h1, hm]⟩
    · have := congrFun h 0
      simp [kahlerTwistASD] at this
      linarith
    · have := OMA.x396_tail2d ωm (kahlerTwistASD y₀ k) y₀ (fun j hj => by
        simp [kahlerTwistASD, show j ≠ 0 by omega, show j ≠ 1 by omega]) n
      simp only [kahlerTwistASD, if_true, one_ne_zero, if_false] at this
      simp only [kahlerPairingEqualArea, show 2 ≤ n + 2 by omega, if_true, kahlerTwistASD,
        one_ne_zero, if_false]
      linear_combination -this
    · obtain ⟨k, hk⟩ := OMA.x396_thr (interSq bp (n + 2) x₀ y₀ - (4 + 5 * (bp : ℤ) - ((n + 2 : ℕ) : ℤ)))
        (y₀ 0 - y₀ 1) T
      refine ⟨k, ?_⟩
      simp only [swVirtDim4]
      rw [hsq]
      nlinarith [sq_nonneg k]
