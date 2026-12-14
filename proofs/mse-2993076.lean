import OMAStatements.S_mse_2993076
import Mathlib

open OMA.S_mse_2993076

namespace OMA_Helpers

lemma sqrt5_irr : Irrational (Real.sqrt 5) := by
  have : Irrational (Real.sqrt (5:ℕ)) := Nat.Prime.irrational_sqrt (by norm_num)
  simpa using this

lemma alpha_irr : Irrational alpha := by
  rintro ⟨q, hq⟩
  apply sqrt5_irr
  refine ⟨5 - 10*q, ?_⟩
  unfold alpha at hq
  push_cast
  linarith

lemma alpha_pos : 0 < alpha := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos := Real.sqrt_nonneg 5
  unfold alpha
  have : Real.sqrt 5 < 5 := by nlinarith
  linarith

lemma alpha_lt_one : alpha < 1 := by
  have hpos := Real.sqrt_nonneg 5
  unfold alpha
  linarith

lemma rates_eq : thinRate = alpha ∧ fatRate = 1 - alpha := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc : Real.cos (Real.pi/5) = (1 + Real.sqrt 5)/4 := Real.cos_pi_div_five
  have h2 : thinProjection = (Real.sqrt 5 - 1)/4 := by
    unfold thinProjection
    rw [Real.cos_two_mul, hc]
    nlinarith [h5]
  have h3 : fatProjection = (1 + Real.sqrt 5)/4 := by
    unfold fatProjection
    rw [Real.cos_pi_sub, neg_neg, hc]
  have hs : thinProjection + fatProjection = Real.sqrt 5 / 2 := by
    rw [h2, h3]; ring
  have hp : Real.sqrt 5 / 2 ≠ 0 := by positivity
  constructor
  · unfold thinRate alpha
    rw [hs, h2, div_eq_iff hp]
    linear_combination (1/20) * h5
  · unfold fatRate alpha
    rw [hs, h3, div_eq_iff hp]
    linear_combination (-1/20) * h5

lemma crosses_iff {a p : ℝ} (ha : 0 < a) (m : ℤ) :
    crosses a p m ↔ ∃ k : ℤ, a * m + p < k ∧ (k:ℝ) < a * (m+1) + p := by
  constructor
  · rintro ⟨t, h1, h2, k, hk⟩
    have e1 := mul_lt_mul_of_pos_left h1 ha
    have e2 := mul_lt_mul_of_pos_left h2 ha
    exact ⟨k, by linarith, by linarith⟩
  · rintro ⟨k, h1, h2⟩
    refine ⟨((k:ℝ) - p)/a, ?_, ?_, k, ?_⟩
    · rw [lt_div_iff₀ ha]; linarith
    · rw [div_lt_iff₀ ha]; linarith
    · have : a * (((k:ℝ) - p)/a) = k - p := by field_simp
      linarith

lemma thin_iff (x : ℝ) (hnz : ∀ j : ℤ, x + alpha ≠ j) :
    (∃ k : ℤ, x < k ∧ (k:ℝ) < x + alpha) ↔ ⌊x + alpha⌋ - ⌊x⌋ = 1 := by
  have h0 := alpha_pos
  have h1 := alpha_lt_one
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have a1 : ⌊x⌋ < k := by
      rw [Int.floor_lt]; exact hk1
    have a2 : k ≤ ⌊x + alpha⌋ := Int.le_floor.mpr hk2.le
    have a3 : ⌊x + alpha⌋ < ⌊x⌋ + 2 := by
      rw [Int.floor_lt]; push_cast
      have := Int.lt_floor_add_one x
      linarith
    omega
  · intro h
    have e : (⌊x + alpha⌋ : ℝ) = ⌊x⌋ + 1 := by
      exact_mod_cast (by omega : ⌊x + alpha⌋ = ⌊x⌋ + 1)
    refine ⟨⌊x + alpha⌋, ?_, ?_⟩
    · have := Int.lt_floor_add_one x
      linarith
    · exact lt_of_le_of_ne (Int.floor_le _) (fun h => hnz _ h.symm)

lemma fat_iff (y : ℝ) (hnz : ∀ j : ℤ, y ≠ j) :
    (∃ k : ℤ, (k:ℝ) < y ∧ y + alpha < k + 1) ↔ ⌊y + alpha⌋ - ⌊y⌋ = 0 := by
  have h0 := alpha_pos
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have a1 : k ≤ ⌊y⌋ := Int.le_floor.mpr hk1.le
    have a2 : ⌊y + alpha⌋ < k + 1 := by
      rw [Int.floor_lt]; push_cast; exact hk2
    have a3 : ⌊y⌋ ≤ ⌊y + alpha⌋ :=
      Int.le_floor.mpr (le_trans (Int.floor_le y) (by linarith))
    omega
  · intro h
    have e : ⌊y + alpha⌋ = ⌊y⌋ := by omega
    refine ⟨⌊y⌋, ?_, ?_⟩
    · exact lt_of_le_of_ne (Int.floor_le _) (fun h => hnz _ h.symm)
    · have := Int.lt_floor_add_one (y + alpha)
      rw [e] at this
      exact this

lemma thin_cross (g : ℝ) (n : ℤ) (hnz : ∀ n j : ℤ, alpha * n + g ≠ j) :
    crosses alpha g n ↔ ⌊alpha * ((n:ℝ) + 1) + g⌋ - ⌊alpha * n + g⌋ = 1 := by
  rw [crosses_iff alpha_pos]
  have e : alpha * ((n:ℝ) + 1) + g = (alpha * n + g) + alpha := by ring
  rw [e]
  apply thin_iff
  intro j h
  apply hnz (n+1) j
  push_cast
  linarith

lemma fat_cross (g : ℝ) (n : ℤ) (hnz : ∀ n j : ℤ, alpha * n + g ≠ j) :
    crosses (1 - alpha) (-g) n ↔ ⌊alpha * ((n:ℝ) + 1) + g⌋ - ⌊alpha * n + g⌋ = 0 := by
  have h1 : 0 < 1 - alpha := by have := alpha_lt_one; linarith
  rw [crosses_iff h1]
  have e : alpha * ((n:ℝ) + 1) + g = (alpha * n + g) + alpha := by ring
  rw [e, ← fat_iff (alpha * n + g) (fun j => hnz n j)]
  constructor
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨n - k, ?_, ?_⟩ <;> push_cast <;> nlinarith
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨n - k, ?_, ?_⟩ <;> push_cast <;> nlinarith

lemma nonint (g : ℚ) (hg0 : 0 < g) (hg1 : g < 1) :
    ∀ (n j : ℤ), alpha * n + (g:ℝ) ≠ j := by
  intro n j h
  have h0 : (0:ℝ) < g := by exact_mod_cast hg0
  have h1 : (g:ℝ) < 1 := by exact_mod_cast hg1
  by_cases hn : n = 0
  · subst hn
    simp at h
    have a : (0:ℝ) < (j:ℝ) := by linarith
    have b : (j:ℝ) < 1 := by linarith
    have a' : 0 < j := by exact_mod_cast a
    have b' : j < 1 := by exact_mod_cast b
    omega
  · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    refine alpha_irr ⟨((j:ℚ) - g)/(n:ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hn']
    linarith

lemma dense_nat (x r : ℝ) (hr : 0 < r) :
    ∃ k : ℕ, ∃ N : ℤ, |alpha * ((k:ℝ)+1) - N - x| < r := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  have hz : DenseRange (fun n : ℤ => n • ((alpha : ℝ) : AddCircle (1:ℝ))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]
    simpa using alpha_irr
  have hn : DenseRange (fun n : ℕ => n • ((alpha : ℝ) : AddCircle (1:ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp hz
  have hopen : IsOpen (((↑) : ℝ → AddCircle (1:ℝ)) '' Set.Ioo (x - alpha - r) (x - alpha + r)) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : (((↑) : ℝ → AddCircle (1:ℝ)) '' Set.Ioo (x - alpha - r) (x - alpha + r)).Nonempty :=
    ⟨_, (x - alpha), ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨k, y, hy, hyk⟩ := hn.exists_mem_open hopen hne
  have h0 : (((y - (k:ℝ) * alpha : ℝ)) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hyk, ← nsmul_eq_mul, AddCircle.coe_nsmul, sub_self]
  have h1 := (QuotientAddGroup.eq_zero_iff _).mp h0
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
  rw [zsmul_eq_mul, mul_one] at hn
  refine ⟨k, -n, ?_⟩
  rw [abs_lt]
  push_cast
  constructor <;> nlinarith [hy.1, hy.2]

lemma robust1 (v : ℝ) (hv : ∀ j : ℤ, v ≠ j) :
    ∃ r > 0, ∀ δ : ℝ, |δ| < r → ⌊v + δ⌋ = ⌊v⌋ := by
  have hf : 0 < Int.fract v := lt_of_le_of_ne (Int.fract_nonneg v) (fun h => hv ⌊v⌋ (by
    have := Int.floor_add_fract v
    rw [← h] at this
    linarith))
  have hf1 : Int.fract v < 1 := Int.fract_lt_one v
  refine ⟨min (Int.fract v) (1 - Int.fract v), lt_min hf (by linarith), fun δ hδ => ?_⟩
  rw [abs_lt] at hδ
  have m1 := min_le_left (Int.fract v) (1 - Int.fract v)
  have m2 := min_le_right (Int.fract v) (1 - Int.fract v)
  rw [Int.floor_eq_iff]
  have := Int.floor_add_fract v
  constructor <;> linarith [hδ.1, hδ.2]

lemma robust2 (v : ℕ → ℝ) (hv : ∀ j (z : ℤ), v j ≠ z) (L : ℕ) :
    ∃ r > 0, ∀ δ : ℝ, |δ| < r → ∀ j < L, ⌊v j + δ⌋ = ⌊v j⌋ := by
  induction L with
  | zero => exact ⟨1, one_pos, fun δ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ L ih =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨r', hr', h'⟩ := robust1 (v L) (hv L)
    refine ⟨min r r', lt_min hr hr', fun δ hδ j hj => ?_⟩
    have h1 : |δ| < r := lt_of_lt_of_le hδ (min_le_left _ _)
    have h2 : |δ| < r' := lt_of_lt_of_le hδ (min_le_right _ _)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h δ h1 j hj
    · exact h' δ h2

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mse_2993076.main := by
  intro g hg0 hg1 m L
  have hnz : ∀ (n j : ℤ), alpha * n + (g:ℝ) ≠ j := OMA_Helpers.nonint g hg0 hg1
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = alpha * m + g := ⟨_, rfl⟩
  obtain ⟨r, hr, hrob⟩ := OMA_Helpers.robust2 (fun j : ℕ => alpha * (j:ℝ) + β) (by
      intro j z h
      have h' : alpha * (j:ℝ) + β = z := h
      apply hnz (m + j) z
      push_cast
      rw [hβ] at h'
      linarith) (L+1)
  obtain ⟨k, N, hkN⟩ := OMA_Helpers.dense_nat β r hr
  have key : ∀ j : ℕ, j < L + 1 →
      ⌊alpha * (((k:ℝ) + 1) + (j:ℝ))⌋ = ⌊alpha * (j:ℝ) + β⌋ + N := by
    intro j hj
    have h : ⌊alpha * (j:ℝ) + β + (alpha * ((k:ℝ)+1) - N - β)⌋ = ⌊alpha * (j:ℝ) + β⌋ :=
      hrob (alpha * ((k:ℝ)+1) - N - β) hkN j hj
    have e : alpha * (j:ℝ) + β + (alpha * ((k:ℝ)+1) - N - β) = alpha * (((k:ℝ) + 1) + (j:ℝ)) - N := by ring
    rw [e, Int.floor_sub_intCast] at h
    omega
  refine ⟨k, fun i hi => ?_⟩
  have f : OMA.S_mse_2993076.fibonacciDigit (k + i) =
      ⌊alpha * (((m + (i:ℤ) : ℤ) : ℝ) + 1) + g⌋ - ⌊alpha * ((m + (i:ℤ) : ℤ) : ℝ) + g⌋ := by
    unfold OMA.S_mse_2993076.fibonacciDigit
    have a1 := key (i+1) (by omega)
    have a2 := key i (by omega)
    have e1 : ⌊alpha * (((k + i : ℕ) : ℝ) + 2)⌋ = ⌊alpha * (((k:ℝ) + 1) + ((i+1 : ℕ) : ℝ))⌋ := by
      congr 1; push_cast; ring
    have e2 : ⌊alpha * (((k + i : ℕ) : ℝ) + 1)⌋ = ⌊alpha * (((k:ℝ) + 1) + (i : ℝ))⌋ := by
      congr 1; push_cast; ring
    have e3 : ⌊alpha * (((m + (i:ℤ) : ℤ) : ℝ) + 1) + g⌋ = ⌊alpha * ((i+1 : ℕ) : ℝ) + β⌋ := by
      congr 1; rw [hβ]; push_cast; ring
    have e4 : ⌊alpha * ((m + (i:ℤ) : ℤ) : ℝ) + g⌋ = ⌊alpha * (i : ℝ) + β⌋ := by
      congr 1; rw [hβ]; push_cast; ring
    rw [e1, e2, e3, e4, a1, a2]
    ring
  constructor
  · rw [OMA_Helpers.rates_eq.1, OMA_Helpers.thin_cross _ _ hnz, f]
  · rw [OMA_Helpers.rates_eq.2, OMA_Helpers.fat_cross _ _ hnz, f]
