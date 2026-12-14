import OMAStatements.S_mo_358006
import Mathlib

namespace LabA
open OMA.S_mo_358006

/-- For a negative exponent the power function is strictly convex on the positive reals. -/
theorem scx {k : ℝ} (hk : k < 0) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ => t ^ k) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
  · exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
  · rw [interior_Ioi]
    intro x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    rw [Real.deriv_rpow_const x k, Real.deriv_rpow_const y k]
    have h := Real.rpow_lt_rpow_of_neg hx hxy (by linarith : k - 1 < 0)
    nlinarith

/-- Key monotonicity: beyond a point x > 1 where x + x^k is at least 2, the function
x + x^k is strictly increasing. -/
theorem mono_all (k : ℝ) {x y : ℝ} (hx : 1 < x) (hxy : x < y) (h2 : 2 ≤ x + x ^ k) :
    x + x ^ k < y + y ^ k := by
  rcases le_or_gt 0 k with hk | hk
  · have h := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ x) hxy.le hk
    linarith
  · have h := (scx hk).slope_strict_mono_adjacent (x := 1) (y := x) (z := y)
      (by simp) (by simp only [Set.mem_Ioi]; linarith) hx hxy
    simp only [Real.one_rpow] at h
    have h1 : -1 ≤ (x ^ k - 1) / (x - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have h3 : -1 < (y ^ k - x ^ k) / (y - x) := lt_of_le_of_lt h1 h
    rw [lt_div_iff₀ (by linarith)] at h3
    linarith

/-- The threshold for one value of n. -/
theorem exists_thr (k : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ a : ℝ, 1 ≤ a ∧ a + a ^ k = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ k ↔ a ≤ x) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcont : ContinuousOn (fun x : ℝ => x + x ^ k) (Set.Ioi 0) :=
    continuousOn_id.add (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx)))
  suffices h : ∃ a : ℝ, 1 ≤ a ∧ a + a ^ k = n ∧
      (1 < a ∨ ∀ x : ℝ, 1 < x → 2 ≤ x + x ^ k) by
    obtain ⟨a, ha1, han, hor⟩ := h
    refine ⟨a, ha1, han, fun x hx => ⟨fun hnx => ?_, fun hax => ?_⟩⟩
    · by_contra hnot
      have hlt : x < a := not_le.mp hnot
      have h := mono_all k hx hlt (by linarith)
      linarith
    · rcases eq_or_lt_of_le hax with heq | hlt
      · rw [← heq]
        exact han.ge
      · rcases hor with h1a | hall
        · have h := mono_all k h1a hlt (by linarith)
          linarith
        · rcases eq_or_lt_of_le ha1 with h1eq | h1a
          · have h := hall x hx
            rw [← h1eq, Real.one_rpow] at han
            linarith
          · have h := mono_all k h1a hlt (by linarith)
            linarith
  by_cases hP : ∃ x0 : ℝ, 1 < x0 ∧ x0 + x0 ^ k < 2
  · obtain ⟨x0, hx0, hlt⟩ := hP
    have hle : x0 ≤ max x0 (n : ℝ) := le_max_left _ _
    have hc : ContinuousOn (fun x : ℝ => x + x ^ k) (Set.Icc x0 (max x0 (n : ℝ))) :=
      hcont.mono (fun x hx => by
        simp only [Set.mem_Ioi]
        linarith [hx.1])
    have hmem : (n : ℝ) ∈ Set.Icc (x0 + x0 ^ k) (max x0 (n : ℝ) + (max x0 (n : ℝ)) ^ k) := by
      refine ⟨by linarith, ?_⟩
      have h0 : 0 ≤ (max x0 (n : ℝ)) ^ k :=
        Real.rpow_nonneg (by linarith [le_max_left x0 (n : ℝ)]) k
      linarith [le_max_right x0 (n : ℝ)]
    obtain ⟨a, ha, hga⟩ := intermediate_value_Icc hle hc hmem
    exact ⟨a, by linarith [ha.1], hga, Or.inl (by linarith [ha.1])⟩
  · have hall : ∀ x : ℝ, 1 < x → 2 ≤ x + x ^ k :=
      fun x hx => not_lt.mp (fun hlt => hP ⟨x, hx, hlt⟩)
    have hle : (1 : ℝ) ≤ n := by linarith
    have hc : ContinuousOn (fun x : ℝ => x + x ^ k) (Set.Icc 1 (n : ℝ)) :=
      hcont.mono (fun x hx => by
        simp only [Set.mem_Ioi]
        linarith [hx.1])
    have hmem : (n : ℝ) ∈ Set.Icc ((1 : ℝ) + (1 : ℝ) ^ k) ((n : ℝ) + (n : ℝ) ^ k) := by
      refine ⟨by rw [Real.one_rpow]; linarith, ?_⟩
      have h0 : 0 ≤ (n : ℝ) ^ k := Real.rpow_nonneg (by linarith) k
      linarith
    obtain ⟨a, ha, hga⟩ := intermediate_value_Icc hle hc hmem
    exact ⟨a, ha.1, hga, Or.inr hall⟩

theorem thr :
    ∀ k : ℝ, ∃ a : ℕ → ℝ, (∀ n, 1 ≤ a n) ∧
      (∀ n : ℕ, 2 ≤ n → a n + (a n)^k = n ∧
        ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a n ≤ x)) := by
  intro k
  have h : ∀ n : ℕ, ∃ a : ℝ, 1 ≤ a ∧ (2 ≤ n → a + a ^ k = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ k ↔ a ≤ x)) := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨a, h1, h2, h3⟩ := exists_thr k n hn
      exact ⟨a, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨1, le_refl _, fun h => absurd h hn⟩
  choose a ha1 ha2 using h
  exact ⟨a, ha1, ha2⟩

end LabA

namespace LabB
open OMA.S_mo_358006
open MeasureTheory

/-- B1: the threshold is at least `(n/2)^(1/M)`, in the form `n ≤ 2 a^M`, `M = max 1 k`. -/
theorem le_two_rpow (k a : ℝ) (n : ℕ) (ha : 1 ≤ a) (h : a + a ^ k = n) :
    (n : ℝ) ≤ 2 * a ^ (max 1 k) := by
  have h1 : a ≤ a ^ (max 1 k) := by
    calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ ≤ a ^ (max 1 k) := Real.rpow_le_rpow_of_exponent_le ha (le_max_left _ _)
  have h2 : a ^ k ≤ a ^ (max 1 k) := Real.rpow_le_rpow_of_exponent_le ha (le_max_right _ _)
  linarith

/-- B1, as a bound for the negative power. -/
theorem rpow_neg_le (k σ a : ℝ) (n : ℕ) (hn : 2 ≤ n) (hσ : max 1 k < σ) (ha : 1 ≤ a)
    (h : a + a ^ k = n) :
    a ^ (-σ) ≤ (2 : ℝ) ^ (σ / max 1 k) * ((n : ℝ) ^ (σ / max 1 k))⁻¹ := by
  have hM1 : (1 : ℝ) ≤ max 1 k := le_max_left _ _
  have hM0 : (0 : ℝ) < max 1 k := by linarith
  have ha0 : 0 < a := by linarith
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr : 0 ≤ σ / max 1 k := div_nonneg (by linarith) hM0.le
  have key : (n : ℝ) / 2 ≤ a ^ (max 1 k) := by
    have := le_two_rpow k a n ha h
    linarith
  have e1 : a ^ (-σ) = (a ^ (max 1 k)) ^ (-(σ / max 1 k)) := by
    rw [← Real.rpow_mul ha0.le]
    congr 1
    field_simp
  rw [e1]
  calc (a ^ (max 1 k)) ^ (-(σ / max 1 k)) ≤ ((n : ℝ) / 2) ^ (-(σ / max 1 k)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) key (by linarith)
    _ = (2 : ℝ) ^ (σ / max 1 k) * ((n : ℝ) ^ (σ / max 1 k))⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow hn0.le (by norm_num), inv_div,
          div_eq_mul_inv]

theorem two_le_of_vonMangoldt_ne_zero (n : ℕ) (hL : ArithmeticFunction.vonMangoldt n ≠ 0) :
    2 ≤ n := by
  by_contra hlt
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl
  · exact hL (by simp)
  · exact hL (by simp)

/-- B2: termwise bound by the L-series term of the same coefficients at the real point `σ / M`. -/
theorem norm_term_le (k : ℝ) (s : ℂ) (a : ℕ → ℝ) (hs : max 1 k < s.re) (ha : ∀ n, 1 ≤ a n)
    (h : ∀ n : ℕ, 2 ≤ n → a n + (a n) ^ k = n) (n : ℕ) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s)‖ ≤
      (2 : ℝ) ^ (s.re / max 1 k) *
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
          ((s.re / max 1 k : ℝ) : ℂ) n‖ := by
  by_cases hL : ArithmeticFunction.vonMangoldt n = 0
  · simp only [hL, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity
  · have hn : 2 ≤ n := two_le_of_vonMangoldt_ne_zero n hL
    have hn0 : n ≠ 0 := by omega
    have ha0 : 0 < a n := by linarith [ha n]
    rw [LSeries.norm_term_eq, if_neg hn0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha0]
    simp only [Complex.neg_re, Complex.ofReal_re]
    have hb := rpow_neg_le k s.re (a n) n hn hs (ha n) (h n hn)
    calc ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ * a n ^ (-s.re)
        ≤ ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ *
            ((2 : ℝ) ^ (s.re / max 1 k) * ((n : ℝ) ^ (s.re / max 1 k))⁻¹) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (2 : ℝ) ^ (s.re / max 1 k) *
            (‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ / (n : ℝ) ^ (s.re / max 1 k)) := by
          ring

/-- B2: absolute summability. -/
theorem summable_norm (k : ℝ) (s : ℂ) (a : ℕ → ℝ) (hs : max 1 k < s.re) (ha : ∀ n, 1 ≤ a n)
    (h : ∀ n : ℕ, 2 ≤ n → a n + (a n) ^ k = n) :
    Summable (fun n : ℕ => ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s)‖) := by
  have hM1 : (1 : ℝ) ≤ max 1 k := le_max_left _ _
  have hr : 1 < s.re / max 1 k := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := ((s.re / max 1 k : ℝ) : ℂ)) (by simpa using hr)
  have hsum' := (hsum.norm).mul_left ((2 : ℝ) ^ (s.re / max 1 k))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le k s a hs ha h) hsum'

/-- The pieces of B3. -/
noncomputable def piece (s : ℂ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) *
    (Set.Ici (a n)).indicator (fun x : ℝ => (x : ℂ) ^ (-s - 1)) x

theorem inter_ae_eq (a : ℝ) (ha : 1 ≤ a) :
    (Set.Ioi (1 : ℝ) ∩ Set.Ici a : Set ℝ) =ᵐ[volume] Set.Ioi a := by
  rcases eq_or_lt_of_le ha with h1 | h1
  · subst h1
    have : (Set.Ioi (1 : ℝ) ∩ Set.Ici 1 : Set ℝ) = Set.Ioi 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
      exact ⟨fun h => h.1, fun h => ⟨h, h.le⟩⟩
    exact Filter.EventuallyEq.of_eq this
  · have : (Set.Ioi (1 : ℝ) ∩ Set.Ici a : Set ℝ) = Set.Ici a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h1 h, h⟩⟩
    exact (Filter.EventuallyEq.of_eq this).trans Ioi_ae_eq_Ici.symm

theorem integral_ind (s : ℂ) (a : ℝ) (hs : 0 < s.re) (ha : 1 ≤ a) :
    ∫ x in Set.Ioi (1 : ℝ), (Set.Ici a).indicator (fun x : ℝ => (x : ℂ) ^ (-s - 1)) x
      = (a : ℂ) ^ (-s) / s := by
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set (inter_ae_eq a ha),
    integral_Ioi_cpow_of_lt (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith)
      (by linarith)]
  rw [show -s - 1 + 1 = -s by ring, neg_div_neg_eq]

theorem integral_norm_ind (s : ℂ) (a : ℝ) (hs : 0 < s.re) (ha : 1 ≤ a) :
    ∫ x in Set.Ioi (1 : ℝ), ‖(Set.Ici a).indicator (fun x : ℝ => (x : ℂ) ^ (-s - 1)) x‖
      = a ^ (-s.re) / s.re := by
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set (inter_ae_eq a ha)]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ => x ^ (-s.re - 1))]
  · rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
    rw [show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
  · intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith) (le_of_lt hx)
    simp only
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp

theorem integrable_piece (s : ℂ) (a : ℕ → ℝ) (n : ℕ) (hs : 0 < s.re) :
    Integrable (piece s a n) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  have h : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt
      (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith) zero_lt_one
  have h2 : Integrable ((Set.Ici (a n)).indicator (fun x : ℝ => (x : ℂ) ^ (-s - 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := Integrable.indicator h measurableSet_Ici
  exact h2.const_mul _

theorem integral_piece (s : ℂ) (a : ℕ → ℝ) (n : ℕ) (hs : 0 < s.re) (ha : 1 ≤ a n) :
    ∫ x in Set.Ioi (1 : ℝ), piece s a n x
      = (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s) / s := by
  unfold piece
  rw [integral_const_mul, integral_ind s (a n) hs ha, mul_div_assoc]

theorem integral_norm_piece (s : ℂ) (a : ℕ → ℝ) (n : ℕ) (hs : 0 < s.re) (ha : 1 ≤ a n) :
    ∫ x in Set.Ioi (1 : ℝ), ‖piece s a n x‖
      = ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s)‖ * (s.re)⁻¹ := by
  unfold piece
  simp_rw [norm_mul]
  rw [integral_const_mul, integral_norm_ind s (a n) hs ha,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [Complex.neg_re]
  rw [div_eq_mul_inv, mul_assoc]

/-- B4: the pointwise identity. -/
theorem tsum_piece (k : ℝ) (s : ℂ) (a : ℕ → ℝ)
    (h : ∀ n : ℕ, 2 ≤ n → a n + (a n) ^ k = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ k ↔ a n ≤ x))
    (x : ℝ) (hx : 1 < x) :
    ∑' n : ℕ, piece s a n x = (psi (x + x ^ k) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  have hy : 0 ≤ x + x ^ k := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) k
    linarith
  have key : ∀ n : ℕ, piece s a n x
      = if n ∈ Finset.range (Nat.floor (x + x ^ k) + 1) then
          (ArithmeticFunction.vonMangoldt n : ℂ) * (x : ℂ) ^ (-s - 1) else 0 := by
    intro n
    unfold piece
    by_cases hL : ArithmeticFunction.vonMangoldt n = 0
    · simp [hL]
    · have hn : 2 ≤ n := two_le_of_vonMangoldt_ne_zero n hL
      have h1 : n ∈ Finset.range (Nat.floor (x + x ^ k) + 1) ↔ a n ≤ x := by
        rw [Finset.mem_range, Nat.lt_add_one_iff, Nat.le_floor_iff hy]
        exact (h n hn).2 x hx
      by_cases h2 : a n ≤ x
      · rw [if_pos (h1.mpr h2), Set.indicator_of_mem (Set.mem_Ici.mpr h2)]
      · rw [if_neg (fun hh => h2 (h1.mp hh)),
          Set.indicator_of_notMem (fun hh => h2 (Set.mem_Ici.mp hh)), mul_zero]
  simp_rw [key]
  rw [tsum_eq_sum (s := Finset.range (Nat.floor (x + x ^ k) + 1))]
  · rw [psi]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    rw [if_pos hn]
  · intro n hn
    rw [if_neg hn]

theorem series :
    ∀ (k : ℝ) (s : ℂ) (a : ℕ → ℝ), max 1 k < s.re → (∀ n, 1 ≤ a n) →
      (∀ n : ℕ, 2 ≤ n → a n + (a n)^k = n ∧
        ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a n ≤ x)) →
      Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) ∧
      F s k = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s) := by
  intro k s a hs ha h
  have hσ : 0 < s.re := lt_of_lt_of_le zero_lt_one ((le_max_left 1 k).trans hs.le)
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hσ
  have hnorm := summable_norm k s a hs ha (fun n hn => (h n hn).1)
  have hsumm : Summable
      (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s)) :=
    hnorm.of_norm
  refine ⟨hsumm, ?_⟩
  have hsn : Summable (fun n : ℕ => ∫ x in Set.Ioi (1 : ℝ), ‖piece s a n x‖) := by
    have e : (fun n : ℕ => ∫ x in Set.Ioi (1 : ℝ), ‖piece s a n x‖)
        = fun n : ℕ =>
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s)‖ * (s.re)⁻¹ :=
      funext (fun n => integral_norm_piece s a n hσ (ha n))
    rw [e]
    exact hnorm.mul_right _
  have hswap : HasSum (fun n : ℕ => ∫ x in Set.Ioi (1 : ℝ), piece s a n x)
      (∫ x in Set.Ioi (1 : ℝ), ∑' n : ℕ, piece s a n x) :=
    hasSum_integral_of_summable_integral_norm (fun n => integrable_piece s a n hσ) hsn
  have e1 : (fun n : ℕ => ∫ x in Set.Ioi (1 : ℝ), piece s a n x)
      = fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s) / s :=
    funext (fun n => integral_piece s a n hσ (ha n))
  have e2 : ∫ x in Set.Ioi (1 : ℝ), ∑' n : ℕ, piece s a n x
      = ∫ x in Set.Ioi (1 : ℝ), (psi (x + x ^ k) : ℂ) * (x : ℂ) ^ (-s - 1) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => tsum_piece k s a h x hx)
  rw [e1, e2] at hswap
  have h3 := hswap.mul_left s
  have e3 : (fun n : ℕ => s * ((ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s) / s))
      = fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ) ^ (-s) := by
    funext n
    field_simp
  rw [e3] at h3
  rw [F]
  exact h3.tsum_eq.symm

end LabB

namespace LabC
open OMA.S_mo_358006

theorem aux_field (c l x : ℂ) (hc : c ≠ 0) : l * x⁻¹ = c * (l / (c * x)) := by
  rw [div_eq_mul_inv, mul_inv]
  have h : c * (l * (c⁻¹ * x⁻¹)) = (c * c⁻¹) * (l * x⁻¹) := by ring
  rw [h, mul_inv_cancel₀ hc, one_mul]

theorem one_term (s : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    (ArithmeticFunction.vonMangoldt n : ℂ) * ((((n : ℝ) / 2 : ℝ)) : ℂ)^(-s)
      = (2 : ℂ)^s * LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n := by
  have hn0 : n ≠ 0 := by omega
  have h2 : (2 : ℂ)^s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    exact Complex.exp_ne_zero _
  have hX : ((n : ℂ))^s = (2 : ℂ)^s * ((((n : ℝ) / 2 : ℝ)) : ℂ)^s := by
    have h := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := (n : ℝ) / 2)
      (by norm_num) (by positivity) s
    have e : (((2 : ℝ) : ℂ)) * ((((n : ℝ) / 2 : ℝ)) : ℂ) = (n : ℂ) := by
      push_cast
      ring
    rw [e] at h
    rw [h]
    norm_num
  rw [LSeries.term_of_ne_zero hn0, hX, Complex.cpow_neg]
  exact aux_field _ _ _ h2

theorem one
    (hB : ∀ (k : ℝ) (s : ℂ) (a : ℕ → ℝ), max 1 k < s.re → (∀ n, 1 ≤ a n) →
        (∀ n : ℕ, 2 ≤ n → a n + (a n)^k = n ∧
          ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a n ≤ x)) →
        Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) ∧
        F s k = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) :
    ∀ s : ℂ, 1 < s.re → F s 1 = -(2 : ℂ)^s * zetaLogDeriv s := by
  intro s hs
  have hmax : max (1 : ℝ) 1 < s.re := by
    rw [max_self]
    exact hs
  have h1 : ∀ n : ℕ, (1 : ℝ) ≤ (if 2 ≤ n then (n : ℝ) / 2 else 1) := by
    intro n
    split_ifs with hn
    · have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · exact le_rfl
  have h2 : ∀ n : ℕ, 2 ≤ n →
      (if 2 ≤ n then (n : ℝ) / 2 else 1) + (if 2 ≤ n then (n : ℝ) / 2 else 1)^(1 : ℝ) = n ∧
      ∀ x : ℝ, 1 < x →
        ((n : ℝ) ≤ x + x^(1 : ℝ) ↔ (if 2 ≤ n then (n : ℝ) / 2 else 1) ≤ x) := by
    intro n hn
    simp only [if_pos hn, Real.rpow_one]
    refine ⟨by ring, fun x _ => ?_⟩
    constructor <;> intro h <;> linarith
  obtain ⟨_, hF⟩ := hB 1 s (fun n : ℕ => if 2 ≤ n then (n : ℝ) / 2 else 1) hmax h1 h2
  rw [hF]
  have hterm : ∀ n : ℕ,
      (ArithmeticFunction.vonMangoldt n : ℂ) *
          (((if 2 ≤ n then (n : ℝ) / 2 else 1 : ℝ)) : ℂ)^(-s)
        = (2 : ℂ)^s * LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n := by
    intro n
    by_cases hn : 2 ≤ n
    · rw [if_pos hn]
      exact one_term s n hn
    · rw [if_neg hn]
      have h01 : n = 0 ∨ n = 1 := by omega
      rcases h01 with rfl | rfl
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero one_ne_zero]
        simp
  rw [tsum_congr hterm, tsum_mul_left]
  have hL : (∑' n : ℕ, LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n)
      = -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [hL, zetaLogDeriv]
  ring

theorem symm
    (hA : ∀ k : ℝ, ∃ a : ℕ → ℝ, (∀ n, 1 ≤ a n) ∧
        (∀ n : ℕ, 2 ≤ n → a n + (a n)^k = n ∧
          ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a n ≤ x)))
    (hB : ∀ (k : ℝ) (s : ℂ) (a : ℕ → ℝ), max 1 k < s.re → (∀ n, 1 ≤ a n) →
        (∀ n : ℕ, 2 ≤ n → a n + (a n)^k = n ∧
          ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a n ≤ x)) →
        Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) ∧
        F s k = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) :
    ∀ (k : ℝ) (s : ℂ), 0 < k → max 1 k < s.re → F s k = F (s / k) k⁻¹ := by
  intro k s hk hs
  obtain ⟨a, ha1, ha2⟩ := hA k
  have hk0 : k ≠ 0 := hk.ne'
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
  have ha0 : ∀ n, 0 ≤ a n := fun n => le_trans zero_le_one (ha1 n)
  have hb1 : ∀ n, (1 : ℝ) ≤ (a n)^k := fun n => Real.one_le_rpow (ha1 n) hk.le
  have hb2 : ∀ n : ℕ, 2 ≤ n → (a n)^k + ((a n)^k)^(k⁻¹) = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^(k⁻¹) ↔ (a n)^k ≤ x) := by
    intro n hn
    obtain ⟨he, hx⟩ := ha2 n hn
    refine ⟨?_, fun x hx1 => ?_⟩
    · rw [Real.rpow_rpow_inv (ha0 n) hk0]
      linarith
    · have hx0 : 0 ≤ x := by linarith
      have hy1 : 1 < x^(k⁻¹) := Real.one_lt_rpow hx1 (inv_pos.mpr hk)
      have hy0 : 0 ≤ x^(k⁻¹) := by linarith
      have hyk : (x^(k⁻¹))^k = x := Real.rpow_inv_rpow hx0 hk0
      have h := hx (x^(k⁻¹)) hy1
      rw [hyk] at h
      rw [add_comm x, h, ← Real.rpow_le_rpow_iff (ha0 n) hy0 hk, hyk]
  have hs1 : (1 : ℝ) < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hsk : k < s.re := lt_of_le_of_lt (le_max_right _ _) hs
  have hre : (s / (k : ℂ)).re = s.re / k := Complex.div_ofReal_re s k
  have hs' : max 1 k⁻¹ < (s / (k : ℂ)).re := by
    rw [hre, max_lt_iff]
    constructor
    · rw [lt_div_iff₀ hk]
      linarith
    · rw [inv_eq_one_div]
      exact div_lt_div_of_pos_right hs1 hk
  obtain ⟨_, hFa⟩ := hB k s a hs ha1 ha2
  obtain ⟨_, hFb⟩ := hB k⁻¹ (s / (k : ℂ)) (fun n => (a n)^k) hs' hb1 hb2
  rw [hFa, hFb]
  refine tsum_congr fun n => ?_
  have hexp : (k : ℂ) * -(s / (k : ℂ)) = -s := by
    field_simp
  have hpow : (((a n)^k : ℝ) : ℂ)^(-(s / (k : ℂ))) = (a n : ℂ)^(-s) := by
    rw [← Complex.cpow_mul_ofReal_nonneg (ha0 n) k, hexp]
  rw [hpow]

end LabC

namespace LabE

open OMA.S_mo_358006

theorem asc_eval (s : ℂ) (m : ℕ) :
    (ascPochhammer ℂ m).eval s = ∏ j ∈ Finset.range m, (s + (j : ℂ)) := by
  induction m with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

theorem choose_eq_weight (s : ℂ) (m : ℕ) :
    Ring.choose (s + (m : ℂ) - 1) m = binomialWeight s m := by
  rw [← Ring.multichoose_eq]
  have h1 : (m.factorial : ℂ) * Ring.multichoose s m = ∏ j ∈ Finset.range m, (s + (j : ℂ)) := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval, asc_eval]
  have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  unfold binomialWeight
  rw [← h1]
  field_simp

theorem binom :
    ∀ (s : ℂ) (t : ℝ), 0 ≤ t → t ≤ 1 / 2 →
      HasSum (fun m : ℕ => binomialWeight s m * (t : ℂ)^m) ((1 - (t : ℂ))^(-s)) := by
  intro s t ht0 ht1
  have hball : (t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht0]
    linarith
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum hball
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul,
    choose_eq_weight] at h
  rw [Complex.cpow_neg, ← one_div]
  exact h

theorem binom_norm :
    ∀ s : ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      Summable (fun m : ℕ => ‖binomialWeight s m‖ * t^m) ∧
      ∑' m : ℕ, ‖binomialWeight s m‖ * t^m ≤ C := by
  intro s
  have hhalf : Summable (fun m : ℕ => ‖binomialWeight s m‖ * (1 / 2 : ℝ)^m) := by
    have h0 := (binom s (1 / 2) (by norm_num) le_rfl).summable
    have h := summable_norm_iff.mpr h0
    refine h.congr ?_
    intro m
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ⟨∑' m : ℕ, ‖binomialWeight s m‖ * (1 / 2 : ℝ)^m, ?_⟩
  intro t ht0 ht1
  have hle : ∀ m : ℕ, ‖binomialWeight s m‖ * t^m ≤ ‖binomialWeight s m‖ * (1 / 2 : ℝ)^m := by
    intro m
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht1 m) (norm_nonneg _)
  have hnn : ∀ m : ℕ, 0 ≤ ‖binomialWeight s m‖ * t^m := by
    intro m
    exact mul_nonneg (norm_nonneg _) (pow_nonneg ht0 m)
  have hsum : Summable (fun m : ℕ => ‖binomialWeight s m‖ * t^m) :=
    Summable.of_nonneg_of_le hnn hle hhalf
  exact ⟨hsum, hasSum_le hle hsum.hasSum hhalf.hasSum⟩

end LabE

namespace LabD
open OMA.S_mo_358006

/-- The threshold sequence for the exponent 0: `n - 1` for `n ≥ 2`, and `1` otherwise. -/
noncomputable def a0 (n : ℕ) : ℝ := if 2 ≤ n then (n : ℝ) - 1 else 1

/-- The double family: binomial weight times the L-series term at `s + m`. -/
noncomputable def u (s : ℂ) (n m : ℕ) : ℂ :=
  binomialWeight s m *
    LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (s + m) n

theorem a0_one_le (n : ℕ) : 1 ≤ a0 n := by
  unfold a0
  split_ifs with h
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    linarith
  · exact le_refl 1

theorem a0_spec (n : ℕ) (hn : 2 ≤ n) :
    a0 n + (a0 n) ^ (0 : ℝ) = n ∧
      ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x ^ (0 : ℝ) ↔ a0 n ≤ x) := by
  have h0 : a0 n = (n : ℝ) - 1 := by simp [a0, hn]
  rw [h0]
  refine ⟨by rw [Real.rpow_zero]; ring, fun x _ => ?_⟩
  rw [Real.rpow_zero]
  constructor <;> intro h <;> linarith

theorem t_bounds (n : ℕ) (hn : 2 ≤ n) : (0 : ℝ) ≤ 1 / (n : ℝ) ∧ 1 / (n : ℝ) ≤ 1 / 2 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · positivity
  · exact one_div_le_one_div_of_le (by norm_num) hnR

theorem term_eq (s : ℂ) (n m : ℕ) (hn : n ≠ 0) :
    LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (s + m) n
      = (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) * (((1 / (n : ℝ) : ℝ)) : ℂ) ^ m := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn', Complex.cpow_natCast, Complex.cpow_neg,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div, inv_pow,
    div_eq_mul_inv, mul_inv, mul_assoc]

theorem u_eq_zero (s : ℂ) (n m : ℕ) (hn : n < 2) : u s n m = 0 := by
  interval_cases n
  · simp [u]
  · simp [u, LSeries.term, ArithmeticFunction.vonMangoldt_apply_one]

theorem norm_u (s : ℂ) (n m : ℕ) (hn : n ≠ 0) :
    ‖u s n m‖ = ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)‖ *
      (‖binomialWeight s m‖ * (1 / (n : ℝ)) ^ m) := by
  have ht : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  rw [u, term_eq s n m hn, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg ht]
  ring

/-- D1: every row with `n ≥ 2` sums to the term of the threshold series. -/
theorem hasSum_row
    (hE1 : ∀ (s : ℂ) (t : ℝ), 0 ≤ t → t ≤ 1 / 2 →
        HasSum (fun m : ℕ => binomialWeight s m * (t : ℂ)^m) ((1 - (t : ℂ))^(-s)))
    (s : ℂ) (n : ℕ) (hn : 2 ≤ n) :
    HasSum (fun m : ℕ => u s n m)
      ((ArithmeticFunction.vonMangoldt n : ℂ) * (a0 n : ℂ) ^ (-s)) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨ht0, ht1⟩ := t_bounds n hn
  have h := (hE1 s (1 / (n : ℝ)) ht0 ht1).mul_left
    ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s))
  have ha : ((a0 n : ℝ) : ℂ) ^ (-s)
      = (n : ℂ) ^ (-s) * (1 - ((1 / (n : ℝ) : ℝ) : ℂ)) ^ (-s) := by
    have h0 : a0 n = (n : ℝ) * (1 - 1 / (n : ℝ)) := by
      have h00 : a0 n = (n : ℝ) - 1 := by simp [a0, hn]
      rw [h00]
      field_simp
    have h1 : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by linarith
    rw [h0, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hnpos.le h1,
      Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_one]
  have hfun : (fun m : ℕ => u s n m) = fun m : ℕ =>
      ((ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)) *
        (binomialWeight s m * (((1 / (n : ℝ) : ℝ)) : ℂ) ^ m) := by
    funext m
    rw [u, term_eq s n m hn0]
    ring
  rw [ha, ← mul_assoc, hfun]
  exact h

/-- D2: the double family is absolutely summable. -/
theorem summable_u
    (hE2 : ∀ s : ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
        Summable (fun m : ℕ => ‖binomialWeight s m‖ * t^m) ∧
        ∑' m : ℕ, ‖binomialWeight s m‖ * t^m ≤ C)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (Function.uncurry (u s)) := by
  obtain ⟨C, hC⟩ := hE2 s
  have hc : Summable (fun n : ℕ =>
      ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)‖) := by
    have h1 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    have h2 : LSeries.term (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s
        = fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) := by
      funext n
      exact LSeries.term_def₀ (by simp) s n
    rw [LSeriesSummable, h2] at h1
    exact summable_norm_iff.mpr h1
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun p => norm_nonneg _)]
  constructor
  · intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨ht0, ht1⟩ := t_bounds n hn
      have e : (fun m : ℕ => ‖Function.uncurry (u s) (n, m)‖) = fun m : ℕ =>
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)‖ *
            (‖binomialWeight s m‖ * (1 / (n : ℝ)) ^ m) :=
        funext (fun m => norm_u s n m (by omega))
      rw [e]
      exact (hC _ ht0 ht1).1.mul_left _
    · have h0 : (fun m : ℕ => ‖Function.uncurry (u s) (n, m)‖) = fun _ => 0 := by
        funext m
        show ‖u s n m‖ = 0
        rw [u_eq_zero s n m (by omega), norm_zero]
      rw [h0]
      exact summable_zero
  · refine Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun m => norm_nonneg _)) (fun n => ?_)
      (hc.mul_left |C|)
    by_cases hn : 2 ≤ n
    · obtain ⟨ht0, ht1⟩ := t_bounds n hn
      have e : (fun m : ℕ => ‖Function.uncurry (u s) (n, m)‖) = fun m : ℕ =>
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)‖ *
            (‖binomialWeight s m‖ * (1 / (n : ℝ)) ^ m) :=
        funext (fun m => norm_u s n m (by omega))
      rw [e, tsum_mul_left]
      calc ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)‖ *
              ∑' m : ℕ, ‖binomialWeight s m‖ * (1 / (n : ℝ)) ^ m
          ≤ ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)‖ * C :=
            mul_le_mul_of_nonneg_left (hC _ ht0 ht1).2 (norm_nonneg _)
        _ ≤ |C| * ‖(ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s)‖ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    · have h0 : (fun m : ℕ => ‖Function.uncurry (u s) (n, m)‖) = fun _ => 0 := by
        funext m
        show ‖u s n m‖ = 0
        rw [u_eq_zero s n m (by omega), norm_zero]
      rw [h0, tsum_zero]
      exact mul_nonneg (abs_nonneg C) (norm_nonneg _)

/-- Part D: the case `k = 0`. -/
theorem zero
    (hB : ∀ (k : ℝ) (s : ℂ) (a : ℕ → ℝ), max 1 k < s.re → (∀ n, 1 ≤ a n) →
        (∀ n : ℕ, 2 ≤ n → a n + (a n)^k = n ∧
          ∀ x : ℝ, 1 < x → ((n : ℝ) ≤ x + x^k ↔ a n ≤ x)) →
        Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s)) ∧
        F s k = ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * (a n : ℂ)^(-s))
    (hE1 : ∀ (s : ℂ) (t : ℝ), 0 ≤ t → t ≤ 1 / 2 →
        HasSum (fun m : ℕ => binomialWeight s m * (t : ℂ)^m) ((1 - (t : ℂ))^(-s)))
    (hE2 : ∀ s : ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
        Summable (fun m : ℕ => ‖binomialWeight s m‖ * t^m) ∧
        ∑' m : ℕ, ‖binomialWeight s m‖ * t^m ≤ C) :
    ∀ s : ℂ, 1 < s.re →
      Summable (fun m : ℕ => binomialWeight s m * zetaLogDeriv (s + m)) ∧
      F s 0 = -(∑' m : ℕ, binomialWeight s m * zetaLogDeriv (s + m)) := by
  intro s hs
  have hsum := summable_u hE2 s hs
  obtain ⟨_, hBF⟩ := hB 0 s a0 (by rw [max_eq_left zero_le_one]; exact hs) a0_one_le
    (fun n hn => a0_spec n hn)
  have hcol : ∀ m : ℕ, ∑' n : ℕ, u s n m = binomialWeight s m * (-(zetaLogDeriv (s + m))) := by
    intro m
    have hre : 1 < (s + (m : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h1 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre
    rw [LSeries] at h1
    simp only [u]
    rw [tsum_mul_left, h1, zetaLogDeriv, neg_div]
  have hrow : ∀ n : ℕ, ∑' m : ℕ, u s n m
      = (ArithmeticFunction.vonMangoldt n : ℂ) * (a0 n : ℂ) ^ (-s) := by
    intro n
    by_cases hn : 2 ≤ n
    · exact (hasSum_row hE1 s n hn).tsum_eq
    · have h0 : (fun m : ℕ => u s n m) = fun _ => 0 :=
        funext (fun m => u_eq_zero s n m (by omega))
      have hL : ArithmeticFunction.vonMangoldt n = 0 := by
        have hlt : n < 2 := by omega
        interval_cases n
        · simp
        · exact ArithmeticFunction.vonMangoldt_apply_one
      rw [h0, tsum_zero, hL, Complex.ofReal_zero, zero_mul]
  have hswap : ∑' (m : ℕ) (n : ℕ), u s n m = ∑' (n : ℕ) (m : ℕ), u s n m := hsum.tsum_comm
  have hcolsum : Summable (fun m : ℕ => ∑' n : ℕ, u s n m) := hsum.prod_symm.prod
  have hfun : (fun m : ℕ => binomialWeight s m * zetaLogDeriv (s + m))
      = fun m : ℕ => -(∑' n : ℕ, u s n m) := by
    funext m
    rw [hcol m]
    ring
  constructor
  · rw [hfun]
    exact hcolsum.neg
  · rw [hBF, hfun, tsum_neg, neg_neg, hswap]
    exact tsum_congr (fun n => (hrow n).symm)

end LabD

namespace LabA

/-- The statement: thresholds, the Dirichlet series, the reciprocal-parameter symmetry, and the two
closed forms put together. -/
theorem result : type_of% @OMA.S_mo_358006.main :=
  ⟨fun k s hs => by
      obtain ⟨a, h1, h2⟩ := LabA.thr k
      exact ⟨a, h1, h2, LabB.series k s a hs h1 h2⟩,
    LabC.symm LabA.thr LabB.series,
    fun s hs => ⟨LabC.one LabB.series s hs, LabD.zero LabB.series LabE.binom LabE.binom_norm s hs⟩⟩

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_358006.main := LabA.result
