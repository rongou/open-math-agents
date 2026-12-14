import OMAStatements.S_mo_301154
import Mathlib
open OMA.S_mo_301154
private theorem transfer {n} (P Q : Resolution n) (s : ℝ) (hs : s < 0) : ∃ C > (0:ℝ), ∀ u M, 0 ≤ M → Bound P u s M → Bound Q u s (C*M) := by
  let d := P.width + Q.width
  let a := (2:ℝ)^(-s)
  have ha : 1 ≤ a := Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨((2*d+1:ℕ):ℝ) * a^d * Q.K, by positivity [Q.positive], ?_⟩
  intro u M hM h j f
  let I := Finset.Icc (j-d) (j+d)
  have overlap (x) (hx : Q.cut j x ≠ 0) (k) (hk : P.cut k x ≠ 0) : k ∈ I := by
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra! hn
      have he : k+P.width < j-Q.width := by dsimp [d] at hn; omega
      have ht := (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) he)
      have hq := Q.lower j x hx (by omega)
      linarith [P.upper k x hk]
    · by_contra! hn
      have he : j+Q.width < k-P.width := by dsimp [d] at hn; omega
      have ht := (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) he)
      have hp := P.lower k x hk (by omega)
      linarith [Q.upper j x hx]
  have dec : Q.block j f = ∑ k ∈ I, P.block k (Q.block j f) := by
    ext x
    simp only [SchwartzMap.sum_apply, P.acts, Q.acts, ← Finset.sum_mul]
    by_cases hx : Q.cut j x = 0
    · simp [hx]
    · obtain ⟨N,hN⟩ := P.unity x
      let m := max N (j+d+1)
      have hi : I ⊆ Finset.range m := by
        intro k hk
        have := (Finset.mem_Icc.mp hk).2
        exact Finset.mem_range.mpr (by dsimp [m]; omega)
      have eqn := Finset.sum_subset hi (f := fun k => P.cut k x) (by intro k _ hki; by_contra hn; exact hki (overlap x hx k hn))
      rw [eqn, hN m (le_max_left ..), one_mul]
  rw [dec, map_sum]
  have hz : 0 ≤ size f := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  have hb : 0 ≤ size (Q.block j f) := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  have card : I.card ≤ 2*d+1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ k ∈ I, ‖u (P.block k (Q.block j f))‖ := norm_sum_le ..
    _ ≤ ∑ k ∈ I, M * a^(j+d) * (Q.K * size f) := by
      apply Finset.sum_le_sum
      intro k hk
      apply (h k _).trans
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (Finset.mem_Icc.mp hk).2) hM) (Q.uniform j f) hb (by positivity)
    _ = (I.card:ℝ) * (M * a^(j+d) * (Q.K * size f)) := by simp
    _ ≤ ((2*d+1:ℕ):ℝ) * (M * a^(j+d) * (Q.K * size f)) := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity [Q.positive])
    _ = _ := by change _ = _ * M * a^j * _; rw [pow_add]; ring
theorem OMA.solution : type_of% @OMA.S_mo_301154.main := by
  intro n _ P Q s hs
  obtain ⟨A,hA,ha⟩ := transfer P Q s hs
  obtain ⟨B,hB,hb⟩ := transfer Q P s hs
  refine ⟨max A B, lt_of_lt_of_le hA (le_max_left ..), ?_⟩
  intro u M hm
  have mono (R : Resolution n) (X : ℝ) (hx : X ≤ max A B) (h : Bound R u s (X*M)) : Bound R u s (max A B * M) := by
    intro j f
    have hz : 0 ≤ size f := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
    apply (h j f).trans
    gcongr
  exact ⟨fun h => mono Q A (le_max_left ..) (ha u M hm h), fun h => mono P B (le_max_right ..) (hb u M hm h)⟩
