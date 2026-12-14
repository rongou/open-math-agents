import OMAReductions.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
noncomputable section
open Complex MeasureTheory Set Filter Topology DirichletCharacter Metric
open scoped ArithmeticFunction.vonMangoldt BigOperators FourierTransform Real
namespace M
abbrev Ā {s : ℂ} (h : 1 < s.re) := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr h
abbrev ā {s : ℂ} (h : 1 < s.re) := ArithmeticFunction.LSeriesSummable_vonMangoldt h
abbrev Ă {s : ℂ} (h : 1 < s.re) := ArithmeticFunction.LSeries_zeta_eq_riemannZeta h
abbrev ă {n} := ArithmeticFunction.vonMangoldt_nonneg (n := n)
abbrev Ą {n} := ArithmeticFunction.vonMangoldt_le_log (n := n)
abbrev ą {x y z : ℝ} (h1 : 1 ≤ x) (h2 : y ≤ z) := Real.rpow_le_rpow_of_exponent_le h1 h2
abbrev Ć {a : ℂ} (h : a.re < 0) (c : ℝ) := integrableOn_exp_mul_complex_Ioi h c
abbrev ć {s : ℂ} (h : 1 ≤ s.re) := riemannZeta_ne_zero_of_one_le_re h
abbrev Ĉ := ArithmeticFunction.vonMangoldt
abbrev ĉ {N} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (h1 : χ ≠ 1 ∨ s ≠ 1) (h2 : 1 ≤ s.re) := LFunction_ne_zero_of_one_le_re χ h1 h2
abbrev Ċ {N} (χ : DirichletCharacter ℂ N) (a : ZMod N) := χ.norm_le_one a
abbrev ċ {x} := ArithmeticFunction.zeta_apply (x := x)
abbrev Č {E} [PseudoMetricSpace E] {x : E} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) := Metric.closedBall_subset_closedBall (x := x) h
abbrev č {x : ℝ} (h : 0 < x) (y : ℂ) := norm_cpow_eq_rpow_re_of_pos h y
abbrev Ď {a c : ℝ} (h1 : c < -1) (h2 : 0 < a) := integrableOn_Ioi_rpow_of_lt h1 h2
abbrev ď := ArithmeticFunction.moebius
abbrev Đ {x : ℝ} (h : 0 < x) := Real.log_le_sub_one_of_pos h
abbrev đ {α} [MulZeroClass α] [PartialOrder α] [MulPosMono α] {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_right h hc
abbrev Ē {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) := div_le_div_of_nonneg_right h1 h2
abbrev ē {α} [MulZeroClass α] [PartialOrder α] [PosMulMono α] {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) := mul_le_mul_of_nonneg_left h hc
abbrev Ĕ {N} [NeZero N] {χ : DirichletCharacter ℂ N} (h : χ ≠ 1) := differentiable_LFunction h
abbrev ĕ {n} (h : 0 < n) (s : ℂ) := norm_natCast_cpow_of_pos h s
abbrev Ė {f : ℕ → ℂ} {s : ℂ} {n} (h : n ≠ 0) := LSeries.term_of_ne_zero (f := f) (s := s) h
abbrev ė := ZMod.isUnit_iff_coprime
abbrev Ę {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_right h1 h2
abbrev ę {E} [PseudoMetricSpace E] {x : E} {r : ℝ} := @Metric.ball_subset_closedBall E _ x r
abbrev Ě := convex_halfSpace_re_gt
abbrev ě {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : E) {s : Set ℂ} := differentiableOn_const (𝕜 := ℂ) (s := s) c
abbrev Ĝ {a b : ℝ} (h1 : 0 ≤ a) (h2 : b ≤ 1) := mul_le_of_le_one_left h1 h2
abbrev ĝ {α} {a b : α} (h : a ∈ [b]) := List.mem_singleton.mp h
abbrev Ğ := Real.exp_one_lt_three
abbrev ğ := DirichletCharacter ℂ
abbrev Ġ {N} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (h : 1 < s.re) := LFunction_eq_LSeries χ h
abbrev ġ {x : ℝ} (h : 0 < x) (y : ℝ) := Real.rpow_def_of_pos h y
abbrev Ģ {α} {f : Filter α} {p : α → Prop} (h : ∀ x, p x) := Filter.Eventually.of_forall (f := f) h
abbrev ģ {R} [AddMonoidWithOne R] [CharZero R] {n : ℕ} (h : n ≠ 0) : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr h
abbrev Ĥ {α} (b : α) {a : α} {l : List α} (h : a ∈ l) := List.mem_cons_of_mem b h
abbrev ĥ {a : ℝ} (h : 1 ≤ a) : 0 < a := zero_lt_one.trans_le h
abbrev Ħ {x : ℂ} (h : x ≠ 0) (y : ℂ) := cpow_def_of_ne_zero h y
abbrev ħ {r : ℝ} (h : 0 ≤ r) := Real.norm_of_nonneg h
abbrev Ĩ {x y : ℝ} (h : x ≤ y) := Real.exp_le_exp.mpr h
abbrev ĩ {E} [PseudoMetricSpace E] {x : E} {r : ℝ} (h : 0 ≤ r) := Metric.mem_closedBall_self (x := x) h
abbrev Ī {α} [Preorder α] (a : α) := Filter.eventually_ge_atTop a
abbrev ī {x : ℂ} := differentiableAt_id (𝕜 := ℂ) (x := x)
abbrev Ĭ {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := DifferentiableOn ℂ f s
abbrev ĭ {a : ℝ} (h : a ≠ 0) : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr h
abbrev Į {n} (h : n ≠ 0) := Nat.pos_of_ne_zero h
abbrev į {α} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self
abbrev İ := normSq_eq_norm_sq
abbrev ı := measurable_ofReal
abbrev Ĳ {a : ℝ} := measurableSet_Ioi (a := a)
abbrev ĳ {a : ℝ} (h : 1 < a) : 0 < a := zero_lt_one.trans h
abbrev Ĵ {x : ℝ} (h : 0 < x) := Real.sqrt_pos.mpr h
abbrev ĵ {α β} [AddCommMonoid β] {s t : Finset α} {f g : α → β} (h1 : s = t) (h2 : ∀ x ∈ t, f x = g x) := Finset.sum_congr h1 h2
abbrev Ķ := Complex.exp_zero
abbrev ķ {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_nonneg h y
abbrev ĸ := Real.norm_eq_abs
abbrev Ĺ {a b : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ b) (n : ℕ) := pow_le_pow_left₀ h1 h2 n
abbrev ĺ {E} [NormedAddCommGroup E] {a : E} (h : a ≠ 0) : 0 < ‖a‖ := norm_pos_iff.mpr h
abbrev Ļ {R} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {n : ℕ} (h : 0 < n) : (0 : R) < n := Nat.cast_pos.mpr h
abbrev ļ {X Y} [TopologicalSpace X] [TopologicalSpace Y] {y : Y} := @continuous_const X Y _ _ y
abbrev Ľ {E} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (s : Set ℂ) := AnalyticOnNhd ℂ f s
abbrev ľ := Complex.exp_add
abbrev Ŀ {x : ℝ} (h : 1 ≤ x) := Real.log_nonneg h
abbrev ŀ {x y : ℝ} (h1 : 0 < x) (h2 : x ≤ y) := Real.log_le_log h1 h2
abbrev Ł {a b c d : ℝ} (h1 : 0 < b) (h2 : 0 < d) := div_le_div_iff₀ (a := a) (c := c) h1 h2
abbrev ł {R} [Semiring R] [PartialOrder R] [IsOrderedRing R] (n : ℕ) : (0 : R) ≤ n := Nat.cast_nonneg n
abbrev Ń {G} [AddGroup G] {a b : G} (h : a ≠ b) := sub_ne_zero.mpr h
abbrev ń {a b c : ℕ} := @Finset.mem_Icc ℕ _ _ a b c
abbrev Ņ := abs_re_le_norm
abbrev ņ := ofReal_natCast
abbrev Ň {E} [PseudoMetricSpace E] {x y : E} {r : ℝ} := @Metric.mem_closedBall E _ x y r
abbrev ň {G} [DivisionMonoid G] (a b : G) := div_eq_mul_inv a b
abbrev ŉ {a b : ℝ} (h : b ≤ a) : 0 ≤ a - b := sub_nonneg.mpr h
abbrev Ŋ := Complex.normSq
abbrev ŋ := starRingEnd ℂ
abbrev Ō := re_ofReal_mul
abbrev ō := continuous_re
abbrev Ŏ {x : ℝ} (h : 0 ≤ x) (y : ℝ) := Real.rpow_neg h y
abbrev ŏ := Real.one_rpow
abbrev Ő {α β} {f : α → β} {a : α} {l : List α} := @List.map_cons α β f a l
abbrev ő {α} [Add α] [Zero α] {a : α} {l : List α} := @List.sum_cons α _ _ a l
abbrev Œ := Real.rpow_two
abbrev œ := Finset.range
abbrev Ŕ := normSq_apply
abbrev ŕ {x y : ℝ} (h1 : x ≠ 0) (h2 : y ≠ 0) := Real.log_mul h1 h2
abbrev Ŗ := Real.log_exp
abbrev ŗ := Real.log_pow
abbrev Ř := Real.exp_pos
abbrev ř := Real.exp_add
abbrev Ś := Real.exp_neg
abbrev ś {E} [SeminormedAddCommGroup E] (a b : E) := dist_eq_norm a b
abbrev Ŝ {R} [AddMonoidWithOne R] : ((1 : ℕ) : R) = 1 := Nat.cast_one
abbrev ŝ {α β} {f : α → β} := @List.map_nil α β f
abbrev Ş {α} [Add α] [Zero α] := @List.sum_nil α _ _
abbrev ş {a : ℝ} (h : 0 ≤ a) := Nat.floor_le h
abbrev Š (a b : ℝ) := le_max_right a b
abbrev š {x : ℝ} (h : 0 ≤ x) (y : ℝ) := ofReal_cpow h y
abbrev Ţ := reCLM_apply
abbrev ţ := ofReal_zero
abbrev Ť {E} [SeminormedAddCommGroup E] (a : E) := norm_nonneg a
abbrev ť {z w : ℂ} (h1 : z.re = w.re) (h2 : z.im = w.im) := Complex.ext h1 h2
abbrev Ŧ (a b : ℝ) := le_max_left a b
abbrev ŧ := @Finset.Icc ℕ _
abbrev Ũ := ofReal_div
abbrev ũ := ofReal_one
abbrev Ū {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) := mul_le_mul h1 h2 hc hb
abbrev ū (n : ℕ) [NeZero n] := NeZero.pos n
abbrev Ŭ {a : ℝ} (h : 0 < a) := abs_of_pos h
abbrev ŭ {a b : ℝ} (h : -b ≤ a ∧ a ≤ b) := abs_le.mpr h
abbrev Ů := norm_real
abbrev ů := ofReal_re
abbrev Ű := ofReal_im
abbrev ű := cpow_zero
abbrev Ų := @sq_nonneg ℝ _ _ _
abbrev ų {a b : ℝ} (h : ¬ a < b) := not_lt.mp h
abbrev Ŵ {G} [Semigroup G] (a b c : G) := mul_assoc a b c
abbrev ŵ {a b : ℝ} (h : |a| ≤ b) := abs_le.mp h
abbrev Ŷ {E} [PseudoMetricSpace E] {x y : E} {r : ℝ} := @Metric.mem_ball E _ x y r
abbrev ŷ {E} [SeminormedRing E] [NormMulClass E] (a b : E) := norm_mul a b
abbrev Ÿ {E} [NormedDivisionRing E] (a b : E) := norm_div a b
abbrev Ź {M} [MulZeroClass M] (a : M) := mul_zero a
abbrev ź {M} [MulZeroClass M] (a : M) := zero_mul a
abbrev Ż {M} [AddZeroClass M] (a : M) := add_zero a
abbrev ż {G} [SubNegZeroMonoid G] (a : G) := sub_zero a
abbrev Ž {α} (a b : α) := eq_or_ne a b
abbrev ž {α β} [AddCommMonoid α] [TopologicalSpace α] (f : β → α) := Summable f
abbrev ſ {α β : Sort*} (f : α → β) {a₁ a₂ : α} (h : a₁ = a₂) := congrArg f h
abbrev ἀ := zero_re
abbrev ἁ {G} [DivInvMonoid G] (a : G) := one_div a
abbrev ἂ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) := div_pos ha hb
abbrev ἃ {M} [MulOneClass M] (a : M) := one_mul a
abbrev ἄ {M} [MulOneClass M] (a : M) := mul_one a
abbrev ἅ (n : ℕ) := NeZero n
abbrev ἆ := sub_re
abbrev ἇ := add_re
abbrev Ἀ := mul_re
abbrev Ἁ := one_re
abbrev Ἂ := inv_re
abbrev Ἃ := sub_im
variable (t : ℝ)
lemma Ô {s : ℂ} (ἰ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) : 1 / 4 < s.re := by
  have h := Ņ (s - (2 + I * t)); rw [Ŷ, ś] at ἰ
  norm_num [ἆ, ἇ, Ἀ] at h; linarith [neg_abs_le (s.re - 2)]
lemma ϵ {s : ℂ} (ἱ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) : ‖s‖ ≤ 4 + |t| := by
  rw [Ŷ, ś] at ἱ; have := norm_sub_norm_le s (2 + I * t); have ἰ := norm_add_le (2 : ℂ) (I * t); simp at ἰ; linarith
noncomputable def Ð {N : ℕ} [ἅ N] (χ : ğ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)
lemma ù {N : ℕ} [ἅ N] (χ : ğ N) (ἰ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    Ð χ k s = ∑ j : ZMod N, χ j * (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [Ð]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, χ.sum_eq_zero_of_ne_one ἰ, ź, ż]
lemma ώ {N : ℕ} [ἅ N] (χ : ğ N) (ἱ : χ ≠ 1) (k : ℕ) :
    Ĭ (Ð χ k) (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) := by
  have ἲ : N ≠ 1 := λ h ↦ by subst N; exact ἱ (Subsingleton.elim _ _)
  rw [show Ð χ k = λ s ↦ ∑ j : ZMod N, χ j * (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by funext s; exact ù χ ἱ k s]
  refine λ s _ ↦ (DifferentiableAt.fun_sum λ j _ ↦ ?_).differentiableWithinAt
  by_cases ἰ : j = 0
  · subst j; rw [χ.map_zero' ἲ]; simp
  · have ἳ : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := ģ (by have := (ZMod.val_ne_zero j).mpr ἰ; omega)
    have ἴ : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := ģ (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((ī.neg).const_cpow (Or.inl ἳ)).sub ((ī.neg).const_cpow (Or.inl ἴ))).const_mul (χ j)
lemma Ϧ {s : ℂ} {x y : ℝ} (ἲ : 1 ≤ x) (ἰ : x ≤ y) (Ô : (1 / 4 : ℝ) ≤ s.re) (ἶ : ‖s‖ ≤ 4 + |t|) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤ (4 + |t|) * (y - x) * x ^ (-5 / 4 : ℝ) := by
  have ἳ : -s ≠ 0 := λ h ↦ by have := neg_eq_zero.mp h; subst s; norm_num at Ô
  have ἴ := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (f := λ u : ℝ => (u : ℂ) ^ (-s)) (C := (4 + |t|) * x ^ (-5 / 4 : ℝ))
    (λ u ἱ ↦ (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one (ἲ.trans ἱ.1)).ne' ἳ).hasDerivWithinAt)
    (λ u ἱ ↦ by
      have ἵ : 0 < u := lt_of_lt_of_le zero_lt_one (ἲ.trans ἱ.1)
      rw [ŷ, norm_neg, č ἵ]
      exact Ū ἶ ((ą (ἲ.trans ἱ.1) (by simp; linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one ἲ) ἱ.1 (by norm_num))) (ķ ἵ.le _) (by positivity))
    (left_mem_Icc.mpr ἰ) (right_mem_Icc.mpr ἰ)
  rw [norm_sub_rev, ĸ, abs_of_nonneg (ŉ ἰ)] at ἴ
  linarith [show ((4 + |t|) * x ^ (-5 / 4 : ℝ)) * (y - x) = (4 + |t|) * (y - x) * x ^ (-5 / 4 : ℝ) by ring]
noncomputable def Ê (N k : ℕ) : ℝ :=
  (4 + |t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
lemma ã {N : ℕ} [ἅ N] (χ : ğ N) (Ἰ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (Ἱ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :
    ‖Ð χ k s‖ ≤ Ê t N k := by
  have Ἲ : N ≠ 1 := λ h ↦ by subst N; exact Ἰ (Subsingleton.elim _ _)
  rw [ù χ Ἰ]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := λ _ ↦ (4 + |t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) λ j _ ↦ ?_).trans_eq ?_)
  · by_cases ἴ : j = 0
    · subst j; rw [χ.map_zero' Ἲ]; simp only [ź, norm_zero]; positivity
    · have Ἳ := (ZMod.val_ne_zero j).mpr ἴ; have ἷ := j.val_lt; have ἵ := ū N
      have ἰ : k * N + j.val ≤ (k + 1) * N := by rw [Nat.add_mul, ἃ]; omega
      have ἱ : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
        rw [← Nat.cast_sub ἰ]; exact_mod_cast (show (k + 1) * N - (k * N + j.val) ≤ N by rw [Nat.add_mul, ἃ]; omega)
      have ἶ : ((k + 1 : ℕ) : ℝ) ≤ (k * N + j.val : ℕ) := by
        have Ἴ : k ≤ k * N := by simpa using Nat.mul_le_mul_left k ἵ
        exact_mod_cast (show k + 1 ≤ k * N + j.val by omega)
      have ἲ := Ϧ t (show (1 : ℝ) ≤ (k * N + j.val : ℕ) by exact_mod_cast (show 1 ≤ k * N + j.val by omega))
        (show ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) by exact_mod_cast ἰ) (Ô t Ἱ).le (ϵ t Ἱ)
      have ἳ : ((k * N + j.val : ℕ) : ℝ) ^ (-5 / 4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) ἶ (by norm_num)
      rw [ŷ]
      exact (Ĝ (Ť _) (χ.norm_le_one j)).trans (ἲ.trans
        (Ū (ē ἱ (by positivity)) ἳ (ķ (by positivity) _) (by positivity)))
  · simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Ê]; ring
noncomputable def Î {N : ℕ} [ἅ N] (χ : ğ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, Ð χ k s
lemma à (N : ℕ) : ž (Ê t N) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))).mul_left ((4 + |t|) * (N : ℝ) ^ 2)
lemma ò {N : ℕ} [ἅ N] (χ : ğ N) (ἰ : χ ≠ 1) :
    Ĭ (Î χ) (ball (2 + I * t : ℂ) (7 / 4 : ℝ)) :=
  Complex.differentiableOn_tsum_of_summable_norm (à t N)
    (λ k ↦ ώ t χ ἰ k) isOpen_ball (λ k _ ἱ ↦ ã t χ ἰ k ἱ)
lemma â {N : ℕ} [ἅ N] (χ : ğ N) (ἵ : N ≠ 1) {s : ℂ} (ἴ : 1 < s.re) :
    χ.LFunction s = Î χ s := by
  have ἰ : (λ n : ℕ ↦ χ n) 0 = 0 := by simpa using χ.map_zero' ἵ
  have ἲ : ž (λ n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by rw [← funext (LSeries.term_def₀ ἰ s)]; exact LSeriesSummable_of_one_lt_re χ ἴ
  have ἱ : ∀ (j : ZMod N) (k : ℕ), χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) = χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := λ j k ↦ by
    rw [show ((j.val + N * k : ℕ) : ZMod N) = j by simp [Nat.cast_add, Nat.cast_mul]]; congr 2; simp only [Nat.add_comm, Nat.mul_comm]
  have ἳ : ∀ j : ZMod N, ž (λ k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := λ j =>
    (ἲ.comp_injective λ _ _ h ↦ Nat.mul_left_cancel (ū N) (Nat.add_left_cancel h)).congr (ἱ j)
  calc χ.LFunction s = LSeries (χ ·) s := Ġ χ ἴ
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by rw [LSeries_def₀ ἰ]; exact tsum_congr λ n ↦ by rw [cpow_neg, ň]
    _ = ∑ j : ZMod N, ∑' k : ℕ, χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) := Nat.sumByResidueClasses ἲ N
    _ = ∑ j : ZMod N, ∑' k : ℕ, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := ĵ rfl λ j _ ↦ tsum_congr (ἱ j)
    _ = Î χ s := by unfold Î Ð; simpa only [Finset.mem_univ, ↓reduceIte] using (Summable.tsum_finsetSum (s := Finset.univ) λ j _ ↦ ἳ j).symm
lemma ϋ {N : ℕ} [ἅ N] (χ : ğ N) (ἰ : χ ≠ 1) {s : ℂ}
    (ἱ : s ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ)) : χ.LFunction s = Î χ s :=
  ((Ĕ ἰ).differentiableOn.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    ((ò t χ ἰ).analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
    (show (2 + I * t : ℂ) ∈ ball (2 + I * t : ℂ) (7 / 4 : ℝ) by rw [Ŷ]; norm_num)
    (by filter_upwards [(ō.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [Ἀ] : (2 + I * t : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
        exact â χ (by rintro rfl; exact ἰ (Subsingleton.elim _ _)) hz) ἱ
lemma ì {s : ℂ} (ἰ : 1 < s.re) :
    LSeries (λ n ↦ (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div ἰ
lemma Û {N : ℕ} [ἅ N]
    (χ : ğ N) {s : ℂ} (ἰ : 1 < s.re) :
    LSeries (λ n ↦ χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [Ġ χ ἰ, deriv_LFunction_eq_deriv_LSeries χ ἰ]
  exact LSeries_twist_vonMangoldt_eq χ ἰ
def Æ (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s
def Â {q : ℕ} [ἅ q] (χ : ğ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
lemma Å {s : ℂ} (ἰ : 1 < s.re) :
    Æ s = LSeries (λ n ↦ (Λ n : ℂ)) s :=
  (ì ἰ).symm
lemma Ã {q : ℕ} [ἅ q] (χ : ğ q)
    {s : ℂ} (ἰ : 1 < s.re) :
    Â χ s = LSeries (λ n ↦ χ n * (Λ n : ℂ)) s :=
  (Û χ ἰ).symm
lemma ϳ {f : ℕ → ℂ} (ἳ : ∀ n, ‖f n‖ ≤ 1) {σ : ℝ} (ἴ : 1 < σ) (t : ℝ) :
    ž (λ n : ℕ ↦ Λ n * (n : ℝ) ^ (-σ) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))).re) ∧
    (LSeries (λ n ↦ f n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ))).re =
      ∑' n : ℕ, Λ n * (n : ℝ) ^ (-σ) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))).re := by
  have ἰ : LSeriesSummable (λ n ↦ f n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
    refine Summable.of_norm ((ā (s := (σ : ℂ)) (by simpa)).norm.of_nonneg_of_le
      (λ _ ↦ Ť _) λ n ↦ ?_)
    rcases Ž n 0 with rfl | ἱ; · simp [LSeries.term]
    rw [Ė ἱ, Ė ἱ, Ÿ, Ÿ, ŷ,
      ĕ (Į ἱ),
      ĕ (Į ἱ)]
    simpa using Ē (Ĝ (Ť (Λ n : ℂ)) (ἳ n)) (by positivity)
  have ἲ : ∀ n : ℕ, (LSeries.term (λ k ↦ f k * (Λ k : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n).re =
      Λ n * (n : ℝ) ^ (-σ) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))).re := by
    intro n; rcases Ž n 0 with rfl | ἱ; · simp [LSeries.term]
    rw [Ė ἱ, ň, ← cpow_neg,
      show -((σ : ℂ) + I * (t : ℂ)) = ((-σ : ℝ) : ℂ) + -(I * (t : ℂ)) by push_cast; ring,
      cpow_add _ _ (ģ ἱ), ← ņ,
      ← š (ł n), ņ, ← Ŵ,
      show f n * (Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (t : ℂ))) =
        (((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * (f n * (n : ℂ) ^ (-(I * (t : ℂ)))) by push_cast; ring,
      Ō]
  refine ⟨by simpa [ἲ] using reCLM.summable ἰ, ?_⟩
  unfold LSeries; rw [← Ţ, reCLM.map_tsum ἰ]; exact tsum_congr ἲ
lemma Ö {σ : ℝ} (Ἲ : 1 < σ) (L : List (ℝ × (ℕ → ℂ) × ℝ))
    (Ἳ : ∀ p ∈ L, ∀ n, ‖p.2.1 n‖ ≤ 1)
    (ἶ : ∀ n : ℕ, n ≠ 0 → 0 ≤ (L.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum) :
    0 ≤ (L.map (λ p ↦ p.1 * (LSeries (λ n ↦ p.2.1 n * (Λ n : ℂ)) ((σ : ℂ) + I * (p.2.2 : ℂ))).re)).sum := by
  have ἵ : ∀ M : List (ℝ × (ℕ → ℂ) × ℝ), (∀ p ∈ M, ∀ n, ‖p.2.1 n‖ ≤ 1) →
      ž (λ n : ℕ ↦ Λ n * (n : ℝ) ^ (-σ) * (M.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum) ∧
      (M.map (λ p ↦ p.1 * (LSeries (λ n ↦ p.2.1 n * (Λ n : ℂ)) ((σ : ℂ) + I * (p.2.2 : ℂ))).re)).sum =
        ∑' n : ℕ, Λ n * (n : ℝ) ^ (-σ) * (M.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum := by
    intro M; induction M with
    | nil => intro _; simp [summable_zero]
    | cons a t ih =>
      intro ἷ
      obtain ⟨ἱ, ἳ⟩ := ϳ (ἷ a į) Ἲ a.2.2
      obtain ⟨ἲ, ἴ⟩ := ih (λ p Ἱ ↦ ἷ p (Ĥ a Ἱ))
      have ἰ : (λ n : ℕ ↦ Λ n * (n : ℝ) ^ (-σ) * ((a :: t).map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum) =
          λ n ↦ a.1 * (Λ n * (n : ℝ) ^ (-σ) * (a.2.1 n * (n : ℂ) ^ (-(I * (a.2.2 : ℂ)))).re) +
            Λ n * (n : ℝ) ^ (-σ) * (t.map (λ p ↦ p.1 * (p.2.1 n * (n : ℂ) ^ (-(I * (p.2.2 : ℂ)))).re)).sum := by
        funext n; simp only [Ő, ő]; ring
      refine ⟨ἰ ▸ (ἱ.mul_left a.1).add ἲ, ?_⟩
      rw [ἰ]; simp only [Ő, ő, ἳ, ἴ, ← tsum_mul_left,
        ← (ἱ.mul_left a.1).tsum_add ἲ]
  rw [(ἵ L Ἳ).2]; refine tsum_nonneg λ n ↦ ?_
  rcases Ž n 0 with rfl | Ἰ; · simp
  exact mul_nonneg (mul_nonneg (ă (n := n)) (ķ (ł n) _)) (ἶ n Ἰ)
lemma ϟ {z : ℂ} (ἰ : ‖z‖ = 1) : 0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have ἱ : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := ſ (· ^ 2) ἰ; rw [← İ, Ŕ] at this; linarith
  have ἲ : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [sq, Ἀ]; ring
  nlinarith [Ų (1 + z.re)]
lemma ç {q : ℕ} [ἅ q] (χ : ğ q)
    {σ : ℝ} (Ἰ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Æ (σ : ℂ)).re +
        4 * (Â χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Â (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := Ö Ἰ [(3, λ _ ↦ 1, 0), (4, λ n ↦ χ n, t), (1, λ n ↦ (χ ^ 2) n, 2 * t)]
    (by intro p ἵ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at ἵ
        rcases ἵ with rfl | rfl | rfl <;> simp [Ċ])
    λ n ἶ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, Ἁ, ἄ]
      by_cases ἰ : χ n = 0
      · have : (χ ^ 2) n = 0 := by rw [sq, MulChar.mul_apply, ἰ, ź]
        simp [ἰ, this]
      · obtain ⟨u, ἷ⟩ : IsUnit (n : ZMod q) := by by_contra ἴ; exact ἰ (χ.map_nonunit ἴ)
        set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
        have ἱ : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by rw [ĕ (Į ἶ)]; simp
        have ἲ : ‖z‖ = 1 := by rw [ŷ, ἱ, ἄ, ← ἷ]; exact χ.unit_norm_eq_one u
        have ἳ : (χ ^ 2) n * (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) = z ^ 2 := by
          rw [sq, MulChar.mul_apply, sq, show (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) =
            (n : ℂ) ^ (-(I * (t : ℂ))) * (n : ℂ) ^ (-(I * (t : ℂ))) by
            rw [← cpow_add _ _ (ģ ἶ)]; congr 1; push_cast; ring]; ring
        rw [ἳ]; linarith [ϟ ἲ]
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã χ (by simpa),
    Ã (χ ^ 2) (by simpa),
    show (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) by push_cast; ring]
  linarith
lemma è {f : ℂ → ℂ} {ἰ z : ℂ} {M R r : ℝ}
    (ἶ : 0 < R) (Ἲ : r < R) (Ἳ : Ĭ f (ball ἰ R))
    (Ô : ∀ w ∈ ball ἰ R, (f w).re ≤ M) (ὂ : ‖z - ἰ‖ ≤ r) :
    ‖f z - f ἰ‖ ≤ (2 * r / (R - r)) * (M - (f ἰ).re) := by
  have ἱ : z - ἰ ∈ ball (0 : ℂ) R := by rw [Ŷ, dist_zero_right]; linarith
  have Ἴ : 0 ≤ M - (f ἰ).re := ŉ (Ô ἰ (mem_ball_self ἶ))
  set g : ℂ → ℂ := λ w ↦ f (ἰ + w) - f ἰ
  have ἲ : Ĭ g (ball (0 : ℂ) R) :=
    (Ἳ.comp (ě ἰ |>.fun_add differentiableOn_id) λ w ἵ ↦ by
      simpa [Ŷ, ś] using ἵ).sub (ě _)
  have ἷ : ∀ ε : ℝ, 0 < ε → ‖f z - f ἰ‖ ≤ (2 * r / (R - r)) * (M - (f ἰ).re + ε) := λ ε Ἱ ↦ by
    have ἳ := Complex.borelCaratheodory_zero (by linarith : 0 < M - (f ἰ).re + ε) ἲ
      (λ w ἵ ↦ by
        have ἴ : ἰ + w ∈ ball ἰ R := by simpa [Ŷ, ś] using ἵ
        show (f (ἰ + w) - f ἰ).re ≤ _; rw [ἆ]; linarith [Ô _ ἴ])
      ἶ ἱ (by simp [g])
    have Ἰ : ‖z - ἰ‖ / (R - ‖z - ἰ‖) ≤ r / (R - r) := by
      rw [Ł (by linarith) (by linarith)]; nlinarith [Ť (z - ἰ)]
    have Ἵ := ē Ἰ (by linarith : 0 ≤ 2 * (M - (f ἰ).re + ε))
    simp only [g, add_sub_cancel] at ἳ
    linarith [show 2 * (M - (f ἰ).re + ε) * (‖z - ἰ‖ / (R - ‖z - ἰ‖)) = 2 * (M - (f ἰ).re + ε) * ‖z - ἰ‖ / (R - ‖z - ἰ‖) by ring,
      show 2 * (M - (f ἰ).re + ε) * (r / (R - r)) = (2 * r / (R - r)) * (M - (f ἰ).re + ε) by ring]
  refine le_of_forall_pos_le_add λ δ ὁ ↦ ?_
  have Ἶ : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith [Ť (z - ἰ)]) (by linarith)
  have Ἷ := ἷ (δ / (2 * r / (R - r) + 1)) (by positivity)
  have ὀ : (2 * r / (R - r)) * (δ / (2 * r / (R - r) + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f ἰ).re + δ / (2 * r / (R - r) + 1)) =
      (2 * r / (R - r)) * (M - (f ἰ).re) + (2 * r / (R - r)) * (δ / (2 * r / (R - r) + 1)) by ring]
lemma ό {f : ℂ → ℂ} {ἰ : ℂ} {M R : ℝ}
    (ἳ : 0 < R) (ἴ : Ĭ f (ball ἰ R))
    (Ô : ∀ w ∈ ball ἰ R, (f w).re ≤ M) :
    ‖deriv f ἰ‖ ≤ (2 / R) * (M - (f ἰ).re) := by
  have ἵ := (ἴ.differentiableAt (ball_mem_nhds ἰ ἳ)).hasDerivAt
  have ἶ : Tendsto (λ w : ℂ ↦ (f (ἰ + w) - f ἰ) / w) (𝓝[≠] 0) (𝓝 (deriv f ἰ)) :=
    ἵ.tendsto_slope_zero.congr' (Ģ λ _ ↦ by simp [div_eq_inv_mul])
  have ἷ : Tendsto (λ t : ℝ ↦ (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ἲ; exact ĭ (ne_of_gt ἲ))
  have ἱ : ContinuousAt (λ t : ℝ ↦ (2 / (R - t)) * (M - (f ἰ).re)) 0 :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using ἳ.ne')).mul continuousAt_const
  refine le_of_tendsto_of_tendsto (ἶ.comp ἷ).norm (by simpa using ἱ.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT ἳ] with t ἲ
  have Ἰ := è ἳ ἲ.2 ἴ Ô (z := ἰ + (t : ℂ)) (r := t) (by simp [ħ ἲ.1.le])
  dsimp only [Function.comp_apply]
  rw [Ÿ, Ů, ħ ἲ.1.le, div_le_iff₀ ἲ.1]
  linarith [show (2 / (R - t)) * (M - (f ἰ).re) * t = (2 * t / (R - t)) * (M - (f ἰ).re) by ring]
lemma ϝ {f : ℂ → ℂ} {ἰ z : ℂ} {M R r : ℝ}
    (Ἰ : 0 < R) (Ἳ : r < R) (ἶ : Ĭ f (closedBall ἰ R))
    (Ô : ∀ ζ ∈ closedBall ἰ R, (f ζ).re ≤ M) (Ἴ : ‖z - ἰ‖ ≤ r) :
    ‖deriv f z‖ ≤ (8 * R / (R - r) ^ 2) * (M - (f ἰ).re) := by
  have ἱ : ∀ w : ℂ, ‖w - ἰ‖ ≤ ‖w - z‖ + ‖z - ἰ‖ := λ w ↦ by
    have := norm_add_le (w - z) (z - ἰ); rwa [show (w - z) + (z - ἰ) = w - ἰ by ring] at this
  have ἲ : closedBall z ((R - r) / 2) ⊆ ball ἰ R := λ w ἵ ↦ by
    rw [Ŷ, ś]; rw [Ň, ś] at ἵ; linarith [ἱ w]
  have Ἱ : 0 ≤ M - (f ἰ).re := ŉ (Ô ἰ (ĩ Ἰ.le))
  have ἳ : ∀ w ∈ sphere z ((R - r) / 2), ‖f w - f ἰ‖ ≤ (4 * R / (R - r)) * (M - (f ἰ).re) := λ w ἵ ↦ by
    rw [mem_sphere, ś] at ἵ
    have ἴ := è Ἰ (by linarith : (R + r) / 2 < R)
      (ἶ.mono ę) (λ u Ἲ ↦ Ô u (ę Ἲ)) (show ‖w - ἰ‖ ≤ (R + r) / 2 by linarith [ἱ w])
    exact ἴ.trans (đ (by rw [show R - (R + r) / 2 = (R - r) / 2 by ring, Ł (by linarith) (by linarith)]; nlinarith) Ἱ)
  have ἷ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < (R - r) / 2)
    ⟨(ἶ.sub_const _).mono (ę.trans (ἲ.trans ę)),
     (ἶ.sub_const _).continuousOn.mono (closure_ball_subset_closedBall.trans (ἲ.trans ę))⟩ ἳ
  rw [deriv_sub_const] at ἷ
  refine ἷ.trans_eq ?_; field_simp [(by linarith : R - r ≠ 0)]; ring
def À (ἰ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ))
lemma Õ {ἰ ρ z : ℂ} {R : ℝ} (ἳ : 0 < R) (ἴ : ‖ρ - ἰ‖ < R) (ἵ : ‖z - ἰ‖ ≤ R) :
    (R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ) ≠ 0 := λ ἲ ↦ by
  have ἱ := ſ norm (sub_eq_zero.mp ἲ)
  rw [norm_pow, Ů, ħ ἳ.le, ŷ, norm_conj] at ἱ
  nlinarith [Ť (ρ - ἰ), Ť (z - ἰ)]
lemma ú {ἰ ρ z : ℂ} {R : ℝ} (ἶ : 0 < R) (ἷ : ‖ρ - ἰ‖ < R) (ἱ : z ∈ sphere ἰ R) :
    ‖À ἰ R ρ z‖ = 1 := by
  rw [mem_sphere, ś] at ἱ
  rw [À, Ÿ, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (Õ ἶ ἷ ἱ.le))]
  have ἲ : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ)‖ ^ 2 := by
    rw [← İ, ← İ]
    set a := ρ - ἰ; set w := z - ἰ
    have ἳ : Ŋ w = R ^ 2 := by rw [İ, ἱ]
    have ἴ : Ŋ (w - a) = Ŋ w - 2 * (w * ŋ a).re + Ŋ a := by
      rw [normSq_sub]; ring
    have Ô : ((R : ℂ) ^ 2 * ŋ (ŋ a * w)).re = R ^ 2 * (w * ŋ a).re := by
      rw [map_mul, conj_conj, show ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) by push_cast; rfl, Ō]
      have := conj_re (a * ŋ w); rw [map_mul, conj_conj, mul_comm] at this; rw [← this]
    have ἵ : Ŋ ((R : ℂ) ^ 2 - ŋ a * w) = R ^ 4 - 2 * R ^ 2 * (w * ŋ a).re + Ŋ a * Ŋ w := by
      rw [normSq_sub, map_pow, normSq_ofReal, map_mul, normSq_conj, Ô]; ring
    rw [show z - ρ = w - a by simp [a, w], map_mul, normSq_ofReal, ἴ, ἵ, ἳ]; ring
  nlinarith [Ť ((R : ℂ) * (z - ρ)), Ť ((R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ))]
lemma Ü {ἰ ρ : ℂ} {R : ℝ} (ἱ : 0 < R) :
    À ἰ R ρ ἰ = -(ρ - ἰ) / (R : ℂ) := by
  unfold À; simp only [sub_self, Ź, ż]; field_simp [ĭ ἱ.ne']; ring
lemma ð {ἰ ρ : ℂ} {R : ℝ} (ἱ : 0 < R) :
    ‖À ἰ R ρ ἰ‖ = ‖ρ - ἰ‖ / R := by
  rw [Ü ἱ, Ÿ, norm_neg, Ů, ħ ἱ.le]
lemma Ñ {ἰ ρ : ℂ} {R : ℝ} (ἲ : 0 < R) :
    HasDerivAt (À ἰ R ρ) (1 / (R : ℂ) - (ρ - ἰ) * ŋ (ρ - ἰ) / (R : ℂ) ^ 3) ἰ := by
  have ἱ := ĭ ἲ.ne'
  refine (((((hasDerivAt_id' ἰ).sub_const ρ).const_mul (R : ℂ)).div
    ((hasDerivAt_const ἰ ((R : ℂ) ^ 2)).fun_sub (((hasDerivAt_id' ἰ).sub_const ἰ).const_mul (ŋ (ρ - ἰ))))
    (by simp [pow_ne_zero 2 ἱ]))).congr_deriv ?_
  simp only [sub_self, Ź, ż, zero_sub, ἄ]; field_simp [ἱ]; ring
lemma Þ {ἰ ρ : ℂ} {R : ℝ} (ἳ : 0 < R) (ἱ : ρ ≠ ἰ) :
    (deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ).re =
      (ἰ - ρ).re * (1 / ‖ἰ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  have ἲ : deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ =
      1 / (ἰ - ρ) - ŋ (ἰ - ρ) / (R : ℂ) ^ 2 := by
    rw [(Ñ ἳ).deriv, Ü ἳ,
      show ŋ (ρ - ἰ) = -ŋ (ἰ - ρ) by rw [← map_neg]; congr 1; ring]
    field_simp [ĭ ἳ.ne', Ń ἱ.symm, Ń ἱ]; ring
  rw [ἲ, ἆ, ἁ, Ἂ, İ,
    show ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, conj_re]; ring
lemma ϖ {g : ℂ → ℂ} {ἰ : ℂ} {R r M₀ : ℝ}
    (὘ : 0 < r) (ἷ : r < R) (὜ : Ľ g (closedBall ἰ R))
    (ὐ : g ἰ ≠ 0) (Ὑ : ∀ z ∈ sphere ἰ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ closedBall ἰ r ∧ ρ ≠ ἰ ∧ g ρ = 0) ∧
      (∀ ρ ∈ closedBall ἰ r, g ρ = 0 → ρ ∈ L) ∧
      Ľ h (closedBall ἰ R) ∧
      (∀ z ∈ closedBall ἰ r, h z ≠ 0) ∧
      (∀ z ∈ closedBall ἰ R, g z = h z * (L.map (λ ρ ↦ À ἰ R ρ z)).prod) ∧
      (∀ z ∈ closedBall ἰ R, ‖h z‖ ≤ M₀) := by
  have Ἲ := lt_trans ὘ ἷ
  set q : ℝ := R / r
  obtain ⟨N, ὕ⟩ : ∃ N : ℕ, M₀ < ‖g ἰ‖ * q ^ N := by
    obtain ⟨N, ὕ⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div ὘).mpr ἷ)).eventually
      (eventually_gt_atTop (M₀ / ‖g ἰ‖))).exists
    exact ⟨N, by have := (div_lt_iff₀ (ĺ ὐ)).mp ὕ; linarith⟩
  have ἵ : ∀ {f : ℂ → ℂ}, Ľ f (closedBall ἰ R) →
      (∀ z ∈ sphere ἰ R, ‖f z‖ ≤ M₀) → ∀ z ∈ closedBall ἰ R, ‖f z‖ ≤ M₀ := λ Ἰ Ἴ z ὂ =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨(Ἰ.mono ę).differentiableOn, by rw [closure_ball ἰ Ἲ.ne']; exact Ἰ.continuousOn⟩
      (λ w ὑ ↦ Ἴ w (by
        rw [mem_sphere]
        have ὄ : w ∈ closedBall ἰ R := by rw [← closure_ball ἰ Ἲ.ne']; exact ὑ.1
        have Ὓ : w ∉ ball ἰ R := by rw [← interior_eq_iff_isOpen.mpr isOpen_ball]; exact ὑ.2
        exact le_antisymm (Ň.mp ὄ) (ų (Ŷ.not.mp Ὓ))))
      (by rwa [closure_ball ἰ Ἲ.ne'])
  have ὅ : ∀ (n : ℕ) (f : ℂ → ℂ), Ľ f (closedBall ἰ R) → f ἰ ≠ 0 →
      (∀ z ∈ sphere ἰ R, ‖f z‖ ≤ M₀) → M₀ < ‖f ἰ‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ closedBall ἰ r ∧ ρ ≠ ἰ) ∧
        Ľ h (closedBall ἰ R) ∧
        (∀ z ∈ closedBall ἰ r, h z ≠ 0) ∧
        (∀ z ∈ closedBall ἰ R, f z = h z * (L.map (λ ρ ↦ À ἰ R ρ z)).prod) ∧
        (∀ z ∈ closedBall ἰ R, ‖h z‖ ≤ M₀) := by
    intro n; induction n with
    | zero => intro f Ἰ _ Ἴ ὀ; simp only [pow_zero, ἄ] at ὀ; linarith [ἵ Ἰ Ἴ ἰ (ĩ Ἲ.le)]
    | succ k ih =>
      intro f Ἰ ὎ Ἴ ὀ
      by_cases ὆ : ∀ z ∈ closedBall ἰ r, f z ≠ 0
      · exact ⟨[], f, by simp, Ἰ, ὆, λ _ _ ↦ by simp, ἵ Ἰ Ἴ⟩
      · push Not at ὆; obtain ⟨ρ, ἱ, ἲ⟩ := ὆
        have ὇ : ρ ≠ ἰ := λ h ↦ ὎ (h ▸ ἲ)
        have ἶ : ‖ρ - ἰ‖ ≤ r := by simpa [Ň, ś] using ἱ
        have Ἵ : ‖ρ - ἰ‖ < R := lt_of_le_of_lt ἶ ἷ
        set Ἶ : ℂ → ℂ := λ z ↦ (((R : ℂ) ^ 2 - ŋ (ρ - ἰ) * (z - ἰ)) / (R : ℂ)) * dslope f ρ z
        have ὃ : Ľ Ἶ (closedBall ἰ R) := by
          have ὚ := isOpen_analyticAt ℂ f
          have Ὀ := ((Complex.differentiableOn_dslope (὚.mem_nhds (Ἰ ρ (Č ἷ.le ἱ)))).mpr
            (λ _ ὂ ↦ ὂ.differentiableAt.differentiableWithinAt)).analyticOnNhd ὚ |>.mono Ἰ
          exact (((analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
            analyticOnNhd_const λ _ _ ↦ ĭ Ἲ.ne').mul Ὀ)
        have Ἳ : ∀ z ∈ closedBall ἰ R, f z = Ἶ z * À ἰ R ρ z := λ z ὂ ↦ by
          have Ὀ : (z - ρ) * dslope f ρ z = f z := by simpa [ἲ] using sub_smul_dslope f ρ z
          have Ἷ := Õ Ἲ Ἵ (by simpa [Ň, ś] using ὂ)
          have Ὂ := ĭ Ἲ.ne'
          dsimp only [Ἶ, À]; rw [← Ὀ]; field_simp [Ὂ, Ἷ]
        have Ὃ : Ἶ ἰ ≠ 0 := λ ὔ ↦ ὎ (by rw [Ἳ ἰ (ĩ Ἲ.le), ὔ, ź])
        have Ὄ : ∀ z ∈ sphere ἰ R, ‖Ἶ z‖ ≤ M₀ := λ z ὂ ↦ by
          have ὄ := ſ norm (Ἳ z (sphere_subset_closedBall ὂ))
          rw [ŷ, ú Ἲ Ἵ ὂ, ἄ] at ὄ; exact ὄ ▸ Ἴ z ὂ
        have Ὅ : M₀ < ‖Ἶ ἰ‖ * q ^ k := by
          have ὄ := ſ norm (Ἳ ἰ (ĩ Ἲ.le))
          rw [ŷ, ð Ἲ] at ὄ
          have ὓ : ‖f ἰ‖ * q ≤ ‖Ἶ ἰ‖ := by
            rw [ὄ, show q = R / r by rfl, mul_div_assoc', div_le_iff₀ ὘, show ‖Ἶ ἰ‖ * (‖ρ - ἰ‖ / R) * R = ‖Ἶ ἰ‖ * ‖ρ - ἰ‖ by field_simp [Ἲ.ne']]
            exact ē ἶ (Ť _)
          calc M₀ < ‖f ἰ‖ * q ^ (k + 1) := ὀ
            _ = (‖f ἰ‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖Ἶ ἰ‖ * q ^ k := đ ὓ (by positivity)
        obtain ⟨L₁, h, ὖ, Ἱ, ἴ, ἳ, ὁ⟩ := ih Ἶ ὃ Ὃ Ὄ Ὅ
        exact ⟨ρ :: L₁, h, λ w ὑ ↦ (List.mem_cons.mp ὑ).elim (λ e ↦ e ▸ ⟨ἱ, ὇⟩) (ὖ w),
          Ἱ, ἴ, λ z ὂ ↦ by rw [Ἳ z ὂ, ἳ z ὂ, Ő, List.prod_cons]; ring, ὁ⟩
  obtain ⟨L, h, Ὁ, Ἱ, ἴ, ἳ, ὁ⟩ := ὅ N g ὜ ὐ Ὑ ὕ
  refine ⟨L, h, λ ρ ὒ ↦ ⟨(Ὁ ρ ὒ).1, (Ὁ ρ ὒ).2, ?_⟩, λ ρ ἱ ἲ ↦ ?_, Ἱ, ἴ, ἳ, ὁ⟩
  · rw [ἳ ρ (Č ἷ.le (Ὁ ρ ὒ).1),
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, ὒ, by simp [À]⟩), Ź]
  · have ὔ := (mul_eq_zero.mp (ἲ ▸ ἳ ρ (Č ἷ.le ἱ)).symm).resolve_left (ἴ ρ ἱ)
    obtain ⟨w, ὏, ὗ⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp ὔ)
    have Ἷ := Õ Ἲ ((by simpa [Ň, ś] using (Ὁ w ὏).1 : ‖w - ἰ‖ ≤ r).trans_lt ἷ)
      (by simpa [Ň, ś] using Č ἷ.le ἱ)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp ὗ).resolve_right Ἷ)).resolve_left (ĭ Ἲ.ne'))) ▸ ὏
lemma í {h : ℂ → ℂ} {ἰ : ℂ} {r : ℝ} (Ἰ : 0 < r)
    (ἷ : Ĭ h (ball ἰ r)) (ἲ : ∀ z ∈ ball ἰ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L ἰ = 0 ∧
      (∀ z ∈ ball ἰ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ ball ἰ r, cexp (L z) = h z / h ἰ) := by
  obtain ⟨F, Ἲ⟩ := ((ἷ.deriv isOpen_ball).div ἷ ἲ).isExactOn_ball
  set L : ℂ → ℂ := λ w ↦ F w - F ἰ
  have ἳ : ∀ z ∈ ball ἰ r, HasDerivAt L (deriv h z / h z) z := λ z ἶ ↦ (Ἲ z ἶ).sub_const _
  refine ⟨L, sub_self _, ἳ, λ z ἶ ↦ ?_⟩
  have ἴ : ∀ w ∈ ball ἰ r, HasDerivAt (λ x ↦ h x * cexp (-L x)) 0 w := λ w ἱ ↦ by
    refine ((ἷ.differentiableAt (isOpen_ball.mem_nhds ἱ)).hasDerivAt.mul (ἳ w ἱ).neg.cexp).congr_deriv ?_
    field_simp [ἲ w ἱ]; ring
  have ἵ := (convex_ball ἰ r).is_const_of_fderivWithin_eq_zero
    (λ w ἱ ↦ ((ἴ w ἱ).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
    (λ w ἱ ↦ by rw [fderivWithin_of_isOpen isOpen_ball ἱ, ((ἴ w ἱ).hasFDerivAt.restrictScalars ℝ).fderiv]; simp)
    ἶ (mem_ball_self Ἰ)
  simp only [L, sub_self, neg_zero, Ķ, ἄ] at ἵ
  have Ἱ : h z = h ἰ * cexp (L z) := by
    rw [← ἵ, Ŵ, ← ľ, neg_add_cancel, Ķ, ἄ]
  rw [Ἱ, mul_div_cancel_left₀ _ (ἲ ἰ (mem_ball_self Ἰ))]
lemma ϗ {ἱ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (ἴ : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) ἱ) (ἲ : ∀ ρ ∈ L, F ρ ἱ ≠ 0) :
    HasDerivAt (λ z ↦ (L.map (λ ρ ↦ F ρ z)).prod)
      ((L.map (λ ρ ↦ F ρ ἱ)).prod * (L.map (λ ρ ↦ F' ρ / F ρ ἱ)).sum) ἱ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ἰ : (λ z ↦ ((a :: t).map (λ ρ ↦ F ρ z)).prod) = λ z ↦ F a z * (t.map (λ ρ ↦ F ρ z)).prod := by funext z; simp
    rw [ἰ]
    refine ((ἴ a (į ..)).fun_mul (ih (λ ρ ἳ ↦ ἴ ρ (Ĥ a ἳ))
      (λ ρ ἳ ↦ ἲ ρ (Ĥ a ἳ)))).congr_deriv ?_
    simp only [Ő, List.prod_cons, ő]; field_simp [ἲ a (į ..)]
lemma û {g : ℂ → ℂ} {ἰ : ℂ} {R r M : ℝ}
    (Ὃ : 0 < r) (Ἱ : r < R) (ὤ : 1 ≤ M)
    (ὣ : Ľ g (closedBall ἰ R)) (὘ : g ἰ ≠ 0)
    (Ὑ : ∀ z ∈ closedBall ἰ R, ‖g z‖ ≤ M * ‖g ἰ‖)
    (ὃ : ∀ ρ ∈ closedBall ἰ r, g ρ = 0 → ρ.re ≤ ἰ.re)
    {S : List ℂ} (὚ : S.Nodup) (Ὕ : ∀ ρ ∈ S, ρ ∈ closedBall ἰ r ∧ g ρ = 0) :
    (-deriv g ἰ / g ἰ).re ≤ (2 / r) * Real.log M -
      (S.map (λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / R ^ 2)).sum := by
  have Ἲ := lt_trans Ὃ Ἱ
  obtain ⟨L, h, ὕ, ὂ, Ἷ, ἳ, ἴ, ὒ⟩ :=
    ϖ Ὃ Ἱ ὣ ὘ (λ z ἷ ↦ Ὑ z (sphere_subset_closedBall ἷ))
  have ὀ : ‖(L.map (λ ρ ↦ À ἰ R ρ ἰ)).prod‖ ≤ 1 := by
    have Ὄ : ∀ l : List ℂ, (∀ ρ ∈ l, ‖ρ - ἰ‖ ≤ R) → ‖(l.map (λ ρ ↦ À ἰ R ρ ἰ)).prod‖ ≤ 1 := λ l ↦ by
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ὜; simp only [Ő, List.prod_cons, ŷ]
        have ὞ : ‖À ἰ R a ἰ‖ ≤ 1 := by rw [ð Ἲ, div_le_one Ἲ]; exact ὜ a (į ..)
        exact (Ū ὞ (ih λ ρ ἱ ↦ ὜ ρ (Ĥ a ἱ)) (Ť _) zero_le_one).trans_eq (ἃ 1)
    exact Ὄ L λ ρ ἱ ↦ (by simpa [Ň, ś] using (ὕ ρ ἱ).1 : ‖ρ - ἰ‖ ≤ r).trans Ἱ.le
  have ὁ : ‖g ἰ‖ ≤ ‖h ἰ‖ := by
    have ὔ := ſ norm (ἴ ἰ (ĩ Ἲ.le)); rw [ŷ] at ὔ
    exact ὔ.le.trans (Ę (Ť _) ὀ)
  have ἲ := ἳ ἰ (ĩ Ὃ.le)
  obtain ⟨Log, Ὁ, ἵ, Ἰ⟩ := í Ὃ
    (Ἷ.mono (ę.trans (Č Ἱ.le))).differentiableOn
    (λ z ἷ ↦ ἳ z (ę ἷ))
  have ὖ : ‖deriv h ἰ / h ἰ‖ ≤ (2 / r) * Real.log M := by
    have ὔ := ό Ὃ (λ z ἷ ↦ (ἵ z ἷ).differentiableAt.differentiableWithinAt)
      (λ z ἷ ↦ by
        have Ὗ : rexp (Log z).re = ‖h z / h ἰ‖ := by rw [← norm_exp, Ἰ z ἷ]
        rw [← Ŗ (Log z).re, Ὗ]
        exact ŀ (by rw [Ÿ]; exact ἂ (ĺ (ἳ z (ę ἷ))) (ĺ ἲ))
          (by rw [Ÿ, div_le_iff₀ (ĺ ἲ)]
              exact (ὒ z (Č Ἱ.le (ę ἷ))).trans (ē ὁ (by linarith))))
    rwa [(ἵ ἰ (mem_ball_self Ὃ)).deriv, Ὁ, ἀ, ż] at ὔ
  have Ἳ : ∀ ρ ∈ L, À ἰ R ρ ἰ ≠ 0 := λ ρ ἱ ↦ by
    rw [Ü Ἲ]
    exact div_ne_zero (neg_ne_zero.mpr (Ń (ὕ ρ ἱ).2.1)) (ĭ Ἲ.ne')
  have Ὅ := ϗ (L := L)
    (F := λ ρ z ↦ À ἰ R ρ z) (F' := λ ρ ↦ deriv (À ἰ R ρ) ἰ)
    (λ ρ _ ↦ (Ñ Ἲ).congr_deriv (Ñ Ἲ).deriv.symm) Ἳ
  have ἶ : g =ᶠ[𝓝 ἰ] λ z ↦ h z * (L.map (λ ρ ↦ À ἰ R ρ z)).prod := by
    filter_upwards [closedBall_mem_nhds ἰ Ἲ] with z ἷ; exact ἴ z ἷ
  have ὅ : (L.map (λ ρ ↦ À ἰ R ρ ἰ)).prod ≠ 0 :=
    List.prod_ne_zero λ Ὂ ↦ by obtain ⟨ρ, ἱ, ὡ⟩ := List.mem_map.mp Ὂ; exact Ἳ ρ ἱ ὡ
  have ὆ : deriv g ἰ / g ἰ = deriv h ἰ / h ἰ + (L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ)).sum := by
    rw [ἶ.deriv_eq, ((Ἷ ἰ (ĩ Ἲ.le)).differentiableAt.hasDerivAt.fun_mul Ὅ).deriv,
      ἴ ἰ (ĩ Ἲ.le)]
    field_simp [ἲ, ὅ]
  set φ : ℂ → ℝ := λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / R ^ 2
  have Ἴ : ∀ ρ ∈ L, (deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ).re = φ ρ := λ ρ ἱ ↦ by
    rw [Þ Ἲ (ὕ ρ ἱ).2.1]
    have ὎ : (1 / (ἰ - ρ)).re = (ἰ - ρ).re / ‖ἰ - ρ‖ ^ 2 := by rw [ἁ, Ἂ, İ]
    dsimp only [φ]; rw [὎]; ring
  have Ἵ : ((L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ)).sum).re = (L.map φ).sum := by
    have Ὂ : ((L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ)).sum).re =
        (L.map (λ ρ ↦ (deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ).re)).sum := by
      simpa [List.map_map, Function.comp_def] using map_list_sum reAddGroupHom (L.map (λ ρ ↦ deriv (À ἰ R ρ) ἰ / À ἰ R ρ ἰ))
    rw [Ὂ]; congr 1; exact List.map_congr_left λ ρ ἱ ↦ Ἴ ρ ἱ
  have ὇ : ∀ ρ ∈ L, 0 ≤ φ ρ := λ ρ ἱ ↦ by
    obtain ⟨Ὂ, ὓ, ἷ⟩ := ὕ ρ ἱ
    rw [← Ἴ ρ ἱ, Þ Ἲ ὓ]
    have ὄ : 0 < ‖ἰ - ρ‖ := ĺ (Ń ὓ.symm)
    have ὗ : ‖ἰ - ρ‖ < R := by rw [norm_sub_rev]; exact (by simpa [Ň, ś] using Ὂ : ‖ρ - ἰ‖ ≤ r).trans_lt Ἱ
    exact mul_nonneg (by simp [ὃ ρ Ὂ ἷ]) (ŉ (by rw [ἁ, ἁ]; exact inv_anti₀ (sq_pos_of_pos ὄ) (Ĺ ὄ.le ὗ.le 2)))
  have ὏ : ∀ {A B : List ℂ}, A.Nodup → (∀ ρ ∈ A, ρ ∈ B) → (∀ ρ ∈ B, 0 ≤ φ ρ) → (A.map φ).sum ≤ (B.map φ).sum := by
    intro A; induction A with
    | nil => intro B _ _ Ὀ; exact List.sum_nonneg λ x ὢ => by obtain ⟨ρ, ἱ, rfl⟩ := List.mem_map.mp ὢ; exact Ὀ ρ ἱ
    | cons a t ih =>
      intro B ὐ ὑ Ὀ
      have Ἶ := List.nodup_cons.mp ὐ
      have Ὓ := ((List.perm_cons_erase (ὑ a (į ..))).map φ).sum_eq
      simp only [Ő, ő] at Ὓ ⊢
      rw [Ὓ]; linarith [ih Ἶ.2 (λ ρ ἱ ↦ (List.mem_erase_of_ne (λ e ↦ by subst e; exact Ἶ.1 ἱ)).mpr (ὑ ρ (Ĥ a ἱ)))
        (λ ρ ἱ ↦ Ὀ ρ (List.mem_of_mem_erase ἱ))]
  have ὠ := ὏ ὚ (λ ρ ἱ ↦ ὂ ρ (Ὕ ρ ἱ).1 (Ὕ ρ ἱ).2) ὇
  rw [show -deriv g ἰ / g ἰ = -(deriv g ἰ / g ἰ) by ring, ὆, neg_add, ἇ, neg_re, neg_re, Ἵ]
  linarith [(ŵ (Ņ (deriv h ἰ / h ἰ))).1]
def Á (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)
lemma õ {t : ℝ} (ἰ : 0 ≤ t) : 0 ≤ Á t :=
  ŉ (ş ἰ)
lemma Ϣ (t : ℝ) : Á t < 1 := by
  unfold Á
  linarith [Nat.lt_floor_add_one t]
lemma ϓ {t : ℝ} (ἰ : 0 ≤ t) : ‖((Á t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Ů, ħ (õ ἰ)]
  exact (Ϣ t).le
lemma ó : Measurable Á :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)
lemma ϒ :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by
  set A : Set ℂ := {s | 1 < s.re}
  set B : Set ℂ := {s | 0 < s.re ∧ 0 < s.im}
  set C : Set ℂ := {s | 0 < s.re ∧ s.im < 0}
  set D : Set ℂ := {s | 0 < s.re ∧ s.re < 1}
  have ἰ : IsPreconnected (((A ∪ B) ∪ C) ∪ D) :=
    ((((Ě 1).isPreconnected.union' ⟨2 + I, by simp, by simp⟩
      ((Ě 0).inter (convex_halfSpace_im_gt 0)).isPreconnected).union'
      ⟨2 - I, Or.inl (by simp), by simp⟩
      ((Ě 0).inter (convex_halfSpace_im_lt 0)).isPreconnected).union'
      ⟨(1 / 2 : ℂ) + I, Or.inl (Or.inr (by norm_num [B])), by norm_num [D]⟩
      ((Ě 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  convert ἰ using 1
  ext s; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff, mem_union, A, B, C, D]
  constructor
  · rintro ⟨Ô, ἳ⟩
    rcases lt_trichotomy s.re 1 with h | h | h
    · exact Or.inr ⟨Ô, h⟩
    · rcases lt_or_gt_of_ne (λ ἲ ↦ ἳ (ť h ἲ)) with ἲ | ἲ
      · exact Or.inl (Or.inr ⟨Ô, ἲ⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨Ô, ἲ⟩))
    · exact Or.inl (Or.inl (Or.inl h))
  · rintro (((h | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨by linarith, λ ἱ ↦ by subst ἱ; norm_num at h⟩
    · exact ⟨h1, λ ἱ ↦ by subst ἱ; norm_num at h2⟩
    · exact ⟨h1, λ ἱ ↦ by subst ἱ; norm_num at h2⟩
    · exact ⟨h1, λ ἱ ↦ by subst ἱ; norm_num at h2⟩
lemma ö {s : ℂ} (ἲ : 0 < s.re) :
    IntegrableOn (λ t : ℝ ↦ ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  refine (Ď (show -s.re - 1 < -1 by linarith) zero_lt_one).mono'
    (((ı.comp ó).mul
      (ı.pow_const (-s - 1))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Ĳ] with t ἱ
  have ἰ : 0 < t := ĳ ἱ
  rw [ŷ, č ἰ]
  exact Ĝ (ķ ἰ.le _) (ϓ ἰ.le)
lemma ϙ {s : ℂ} (ἷ : 0 < s.re) :
    IntegrableOn (λ t : ℝ ↦ ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) (Ioi (1 : ℝ)) ∧
    HasDerivAt (λ z : ℂ ↦ ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set ε : ℝ := s.re / 3
  have ἳ : 0 < ε := by positivity
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := λ z t ↦ ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (ball_mem_nhds s ἳ)
    (Ģ λ z ↦ ((ı.comp ó).mul (ı.pow_const (-z - 1))).aestronglyMeasurable)
    (ö ἷ)
    (((ı.comp ó).mul ((ı.comp Real.measurable_log).neg.mul (ı.pow_const (-s - 1)))).aestronglyMeasurable)
    ?_ ((Ď (by linarith : -ε - 1 < -1) zero_lt_one).const_mul ε⁻¹) ?_
  · filter_upwards [ae_restrict_mem Ĳ] with t ἱ z ἶ
    have ἰ : 0 < t := ĳ ἱ
    have ἴ : 2 * ε < z.re := by
      have := (Ņ (z - s)).trans_lt (by simpa [ś] using Ŷ.mp ἶ)
      simp only [ἆ] at this; dsimp only [ε] at this ⊢; linarith [(abs_sub_lt_iff.mp this).2]
    simp only [ŷ, norm_neg, Ů, ħ (Ŀ ἱ.le),
      ħ (õ ἰ.le), č ἰ]
    have ἲ : Real.log t ≤ ε⁻¹ * t ^ ε := by linarith [Real.log_le_rpow_div ἰ.le ἳ, show t ^ ε / ε = ε⁻¹ * t ^ ε by ring]
    refine (Ĝ (mul_nonneg (Ŀ ἱ.le) (ķ ἰ.le _)) (Ϣ t).le).trans ?_
    refine (đ ἲ (ķ ἰ.le _)).trans ?_
    rw [Ŵ, ← Real.rpow_add ἰ]
    exact ē (ą ἱ.le (by simp; linarith)) (by positivity)
  · filter_upwards [ae_restrict_mem Ĳ] with t ἱ z _
    have ἵ : HasDerivAt (λ w : ℂ ↦ (t : ℂ) ^ (-w - 1)) ((t : ℂ) ^ (-z - 1) * Complex.log (t : ℂ) * (-1)) z := by
      simpa using ((hasDerivAt_id z).neg.sub_const 1).const_cpow (Or.inl (ĭ (ĳ ἱ).ne'))
    refine (ἵ.const_mul _).congr_deriv ?_; dsimp only [Function.comp_apply]; rw [ofReal_log (ĳ ἱ).le]; ring
lemma Ϡ :
    Ľ (λ s : ℂ ↦ ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) {s : ℂ | 0 < s.re} :=
  DifferentiableOn.analyticOnNhd (λ _ ἰ ↦ (ϙ ἰ).2.differentiableAt.differentiableWithinAt)
    (isOpen_lt ļ ō)
lemma Ì {s : ℂ} (Ὄ : 0 < s.re) (Ὁ : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) = 1 - s * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have Ἷ : Ľ (λ z ↦ riemannZeta z - 1 / (z - 1)) U :=
    DifferentiableOn.analyticOnNhd (λ z ἷ ↦ ((differentiableAt_riemannZeta ἷ.2).sub
      ((differentiableAt_const 1).div (ī.sub (differentiableAt_const 1)) (Ń ἷ.2))).differentiableWithinAt)
      ((isOpen_lt ļ ō).sdiff isClosed_singleton)
  have ὀ : Ľ (λ z ↦ 1 - z * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U :=
    analyticOnNhd_const.sub (analyticOnNhd_id.mul (Ϡ.mono sdiff_subset))
  refine Ἷ.eqOn_of_preconnected_of_eventuallyEq ὀ ϒ
    ⟨by norm_num, by norm_num⟩
    (eventually_of_mem ((isOpen_lt ļ ō).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) λ z ἷ ↦ ?_) ⟨Ὄ, Ὁ⟩
  change 1 < z.re at ἷ
  have ὁ : 0 < z.re := ĳ ἷ
  have ἲ : z - 1 ≠ 0 := Ń λ h ↦ by rw [h, Ἁ] at ἷ; linarith
  have Ἰ : 1 - z ≠ 0 := λ h ↦ ἲ (by linear_combination -h)
  have ἱ : z ≠ 0 := λ h ↦ by rw [h, ἀ] at ὁ; linarith
  have ἰ := ö ὁ
  have Ἱ : ∀ n : ℕ, 1 ≤ n →
      z * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        (1 / (1 - z)) * (((n + 1 : ℕ) : ℂ) ^ (1 - z) - (n : ℂ) ^ (1 - z)) - ((n + 1 : ℕ) : ℂ) ^ (-z) := λ n Ὀ ↦ by
    have Ἲ : (0 : ℝ) < n := Ļ (by omega)
    have ἴ : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((t : ℂ) ^ (-z) - (n : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ ((n + 1 : ℕ) : ℝ) by rw [ae_iff]; simp [measure_singleton]] with t Ἵ ὆
      rw [uIoc_of_le (by exact_mod_cast Nat.le_succ n)] at ὆
      have ἳ : (0 : ℝ) < t := Ἲ.trans_le ὆.1.le
      have ὇ : Nat.floor t = n := (Nat.floor_eq_iff ἳ.le).mpr ⟨὆.1.le, by exact_mod_cast lt_of_le_of_ne ὆.2 Ἵ⟩
      simp only [Á, ὇, ofReal_sub, ņ, sub_mul]; congr 1
      rw [show (t : ℂ) * (t : ℂ) ^ (-z - 1) = (t : ℂ) ^ (1 + (-z - 1)) by rw [cpow_add _ _ (ĭ ἳ.ne'), cpow_one]]; congr 1; ring
    rw [ἴ, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := λ x : ℝ ↦ (x : ℂ) ^ (1 - z) / (1 - z) + (n : ℂ) * ((x : ℂ) ^ (-z) / z))
      (λ t Ἵ ↦ by
        rw [uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at Ἵ
        have ἳ : (0 : ℝ) < t := Ἲ.trans_le Ἵ.1
        have ὂ : ∀ w : ℂ, HasDerivAt (λ x : ℝ ↦ (x : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := λ w ↦ by
          simpa using ((hasDerivAt_id (t : ℂ)).cpow_const (c := w) (Or.inl (show 0 < (t : ℂ).re by simpa))).comp_ofReal
        refine (((ὂ (1 - z)).div_const (1 - z)).add (((ὂ (-z)).div_const z).const_mul (n : ℂ))).congr_deriv ?_
        rw [show (1 - z) - 1 = -z by ring]; field_simp [Ἰ, ἱ]; ring)
      (ContinuousOn.intervalIntegrable λ t Ἵ ↦ by
        rw [uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at Ἵ
        have ἳ : (0 : ℝ) < t := Ἲ.trans_le Ἵ.1
        exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ἳ.ne')).sub (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ἳ.ne')))).continuousWithinAt)]
    have ἵ : ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ (1 - z) = (k : ℂ) * (k : ℂ) ^ (-z) := λ k Ὂ ↦ by
      rw [show 1 - z = 1 + (-z) by ring, cpow_add _ _ (ģ (by omega)), cpow_one]
    simp only [ņ, ἵ (n + 1) (by omega), ἵ n Ὀ]; push_cast; field_simp [Ἰ, ἱ]; ring
  have ὃ : ∀ N : ℕ, 1 ≤ N →
      z * ∫ t in (1 : ℝ)..(N : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
        (1 / (1 - z)) * ((N : ℂ) ^ (1 - z) - 1) - (∑ k ∈ œ (N + 1), (k : ℂ) ^ (-z) - 1) := λ N Ἶ ↦ by
    have ἶ := intervalIntegral.sum_integral_adjacent_intervals_Ico Ἶ (a := λ n : ℕ ↦ (n : ℝ))
      (f := λ t : ℝ ↦ ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
      (λ k Ὂ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)).mpr
        (ἰ.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by exact_mod_cast Ὂ.1)))))
    simp only [Ŝ] at ἶ
    rw [← ἶ, Finset.mul_sum, ĵ rfl λ n Ὀ ↦ Ἱ n (Finset.mem_Ico.mp Ὀ).1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1; simpa using Finset.sum_Ico_sub (f := λ n : ℕ ↦ (n : ℂ) ^ (1 - z)) Ἶ
    · have Ὃ : ∑ k ∈ œ (N + 1), (k : ℂ) ^ (-z) = 1 + ∑ n ∈ Finset.Ico 1 N, ((n + 1 : ℕ) : ℂ) ^ (-z) := by
        rw [Finset.sum_range_succ', show ((0 : ℕ) : ℂ) ^ (-z) = 0 by simp [zero_cpow (neg_ne_zero.mpr ἱ)], Ż,
          ← Nat.sub_add_cancel Ἶ, Finset.sum_range_succ', zero_add, Ŝ, Complex.one_cpow, add_comm]
        congr 1; rw [Finset.sum_Ico_eq_sum_range]; refine ĵ rfl λ m _ ↦ by congr 1; push_cast; ring
      linear_combination -Ὃ
  have Ἳ : Tendsto (λ N : ℕ ↦ (N : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := λ N : ℕ ↦ (N : ℝ) ^ (1 - z.re))
      (by filter_upwards [Ī 1] with N Ἶ
          rw [norm_norm, ← ņ, č (Ļ (by omega))]; simp)
      (((tendsto_rpow_neg_atTop (show 0 < z.re - 1 by linarith)).comp tendsto_natCast_atTop_atTop).congr λ N ↦ by dsimp; congr 1; ring)
  have Ἴ : Tendsto (λ N : ℕ ↦ ∑ k ∈ œ (N + 1), (k : ℂ) ^ (-z)) atTop (𝓝 (riemannZeta z)) := by
    have ὄ := (Complex.summable_one_div_nat_cpow.mpr ἷ).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [← zeta_eq_tsum_one_div_nat_cpow ἷ] at ὄ
    exact ὄ.congr λ N ↦ ĵ rfl λ k _ ↦ by simp [cpow_neg]
  have ὅ := tendsto_nhds_unique
    ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 ἰ tendsto_natCast_atTop_atTop).const_mul z)
    ((((Ἳ.sub tendsto_const_nhds).const_mul (1 / (1 - z))).sub (Ἴ.sub tendsto_const_nhds)).congr'
      (by filter_upwards [Ī 1] with N Ἶ; exact (ὃ N Ἶ).symm))
  rw [show 1 / (1 - z) * (0 - 1) = 1 / (z - 1) by field_simp [Ἰ, ἲ]; ring] at ὅ; linear_combination ὅ
lemma Ú {a : ℝ} (ἵ : 1 ≤ a) {s : ℂ} (ἶ : 0 < s.re) :
    ‖∫ t in Ioi a, ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ἲ : 0 < a := ĥ ἵ
  have Ô : -s.re - 1 < -1 := by linarith
  have ἰ : IntegrableOn (λ t : ℝ ↦ t ^ (-s.re - 1)) (Ioi a) :=
    Ď Ô ἲ
  have ἱ : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt Ô ἲ]
    have ἷ : -s.re - 1 + 1 = -s.re := by ring
    rw [ἷ]; field_simp [ἶ.ne']
  calc ‖∫ t in Ioi a, ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ ἰ Ĳ λ t Ἰ ↦ ?_
        · exact ((ö ἶ).mono_set (Ioi_subset_Ioi ἵ)).norm
        · have ἳ : 0 < t := ἲ.trans Ἰ
          rw [ŷ, č ἳ]
          have ἴ : (-s - 1).re = -s.re - 1 := by simp
          rw [ἴ]
          exact Ĝ (ķ ἳ.le _) (ϓ ἳ.le)
    _ = a ^ (-s.re) / s.re := ἱ
lemma ä {σ : ℝ} (Ἰ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have ἰ : 0 < (σ : ℂ).re := by simp; linarith
  have ἲ : (σ : ℂ) ≠ 1 := λ h ↦ by have := ſ Complex.re h; simp at this; linarith
  have ἳ := ſ Complex.re (Ì ἰ ἲ)
  rw [ἆ, ἆ, Ἁ, Ō,
    show (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) by rw [← ũ, ← ofReal_sub, ← Ũ, ů]] at ἳ
  have ἴ : (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 / σ := by
    simpa [ŏ] using (re_le_norm _).trans (Ú le_rfl ἰ)
  have ἶ : 0 ≤ (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re := by
    rw [← Ţ, ← reCLM.integral_comp_comm (ö ἰ)]
    refine setIntegral_nonneg Ĳ λ t ἷ ↦ ?_
    have ἱ : 0 < t := ĳ ἷ
    rw [Ţ, show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring, ← š ἱ.le, ← ofReal_mul, ů]
    exact mul_nonneg (õ ἱ.le) (ķ ἱ.le _)
  have ἵ : σ * (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 := by
    have := ē ἴ (by linarith : 0 ≤ σ); rwa [mul_one_div_cancel (by linarith : σ ≠ 0)] at this
  refine ⟨riemannZeta_im_eq_zero_of_one_lt Ἰ, by linarith, ?_⟩
  have : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [(by linarith : σ - 1 ≠ 0)]; ring
  nlinarith
lemma Ò {f : ℕ → ℂ} (ἷ : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (Ἰ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have ἵ : 1 < (σ : ℂ).re := by simp [Ἰ]
  have ἳ : ∀ n : ℕ, ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖ ≤ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := λ n ↦ by
    rcases Ž n 0 with rfl | ἴ; · simp [LSeries.term]
    rw [Ė ἴ, Ÿ, ĕ (Į ἴ),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg ἴ, Ŏ (ł n), ň]
    exact Ĝ (inv_nonneg.mpr (ķ (ł n) σ)) (ἷ n)
  have ἰ : ž (λ n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) :=
    (Ā ἵ).norm.congr λ n ↦ by
      rcases Ž n 0 with rfl | ἴ; · simp [LSeries.term]
      rw [Ė ἴ, ċ, if_neg ἴ, Ŝ, Ÿ, norm_one,
        ĕ (Į ἴ), ů, if_neg ἴ, ἁ, Ŏ (ł n)]
  have ἱ : ž (λ n : ℕ ↦ ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) :=
    Summable.of_nonneg_of_le (λ _ ↦ Ť _) ἳ ἰ
  have ἲ : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← Ă ἵ]; unfold LSeries
    rw [← Ţ, reCLM.map_tsum (Ā ἵ)]
    refine tsum_congr λ n ↦ ?_
    rcases Ž n 0 with rfl | ἴ; · simp [LSeries.term]
    have ἶ : (0 : ℝ) < n := Ļ (Į ἴ)
    simp only [LSeries.term, ἴ, ↓reduceIte, ċ, Ŝ, Ţ]
    rw [show ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) by rw [← ņ, š ἶ.le],
      ← ũ, ← Ũ, ů, ἁ, Ŏ ἶ.le]
  rw [ἲ]; exact (norm_tsum_le_tsum_norm ἱ).trans (ἱ.tsum_le_tsum ἳ ἰ)
lemma ô (n : ℕ) : ‖(ď n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ď, h]
lemma ø {σ : ℝ} (ἳ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have ἲ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [ἳ]
  have ἵ : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← Ă ἲ]
    refine Ò (λ n ↦ ?_) ἳ t
    rcases Ž n 0 with rfl | ἷ
    · simp
    · simp [ἷ]
  have ἶ : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have ἰ := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius ἲ
    rw [Ă ἲ] at ἰ
    have ἱ : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (λ n ↦ (ď n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have ἴ : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        ć ἲ.le
      rw [div_eq_iff ἴ, mul_comm, ἰ]
    rw [ἱ]
    exact Ò ô ἳ t
  exact ⟨ἵ, ἶ, (ä ἳ).2.2⟩
lemma ϊ {σ : ℝ} (ὀ : 1 < σ) :
    (Æ (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have ἱ : 0 < (σ : ℂ).re := by simp; linarith
  have ἶ : (σ : ℂ) ≠ 1 := λ h ↦ by have := ſ Complex.re h; simp at this; linarith
  obtain ⟨ἳ, Ἰ⟩ := ϙ ἱ
  have Ἱ : riemannZeta =ᶠ[𝓝 (σ : ℂ)] λ z : ℂ ↦ 1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    filter_upwards [((isOpen_lt ļ ō).sdiff isClosed_singleton).mem_nhds ⟨ἱ, ἶ⟩] with z Ἵ
    linear_combination Ì Ἵ.1 Ἵ.2
  have ἰ : HasDerivAt (λ z : ℂ ↦ 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) :=
    ((((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (Ń ἶ)).congr_of_eventuallyEq (Ģ λ _ ↦ by simp)).congr_deriv (by ring)
  have Ἲ : deriv riemannZeta (σ : ℂ) = -1 / ((σ : ℂ) - 1) ^ 2 - (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
      (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [Ἱ.deriv_eq, ((ἰ.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul Ἰ)).deriv]; ring
  have Ἳ : (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re ≤ 1 / σ := by
    simpa [ŏ] using (re_le_norm _).trans (Ú le_rfl ἱ)
  have Ἴ : (∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re ≤ 0 := by
    rw [← Ţ, ← reCLM.integral_comp_comm ἳ]
    refine setIntegral_nonpos Ĳ λ t Ἶ ↦ ?_
    have ἲ : 0 < t := ĳ Ἶ
    rw [Ţ, show (t : ℂ) ^ (-(σ : ℂ) - 1) = ((t ^ (-σ - 1) : ℝ) : ℂ) by rw [show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring, š ἲ.le]]
    simp only [Ἀ, neg_re, ů, Ű, Complex.neg_im, Ź, ż, ź]
    linarith [mul_nonneg (õ ἲ.le) (mul_nonneg (Ŀ Ἶ.le) (ķ ἲ.le (-σ - 1)))]
  have ἷ : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have Ἷ : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
      rw [show ((σ : ℂ) - 1) ^ 2 = (((σ - 1) ^ 2 : ℝ) : ℂ) by push_cast; ring, neg_div, neg_re, ← ũ, ← Ũ, ů]
    rw [Ἲ]; simp only [neg_sub, ἆ, Ō, Ἷ]; nlinarith
  obtain ⟨ἴ, ἵ, _⟩ := ä ὀ
  unfold Æ
  rw [show riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) from ť (by simp) (by simp [ἴ]), div_ofReal_re]
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := div_le_div₀ (by positivity) ἷ (by positivity) ἵ
    _ = 1 / (σ - 1) + (σ - 1) / σ := by field_simp [(by linarith : σ - 1 ≠ 0), (by linarith : σ ≠ 0)]
    _ ≤ 1 / (σ - 1) + 1 := by linarith [(div_le_one (by linarith : 0 < σ)).mpr (by linarith : σ - 1 ≤ σ)]
def Ï (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))
def ü (z : ℂ) : ℂ :=
  -deriv Ï z / Ï z
lemma Ë {z : ℂ} (ἲ : 0 < z.re) (ἰ : z ≠ 1) :
    Ï z = (z - 1) * riemannZeta z := by
  unfold Ï
  rw [← Ì ἲ ἰ]
  have ἱ : z - 1 ≠ 0 := Ń ἰ
  field_simp [ἱ]
  ring
lemma ϡ : Ĭ Ï {z : ℂ | 0 < z.re} :=
  (ě 1).add ((differentiableOn_id.sub (ě 1)).mul
    ((ě 1).sub (differentiableOn_id.mul Ϡ.differentiableOn)))
lemma ϔ {z : ℂ} (Ἰ : 0 < z.re) (ἲ : z ≠ 1)
    (ἶ : riemannZeta z ≠ 0) :
    ü z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have ἳ : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt ļ ō).sdiff isClosed_singleton
  have ἴ : Ï =ᶠ[𝓝 z] λ w : ℂ ↦ (w - 1) * riemannZeta w := by
    filter_upwards [ἳ.mem_nhds ⟨Ἰ, ἲ⟩] with w ἷ
    exact Ë ἷ.1 ἷ.2
  have ἵ : HasDerivAt (λ w : ℂ ↦ (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta ἲ).hasDerivAt
  have ἰ : deriv Ï z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [ἴ.deriv_eq, ἵ.deriv, ἃ]
  unfold ü
  rw [ἰ, Ë Ἰ ἲ]
  have ἱ : z - 1 ≠ 0 := Ń ἲ
  field_simp [ἱ, ἶ]
  ring
def Í : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)
lemma ϰ : ž (λ k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ)) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
lemma å : (1 : ℝ) ≤ Í := by
  have ἰ : ((0 + 1 : ℕ) : ℝ) ^ (-5 / 4 : ℝ) = 1 := by simp
  rw [← ἰ]
  exact ϰ.le_tsum 0 (λ k _ ↦ by positivity)
lemma Ϙ {N : ℕ} [ἅ N]
    (χ : ğ N) (ἳ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (ἴ : z ∈ ball (2 + I * (t : ℂ)) (7 / 4 : ℝ)) :
    ‖χ.LFunction z‖ ≤ Í * (4 + |t|) * (N : ℝ) ^ 2 := by
  rw [ϋ t χ ἳ ἴ, Î]
  have ἰ : ž (Ê t N) :=
    à t N
  have ἱ : ž (λ k ↦ ‖Ð χ k z‖) :=
    ἰ.of_nonneg_of_le (λ _ ↦ Ť _)
      (λ k ↦ ã t χ ἳ k ἴ)
  refine (norm_tsum_le_tsum_norm ἱ).trans ?_
  refine (ἱ.tsum_le_tsum (λ k ↦ ã t χ ἳ k ἴ) ἰ).trans ?_
  have ἲ : (∑' k : ℕ, Ê t N k) =
      ((4 + |t|) * (N : ℝ) ^ 2) * Í := by
    unfold Ê Í
    exact tsum_mul_left
  rw [ἲ]
  linarith [show ((4 + |t|) * (N : ℝ) ^ 2) * Í = Í * (4 + |t|) * (N : ℝ) ^ 2 by ring]
lemma é {N : ℕ} [ἅ N]
    (χ : ğ N) (ἳ : χ ≠ 1) {σ t : ℝ} (ἴ : 1 < σ) (ἵ : σ ≤ 5 / 4)
    {z : ℂ} (ἶ : z ∈ closedBall ((σ : ℂ) + I * (t : ℂ)) (1 / 2 : ℝ)) :
    ‖χ.LFunction z‖ ≤ Í * (4 + |t|) * (N : ℝ) ^ 2 := by
  apply Ϙ χ ἳ t
  rw [Ŷ]
  rw [Ň] at ἶ
  have ἱ : dist ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ)) = 2 - σ := by
    rw [ś]
    have ἰ : ((σ : ℂ) + I * (t : ℂ)) - (2 + I * (t : ℂ)) = (((σ - 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [ἰ, Ů, ĸ, abs_of_neg (by linarith)]
    ring
  have ἲ := dist_triangle z ((σ : ℂ) + I * (t : ℂ)) (2 + I * (t : ℂ))
  linarith
lemma æ {f : ℕ → ℂ} (ἲ : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (ἳ : 1 < s.re) : LSeriesSummable f s := by
  have ἰ := (Ā ἳ).norm
  apply Summable.of_norm
  refine ἰ.of_nonneg_of_le (λ _ ↦ Ť _) λ n ↦ ?_
  rcases Ž n 0 with rfl | ἱ
  · simp [LSeries.term]
  · rw [Ė ἱ, Ė ἱ, ċ,
      if_neg ἱ, Ŝ, Ÿ, Ÿ, norm_one]
    exact Ē (ἲ n) (Ť _)
lemma ý {N : ℕ} [ἅ N] (χ : ğ N) {s : ℂ} (Ἰ : 1 < s.re) :
    χ.LFunction s * LSeries (λ n ↦ χ n * (ď n : ℂ)) s = 1 := by
  rw [Ġ χ Ἰ, ← LSeries_convolution'
    (æ (λ n ↦ χ.norm_le_one n) Ἰ)
    (æ (λ n ↦ by rw [ŷ]; exact mul_le_one₀ (χ.norm_le_one n) (Ť _) (ô n)) Ἰ)]
  have ἰ : LSeries.convolution (λ n : ℕ => χ n) (λ n : ℕ => χ n * (ď n : ℂ)) =
      λ n : ℕ ↦ if n = 1 then (1 : ℂ) else 0 := funext λ n ↦ by
    rw [LSeries.convolution_def]; rcases Ž n 0 with rfl | ἵ; · simp
    have ἲ : ∑ p ∈ n.divisorsAntidiagonal, χ p.1 * (χ p.2 * (ď p.2 : ℂ)) =
        χ n * ∑ p ∈ n.divisorsAntidiagonal, (ď p.2 : ℂ) := by
      rw [Finset.mul_sum]; exact ĵ rfl λ p ἷ ↦ by rw [← Ŵ, ← map_mul, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp ἷ).1]
    have ἱ : (∑ p ∈ n.divisorsAntidiagonal, (ď p.2 : ℂ)) = if n = 1 then (1 : ℂ) else 0 := by
      have ἳ := ſ (λ (f : ArithmeticFunction ℤ) ↦ (f n : ℂ)) ArithmeticFunction.coe_zeta_mul_moebius
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply, ċ,
        ArithmeticFunction.one_apply, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, Nat.cast_ite, Ŝ, Nat.cast_zero] at ἳ
      refine (ĵ rfl λ p ἷ ↦ ?_).trans ἳ
      have ἴ : p.1 ≠ 0 := λ Ἱ ↦ ἵ (by rw [← (Nat.mem_divisorsAntidiagonal.mp ἷ).1, Ἱ, ź])
      simp [ἴ]
    dsimp only; rw [ἲ, ἱ]; split_ifs with ἳ; · subst ἳ; simp
    · simp
  rw [ἰ]; unfold LSeries; rw [tsum_eq_single 1]; · simp [LSeries.term]
  · intro n ἵ; rcases Ž n 0 with rfl | ἶ
    · simp [LSeries.term]
    · simp [LSeries.term, ἶ, ἵ]
lemma ϐ {N : ℕ} [ἅ N] (χ : ğ N)
    {σ : ℝ} (ἳ : 1 < σ) (t : ℝ) :
    ‖1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ))‖ ≤ σ / (σ - 1) := by
  have ἴ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [ἳ]
  have ἰ := ý χ ἴ
  have ἲ : χ.LFunction ((σ : ℂ) + I * (t : ℂ)) ≠ 0 := by
    intro ἵ; rw [ἵ, ź] at ἰ; exact zero_ne_one ἰ
  have ἱ : 1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ)) =
      LSeries (λ n ↦ χ n * (ď n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
    rw [div_eq_iff ἲ, mul_comm, ἰ]
  rw [ἱ]
  refine (Ò (λ n ↦ ?_) ἳ t).trans (ä ἳ).2.2
  rw [ŷ]
  exact mul_le_one₀ (χ.norm_le_one n) (Ť _) (ô n)
lemma ß {N : ℕ} [ἅ N] (χ : ğ N)
    {σ : ℝ} (ἶ : 1 < σ) (t : ℝ) :
    ‖Â χ ((σ : ℂ) + I * (t : ℂ))‖ ≤ 1 / (σ - 1) + 1 := by
  have ἷ : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [ἶ]
  have ἳ : 1 < (σ : ℂ).re := by simp [ἶ]
  refine le_trans ?_ (ϊ ἶ)
  rw [Ã χ ἷ, Å ἳ]
  have ἰ := ā ἳ
  have ἱ : LSeriesSummable (λ n ↦ χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt ἷ
  unfold LSeries
  rw [← Ţ, reCLM.map_tsum ἰ]
  refine (norm_tsum_le_tsum_norm ἱ.norm).trans ?_
  refine ἱ.norm.tsum_le_tsum (λ n ↦ ?_) (reCLM.summable ἰ)
  rcases Ž n 0 with rfl | ἵ
  · simp [LSeries.term]
  · have ἴ : (0 : ℝ) < (n : ℝ) := Ļ (Į ἵ)
    simp only [LSeries.term, ἵ, ↓reduceIte, Ţ, Ÿ, ŷ,
      Ů, ħ ă,
      ĕ (Į ἵ),
      ἇ, ů, Ἀ, I_re, ź,
      I_im, Ű, Ź, ż, Ż]
    have ἲ : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← ņ, š ἴ.le]
    rw [ἲ, ← Ũ, ů]
    exact Ē
      (Ĝ ă (χ.norm_le_one n))
      (ķ ἴ.le σ)
lemma Ϥ {z : ℂ} (ἷ : 1 / 2 ≤ z.re) (Ἰ : z.re ≤ 2) :
    ‖Ï z‖ ≤ 10 * (|z.im| + 4) ^ 2 := by
  have ἱ : 0 < z.re := by linarith
  have ἰ := Ú (a := 1) le_rfl ἱ
  rw [ŏ] at ἰ
  have ἲ : ‖∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 2 :=
    ἰ.trans (by rw [div_le_iff₀ ἱ]; linarith)
  have ἶ : ‖z‖ ≤ |z.im| + 2 := by
    have h := norm_le_abs_re_add_abs_im z
    rw [Ŭ ἱ] at h; linarith
  have ἴ : ‖z - 1‖ ≤ |z.im| + 1 := by
    have h := norm_le_abs_re_add_abs_im (z - 1)
    simp only [ἆ, Ἁ, Ἃ, one_im, ż] at h
    have ἵ : |z.re - 1| ≤ 1 := ŭ ⟨by linarith, by linarith⟩
    linarith
  have ἳ : ‖(1 : ℂ) - z * ∫ t in Ioi (1 : ℝ),
      ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 1 + 2 * (|z.im| + 2) := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖z * ∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖z‖ * ‖∫ t in Ioi (1 : ℝ), ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by
          rw [norm_one, ŷ]
      _ ≤ 1 + (|z.im| + 2) * 2 := by gcongr
      _ = 1 + 2 * (|z.im| + 2) := by ring
  unfold Ï
  calc _ ≤ ‖(1 : ℂ)‖ + ‖(z - 1) * (1 - z * ∫ t in Ioi (1 : ℝ),
            ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))‖ := norm_add_le _ _
    _ = 1 + ‖z - 1‖ * ‖1 - z * ∫ t in Ioi (1 : ℝ),
            ((Á t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by rw [norm_one, ŷ]
    _ ≤ 1 + (|z.im| + 1) * (1 + 2 * (|z.im| + 2)) := by gcongr
    _ ≤ 10 * (|z.im| + 4) ^ 2 := by nlinarith [abs_nonneg z.im]
lemma ê {N : ℕ} (χ : ğ N) (ἰ : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 := by
  by_cases ἱ : IsUnit (n : ZMod N)
  · right
    have ἲ : (χ (n : ZMod N)) ^ 2 = 1 := by
      have := ſ (λ (ψ : ğ N) ↦ ψ (n : ZMod N)) ἰ
      rw [sq, MulChar.mul_apply, MulChar.one_apply ἱ] at this
      simpa [sq] using this
    exact sq_eq_one_iff.mp ἲ
  · left; exact MulChar.map_nonunit _ ἱ
lemma ϧ {N : ℕ} (χ : ğ N) (ἰ : χ ^ 2 = 1) (n : ℕ) :
    ŋ (χ n) = χ n := by
  rcases ê χ ἰ n with h | h | h <;> simp [h]
lemma Ϩ {f : ℂ → ℂ} {s d : ℂ}
    (ἱ : HasDerivAt f d (ŋ s)) :
    HasDerivAt (λ z ↦ ŋ (f (ŋ z))) (ŋ d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at ἱ ⊢
  have ἲ : Tendsto (λ t : ℂ ↦ ŋ ((ŋ t)⁻¹ •
      (f (ŋ s + ŋ t) - f (ŋ s)))) (𝓝[≠] 0) (𝓝 (ŋ d)) := by
    have ἰ : Tendsto (λ t : ℂ ↦ ŋ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ἳ
      exact λ ἴ ↦ ἳ (by simpa using ſ (ŋ) ἴ)
    exact (Complex.continuous_conj.tendsto d).comp (ἱ.comp ἰ)
  refine ἲ.congr' (Ģ λ t ↦ ?_)
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, conj_conj]
lemma Ϛ {N : ℕ} [ἅ N] (χ : ğ N) (ἶ : χ ≠ 1) (ἴ : χ ^ 2 = 1) (s : ℂ) :
    χ.LFunction (ŋ s) = ŋ (χ.LFunction s) := by
  set F : ℂ → ℂ := λ z ↦ ŋ (χ.LFunction (ŋ z))
  have ἰ : Ľ F univ :=
    (show Differentiable ℂ F from λ z ↦ (Ϩ (Ĕ ἶ (ŋ z)).hasDerivAt).differentiableAt).differentiableOn.analyticOnNhd isOpen_univ
  have ἳ := ἰ.eqOn_of_preconnected_of_eventuallyEq
    ((Ĕ ἶ).differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (2 : ℂ))
    (by filter_upwards [(isOpen_lt ļ ō).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z ἵ
        have ἱ : 1 < (ŋ z).re := by simpa using ἵ
        dsimp only [F]; rw [Ġ χ ἱ, Ġ χ ἵ]; unfold LSeries
        rw [show ŋ (∑' n, LSeries.term (λ m ↦ χ m) (ŋ z) n) = conjCLE.toContinuousLinearMap (∑' n, LSeries.term (λ m ↦ χ m) (ŋ z) n) from rfl,
          conjCLE.toContinuousLinearMap.map_tsum (χ.LSeriesSummable_of_one_lt_re ἱ)]
        refine tsum_congr λ n ↦ ?_; rcases Ž n 0 with rfl | ἷ; · simp [LSeries.term]
        simp only [LSeries.term, ἷ, ↓reduceIte, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_div₀, ϧ χ ἴ n]; congr 1
        have ἲ := cpow_conj (n : ℂ) z (by rw [← ņ, arg_ofReal_of_nonneg (ł n)]; exact Real.pi_ne_zero.symm)
        rw [conj_natCast] at ἲ; simpa using ſ (ŋ) ἲ) (mem_univ s)
  simpa [F] using ſ (ŋ) ἳ
lemma ñ {q : ℕ} [ἅ q]
    (χ : ğ q) (ἷ : χ ^ 2 = 1) {σ : ℝ} (Ἳ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Æ (σ : ℂ)).re +
        4 * (Â χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Æ ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h := Ö Ἳ [(3, λ _ ↦ 1, 0), (4, λ n ↦ χ n, t), (1, λ _ ↦ 1, 2 * t)]
    (by intro p Ἱ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at Ἱ
        rcases Ἱ with rfl | rfl | rfl <;> simp [Ċ])
    λ n ἶ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, Ἁ, ἄ]
      by_cases Ἰ : χ n = 0
      · have ἰ : ‖(n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ)))‖ = 1 := by rw [ĕ (Į ἶ)]; simp
        have := (ŵ ((Ņ _).trans_eq ἰ)).1
        simp only [Ἰ, ź, ἀ, Ź]; linarith
      · obtain ⟨u, Ἲ⟩ : IsUnit (n : ZMod q) := by by_contra ἵ; exact Ἰ (χ.map_nonunit ἵ)
        set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
        have ἱ : (χ n) ^ 2 = 1 := by
          have ἲ : (χ ^ 2) n = (1 : ğ q) n := by rw [ἷ]
          rw [sq, MulChar.mul_apply, MulChar.one_apply ⟨u, Ἲ⟩] at ἲ; rwa [sq]
        have ἰ : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by rw [ĕ (Į ἶ)]; simp
        have ἳ : ‖z‖ = 1 := by rw [ŷ, ἰ, ἄ, ← Ἲ]; exact χ.unit_norm_eq_one u
        have ἴ : (n : ℂ) ^ (-(I * ((2 * t : ℝ) : ℂ))) = z ^ 2 := by
          dsimp only [z]; rw [mul_pow, ἱ, ἃ, sq, ← cpow_add _ _ (ģ ἶ)]; congr 1; push_cast; ring
        rw [ἴ]; linarith [ϟ ἳ]
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã χ (by simpa),
    Å (by simpa),
    show (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) by push_cast; ring]
  linarith
lemma ϛ {q : ℕ} [ἅ q]
    (χ : ğ q) (_hsq : χ ^ 2 = 1) {σ : ℝ} (ἱ : 1 < σ) :
    0 ≤ (Æ (σ : ℂ)).re + (Â χ (σ : ℂ)).re := by
  have h := Ö ἱ [(1, λ _ ↦ 1, 0), (1, λ n ↦ χ n, 0)]
    (by intro p ἰ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at ἰ
        rcases ἰ with rfl | rfl <;> simp [Ċ])
    λ n _ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, ἄ, Ἁ]
      linarith [(ŵ ((Ņ _).trans (χ.norm_le_one n))).1]
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã χ (by simpa)]; linarith
lemma ϭ {ἲ ἳ : ℕ} [ἅ ἲ] [ἅ ἳ] [ἅ (Nat.lcm ἲ ἳ)]
    (ἰ : ğ ἲ) (ἱ : ğ ἳ)
    (Ἰ : ἰ ^ 2 = 1) (Ἱ : ἱ ^ 2 = 1) {σ : ℝ} (Ἶ : 1 < σ) :
    0 ≤ (Æ (σ : ℂ)).re + (Â ἰ (σ : ℂ)).re +
        (Â ἱ (σ : ℂ)).re + (Â (DirichletCharacter.mul ἰ ἱ) (σ : ℂ)).re := by
  have h := Ö Ἶ
    [(1, λ _ ↦ 1, 0), (1, λ n ↦ ἰ n, 0), (1, λ n ↦ ἱ n, 0), (1, λ n ↦ (DirichletCharacter.mul ἰ ἱ) n, 0)]
    (by intro p Ἲ n; simp only [List.mem_cons, List.not_mem_nil, or_false] at Ἲ
        rcases Ἲ with rfl | rfl | rfl | rfl <;> simp [Ċ])
    λ n _ ↦ by
      simp only [Ő, ŝ, ő, Ş, Ż, ţ,
        Ź, neg_zero, ű, ἃ, ἄ, Ἁ]
      have ἶ : (DirichletCharacter.mul ἰ ἱ) n = ἰ n * ἱ n := by
        by_cases ἴ : Nat.Coprime n (Nat.lcm ἲ ἳ)
        · obtain ⟨u, Ἳ⟩ := (ė n _).mpr ἴ
          dsimp only [DirichletCharacter.mul]
          rw [← Ἳ, MulChar.mul_apply,
            changeLevel_eq_cast_of_dvd ἰ (Nat.dvd_lcm_left ἲ ἳ) u,
            changeLevel_eq_cast_of_dvd ἱ (Nat.dvd_lcm_right ἲ ἳ) u,
            Ἳ, ZMod.cast_natCast (Nat.dvd_lcm_left ἲ ἳ), ZMod.cast_natCast (Nat.dvd_lcm_right ἲ ἳ)]
        · rw [(DirichletCharacter.mul ἰ ἱ).map_nonunit (by rwa [ė])]
          have ἷ : ¬ (Nat.Coprime n ἲ ∧ Nat.Coprime n ἳ) :=
            λ ⟨h1, h2⟩ ↦ ἴ ((h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd_mul ἲ ἳ))
          rw [not_and_or] at ἷ; rcases ἷ with h | h
          · rw [ἰ.map_nonunit (by rwa [ė]), ź]
          · rw [ἱ.map_nonunit (by rwa [ė]), Ź]
      have ἵ : ((DirichletCharacter.mul ἰ ἱ) n).re = (ἰ n).re * (ἱ n).re := by
        rw [ἶ, Ἀ, (show (ἰ n).im = 0 by rcases ê ἰ Ἰ n with h | h | h <;> simp [h]), (show (ἱ n).im = 0 by rcases ê ἱ Ἱ n with h | h | h <;> simp [h]), Ź, ż]
      have Ἴ := (ŵ ((Ņ _).trans (ἰ.norm_le_one n))).1
      have Ἵ := (ŵ ((Ņ _).trans (ἱ.norm_le_one n))).1
      rw [ἵ]; nlinarith
  simp only [Ő, ŝ, ő, Ş, Ż, ἃ,
    ţ, Ź, Ż] at h
  rw [Å (by simpa), Ã ἰ (by simpa),
    Ã ἱ (by simpa), Ã (DirichletCharacter.mul ἰ ἱ) (by simpa)]
  linarith
lemma Ϗ {ἱ ἲ : ℕ} [ἅ ἱ] [ἅ ἲ]
    (ἶ : ğ ἱ) (Ἲ : ğ ἲ)
    (Ἳ : ἶ.IsPrimitive) (Ἴ : Ἲ.IsPrimitive) (ἵ : ἶ ^ 2 = 1) (Ἵ : ἱ ≠ ἲ) :
    DirichletCharacter.mul ἶ Ἲ ≠ 1 := by
  have : ἅ (Nat.lcm ἱ ἲ) := ⟨Nat.lcm_ne_zero (NeZero.ne ἱ) (NeZero.ne ἲ)⟩
  intro Ἶ
  set ϫ := changeLevel (Nat.dvd_lcm_left ἱ ἲ) ἶ
  set ἳ := changeLevel (Nat.dvd_lcm_right ἱ ἲ) Ἲ
  have ἰ : ϫ ^ 2 = 1 := by
    dsimp only [ϫ]
    rw [← map_pow, ἵ, map_one]
  have ἴ : ϫ * ἳ = 1 := Ἶ
  have ἷ : ϫ = ἳ := by
    calc ϫ = ϫ * 1 := (ἄ _).symm
      _ = ϫ * (ϫ * ἳ) := by rw [ἴ]
      _ = ϫ ^ 2 * ἳ := by rw [sq, Ŵ]
      _ = ἳ := by rw [ἰ, ἃ]
  have Ἰ : ϫ.conductor = ἱ := by
    rw [conductor_changeLevel, Ἳ]
  have Ἱ : ἳ.conductor = ἲ := by
    rw [conductor_changeLevel, Ἴ]
  exact Ἵ (by rw [← Ἰ, ἷ, Ἱ])
def Ó : ℝ := max (8 * Í) 80
lemma î : (80 : ℝ) ≤ Ó := Š _ _
lemma ϱ : 8 * Í ≤ Ó := Ŧ _ _
def È : ℝ := 10 * (604 + 20 * Real.log Ó)
lemma Ø : (6040 : ℝ) ≤ È := by
  have ἰ : 0 ≤ Real.log Ó := Ŀ (by linarith [î])
  unfold È; linarith
lemma ϴ {L : ℝ} (Ἳ : 2 < L) :
    7 + 40 * (Real.log Ó + 2 * Real.log È + 5 * L) < È * L / 4 := by
  have ἱ : 0 < È := by linarith [Ø]
  have ἲ : Real.log (1000 : ℝ) ≤ 10 := by
    have ἳ : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have Ἱ := ŀ (by norm_num : (0 : ℝ) < 1000) ἳ
    rw [ŗ] at Ἱ
    have Ἴ : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast at Ἱ; linarith
  have ἷ : Real.log È ≤ 10 + È / 1000 := by
    have Ἰ : È = 1000 * (È / 1000) := by ring
    rw [Ἰ, ŕ (by norm_num) (by positivity)]
    have Ἲ := Đ (show 0 < È / 1000 by positivity)
    linarith
  have ἰ : 0 ≤ Real.log Ó := Ŀ (by linarith [î])
  have ἴ : 7 + 40 * (Real.log Ó + 2 * Real.log È + 5 * L) ≤
      (807 + 40 * Real.log Ó) + (2 / 25 : ℝ) * È + 200 * L := by
    linarith
  have ἵ : (807 + 40 * Real.log Ó) + (2 / 25 : ℝ) * È + 200 * L <
      (604 + 20 * Real.log Ó) * L + (1 / 25 : ℝ) * È * L := by
    nlinarith [ἰ, ἱ]
  have ἶ : (604 + 20 * Real.log Ó) * L + (1 / 25 : ℝ) * È * L =
      (7 / 50 : ℝ) * È * L := by
    unfold È; ring
  nlinarith [ἱ, Ἳ]
lemma ϯ {X : ℝ} (ἱ : 1 ≤ X) : (1 : ℝ) ≤ Ó * È ^ 2 * X ^ 5 := by
  have ἲ : (1 : ℝ) ≤ Ó := by linarith [î]
  have ἳ : (1 : ℝ) ≤ È ^ 2 := by have := Ø; nlinarith
  have ἴ : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ ἱ
  have ἰ : (1 : ℝ) ≤ Ó * È ^ 2 := by nlinarith
  nlinarith
lemma ϶ {X : ℝ} (ἲ : 0 < X) :
    Real.log (Ó * È ^ 2 * X ^ 5) = Real.log Ó + 2 * Real.log È + 5 * Real.log X := by
  have ἰ : 0 < Ó := by linarith [î]
  have ἱ : 0 < È := by linarith [Ø]
  rw [ŕ (by positivity) (by positivity),
    ŕ ἰ.ne' (by positivity),
    ŗ, ŗ]
  push_cast; ring
abbrev ë (Q : ℕ) (T t : ℝ) : ℂ := ((1 + 1 / (È * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ) + I * (t : ℂ)
abbrev ϲ (Q : ℕ) (T : ℝ) : ℝ := 8 * (Real.log Ó + 2 * Real.log È + 5 * Real.log ((Q : ℝ) * (T + 4)))
lemma ϩ {Q : ℕ} (ἲ : 2 ≤ Q) {T : ℝ} (ἳ : 2 ≤ T) : 2 < Real.log ((Q : ℝ) * (T + 4)) := by
  have ἱ : (2 : ℝ) ≤ Q := by exact_mod_cast ἲ
  have ἰ : rexp 2 < (Q : ℝ) * (T + 4) := by
    have := Ğ; rw [show (2 : ℝ) = 1 + 1 by norm_num, ř]; nlinarith [Ř 1]
  exact (Ŗ 2).symm.trans_lt (Real.log_lt_log (Ř 2) ἰ)
lemma Ç {N Q : ℕ} [ἅ N] (὆ : 2 ≤ Q) (ὒ : N ≤ Q * Q)
    (χ : ğ N) (Ἲ : χ ≠ 1) {T t : ℝ} (ὓ : 2 ≤ T) (ὕ : |t| ≤ 2 * (T + 1))
    {S : List ℂ} (Ἷ : S.Nodup) (὇ : ∀ ρ ∈ S, ρ ∈ closedBall (ë Q T t) (1 / 4) ∧ χ.LFunction ρ = 0) :
    (Â χ (ë Q T t)).re ≤ ϲ Q T + (S.length : ℝ) -
      (S.map (λ ρ ↦ (1 / (ë Q T t - ρ)).re)).sum := by
  set X : ℝ := (Q : ℝ) * (T + 4); set L := Real.log X; set δ := 1 / (È * L); set σ := 1 + δ; set ἰ := ë Q T t
  have Ὀ : (2 : ℝ) ≤ Q := by exact_mod_cast ὆
  have ὀ : (12 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have Ὁ := ϩ ὆ ὓ; have ὔ := Ø
  have Ἳ : 0 < δ := by dsimp [δ]; positivity
  have Ὂ : δ ≤ 1 / 4 := by dsimp [δ]; rw [Ł (by positivity) (by norm_num)]; nlinarith
  have ἱ : ἰ.re = σ := by simp [ἰ, ë, σ, δ, L, X]
  have ἲ : χ.LFunction ἰ ≠ 0 := ĉ χ (.inl Ἲ) (by rw [ἱ]; dsimp [σ]; linarith)
  have Ἴ : ∀ z ∈ closedBall ἰ (1 / 2), ‖χ.LFunction z‖ ≤ (Ó * È ^ 2 * X ^ 5) * ‖χ.LFunction ἰ‖ := λ z ὑ ↦ by
    have Ἰ := é χ Ἲ (by dsimp [σ]; linarith : 1 < σ) (by dsimp [σ]; linarith : σ ≤ 5 / 4) ὑ
    have ἳ := ϐ χ (by dsimp [σ]; linarith : 1 < σ) t
    rw [show σ - 1 = δ by dsimp [σ]; ring] at ἳ
    have ἴ : ‖1 / χ.LFunction ἰ‖ ≤ 2 / δ := ἳ.trans (Ē (by dsimp [σ]; linarith) Ἳ.le)
    have Ὃ : (N : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 := by
      have ὁ : (N : ℝ) ≤ (Q : ℝ) ^ 2 := by simpa [sq] using (show (N : ℝ) ≤ ((Q * Q : ℕ) : ℝ) by exact_mod_cast ὒ)
      calc (N : ℝ) ^ 2 ≤ ((Q : ℝ) ^ 2) ^ 2 := Ĺ (ł N) ὁ 2
        _ = (Q : ℝ) ^ 4 := by ring
    have Ὄ : (Q : ℝ) ^ 4 * (T + 4) ≤ X ^ 4 := by
      have ὁ := ē (one_le_pow₀ (by linarith : (1 : ℝ) ≤ T + 4) (n := 3)) (by positivity : 0 ≤ (Q : ℝ) ^ 4 * (T + 4))
      linarith [show (Q : ℝ) ^ 4 * (T + 4) * (T + 4) ^ 3 = X ^ 4 by dsimp [X]; ring]
    have Ὅ : L ≤ X := (Đ (by linarith)).trans (by linarith)
    have ὎ : 4 * Í ≤ Ó := by linarith [ϱ, å]
    have ἵ : Í * (4 + |t|) * (N : ℝ) ^ 2 * (2 / δ) ≤ Ó * È ^ 2 * X ^ 5 := by
      rw [show 2 / δ = 2 * È * L by dsimp [δ]; field_simp [(by linarith : L ≠ 0)]]
      have ὏ := å; have ὐ : 0 ≤ Ó := by linarith [î]
      calc Í * (4 + |t|) * (N : ℝ) ^ 2 * (2 * È * L)
          ≤ Í * (2 * (T + 4)) * (Q : ℝ) ^ 4 * (2 * È * L) := by gcongr; linarith
        _ = (4 * Í) * È * ((Q : ℝ) ^ 4 * (T + 4)) * L := by ring
        _ ≤ Ó * È ^ 2 * X ^ 4 * X := by gcongr; nlinarith
        _ = Ó * È ^ 2 * X ^ 5 := by ring
    refine (div_le_iff₀ (ĺ ἲ)).mp ?_
    rw [← Ÿ, show χ.LFunction z / χ.LFunction ἰ = χ.LFunction z * (1 / χ.LFunction ἰ) by ring, ŷ]
    exact (Ū Ἰ ἴ (Ť _) (by have := å; positivity)).trans ἵ
  have ἶ := û (r := 1 / 4) (R := 1 / 2) (by norm_num) (by norm_num) (ϯ (by linarith))
    ((Ĕ Ἲ).differentiableOn.analyticOnNhd isOpen_univ |>.mono (subset_univ _))
    ἲ Ἴ (λ ρ _ Ἵ ↦ by by_contra ἷ; push Not at ἷ; exact ĉ χ (.inl Ἲ) (by rw [ἱ] at ἷ; dsimp [σ] at ἷ; linarith) Ἵ)
    Ἷ ὇
  rw [show (2 : ℝ) / (1 / 4) = 8 by norm_num, ϶ (show 0 < X by linarith)] at ἶ
  have ὂ : (S.map (λ ρ ↦ (1 / (ἰ - ρ)).re)).sum - (S.length : ℝ) ≤
      (S.map (λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / (1 / 2 : ℝ) ^ 2)).sum := by
    have Ἱ : ∀ l : List ℂ, (∀ ρ ∈ l, ρ ∈ closedBall ἰ (1 / 4)) →
        (l.map (λ ρ ↦ (1 / (ἰ - ρ)).re)).sum - (l.length : ℝ) ≤
          (l.map (λ ρ ↦ (1 / (ἰ - ρ)).re - (ἰ - ρ).re / (1 / 2 : ℝ) ^ 2)).sum := λ l ↦ by
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ὅ; simp only [Ő, ő, List.length_cons, Nat.cast_add, Ŝ]
        have ὃ := ὅ a (į ..); rw [Ň, ś] at ὃ
        have Ô := (ŵ ((Ņ (a - ἰ)).trans ὃ)).1
        rw [ἆ] at Ô
        have ὄ : (ἰ - a).re / (1 / 2 : ℝ) ^ 2 ≤ 1 := by rw [ἆ, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
        linarith [ih λ ρ Ἶ ↦ ὅ ρ (Ĥ a Ἶ)]
    exact Ἱ S λ ρ Ἶ ↦ (὇ ρ Ἶ).1
  unfold Â; dsimp [ϲ]; linarith
lemma Ϝ {Q : ℕ} (Ὂ : 2 ≤ Q) {T γ : ℝ} (ὐ : 2 ≤ T) (ὓ : |γ| ≤ T + 1) :
    (Æ (ë Q T (2 * γ))).re ≤ ϲ Q T +
      (1 / (È * Real.log ((Q : ℝ) * (T + 4)))) / ((1 / (È * Real.log ((Q : ℝ) * (T + 4)))) ^ 2 + 4 * γ ^ 2) := by
  set X : ℝ := (Q : ℝ) * (T + 4); set L := Real.log X; set δ := 1 / (È * L); set σ := 1 + δ; set ἲ := ë Q T (2 * γ)
  have Ὃ : (2 : ℝ) ≤ Q := by exact_mod_cast Ὂ
  have ὇ : (12 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have Ὄ := ϩ Ὂ ὐ; have ὑ := Ø
  have Ἲ : 0 < δ := by dsimp [δ]; positivity
  have Ὅ : δ ≤ 1 / 4 := by dsimp [δ]; rw [Ł (by positivity) (by norm_num)]; nlinarith
  have ἰ : ἲ.re = σ := by simp [ἲ, ë, σ, δ, L, X]
  have ἳ : ἲ.im = 2 * γ := by simp [ἲ, ë]
  have ἱ : ἲ ≠ 1 := λ h ↦ by have := ſ Complex.re h; rw [ἰ, Ἁ] at this; dsimp [σ] at this; linarith
  have ἴ : riemannZeta ἲ ≠ 0 := ć (by rw [ἰ]; dsimp [σ]; linarith)
  have Ἵ : Ï ἲ ≠ 0 := by rw [Ë (by rw [ἰ]; dsimp [σ]; linarith) ἱ]; exact mul_ne_zero (Ń ἱ) ἴ
  have ὄ : Ľ Ï (closedBall ἲ (1 / 2)) :=
    (ϡ.analyticOnNhd (isOpen_lt ļ ō)).mono λ z Ἴ ↦ by
      rw [Ň, ś] at Ἴ
      have := (ŵ ((Ņ (z - ἲ)).trans Ἴ)).1
      rw [ἆ, ἰ] at this; change 0 < z.re; dsimp [σ] at this; linarith
  have ὅ : ∀ z ∈ closedBall ἲ (1 / 2), ‖Ï z‖ ≤ (Ó * È ^ 2 * X ^ 5) * ‖Ï ἲ‖ := λ z Ἴ ↦ by
    rw [Ň, ś] at Ἴ
    have Ô := ŵ ((Ņ (z - ἲ)).trans Ἴ)
    have Ἶ := ŵ ((abs_im_le_norm (z - ἲ)).trans Ἴ)
    rw [ἆ, ἰ] at Ô; rw [Ἃ, ἳ] at Ἶ
    have Ἷ : |z.im| + 4 ≤ 2 * (T + 4) := by
      have ὒ : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      have ὎ : |2 * γ| = 2 * |γ| := by rw [abs_mul, Ŭ two_pos]
      linarith [ŭ Ἶ]
    have ὀ : ‖Ï z‖ ≤ 40 * (T + 4) ^ 2 := by
      have := Ϥ (by dsimp [σ] at Ô; linarith : 1 / 2 ≤ z.re) (by dsimp [σ] at Ô; linarith : z.re ≤ 2)
      linarith [Ĺ (by positivity) Ἷ 2, show 10 * (2 * (T + 4)) ^ 2 = 40 * (T + 4) ^ 2 by ring]
    have ἷ : ‖1 / riemannZeta ἲ‖ ≤ 2 / δ := by
      have h := ø (show 1 < σ by dsimp [σ]; linarith) (2 * γ)
      rw [show σ - 1 = δ by dsimp [σ]; ring] at h
      exact (h.2.1.trans h.2.2).trans (Ē (by dsimp [σ]; linarith) Ἲ.le)
    have Ἰ : ‖1 / (ἲ - 1)‖ ≤ 1 / δ := by
      rw [Ÿ, norm_one]; refine one_div_le_one_div_of_le Ἲ ?_
      have := Ņ (ἲ - 1)
      rwa [ἆ, ἰ, Ἁ, show σ - 1 = δ by dsimp [σ]; ring, Ŭ Ἲ] at this
    have Ἱ : ‖1 / Ï ἲ‖ ≤ 2 / δ ^ 2 := by
      rw [Ë (by rw [ἰ]; dsimp [σ]; linarith) ἱ,
        show (1 : ℂ) / ((ἲ - 1) * riemannZeta ἲ) = (1 / (ἲ - 1)) * (1 / riemannZeta ἲ) by rw [div_mul_div_comm, ἃ], ŷ]
      exact (Ū Ἰ ἷ (Ť _) (by positivity)).trans_eq (by ring)
    have Ἳ : 40 * (T + 4) ^ 2 * (2 / δ ^ 2) ≤ Ó * È ^ 2 * X ^ 5 := by
      rw [show 2 / δ ^ 2 = 2 * È ^ 2 * L ^ 2 by dsimp [δ]; field_simp [(by linarith : L ≠ 0)]]
      have ὏ : (T + 4) ^ 2 ≤ X ^ 2 := Ĺ (by linarith) (by dsimp [X]; nlinarith) 2
      have Ὀ : L ^ 2 ≤ X ^ 2 := Ĺ (by linarith) ((Đ (by linarith)).trans (by linarith)) 2
      have Ὁ : X ^ 4 ≤ X ^ 5 := by linarith [ē (show (1 : ℝ) ≤ X by linarith) (by positivity : 0 ≤ X ^ 4), show X ^ 4 * X = X ^ 5 by ring]
      have := î
      calc 40 * (T + 4) ^ 2 * (2 * È ^ 2 * L ^ 2) = 80 * È ^ 2 * ((T + 4) ^ 2 * L ^ 2) := by ring
        _ ≤ Ó * È ^ 2 * (X ^ 2 * X ^ 2) := by gcongr
        _ = Ó * È ^ 2 * X ^ 4 := by ring
        _ ≤ Ó * È ^ 2 * X ^ 5 := by gcongr
    refine (div_le_iff₀ (ĺ Ἵ)).mp ?_
    rw [← Ÿ, show Ï z / Ï ἲ = Ï z * (1 / Ï ἲ) by ring, ŷ]
    exact (Ū ὀ Ἱ (Ť _) (by positivity)).trans Ἳ
  have ἵ := û (r := 1 / 4) (R := 1 / 2) (S := []) (by norm_num) (by norm_num) (ϯ (by linarith)) ὄ Ἵ ὅ
    (λ ρ _ ὃ ↦ by
      by_contra ἶ; push Not at ἶ; rw [ἰ] at ἶ
      have ὁ : ρ ≠ 1 := λ h ↦ by have := ſ Complex.re h; simp at this; dsimp [σ] at ἶ; linarith
      rw [Ë (by dsimp [σ] at ἶ; linarith) ὁ] at ὃ
      exact mul_ne_zero (Ń ὁ) (ć (by dsimp [σ] at ἶ; linarith)) ὃ)
    List.nodup_nil (by simp)
  simp only [ŝ, Ş, ż] at ἵ
  rw [show (2 : ℝ) / (1 / 4) = 8 by norm_num, ϶ (show 0 < X by linarith)] at ἵ
  have ὂ := ſ Complex.re (ϔ (by rw [ἰ]; dsimp [σ]; linarith) ἱ ἴ)
  rw [ἆ] at ὂ
  have ὆ : (1 / (ἲ - 1)).re = δ / (δ ^ 2 + 4 * γ ^ 2) := by
    rw [ἁ, Ἂ, Ŕ, ἆ, ἰ, Ἁ,
      Ἃ, ἳ, one_im, ż, show σ - 1 = δ by dsimp [σ]; ring]; ring
  unfold Æ ü at *; dsimp [ϲ]; linarith
def Ý : ℝ := 1 / (15 * È)
lemma þ : 0 < Ý := by unfold Ý; have := Ø; positivity
lemma ϥ : Ý ≤ 1 / 4 := by unfold Ý; rw [Ł (by linarith [Ø]) (by norm_num)]; linarith [Ø]
lemma ϣ {Q : ℕ} (ἵ : 2 ≤ Q) {T : ℝ} (ἶ : 2 ≤ T) :
    let L := Real.log ((Q : ℝ) * (T + 4)); let δ := 1 / (È * L)
    2 < L ∧ 0 < δ ∧ δ ≤ 1 / 16 ∧ Ý / L = δ / 15 ∧
    (Æ ((1 + δ : ℝ) : ℂ)).re ≤ 1 / δ + 1 ∧
    7 + 5 * ϲ Q T < (1 / δ) / 4 ∧ 0 ≤ ϲ Q T := by
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L)
  have ἱ := ϩ ἵ ἶ; have ἷ := Ø
  have ἳ : 0 < δ := by dsimp [δ]; positivity
  have ἲ := ϴ ἱ
  rw [show È * L = 1 / δ by dsimp [δ]; field_simp [(by linarith : L ≠ 0)]] at ἲ
  have ἰ : 7 + 5 * ϲ Q T < (1 / δ) / 4 := by linarith
  have ἴ : 0 ≤ ϲ Q T := by linarith [Ŀ (by linarith [î] : (1 : ℝ) ≤ Ó), Ŀ (by linarith : (1 : ℝ) ≤ È)]
  exact ⟨ἱ, ἳ, by rw [Ł (by positivity) (by norm_num)]; nlinarith,
    by unfold Ý; field_simp [(by linarith : L ≠ 0)],
    by have := ϊ (show 1 < 1 + δ by linarith); rwa [show 1 + δ - 1 = δ by ring] at this,
    ἰ, ἴ⟩
lemma ϕ {δ β γ : ℝ} (ἳ : 0 < δ) (ἲ : δ ≤ 1 / 16) (ἴ : 1 - β ≤ δ / 15) (ἵ : β < 1) (s : ℂ) (ἰ : s.re = β) (ἱ : s.im = γ) :
    s ∈ closedBall (((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) (1 / 4) ∧
    (1 / ((((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) - s)).re = 1 / (1 + δ - β) ∧
    15 / (16 * δ) ≤ 1 / (1 + δ - β) := by
  refine ⟨?_, ?_, by rw [Ł (by positivity) (by linarith)]; linarith⟩
  · rw [Ň, ś,
      show s - (((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) = (((β - (1 + δ) : ℝ) : ℂ)) from ť (by simp [ἰ]) (by simp [ἱ]),
      Ů, ĸ, abs_of_neg (by linarith)]; linarith
  · rw [show (((1 + δ : ℝ) : ℂ) + I * (γ : ℂ)) - s = (((1 + δ - β : ℝ) : ℂ)) from ť (by simp [ἰ]) (by simp [ἱ]),
      ← ũ, ← Ũ, ů]
lemma ϑ {d Q : ℕ} [ἅ d] (Ἱ : 2 ≤ Q) (Ἲ : d ≤ Q)
    (χ : ğ d) (Ἷ : χ ≠ 1) (Ἳ : χ ^ 2 ≠ 1) {T : ℝ} (Ἴ : 2 ≤ T)
    {s : ℂ} (Ô : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (ὃ : |s.im| ≤ T + 1) :
    χ.LFunction s ≠ 0 := λ Ἶ ↦ by
  have ἱ : s.re < 1 := by by_contra h; exact ĉ χ (.inl Ἷ) (ų h) Ἶ
  obtain ⟨_, ἷ, ἴ, ὄ, ὀ, Ἵ, _⟩ := ϣ Ἱ Ἴ
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L)
  obtain ⟨ἵ, Ἰ, ὁ⟩ := ϕ ἷ ἴ (by linarith) ἱ s rfl rfl
  have ἰ := Ἲ.trans (Nat.le_mul_self Q)
  have ἲ := Ç Ἱ ἰ χ Ἷ Ἴ (by linarith [abs_nonneg s.im] : |s.im| ≤ 2 * (T + 1)) (S := [s]) (List.nodup_singleton s)
    (λ ρ ὂ ↦ by rcases ĝ ὂ with rfl; exact ⟨ἵ, Ἶ⟩)
  have ἶ := Ç Ἱ ἰ (χ ^ 2) Ἳ Ἴ (by rw [abs_mul, Ŭ two_pos]; linarith : |2 * s.im| ≤ 2 * (T + 1)) (S := []) List.nodup_nil (by simp)
  simp only [List.map, ő, Ş, List.length, Nat.cast_zero, Ŝ, Ż, ż, zero_add] at ἲ ἶ
  rw [Ἰ] at ἲ
  have ἳ := ç χ (show 1 < 1 + δ by linarith) s.im
  rw [show ((1 + δ : ℝ) : ℂ) + 2 * I * (s.im : ℂ) = ë Q T (2 * s.im) by dsimp [ë, δ, L]; push_cast; ring] at ἳ
  have : 15 / (4 * δ) < 13 / (4 * δ) := by linarith [show 4 * (15 / (16 * δ)) = 15 / (4 * δ) by ring, show 3 * (1 / δ) + (1 / δ) / 4 = 13 / (4 * δ) by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this; linarith
lemma á {d Q : ℕ} [ἅ d] (Ἵ : 2 ≤ Q) (Ὂ : d ≤ Q)
    (χ : ğ d) (Ἶ : χ ≠ 1) (ἲ : χ ^ 2 = 1) {T : ℝ} (Ἷ : 2 ≤ T)
    {s : ℂ} (Ô : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (Ὃ : |s.im| ≤ T + 1) (Ἲ : s.im ≠ 0) :
    χ.LFunction s ≠ 0 := λ Ἳ ↦ by
  have ἳ : s.re < 1 := by by_contra h; exact ĉ χ (.inl Ἶ) (ų h) Ἳ
  obtain ⟨_, Ὀ, Ἰ, ὕ, ὒ, ὎, ὓ⟩ := ϣ Ἵ Ἷ
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L); set σ := 1 + δ
  have ἰ := Ὂ.trans (Nat.le_mul_self Q)
  by_cases ὏ : δ / 2 < |s.im|
  · obtain ⟨Ἱ, Ὁ, ὔ⟩ := ϕ Ὀ Ἰ (by linarith) ἳ s rfl rfl
    have ἴ := Ç Ἵ ἰ χ Ἶ Ἷ (by linarith [abs_nonneg s.im] : |s.im| ≤ 2 * (T + 1)) (S := [s]) (List.nodup_singleton s)
      (λ ρ Ἴ ↦ by rcases ĝ Ἴ with rfl; exact ⟨Ἱ, Ἳ⟩)
    simp only [List.map, ő, Ş, List.length, Ż, zero_add] at ἴ
    rw [Ὁ] at ἴ
    have ὐ := Ϝ Ἵ Ἷ Ὃ
    have ὀ : δ / (δ ^ 2 + 4 * s.im ^ 2) ≤ 1 / (2 * δ) := by
      have ὁ : (δ / 2) ^ 2 < |s.im| ^ 2 := by nlinarith
      rw [sq_abs] at ὁ; rw [Ł (by positivity) (by positivity)]; linarith
    have ἵ := ñ χ ἲ (show 1 < σ by dsimp [σ]; linarith) s.im
    rw [show (σ : ℂ) + 2 * I * (s.im : ℂ) = ë Q T (2 * s.im) by dsimp [ë, σ, δ, L]; push_cast; ring] at ἵ
    linarith [show 4 * (15 / (16 * δ)) = 15 / (4 * δ) by ring, show 3 * (1 / δ) + 1 / (2 * δ) + (1 / δ) / 4 = 15 / (4 * δ) by ring]
  · push Not at ὏
    have ὂ : χ.LFunction (ŋ s) = 0 := by rw [Ϛ χ Ἶ ἲ s, Ἳ, map_zero]
    have ὃ : s ≠ ŋ s := λ h ↦ Ἲ (by have := ſ Complex.im h; simp only [conj_im] at this; linarith)
    have ἶ : ‖s - (σ : ℂ)‖ ≤ 1 / 4 := (norm_le_abs_re_add_abs_im _).trans (by
      simp only [ἆ, ů, Ἃ, Ű, ż]
      rw [abs_of_neg (by dsimp [σ]; linarith)]; dsimp [σ]; linarith)
    have ὄ : s ∈ closedBall (ë Q T 0) (1 / 4) := by simpa [ë, σ, δ, L, Ň, ś] using ἶ
    have ὅ : ŋ s ∈ closedBall (ë Q T 0) (1 / 4) := by
      rw [Ň, ś, show ŋ s - ë Q T 0 = ŋ (s - (σ : ℂ)) by simp [ë, σ, δ, L], norm_conj]; exact ἶ
    have ἱ := Ç Ἵ ἰ χ Ἶ Ἷ (t := 0) (by simp; linarith) (S := [s, ŋ s])
      (by simp [ὃ]) (λ ρ Ἴ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at Ἴ
        rcases Ἴ with rfl | rfl
        · exact ⟨ὄ, Ἳ⟩
        · exact ⟨ὅ, ὂ⟩)
    simp only [ë, ţ, Ź, Ż, Ő, ŝ, ő, Ş,
      List.length_cons, List.length_nil, Nat.cast_add, Ŝ, zero_add] at ἱ
    have Ὄ := ϛ χ ἲ (show 1 < σ by dsimp [σ]; linarith)
    have ὆ : (1 / ((σ : ℂ) - s)).re = (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) := by rw [ἁ, Ἂ, Ŕ]; simp; ring
    have ὇ : (1 / ((σ : ℂ) - ŋ s)).re = (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) := by rw [ἁ, Ἂ, Ŕ]; simp; ring
    rw [show (((1 + 1 / (È * Real.log ((Q : ℝ) * (T + 4))) : ℝ) : ℂ)) = (σ : ℂ) from rfl, ὆, ὇] at ἱ
    have Ὅ : s.im ^ 2 ≤ (1 / 4 : ℝ) * δ ^ 2 := by
      have ὁ : |s.im| ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [abs_nonneg s.im]
      rw [sq_abs] at ὁ; linarith
    have ἷ : (σ - s.re) ^ 2 + s.im ^ 2 ≤ (1249 / 900 : ℝ) * δ ^ 2 := by
      have : (σ - s.re) ^ 2 ≤ ((16 / 15 : ℝ) * δ) ^ 2 := by dsimp [σ]; nlinarith
      linarith [show ((16 / 15 : ℝ) * δ) ^ 2 + (1 / 4 : ℝ) * δ ^ 2 = (1249 / 900 : ℝ) * δ ^ 2 by ring]
    have ὑ : 5 / (4 * δ) ≤ 2 * (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) := by
      rw [Ł (by positivity) (by dsimp [σ]; positivity)]; dsimp [σ]; nlinarith
    linarith [show (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) + (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) = 2 * (σ - s.re) / ((σ - s.re) ^ 2 + s.im ^ 2) by ring,
      show 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) by ring]
lemma ÿ {ἰ ἱ Q : ℕ} [ἅ ἰ] [ἅ ἱ]
    (὇ : 2 ≤ Q) (ἶ : ἰ ≤ Q) (ἷ : ἱ ≤ Q) (὏ : ἰ ≠ ἱ)
    (ἲ : ğ ἰ) (ὐ : ἲ.IsPrimitive) (ὀ : ἲ ≠ 1) (Ἰ : ἲ ^ 2 = 1)
    (ἳ : ğ ἱ) (ὑ : ἳ.IsPrimitive) (ὁ : ἳ ≠ 1) (ὂ : ἳ ^ 2 = 1)
    {T : ℝ} (Ὀ : 2 ≤ T) {ὃ ὄ : ℝ}
    (ὗ : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ ὃ) (ὅ : ἲ.LFunction (ὃ : ℂ) = 0)
    (὘ : 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ ὄ) (὆ : ἳ.LFunction (ὄ : ℂ) = 0) : False := by
  have : ἅ (Nat.lcm ἰ ἱ) := ⟨Nat.lcm_ne_zero (NeZero.ne ἰ) (NeZero.ne ἱ)⟩
  have Ἴ : ὃ < 1 := by by_contra h; exact ĉ ἲ (.inl ὀ) (by simpa using ų h) ὅ
  have Ἵ : ὄ < 1 := by by_contra h; exact ĉ ἳ (.inl ὁ) (by simpa using ų h) ὆
  obtain ⟨_, Ἷ, ἵ, Ὑ, ὓ, ὒ, ὔ⟩ := ϣ ὇ Ὀ
  set L := Real.log ((Q : ℝ) * (T + 4)); set δ := 1 / (È * L)
  obtain ⟨Ὂ, Ὃ, ὕ⟩ := ϕ (γ := 0) Ἷ ἵ (by linarith) Ἴ (ὃ : ℂ) (by simp) (by simp)
  obtain ⟨Ὄ, Ὅ, ὖ⟩ := ϕ (γ := 0) Ἷ ἵ (by linarith) Ἵ (ὄ : ℂ) (by simp) (by simp)
  have Ἱ : |(0 : ℝ)| ≤ 2 * (T + 1) := by simp; linarith
  have Ἲ := Ç ὇ (ἶ.trans (Nat.le_mul_self Q)) ἲ ὀ Ὀ Ἱ (S := [(ὃ : ℂ)]) (List.nodup_singleton _)
    (λ ρ ὎ ↦ by rcases ĝ ὎ with rfl; exact ⟨Ὂ, ὅ⟩)
  have Ἳ := Ç ὇ (ἷ.trans (Nat.le_mul_self Q)) ἳ ὁ Ὀ Ἱ (S := [(ὄ : ℂ)]) (List.nodup_singleton _)
    (λ ρ ὎ ↦ by rcases ĝ ὎ with rfl; exact ⟨Ὄ, ὆⟩)
  have Ἶ : Nat.lcm ἰ ἱ ≤ Q * Q := (Nat.le_of_dvd (Nat.mul_pos (ū ἰ) (ū ἱ)) (Nat.lcm_dvd_mul ἰ ἱ)).trans (Nat.mul_le_mul ἶ ἷ)
  have ἴ := Ç ὇ Ἶ (DirichletCharacter.mul ἲ ἳ) (Ϗ ἲ ἳ ὐ ὑ Ἰ ὏) Ὀ Ἱ (S := []) List.nodup_nil (by simp)
  simp only [List.map, ő, Ş, List.length, Nat.cast_zero, Ŝ, Ż, ż, zero_add] at Ἲ Ἳ ἴ
  rw [Ὃ] at Ἲ; rw [Ὅ] at Ἳ
  simp only [ë, ţ, Ź, Ż] at Ἲ Ἳ ἴ
  have Ὁ := ϭ ἲ ἳ Ἰ ὂ (show 1 < 1 + δ by linarith)
  have : 15 / (8 * δ) < 5 / (4 * δ) := by
    linarith [show 15 / (16 * δ) + 15 / (16 * δ) = 15 / (8 * δ) by ring, show 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this; linarith
lemma Ϫ {Q : ℕ} (Ἱ : 2 ≤ Q) {T : ℝ} (Ἲ : 2 ≤ T) :
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ B ≤ Q ∧
      ∀ d : ℕ, [ἅ d] → 1 ≤ d → d ≤ Q → Nat.Coprime d B →
        ∀ χ : ğ d, χ.IsPrimitive → χ ≠ 1 →
          ∀ s : ℂ, 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re → |s.im| ≤ T + 1 →
            χ.LFunction s ≠ 0 := by
  by_cases ἴ : ∃ d : ℕ, ∃ (_ : ἅ d), 1 ≤ d ∧ d ≤ Q ∧
      ∃ χ : ğ d, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ ^ 2 = 1 ∧
        ∃ β : ℝ, 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ β ∧ χ.LFunction (β : ℂ) = 0
  · obtain ⟨ἳ, _, _, ἲ, ὁ, Ἴ, ἷ, Ἰ, ὂ, Ἵ, Ἶ⟩ := ἴ
    have ἵ : 1 < ἳ := by
      by_contra h
      have ὀ : ἳ = 1 := by have := ū ἳ; omega
      subst ὀ; exact ἷ (Subsingleton.elim _ _)
    refine ⟨ἳ.minFac, Or.inr (Nat.minFac_prime (by omega)), (Nat.minFac_le (by omega)).trans ἲ, λ d _ _ hdQ hcop χ hp hχ s Ô him ↦ ?_⟩
    by_cases ἰ : χ ^ 2 = 1
    · by_cases ἱ : s.im = 0
      · intro ἶ
        have Ἳ : ἳ ≠ d := λ Ἷ ↦ by
          subst Ἷ; exact absurd ((Nat.Coprime.gcd_eq_one hcop) ▸ Nat.dvd_gcd (Nat.minFac_dvd ἳ) dvd_rfl) (Nat.Prime.not_dvd_one (Nat.minFac_prime (by omega)))
        exact ÿ Ἱ ἲ hdQ Ἳ ὁ Ἴ ἷ Ἰ χ hp hχ ἰ Ἲ Ἵ Ἶ Ô (by rw [show (s.re : ℂ) = s from ť (by simp) (by simp [ἱ])]; exact ἶ)
      · exact á Ἱ hdQ χ hχ ἰ Ἲ Ô him ἱ
    · exact ϑ Ἱ hdQ χ hχ ἰ Ἲ Ô him
  · refine ⟨1, Or.inl rfl, by omega, λ d _ hd1 hdQ _ χ hp hχ s Ô him ↦ ?_⟩
    by_cases ἰ : χ ^ 2 = 1
    · by_cases ἱ : s.im = 0
      · intro ἶ; exact ἴ ⟨d, inferInstance, hd1, hdQ, χ, hp, hχ, ἰ, s.re, Ô, by rw [show (s.re : ℂ) = s from ť (by simp) (by simp [ἱ])]; exact ἶ⟩
      · exact á Ἱ hdQ χ hχ ἰ Ἲ Ô him ἱ
    · exact ϑ Ἱ hdQ χ hχ ἰ Ἲ Ô him
def Ä : ℝ := Ý / 16
lemma Ù : 0 < Ä := by unfold Ä; have := þ; positivity
def ï : ℝ := max (1 / Ä + 1) ((64 / Ý) * (Real.log (4 * Í * (8 / Ý)) + 4))
lemma Ϯ : 0 < ï := lt_of_lt_of_le (by have := Ù; positivity) (Ŧ _ _)
lemma Ϟ {d Q : ℕ} [ἅ d] (Ὃ : 2 ≤ Q) (ὅ : d ≤ Q)
    (χ : ğ d) (Ὄ : χ ≠ 1) {T : ℝ} (ὖ : 2 ≤ T)
    (Ἷ : ∀ z : ℂ, 1 - Ý / Real.log ((Q : ℝ) * (T + 4)) ≤ z.re → |z.im| ≤ T + 1 → χ.LFunction z ≠ 0)
    {s : ℂ} (ὀ : 1 - Ä / Real.log ((Q : ℝ) * (T + 4)) ≤ s.re) (ὗ : |s.im| ≤ T) :
    χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ï * (Real.log ((Q : ℝ) * (T + 4))) ^ 2 := by
  set X : ℝ := (Q : ℝ) * (T + 4); set L := Real.log X
  have Ὅ : (2 : ℝ) ≤ Q := by exact_mod_cast Ὃ
  have ὆ : (12 : ℝ) ≤ X := by dsimp [X]; nlinarith
  have ὎ := ϩ Ὃ ὖ
  refine ⟨Ἷ s (by linarith [Ē (show Ä ≤ Ý by unfold Ä; linarith [þ]) (by linarith : 0 ≤ L)]) (by linarith), ?_⟩
  by_cases ὏ : 1 + Ä / L ≤ s.re
  · have ἶ := ß χ (by linarith [ἂ Ù (by linarith : 0 < L)] : 1 < s.re) s.im
    rw [show (s.re : ℂ) + I * (s.im : ℂ) = s from ť (by simp) (by simp)] at ἶ
    unfold Â at ἶ; rw [neg_div, norm_neg] at ἶ
    have ὘ : 1 / (s.re - 1) ≤ (1 / Ä) * L := by
      have ὐ := đ (show Ä / L ≤ s.re - 1 by linarith) (by linarith : 0 ≤ L)
      rw [div_mul_cancel₀ _ (by linarith : L ≠ 0)] at ὐ
      rw [show (1 / Ä) * L = L / Ä by ring, Ł (by linarith [ἂ Ù (by linarith : 0 < L)]) Ù]; linarith
    have := ē (show L ≤ L ^ 2 by nlinarith) (show 0 ≤ 1 / Ä by have := Ù; positivity)
    exact (by nlinarith : ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ (1 / Ä + 1) * L ^ 2).trans (đ (Ŧ _ _) (Ų L))
  · push Not at ὏
    set η : ℝ := Ý / (8 * L); set ἰ : ℂ := ((1 + η : ℝ) : ℂ) + I * (s.im : ℂ)
    have ὁ : 0 < η := by dsimp [η]; have := þ; positivity
    have ὇ : η ≤ 1 / 32 := by dsimp [η]; rw [Ł (by positivity) (by norm_num)]; linarith [ϥ]
    have ἲ : ∀ z ∈ ball ἰ (5 * η), χ.LFunction z ≠ 0 := λ z ἵ ↦ by
      rw [Ŷ, ś] at ἵ
      have Ô := ŵ ((Ņ (z - ἰ)).trans ἵ.le)
      have ἳ := ŵ ((abs_im_le_norm (z - ἰ)).trans ἵ.le)
      simp only [ἆ, Ἃ, ἰ, ἇ, ů, Ἀ, I_re, ź, I_im, Ű, Ź, sub_self, Ż, add_im, mul_im, ἃ, zero_add] at Ô ἳ
      have ὑ : 4 * η ≤ Ý / L := by dsimp [η]; rw [show 4 * (Ý / (8 * L)) = Ý / (2 * L) by ring, Ł (by positivity) (by linarith)]; nlinarith [þ]
      have Ὀ : |z.im| ≤ |s.im| + |z.im - s.im| := by simpa [add_sub_cancel] using abs_add_le s.im (z.im - s.im)
      exact Ἷ z (by linarith) (by linarith [ŭ ἳ])
    obtain ⟨Log, ὃ, Ἶ, ὄ⟩ := í (by positivity : 0 < 5 * η) (Ĕ Ὄ).differentiableOn ἲ
    have ἴ : closedBall ἰ (4 * η) ⊆ ball ἰ (5 * η) := closedBall_subset_ball (by linarith)
    set ἱ : ℝ := (Real.log (4 * Í * (8 / Ý)) + 4) * L
    have Ἰ : ∀ z ∈ closedBall ἰ (4 * η), (Log z).re ≤ ἱ := λ z ἵ ↦ by
      have Ἱ := ἴ ἵ
      have Ἲ := é χ Ὄ (by linarith : 1 < 1 + η) (by linarith : 1 + η ≤ 5 / 4) (Č (by linarith) ἵ)
      have Ἳ : ‖1 / χ.LFunction ἰ‖ ≤ 2 / η := by
        have h := ϐ χ (by linarith : 1 < 1 + η) s.im; rw [show (1 + η) - 1 = η by ring] at h
        exact h.trans (Ē (by linarith) ὁ.le)
      have Ἴ : ‖χ.LFunction z / χ.LFunction ἰ‖ ≤ (4 * Í * (8 / Ý)) * X ^ 4 := by
        rw [show χ.LFunction z / χ.LFunction ἰ = χ.LFunction z * (1 / χ.LFunction ἰ) by ring, ŷ]
        have ὒ : 4 + |s.im| ≤ T + 4 := by linarith
        have ὓ : (d : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := Ĺ (ł d) (by exact_mod_cast ὅ) 2
        have Ὁ : (Q : ℝ) ^ 2 * (T + 4) ≤ X ^ 3 := by
          dsimp [X]; linarith [ē (show (1 : ℝ) ≤ (Q : ℝ) * (T + 4) ^ 2 by nlinarith) (by positivity : 0 ≤ (Q : ℝ) ^ 2 * (T + 4)),
            show (Q : ℝ) ^ 2 * (T + 4) * ((Q : ℝ) * (T + 4) ^ 2) = ((Q : ℝ) * (T + 4)) ^ 3 by ring]
        have ὔ : L ≤ X := (Đ (by linarith)).trans (by linarith)
        have ἷ := å; have ὕ := þ
        calc ‖χ.LFunction z‖ * ‖1 / χ.LFunction ἰ‖ ≤ (Í * (4 + |s.im|) * (d : ℝ) ^ 2) * (2 / η) := Ū Ἲ Ἳ (Ť _) (by positivity)
          _ ≤ (Í * (T + 4) * (Q : ℝ) ^ 2) * (2 * (8 / Ý) * L) := by rw [show 2 / η = 2 * (8 / Ý) * L by dsimp [η]; field_simp [(by linarith : L ≠ 0), þ.ne']]; gcongr
          _ = (2 * Í * (8 / Ý)) * ((Q : ℝ) ^ 2 * (T + 4)) * L := by ring
          _ ≤ (4 * Í * (8 / Ý)) * X ^ 3 * X := by gcongr; nlinarith [show 0 < 8 / Ý by positivity]
          _ = (4 * Í * (8 / Ý)) * X ^ 4 := by ring
      have Ἵ := ŀ (by rw [Ÿ]; exact ἂ (ĺ (ἲ z Ἱ)) (ĺ (ἲ ἰ (mem_ball_self (by positivity))))) Ἴ
      rw [← ὄ z Ἱ, norm_exp, Ŗ, ŕ (by have := å; have := þ; positivity) (by positivity), ŗ] at Ἵ
      push_cast at Ἵ
      have Ὂ : 0 ≤ Real.log (4 * Í * (8 / Ý)) := Ŀ (by have := å; have : 1 ≤ 8 / Ý := (one_le_div þ).mpr (by linarith [ϥ]); nlinarith)
      dsimp [ἱ, L]; nlinarith
    have ὂ : ‖s - ἰ‖ ≤ 2 * η := by
      rw [show s - ἰ = (((s.re - (1 + η) : ℝ) : ℂ)) from ť (by simp [ἰ]) (by simp [ἰ]), Ů, ĸ, abs_le]
      have : Ä / L = η / 2 := by unfold Ä; dsimp [η]; ring
      constructor <;> linarith
    have ἷ := ϝ (by positivity : 0 < 4 * η) (by linarith : 2 * η < 4 * η) (λ z ἵ ↦ (Ἶ z (ἴ ἵ)).differentiableAt.differentiableWithinAt) Ἰ ὂ
    rw [(Ἶ s (by rw [Ŷ, ś]; linarith)).deriv, ὃ, ἀ, ż,
      show 8 * (4 * η) / (4 * η - 2 * η) ^ 2 * ἱ = ((64 / Ý) * (Real.log (4 * Í * (8 / Ý)) + 4)) * L ^ 2 by dsimp [ἱ, η]; field_simp [(by linarith : L ≠ 0), þ.ne']; ring] at ἷ
    exact ἷ.trans (đ (Š _ _) (Ų L))
abbrev É (c t : ℝ) : ℂ := (c : ℂ) + I * t
abbrev Ϸ (s : ℂ) : ℂ := (s * (s + 1))⁻¹
abbrev ϫ {q : ℕ} (χ : ğ q) (Y : ℝ) : ℂ :=
  ∑ k ∈ ŧ 1 ⌊Y⌋₊, (Ĉ k : ℂ) * χ k * ((Y : ℂ) - k)
lemma ύ (c t : ℝ) : (É c t).re = c := by simp [É]
lemma ϻ (c t : ℝ) : (É c t).im = t := by simp [É]
lemma ἠ {c : ℝ} (ἰ : 0 < c) (t : ℝ) : É c t ≠ 0 := λ e ↦ by have := ſ Complex.re e; rw [ύ] at this; simp at this; linarith
lemma ϸ {c : ℝ} (ἰ : 0 < c) (t : ℝ) : É c t + 1 ≠ 0 := λ e ↦ by have := ſ Complex.re e; simp [É] at this; linarith
lemma ἣ {c : ℝ} (ἳ : 0 < c) (t : ℝ) : ‖Ϸ (É c t)‖ ≤ (c ^ 2 + t ^ 2)⁻¹ := by
  rw [Ϸ, norm_inv, ŷ]
  have ἲ : c ^ 2 + t ^ 2 = ‖É c t‖ ^ 2 := by rw [Complex.sq_norm, Ŕ, ύ, ϻ, sq, sq]
  have ἱ : ‖É c t‖ ≤ ‖É c t + 1‖ := by
    rw [← sq_le_sq₀ (Ť _) (Ť _), Complex.sq_norm, Complex.sq_norm, Ŕ, Ŕ]; simp [É]; nlinarith
  have ἰ := ĺ (ἠ ἳ t)
  rw [inv_le_inv₀ (mul_pos ἰ (ἰ.trans_le ἱ)) (by positivity), ἲ, sq]; exact ē ἱ ἰ.le
lemma Ϲ {c : ℝ} (ἰ : 0 < c) : Integrable (λ t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) :=
  ((integrable_inv_one_add_sq.comp_div ἰ.ne').const_mul (c ^ 2)⁻¹).congr (Ģ λ _ ↦ by field_simp [ἰ.ne'])
lemma ἥ {c y : ℝ} (ἴ : 0 < c) (ἳ : 0 < y) :
    (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ É c t * Ϸ (É c t) = if 1 ≤ y then 1 - (y : ℂ)⁻¹ else 0 := by
  let h : ℝ → ℂ := λ u ↦ if 0 ≤ u then cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u) else 0
  have Ἳ : Continuous h := Continuous.if_le (by fun_prop) ļ ļ continuous_id λ _ e ↦ by simp [← e]
  have Ἴ : Integrable h := by
    rw [show h = (Ici (0 : ℝ)).indicator (λ u : ℝ ↦ cexp (-(c : ℂ) * u) - cexp (-((c : ℂ) + 1) * u)) by ext; simp [h, indicator, mem_Ici],
      integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (Ć (a := -(c : ℂ)) (by simpa) 0).sub (Ć (a := -((c : ℂ) + 1)) (by simp; linarith) 0)
  have ἵ : ∀ ξ : ℝ, 𝓕 h ξ = Ϸ (É c (2 * π * ξ)) := λ ξ ↦ by
    rw [Real.fourier_eq']
    have Ἵ : (λ v : ℝ ↦ cexp (↑(-2 * π * inner ℝ v ξ) * I) • h v) =
        (Ici (0 : ℝ)).indicator (λ v : ℝ ↦ cexp (-É c (2 * π * ξ) * v) - cexp (-(É c (2 * π * ξ) + 1) * v)) := by
      ext v; by_cases ἶ : 0 ≤ v
      · simp only [h, É, ἶ, ↓reduceIte, indicator_of_mem (mem_Ici.mpr ἶ), smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_sub, ← ľ]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [h, ἶ]
    have Ἱ : (-É c (2 * π * ξ)).re < 0 := by simp [É]; linarith
    have Ἲ : (-(É c (2 * π * ξ) + 1)).re < 0 := by simp [É]; linarith
    rw [Ἵ, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_sub (Ć Ἱ 0) (Ć Ἲ 0),
      integral_exp_mul_complex_Ioi Ἱ 0, integral_exp_mul_complex_Ioi Ἲ 0]
    simp only [ţ, Ź, Ķ, div_neg, neg_div, neg_neg]
    rw [div_sub_div _ _ (ἠ ἴ _) (ϸ ἴ _), ἃ, ἄ, show É c (2 * π * ξ) + 1 - É c (2 * π * ξ) = 1 by ring, ἁ]
  have ἷ : Integrable (𝓕 h) :=
    ((Ϲ ἴ).comp_mul_left' (by positivity : (2 * π) ≠ 0)).mono'
      (show Continuous (𝓕 h) by rw [show 𝓕 h = _ from funext ἵ]; exact Continuous.inv₀ (by fun_prop) λ ξ ↦ mul_ne_zero (ἠ ἴ _) (ϸ ἴ _)).aestronglyMeasurable
      (Ģ λ ξ ↦ by rw [ἵ]; exact ἣ ἴ _)
  have ἰ := congr_fun (Ἳ.fourierInv_fourier_eq Ἴ ἷ) (Real.log y)
  rw [Real.fourierInv_eq'] at ἰ; simp_rw [ἵ, smul_eq_mul, RCLike.inner_apply, conj_trivial] at ἰ
  have ἲ := Measure.integral_comp_mul_left (g := λ t : ℝ ↦ cexp (↑(Real.log y * t) * I) * Ϸ (É c t)) (a := 2 * π)
  rw [Ŭ (by positivity : (0 : ℝ) < (2 * π)⁻¹)] at ἲ
  rw [show (λ ξ : ℝ ↦ cexp (↑(2 * π * (Real.log y * ξ)) * I) * Ϸ (É c (2 * π * ξ))) =
      λ ξ : ℝ ↦ cexp (↑(Real.log y * (2 * π * ξ)) * I) * Ϸ (É c (2 * π * ξ)) by ext ξ; rw [show 2 * π * (Real.log y * ξ) = Real.log y * (2 * π * ξ) by ring], ἲ] at ἰ
  have Ἰ : (y : ℂ) ^ (c : ℂ) * ((2 * π)⁻¹ • ∫ t : ℝ, cexp (↑(Real.log y * t) * I) * Ϸ (É c t)) =
      (1 / (2 * π : ℂ)) * ∫ t : ℝ, (y : ℂ) ^ É c t * Ϸ (É c t) := by
    rw [real_smul, ← Ŵ, mul_comm ((y : ℂ) ^ (c : ℂ)), Ŵ, ← integral_const_mul]
    simp only [ἁ, ofReal_inv, ofReal_mul, Complex.ofReal_ofNat]
    congr 1; refine integral_congr_ae (Ģ λ t ↦ ?_)
    dsimp only; rw [← Ŵ]; congr 1
    rw [Ħ (ĭ ἳ.ne'), Ħ (ĭ ἳ.ne'),
      ← ľ, ← ofReal_log ἳ.le]; congr 1; dsimp [É]; ring
  rw [← Ἰ, ἰ]; dsimp only [h]
  by_cases ἱ : 1 ≤ y
  · simp only [ἱ, Ŀ ἱ, ↓reduceIte, mul_sub]
    rw [Ħ (ĭ ἳ.ne'), ← ofReal_log ἳ.le, ← ľ, ← ľ,
      show (Real.log y : ℂ) * c + -(c : ℂ) * Real.log y = 0 by ring,
      show (Real.log y : ℂ) * c + -((c : ℂ) + 1) * Real.log y = -(Real.log y : ℂ) by ring,
      Ķ, Complex.exp_neg, ← ofReal_exp, Real.exp_log ἳ]
  · simp [ἱ, not_le.mpr (Real.log_neg ἳ (not_le.mp ἱ))]
lemma ἡ {q : ℕ} [ἅ q] (χ : ğ q) {X c : ℝ} (ὂ : 1 ≤ X) (ὁ : 1 < c) :
    ϫ χ X = (1 / (2 * π : ℂ)) * ∫ t : ℝ, Â χ (É c t) * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t) := by
  have ἰ : 0 < X := ĥ ὂ; have ἱ : 0 < c := ĳ ὁ
  have ἵ : ž (λ n : ℕ ↦ Ĉ n / (n : ℝ) ^ c) :=
    (ā (s := (c : ℂ)) (by simpa)).norm.congr λ n ↦ by
      rcases Ž n 0 with rfl | h; · simp [LSeries.term]
      rw [Ė h, Ÿ, ĕ (Į h)]
      simp [abs_of_nonneg (ă (n := n))]
  let F : ℕ → ℝ → ℂ := λ n t ↦ LSeries.term (λ k ↦ (Ĉ k : ℂ) * χ k) (É c t) n * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t)
  have Ἰ : ∀ n, AEStronglyMeasurable (F n) volume := λ n ↦ by
    rcases Ž n 0 with rfl | ἲ; · simp [F, LSeries.term]; exact aestronglyMeasurable_const
    refine Continuous.aestronglyMeasurable ?_; dsimp [F, Ϸ]; simp only [Ė ἲ]
    exact ((ļ.div (Continuous.const_cpow (by fun_prop) (Or.inl (ģ ἲ))) λ _ ↦ by rw [Ħ (ģ ἲ)]; exact Complex.exp_ne_zero _).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (ĭ ἰ.ne')))).mul
      (Continuous.inv₀ (by fun_prop) λ t ↦ mul_ne_zero (ἠ ἱ t) (ϸ ἱ t))
  have Ἱ : (∑' n : ℕ, ∫⁻ t, ‖F n t‖ₑ) ≠ ⊤ := by
    have Ἲ : ∀ n, ∫⁻ t, ‖F n t‖ₑ ≤ ENNReal.ofReal ((Ĉ n / (n : ℝ) ^ c) * X ^ (c + 1)) * ∫⁻ t, ENNReal.ofReal ((c ^ 2 + t ^ 2)⁻¹) := λ n ↦ by
      rw [← lintegral_const_mul _ (by fun_prop)]; refine lintegral_mono λ t ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity [ă (n := n)]), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_; dsimp [F]
      rw [ŷ, ŷ, č ἰ, ἇ, ύ, Ἁ]
      have Ἳ : ‖LSeries.term (λ k ↦ (Ĉ k : ℂ) * χ k) (É c t) n‖ ≤ Ĉ n / (n : ℝ) ^ c := by
        rcases Ž n 0 with rfl | ἲ; · simp [LSeries.term]
        rw [Ė ἲ, Ÿ, ŷ, ĕ (Į ἲ), ύ,
          Ů, ħ (ă (n := n))]
        gcongr; exact Ę (ă (n := n)) (χ.norm_le_one n)
      exact Ū (đ Ἳ (by positivity)) (ἣ ἱ t) (Ť _) (by positivity)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum Ἲ)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top (by rw [← ENNReal.ofReal_tsum_of_nonneg (λ n ↦ by positivity [ă (n := n)]) (ἵ.mul_right _)]; exact ENNReal.ofReal_ne_top)
      ((hasFiniteIntegral_iff_ofReal (Ģ λ _ ↦ by positivity)).mp (Ϲ ἱ).hasFiniteIntegral).ne
  have ἶ := (MeasureTheory.integral_tsum Ἰ Ἱ).symm
  have Ἴ : ∀ t : ℝ, (∑' n : ℕ, F n t) = Â χ (É c t) * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t) := λ t ↦ by
    have Ἵ : ∑' n : ℕ, LSeries.term (λ k ↦ (Ĉ k : ℂ) * χ k) (É c t) n = Â χ (É c t) := by
      rw [Ã χ (by rw [ύ]; exact ὁ)]; change LSeries _ _ = LSeries _ _; congr 1; funext k; exact mul_comm _ _
    simp_rw [F, Ŵ, tsum_mul_right, Ἵ]
  simp_rw [Ἴ] at ἶ; rw [← ἶ, ← tsum_mul_left]
  have Ἶ : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ t : ℝ, F n t =
      if n ∈ ŧ 1 ⌊X⌋₊ then (Ĉ n : ℂ) * χ n * ((X : ℂ) - n) else 0 := λ n ↦ by
    rcases Ž n 0 with rfl | ἲ; · simp [F, LSeries.term]
    have ἴ : (0 : ℝ) < n := Ļ (Į ἲ)
    have Ἷ : (λ t : ℝ ↦ F n t) = λ t : ℝ ↦ ((Ĉ n : ℂ) * χ n * (X : ℂ)) * (((X / n : ℝ) : ℂ) ^ É c t * Ϸ (É c t)) := by
      ext t; dsimp [F]; rw [Ė ἲ]
      have ὀ : (X : ℂ) ^ (É c t + 1) / (n : ℂ) ^ É c t = (X : ℂ) * ((X / n : ℝ) : ℂ) ^ É c t := by
        rw [add_comm, cpow_add _ _ (ĭ ἰ.ne'), cpow_one, mul_div_assoc]; congr 1
        rw [Ħ (ĭ ἰ.ne'), Ħ (ģ ἲ),
          Ħ (ĭ (ἂ ἰ ἴ).ne'), ← Complex.exp_sub,
          ← ofReal_log ἰ.le, ← ņ, ← ofReal_log ἴ.le,
          ← ofReal_log (ἂ ἰ ἴ).le, Real.log_div ἰ.ne' ἴ.ne']; congr 1; push_cast; ring
      rw [show (Ĉ n : ℂ) * χ n / (n : ℂ) ^ É c t * (X : ℂ) ^ (É c t + 1) * Ϸ (É c t) =
        (Ĉ n : ℂ) * χ n * ((X : ℂ) ^ (É c t + 1) / (n : ℂ) ^ É c t) * Ϸ (É c t) by ring, ὀ]; ring
    rw [Ἷ, integral_const_mul, ← Ŵ, mul_comm (1 / (2 * π : ℂ)), Ŵ, ἥ ἱ (ἂ ἰ ἴ)]
    have ἳ : 1 ≤ X / n ↔ n ∈ ŧ 1 ⌊X⌋₊ := by
      rw [one_le_div ἴ, ń, Nat.le_floor_iff ἰ.le]; exact ⟨λ h ↦ ⟨Nat.one_le_iff_ne_zero.mpr ἲ, h⟩, λ h ↦ h.2⟩
    by_cases ἷ : n ∈ ŧ 1 ⌊X⌋₊
    · simp only [ἷ, ἳ.mpr ἷ, ↓reduceIte, Ũ, inv_div]; push_cast; field_simp [ĭ ἰ.ne']
    · simp [ἷ, show ¬ 1 ≤ X / n from λ h ↦ ἷ (ἳ.mp h)]
  simp_rw [Ἶ]; rw [tsum_eq_sum (s := ŧ 1 ⌊X⌋₊) λ _ h ↦ if_neg h]
  exact (ĵ rfl λ _ h ↦ if_pos h).symm
lemma ἤ {q : ℕ} [ἅ q] (χ : ğ q) (Ὃ : χ ≠ 1)
    {Y a c T M : ℝ} (Ὁ : 1 ≤ Y) (ὖ : 1 / 2 ≤ a) (ἶ : a ≤ c) (ἷ : 1 < c) (὏ : c ≤ 2) (ὐ : 1 ≤ T) (ὑ : 0 ≤ M)
    (H : ∀ s : ℂ, a ≤ s.re → s.re ≤ c → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ M) :
    ‖ϫ χ Y‖ ≤ (4 / (c - 1)) * Y ^ (c + 1) / T + 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
  have ἲ : 0 < Y := ĥ Ὁ; have ἰ : 0 < T := ĥ ὐ; have Ἱ : 0 < c := ĳ ἷ
  let g : ℂ → ℂ := λ s ↦ Â χ s * (Y : ℂ) ^ (s + 1) * Ϸ s
  rw [ἡ χ Ὁ ἷ, ŷ]
  refine (Ĝ (Ť _) (by
    rw [ἁ, norm_inv, ŷ, Complex.norm_ofNat, Ů, ĸ, Ŭ Real.pi_pos]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))).trans ?_
  have Ἲ : ∀ t : ℝ, ‖g (É c t)‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹ := λ t ↦ by
    have Ὄ : ‖Â χ (É c t)‖ ≤ 2 / (c - 1) :=
      (ß χ ἷ t).trans (by rw [show 2 / (c - 1) = 1 / (c - 1) + 1 / (c - 1) by ring]; linarith [(one_le_div (by linarith : 0 < c - 1)).mpr (by linarith : c - 1 ≤ 1)])
    dsimp [g]; rw [ŷ, ŷ, č ἲ, ἇ, ύ, Ἁ]
    exact Ū (đ Ὄ (by positivity)) (ἣ Ἱ t) (Ť _) (by positivity)
  have Ἵ : ∀ s : ℂ, 0 < s.re → χ.LFunction s ≠ 0 → DifferentiableAt ℂ g s := λ s Ἳ ὆ ↦ by
    have Ἶ := Ĕ Ὃ
    exact (((Ἶ.deriv.differentiableAt.neg.div Ἶ.differentiableAt ὆).mul
      ((ī.add (differentiableAt_const 1)).const_cpow (Or.inl (ĭ ἲ.ne')))).mul
      ((ī.mul (ī.add (differentiableAt_const 1))).inv
        (mul_ne_zero (λ e ↦ by subst e; simp at Ἳ) (λ e ↦ by have := ſ Complex.re e; simp at this; linarith))))
  have ἳ : Integrable (λ t : ℝ ↦ g (É c t)) :=
    ((Ϲ Ἱ).const_mul _).mono'
      (continuous_iff_continuousAt.mpr λ t ↦ ContinuousAt.comp (f := É c)
        (Ἵ _ (by rw [ύ]; exact Ἱ) (ĉ χ (.inl Ὃ) (by rw [ύ]; exact ἷ.le))).continuousAt (by fun_prop)).aestronglyMeasurable
      (Ģ Ἲ)
  have Ἷ : ∀ f : ℝ → ℂ, Integrable f → (∀ t : ℝ, ‖f t‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) →
      ‖∫ t in Ioi T, f t‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) / T := λ f ὇ Ὀ ↦ by
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on ὇.norm.integrableOn
      ((Ď (by norm_num : (-2 : ℝ) < -1) ἰ).const_mul _) Ĳ λ t ἵ =>
        (Ὀ t).trans (ē (by rw [Ŏ (ἰ.trans ἵ).le, Œ]; exact inv_anti₀ (sq_pos_of_pos (ἰ.trans ἵ)) (by nlinarith)) (by positivity))).trans_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ἰ, show -(2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one]; ring
  have ὃ : (∫ t : ℝ, g (É c t)) = (∫ t in -T..T, g (É c t)) + (∫ t in Iic (-T), g (É c t)) + (∫ t in Ioi T, g (É c t)) := by
    have ὁ := integral_add_compl measurableSet_Ioc ἳ (s := Ioc (-T) T)
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [show (Ioc (-T) T)ᶜ = Iic (-T) ∪ Ioi T by ext t; simp only [mem_compl_iff, mem_Ioc, mem_union, mem_Iic, mem_Ioi]; by_cases ἵ : t ≤ -T <;> constructor <;> intro h <;> first | exact Or.inl ἵ | exact Or.inr (lt_of_not_ge λ Ἴ ↦ h ⟨lt_of_not_ge ἵ, Ἴ⟩) | (rcases h with h | h <;> intro Ἴ <;> linarith [Ἴ.1, Ἴ.2]),
      setIntegral_union (disjoint_left.mpr λ _ ὁ Ἴ ↦ by simp only [mem_Iic, mem_Ioi] at ὁ Ἴ; linarith) Ĳ ἳ.integrableOn ἳ.integrableOn] at ὁ
    rw [← ὁ]; ring
  have Ἰ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g (⟨a, -T⟩ : ℂ) (⟨c, T⟩ : ℂ) λ s Ἳ ↦ by
    simp only [mem_reProdIm, uIcc_of_le ἶ, uIcc_of_le (show -T ≤ T by linarith)] at Ἳ
    exact (Ἵ s (by linarith [Ἳ.1.1]) (H s Ἳ.1.1 Ἳ.1.2 (ŭ Ἳ.2)).1).differentiableWithinAt
  simp only [smul_eq_mul, show ∀ t : ℝ, (c : ℂ) + (t : ℂ) * I = É c t by intro; dsimp [É]; ring,
    show ∀ t : ℝ, (a : ℂ) + (t : ℂ) * I = É a t by intro; dsimp [É]; ring] at Ἰ
  have ὄ : (∫ t in -T..T, g (É c t)) = (∫ t in -T..T, g (É a t)) +
      I * (∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)) - I * (∫ x in a..c, g ((x : ℂ) + (T : ℝ) * I)) := by
    have Ὂ := ſ ((-I) * ·) Ἰ; simp only [Ź, mul_add, mul_sub, neg_mul, ← Ŵ, I_mul_I, neg_neg, ἃ] at Ὂ; linear_combination Ὂ
  have Ὅ : ‖∫ t in -T..T, g (É a t)‖ ≤ 4 * M * Y ^ (a + 1) * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M * Y ^ (a + 1)) λ t ἵ ↦ ?_).trans_eq (by rw [sub_neg_eq_add, Ŭ (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)] at ἵ
    have ὅ := (H (É a t) (by rw [ύ]) (by rw [ύ]; exact ἶ) (by rw [ϻ]; exact ŭ ⟨ἵ.1.le, ἵ.2⟩)).2
    dsimp [g, Â, Ϸ]; rw [ŷ, ŷ, norm_inv, ← ň, neg_div, norm_neg, č ἲ, ἇ, ύ, Ἁ]
    have ὒ : 1 / 2 ≤ ‖É a t‖ := by have := Ņ (É a t); rw [ύ] at this; linarith [le_abs_self a]
    have ὓ : 1 ≤ ‖É a t + 1‖ := by have := Ņ (É a t + 1); simp [É] at this; linarith [le_abs_self (a + 1)]
    exact (div_le_div₀ (by positivity) (đ ὅ (ķ ἲ.le _)) (by norm_num : (0 : ℝ) < 1 / 2) (by rw [ŷ]; nlinarith)).trans_eq (by ring)
  have ὀ : ∀ ἱ : ℝ, |ἱ| = T → ‖I * ∫ x in a..c, g ((x : ℂ) + (ἱ : ℂ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := λ ἱ ἴ ↦ by
    rw [ŷ, norm_I, ἃ]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Y ^ (c + 1) / T ^ 2) λ x ὂ ↦ ?_).trans ?_
    · rw [uIoc_of_le ἶ] at ὂ
      have ὅ := (H ((x : ℂ) + (ἱ : ℂ) * I) (by simp; exact ὂ.1.le) (by simp; exact ὂ.2) (by simp [ἴ])).2
      dsimp [g, Â, Ϸ]; rw [ŷ, ŷ, norm_inv, ← ň, neg_div, norm_neg, č ἲ, show ((x : ℂ) + (ἱ : ℂ) * I + 1).re = x + 1 by simp]
      exact div_le_div₀ (by positivity) (Ū ὅ (ą Ὁ (by linarith [ὂ.2])) (by positivity) ὑ)
        (by positivity) (by rw [ŷ, sq]; exact Ū (by simpa [ἴ] using abs_im_le_norm ((x : ℂ) + (ἱ : ℂ) * I)) (by simpa [ἴ] using abs_im_le_norm ((x : ℂ) + (ἱ : ℂ) * I + 1)) ἰ.le (Ť _))
    · rw [abs_of_nonneg (ŉ ἶ)]; exact (ē (show c - a ≤ 2 by linarith) (by positivity)).trans_eq (by ring)
  have ὔ : ‖∫ t in Iic (-T), g (É c t)‖ ≤ (2 / (c - 1)) * Y ^ (c + 1) / T := by
    rw [show ∫ t in Iic (-T), g (É c t) = ∫ t in Ioi T, g (É c (-t)) by simpa using integral_comp_neg_Iic (-T) λ t : ℝ ↦ g (É c (-t))]
    exact Ἷ _ ἳ.comp_neg λ t ↦ by simpa [neg_sq] using Ἲ (-t)
  have ὎ : ‖∫ t in -T..T, g (É c t)‖ ≤ 4 * M * Y ^ (a + 1) * T + 4 * M * Y ^ (c + 1) / T ^ 2 := by
    rw [ὄ]; refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have ὕ : ‖I * ∫ x in a..c, g ((x : ℂ) + (-T : ℝ) * I)‖ ≤ 2 * M * Y ^ (c + 1) / T ^ 2 := by simpa using ὀ (-T) (by rw [abs_neg, Ŭ ἰ])
    linarith [ὀ T (Ŭ ἰ), show 4 * M * Y ^ (c + 1) / T ^ 2 = 2 * M * Y ^ (c + 1) / T ^ 2 + 2 * M * Y ^ (c + 1) / T ^ 2 by ring]
  change ‖∫ t : ℝ, g (É c t)‖ ≤ _; rw [ὃ]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith [Ἷ _ ἳ Ἲ, show (4 / (c - 1)) * Y ^ (c + 1) / T = (2 / (c - 1)) * Y ^ (c + 1) / T + (2 / (c - 1)) * Y ^ (c + 1) / T by ring]
lemma Ϻ {q : ℕ} [ἅ q] (χ : ğ q) {y : ℕ} {h : ℝ} (ἷ : 1 ≤ y) (ἵ : 0 < h) :
    h * ‖∑ k ∈ ŧ 1 y, (Ĉ k : ℂ) * χ k‖ ≤
      ‖ϫ χ ((y : ℝ) + h)‖ + ‖ϫ χ (y : ℝ)‖ + h * ((h + 1) * Real.log ((y : ℝ) + h)) := by
  have ἰ : y ≤ ⌊(y : ℝ) + h⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
  have ἶ : (1 : ℝ) ≤ y := by exact_mod_cast ἷ
  have ἱ : (h : ℂ) * (∑ k ∈ ŧ 1 y, (Ĉ k : ℂ) * χ k) =
      ϫ χ ((y : ℝ) + h) - ϫ χ (y : ℝ) -
      (∑ k ∈ Finset.Ioc y ⌊(y : ℝ) + h⌋₊, (Ĉ k : ℂ) * χ k * ((((y : ℝ) + h : ℝ) : ℂ) - k)) := by
    dsimp [ϫ]; rw [Nat.floor_natCast,
      show ŧ 1 ⌊(y : ℝ) + h⌋₊ = ŧ 1 y ∪ Finset.Ioc y ⌊(y : ℝ) + h⌋₊ by ext k; simp only [ń, Finset.mem_union, Finset.mem_Ioc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr λ _ a b ↦ by simp only [ń, Finset.mem_Ioc] at a b; omega),
      add_sub_right_comm, add_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact ĵ rfl λ _ _ ↦ by push_cast; ring
  have ἲ : ‖∑ k ∈ Finset.Ioc y ⌊(y : ℝ) + h⌋₊, (Ĉ k : ℂ) * χ k * ((((y : ℝ) + h : ℝ) : ℂ) - k)‖ ≤
      h * ((h + 1) * Real.log ((y : ℝ) + h)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := λ _ ↦ h * Real.log ((y : ℝ) + h)) λ k ἴ ↦ ?_).trans ?_)
    · rw [Finset.mem_Ioc] at ἴ
      have ἳ : (k : ℝ) ≤ y + h := (Nat.cast_le.mpr ἴ.2).trans (ş (by positivity))
      rw [ŷ, ŷ, Ů, ħ (ă (n := k)),
        show ((((y : ℝ) + h : ℝ) : ℂ) - k) = (((y : ℝ) + h - k : ℝ) : ℂ) by push_cast; ring, Ů, ħ (by linarith)]
      exact (Ū ((Ę (ă (n := k)) (χ.norm_le_one k)).trans
        (Ą.trans (ŀ (Ļ (by omega)) ἳ)))
        (show (y : ℝ) + h - k ≤ h by linarith [show (y : ℝ) < k from Nat.cast_lt.mpr ἴ.1]) (by linarith) (Ŀ (by linarith))).trans_eq (mul_comm _ _)
    · rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      exact (đ (by rw [Nat.cast_sub ἰ]; linarith [ş (by positivity : (0 : ℝ) ≤ y + h)] : ((⌊(y : ℝ) + h⌋₊ - y : ℕ) : ℝ) ≤ h + 1)
        (mul_nonneg ἵ.le (Ŀ (by linarith)))).trans_eq (by ring)
  have ϵ := ſ norm ἱ; rw [ŷ, Ů, ħ ἵ.le] at ϵ
  rw [ϵ]; exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans (by linarith)
lemma Ϭ {d : ℕ} [ἅ d] (χ : ğ d) (὘ : χ ≠ 1)
    {X L Y : ℝ} (ὃ : 1 ≤ X) (ὑ : 4 ≤ Real.log X)
    (ἵ : 0 < L) (Ἰ : L ≤ 2 * (√Ä / 4) * √(Real.log X))
    (Ὑ : 1 / 2 ≤ 1 - Ä / L) (ὒ : 2 ≤ rexp ((√Ä / 4) * √(Real.log X)))
    (ὄ : max 4 (8 * ï * (√Ä / 4) ^ 2) * (√(Real.log X)) ^ 2 ≤ rexp (1 / 12 * (√Ä / 4) * √(Real.log X)))
    (ὅ : √X ≤ Y) (ὓ : Y ≤ 2 * X)
    (὚ : ∀ s : ℂ, 1 - Ä / L ≤ s.re → s.re ≤ 1 + 1 / Real.log X → |s.im| ≤ rexp ((√Ä / 4) * √(Real.log X)) →
      χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ï * L ^ 2) :
    ‖ϫ χ Y‖ ≤ 208 * (X ^ 2 * rexp (-(7 / 12 * (√Ä / 4)) * √(Real.log X))) := by
  set ἰ := √Ä / 4; set u := √(Real.log X); set a := 1 - Ä / L; set c := 1 + 1 / Real.log X
  set T := rexp (ἰ * u); set M := ï * L ^ 2; set Ἱ := X ^ 2 * rexp (-(7 / 12 * ἰ) * u)
  set ὆ := max 4 (8 * ï * ἰ ^ 2); set B := ï * ἰ ^ 2 * u ^ 2
  have ἱ : 0 < X := ĥ ὃ; have ἲ : 0 < u := Ĵ (by linarith)
  have Ἲ : u ^ 2 = Real.log X := Real.sq_sqrt (by linarith)
  have ἳ : 0 < ἰ := by dsimp [ἰ]; have := Ù; positivity
  have Ἳ : Ä = 16 * ἰ ^ 2 := by dsimp [ἰ]; rw [div_pow, Real.sq_sqrt Ù.le]; ring
  have Ἴ : 1 ≤ Y := (by simpa using Real.sqrt_le_sqrt ὃ : (1 : ℝ) ≤ √X).trans ὅ
  have ἴ : 0 < Y := ĥ Ἴ
  have ὇ : 1 < c := by dsimp [c]; linarith [one_div_pos.mpr (by linarith : 0 < Real.log X)]
  have Ὀ : c ≤ 2 := by dsimp [c]; linarith [(div_le_one (by linarith : 0 < Real.log X)).mpr (by linarith : 1 ≤ Real.log X)]
  have ὔ := ἤ χ ὘ Ἴ Ὑ (by dsimp [a, c]; linarith [ἂ Ù ἵ, one_div_pos.mpr (by linarith : 0 < Real.log X)]) ὇ Ὀ (by linarith) (by dsimp [M]; have := Ϯ; positivity) ὚
  have Ἵ : Y ^ (c + 1) ≤ 24 * X ^ 2 := by
    have ὕ : Y ^ (c + 1) ≤ (2 : ℝ) ^ (c + 1) * X ^ (c + 1) := by rw [← Real.mul_rpow (by norm_num) ἱ.le]; exact Real.rpow_le_rpow ἴ.le ὓ (by linarith)
    have ἷ : (2 : ℝ) ^ (c + 1) ≤ 8 := (ą (by norm_num) (by linarith : c + 1 ≤ (3 : ℝ))).trans_eq (by norm_num)
    have ὖ : X ^ (c + 1) ≤ 3 * X ^ 2 := by
      rw [show c + 1 = 2 + 1 / Real.log X by dsimp [c]; ring, Real.rpow_add ἱ, Œ, ġ ἱ, mul_one_div_cancel (by linarith : Real.log X ≠ 0)]
      nlinarith [Ğ, Ų X]
    exact ὕ.trans ((Ū ἷ ὖ (by positivity) (by norm_num)).trans_eq (by ring))
  have Ὁ : Y ^ (a + 1) ≤ 4 * X ^ 2 * rexp (-4 * ἰ * u) := by
    rw [show Y ^ (a + 1) = Y ^ 2 * Y ^ (a - 1) by rw [← Œ Y, ← Real.rpow_add ἴ]; congr 1; ring]
    refine Ū (by nlinarith) ((Real.rpow_le_rpow_of_nonpos (Ĵ ἱ) ὅ (by dsimp [a]; linarith [ἂ Ù ἵ])).trans ?_) (ķ ἴ.le _) (by positivity)
    rw [ġ (Ĵ ἱ), Real.log_sqrt ἱ.le, ← Ἲ, show a - 1 = -(Ä / L) by dsimp [a]; ring]
    apply Ĩ
    have Ἶ : 8 * ἰ / u ≤ Ä / L := by rw [Ἳ, Ł ἲ ἵ]; nlinarith
    nlinarith [đ Ἶ (by positivity : 0 ≤ u ^ 2 / 2), show 8 * ἰ / u * (u ^ 2 / 2) = 4 * ἰ * u by field_simp [ἲ.ne']; ring]
  have Ὂ : (4 : ℝ) ≤ ὆ := Ŧ _ _; have Ὃ : 8 * ï * ἰ ^ 2 ≤ ὆ := Š _ _
  have Ἷ : 0 ≤ B := by dsimp [B]; have := Ϯ; positivity
  have ὀ : 4 * M ≤ 16 * B := by
    have ὗ := ē (Ĺ ἵ.le Ἰ 2) Ϯ.le
    dsimp [M, B]; linarith [show ï * (2 * ἰ * u) ^ 2 = 4 * (ï * ἰ ^ 2 * u ^ 2) by ring]
  have ἶ : 8 * B ≤ rexp (1 / 12 * ἰ * u) := (show 8 * B ≤ ὆ * u ^ 2 by dsimp [B]; rw [show 8 * (ï * ἰ ^ 2 * u ^ 2) = (8 * ï * ἰ ^ 2) * u ^ 2 by ring]; exact đ Ὃ (Ų u)).trans ὄ
  have Ὄ : (4 / (c - 1)) * Y ^ (c + 1) / T ≤ 96 * Ἱ := by
    rw [show c - 1 = 1 / u ^ 2 by dsimp [c]; rw [Ἲ]; ring, ἁ, div_inv_eq_mul, ň, show T⁻¹ = rexp (-ἰ * u) by dsimp [T]; rw [← Ś]; congr 1; ring, Ŵ]
    have ὁ : u ^ 2 ≤ rexp (5 / 12 * ἰ * u) :=
      ((show u ^ 2 ≤ ὆ * u ^ 2 by nlinarith only [Ὂ, Ų u]).trans ὄ).trans (Ĩ (by nlinarith only [ἳ, ἲ]))
    have ἷ : u ^ 2 * rexp (-ἰ * u) ≤ rexp (-(7 / 12 * ἰ) * u) :=
      (đ ὁ (Ř _).le).trans_eq (by rw [← ř]; congr 1; ring)
    exact (ē (đ Ἵ (Ř _).le) (by positivity : 0 ≤ 4 * u ^ 2)).trans
      ((show 4 * u ^ 2 * (24 * X ^ 2 * rexp (-ἰ * u)) = 96 * X ^ 2 * (u ^ 2 * rexp (-ἰ * u)) by ring).le.trans
        ((ē ἷ (by positivity)).trans_eq (by dsimp [Ἱ]; ring)))
  have Ὅ : 4 * M * Y ^ (a + 1) * T ≤ 64 * Ἱ := by
    have ὎ : B ≤ rexp (29 / 12 * ἰ * u) := (show B ≤ 8 * B by linarith only [Ἷ]).trans (ἶ.trans (Ĩ (by nlinarith only [ἳ, ἲ])))
    have ἷ : B * rexp (-4 * ἰ * u) * T ≤ rexp (-(7 / 12 * ἰ) * u) := by
      dsimp [T]; exact (đ (đ ὎ (Ř _).le) (Ř _).le).trans_eq (by rw [← ř, ← ř]; congr 1; ring)
    exact (đ (Ū ὀ Ὁ (ķ ἴ.le _) (by positivity)) (by linarith only [ὒ] : 0 ≤ T)).trans
      ((show 16 * B * (4 * X ^ 2 * rexp (-4 * ἰ * u)) * T = 64 * X ^ 2 * (B * rexp (-4 * ἰ * u) * T) by ring).le.trans
        ((ē ἷ (by positivity)).trans_eq (by dsimp [Ἱ]; ring)))
  have ὏ : 4 * M * Y ^ (c + 1) / T ^ 2 ≤ 48 * Ἱ := by
    have ὂ : (T ^ 2)⁻¹ = rexp (-2 * ἰ * u) := by dsimp [T]; rw [← Real.exp_nat_mul, ← Ś]; congr 1; push_cast; ring
    have ὐ : 8 * B ≤ rexp (17 / 12 * ἰ * u) := ἶ.trans (Ĩ (by nlinarith only [ἳ, ἲ]))
    have ἷ : 8 * B * rexp (-2 * ἰ * u) ≤ rexp (-(7 / 12 * ἰ) * u) :=
      (đ ὐ (Ř _).le).trans_eq (by rw [← ř]; congr 1; ring)
    exact (Ē (Ū ὀ Ἵ (ķ ἴ.le _) (by positivity)) (Ų T)).trans
      ((show 16 * B * (24 * X ^ 2) / T ^ 2 = 48 * X ^ 2 * (8 * B * rexp (-2 * ἰ * u)) by rw [ň, ὂ]; ring).le.trans
        ((ē ἷ (by positivity)).trans_eq (by dsimp [Ἱ]; ring)))
  linarith only [ὔ, Ὄ, Ὅ, ὏]
lemma ἢ :
    ∃ Ἱ Ἰ C : ℝ, 0 < Ἱ ∧ Ἱ < Ἰ ∧ 0 < C ∧ ∀ᶠ x : ℕ in atTop,
      ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ rexp (Ἱ * √(Real.log x)) ∧
        ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ rexp (Ἱ * √(Real.log x)) → Nat.Coprime d B →
          ∀ χ : ğ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
            ‖∑ n ∈ ŧ 1 y, (Ĉ n : ℂ) * χ (n : ZMod d)‖ ≤
              C * (x : ℝ) * rexp (-Ἰ * √(Real.log x)) := by
  set ἰ : ℝ := √Ä / 4; set Ἱ : ℝ := ἰ / 8; set Ἰ : ℝ := ἰ / 4
  have ἴ : 0 < ἰ := by dsimp [ἰ]; have := Ù; positivity
  refine ⟨Ἱ, Ἰ, 500, by positivity, by dsimp [Ἱ, Ἰ]; linarith, by norm_num, ?_⟩
  have ἵ : Tendsto (λ x : ℕ ↦ Real.log (x : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ἱ : Tendsto (λ x : ℕ ↦ √(Real.log (x : ℝ))) atTop atTop := Real.tendsto_sqrt_atTop.comp ἵ
  set Ἲ : ℝ := 1 / 12 * ἰ; set ὒ : ℝ := max 4 (8 * ï * ἰ ^ 2)
  have ὄ : ∀ᶠ x : ℕ in atTop, ὒ * (√(Real.log (x : ℝ))) ^ 2 ≤ rexp (Ἲ * √(Real.log (x : ℝ))) := by
    have ὓ : Tendsto (λ u : ℝ ↦ (ὒ / Ἲ ^ 2) * ((Ἲ * u) ^ 2 * rexp (-(Ἲ * u)))) atTop (nhds 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop (by positivity : 0 < Ἲ))).const_mul (ὒ / Ἲ ^ 2)
    filter_upwards [ἱ.eventually (ὓ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)))] with x έ
    rwa [show (ὒ / Ἲ ^ 2) * ((Ἲ * √(Real.log (x : ℝ))) ^ 2 * rexp (-(Ἲ * √(Real.log (x : ℝ))))) =
        ὒ * (√(Real.log (x : ℝ))) ^ 2 / rexp (Ἲ * √(Real.log (x : ℝ))) by rw [mul_pow, Ś]; field_simp [(by positivity : Ἲ ≠ 0), (Ř _).ne']; ring,
      div_le_one (Ř _)] at έ
  filter_upwards [Ī 100, ἵ.eventually (Ī (4 : ℝ)),
    ἱ.eventually (Ī (max (4 * Ä / ἰ + 1) (max (4 / ἰ) (max (4 * Ἰ) (ἰ / 3))))),
    (Real.tendsto_exp_atTop.comp (ἱ.const_mul_atTop (show 0 < Ἱ by positivity))).eventually (Ī (4 : ℝ)),
    (Real.tendsto_exp_atTop.comp (ἱ.const_mul_atTop ἴ)).eventually (Ī (4 : ℝ)),
    ὄ] with x ὐ ἷ ἳ ὁ ὂ ὑ
  simp only [Function.comp_apply] at ὁ ὂ
  set X : ℝ := (x : ℝ); set u : ℝ := √(Real.log X)
  have Ἴ : 0 < X := Ļ (by omega); have Ὁ : 1 ≤ X := by dsimp [X]; exact_mod_cast (show 1 ≤ x by omega)
  have ὅ : 0 < u := Ĵ (by linarith); have Ἶ : u ^ 2 = Real.log X := Real.sq_sqrt (by linarith)
  set Q : ℕ := ⌊rexp (Ἱ * u)⌋₊; set T : ℝ := rexp (ἰ * u); set L : ℝ := Real.log ((Q : ℝ) * (T + 4))
  have Ἷ : (Q : ℝ) ≤ rexp (Ἱ * u) := ş (Ř _).le
  have Ἳ : 2 ≤ Q := by
    have : (2 : ℝ) ≤ Q := by linarith [Nat.lt_floor_add_one (rexp (Ἱ * u))]
    exact_mod_cast this
  have ἲ : 2 ≤ T := by dsimp [T]; linarith
  have Ὂ : ἰ * u ≤ L := by
    have ὰ : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
    have ὓ := ŀ (Ř _) (show T ≤ (Q : ℝ) * (T + 4) by nlinarith); rwa [Ŗ] at ὓ
  have ἶ : 0 < L := lt_of_lt_of_le (by positivity) Ὂ
  have ὀ : L ≤ 2 * ἰ * u := by
    have Ἵ := ē ((Ŧ _ _).trans ((Š _ _).trans ἳ)) ἴ.le; rw [mul_div_cancel₀ _ ἴ.ne'] at Ἵ
    have Ὃ : (Q : ℝ) * (T + 4) ≤ rexp (2 * ἰ * u) :=
      (Ū Ἷ (show T + 4 ≤ 2 * T by dsimp [T]; linarith) (by linarith) (Ř _).le).trans
        ((show rexp (Ἱ * u) * (2 * T) = 2 * rexp ((Ἱ + ἰ) * u) by dsimp [T]; rw [add_mul, ř]; ring).le.trans
          ((đ ((by linarith : (2 : ℝ) ≤ (7 / 8 : ℝ) * ἰ * u + 1).trans (Real.add_one_le_exp _)) (Ř _).le).trans_eq (by rw [← ř]; congr 1; dsimp [Ἱ]; ring)))
    have ὔ := ŀ (mul_pos (by exact_mod_cast (by omega : 0 < Q)) (by linarith)) Ὃ; rwa [Ŗ] at ὔ
  obtain ⟨B, Ὡ, Ὢ, Ὣ⟩ := Ϫ Ἳ ἲ
  refine ⟨B, Ὡ, (Nat.cast_le.mpr Ὢ).trans Ἷ, λ d Ὤ ὇ ὜ χ ὴ Ὗ y Ὕ ↦ ?_⟩
  let _ : ἅ d := ⟨by omega⟩; have ὕ : d ≤ Q := Nat.le_floor ὇
  set ὃ : ℝ := X * rexp (-Ἰ * u); have ὖ : 0 ≤ ὃ := by positivity
  have Ὀ : u ^ 2 ≤ rexp (Ἲ * u) := (show u ^ 2 ≤ ὒ * u ^ 2 by nlinarith only [Ŧ (4 : ℝ) (8 * ï * ἰ ^ 2), Ų u]).trans ὑ
  by_cases Ὄ : (y : ℝ) ≤ √X
  · have Ὅ : ‖∑ n ∈ ŧ 1 y, (Ĉ n : ℂ) * χ (n : ZMod d)‖ ≤ √X * Real.log X :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := λ _ ↦ Real.log X) λ n Ὧ ↦ by
        rw [ŷ, Ů, ħ ă]
        have ά := (ń.mp Ὧ).1
        exact (Ę ă (χ.norm_le_one _)).trans
          (Ą.trans (ŀ (Ļ (by omega)) (by dsimp [X]; exact_mod_cast (ń.mp Ὧ).2.trans Ὕ)))).trans
        (by simpa using đ Ὄ (Ŀ Ὁ)))
    have ὠ : √X = X * rexp (-(1 / 2 : ℝ) * u ^ 2) := by
      rw [Real.sqrt_eq_rpow, ġ Ἴ]; conv_rhs => rw [← Real.exp_log Ἴ]
      rw [← ř, Ἶ]; congr 1; ring
    have ὗ : 4 * Ἰ ≤ u := (Ŧ _ _).trans ((Š _ _).trans ((Š _ _).trans ἳ))
    have ὘ : rexp (-(1 / 2 : ℝ) * u ^ 2) * Real.log X ≤ rexp (-Ἰ * u) := by
      have ὡ : rexp (-(1 / 2 : ℝ) * u ^ 2) ≤ rexp (-(2 * Ἰ * u)) := Ĩ (by nlinarith only [ὗ, ὅ])
      have ὢ : Real.log X ≤ rexp (Ἰ * u) := by rw [← Ἶ]; exact Ὀ.trans (Ĩ (by dsimp [Ἲ, Ἰ]; nlinarith only [ἴ, ὅ]))
      exact (Ū ὡ ὢ (by linarith only [ἷ]) (Ř _).le).trans_eq (by rw [← ř]; congr 1; ring)
    have Ἵ := Ὅ.trans ((show √X * Real.log X = X * (rexp (-(1 / 2 : ℝ) * u ^ 2) * Real.log X) by rw [ὠ]; ring).le.trans (ē ὘ Ἴ.le))
    linarith only [Ἵ, ὖ, show 500 * X * rexp (-Ἰ * u) = 500 * ὃ by dsimp [ὃ]; ring]
  · push Not at Ὄ
    have Ὑ : 1 ≤ y := by
      have : (10 : ℝ) ≤ √X := (show (10 : ℝ) = √100 by norm_num).le.trans (Real.sqrt_le_sqrt (by dsimp [X]; exact_mod_cast ὐ))
      exact_mod_cast (show (1 : ℝ) ≤ (y : ℝ) by linarith)
    have ὣ : (y : ℝ) ≤ X := by dsimp [X]; exact_mod_cast Ὕ
    set h : ℝ := X * rexp (-(ἰ / 3) * u); have ὆ : 0 < h := by positivity
    have Ὥ : 1 / 2 ≤ 1 - Ä / L := by
      have Ἵ := ē (show 4 * Ä / ἰ ≤ u by linarith [(Ŧ _ _).trans ἳ]) ἴ.le
      rw [mul_div_cancel₀ _ ἴ.ne'] at Ἵ
      linarith [show Ä / L ≤ 1 / 2 from (Ł ἶ (by norm_num)).mpr (by linarith)]
    have ὎ : h ≤ X := Ę Ἴ.le (Real.exp_le_one_iff.mpr (by nlinarith only [ἴ, ὅ]))
    have ὤ : 1 ≤ h := by
      have ὥ : ἰ / 3 ≤ u := (Š _ _).trans ((Š _ _).trans ((Š _ _).trans ἳ))
      have ὲ : rexp (ἰ / 3 * u) ≤ X := by rw [← Real.exp_log Ἴ, ← Ἶ]; exact Ĩ (by nlinarith only [ὥ, ὅ])
      dsimp [h]; rw [show -(ἰ / 3) * u = -(ἰ / 3 * u) by ring, Ś]
      have := đ ὲ (inv_nonneg.mpr (Ř (ἰ / 3 * u)).le); rwa [mul_inv_cancel₀ (Ř _).ne'] at this
    have ὦ : X ^ 2 * rexp (-(7 / 12 * ἰ) * u) = h * ὃ := by
      dsimp [h, ὃ, Ἰ]; rw [show X * rexp (-(ἰ / 3) * u) * (X * rexp (-(ἰ / 4) * u)) = X ^ 2 * (rexp (-(ἰ / 3) * u) * rexp (-(ἰ / 4) * u)) by ring, ← ř]; congr 2; ring
    have Ὦ : ∀ s : ℂ, 1 - Ä / L ≤ s.re → s.re ≤ 1 + 1 / Real.log X → |s.im| ≤ T → χ.LFunction s ≠ 0 ∧ ‖deriv χ.LFunction s / χ.LFunction s‖ ≤ ï * L ^ 2 :=
      λ s Ἵ _ ὞ ↦ Ϟ Ἳ ὕ χ Ὗ ἲ (Ὣ d Ὤ ὕ ὜ χ ὴ Ὗ) Ἵ ὞
    have ὓ := Ϭ χ Ὗ Ὁ ἷ ἶ ὀ Ὥ ἲ ὑ (show √X ≤ (y : ℝ) + h by linarith) (show (y : ℝ) + h ≤ 2 * X by linarith) Ὦ
    have ὞ := Ϭ χ Ὗ Ὁ ἷ ἶ ὀ Ὥ ἲ ὑ Ὄ.le (show (y : ℝ) ≤ 2 * X by linarith) Ὦ
    rw [ὦ] at ὓ ὞
    have ὏ : Real.log ((y : ℝ) + h) ≤ 2 * u ^ 2 := by
      have Ἵ := ŀ (by positivity) (show (y : ℝ) + h ≤ 2 * X by linarith only [ὣ, ὎])
      rw [ŕ (by norm_num) Ἴ.ne', ← Ἶ] at Ἵ
      linarith only [Ἵ, ἷ, Ἶ, Đ (by norm_num : (0 : ℝ) < 2)]
    have ὧ : (h + 1) * Real.log ((y : ℝ) + h) ≤ 4 * ὃ := by
      have ὚ : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast Ὑ
      have Ἵ := Ū (show h + 1 ≤ 2 * h by linarith only [ὤ]) ὏ (Ŀ (by linarith only [὚, ὆])) (by positivity)
      have Ὠ : u ^ 2 * rexp (-(ἰ / 3) * u) ≤ rexp (-Ἰ * u) :=
        (đ Ὀ (Ř _).le).trans_eq (by rw [← ř]; congr 1; dsimp [Ἲ, Ἰ]; ring)
      exact Ἵ.trans ((show (2 * h) * (2 * u ^ 2) = 4 * X * (u ^ 2 * rexp (-(ἰ / 3) * u)) by dsimp [h]; ring).le.trans ((ē Ὠ (by positivity)).trans_eq (by dsimp [ὃ]; ring)))
    have Ὓ := le_of_mul_le_mul_left (show h * ‖∑ n ∈ ŧ 1 y, (Ĉ n : ℂ) * χ (n : ZMod d)‖ ≤ h * (420 * ὃ) by linarith only [Ϻ χ Ὑ ὆, ὓ, ὞, ē ὧ ὆.le]) ὆
    linarith only [Ὓ, ὖ, show 500 * X * rexp (-Ἰ * u) = 500 * ὃ by dsimp [ὃ]; ring]
end M
end
theorem OMA_FGKMT_H1.sol :
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) → Nat.Coprime d B →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
          ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
            C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x)) :=
  M.ἢ

theorem OMA.solution : OMA.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA_FGKMT_H1.sol
