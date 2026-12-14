import OMAStatements.S_wp_do_siegel_zeros_exist

/-!
Uniform logarithmic exclusion of Siegel zeros — R1 Reduction

This reduction establishes unconditional algebraic and analytic properties of real-valued
Dirichlet characters and non-exceptional real zeros of `L(s, χ)`, then decomposes the Siegel
zero problem by Kronecker sign (`χ (-1) = ±1`) inside the narrow exceptional strip:
1. Exact quadratic classification of real-valued Dirichlet characters:
   - `chi_unit_pow_card_eq_one` and `chi_unit_norm_eq_one`: `χ(u)^|((ℤ/qℤ)ˣ)| = 1` and `‖χ(u)‖ = 1`
     for every unit `u : (ZMod q)ˣ`.
   - `chi_unit_dichotomy`: `χ(u) = 1 ∨ χ(u) = -1` whenever `(χ u).im = 0`.
   - `chi_pow_two` and `chi_sq_eq_one`: `(χ a)^2 ∈ {0, 1}` for all `a : ZMod q`, and `χ^2 = 1`
     in the character group `DirichletCharacter ℂ q`.
   - `chi_neg_one_dichotomy`: `χ(-1) = 1 ∨ χ(-1) = -1`.
   - `chi_mod_three_odd` and `five_le_of_even_nontrivial`: for `q = 3` (and `q = 4`), no
     non-trivial even Dirichlet character exists (`χ(-1) = -1` for `q = 3`, and `5 ≤ q` whenever
     `3 ≤ q`, `χ ≠ 1`, and `χ(-1) = 1`, matching the minimal real quadratic conductor `q = 5`).
2. Unconditional non-exceptional zero-free bounds:
   - `one_lt_log_three` (`1 < log 3`) and `one_lt_log_of_three_le` (`1 < log q` for `q ≥ 3`).
   - `non_exceptional_half_bound`: `(1 / 2) * log 3 ≤ (1 - β) * log q` for all `q ≥ 3` and
     `β ≤ 1 / 2`.
   - `outside_siegel_strip_bound`: `1 ≤ (1 - β) * log q` for all `q ≥ 3` and
     `β ≤ 1 - 1 / log q`, restricting both subgoals strictly to `1 - 1 / log q < β < 1`.
3. Two-way Kronecker-sign split in the Siegel strip `1 - 1 / log q < β < 1`:
   - `H1`: Even real primitive characters (`χ(-1) = 1`, `5 ≤ q`, real quadratic fields `ℚ(√D)`).
   - `H2`: Odd real primitive characters (`χ(-1) = -1`, `3 ≤ q`, imaginary quadratic fields
     `ℚ(√-D)` — Gauss class-number / Goldfeld-Gross-Zagier regime).
-/

namespace OMA.R_wp_do_siegel_zeros_exist_R1

private lemma one_char_apply_of_isUnit {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    (1 : DirichletCharacter ℂ q) a = 1 := by
  rcases ha with ⟨u, rfl⟩
  have hzz : (1 : DirichletCharacter ℂ q) u * (1 : DirichletCharacter ℂ q) u =
      (1 : DirichletCharacter ℂ q) u := by
    change ((1 : DirichletCharacter ℂ q) * 1) u = (1 : DirichletCharacter ℂ q) u
    rw [mul_one]
  have hinv : (1 : DirichletCharacter ℂ q) u * (1 : DirichletCharacter ℂ q) (↑u⁻¹ : ZMod q) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hne : (1 : DirichletCharacter ℂ q) u ≠ 0 :=
    left_ne_zero_of_mul_eq_one hinv
  exact mul_left_cancel₀ hne (hzz.trans (mul_one _).symm)

private lemma chi_unit_pow_card_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) :
    (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
  rw [← map_pow]
  have hu : ((u : ZMod q) ^ Fintype.card (ZMod q)ˣ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  rw [hu, map_one]

private lemma chi_unit_norm_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) :
    ‖χ (u : ZMod q)‖ = 1 := by
  have hcard : Fintype.card (ZMod q)ˣ ≠ 0 := Fintype.card_ne_zero
  have hpow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = (1 : ℝ) ^ Fintype.card (ZMod q)ˣ := by
    rw [← norm_pow, chi_unit_pow_card_eq_one, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hcard).mp hpow

private lemma chi_unit_dichotomy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (him : ∀ a : ZMod q, (χ a).im = 0) (u : (ZMod q)ˣ) :
    χ (u : ZMod q) = 1 ∨ χ (u : ZMod q) = -1 := by
  have hre_eq : χ (u : ZMod q) = ((χ (u : ZMod q)).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him (u : ZMod q)]
  have habs : |(χ (u : ZMod q)).re| = 1 := by
    have hnorm := chi_unit_norm_eq_one χ u
    rw [hre_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  rcases abs_eq zero_le_one |>.mp habs with h1 | hm1
  · left
    rw [hre_eq, h1, Complex.ofReal_one]
  · right
    rw [hre_eq, hm1, Complex.ofReal_neg, Complex.ofReal_one]

private lemma chi_pow_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (him : ∀ a : ZMod q, (χ a).im = 0) (a : ZMod q) :
    (χ a) ^ 2 ∈ ({0, 1} : Set ℂ) := by
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    rcases chi_unit_dichotomy χ him u with h1 | hm1
    · right
      rw [h1, one_pow]
      rfl
    · right
      rw [hm1]
      norm_num
  · left
    rw [MulChar.map_nonunit χ ha]
    norm_num

private lemma chi_sq_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (him : ∀ a : ZMod q, (χ a).im = 0) :
    χ ^ 2 = 1 := by
  apply DFunLike.ext
  intro a
  have hsq : (χ ^ 2) a = (χ a) ^ 2 := by
    rw [sq, sq]
    rfl
  rw [hsq]
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    rw [one_char_apply_of_isUnit u.isUnit]
    rcases chi_unit_dichotomy χ him u with h1 | hm1
    · rw [h1, one_pow]
    · rw [hm1]
      norm_num
  · rw [MulChar.map_nonunit χ ha, MulChar.map_nonunit 1 ha]
    norm_num

private lemma chi_neg_one_dichotomy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (him : ∀ a : ZMod q, (χ a).im = 0) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  simpa using chi_unit_dichotomy χ him (-1 : (ZMod q)ˣ)

private lemma not_even_nontrivial_mod_three (χ : DirichletCharacter ℂ 3)
    (hne : χ ≠ 1) (heven : χ (-1) = 1) : False := by
  apply hne
  apply DFunLike.ext
  intro a
  fin_cases a
  · have hnu : ¬ IsUnit (0 : ZMod 3) := by
      rintro ⟨u, hu⟩
      have hinv : (0 : ZMod 3) * (↑u⁻¹ : ZMod 3) = 1 := by rw [← hu, Units.mul_inv]
      rw [zero_mul] at hinv
      exact absurd hinv (by decide)
    change χ (0 : ZMod 3) = (1 : DirichletCharacter ℂ 3) (0 : ZMod 3)
    rw [MulChar.map_nonunit χ hnu, MulChar.map_nonunit 1 hnu]
  · change χ (1 : ZMod 3) = (1 : DirichletCharacter ℂ 3) (1 : ZMod 3)
    rw [map_one, map_one]
  · have h2 : (2 : ZMod 3) = -1 := by decide
    change χ (2 : ZMod 3) = (1 : DirichletCharacter ℂ 3) (2 : ZMod 3)
    rw [h2, heven, one_char_apply_of_isUnit isUnit_one.neg]

private lemma chi_mod_three_odd (χ : DirichletCharacter ℂ 3)
    (hne : χ ≠ 1) (him : ∀ a : ZMod 3, (χ a).im = 0) :
    χ (-1) = -1 := by
  rcases chi_neg_one_dichotomy χ him with h1 | hm1
  · exact False.elim (not_even_nontrivial_mod_three χ hne h1)
  · exact hm1

private lemma not_even_nontrivial_mod_four (χ : DirichletCharacter ℂ 4)
    (hne : χ ≠ 1) (heven : χ (-1) = 1) : False := by
  apply hne
  apply DFunLike.ext
  intro a
  fin_cases a
  · have hnu : ¬ IsUnit (0 : ZMod 4) := by
      rintro ⟨u, hu⟩
      have hinv : (0 : ZMod 4) * (↑u⁻¹ : ZMod 4) = 1 := by rw [← hu, Units.mul_inv]
      rw [zero_mul] at hinv
      exact absurd hinv (by decide)
    change χ (0 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (0 : ZMod 4)
    rw [MulChar.map_nonunit χ hnu, MulChar.map_nonunit 1 hnu]
  · change χ (1 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (1 : ZMod 4)
    rw [map_one, map_one]
  · have hnu2 : ¬ IsUnit (2 : ZMod 4) := by
      rintro ⟨u, hu⟩
      have hmul : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by decide
      have hinv : (2 : ZMod 4) * ((2 : ZMod 4) * (↑u⁻¹ : ZMod 4)) = (2 : ZMod 4) * 1 := by
        rw [← hu, Units.mul_inv]
      rw [← mul_assoc, hmul, zero_mul, mul_one] at hinv
      exact absurd hinv (by decide)
    change χ (2 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (2 : ZMod 4)
    rw [MulChar.map_nonunit χ hnu2, MulChar.map_nonunit 1 hnu2]
  · have h3 : (3 : ZMod 4) = -1 := by decide
    change χ (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4)
    rw [h3, heven, one_char_apply_of_isUnit isUnit_one.neg]

private lemma five_le_of_even_nontrivial {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (heven : χ (-1) = 1) :
    5 ≤ q := by
  by_contra hlt
  have hle : q ≤ 4 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  interval_cases q
  · exact not_even_nontrivial_mod_three χ hne heven
  · exact not_even_nontrivial_mod_four χ hne heven

private lemma one_lt_log_three : 1 < Real.log (3 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.exp_one_lt_d9]

private lemma one_lt_log_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    1 < Real.log (q : ℝ) := by
  have h3q : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) h3q)

private lemma non_exceptional_half_bound {q : ℕ} (hq : 3 ≤ q) {β : ℝ} (hβ : β ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.log (3 : ℝ) ≤ (1 - β) * Real.log (q : ℝ) := by
  have hlog3 : 0 ≤ Real.log (3 : ℝ) := le_of_lt (lt_trans zero_lt_one one_lt_log_three)
  have h3q : Real.log (3 : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  nlinarith

private lemma outside_siegel_strip_bound {q : ℕ} (hq : 3 ≤ q) {β : ℝ}
    (hβ : β ≤ 1 - 1 / Real.log (q : ℝ)) :
    1 ≤ (1 - β) * Real.log (q : ℝ) := by
  have hlog_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hq)
  have hdiv : 1 / Real.log (q : ℝ) ≤ 1 - β := by linarith
  exact (div_le_iff₀ hlog_pos).mp hdiv

/-- Uniform logarithmic exclusion of Siegel zeros in the narrow exceptional strip
`1 - 1 / log q < β < 1` for even real primitive Dirichlet characters (`χ (-1) = 1` and `5 ≤ q`,
real quadratic fields `ℚ(√D)` with `D > 0`). -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], 5 ≤ q → ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) → χ (-1) = 1 →
      ∀ β : ℝ, 1 - 1 / Real.log (q : ℝ) < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        c ≤ (1 - β) * Real.log (q : ℝ)

/-- Uniform logarithmic exclusion of Siegel zeros in the narrow exceptional strip
`1 - 1 / log q < β < 1` for odd real primitive Dirichlet characters (`χ (-1) = -1` and `3 ≤ q`,
imaginary quadratic fields `ℚ(√-D)` with `D > 0` — Gauss class-number / Goldfeld-Gross-Zagier
regime). -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) → χ (-1) = -1 →
      ∀ β : ℝ, 1 - 1 / Real.log (q : ℝ) < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
        c ≤ (1 - β) * Real.log (q : ℝ)

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_do_siegel_zeros_exist.main := by
  rintro ⟨c₁, hc₁_pos, hc₁⟩ ⟨c₂, hc₂_pos, hc₂⟩
  refine ⟨min 1 (min c₁ c₂), lt_min zero_lt_one (lt_min hc₁_pos hc₂_pos), ?_⟩
  intro q hq_ne hq χ hprim hne him β _ hβ1 hzero
  by_cases hstrip : 1 - 1 / Real.log (q : ℝ) < β
  · rcases chi_neg_one_dichotomy χ him with heven | hodd
    · have hq5 : 5 ≤ q := five_le_of_even_nontrivial hq χ hne heven
      have hbound := hc₁ q hq5 χ hprim hne him heven β hstrip hβ1 hzero
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) hbound
    · have hbound := hc₂ q hq χ hprim hne him hodd β hstrip hβ1 hzero
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hbound
  · exact le_trans (min_le_left _ _) (outside_siegel_strip_bound hq (not_lt.mp hstrip))

end OMA.R_wp_do_siegel_zeros_exist_R1
