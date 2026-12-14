import FormalConjectures.ErdosProblems.«1136»

-- Original proof by @Genbox (PR #23).
open Set

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.multiples_of_three := by
  refine ⟨fun a ha b hb k h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (h ▸ dvd_add ha hb)), ?_⟩
  have e (n : ℕ) : (3 * ·) '' Iio ⌈(n : ℝ) / 3⌉₊ = {m : ℕ | 3 ∣ m} ∩ Iio n := by
    ext m
    simp [Nat.lt_ceil, lt_div_iff₀, dvd_def]
    norm_cast
    grind
  simpa [HasDensity, ← e, ncard_image_of_injective _ (mul_right_injective₀ (by decide : (3 : ℕ) ≠ 0)),
    div_eq_inv_mul, Function.comp_def] using
    (tendsto_nat_ceil_mul_div_atTop (a := (1 / 3 : ℝ)) (by norm_num)).comp tendsto_natCast_atTop_atTop
