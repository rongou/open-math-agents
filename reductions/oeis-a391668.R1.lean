import OMAStatements.S_oeis_a391668

/-! The upper bound for fixed width and uniform lower bounds for logarithmic width. -/

namespace OMA.R_oeis_a391668_R1

open OMA.S_oeis_a391668

/-- A small prime misses every term of the fixed-width block. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1+ε)*Real.log n ∧
      ∀ j ∈ Finset.Icc (n+1) (n+k), ¬p ∣ j

/-- Every fixed multiple of the logarithmic width is exceeded infinitely often. -/
def H2 : Prop :=
  ∀ L : ℕ, 0 < L → ∃ᶠ n : ℕ in Filter.atTop,
    (L : ℝ)*Real.log n ≤ (T n ⌊Real.log n⌋₊ : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391668.main := by
  intro upper lower
  constructor
  · intro k hk ε hε
    filter_upwards [upper k hk ε hε] with n hn
    obtain ⟨p, hp, hsmall, hmiss⟩ := hn
    have hle : T n k ≤ p := by
      apply Nat.sInf_le
      exact ⟨hp.two_le, fun j hj => hp.coprime_iff_not_dvd.mpr (hmiss j hj)⟩
    exact lt_of_le_of_lt (by exact_mod_cast hle) hsmall
  · refine ⟨1, by norm_num, ?_⟩
    norm_num at ⊢
    exact lower 3 (by decide)

end OMA.R_oeis_a391668_R1
