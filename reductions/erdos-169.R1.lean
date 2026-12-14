import OMAStatements.S_erdos_169

-- Reduction erdos-169.R1 of erdos-169: a power lower bound for f(k) and a growth bound for W(k)
-- Credit: @darbybailey
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 169: the limit follows from `f(k) ≥ c k^(3/2)` and `log W(k) = o(k^(3/2))`

The statement asks whether `f k / log (W k)` tends to infinity, where `f k` is the supremum of
the reciprocal sums of sets of positive integers with no `k`-term arithmetic progression and
`W k` is the two-colour van der Waerden number.

This file proves that the limit follows from two statements:

* `H1`: there is a constant `c > 0` with `f k ≥ c * k * sqrt k` for all large `k`;
* `H2`: for every `ε > 0`, `log (W k) ≤ ε * k * sqrt k` for all large `k`.

`H1` concerns reciprocal sums only and `H2` concerns van der Waerden numbers only.

Status of the two hypotheses when this file was written.

* `H1`. The bound recorded for `f k` on the source page is Gerver's (1977), of order `k log k`.
  A manuscript in the author's repository gives a proof of a bound `f k ≥ c k^β` with
  `β = (1 + sqrt 5) / 2`, which contains `H1`; the proof uses Dirichlet's approximation theorem,
  Bertrand's postulate and counting. That manuscript has not been refereed and has not been
  formalized:
  https://github.com/darbybailey/open-math-agents/blob/45fe72e259d501c2e3827b128f33651f6901907f/erdos169-reciprocal-bounds/asymptotic/Golden_bootstrap.md
* `H2` is open. It is not a consequence of any bound for `W k` known to the author.

The deduction below is short: for large `k`, `f k / log (W k)` is at least
`(c * k * sqrt k) / (ε * k * sqrt k) = c / ε`, and `ε` is arbitrary.
-/

open Filter Topology

namespace OMA.R_erdos_169_R1

/-- A power lower bound for the reciprocal sums: `f k ≥ c * k * sqrt k` for all large `k`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    ENNReal.ofReal (c * ((k : ℝ) * Real.sqrt (k : ℝ))) ≤ OMA.S_erdos_169.f k

/-- A growth bound for the van der Waerden numbers: `log (W k) = o(k * sqrt k)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    Real.log (OMA.S_erdos_169.W k) ≤ ε * ((k : ℝ) * Real.sqrt (k : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_erdos_169.main := by
  rintro ⟨c, hc, h1⟩ h2
  apply ENNReal.tendsto_nhds_top
  intro n
  have hε : 0 < c / ((n : ℝ) + 1) := by positivity
  filter_upwards [h1, h2 _ hε, eventually_ge_atTop 1] with k hk1 hk2 hk
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs : 0 < (k : ℝ) * Real.sqrt (k : ℝ) := mul_pos hk' (Real.sqrt_pos.mpr hk')
  have hden : 0 < c / ((n : ℝ) + 1) * ((k : ℝ) * Real.sqrt (k : ℝ)) := mul_pos hε hs
  have hquot : c * ((k : ℝ) * Real.sqrt (k : ℝ)) /
      (c / ((n : ℝ) + 1) * ((k : ℝ) * Real.sqrt (k : ℝ))) = (n : ℝ) + 1 := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp
  calc (n : ENNReal) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    _ < ENNReal.ofReal ((n : ℝ) + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    _ = ENNReal.ofReal (c * ((k : ℝ) * Real.sqrt (k : ℝ)) /
          (c / ((n : ℝ) + 1) * ((k : ℝ) * Real.sqrt (k : ℝ)))) := by rw [hquot]
    _ = ENNReal.ofReal (c * ((k : ℝ) * Real.sqrt (k : ℝ))) /
          ENNReal.ofReal (c / ((n : ℝ) + 1) * ((k : ℝ) * Real.sqrt (k : ℝ))) :=
        ENNReal.ofReal_div_of_pos hden
    _ ≤ OMA.S_erdos_169.f k / ENNReal.ofReal (Real.log (OMA.S_erdos_169.W k)) :=
        ENNReal.div_le_div hk1 (ENNReal.ofReal_le_ofReal hk2)

end OMA.R_erdos_169_R1
