import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# MathOverflow 233428: Enumerating degree-d rational curves tangent to a planar conic

Let `N^d(r)` (for `1 ≤ d`, `0 ≤ r ≤ d`) satisfy the Caporaso-Harris / Vakil recursive formula
for rational curves of degree `d` having only simple tangencies with a smooth planar conic,
with `d - r` of the tangency points fixed:

  N^d(r) = 2(d - r + 1) N^d(r - 1)
         + ∑_{l=1}^{min(r, d - r - 2)} ∑_{(d_i, r_i)}
             (1 / σ) * ((d + r - 2)! / (l + 2)!) * ∏_{i=1}^l (2 r_i N^{d_i}(r_i) / (d_i + r_i - 1)!)

where the inner sum ranges over tuples `(d_1, ..., d_l)` and `(r_1, ..., r_l)` with
`d_i ≥ r_i ≥ 2`, `∑ d_i = d - 2`, `∑ r_i = r + l`, and `σ` is the order of the symmetry
group of the multiset `<d_i | d_i = r_i>`.

We formalize:
1. Well-posedness (existence and uniqueness) of the solution `N` to the recurrence for any
   nonnegative boundary data `b : ℕ → ℝ` at `r = 0`.
2. Affirmative resolution of the conjectured upper bounds: for every nonnegative solution `N`
   whose boundary values satisfy `N d 0 ≤ M₀ B₀^d (d - 1)!`,
   - `N d r ≤ C^d (d + r - 1)!` for a constant `C ≥ 1`,
   - `log (N d r) ≤ 2 d log d + K d` for all `1 ≤ d`, `r ≤ d`, and
   - `limsup_{d → ∞} sup_{r ≤ d} log (N d r) / (2 d log d) ≤ 1`.
-/

namespace OMA.S_mo_233428

open scoped BigOperators

/-- All valid index tuples `(ds, rs)` of length `l` appearing in the inner sum of the
Caporaso-Harris / Vakil recurrence for `(d, r)`: `2 ≤ rs i ≤ ds i`, `∑ ds i = d - 2`,
and `∑ rs i = r + l`. -/
def validSplit (d r l : ℕ) : Finset ((Fin l → ℕ) × (Fin l → ℕ)) :=
  (Fintype.piFinset (fun _ : Fin l => Finset.range (d + 1)) ×ˢ
   Fintype.piFinset (fun _ : Fin l => Finset.range (d + 1))).filter (fun p =>
    (∀ i : Fin l, 2 ≤ p.2 i ∧ p.2 i ≤ p.1 i) ∧
    (∑ i : Fin l, p.1 i = d - 2) ∧
    (∑ i : Fin l, p.2 i = r + l))

/-- Order `σ` of the symmetry group of the multiset `<d_i | d_i = r_i>`: the product over
values `v ≤ d` of `(m_v)!`, where `m_v` is the multiplicity of `v` among indices `i` with
`ds i = rs i = v`. -/
def symOrder (d l : ℕ) (ds rs : Fin l → ℕ) : ℕ :=
  ∏ v ∈ Finset.range (d + 1),
    (Finset.univ.filter (fun i : Fin l => ds i = rs i ∧ ds i = v)).card.factorial

/-- Right-hand side of the Caporaso-Harris / Vakil recurrence for `N^d(r)` (`1 ≤ d`, `1 ≤ r ≤ d`). -/
noncomputable def chRecurrenceRHS (N : ℕ → ℕ → ℝ) (d r : ℕ) : ℝ :=
  (2 * (d - r + 1 : ℕ) : ℝ) * N d (r - 1) +
    ∑ l ∈ Finset.Icc 1 (min r (d - r - 2)),
      ∑ p ∈ validSplit d r l,
        (1 / (symOrder d l p.1 p.2 : ℝ)) *
        (((d + r - 2).factorial : ℝ) / ((l + 2).factorial : ℝ)) *
        ∏ i : Fin l,
          ((2 * (p.2 i : ℝ)) * N (p.1 i) (p.2 i) / ((p.1 i + p.2 i - 1).factorial : ℝ))

/-- A nonnegative sequence `N : ℕ → ℕ → ℝ` satisfies the Caporaso-Harris / Vakil recurrence
for all `1 ≤ d` and `1 ≤ r ≤ d`. -/
def SatisfiesCHRecurrence (N : ℕ → ℕ → ℝ) : Prop :=
  (∀ d r, 0 ≤ N d r) ∧
  (∀ d r, 1 ≤ d → 1 ≤ r → r ≤ d → N d r = chRecurrenceRHS N d r)

theorem main :
    (∀ b : ℕ → ℝ, (∀ d, 0 ≤ b d) →
      ∃! N : ℕ → ℕ → ℝ,
        SatisfiesCHRecurrence N ∧
        (∀ d, 1 ≤ d → N d 0 = b d) ∧
        (∀ d r, d = 0 ∨ d < r → N d r = 0)) ∧
    (∀ N : ℕ → ℕ → ℝ,
      SatisfiesCHRecurrence N →
      (∃ M0 B0 : ℝ, 0 < M0 ∧ 0 < B0 ∧
        ∀ d, 1 ≤ d → N d 0 ≤ M0 * B0 ^ d * ((d - 1).factorial : ℝ)) →
      (∃ C : ℝ, 1 ≤ C ∧
        ∀ d r, 1 ≤ d → r ≤ d → N d r ≤ C ^ d * ((d + r - 1).factorial : ℝ)) ∧
      (∃ K : ℝ, 0 ≤ K ∧
        ∀ d r, 1 ≤ d → r ≤ d →
          Real.log (N d r) ≤ 2 * (d : ℝ) * Real.log (d : ℝ) + K * (d : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ D : ℕ, 2 ≤ D ∧
          ∀ d r, D ≤ d → r ≤ d →
            Real.log (N d r) / (2 * (d : ℝ) * Real.log (d : ℝ)) ≤ 1 + ε)) := by
  sorry

end OMA.S_mo_233428
