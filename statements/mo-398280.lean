import Mathlib

/-!
# Generation by weight-one Eisenstein series at principal level

Source: https://mathoverflow.net/questions/398280
Credit: @romechenko

The principal congruence subgroup has width N at infinity. The
weight-one series are the normalized q-expansions in Zywina's
Lemma 4.7. Khuri-Makdisi's theorem gives generation in weight at
least two. Weight-one cusp forms can be missing, for example the
eta product at level 23, restricted to the principal subgroup.
-/

namespace OMA.S_mo_398280

def level (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ↑(CongruenceSubgroup.Gamma N)

noncomputable def zetaPower (N e : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (e : ℂ) / (N : ℂ))

noncomputable def coeff (N : ℕ) (a b : Fin N) (j : ℕ) : ℂ :=
  if j = 0 then
    if a.val = 0 then
      if b.val = 0 then 0 else
        (1 / 2 : ℂ) * (1 + zetaPower N b.val) / (1 - zetaPower N b.val)
    else (1 / 2 : ℂ) - (a.val : ℂ) / N
  else
    ∑ m ∈ j.divisors,
      ((if m % N = a.val then zetaPower N (b.val * (j / m)) else 0) -
      (if (m + a.val) % N = 0 then
        (zetaPower N (b.val * (j / m)))⁻¹ else 0))

noncomputable def eis (N : ℕ) (u : Fin N × Fin N) : PowerSeries ℂ :=
  PowerSeries.mk (coeff N u.1 u.2)

def degreeProducts (N k : ℕ) : Set (PowerSeries ℂ) :=
  {P | ∃ u : Fin k → Fin N × Fin N, P = ∏ j : Fin k, eis N (u j)}

theorem main :
    (∀ N k : ℕ, 3 ≤ N → 2 ≤ k → ∀ f : ModularForm (level N) (k : ℤ),
      UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N k)) ∧
    (∃ f : CuspForm (level 23) 1,
      UpperHalfPlane.qExpansion 23 f ∉ Submodule.span ℂ (degreeProducts 23 1)) := by
  sorry

end OMA.S_mo_398280
