import Mathlib.Data.Rat.Cast.Order

/-!
# Hurwitz's theorem in terms of Euler characteristic

Formalization of MathOverflow 354074:
For a finite-type orientable surface S_{g,n} of genus g with n punctures (or boundary components)
and negative Euler characteristic χ(S_{g,n}) = 2 - 2g - n < 0 (so |χ(S_{g,n})| = 2g + n - 2 > 0),
a finite orientation-preserving subgroup G ≤ MCG(S_{g,n}) of order N acts by hyperbolic isometries
on S_{g,n} with quotient a 2-orbifold O = S_{g,n}/G of genus g', n' punctures, and cone point orders
m_1, ..., m_r ≥ 2, satisfying the Riemann-Hurwitz equation
  |χ(S_{g,n})| = N · (-χ^orb(O)),
where -χ^orb(O) = 2g' + n' - 2 + ∑ (1 - 1/m_i).

1. General Hurwitz bound (all χ < 0): -χ^orb(O) ≥ 1/42 and N ≤ 42 |χ(S_{g,n})|
   (in particular N ≤ 84(g - 1) for closed surfaces n = 0, g ≥ 2).
2. Sharper punctured/bounded bound (n' ≥ 1): -χ^orb(O) ≥ 1/6 and N ≤ 6 |χ(S_{g,n})|.
3. Sharpness and orientation-reversing bound:
   - (2, 3, 7) attains -χ^orb = 1/42 and realizes the Klein quartic (g = 3, n = 0, N = 168);
   - (2, 3, ∞) attains -χ^orb = 1/6 and realizes both S_{0,3} and S_{1,1} with N = 6;
   - including orientation-reversing symmetries (index ≤ 2) gives N_ext ≤ 84 |χ(S_{g,n})|,
     and 2 · 168 = 336 > 42 · 4 shows 42 |χ| requires orientation-preserving symmetries.
4. Puncture-orbit cancellation in Riemann-Hurwitz:
   when a group of order N acts on the closed surface of genus g preserving n punctures
   partitioned into n' orbits with stabilizer orders d_1, ..., d_{n'} (1 ≤ d_j, d_j ∣ N)
   so that n = ∑ (N / d_j), the closed-surface Riemann-Hurwitz equation with cone orders
   ms ++ ds is equivalent to the punctured Riemann-Hurwitz equation with n' punctures and
   interior cone orders ms.
-/

namespace OMA.S_mo_354074

/-- Magnitude |χ(S_{g,n})| = 2g + n - 2 of the Euler characteristic of a surface S_{g,n}
with 2g + n > 2. -/
def negEuler (g n : ℕ) : ℕ :=
  2 * g + n - 2

/-- Total cone-point contribution ∑ (1 - 1/m_i) of a list of cone orders. -/
def coneContrib (ms : List ℕ) : ℚ :=
  (ms.map (fun m : ℕ => (1 : ℚ) - (m : ℚ)⁻¹)).sum

/-- Negative orbifold Euler characteristic -χ^orb(O) = 2g' + n' - 2 + ∑ (1 - 1/m_i)
of a 2-orbifold of genus g', n' punctures, and cone point orders ms. -/
def negOrbEuler (g' n' : ℕ) (ms : List ℕ) : ℚ :=
  (2 * g' + n' : ℚ) - 2 + coneContrib ms

/-- The Riemann-Hurwitz equation |χ(S_{g,n})| = N · (-χ^orb(O)) for a degree-N branched
orbifold cover S_{g,n} → O(g', n'; ms). -/
def SatisfiesRH (g n N g' n' : ℕ) (ms : List ℕ) : Prop :=
  ((2 * g + n : ℚ) - 2) = (N : ℚ) * negOrbEuler g' n' ms

theorem main :
    (∀ (g n N g' n' : ℕ) (ms : List ℕ),
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      (1 : ℚ) / 42 ≤ negOrbEuler g' n' ms ∧ N ≤ 42 * negEuler g n) ∧
    (∀ (g n N g' n' : ℕ) (ms : List ℕ),
      1 ≤ n' →
      2 < 2 * g + n →
      (∀ m ∈ ms, 2 ≤ m) →
      SatisfiesRH g n N g' n' ms →
      (1 : ℚ) / 6 ≤ negOrbEuler g' n' ms ∧ N ≤ 6 * negEuler g n) ∧
    ((negOrbEuler 0 0 [2, 3, 7] = 1 / 42 ∧ SatisfiesRH 3 0 168 0 0 [2, 3, 7]) ∧
     (negOrbEuler 0 1 [2, 3] = 1 / 6 ∧
       SatisfiesRH 0 3 6 0 1 [2, 3] ∧
       SatisfiesRH 1 1 6 0 1 [2, 3]) ∧
     (∀ (g n N N_ext g' n' : ℕ) (ms : List ℕ),
       2 < 2 * g + n →
       (∀ m ∈ ms, 2 ≤ m) →
       SatisfiesRH g n N g' n' ms →
       N_ext ≤ 2 * N →
       N_ext ≤ 84 * negEuler g n) ∧
     42 * negEuler 3 0 < 2 * 168) ∧
    (∀ (g N g' : ℕ) (ms ds : List ℕ),
      (∀ d ∈ ds, 1 ≤ d ∧ d ∣ N) →
      (SatisfiesRH g 0 N g' 0 (ms ++ ds) ↔
        SatisfiesRH g ((ds.map (fun d => N / d)).sum) N g' ds.length ms)) := by
  sorry

end OMA.S_mo_354074
