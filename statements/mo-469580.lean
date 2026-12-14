import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace OMA.S_mo_469580

/-- Words in the 3-letter alphabet `{0, 1, 2}` representing monomials in the transformed
basis `(u, v, w)` of the loop-space homology algebra
`H_*(Omega(CP^2 # CP^2 # CP^2); Q(i)) = Q(i)<u, v, w> / (u v + v u + 2 w^2)`. -/
abbrev Word3 := List (Fin 3)

/-- A word in `{0, 1, 2}` is `uv`-free if it contains no contiguous factor `[0, 1]`. -/
def IsUVFree : Word3 → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬(a = 0 ∧ b = 1) ∧ IsUVFree (b :: rest)

/-- Recursive enumeration of all `uv`-free words of length `n` in `{0, 1, 2}`. -/
def uvFreeWords : ℕ → List Word3
  | 0 => [[]]
  | n + 1 =>
    (uvFreeWords n).flatMap fun w =>
      match w with
      | 1 :: _ => [1 :: w, 2 :: w]
      | _ => [0 :: w, 1 :: w, 2 :: w]

/-- Graded dimension of the loop-space homology `H_n(Omega(CP^2 # CP^2 # CP^2); Q)`
(the even-indexed Fibonacci sequence `F_{2n+2}`, generating function `(1 - 3t + t^2)^{-1}`). -/
def hilbLoop : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => 3 * hilbLoop (n + 1) - hilbLoop n

/-- Even-indexed Lucas sequence `L_{2n}` appearing in the logarithmic derivative of
`P_{Omega M}(t) = (1 - 3t + t^2)^{-1}` (`L_0 = 2, L_2 = 3, L_4 = 7, L_6 = 18, ...`). -/
def lucas2 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | n + 2 => 3 * lucas2 (n + 1) - lucas2 n

/-- Number of generators in degree `n + 1` of the Sullivan minimal model of
`CP^2 # CP^2 # CP^2` (equivalently `dim_Q (pi_{n+1}(CP^2 # CP^2 # CP^2) tensor Q)`),
given by Witt-Moebius inversion of the PBW logarithmic-derivative identity. -/
noncomputable def sullivanGen (n : ℕ) : ℚ :=
  (∑ d ∈ Nat.divisors n,
    (ArithmeticFunction.moebius (n / d) : ℚ) * (-1 : ℚ) ^ (n - d) * (lucas2 d : ℚ)) / (n : ℚ)

/-- The golden ratio `phi = (1 + sqrt 5) / 2`, whose square `phi^2 = (3 + sqrt 5) / 2`
is the exact exponential growth rate of the Sullivan minimal model generators of
`CP^2 # CP^2 # CP^2`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- For the connected sum `M = CP^2 # CP^2 # CP^2` (a formal simply-connected 4-manifold
with Koszul cohomology algebra `H^*(M; Q)` of Poincare polynomial `1 + 3t^2 + t^4` and
loop-space homology `H_*(Omega M; Q) = Q<e_1, e_2, e_3> / (e_1^2 + e_2^2 + e_3^2)`):

1. Over `Q(i)`, the invertible basis change `u = e_1 + i e_2, v = e_1 - i e_2, w = e_3`
   transforms the quadratic relation `e_1^2 + e_2^2 + e_3^2` into `(1/2)(u v + v u + 2 w^2)`.
   By Bergman's Diamond Lemma, `Q<u, v, w> / (u v + v u + 2 w^2)` admits a degree-preserving
   normal-form projection onto `uv`-free words, whose count in degree `n` is `hilbLoop n`
   (`F_{2n+2}`), giving Hilbert-Poincare series `(1 - 3t + t^2)^{-1}`.
2. The logarithmic derivative of `(1 - 3t + t^2)^{-1}` is `sum_{k >= 1} lucas2(k) t^k`, and
   the PBW graded-Lie relation uniquely determines the Sullivan minimal model generator counts
   `a_n = sullivanGen n` (with initial values `a_1 = 3, a_2 = 5, a_3 = 5, a_4 = 10, a_5 = 24, a_6 = 55`).
3. With `phi = (1 + sqrt 5) / 2`, `lucas2 n = phi^{2n} + phi^{-2n}`, yielding the explicit
   two-sided error bound `|n * a_n - phi^{2n}| <= 1 + n * phi^n` and the quantitative lower
   bound `a_n >= phi^{2n} / (2n)` for every `n >= 1`.
4. Consequently `a_n ~ phi^{2n} / n` as `n -> infinity`, and the exact exponential growth
   base of the Sullivan minimal model generators (and rational homotopy groups) is
   `phi^2 = (3 + sqrt 5) / 2`. -/
theorem main :
    -- (1) Loop-space homology algebra basis & Hilbert-Poincare series (1 - 3t + t^2)^{-1}
    ((∃ nf : Word3 → Word3 → ℚ,
        (∀ w u, nf w u ≠ 0 → IsUVFree u ∧ u.length = w.length) ∧
        (∀ w, IsUVFree w → ∀ u, nf w u = if u = w then 1 else 0) ∧
        (∀ p s u, nf (p ++ [0, 1] ++ s) u + nf (p ++ [1, 0] ++ s) u +
            2 * nf (p ++ [2, 2] ++ s) u = 0)) ∧
     (∀ n : ℕ, (uvFreeWords n).Nodup ∧
        (∀ w : Word3, w ∈ uvFreeWords n ↔ w.length = n ∧ IsUVFree w) ∧
        (uvFreeWords n).length = hilbLoop n)) ∧
    -- (2) Logarithmic derivative, PBW Moebius inversion, and initial Sullivan generator counts
    ((∀ m : ℕ, 1 ≤ m →
        (m : ℤ) * (hilbLoop m : ℤ) =
          ∑ k ∈ Finset.Icc 1 m, (lucas2 k : ℤ) * (hilbLoop (m - k) : ℤ)) ∧
     (∀ b : ℕ → ℚ,
        (∀ m : ℕ, 1 ≤ m →
          ∑ d ∈ Nat.divisors m, (-1 : ℚ) ^ (m - d) * (d : ℚ) * b d = (lucas2 m : ℚ)) ↔
        (∀ n : ℕ, 1 ≤ n → b n = sullivanGen n)) ∧
     (sullivanGen 1 = 3 ∧ sullivanGen 2 = 5 ∧ sullivanGen 3 = 5 ∧
      sullivanGen 4 = 10 ∧ sullivanGen 5 = 24 ∧ sullivanGen 6 = 55)) ∧
    -- (3) Binet formula, two-sided error bound, and quantitative lower bound for all n >= 1
    ((∀ n : ℕ, (lucas2 n : ℝ) = phi ^ (2 * n) + (phi ^ (2 * n))⁻¹) ∧
     (∀ n : ℕ, 1 ≤ n →
        |(n : ℝ) * (sullivanGen n : ℝ) - phi ^ (2 * n)| ≤ 1 + (n : ℝ) * phi ^ n) ∧
     (∀ n : ℕ, 1 ≤ n → phi ^ (2 * n) / (2 * (n : ℝ)) ≤ (sullivanGen n : ℝ))) ∧
    -- (4) Exact asymptotic formula and exponential growth rate phi^2 = (3 + sqrt 5) / 2
    ((∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
        |(n : ℝ) * (sullivanGen n : ℝ) / phi ^ (2 * n) - 1| < ε) ∧
     (∀ ε : ℝ, 0 < ε → ε < phi ^ 2 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (phi ^ 2 - ε) ^ n ≤ (sullivanGen n : ℝ) ∧ (sullivanGen n : ℝ) ≤ (phi ^ 2 + ε) ^ n)) := by
  sorry

end OMA.S_mo_469580
