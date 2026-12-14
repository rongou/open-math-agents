import Mathlib

/-!
# How can I transform $\sum_{n=1}^{\infty}\frac{(-1)^{n+1}}{n^k\sin(\pi rn)}$ into a modular form?
Source: https://mathoverflow.net/questions/379999

QUESTION (in your own words): For odd `k` the functions
`f_k(z) = sum_{n>=1} (-1)^{n+1} / (n^k sin(pi z n))` on the upper half-plane
satisfy `f_k(z+2) = f_k(z)` and a transformation formula relating `f_k(z)` and
`f_k(1/z)` up to polynomial terms. The asker asks how to transform `f_k` into a
(genuine) modular form, suspecting a connection with modular forms over
`Gamma(2)` of weight `1-k`.

ANSWER: The literal write-up on the page claiming that `(i/2) f_k(2z+1)` itself
is a modular form of weight `1-k` is false for `k >= 1` (for `k > 1` there is
no nonzero holomorphic modular form of negative weight on a finite-index
subgroup; for `k = 1` weight `0` would force constancy, which this nonconstant
function is not; numerically the weight `1-k` slash action fails). The correct
transformation is: first shift and rescale, `g_k(z) = f_k(2z+1)/(2i)`, whose
q-expansion is `sum_{n>=1} sigma_k^{(o)}(n) / n^k q^n` with
`sigma_k^{(o)}(n) = sum_{d|n, d odd} d^k` and `q = e^{2 pi i z}`. Then apply
the `k`-th Euler derivative `Theta^k = (q d/dq)^k`, i.e. `(2 pi i)^{-k}` times
the ordinary `k`-th derivative of the q-series. Termwise this gives
`sum_{n>=1} sigma_k^{(o)}(n) q^n`. Finally
`sigma_k^{(o)}(n) = sigma_k(n) - 2^k sigma_k(n/2)` (second term only for even
`n`), so this series is, up to an explicit constant and the scalar
`-(2(k+1)/B_{k+1})`, the combination `E_{k+1}(z) - 2^k E_{k+1}(2z)` of the
level-one Eisenstein series of weight `k+1` and its rescaling. That
combination (with the usual `E_2` q-expansion in the exceptional case
`k = 1`, where the quasimodular anomaly of `E_2` cancels in the combination)
is a genuine modular form of weight `k+1` over `Gamma0(2)` in Mathlib's
`ModularForm` sense. The `E_2` anomaly cancellation is checked sign by sign.

HOW THE LEAN STATEMENT ENCODES IT: `fk` is the asker's series, verbatim.
`sigmaOdd` is the asker's `sigma_k^{(o)}`. The first conjunct is the
q-expansion of the shifted/rescaled `fk` (the sign `1/(2i)` is checked
numerically and from `1/sin(pi w) = -2i sum_{odd d} e^{i pi w d}`). The second
conjunct says the `k`-th derivative (hence `(2 pi i)^{-k}` times it, the `k`-th
Euler derivative of the q-series) of that q-expansion is the
`sigmaOdd` q-series. The third asserts the existence of an actual
`ModularForm` over `Gamma0(2)` of weight `k+1` equal to the displayed constant
plus scalar multiple of that derivative series. Parts not settled: the
asker's formulas (1) and (2) as stated, the attached L-function, and any
computation of individual `sigma_k^{(o)}(n)` values; the page's related
`Eichler integral` discussion is not settled and is not claimed. The answer
to the transformation question on the page has the wrong sign and omits the
Euler derivative; this statement is the corrected transformation.
-/

namespace OMA.S_mo_379999

open Complex UpperHalfPlane

/-- The asker's function `f_k(z) = sum_{n>=1} (-1)^{n+1} / (n^k sin(pi z n))`. -/
noncomputable def fk (k : ℕ) (z : ℍ) : ℂ :=
  ∑' n : ℕ+, ((-1 : ℂ) ^ ((n : ℕ) + 1)) / ((n : ℂ) ^ k * sin (Real.pi * (z : ℂ) * (n : ℂ)))

/-- The asker's `sigma_k^{(o)}(n) = sum_{d|n, d odd} d^k`. -/
def sigmaOdd (k n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter Odd, d ^ k

/-- The point `2z + 1` in the upper half-plane. -/
def shift (z : ℍ) : ℍ :=
  ⟨2 * (z : ℂ) + 1, by
    simp only [Complex.add_im, Complex.mul_im, Complex.one_im, coe_im]
    norm_num
    linarith [im_pos z]⟩

/-- The q-expansion of the shifted and rescaled `fk`, as a function on `ℂ`
(agreeing with the shifted `fk` on the upper half-plane set). -/
noncomputable def gExp (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ+, ((sigmaOdd k (n : ℕ) : ℂ) / (n : ℂ) ^ k) * exp (2 * Real.pi * Complex.I * z) ^ (n : ℕ)

/-- The q-series obtained by applying `Theta^k = (q d/dq)^k` termwise. -/
noncomputable def thetaSeries (k : ℕ) (z : ℍ) : ℂ :=
  ∑' n : ℕ+, (sigmaOdd k (n : ℕ) : ℂ) * exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ)

theorem main : ∀ k : ℕ, Odd k → ∃ H : ModularForm
    ((CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ))) ((k : ℤ) + 1),
    (∀ z : ℍ, fk k (shift z) / (2 * Complex.I) =
      ∑' n : ℕ+, ((sigmaOdd k (n : ℕ) : ℂ) / (n : ℂ) ^ k) *
        exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℕ)) ∧
    (∀ z : ℍ, iteratedDerivWithin k (gExp k) upperHalfPlaneSet (z : ℂ) =
      (2 * Real.pi * Complex.I) ^ k * thetaSeries k z) ∧
    (∀ z : ℍ, H z = (1 - (2 : ℂ) ^ k) +
      (-(2 * ((k : ℂ) + 1) / (bernoulli (k + 1) : ℂ))) * thetaSeries k z) := by
  sorry

end OMA.S_mo_379999
