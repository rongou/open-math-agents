import Mathlib

/-!
# Naive fixed points of `μ_p` acting on `𝔸¹` do not form a subfunctor

Source: https://mathoverflow.net/questions/470825, comment on the question by Alex Youcis
(answering Question 1, why `X^G(S)` must quantify over all `S`-schemes `S'`): take `μ_p` acting
on `𝔸¹` over `𝔽_p` by `g · x = g x`. The naive fixed points over `𝔽_p`,
`{x ∈ 𝔽_p : g x = x for all g ∈ μ_p(𝔽_p)}`, are all of `𝔽_p` since `μ_p(𝔽_p)` is trivial;
but over `R = 𝔽_p[T]/(T^p - 1)` the image of `1` is not naively fixed, since `T ∈ μ_p(R)` and
`T · 1 = T ≠ 1`. So the naive definition is not even functorial.
Credit: @yhay81

Formal version (affine points, `S = Spec A`): the naive fixed-point set of `μ_p` on `𝔸¹(A) = A`
is `N(A) = {x : A | ∀ g : A, g^p = 1 → g * x = x}`. For a prime `p`: (i) every element of
`ZMod p` lies in `N(ZMod p)`; (ii) the image of `1` under `ZMod p → R`, with
`R = AdjoinRoot (X^p - 1)`, does not lie in `N(R)`.

Not stated here: the correct (stable) fixed-point functor and its representability.
-/

namespace OMA.S_mo_470825

open Polynomial

/-- Over `𝔽_p` every point is naively `μ_p`-fixed, but the image of `1` in
`𝔽_p[T]/(T^p - 1)` is not. -/
theorem main : ∀ p : ℕ, p.Prime →
    (∀ x : ZMod p, ∀ g : ZMod p, g ^ p = 1 → g * x = x) ∧
    ¬ (∀ g : AdjoinRoot (X ^ p - 1 : (ZMod p)[X]), g ^ p = 1 →
      g * algebraMap (ZMod p) (AdjoinRoot (X ^ p - 1 : (ZMod p)[X])) 1 =
        algebraMap (ZMod p) (AdjoinRoot (X ^ p - 1 : (ZMod p)[X])) 1) := by
  sorry

end OMA.S_mo_470825
