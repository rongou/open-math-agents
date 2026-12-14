import Mathlib

/-!
# A quasi-polynomial lower bound for Wielandt's function
Source: https://mathoverflow.net/questions/261940

Wielandt's theorem: there is `f : ℕ → ℕ` such that every finite group `G` with a subnormal
subgroup `H` having trivial centralizer satisfies `|G| ≤ f |H|`. The asker quotes the lower bound
`f(60^n) ≥ 60^n * n!` (from `Alt(5)^n < Alt(5) ≀ Sym(n)`), i.e. `f(N) ≥ N^{Ω(log log N)}`, and asks
for the best known bounds.

Claim. For every `m ≥ 2` there are a finite group `G` (the affine group `AGL_m(F_3)` of the
vector space `F_3^m`, realised as `AffineEquiv`s) and a proper subgroup `H` (the affine maps whose
linear part is `±1`, i.e. `x ↦ ±x + b`) such that `H` is subnormal (indeed normal) in `G`, the
centralizer of `H` in `G` is trivial, `|H| = 2 * 3^m` and `|G| ≥ 3^(m*m)`.

Consequently every Wielandt function satisfies `f(2 * 3^m) ≥ 3^(m*m)`, that is
`f(N) ≥ N^{Ω(log N)}` along `N = 2 * 3^m`, which is quasi-polynomial in `N` and far larger than the
quoted `N^{Ω(log log N)}`. (For normal `H` one has `G ↪ Aut H` and `|Aut H| ≤ |H|^{log₂ |H|}`, so the exponent `log N` is the right order for normal `H`; the statement does not close the gap to the Pettet upper bound for subnormal `H`.) The construction is elementary and folklore.
-/

namespace OMA.S_mo_261940

theorem main : ∀ m : ℕ, 2 ≤ m → ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
    H.IsSubnormal ∧ H ≠ ⊤ ∧ Subgroup.centralizer (H : Set G) = ⊥ ∧
      Nat.card H = 2 * 3 ^ m ∧ 3 ^ (m * m) ≤ Nat.card G := by
  sorry

end OMA.S_mo_261940
