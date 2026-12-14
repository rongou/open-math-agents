import Mathlib

/-!
# Word lengths behind a discontinuous Busemann kernel on a free group

Source: https://mathoverflow.net/questions/199381 (discontinuity of the Radon–Nikodym derivative
for Patterson–Sullivan measures for word metrics on Gromov hyperbolic groups), a comment on the
question. In the free group on `x, y` with the non-free generating set `{x, x², y}`, the comment
shows the Busemann kernel `β_ζ(x, 1)` is not continuous in the boundary point `ζ`: for
`u = x^∞` it uses `d(x^{2k}, x) - d(x^{2k}, 1) = k - k = 0`, and for `u_n = x^{2n+1} y^∞` it uses
`d(x^{2n+1}, 1) - d(x^{2n+1}, x) = (n + 1) - n = 1` (and the same along the ray `x^{2n+1} y^m`).

Stated here are these word-length computations. Let `|g|` be the word length of `g` in
`FreeGroup (Fin 2)` (`x = of 0`, `y = of 1`) for the symmetric generating set
`S = {x, x⁻¹, x², x⁻², y, y⁻¹}`, and `d(g, h) = |g⁻¹ h|` (a symmetric metric, so
`d(x^{2k}, x) = |x⁻¹ x^{2k}|`). `IsLen g L` says `|g| = L`: some word in `S` of length `L` has
product `g`, and every word in `S` with product `g` has length at least `L`.

* for `k ≥ 1`: `|x^{2k}| = k` and `|x⁻¹ x^{2k}| = k`;
* for all `n, m`: `|x^{2n+1} y^m| = n + 1 + m` and `|x⁻¹ x^{2n+1} y^m| = n + m`.

The boundary limits and the `liminf` definition of `β` are not formalised.

Credit: @yhay81
-/

namespace OMA.S_mo_199381

theorem main :
    let x : FreeGroup (Fin 2) := FreeGroup.of 0
    let y : FreeGroup (Fin 2) := FreeGroup.of 1
    let S : Set (FreeGroup (Fin 2)) := {x, x⁻¹, x ^ 2, x⁻¹ ^ 2, y, y⁻¹}
    let IsLen : FreeGroup (Fin 2) → ℕ → Prop := fun g L =>
      (∃ l : List (FreeGroup (Fin 2)), (∀ s ∈ l, s ∈ S) ∧ l.prod = g ∧ l.length = L) ∧
      ∀ l : List (FreeGroup (Fin 2)), (∀ s ∈ l, s ∈ S) → l.prod = g → L ≤ l.length
    (∀ k : ℕ, 1 ≤ k → IsLen (x ^ (2 * k)) k ∧ IsLen (x⁻¹ * x ^ (2 * k)) k) ∧
    (∀ n m : ℕ, IsLen (x ^ (2 * n + 1) * y ^ m) (n + 1 + m) ∧
      IsLen (x⁻¹ * (x ^ (2 * n + 1) * y ^ m)) (n + m)) := by
  sorry

end OMA.S_mo_199381
