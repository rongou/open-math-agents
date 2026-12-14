import Mathlib.Data.ZMod.Basic

/-!
# Exactness of the Bockstein coefficient sequence `0 → ZMod n → ZMod (n * m) → ZMod m → 0`

Source: https://mathoverflow.net/questions/323413 (question body).
The question introduces the Bockstein homomorphism associated to the extension
`Z_n --(·m)--> Z_{nm} --> Z_m`, where `·m` is the additive group homomorphism given by
multiplication by `m`. We formalize the exactness of this short exact sequence of additive
groups for positive integers `n, m`: the multiplication-by-`m` map `ι : ZMod n →+ ZMod (n * m)`
is injective, the canonical projection `π : ZMod (n * m) →+ ZMod m` (`ZMod.castHom`) is
surjective, and `Set.range ι = {x | π x = 0}`.
Credit: @yhay81

Not stated here: the open question of generalizing the Wu formula `Sq^{d-j}(x_j) = u_{d-j} x_j`
to higher Bockstein homomorphisms `β_{(n,m)}`.
-/

namespace OMA.S_mo_323413

theorem main :
    ∀ (n m : ℕ), 0 < n → 0 < m →
      ∃ (ι : ZMod n →+ ZMod (n * m)),
        (∀ k : ℕ, ι (k : ZMod n) = ((m * k : ℕ) : ZMod (n * m))) ∧
        Function.Injective ι ∧
        Function.Surjective (ZMod.castHom (dvd_mul_left m n) (ZMod m)) ∧
        Set.range ι = {x : ZMod (n * m) | ZMod.castHom (dvd_mul_left m n) (ZMod m) x = 0} := by
  sorry

end OMA.S_mo_323413
