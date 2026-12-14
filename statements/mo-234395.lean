import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic

/-!
# Unboundedness of ramification filtration length at fixed prime degree

Source: https://mathoverflow.net/questions/234395

No upper bound on the ramification filtration length `n = min {i | G_i = {id}}` exists in terms
of the extension degree `[L : K]` alone. Specifically, for every prime `p` and every bound `N : ℕ`,
over the complete discretely valued local field `K = 𝔽_p((t)) = LaurentSeries (ZMod p)` there
exists a totally ramified cyclic Galois extension `L / K` of fixed degree `[L : K] = p` (given by
the Artin-Schreier polynomial `Y^p - Y - t^{-m}` with `m = p(N + 1) - 1`), equipped with an
extended discrete valuation `v : AddValuation L (WithTop ℤ)` of ramification index `p` and
uniformizer `π = t^{N+1} y`, whose exact ramification jump occurs at `n - 1 = m`:
`G_{n - 1} ≠ {id}` and `G_n = {id}` with `n = p(N + 1) > N`.

Credit: @yhay81
-/

namespace OMA.S_mo_234395

/-- Membership of `σ ∈ Gal(L / K)` in the `i`-th lower ramification group `G_i`:
`v(σ(x) - x) ≥ i + 1` for all `x ∈ O_L` (i.e. `v(x) ≥ 0`). -/
def InRamGroup {K L : Type*} [CommSemiring K] [Ring L] [Algebra K L]
    (v : AddValuation L (WithTop ℤ)) (i : ℕ) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : L, ((0 : ℤ) : WithTop ℤ) ≤ v x → (((i + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ v (σ x - x)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (N : ℕ),
      ∃ (L : Type) (_ : Field L) (_ : Algebra (LaurentSeries (ZMod p)) L)
        (v : AddValuation L (WithTop ℤ)) (n : ℕ),
        Module.finrank (LaurentSeries (ZMod p)) L = p ∧
        (∃ π : L, v π = ((1 : ℤ) : WithTop ℤ)) ∧
        (∀ x : LaurentSeries (ZMod p), x ≠ 0 →
          v (algebraMap (LaurentSeries (ZMod p)) L x) =
            (((p : ℤ) * x.order : ℤ) : WithTop ℤ)) ∧
        N < n ∧
        (∃ σ : L ≃ₐ[LaurentSeries (ZMod p)] L,
          σ ≠ AlgEquiv.refl ∧ InRamGroup v (n - 1) σ) ∧
        (∀ σ : L ≃ₐ[LaurentSeries (ZMod p)] L,
          InRamGroup v n σ → σ = AlgEquiv.refl) := by
  sorry

end OMA.S_mo_234395
