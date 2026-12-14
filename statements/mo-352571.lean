import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Algebra.Module.Submodule.Map

/-!
# Functoriality of the transfinite $r$-divisible filtration on modules

Source: https://mathoverflow.net/questions/352571 (answer 1, beginning of proof of Claim).
Credit: @yhay81

For a commutative ring $R$, an element $r \in R$, and an $R$-module $M$, the answer defines
the transfinite filtration $M r^\alpha$ for ordinals $\alpha$ inductively by $M r^0 = M$,
$M r^{\alpha+1} = r \cdot (M r^\alpha)$, and $M r^\lambda = \bigcap_{\beta < \lambda} M r^\beta$
for limit ordinals $\lambda$, and notes that for every $R$-linear map $\varphi : M \to N$ and
every ordinal $\alpha$, $\varphi(M r^\alpha) \subseteq N r^\alpha$. Here we formalize this
transfinite filtration using `Ordinal.limitRecOn` on `Ordinal.{0}` and state that
`(divFiltration R M r α).map φ ≤ divFiltration R N r α`.

Not stated here: the non-concreteness and non-accessibility of the derived category
$\mathrm{ho}(D(R))$ proved in the rest of the answer.
-/

namespace OMA.S_mo_352571

def mulBy (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (r : R) : M →ₗ[R] M where
  toFun m := r • m
  map_add' := smul_add r
  map_smul' c m := smul_comm r c m

noncomputable def divFiltration (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) : Ordinal.{0} → Submodule R M :=
  fun α => Ordinal.limitRecOn α
    (⊤ : Submodule R M)
    (fun _ S => S.map (mulBy R M r))
    (fun o _ f => ⨅ b : {b : Ordinal.{0} // b < o}, f b.1 b.2)

theorem main :
    ∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] (r : R) (φ : M →ₗ[R] N) (α : Ordinal.{0}),
      (divFiltration R M r α).map φ ≤ divFiltration R N r α := by
  sorry

end OMA.S_mo_352571
