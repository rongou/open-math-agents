import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Orthogonal idempotent decomposition of S₃-representations (Sym³, Alt³, and two copies of S_{(2,1)})
Source: https://mathoverflow.net/questions/342809
Credit: @yhay81

For any representation $\rho : S_3 \to \operatorname{End}_k(W)$ over a field $k$ with
$\operatorname{char}(k) \notin \{2, 3\}$ (i.e., $6 \ne 0$ in $k$), such as the natural
$S_3$-action on $T^{\otimes 3}$:
1. The symmetrizer $P_{\mathrm{sym}} = \frac{1}{6}\sum_{\sigma \in S_3} \rho(\sigma)$,
   the antisymmetrizer $P_{\mathrm{alt}} = \frac{1}{6}\sum_{\sigma \in S_3} \operatorname{sgn}(\sigma)\rho(\sigma)$,
   and the mixed-symmetry projection $P_{\mathrm{mix}} = 1 - P_{\mathrm{sym}} - P_{\mathrm{alt}}$
   form a complete system of central pairwise orthogonal idempotents in $\operatorname{End}_k(W)$.
2. As noted in Comment 1, the mixed-symmetry component $P_{\mathrm{mix}}$ splits further
   into two orthogonal idempotents $P_1, P_2$ ($P_1 + P_2 = P_{\mathrm{mix}}$) corresponding
   to the two copies of the Schur functor $S_{(2,1)}$.
-/
namespace OMA.S_mo_342809

theorem main :
    ∀ (k W : Type) [Field k] [AddCommGroup W] [Module k W],
      (6 : k) ≠ 0 →
      ∀ (ρ : Equiv.Perm (Fin 3) →* Module.End k W),
        let P_sym : Module.End k W := (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), ρ σ
        let P_alt : Module.End k W :=
          (6 : k)⁻¹ • ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : k) • ρ σ
        let P_mix : Module.End k W := 1 - P_sym - P_alt
        let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        let P₁ : Module.End k W := (2 : k)⁻¹ • ((1 + ρ s) * P_mix)
        let P₂ : Module.End k W := (2 : k)⁻¹ • ((1 - ρ s) * P_mix)
        P_sym * P_sym = P_sym ∧
        P_alt * P_alt = P_alt ∧
        P_mix * P_mix = P_mix ∧
        P_sym * P_alt = 0 ∧ P_alt * P_sym = 0 ∧
        P_sym * P_mix = 0 ∧ P_mix * P_sym = 0 ∧
        P_alt * P_mix = 0 ∧ P_mix * P_alt = 0 ∧
        P_sym + P_alt + P_mix = 1 ∧
        (∀ σ : Equiv.Perm (Fin 3), P_mix * ρ σ = ρ σ * P_mix) ∧
        P₁ + P₂ = P_mix ∧
        P₁ * P₁ = P₁ ∧ P₂ * P₂ = P₂ ∧
        P₁ * P₂ = 0 ∧ P₂ * P₁ = 0 := by
  sorry

end OMA.S_mo_342809
