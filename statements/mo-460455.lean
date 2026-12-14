import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Question about the homogeneity of the state space of a type $\mathrm{III}_1$ factor

Source: https://mathoverflow.net/questions/460455 (comments on the question).

In the discussion of why unitarily equivalent normal states $\psi$ and $u \psi u^*$ have
modular operators with the same spectrum, the commenters note that
$\Delta_{u \psi u^*} = (u J u J) \Delta_\psi (u J u J)^*$, where $u$ is unitary and $J$ is
the antiunitary modular conjugation, and deduce equality of spectra from two general operator
facts:
1. Similarity (in particular, unitary conjugation) preserves the spectrum: in any unital
   $\mathbb{C}$-algebra $A$, for any unit $u \in A^\times$ and $a \in A$,
   $\operatorname{spectrum}_{\mathbb{C}}(u a u^{-1}) = \operatorname{spectrum}_{\mathbb{C}}(a)$.
2. On any complex normed space $H$, if $u : H \simeq_{\ell i, \mathbb{C}} H$ is a unitary
   ($\mathbb{C}$-linear isometric equivalence) and $J : H \simeq_{\ell i, \overline{\cdot}} H$
   is an antiunitary (conjugate-linear isometric equivalence), then $x \mapsto u(J(u(J(x))))$
   is a unitary operator ($H \simeq_{\ell i, \mathbb{C}} H$).

Conventions: spectra are `spectrum ℂ`, unitaries are `LinearIsometryEquiv (RingHom.id ℂ)`,
and antiunitaries are `LinearIsometryEquiv (starRingEnd ℂ)`.

Credit: @yhay81

Not stated here: von Neumann algebra standard forms, ultrapowers of faithful normal states,
or the full Connes-Størmer theorem on type $\mathrm{III}_1$ factors.
-/

namespace OMA.S_mo_460455

theorem main :
    (∀ (A : Type) [Ring A] [Algebra ℂ A] (u : Aˣ) (a : A),
      spectrum ℂ ((u : A) * a * ((u⁻¹ : Aˣ) : A)) = spectrum ℂ a) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
      (u : H ≃ₗᵢ[ℂ] H) (J : H ≃ₛₗᵢ[starRingEnd ℂ] H),
      ∃ W : H ≃ₗᵢ[ℂ] H, ∀ x : H, W x = u (J (u (J x)))) := by
  sorry

end OMA.S_mo_460455
