import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Factoring a group homomorphism through a free quotient via semidirect products

Source: https://mathoverflow.net/questions/475173 (question body of unanswered question).

The question states as a characterization that a group homomorphism $\varphi \colon G \to H$
factors through a surjective homomorphism onto the free group $F_k$ of rank $k$ (meaning there
exist a surjective homomorphism $\psi \colon G \to F_k$ and a homomorphism $f \colon F_k \to H$
with $\varphi = f \circ \psi$) if and only if there exists a normal subgroup
$N \leq \ker(\varphi)$ such that $G \cong N \rtimes F_k$ (with $N$ corresponding to the
kernel of the projection $N \rtimes F_k \to F_k$).

Here $F_k$ is `FreeGroup (Fin k)`, the semidirect product is `SemidirectProduct N (FreeGroup (Fin k)) act`
(`N ⋊[act] FreeGroup (Fin k)`) for an action `act : FreeGroup (Fin k) →* MulAut N`, and the
correspondence of `N` with the kernel of `SemidirectProduct.rightHom` is stated as
`∀ g : G, g ∈ N ↔ (e g).right = 1`.

Credit: @yhay81

Not stated here: the Hopficity argument for equal-rank groups, the cohomological dimension
obstruction in $H^i(H, M) \to H^i(G, M)$, or the open question for surface groups
$\pi_1(\Sigma_g) \to P$ with $P$ perfect.
-/

namespace OMA.S_mo_475173

/-- A group homomorphism `φ : G →* H` factors through a surjective homomorphism onto
`FreeGroup (Fin k)` if and only if there is a normal subgroup `N ≤ φ.ker`, an action of
`FreeGroup (Fin k)` on `N` by automorphisms, and an isomorphism `e : G ≃* N ⋊[act] FreeGroup (Fin k)`
sending `N` to the kernel of the right projection. -/
theorem main :
    ∀ {G H : Type*} [Group G] [Group H] (k : ℕ) (φ : G →* H),
      (∃ (ψ : G →* FreeGroup (Fin k)) (f : FreeGroup (Fin k) →* H),
        Function.Surjective ψ ∧ φ = f.comp ψ) ↔
      (∃ (N : Subgroup G) (_ : N.Normal) (act : FreeGroup (Fin k) →* MulAut N)
        (e : G ≃* N ⋊[act] FreeGroup (Fin k)),
        N ≤ φ.ker ∧ ∀ g : G, g ∈ N ↔ (e g).right = 1) := by
  sorry

end OMA.S_mo_475173
