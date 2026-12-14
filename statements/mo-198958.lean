import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Flat Connections on Ring Spectra

Source: https://mathoverflow.net/questions/198958 (question body).

In the discrete algebraic background of the question, for a ring homomorphism $\phi : A \to B$,
the tensor product $B \otimes_A B$ carries the structure of the Sweedler $B$-coring, with
counit given by multiplication $\varepsilon(b_1 \otimes b_2) = b_1 b_2$, comultiplication
$\Delta(b_1 \otimes b_2) = (b_1 \otimes 1) \otimes_B (1 \otimes b_2) \cong b_1 \otimes 1 \otimes b_2$
under the canonical isomorphism $(B \otimes_A B) \otimes_B (B \otimes_A B) \cong B \otimes_A B \otimes_A B$,
and kernel $K = \ker(\varepsilon)$ containing the elements $b \otimes 1 - 1 \otimes b$.

We formalize this Sweedler coring structure for any commutative $A$-algebra $B$: there exist
$A$-algebra homomorphisms
- $\varepsilon : B \otimes_A B \to_A B$ with $\varepsilon(b_1 \otimes b_2) = b_1 b_2$,
- $\Delta : B \otimes_A B \to_A B \otimes_A (B \otimes_A B)$ with
  $\Delta(b_1 \otimes b_2) = b_1 \otimes (1 \otimes b_2)$,
- $\mu_L, \mu_R : B \otimes_A (B \otimes_A B) \to_A B \otimes_A B$ with
  $\mu_L(b_1 \otimes (b_2 \otimes b_3)) = (b_1 b_2) \otimes b_3$ and
  $\mu_R(b_1 \otimes (b_2 \otimes b_3)) = b_1 \otimes (b_2 b_3)$,
satisfying the left and right counit axioms $\mu_L \circ \Delta = \mathrm{id}$ and
$\mu_R \circ \Delta = \mathrm{id}$, and $\varepsilon(b \otimes 1 - 1 \otimes b) = 0$ for all $b \in B$.

Conventions: `TensorProduct A B B` is written `B ⊗[A] B` via `open scoped TensorProduct`.

Credit: @yhay81

Not stated here: non-commutative ring spectra, the DGA $\Omega^\bullet$ built from $K$,
flat connections, or a higher categorical Riemann-Hilbert correspondence.
-/

namespace OMA.S_mo_198958

open scoped TensorProduct

theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
      ∃ (ε : B ⊗[A] B →ₐ[A] B)
        (Δ : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B))
        (μL μR : B ⊗[A] (B ⊗[A] B) →ₐ[A] B ⊗[A] B),
        (∀ b₁ b₂ : B, ε (b₁ ⊗ₜ[A] b₂) = b₁ * b₂) ∧
        (∀ b₁ b₂ : B, Δ (b₁ ⊗ₜ[A] b₂) = b₁ ⊗ₜ[A] ((1 : B) ⊗ₜ[A] b₂)) ∧
        (∀ b₁ b₂ b₃ : B, μL (b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] b₃)) = (b₁ * b₂) ⊗ₜ[A] b₃) ∧
        (∀ b₁ b₂ b₃ : B, μR (b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] b₃)) = b₁ ⊗ₜ[A] (b₂ * b₃)) ∧
        μL.comp Δ = AlgHom.id A (B ⊗[A] B) ∧
        μR.comp Δ = AlgHom.id A (B ⊗[A] B) ∧
        (∀ b : B, ε (b ⊗ₜ[A] (1 : B) - (1 : B) ⊗ₜ[A] b) = 0) := by
  sorry

end OMA.S_mo_198958
