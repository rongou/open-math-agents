import Mathlib.Algebra.Polynomial.Degree.Defs

/-! # Non-quasi-isomorphism of U(g) -> RHom_Λ(k, k) for the 1D Lie algebra
Source: https://mathoverflow.net/questions/290333
Credit: @yhay81

The question asks for an elementary proof that the canonical map U(g) -> RHom_Λ(X, X)
is a quasi-isomorphism, where Λ = (∧^* g^∨, δ_CE) is the Chevalley-Eilenberg dg-algebra.
As Daniel Pomerleano points out in the comments, this fails already for the 1-dimensional
abelian Lie algebra g = k (over any field k): here Λ = k[ε]/(ε^2) with δ_CE = 0, and
replacing k by its free Koszul resolution P_n = Λ with differential d(a, b) = (0, a)
(multiplication by ε), the induced differential on Hom_Λ(P_•, k) vanishes identically,
so the total cohomology is the direct product ∏_{n ∈ ℕ} Hom_Λ(P_n, k) ≅ k[[x]] rather
than U(g) = k[x]. In particular, the canonical map U(g) = k[x] -> ∏_{n ∈ ℕ} Hom_Λ(P_n, k)
is injective but not surjective (one must complete k[x] to k[[x]]).
-/
namespace OMA.S_mo_290333

theorem main :
    ∀ (k : Type) [Field k],
    let mulL : (k × k) → (k × k) → (k × k) := fun x y => (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
    let actL : (k × k) → k → k := fun x v => x.1 * v
    let d : (k × k) → (k × k) := fun x => (0, x.1)
    let aug : (k × k) → k := fun x => x.1
    let HomL := {f : (k × k) → k //
      (∀ x y, f (x + y) = f x + f y) ∧ (∀ r x, f (mulL r x) = actL r (f x))}
    -- (1) Exactness of the Koszul resolution ... -> Λ -d-> Λ -aug-> k -> 0
    (∀ x, d (d x) = (0, 0)) ∧
    (∀ x, d x = (0, 0) ↔ ∃ y, d y = x) ∧
    (∀ x, aug (d x) = 0) ∧
    (∀ x, aug x = 0 ↔ ∃ y, d y = x) ∧
    (∀ v : k, ∃ x, aug x = v) ∧
    -- (2) Vanishing of the induced coboundary on Hom_Λ(P_n, k)
    (∀ f : HomL, ∀ x : k × k, f.1 (d x) = 0) ∧
    -- (3) The canonical map U(g) = k[x] -> ∏_{n : ℕ} Hom_Λ(P_n, k) is injective but not surjective
    let phi : Polynomial k → (ℕ → HomL) := fun p n =>
      ⟨fun x => x.1 * p.coeff n,
        ⟨fun x y => by simp [add_mul], fun r x => by simp [mulL, actL, mul_assoc]⟩⟩
    Function.Injective phi ∧ ¬ Function.Surjective phi := by
  sorry

end OMA.S_mo_290333
