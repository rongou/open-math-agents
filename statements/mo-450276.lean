import Mathlib

/-! # Ultrapowers in the category of structures and elementary embeddings
https://mathoverflow.net/questions/450276

The canonical sequence names give an initial realization of the ultrafilter diagram. -/
namespace OMA.S_mo_450276
open FirstOrder FirstOrder.Language Filter

theorem main : ∀ (I : Type*) (D : Ultrafilter I) (L : Language) (M N : Type*)
    [L.Structure M] [Nonempty M] [L.Structure N] (q : (I → M) → N),
    let fam := fun _ : I => M
    letI : ∀ i, L.Structure (fam i) := fun _ => ‹L.Structure M›
    (∀ (n : ℕ) (φ : L.Formula (Fin n)) (x : Fin n → I → M),
      φ.Realize (q ∘ x) ↔ ∀ᶠ i in (D : Filter I), φ.Realize (fun j => x j i)) ↔
    ∃! e : (D : Filter I).Product fam ↪ₑ[L] N, ∀ f : I → M, e (Quotient.mk _ f) = q f := by sorry

end OMA.S_mo_450276
