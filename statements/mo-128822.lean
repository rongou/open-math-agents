import Mathlib
/-! # Divisibility of all entries in an intersection form
https://mathoverflow.net/questions/128822

A free symmetry criterion in the transverse-intersection description: `I` indexes maximal components, `A` is their intersection matrix, and `P i j` is the finite set of intersection points of representatives after moving to transverse position (including for diagonal entries). `w` is the local intersection contribution. It suffices that a common finite group act freely on each such point set preserving the contributions. -/
namespace OMA.S_mo_128822

theorem main : ∀ (G I : Type*) [Group G] [Fintype G] (A : I → I → ℤ)
    (P : I → I → Type*) [∀ i j, Fintype (P i j)] [∀ i j, MulAction G (P i j)]
    (w : ∀ i j, P i j → ℤ),
    (∀ i j, A i j = ∑ p, w i j p) →
    (∀ i j (p : P i j), Function.Injective (fun g : G => g • p)) →
    (∀ i j (g : G) (p : P i j), w i j (g • p) = w i j p) →
    ∀ i j, (Fintype.card G : ℤ) ∣ A i j := by sorry
end OMA.S_mo_128822
