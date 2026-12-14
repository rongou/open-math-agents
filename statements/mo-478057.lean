import Mathlib

/-!
# Are there orthogonality relations for the Burnside ring / table of marks known?

Source: https://mathoverflow.net/questions/478057
Credit: @marcusbuffett

Möbius inversion on the subgroup lattice gives an orthogonality
relation for the marks. For a subgroup H, its dual functional sums
the marks at all L containing H, weighted by the subgroup-lattice
Möbius function. On the transitive set G/K this is the number of
points whose stabilizer is exactly H. Thus for representatives of
the conjugacy classes, the pairing is diagonal with positive
diagonal. Dividing by the diagonal gives the dual basis over the
rationals.
-/

namespace OMA.S_mo_478057

open scoped BigOperators
open MulAction

noncomputable def mark {G : Type} [Group G] [Finite G] (H K : Subgroup G) : ℤ := by
  classical
  letI := Fintype.ofFinite (G ⧸ K)
  exact ((Finset.univ.filter fun x : G ⧸ K => H ≤ stabilizer G x).card : ℤ)

noncomputable def exactMark {G : Type} [Group G] [Finite G] (H K : Subgroup G) : ℤ := by
  classical
  letI := Fintype.ofFinite (G ⧸ K)
  exact ((Finset.univ.filter fun x : G ⧸ K => stabilizer G x = H).card : ℤ)

noncomputable def dualMark {G : Type} [Group G] [Finite G] (H K : Subgroup G) : ℤ := by
  classical
  letI := Fintype.ofFinite (Subgroup G)
  letI : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  exact ∑ L ∈ Finset.Ici H, IncidenceAlgebra.mu ℤ H L * mark L K

theorem main :
  ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G),
    dualMark H K = exactMark H K ∧
      (0 < dualMark H K ↔ ∃ g : G, K.map (MulAut.conj g).toMonoidHom = H) := by
  sorry

end OMA.S_mo_478057
