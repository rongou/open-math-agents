import Mathlib

/-!
# A stronger version of a problem of Kenneth Brown using representations

Source: https://mathoverflow.net/questions/280126
Credit: @jagraj28

Source (MathOverflow): Let G be a finite group, L(G) its subgroup lattice and μ the Möbius
function on L(G). For a subgroup H of G, chi(H,G) := - sum over K in [H,G] of μ(K,G) |G:K|.
For any representation V of G and subgroup K, V^K is the fixed point subspace. Let
V_1, ..., V_n be (representatives of) the irreducible complex representations of G and
chi_i(H,G) := - sum over K in [H,G] of μ(K,G) dim(V_i^K).
Question: Is there i with chi_i(H,G) nonzero, and with all nonzero chi_j(H,G) of same sign?
(Asked for a given interval [H,G]; as the stronger version of the open problem whether chi(H,G)
is nonzero for every interval of finite groups [H,G], it is asked for every such interval.)

Interpretation choices:
- The question is stated affirmatively for every finite group `G` and every subgroup `H`.
- μ is Mathlib's Möbius function `IncidenceAlgebra.mu` of the (finite) lattice `Subgroup G`,
  and μ(K,G) is `mob K ⊤`.
- The irreducible complex representations are all `ρ : Representation ℂ G V` with
  `ρ.IsIrreducible` and `V` finite-dimensional (every irreducible complex representation of a
  finite group is finite-dimensional). The condition is invariant under isomorphism, so
  quantifying over all irreducible representations is the same as over representatives V_i.
- V^K is the invariant subspace of the restriction of ρ to K,
  `Representation.invariants (ρ.comp K.subtype)`, and dim is `Module.finrank ℂ`.
- Some chi_i nonzero and all nonzero chi_j of the same sign is stated as: some irreducible ρ
  has chi_ρ(H,G) ≠ 0, and chi_ρ(H,G) * chi_σ(H,G) ≥ 0 for all irreducible ρ, σ.
-/

namespace OMA.S_mo_280126

open Classical in
/-- The Möbius function of the subgroup lattice of a finite group. -/
noncomputable def mob {G : Type} [Group G] [Finite G] (K L : Subgroup G) : ℤ :=
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  letI : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  IncidenceAlgebra.mu ℤ K L

open Classical in
/-- `chiRep ρ H = - ∑_{K ∈ [H, G]} μ(K, G) dim (V^K)`. -/
noncomputable def chiRep {G : Type} [Group G] [Finite G] {V : Type} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G) : ℤ :=
  letI : Fintype (Subgroup G) := Fintype.ofFinite _;
  - ∑ K ∈ Finset.univ.filter (fun K : Subgroup G => H ≤ K),
      mob K ⊤ * (Module.finrank ℂ (Representation.invariants (ρ.comp K.subtype)) : ℤ)

theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ chiRep ρ H ≠ 0) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible →
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        (σ : Representation ℂ G W), σ.IsIrreducible →
      0 ≤ chiRep ρ H * chiRep σ H) := by
  sorry

end OMA.S_mo_280126
