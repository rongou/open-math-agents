import OMAStatements.S_mo_52552
import Mathlib

/-!
# Reduction of mo-52552 (perfect-group reduction and sharp `< 60` order bound)

-- Credit: @bigdegenenergy

Using the natural isomorphism `H₁(G; ℤ) ≃+ Gᵃᵇ ⊗[ℤ] ℤ ≃+ Gᵃᵇ` (`groupHomology.H1AddEquivOfIsTrivial`),
vanishing of the first integral group homology `H₁(G; ℤ)` implies that `G` is perfect
(`commutator G = ⊤`).

Splitting finite perfect groups at the sharp non-solvable threshold `|A₅| = 60` separates the
problem into:
* `H1`: every finite perfect group of order `< 60` is trivial (provable now via Sylow theory,
  coset permutation actions, and prime-order element counting; sharp because `A₅` is perfect of
  order `60`).
* `H2`: the complementary open remainder asking for a uniform higher-homology vanishing bound
  `N ≥ 2` across all finite perfect groups of order `≥ 60` using degrees `2 ≤ i ≤ N`.
-/

namespace OMA.R_mo_52552_R2

/-- Vanishing of `H₁(G; ℤ)` forces `Abelianization G` to be trivial via `H₁(G; ℤ) ≃+ Gᵃᵇ ⊗[ℤ] ℤ`. -/
lemma subsingleton_abelianization_of_subsingleton_H1 (G : Type) [Group G]
    (h : Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) 1)) :
    Subsingleton (Abelianization G) := by
  have htensor :
      Subsingleton (TensorProduct ℤ (Additive (Abelianization G)) (Rep.trivial ℤ G ℤ)) :=
    @Function.Injective.subsingleton _ _
      (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).symm
      (groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).symm.injective h
  have hadd : Subsingleton (Additive (Abelianization G)) :=
    @Function.Injective.subsingleton _ _
      (TensorProduct.rid ℤ (Additive (Abelianization G))).symm
      (TensorProduct.rid ℤ (Additive (Abelianization G))).symm.injective htensor
  exact ⟨fun a b => Additive.ofMul.injective (hadd.elim (Additive.ofMul a) (Additive.ofMul b))⟩

/-- Every group with vanishing first integral homology `H₁(G; ℤ)` is perfect (`commutator G = ⊤`). -/
lemma commutator_eq_top_of_subsingleton_H1 (G : Type) [Group G]
    (h : Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) 1)) :
    commutator G = ⊤ := by
  have hab : Subsingleton (Abelianization G) :=
    subsingleton_abelianization_of_subsingleton_H1 G h
  rw [eq_top_iff]
  intro g _
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  exact hab.elim (Abelianization.of g) 1

/-- Every finite perfect group of order `< 60` is trivial (sharp at `|A₅| = 60`). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G < 60 →
    commutator G = ⊤ → Subsingleton G

/-- Complementary open remainder: uniform higher-homology vanishing bound (`2 ≤ i ≤ N`) for finite
perfect groups of order `≥ 60`. -/
def H2 : Prop :=
  ∃ N : ℕ, 2 ≤ N ∧ ∀ (G : Type) [Group G] [Finite G], 60 ≤ Nat.card G →
    commutator G = ⊤ →
    (∀ i : ℕ, 2 ≤ i → i ≤ N → Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) i)) →
      Subsingleton G

theorem main : H1 → H2 → type_of% @OMA.S_mo_52552.main := by
  intro h1 h2
  obtain ⟨N, hN, hlarge⟩ := h2
  refine ⟨N, by omega, fun G _ _ hhom => ?_⟩
  have hperf : commutator G = ⊤ :=
    commutator_eq_top_of_subsingleton_H1 G (hhom 1 le_rfl (by omega))
  by_cases hcard : Nat.card G < 60
  · exact h1 G hcard hperf
  · exact hlarge G (Nat.le_of_not_lt hcard) hperf
      (fun i hi2 hiN => hhom i (by omega) hiN)

end OMA.R_mo_52552_R2
