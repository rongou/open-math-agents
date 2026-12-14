import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card →
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        ∃ U ⊆ T, η * (V.card : ℝ) ^ 2 ≤ U.card ∧
          ∀ v : V, Pi.single v (1 : ℝ) ∉ Submodule.span ℝ
            {r : V → ℝ | ∃ e ∈ U, ∃ L : ℝ² →ₗ[ℝ] ℝ, ∃ t : ℝ,
              r = Pi.single e.1 (L e.1.val + t) +
                Pi.single e.2.1 (L e.2.1.val + t) -
                Pi.single e.2.2 (L e.2.2.val + t)}

def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : Submodule ℝ (I → ℝ)),
    (∀ i : I, Pi.single i (1 : ℝ) ∉ S) →
    ∃ f : (I → ℝ) →ₗ[ℝ] ℝ, (∀ r ∈ S, f r = 0) ∧
      ∀ i : I, f (Pi.single i 1) ≠ 0

lemma scale_single {I : Type} [DecidableEq I] (f : (I → ℝ) →ₗ[ℝ] ℝ)
    (i : I) (a : ℝ) : f (Pi.single i a) = a * f (Pi.single i 1) := by
  have h : Pi.single i a = a • Pi.single i (1 : ℝ) := by
    ext j
    by_cases h : i = j
    · subst j
      simp
    · simp [Pi.single_eq_of_ne (Ne.symm h)]
  rw [h, map_smul]
  rfl

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3.H1 := by
  classical
  intro extract separate ρ hρ
  obtain ⟨η,hη,N,h⟩ := extract ρ hρ
  refine ⟨1,η,hη,N,?_⟩
  intro V hN nc X Y Z hX hY hZ dXY dXZ dYZ T ht hi hg
  obtain ⟨U,hUT,hU,hs⟩ := h V hN nc X Y Z hX hY hZ dXY dXZ dYZ T ht hi hg
  obtain ⟨f,hf,hn⟩ := separate V _ hs
  refine ⟨U,hUT,hU,fun v _ => Units.mk0 _ (hn v),?_⟩
  intro e he
  refine ⟨0,0,0,?_⟩
  have eqn (L : ℝ² →ₗ[ℝ] ℝ) (t : ℝ) :
      f (Pi.single e.1 (L e.1.val + t) + Pi.single e.2.1 (L e.2.1.val + t) -
        Pi.single e.2.2 (L e.2.2.val + t)) = 0 :=
    hf _ (Submodule.subset_span ⟨e,he,L,t,rfl⟩)
  simp only [map_sub, map_add, scale_single f _ (_ + _)] at eqn
  constructor
  · simpa [sub_eq_zero] using eqn 0 1
  · ext i
    have hi := eqn ((EuclideanSpace.proj i).toLinearMap) 0
    simp at hi
    change f (Pi.single e.1 1) * e.1.val i + f (Pi.single e.2.1 1) * e.2.1.val i =
      f (Pi.single e.2.2 1) * e.2.2.val i
    linarith

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2
