import OMAStatements.S_wp_chern_s_conjecture_affine_geometry

namespace OMA.R_wp_chern_s_conjecture_affine_geometry_R1

open OMA.S_wp_chern_s_conjecture_affine_geometry

/-- Localize the Euler number on the inverse image of an invariant affine plane.
The components of this locus have their induced topology. In adapted charts,
displacement from the plane is a section of the quotient tangent bundle.
Its differential in the normal directions is the identity. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model n) M]
    (S : AffineSubspace ℝ (Model n)),
    let k := Module.finrank ℝ S.direction
    0 < k → k < n →
    (∀ p q : M,
      let e := (chartAt (Model n) p).symm.trans (chartAt (Model n) q)
      ∀ x ∈ e.source, ∃ U : Set (Model n), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
        ∃ a : Model n ≃ᵃ[ℝ] Model n, Set.EqOn e a U ∧ a '' (S : Set (Model n)) = S) →
    let Z := {p : M // chartAt (Model n) p p ∈ S}
    let N := fun c : ConnectedComponents Z => {z : Z // ConnectedComponents.mk z = c}
    ∃ (_ : Fintype (ConnectedComponents Z)) (charts : ∀ c, ChartedSpace (Model k) (N c)),
      (∀ c, CompactSpace (N c) ∧ ConnectedSpace (N c) ∧
        @AffineTransitions k (N c) _ (charts c)) ∧
      eulerCharacteristic n M = ∑ c, eulerCharacteristic k (N c)

/-- The residual case: vanishing on underlying manifolds which admit no affine
atlas adapted to any positive-dimensional proper affine plane. Quantifying
over alternative preferred charts makes this independent of their origins. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model n) M],
    0 < n → AffineTransitions n M →
    (¬ ∃ (C : ChartedSpace (Model n) M) (S : AffineSubspace ℝ (Model n)),
      letI := C
      0 < Module.finrank ℝ S.direction ∧ Module.finrank ℝ S.direction < n ∧
      ∀ p q : M,
        let e := (chartAt (Model n) p).symm.trans (chartAt (Model n) q)
        ∀ x ∈ e.source, ∃ U : Set (Model n), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          ∃ a : Model n ≃ᵃ[ℝ] Model n, Set.EqOn e a U ∧ a '' (S : Set (Model n)) = S) →
    eulerCharacteristic n M = 0

theorem main : H1 → H2 → type_of% @OMA.S_wp_chern_s_conjecture_affine_geometry.main := by
  intro localize residual n
  induction n using Nat.strong_induction_on with
  | h n lower =>
    intro M top haus countable compact connected original hn ha
    by_contra hnonzero
    classical
    obtain ⟨C, S, hk, hkn, hf⟩ := not_not.mp (mt (residual n M hn ha) hnonzero)
    obtain ⟨components, charts, properties, total⟩ :=
      @localize n M top haus countable compact connected C S hk hkn hf
    let _ := components
    apply hnonzero
    rw [total]
    apply Finset.sum_eq_zero
    intro c _
    obtain ⟨hc, hconn, ha'⟩ := properties c
    exact @lower _ hkn _ _ inferInstance
      (@TopologicalSpace.Subtype.secondCountableTopology _ _ _
        (TopologicalSpace.Subtype.secondCountableTopology _))
      hc hconn (charts c) hk ha'

end OMA.R_wp_chern_s_conjecture_affine_geometry_R1
