import OMAStatements.S_mse_69180

/-!
# Certifying a 57-cell drawing by separating planes

Credit: @gearashi

For a node and a nonincident strut, two strict endpoint comparisons certify
separation. For two struts, weak separation permits a shared node. A strict
comparison at either endpoint of the first strut keeps its open segment on
one side. All collision tests for a proposed drawing therefore use integer
normals and golden rational thresholds and inspect only node coordinates.
-/

namespace OMA.R_mse_69180_R1
open OMA.S_mse_69180

/-- Find one drawing and a finite list of separating-plane witnesses. -/
def H1 : Prop :=
  let height (a : Fin 3 → ℤ) : Point →ₗ[ℝ] ℝ := ∑ i, (a i : ℝ) • LinearMap.proj i
  let offset (b : ℚ × ℚ) : ℝ := b.1 + b.2 * tau
  ∃ p : Vertex → Point, Function.Injective p ∧ (∀ v, inLattice (p v)) ∧
    (∀ u v, edge u v → allowed (p v - p u)) ∧
    (∀ u v w, edge u v → w ≠ u → w ≠ v → ∃ a : Fin 3 → ℤ,
      height a (p u) < height a (p w) ∧ height a (p v) < height a (p w)) ∧
    ∀ u v s t, edge u v → edge s t → (u, v) ≠ (s, t) →
      ∃ (a : Fin 3 → ℤ) (b : ℚ × ℚ),
        height a (p u) ≤ offset b ∧ height a (p v) ≤ offset b ∧
        offset b ≤ height a (p s) ∧ offset b ≤ height a (p t) ∧
        (height a (p u) < offset b ∨ height a (p v) < offset b)

/-- A separating plane can meet the first strut only at an endpoint. -/
def H2 : Prop := ∀ (u v s t x : Point) (L : Point →ₗ[ℝ] ℝ) (k : ℝ),
    L u ≤ k → L v ≤ k → k ≤ L s → k ≤ L t → (L u < k ∨ L v < k) →
    x ∈ segment ℝ u v → x ∈ segment ℝ s t → x = u ∨ x = v

theorem main : H1 → H2 → type_of% @OMA.S_mse_69180.main := by
  rintro ⟨p, hinj, hgold, hstrut, nodePlane, strutPlane⟩ sound
  let height (a : Fin 3 → ℤ) : Point →ₗ[ℝ] ℝ := ∑ i, (a i : ℝ) • LinearMap.proj i
  have nodes : ∀ u v, edge u v → ∀ w, p w ∈ segment ℝ (p u) (p v) → w = u ∨ w = v := by
    intro u v huv w hw
    by_contra! hn
    obtain ⟨a, h₁, h₂⟩ := nodePlane u v w huv hn.1 hn.2
    have h : height a (p w) < height a (p w) :=
      (convex_halfSpace_lt (height a).isLinear (height a (p w))).segment_subset h₁ h₂ hw
    exact lt_irrefl _ h
  refine ⟨p, hinj, hgold, hstrut, nodes, ?_⟩
  intro u v s t huv hst hne x hx hy
  obtain ⟨a, b, h₁, h₂, h₃, h₄, strict⟩ := strutPlane u v s t huv hst hne
  rcases sound _ _ _ _ x (height a) _ h₁ h₂ h₃ h₄ strict hx hy with hu | hv
  · exact ⟨u, Or.inl rfl, nodes s t hst u (hu ▸ hy), hu⟩
  · exact ⟨v, Or.inr rfl, nodes s t hst v (hv ▸ hy), hv⟩

end OMA.R_mse_69180_R1
