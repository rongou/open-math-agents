import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H1_R1
/-! Split the exterior branch by multiplier size after excluding dense endpoint-dependent families. -/

-- Source: reductions/Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R2.H2.R1.H1.R1.lean
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H1_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma explicitDisjoint_subset {α : Type*} {T₁ T₀ : Finset (α × α × α)}
    (hsub : T₁ ⊆ T₀) (h : ExplicitDisjoint T₀) : ExplicitDisjoint T₁ :=
  ⟨fun _ _ _ _ h1 h2 => h.inj₀ (hsub h1) (hsub h2),
   fun _ _ _ _ h1 h2 => h.inj₁ (hsub h1) (hsub h2),
   fun _ _ _ _ h1 h2 => h.inj₂ (hsub h1) (hsub h2)⟩

/-- No dense subfamily has its multiplier determined by either endpoint alone. -/
private def Sparse (ρ : ℝ) (S : Finset ℝ²) (U : Finset (S × S × S))
    (a : (S × S × S) → ℝˣ) : Prop :=
  ∀ V ⊆ U, ∀ f : ℝ² → ℝˣ,
    ((∀ e ∈ V, a e = f (e.1 : ℝ²)) ∨ (∀ e ∈ V, a e = f (e.2.2 : ℝ²))) →
    (V.card : ℝ) < ρ * (S.card : ℝ)^2

private def Residual (I : ℝ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 12 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (U : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      ExplicitDisjoint U →
      (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : ℝ² → Fin 3, ∀ e ∈ U, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ U, I (a e : ℝ) ∧ (b e : ℝ) < 0 ∧ (a e : ℝ) + (b e : ℝ) = 1 ∧
        (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) →
      (3 * δ / 16) * (S.card : ℝ)^2 ≤ U.card → Sparse ρ S U a →
      ∃ V ⊆ U, ρ * (S.card : ℝ)^2 ≤ V.card ∧
        ∃ φ : ℝ² → ℝˣ, ∀ e ∈ V, φ (e.1 : ℝ²) = φ (e.2.2 : ℝ²) * a e

/-- The third point lies at most one segment length beyond the first point. -/
def H1 : Prop := Residual (fun x => 1 < x ∧ x ≤ 2)

/-- The third point lies more than one segment length beyond the first point. -/
def H2 : Prop := Residual (fun x => 2 < x)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro near far δ hd hdl
  obtain ⟨r, hr, M, short⟩ := near δ hd hdl
  obtain ⟨s, hs, N, long⟩ := far δ hd hdl
  refine ⟨min r s, lt_min hr hs, max M N, ?_⟩
  intro S hS h5 hSG T a b ⟨disj, inj, dist, ⟨c, color⟩, aff⟩ dense
  have sq : (0 : ℝ) ≤ (S.card : ℝ)^2 := sq_nonneg _
  by_contra bad
  have sparse (U : Finset (S × S × S)) (sub : U ⊆ T) (t : ℝ) (ht : min r s ≤ t) :
      Sparse t S U a := by
    intro V vu f hf
    by_contra! big
    have vt := Finset.Subset.trans vu sub
    apply bad
    refine ⟨V, vt, (mul_le_mul_of_nonneg_right ht sq).trans big, ?_⟩
    rcases hf with left | right
    · refine ⟨fun p => if c p = 0 then f p else 1, ?_⟩
      intro e he
      obtain ⟨hx, _, hz⟩ := color e (vt he)
      simp [hx, hz, left e he]
    · refine ⟨fun p => if c p = 2 then (f p)⁻¹ else 1, ?_⟩
      intro e he
      obtain ⟨hx, _, hz⟩ := color e (vt he)
      simp [hx, hz, right e he]
  have sign (e) (he : e ∈ T) : 1 < (a e : ℝ) ∧ (b e : ℝ) < 0 := by
    obtain ⟨_, neg, sum, _⟩ := aff e he
    constructor <;> linarith only [neg, sum]
  let p := fun e => (a e : ℝ) ≤ 2
  let X := T.filter p
  let Y := T.filter (fun e => ¬ p e)
  have xt : X ⊆ T := Finset.filter_subset _ _
  have yt : Y ⊆ T := Finset.filter_subset _ _
  by_cases large : (3 * δ / 16) * (S.card : ℝ)^2 ≤ X.card
  · obtain ⟨V, vx, card, phi⟩ := short S ((le_max_left M N).trans hS) h5 hSG X a b
      (explicitDisjoint_subset xt disj) (inj.mono (Finset.coe_subset.mpr xt))
      (fun e he => dist e (xt he)) ⟨c, fun e he => color e (xt he)⟩
      (fun e he => ⟨⟨(sign e (xt he)).1, (Finset.mem_filter.mp he).2⟩,
        (sign e (xt he)).2, (aff e (xt he)).2.2⟩) large (sparse X xt r (min_le_left r s))
    exact bad ⟨V, Finset.Subset.trans vx xt,
      (mul_le_mul_of_nonneg_right (min_le_left r s) sq).trans card, phi⟩
  · have total : (X.card : ℝ) + (Y.card : ℝ) = T.card := by
      have h : X.card + Y.card = T.card := Finset.card_filter_add_card_filter_not p
      exact_mod_cast h
    have other : (3 * δ / 16) * (S.card : ℝ)^2 ≤ Y.card := by
      linarith only [dense, total, large]
    obtain ⟨V, vy, card, phi⟩ := long S ((le_max_right M N).trans hS) h5 hSG Y a b
      (explicitDisjoint_subset yt disj) (inj.mono (Finset.coe_subset.mpr yt))
      (fun e he => dist e (yt he)) ⟨c, fun e he => color e (yt he)⟩
      (fun e he => ⟨lt_of_not_ge (Finset.mem_filter.mp he).2,
        (sign e (yt he)).2, (aff e (yt he)).2.2⟩) other (sparse Y yt s (min_le_right r s))
    exact bad ⟨V, Finset.Subset.trans vy yt,
      (mul_le_mul_of_nonneg_right (min_le_right r s) sq).trans card, phi⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H1_R1_H2_R1
