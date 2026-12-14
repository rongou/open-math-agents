import OMAStatements.S_mo_315938

-- Credit: @chaselario
namespace OMA.R_mo_315938_R1

open OMA.S_mo_315938 Set Filter
open scoped ContDiff Topology

/-- Comparison estimate. The square root is the natural scaling because
multiplying a potential by a constant squares that factor in the determinant. -/
def H1 : Prop := ∀ (Ω : Set Plane) (f φ : Plane → ℝ) (u : ℝ → Plane → ℝ),
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → Convex ℝ Ω →
    ContDiffOn ℝ ∞ f Ω → (∀ x ∈ Ω, 0 < f x) → ContinuousOn φ (frontier Ω) →
    (∀ t : ℝ, 0 < t → solves Ω f φ (u t) t ∧
      ∀ v : Plane → ℝ, solves Ω f φ v t → EqOn v (u t) (closure Ω)) →
    ∀ t : ℝ, 0 < t → ∃ C : ℝ, ∀ s : ℝ, 0 < s → ∀ x ∈ Ω,
      dist (u s x) (u t x) ≤ C * |Real.sqrt s - Real.sqrt t|

/-- Interior estimates for the spatial derivatives, uniform over compact
parameter sets. No derivatives with respect to the multiplier occur here. -/
def H2 : Prop := ∀ (Ω : Set Plane) (f φ : Plane → ℝ) (u : ℝ → Plane → ℝ),
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → Convex ℝ Ω →
    ContDiffOn ℝ ∞ f Ω → (∀ x ∈ Ω, 0 < f x) → ContinuousOn φ (frontier Ω) →
    (∀ t : ℝ, 0 < t → solves Ω f φ (u t) t ∧
      ∀ v : Plane → ℝ, solves Ω f φ v t → EqOn v (u t) (closure Ω)) →
    ContinuousOn (fun z : ℝ × Plane => u z.1 z.2) (Ioi 0 ×ˢ Ω) →
    ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi 0 →
    ∀ K : Set Plane, IsCompact K → K ⊆ Ω → ∀ n : ℕ, ∃ C : ℝ, ∀ t ∈ I, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (u t) x‖ ≤ C

/-- The parameter problem: smooth scalar trajectories with locally uniform
bounds on their pure derivatives, without differentiating them in space. -/
def H3 : Prop := ∀ (Ω : Set Plane) (f φ : Plane → ℝ) (u : ℝ → Plane → ℝ),
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → Convex ℝ Ω →
    ContDiffOn ℝ ∞ f Ω → (∀ x ∈ Ω, 0 < f x) → ContinuousOn φ (frontier Ω) →
    (∀ t : ℝ, 0 < t → solves Ω f φ (u t) t ∧
      ∀ v : Plane → ℝ, solves Ω f φ v t → EqOn v (u t) (closure Ω)) →
    ContinuousOn (fun z : ℝ × Plane => u z.1 z.2) (Ioi 0 ×ˢ Ω) →
    (∀ x ∈ Ω, ContDiffOn ℝ ∞ (fun t => u t x) (Ioi 0)) ∧
    ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi 0 →
    ∀ K : Set Plane, IsCompact K → K ⊆ Ω → ∀ n : ℕ, ∃ C : ℝ, ∀ t ∈ I, ∀ x ∈ K,
      ‖iteratedDeriv n (fun s => u s x) t‖ ≤ C

/-- A PDE-independent separate regularity criterion on an open product.
Uniform bounds at all pure orders take the place of estimates for mixed
derivatives; one possible route is localization and Fourier decay. -/
def H4 : Prop := ∀ (U : Set ℝ) (V : Set Plane) (w : ℝ → Plane → ℝ),
    IsOpen U → IsOpen V → ContinuousOn (fun z : ℝ × Plane => w z.1 z.2) (U ×ˢ V) →
    (∀ t ∈ U, ContDiffOn ℝ ∞ (w t) V) →
    (∀ x ∈ V, ContDiffOn ℝ ∞ (fun t => w t x) U) →
    (∀ n : ℕ, ∃ C : ℝ, ∀ t ∈ U, ∀ x ∈ V,
      ‖iteratedDeriv n (fun s => w s x) t‖ + ‖iteratedFDeriv ℝ n (w t) x‖ ≤ C) →
    ContDiffOn ℝ ∞ (fun z : ℝ × Plane => w z.1 z.2) (U ×ˢ V)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_315938.main := by
  intro h₁ h₂ h₃ h₄ Ω f φ u ho hn hb hv hf hp hφ hu
  have hxreg (t : ℝ) (ht : 0 < t) : ContDiffOn ℝ ∞ (u t) Ω :=
    (hu t ht).1.2.2.1
  -- Freeze the parameter in the spatial increment, so no uniform bound on
  -- the spatial derivatives is needed to obtain joint continuity.
  have hc : ContinuousOn (fun z : ℝ × Plane => u z.1 z.2) (Ioi 0 ×ˢ Ω) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨C, hC⟩ := h₁ Ω f φ u ho hn hb hv hf hp hφ hu t ht
    have htime : ContinuousAt (fun z : ℝ × Plane => C * |Real.sqrt z.1 - Real.sqrt t|)
        (t, x) := by fun_prop
    have hspace : ContinuousAt (fun z : ℝ × Plane => u t z.2) (t, x) :=
      ((hxreg t ht).continuousOn.continuousAt (ho.mem_nhds hx)).comp continuousAt_snd
    apply Metric.continuousWithinAt_iff'.mpr
    intro ε hε
    have e := half_pos hε
    filter_upwards [self_mem_nhdsWithin,
      (Metric.continuousAt_iff'.mp htime _ e).filter_mono nhdsWithin_le_nhds,
      (Metric.continuousAt_iff'.mp hspace _ e).filter_mono nhdsWithin_le_nhds]
      with z hz ht' hx'
    have ht'' : C * |Real.sqrt z.1 - Real.sqrt t| < ε / 2 := by
      simp only [sub_self, abs_zero, mul_zero, dist_zero_right] at ht'
      exact lt_of_le_of_lt (le_abs_self _) ht'
    calc
      dist (u z.1 z.2) (u t x)
          ≤ dist (u z.1 z.2) (u t z.2) + dist (u t z.2) (u t x) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((hC z.1 hz.1 z.2 hz.2).trans_lt ht'') hx'
      _ = ε := add_halves ε
  obtain ⟨htreg, htbound⟩ := h₃ Ω f φ u ho hn hb hv hf hp hφ hu hc
  have hxbound := h₂ Ω f φ u ho hn hb hv hf hp hφ hu hc
  -- Localize both estimates on the same compact rectangle and pass to its
  -- interior. Its size is independent of the differentiation order.
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨I, hI, hti, hi⟩ := exists_compact_subset (isOpen_Ioi (a := (0 : ℝ))) ht
  obtain ⟨K, hK, hxk, hk⟩ := exists_compact_subset ho hx
  have hi' : interior I ⊆ Ioi 0 := interior_subset.trans hi
  have hk' : interior K ⊆ Ω := interior_subset.trans hk
  have hlocal := h₄ (interior I) (interior K) u isOpen_interior isOpen_interior
    (hc.mono (Set.prod_mono hi' hk'))
    (fun s hs => (hxreg s (hi' hs)).mono hk')
    (fun y hy => (htreg y (hk' hy)).mono hi') (by
      intro n
      obtain ⟨A, hA⟩ := htbound I hI hi K hK hk n
      obtain ⟨B, hB⟩ := hxbound I hI hi K hK hk n
      refine ⟨A + B, fun s hs y hy => ?_⟩
      exact add_le_add (hA s (interior_subset hs) y (interior_subset hy))
        (hB s (interior_subset hs) y (interior_subset hy)))
  exact (hlocal.contDiffAt ((isOpen_interior.prod isOpen_interior).mem_nhds
    (show (t, x) ∈ interior I ×ˢ interior K from ⟨hti, hxk⟩))).contDiffWithinAt

end OMA.R_mo_315938_R1
