import OMAStatements.S_mo_385925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h D
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective D.mkQ (Submodule.range_mkQ D)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hmem : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    rw [← Submodule.Quotient.eq]
    have := hs' (D.mkQ x)
    simp only [Submodule.mkQ_apply] at this
    exact this.symm
  have hcomm : ∀ u v : L, ⁅u, v⁆ ∈ D := fun u v =>
    Submodule.subset_span ⟨(u, v), rfl⟩
  have hz : ∀ a : L, ∀ d ∈ D, ⁅a, d⁆ = 0 := by
    intro a d hd
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨u, v⟩, rfl⟩ := hx
      exact h a u v
    | zero => exact lie_zero a
    | add x y _ _ hx hy => rw [lie_add, hx, hy, add_zero]
    | smul c x _ hx => rw [lie_smul, hx, smul_zero]
  have key : ∀ a b c d : L, a - b ∈ D → c - d ∈ D → ⁅a, c⁆ = ⁅b, d⁆ := by
    intro a b c d hab hcd
    rw [← sub_eq_zero]
    have e : ⁅a, c⁆ - ⁅b, d⁆ = ⁅a - b, c⁆ + ⁅b, c - d⁆ := by
      simp only [sub_lie, lie_sub]
      abel
    rw [e, hz b _ hcd, ← lie_skew, hz c _ hab]
    simp
  let t : L →ₗ[k] D := LinearMap.codRestrict D (LinearMap.id - s ∘ₗ D.mkQ) (fun x => hmem x)
  have ht : ∀ x, ((t x : D) : L) = x - s (D.mkQ x) := fun x => rfl
  refine ⟨s, LinearEquiv.ofLinearMap (D.mkQ.prod t) (s.coprod D.subtype) ?_ ?_, hs', ?_, ?_⟩
  · apply LinearMap.ext
    rintro ⟨q, d⟩
    have hq : D.mkQ (d : L) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact d.2
    apply Prod.ext
    · show D.mkQ (s q + d) = q
      rw [map_add, hq, add_zero, hs']
    · apply Subtype.ext
      show ((t (s q + d) : D) : L) = d
      rw [ht, map_add, hq, add_zero, hs']
      abel
  · apply LinearMap.ext
    intro x
    show s (D.mkQ x) + ((t x : D) : L) = x
    rw [ht]
    abel
  · intro x
    rfl
  · intro x y
    have h0 : D.mkQ ⁅x, y⁆ = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hcomm x y
    refine ⟨?_, ?_⟩
    · show D.mkQ ⁅x, y⁆ = 0
      exact h0
    · show ((t ⁅x, y⁆ : D) : L) = _
      rw [ht, h0, map_zero, sub_zero]
      apply key
      · exact hmem x
      · exact hmem y
