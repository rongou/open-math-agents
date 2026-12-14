import OMAStatements.S_mo_179214

open OMA.S_mo_179214

namespace OMA.P_mo_179214

theorem key {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F]
    [Module K F] (B : E →ₗ[K] F →ₗ[K] K) [TopologicalSpace K] [T2Space K] :
    (∀ x : E, x ≠ 0 → ∃ y : F, B x y ≠ 0) ↔ T2Space (WeakBilin B) := by
  constructor
  · intro h
    have hB : Function.Injective B := by
      intro a b hab
      by_contra hne
      obtain ⟨y, hy⟩ := h (a - b) (sub_ne_zero.mpr hne)
      apply hy
      simp [hab]
    exact (WeakBilin.isEmbedding hB).t2Space
  · intro hT x hx
    by_contra hcon
    push_neg at hcon
    apply hx
    have hind : Topology.IsInducing (fun (z : WeakBilin B) y => B z y) := ⟨rfl⟩
    let x' : WeakBilin B := x
    have heq : (fun (z : WeakBilin B) y => B z y) x' = (fun (z : WeakBilin B) y => B z y) 0 := by
      funext y
      show B x y = B (0 : E) y
      simp [hcon y]
    have hins : Inseparable x' (0 : WeakBilin B) :=
      hind.inseparable_iff.mp (Inseparable.of_eq heq)
    exact hins.eq

end OMA.P_mo_179214

theorem OMA.solution : type_of% @OMA.S_mo_179214.main := by
  intro K E F _ _ _ _ _ B
  dsimp only
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      constructor
      · intro x hx
        by_contra hne
        obtain ⟨y, hy'⟩ := h1 x hne
        exact hy' (hx y)
      · intro y hy
        by_contra hne
        obtain ⟨x, hx'⟩ := h2 y hne
        exact hx' (hy x)
    · rintro ⟨h1, h2⟩
      constructor
      · intro x hx
        by_contra hc
        push_neg at hc
        exact hx (h1 x hc)
      · intro y hy
        by_contra hc
        push_neg at hc
        exact hy (h2 y hc)
  · intro _ _
    rw [← OMA.P_mo_179214.key B, ← OMA.P_mo_179214.key B.flip]
    simp only [LinearMap.flip_apply]
