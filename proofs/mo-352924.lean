import OMAStatements.S_mo_352924

open OMA.S_mo_352924

namespace OMA.P_mo_352924

open Submodule

lemma ray_face {n : ℕ} {C D : Cone n} {g : Fin n → ℝ}
    (hC : C = PointedCone.hull ℝ {g} ⊔ D)
    (hstrong : ∀ v ∈ C, -v ∈ C → v = 0)
    (hg : g ∉ D) : (PointedCone.hull ℝ {g}).IsFaceOf C := by
  let R : Cone n := PointedCone.hull ℝ {g}
  have hr : R ≤ C := by rw [hC]; exact le_sup_left
  have hd : D ≤ C := by rw [hC]; exact le_sup_right
  have hgc : g ∈ C := hr (subset_span (Set.mem_singleton g))
  change R.IsFaceOf C
  apply PointedCone.IsFaceOf.of_mem_of_add_mem_left hr
  intro x y hx hy hxy
  rw [hC] at hx hy
  obtain ⟨xb, hxb, u, hu, ex⟩ := mem_sup.mp hx
  obtain ⟨yb, hyb, w, hw, ey⟩ := mem_sup.mp hy
  obtain ⟨b, hb⟩ := mem_span_singleton.mp hxb
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hyb
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hxy
  change (b : ℝ) • g = xb at hb
  change (c : ℝ) • g = yb at hc
  change (a : ℝ) • g = x + y at ha
  rw [← hb] at ex
  rw [← hc] at ey
  have he : u + w = ((a : ℝ) - b - c) • g := by
    rw [← ex, ← ey] at ha
    rw [sub_smul, sub_smul]
    rw [ha]
    abel
  have huw := D.add_mem hu hw
  by_cases hpos : 0 < (a : ℝ) - b - c
  · exfalso
    apply hg
    exact (PointedCone.smul_mem_iff D hpos).mp (he ▸ huw)
  · have hh : 0 ≤ (b : ℝ) + c - a := by linarith
    have hneg : -(u+w) = ((b : ℝ) + c - a) • g := by
      rw [he, ← neg_smul]
      congr 1
      ring
    have hz : u + w = 0 := hstrong _ (hd huw) (by rw [hneg]; exact PointedCone.smul_mem C hh hgc)
    have hnu : -u = w := by
      calc
        -u = -u + (u+w) := by rw [hz, add_zero]
        _ = w := by abel
    have hu0 := hstrong u (hd hu) (by rw [hnu]; exact hd hw)
    rw [hu0, add_zero] at ex
    exact ex ▸ (mem_span_singleton.mpr ⟨b, rfl⟩)

lemma minimal_generators {n : ℕ} (C : Cone n)
    (hex : ∃ s : Finset (Fin n → ℝ), C = PointedCone.hull ℝ (s : Set (Fin n → ℝ))) :
    ∃ s : Finset (Fin n → ℝ), C = PointedCone.hull ℝ (s : Set (Fin n → ℝ)) ∧
      ∀ g ∈ s, g ∉ PointedCone.hull ℝ ((s.erase g : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
  classical
  obtain ⟨t, ht⟩ := hex
  let p : Finset (Finset (Fin n → ℝ)) := t.powerset.filter fun s => C = PointedCone.hull ℝ (s : Set (Fin n → ℝ))
  have hp : p.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self t, ht⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image p Finset.card hp
  have hs' := Finset.mem_filter.mp hs
  refine ⟨s, hs'.2, ?_⟩
  intro g hg h
  have hi : (s : Set (Fin n → ℝ)) = insert g ((s.erase g : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    rw [← Finset.coe_insert, Finset.insert_erase hg]
  have he : C = PointedCone.hull ℝ ((s.erase g : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    rw [hs'.2, hi]
    exact Submodule.span_insert_eq_span h
  have hmem : s.erase g ∈ p := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset g s).trans (Finset.mem_powerset.mp hs'.1)), he⟩
  exact (not_lt_of_ge (hmin _ hmem)) (Finset.card_erase_lt_of_mem hg)

end OMA.P_mo_352924

open OMA.P_mo_352924

theorem OMA.solution : type_of% @OMA.S_mo_352924.main := by
  classical
  intro n fan C hC
  obtain ⟨hmem, v, hv, hvC, hfaces⟩ := hC
  obtain ⟨t, ht⟩ := fan.integral_generators C hmem
  have hex : ∃ s : Finset (Fin n → ℝ), C = PointedCone.hull ℝ (s : Set (Fin n → ℝ)) := by
    exact ⟨t.image latticeVector, by simpa only [Finset.coe_image] using ht⟩
  obtain ⟨s, hs, hmin⟩ := minimal_generators C hex
  have hnon : s.Nonempty := by
    by_contra hn
    have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hs, he, Finset.coe_empty] at hvC
    have hz : PointedCone.hull ℝ (∅ : Set (Fin n → ℝ)) = ⊥ := Submodule.span_empty
    rw [hz, Submodule.mem_bot] at hvC
    apply hv
    ext i
    have hi := congrFun hvC i
    change (v i : ℝ) = 0 at hi
    exact_mod_cast hi
  let f : (Fin n → ℝ) → Cone n := fun g => PointedCone.hull ℝ {g}
  have hface : ∀ g ∈ s, (f g).IsFaceOf C := by
    intro g hg
    have hi : (s : Set (Fin n → ℝ)) = insert g ((s.erase g : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
      rw [← Finset.coe_insert, Finset.insert_erase hg]
    apply ray_face (D := PointedCone.hull ℝ ((s.erase g : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))) ?_ (fan.strongly_convex C hmem) (hmin g hg)
    rw [hs, hi]
    exact Submodule.span_insert _ _
  refine ⟨s.image f, hnon.image _, ?_, hmem, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hρ
    refine ⟨fan.faces_mem hmem (hface g hg), g, ?_, rfl⟩
    intro he
    exact hmin g hg (he ▸ Submodule.zero_mem _)
  · intro ρ hρ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hρ
    exact (hface g hg).le
  · intro τ hτ hle hall
    apply le_antisymm hle
    rw [hs]
    apply Submodule.span_le.mpr
    intro g hg
    exact hall (f g) (Finset.mem_image.mpr ⟨g, hg, rfl⟩) (Submodule.subset_span (Set.mem_singleton g))
