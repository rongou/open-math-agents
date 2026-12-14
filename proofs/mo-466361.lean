import OMAStatements.S_mo_466361

open Set

namespace OMA.S_mo_466361.Helper

theorem part1 {X Y : Type*} (edge : X → Y → Prop) (x : X) (y : Y) (I : Set X) (J : Set Y)
    (hI : I ⊆ {u | ¬ edge u y}) (hJ : J ⊆ {v | ¬ edge x v}) :
    (leftEdgeSet edge x I = rightEdgeSet edge y J ↔
        ∀ u v, (remainingGraph edge x y).Reachable u v →
          (selected (edge := edge) (x := x) (y := y) I J u ↔ selected I J v)) := by
  constructor
  · intro h
    have he : ∀ (u : {u : X // ¬ edge u y}) (v : {v : Y // ¬ edge x v}), edge u v →
        ((u : X) ∈ I ↔ (v : Y) ∈ J) := by
      intro u v huv
      have := congrArg (fun S => ((u : X), (v : Y)) ∈ S) h
      simp only [leftEdgeSet, rightEdgeSet, mem_setOf_eq, eq_iff_iff] at this
      constructor
      · intro hu; exact (this.1 ⟨huv, hu, v.2⟩).2.2
      · intro hv; exact (this.2 ⟨huv, u.2, hv⟩).2.1
    have hadj : ∀ a b, (remainingGraph edge x y).Adj a b →
        (selected (edge := edge) (x := x) (y := y) I J a ↔ selected I J b) := by
      rintro (a | a) (b | b) hab
      · exact hab.elim
      · exact he a b hab
      · exact (he b a hab).symm
      · exact hab.elim
    intro u v hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (hadj _ _ hbc)
  · intro H
    ext ⟨u, v⟩
    simp only [leftEdgeSet, rightEdgeSet, mem_setOf_eq]
    constructor
    · rintro ⟨he, hu, hxv⟩
      have hr : (remainingGraph edge x y).Reachable (.inl ⟨u, hI hu⟩) (.inr ⟨v, hxv⟩) :=
        SimpleGraph.Adj.reachable (show edge u v from he)
      exact ⟨he, hI hu, (H _ _ hr).1 hu⟩
    · rintro ⟨he, huy, hv⟩
      have hr : (remainingGraph edge x y).Reachable (.inl ⟨u, huy⟩) (.inr ⟨v, hJ hv⟩) :=
        SimpleGraph.Adj.reachable (show edge u v from he)
      exact ⟨he, (H _ _ hr).2 hv, hJ hv⟩

theorem part2 {X Y : Type*} (edge : X → Y → Prop) (I : Set X) :
    (∃ J, incidenceProduct edge I = restrictedIncidences edge J) ↔
      incidenceProduct edge I = ∅ ∨ distinguishedNeighborhoodClass edge I := by
  constructor
  · rintro ⟨J, hJ⟩
    by_cases hne : incidenceProduct edge I = ∅
    · exact Or.inl hne
    right
    obtain ⟨⟨⟨u0, y0⟩, z0⟩, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨hu0, hy0, w0, hw0, hz0⟩ := hp
    simp only at hu0 hy0 hz0
    have mem : ∀ u y z, (((u, y), z) ∈ incidenceProduct edge I ↔
        ((u, y), z) ∈ restrictedIncidences edge J) := by
      intro u y z; rw [hJ]
    have key : ∀ u y z w, u ∈ I → ¬ edge u y → w ∈ I → edge w z → edge u z := by
      intro u y z w hu hy hw hz
      exact ((mem u y z).1 ⟨hu, hy, w, hw, hz⟩).2.2
    have hz0' : edge u0 z0 := key u0 y0 z0 w0 hu0 hy0 hw0 hz0
    refine ⟨u0, ?_, ⟨y0, hy0⟩, ⟨z0, hz0'⟩, ?_⟩
    · ext u
      simp only [mem_setOf_eq]
      constructor
      · intro hu y
        constructor
        · intro h
          by_contra h'
          exact h' (key u0 y y u hu0 h' hu h)
        · intro h
          by_contra h'
          exact h' (key u y y u0 hu h' hu0 h)
      · intro hN
        have hJ0 : (y0, z0) ∈ J := ((mem u0 y0 z0).1 ⟨hu0, hy0, w0, hw0, hz0⟩).1
        have : ((u, y0), z0) ∈ restrictedIncidences edge J :=
          ⟨hJ0, fun h => hy0 ((hN y0).1 h), (hN z0).2 hz0'⟩
        exact ((mem u y0 z0).2 this).1
    · intro u y z hy hz huy huz
      have hJ0 : (y, z) ∈ J := ((mem u0 y z).1 ⟨hu0, hy, u0, hu0, hz⟩).1
      exact ((mem u y z).2 ⟨hJ0, huy, huz⟩).1
  · rintro (h | ⟨x, hI, ⟨y0, hy0⟩, ⟨z0, hz0⟩, hcl⟩)
    · exact ⟨∅, by rw [h]; ext p; simp [restrictedIncidences]⟩
    · refine ⟨{p | ¬ edge x p.1 ∧ edge x p.2}, ?_⟩
      have hxI : x ∈ I := by rw [hI]; intro y; exact Iff.rfl
      ext ⟨⟨u, y⟩, z⟩
      simp only [incidenceProduct, restrictedIncidences, mem_setOf_eq]
      constructor
      · rintro ⟨hu, hy, w, hw, hz⟩
        have hu' := hu
        have hw' := hw
        rw [hI] at hu' hw'
        simp only [mem_setOf_eq] at hu' hw'
        refine ⟨⟨fun h => hy ((hu' y).2 h), (hw' z).1 hz⟩, hy, (hu' z).2 ((hw' z).1 hz)⟩
      · rintro ⟨⟨hxy, hxz⟩, hy, hz⟩
        exact ⟨hcl u y z hxy hxz hy hz, hy, x, hxI, hxz⟩

end OMA.S_mo_466361.Helper

theorem OMA.solution : type_of% @OMA.S_mo_466361.main := by
  intro X Y edge
  exact ⟨fun x y I J hI hJ => OMA.S_mo_466361.Helper.part1 edge x y I J hI hJ,
    fun I => OMA.S_mo_466361.Helper.part2 edge I⟩
