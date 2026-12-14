import OMAStatements.S_opg_obstacle_number_of_planar_graphs

/-!
Reduction of the planar obstacle question to choosing faces of a straight-line drawing
and constructing a polygon through finitely many points in each chosen face.
-/

namespace OMA.R_opg_obstacle_number_of_planar_graphs_R1

open OMA.S_opg_obstacle_number_of_planar_graphs
open Set

/-- Finitely many points inside an open connected region lie in a polygon inside the region. -/
def H1 : Prop :=
  ∀ (U : Set Point) (S : Finset Point), IsOpen U → IsConnected U →
    S.Nonempty → (S : Set Point) ⊆ U →
    ∃ P : Set Point, IsPolygon P ∧ (S : Set Point) ⊆ P ∧ P ⊆ U

/-- A bounded number of faces of the edge segments meet all the nonedge segments. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
    ∃ (f : V → Point) (center : Fin k → Point),
      Function.Injective f ∧
      (∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear3 (f a) (f b) (f c)) ∧
      let free : Set Point := ⋂ a : V, ⋂ b : V, ⋂ (_ : G.Adj a b), (segment ℝ (f a) (f b))ᶜ
      (∀ i j, i ≠ j →
        Disjoint (connectedComponentIn free (center i)) (connectedComponentIn free (center j))) ∧
      ∀ a b : V, a ≠ b → ¬ G.Adj a b →
        ∃ i, (segment ℝ (f a) (f b) ∩ connectedComponentIn free (center i)).Nonempty

theorem main : H1 → H2 → type_of% @OMA.S_opg_obstacle_number_of_planar_graphs.main := by
  classical
  intro polygon ⟨k, placement⟩
  refine ⟨k, ?_⟩
  intro V _ G planar
  obtain ⟨f, center, hInjective, hGeneral, hFaces, hHit⟩ := placement V G planar
  let free : Set Point := ⋂ a : V, ⋂ b : V, ⋂ (_ : G.Adj a b), (segment ℝ (f a) (f b))ᶜ
  let face (i : Fin k) := connectedComponentIn free (center i)
  have hOpen : IsOpen free := by
    dsimp [free]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => ?_
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed.isOpen_compl
  let Nonedge := {ab : V × V // ab.1 ≠ ab.2 ∧ ¬ G.Adj ab.1 ab.2}
  let _ : Fintype Nonedge := Fintype.ofFinite Nonedge
  have witnesses (ab : Nonedge) :
      ∃ i : Fin k, ∃ p, p ∈ segment ℝ (f ab.1.1) (f ab.1.2) ∧ p ∈ face i := by
    obtain ⟨i, p, hp⟩ := hHit ab.1.1 ab.1.2 ab.2.1 ab.2.2
    exact ⟨i, p, hp.1, hp.2⟩
  choose index mark hSegment hFace using witnesses
  let marks (i : Fin k) : Finset Point :=
    (Finset.univ.filter fun ab : Nonedge => index ab = i).image mark
  have hInside (i : Fin k) : (marks i : Set Point) ⊆ face i := by
    intro p hp
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hp
    rw [← (Finset.mem_filter.mp hab).2]
    exact hFace ab
  have hChoose (i : Fin k) : ∃ P : Set Point,
      (P = ∅ ∨ IsPolygon P) ∧ (marks i : Set Point) ⊆ P ∧ P ⊆ face i := by
    by_cases hNonempty : (marks i).Nonempty
    · obtain ⟨p, hp⟩ := hNonempty
      have hConnected : IsConnected (face i) := isConnected_connectedComponentIn_iff.mpr
        (connectedComponentIn_nonempty_iff.mp ⟨p, hInside i hp⟩)
      obtain ⟨P, hP, hmarks, hsubset⟩ :=
        polygon (face i) (marks i) hOpen.connectedComponentIn hConnected ⟨p, hp⟩ (hInside i)
      exact ⟨P, Or.inr hP, hmarks, hsubset⟩
    · have hEmpty : marks i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNonempty
      exact ⟨∅, Or.inl rfl, by simp [hEmpty], empty_subset _⟩
  choose O hPolygon hMarks hSubset using hChoose
  refine ⟨f, O, hInjective, hGeneral, hPolygon, ?_, ?_⟩
  · intro i j hij
    exact (hFaces i j hij).mono (hSubset i) (hSubset j)
  · intro a b hab
    constructor
    · intro hAdj i
      refine Set.disjoint_left.mpr fun p hp hP => ?_
      have hFree : p ∈ free := connectedComponentIn_subset _ _ (hSubset i hP)
      have hAvoid : p ∉ segment ℝ (f a) (f b) :=
        Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hFree a) b) hAdj
      exact hAvoid hp
    · intro hClear
      by_contra hNotAdj
      let ab : Nonedge := ⟨(a, b), hab, hNotAdj⟩
      have hmark : mark ab ∈ marks (index ab) :=
        Finset.mem_image.mpr ⟨ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hClear (index ab)) (hSegment ab) (hMarks (index ab) hmark)

end OMA.R_opg_obstacle_number_of_planar_graphs_R1
