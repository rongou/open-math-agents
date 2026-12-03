import OMAStatements.S_mo_331697
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

namespace CubicDirectionalSplit

open OMA.S_mo_331697

private def shiftSite (s : Bool → Coordinate) (p : Plane) : (MarkedX × Plane) ≃ (MarkedX × Plane) where
  toFun v := ((v.1.1 + s v.1.2, v.1.2), v.2 + p)
  invFun v := ((v.1.1 - s v.1.2, v.1.2), v.2 - p)
  left_inv v := by simp
  right_inv v := by simp

private def planarEquiv : PlanarEdge ≃ PlanarEdge where
  toFun := planarDual
  invFun e := (e.1 - step (!e.2), !e.2)
  left_inv e := by simp [planarDual]
  right_inv e := by simp [planarDual]

private lemma planarDual_eq {e f : PlanarEdge} : planarDual e = planarDual f ↔ e = f :=
  planarEquiv.injective.eq_iff

private lemma vertex_bijective : Function.Bijective dualVertex := by
  have h : dualVertex = ⇑(shiftSite (fun b ↦ if b then 1 else 0) 0) := by
    funext v
    simp [dualVertex, shiftSite]
  rw [h]
  exact Equiv.bijective _

private lemma cell_bijective : Function.Bijective dualCell :=
  (shiftSite (fun b ↦ if b then 0 else 1) (1, 1)).bijective

private lemma edge_bijective : Function.Bijective dualEdge := by
  let e := (shiftSite (fun _ ↦ 1) 0).sumCongr ((Equiv.refl Coordinate).prodCongr planarEquiv)
  have h : dualEdge = ⇑e := by
    funext v
    rcases v with ⟨⟨x, b⟩, p⟩ | ⟨x, q⟩ <;> simp [e, dualEdge, shiftSite, planarEquiv]
  rw [h]
  exact e.bijective

private lemma face_bijective : Function.Bijective dualFace := by
  let e := (shiftSite (fun _ ↦ 0) (1, 1)).sumCongr ((Equiv.addRight (1 : Coordinate)).prodCongr planarEquiv)
  have h : dualFace = ⇑e := by
    funext v
    rcases v with ⟨⟨x, b⟩, p⟩ | ⟨x, q⟩ <;> simp [e, dualFace, shiftSite, planarEquiv]
  rw [h]
  exact e.bijective

private lemma steps_sum (d : Bool) : step d + step (!d) = (1, 1) := by
  cases d <;> simp [step]

private lemma corner_dual (v : Plane) (e : PlanarEdge) :
    corner v e ↔ squareSide (planarDual e) v := by
  rcases e with ⟨p, d⟩
  simp [corner, squareSide, planarDual, eq_comm, or_comm]

private lemma side_dual (e : PlanarEdge) (q : Plane) :
    squareSide e q ↔ corner (q + (1, 1)) (planarDual e) := by
  rcases e with ⟨p, d⟩
  have h1 : q + (1, 1) = (q + step (!d)) + step d := by
    rw [add_assoc, add_comm (step (!d)), steps_sum]
  have h2 : q + (1, 1) = (q + step d) + step (!d) := by
    rw [add_assoc, steps_sum]
  change (p = q ∨ p = q + step (!d)) ↔
    (q + (1, 1) = p + step d ∨ q + (1, 1) = (p + step d) + step (!d))
  constructor
  · intro h
    rcases h with (h | h)
    · exact Or.inr (by rw [h]; exact h2)
    · exact Or.inl (by rw [h]; exact h1)
  · intro h
    rcases h with (h | h)
    · exact Or.inr ((add_right_cancel (h1.symm.trans h)).symm)
    · exact Or.inl ((add_right_cancel (add_right_cancel (h2.symm.trans h))).symm)

private lemma reverse_vertex_edge (v : Vertex) (e : Edge) :
    vertexEdge v e ↔ faceCell (dualEdge e) (dualVertex v) := by
  rcases v with ⟨⟨x, b⟩, p⟩
  rcases e with ⟨⟨y, d⟩, q⟩ | ⟨y, e⟩
  · cases b <;> cases d <;> simp [vertexEdge, faceCell, dualEdge, dualVertex, eq_comm]
  · cases b <;> simp [vertexEdge, faceCell, dualEdge, dualVertex, corner_dual]

private lemma reverse_edge_face (e : Edge) (f : Face) :
    edgeFace e f ↔ edgeFace (dualFace f) (dualEdge e) := by
  rcases e with ⟨⟨x, b⟩, p⟩ | ⟨x, e⟩ <;> rcases f with ⟨⟨y, d⟩, q⟩ | ⟨y, f⟩
  · rfl
  · simp [edgeFace, dualEdge, dualFace, corner_dual, eq_comm]
  · simp [edgeFace, dualEdge, dualFace, side_dual, eq_comm]
  · simp [edgeFace, dualEdge, dualFace, planarDual_eq, eq_comm, or_comm]

private lemma reverse_face_cell (f : Face) (c : Cell) :
    faceCell f c ↔ vertexEdge (dualCell c) (dualFace f) := by
  rcases c with ⟨⟨x, b⟩, p⟩
  rcases f with ⟨⟨y, d⟩, q⟩ | ⟨y, e⟩
  · cases b <;> cases d <;> simp [faceCell, vertexEdge, dualCell, dualFace, eq_comm]
  · cases b <;> simp [faceCell, vertexEdge, dualCell, dualFace, side_dual]

private lemma step_ne_zero (d : Bool) : step d ≠ 0 := by
  cases d
  · intro h
    exact one_ne_zero (congrArg Prod.fst h : (1 : Coordinate) = 0)
  · intro h
    exact one_ne_zero (congrArg Prod.snd h : (1 : Coordinate) = 0)

private lemma side_inj {A : Type} [AddGroup A] (x s : A) (hs : s ≠ 0) :
    Function.Injective (fun b : Bool ↦ x + if b then s else 0) := by
  intro a b h
  have h' := add_left_cancel h
  cases a <;> cases b <;> simp_all

private lemma disk_flag_inj (f : MarkedX × Plane) :
    Function.Injective (fun sides : Bool × Bool ↦ flagEdge (.inl (f, sides))) := by
  rcases f with ⟨⟨x, b⟩, p⟩
  rintro ⟨d, s⟩ ⟨d', s'⟩ h
  have hh := Sum.inr.inj h
  have hd : d = d' := congrArg (fun g : Coordinate × PlanarEdge ↦ g.2.2) hh
  subst d'
  have hs := congrArg (fun g : Coordinate × PlanarEdge ↦ g.2.1) hh
  exact Prod.ext rfl (side_inj p (step (!d)) (step_ne_zero (!d)) hs)

private lemma long_flag_inj (f : Coordinate × PlanarEdge) :
    Function.Injective (fun sides : Bool ⊕ (Bool × Bool) ↦ flagEdge (.inr (f, sides))) := by
  rcases f with ⟨x, e⟩
  rintro (s | ⟨d, s⟩) (s' | ⟨d', s'⟩) h
  · exact congrArg Sum.inl (side_inj x 1 one_ne_zero (congrArg Prod.fst (Sum.inr.inj h)))
  · cases h
  · cases h
  · have hh := Sum.inl.inj h
    have hd : d = d' := congrArg (fun g : MarkedX × Plane ↦ g.1.2) hh
    subst d'
    have hs := congrArg (fun g : MarkedX × Plane ↦ g.2) hh
    exact congrArg Sum.inr (Prod.ext rfl (side_inj e.1 (step e.2) (step_ne_zero e.2) hs))

private lemma flag_injective : Function.Injective (fun p : Flag ↦ (flagEdge p, flagFace p)) := by
  rintro (⟨f, s⟩ | ⟨f, s⟩) (⟨f', s'⟩ | ⟨f', s'⟩) h
  · have hf : f = f' := Sum.inl.inj (congrArg Prod.snd h)
    subst f'
    have hs := disk_flag_inj f (congrArg Prod.fst h)
    rw [hs]
  · cases congrArg Prod.snd h
  · cases congrArg Prod.snd h
  · have hf : f = f' := Sum.inr.inj (congrArg Prod.snd h)
    subst f'
    have hs := long_flag_inj f (congrArg Prod.fst h)
    rw [hs]

private lemma flag_incident (p : Flag) : edgeFace (flagEdge p) (flagFace p) := by
  rcases p with ⟨⟨⟨x, b⟩, q⟩, d, s⟩ | ⟨⟨x, e⟩, s | ⟨d, s⟩⟩ <;>
    cases s <;> simp [flagEdge, flagFace, edgeFace, corner, squareSide]

private lemma exists_flag (e : Edge) (f : Face) :
    edgeFace e f ↔ ∃ p : Flag, flagEdge p = e ∧ flagFace p = f := by
  constructor
  · intro h
    rcases e with ⟨⟨x, b⟩, p⟩ | ⟨x, e⟩ <;> rcases f with ⟨⟨y, d⟩, q⟩ | ⟨y, f⟩
    · contradiction
    · obtain ⟨rfl, (rfl | rfl)⟩ := h
      · exact ⟨.inr ((x, f), .inr (b, false)), by simp [flagEdge], rfl⟩
      · exact ⟨.inr ((x, f), .inr (b, true)), rfl, rfl⟩
    · obtain ⟨rfl, (hp | hp)⟩ := h
      · refine ⟨.inl (((x, d), q), e.2, false), ?_, rfl⟩
        simp [flagEdge]
        exact Prod.ext hp.symm rfl
      · refine ⟨.inl (((x, d), q), e.2, true), ?_, rfl⟩
        simp [flagEdge]
        exact Prod.ext hp.symm rfl
    · obtain ⟨rfl, (rfl | rfl)⟩ := h
      · exact ⟨.inr ((x, e), .inl false), by simp [flagEdge], rfl⟩
      · exact ⟨.inr ((y, e), .inl true), rfl, rfl⟩
  · rintro ⟨p, rfl, rfl⟩
    exact flag_incident p

private lemma counts :
    Nat.card Vertex = 54 ∧ Nat.card Edge = 108 ∧ Nat.card Face = 108 ∧
    Nat.card Cell = 54 ∧ Nat.card Flag = 540 ∧
    (Nat.card Edge : ℚ) / Nat.card Vertex = 2 ∧ (Nat.card Face : ℚ) / Nat.card Cell = 2 ∧
    (Nat.card Flag : ℚ) / Nat.card Edge = 5 ∧ (Nat.card Flag : ℚ) / Nat.card Face = 5 ∧
    (Nat.card Flag : ℚ) / Nat.card Vertex = 10 ∧ (Nat.card Flag : ℚ) / Nat.card Cell = 10 ∧
    (Nat.card Flag : ℚ) / Nat.card Vertex < 12 := by
  have hc : Nat.card Coordinate = 3 := Nat.card_zmod 3
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  norm_num [Nat.card_prod, Nat.card_sum, hc, hb]

end CubicDirectionalSplit

open CubicDirectionalSplit in
theorem OMA.solution : type_of% @OMA.S_mo_331697.main := by
  exact ⟨vertex_bijective, edge_bijective, face_bijective, cell_bijective, reverse_vertex_edge,
    reverse_edge_face, reverse_face_cell, flag_injective, exists_flag, counts⟩
