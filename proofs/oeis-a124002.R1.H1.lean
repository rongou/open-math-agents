import OMAReductions.R_oeis_a124002_R1
import Mathlib
-- Credit: @LordMike

/-! Kelly's argument for regular graphs: in `G - v` the neighbours of `v` are exactly the vertices
of degree `r - 1`, so an isomorphism `G - v ≃ H - σ v` extends by `v ↦ σ v`. -/

open Classical in
lemma a124002_ncard_induce {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (u : (({v} : Set (Fin n))ᶜ : Set (Fin n))) :
    ((G.induce (({v} : Set (Fin n))ᶜ : Set (Fin n))).neighborSet u).ncard + (if G.Adj u v then 1 else 0) =
      (G.neighborSet u).ncard := by
  have himg : Subtype.val '' ((G.induce (({v} : Set (Fin n))ᶜ : Set (Fin n))).neighborSet u) =
      G.neighborSet u \ {v} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.2⟩
    · rintro ⟨hy, hyv⟩
      exact ⟨⟨y, hyv⟩, hy, rfl⟩
  have h1 := Set.ncard_image_of_injective ((G.induce (({v} : Set (Fin n))ᶜ : Set (Fin n))).neighborSet u)
    Subtype.val_injective
  rw [himg] at h1
  rw [← h1]
  split_ifs with h
  · exact Set.ncard_sdiff_singleton_add_one h (Set.toFinite _)
  · simp [Set.sdiff_singleton_eq_self (show v ∉ G.neighborSet u from h)]

lemma a124002_ncard_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H)
    (u : α) : (H.neighborSet (φ u)).ncard = (G.neighborSet u).ncard := by
  have : φ '' G.neighborSet u = H.neighborSet (φ u) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (φ.map_adj_iff).2 hw
    · intro hy
      refine ⟨φ.symm y, ?_, by simp⟩
      have : H.Adj (φ u) (φ (φ.symm y)) := by simpa using hy
      exact (φ.map_adj_iff).1 this
  rw [← this, Set.ncard_image_of_injective _ φ.injective]

theorem OMA.solution : OMA.R_oeis_a124002_R1.H1 := by
  intro n hn G₁ G₂ r h₁ h₂ ⟨σ, hσ⟩
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨φ'⟩ := hσ v
  have φ : G₁.induce (({v} : Set (Fin n))ᶜ : Set (Fin n)) ≃g
      G₂.induce (({σ v} : Set (Fin n))ᶜ : Set (Fin n)) := φ'
  have key : ∀ u : (({v} : Set (Fin n))ᶜ : Set (Fin n)), G₁.Adj u v ↔ G₂.Adj (φ u) (σ v) := by
    intro u
    have a := a124002_ncard_induce G₁ v u
    have b := a124002_ncard_induce G₂ (σ v) (φ u)
    have c := a124002_ncard_iso φ u
    rw [h₁] at a
    rw [h₂, c] at b
    by_cases hu : G₁.Adj u v <;> by_cases hv : G₂.Adj (φ u) (σ v) <;> simp_all
  let f : Fin n → Fin n := fun x => if h : x = v then σ v else (φ ⟨x, h⟩).1
  let g : Fin n → Fin n := fun y => if h : y = σ v then v else (φ.symm ⟨y, h⟩).1
  have fne : ∀ x (h : x ≠ v), f x = (φ ⟨x, h⟩).1 := fun x h => dif_neg h
  have gne : ∀ y (h : y ≠ σ v), g y = (φ.symm ⟨y, h⟩).1 := fun y h => dif_neg h
  have fv : f v = σ v := dif_pos rfl
  have gv : g (σ v) = v := dif_pos rfl
  have hl : Function.LeftInverse g f := by
    intro x
    by_cases hx : x = v
    · subst hx
      rw [fv, gv]
    · rw [fne x hx, gne _ (φ ⟨x, hx⟩).2]
      simp
  have hr : Function.RightInverse g f := by
    intro y
    by_cases hy : y = σ v
    · subst hy
      rw [gv, fv]
    · rw [gne y hy, fne _ (φ.symm ⟨y, hy⟩).2]
      simp
  refine ⟨⟨⟨f, g, hl, hr⟩, ?_⟩⟩
  intro a b
  show G₂.Adj (f a) (f b) ↔ G₁.Adj a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb
    simp
  · subst ha
    rw [fv, fne b hb, G₂.adj_comm, ← key ⟨b, hb⟩, G₁.adj_comm]
  · subst hb
    rw [fv, fne a ha, ← key ⟨a, ha⟩]
  · rw [fne a ha, fne b hb]
    have := φ.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
    simpa using this
