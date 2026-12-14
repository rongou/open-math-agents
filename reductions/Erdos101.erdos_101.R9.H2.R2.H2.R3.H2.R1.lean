import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1

open scoped Classical Finset

def H1 : Prop :=
  let I := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  ∀ V W S : Finset (Fin 3 → ℝ), 
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (I w)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0 ∧ (V.filter (I w)).card = 4) →
    (∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
    S ⊆ V →
    ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
    (∀ s ∈ S, s ≠ a ∧ s ≠ b ∧
      ∃ w ∈ W, ∃ z ∈ W, w ≠ z ∧ I w s ∧ I w a ∧ I z s ∧ I z b) →
    ∃ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
    let f := fun v : Fin 3 → ℝ => ((e v 0 / e v 2), (e v 1 / e v 2))
    let P := (V.filter (fun v => e v 2 ≠ 0)).image f
    e b 0 = 0 ∧ e b 2 = 0 ∧ P.card ≤ V.card ∧ V.card ≤ P.card + 4 ∧
    S.image f ⊆ P ∧ (S.image f).card = S.card ∧
    (∀ x : ℝ, (P.filter (fun p => p.1 = x)).card ≤ 3) ∧
    (∀ y : ℝ, (P.filter (fun p => p.2 = y)).card ≤ 3) ∧
    (∀ l, (P.filter (J l)).card ≤ 4) ∧
    ∀ s ∈ S, e s 2 ≠ 0 ∧ (P.filter (fun q => q.1 = (f s).1)).card = 3 ∧
      (P.filter (fun q => q.2 = (f s).2)).card = 3

-- Each lost rich line through a finite point uses a different point at infinity.
def H2 : Prop :=
  let I := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  ∀ V W : Finset (Fin 3 → ℝ),
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (I w)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0 ∧ (V.filter (I w)).card = 4) →
    (∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
    ∀ e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
    (∃ b ∈ V, e b 0 = 0 ∧ e b 2 = 0) →
    let f := fun v : Fin 3 → ℝ => ((e v 0 / e v 2), (e v 1 / e v 2))
    let P := (V.filter (fun v => e v 2 ≠ 0)).image f
    ∃ L : Finset (ℝ × ℝ), (∀ l ∈ L, (P.filter (J l)).card = 4) ∧
      ∀ s ∈ V, e s 2 ≠ 0 →
        (W.filter (fun w => I w s)).card ≤ (L.filter (fun l => J l (f s))).card + 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3.H2 := by
  classical
  intro chart degree V W S D hv hi hc hw hj hs hd a ha b hb hab hmark
  obtain ⟨e, eb, eb', hsize, hloss, hsub, hcard, hx, hy, hcap, hcell⟩ :=
    chart V W S hv hi hc hw hj hs a ha b hb hab hmark
  obtain ⟨L, hL, hdeg⟩ := degree V W hv hi hc hw hj e ⟨b, hb, eb, eb'⟩
  refine ⟨_, L, _, hsize, hloss, hsub, hcard, hx, hy, hcap, hL, ?_⟩
  intro p hp
  obtain ⟨s, hs', rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hf, hrow, hcol⟩ := hcell s hs'
  exact ⟨hrow, hcol, (hd s hs').trans (hdeg s (hs hs') hf)⟩

end OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H2_R1
