import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R1

open scoped Classical

/-- Take a tripartite graph on copies of the marked, marked and unrestricted
points. Each secant gives an edge-disjoint triangle. Triangle removal gives
cubically many triangles, of which at most a quadratic number use a single
secant. Two sides on one secant force the third onto that same secant. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ P L W : Finset (ℝ × ℝ), N ≤ P.card →
    let side := fun (l x y : ℝ × ℝ) =>
      x.2 = l.1 * x.1 + l.2 ∧ y.2 = l.1 * y.1 + l.2
    let triangles := (P ×ˢ (P ×ˢ P)).filter (fun t =>
      let x := t.1
      let y := t.2.1
      let z := t.2.2
      x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L,
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ side a x y ∧ side b y z ∧ side c z x)
    (∀ l ∈ L,
      let F := P.filter (fun v => v.2 = l.1 * v.1 + l.2)
      F.card = 4 ∧ 2 ≤ (F.filter (fun v => v ∈ W)).card) →
    δ * (P.card : ℝ) ^ 2 ≤ L.card → η * (P.card : ℝ) ^ 3 ≤ triangles.card

/-- The geometric core counts noncollinear triangles with two saturated
vertices and three distinct qualifying supporting lines. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ P L : Finset (ℝ × ℝ), N ≤ P.card →
    let W := P.filter (fun v =>
      (P.filter (fun w => w.1 = v.1)).card = 3 ∧
      (P.filter (fun w => w.2 = v.2)).card = 3)
    let side := fun (l x y : ℝ × ℝ) =>
      x.2 = l.1 * x.1 + l.2 ∧ y.2 = l.1 * y.1 + l.2
    let triangles := (P ×ˢ (P ×ˢ P)).filter (fun t =>
      let x := t.1
      let y := t.2.1
      let z := t.2.2
      x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L,
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ side a x y ∧ side b y z ∧ side c z x)
    (∀ a : ℝ, (P.filter (fun v => v.1 = a)).card ≤ 3 ∧
      (P.filter (fun v => v.2 = a)).card ≤ 3) →
    (∀ a b : ℝ, (P.filter (fun v => v.2 = a * v.1 + b)).card ≤ 4) →
    (∀ l ∈ L,
      let F := P.filter (fun v => v.2 = l.1 * v.1 + l.2)
      F.card = 4 ∧ 2 ≤ (F.filter (fun v => v ∈ W)).card) →
    (triangles.card : ℝ) < η * (P.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H3 := by
  intro lower upper δ hδ
  obtain ⟨η, hη, N, hn⟩ := lower δ hδ
  obtain ⟨M, hm⟩ := upper η hη
  refine ⟨max N M, ?_⟩
  intro P L hsize haxes hcap hlines
  let W := P.filter (fun v =>
    (P.filter (fun w => w.1 = v.1)).card = 3 ∧
    (P.filter (fun w => w.2 = v.2)).card = 3)
  have marked : ∀ l ∈ L,
      let F := P.filter (fun v => v.2 = l.1 * v.1 + l.2)
      F.card = 4 ∧ 2 ≤ (F.filter (fun v => v ∈ W)).card := by
    intro l hl
    obtain ⟨hfour, htwo⟩ := hlines l hl
    refine ⟨hfour, htwo.trans (Finset.card_le_card ?_)⟩
    intro x hx
    obtain ⟨hxF, hxW⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxF, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxF).1, hxW⟩⟩
  apply lt_of_not_ge
  intro hdense
  exact (hm P L ((le_max_right N M).trans hsize) haxes hcap marked).not_ge
    (hn P L W ((le_max_left N M).trans hsize) marked hdense)

end OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R1
