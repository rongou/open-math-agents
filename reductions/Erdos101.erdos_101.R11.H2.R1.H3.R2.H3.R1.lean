import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2

namespace OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1

open scoped Classical

/- Select one marked vertex and two companions on each occupied four-point
line. A line is charged by at most four marked vertices, and two distinct
lines cannot contribute a common pair. -/
def H1 : Prop :=
  ∀ (P T : Finset (ℝ × ℝ)) (d : ℝ), T ⊆ P →
    (∀ v ∈ T, ∃ M : Finset ℝ, d ≤ M.card ∧ ∀ m ∈ M,
      (P.filter (fun w => w.2 - v.2 = m * (w.1 - v.1))).card = 4) →
    let E := fun a b : ℝ × ℝ => a ≠ b ∧ ∃ m : ℝ,
      b.2 - a.2 = m * (b.1 - a.1) ∧
      (P.filter (fun w => w.2 - a.2 = m * (w.1 - a.1))).card = 4
    ∃ A : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), (T.card : ℝ) * d ≤ 4 * A.card ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v →
        ¬ ((u.1 = v.1 ∧ u.2.1 = v.2.1) ∨ (u.1 = v.1 ∧ u.2.2 = v.2.2) ∨
          (u.2.1 = v.2.1 ∧ u.2.2 = v.2.2))) ∧
      ∀ u ∈ A, u.1 ∈ T ∧ u.2.1 ∈ P ∧ u.2.2 ∈ P ∧
        E u.1 u.2.1 ∧ E u.1 u.2.2 ∧ E u.2.1 u.2.2

/- Tripartite triangle removal: quadratically many edge-disjoint triangles
force cubically many triangles using edges from the packing. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ (P : Finset (ℝ × ℝ)) (A : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      N ≤ P.card → c * (P.card : ℝ)^2 ≤ A.card →
      (∀ u ∈ A, u.1 ∈ P ∧ u.2.1 ∈ P ∧ u.2.2 ∈ P) →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v →
        ¬ ((u.1 = v.1 ∧ u.2.1 = v.2.1) ∨ (u.1 = v.1 ∧ u.2.2 = v.2.2) ∨
          (u.2.1 = v.2.1 ∧ u.2.2 = v.2.2))) →
      ∃ B : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), κ * (P.card : ℝ)^3 ≤ B.card ∧
        ∀ t ∈ B, ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A,
          t.1 = u.1 ∧ t.2.1 = u.2.1 ∧ t.1 = v.1 ∧ t.2.2 = v.2.2 ∧
          t.2.1 = w.2.1 ∧ t.2.2 = w.2.2

/- Geometric core: count ordered triangles with all three sides supported
by four-point lines and the first vertex on a full row and column.
Collinear triples are allowed in the count. -/
def H3 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ N : ℕ, ∀ (P T : Finset (ℝ × ℝ)),
    N ≤ P.card → T ⊆ P →
      (∀ x : ℝ, (P.filter (fun v => v.1 = x)).card ≤ 3) →
      (∀ y : ℝ, (P.filter (fun v => v.2 = y)).card ≤ 3) →
      (∀ m b : ℝ, (P.filter (fun v => v.2 = m * v.1 + b)).card ≤ 4) →
      (∀ v ∈ T, (P.filter (fun w => w.1 = v.1)).card = 3 ∧
        (P.filter (fun w => w.2 = v.2)).card = 3) →
      let E := fun a b : ℝ × ℝ => a ≠ b ∧ ∃ m : ℝ,
      b.2 - a.2 = m * (b.1 - a.1) ∧
      (P.filter (fun w => w.2 - a.2 = m * (w.1 - a.1))).card = 4
      ∀ B : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ u ∈ B, u.1 ∈ T ∧ u.2.1 ∈ P ∧ u.2.2 ∈ P ∧
          E u.1 u.2.1 ∧ E u.1 u.2.2 ∧ E u.2.1 u.2.2) →
        (B.card : ℝ) < κ * (P.card : ℝ)^3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2.H3 := by
  intro pack remove count δ ε hδ hε
  obtain ⟨κ, hκ, L, hL⟩ := remove (δ * ε / 4) (by positivity)
  obtain ⟨K, hK⟩ := count κ hκ
  refine ⟨max K L, ?_⟩
  intro P T hn hTP hd hx hy hl hfull
  classical
  by_contra hf
  push_neg at hf
  obtain ⟨A, ha, hdis, hmem⟩ := pack P T (ε * P.card) hTP (by
    intro v hv
    obtain ⟨M, hm, hs⟩ := hf v hv
    exact ⟨M, hs, hm⟩)
  have hmul := mul_le_mul_of_nonneg_right hd (show 0 ≤ ε * (P.card : ℝ) by positivity)
  obtain ⟨B, hb, hjoin⟩ := hL P A (by omega) (by nlinarith) (by
    intro u hu
    obtain ⟨ha, hb, hc, _⟩ := hmem u hu
    exact ⟨hTP ha, hb, hc⟩) hdis
  apply (not_lt_of_ge hb)
  apply hK P T (by omega) hTP hx hy hl hfull B
  intro t ht
  obtain ⟨u, hu, v, hv, w, hw, e1, e2, e3, e4, e5, e6⟩ := hjoin t ht
  obtain ⟨a, b, _, ab, _, _⟩ := hmem u hu
  obtain ⟨_, _, c, _, ac, _⟩ := hmem v hv
  obtain ⟨_, _, _, _, _, bc⟩ := hmem w hw
  exact ⟨e1 ▸ a, e2 ▸ b, e4 ▸ c, e1 ▸ e2 ▸ ab, e3 ▸ e4 ▸ ac, e5 ▸ e6 ▸ bc⟩

end OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2_H3_R1
