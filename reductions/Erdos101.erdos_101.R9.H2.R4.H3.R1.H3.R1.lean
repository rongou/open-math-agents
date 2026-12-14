import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R1

namespace OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1_H3_R1

open scoped Classical

/-- Deleting a vertex of small positive degree and all its incident edges
charges each edge once and each vertex at most once. -/
def H1 : Prop :=
  ∀ (P L : Finset (ℝ × ℝ)) (I : (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    [DecidableRel I] (d : ℝ), 0 ≤ d →
    (∀ S ⊆ L, S.Nonempty → ∃ p ∈ P,
      (S.filter (I p)).Nonempty ∧ ((S.filter (I p)).card : ℝ) ≤ d) →
    (L.card : ℝ) ≤ P.card * d

/-- In a nonempty family of transversals there is an incident point of
small positive degree. This restricts the geometric obstruction to
families with uniformly large degrees on their support. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (A : Fin 4 → Finset (ℝ × ℝ)) (S : Finset (ℝ × ℝ)),
      (Finset.univ.biUnion A).card ≤ n →
      Set.InjOn Prod.fst (Finset.univ.biUnion A : Set (ℝ × ℝ)) →
      (∀ i j, i < j → ∀ p ∈ A i, ∀ q ∈ A j, p.1 < q.1) →
      (∀ m b : ℝ,
        ((Finset.univ.biUnion A).filter (fun p => p.2 = m * p.1 + b)).card ≤ 4) →
      S.Nonempty → (∀ l ∈ S, ∀ i, ∃ p ∈ A i, p.2 = l.1 * p.1 + l.2) →
      ∃ p ∈ Finset.univ.biUnion A,
        (S.filter (fun l => p.2 = l.1 * p.1 + l.2)).Nonempty ∧
        ((S.filter (fun l => p.2 = l.1 * p.1 + l.2)).card : ℝ) ≤ δ * n

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1.H3 := by
  classical
  intro count peel δ hd
  obtain ⟨N, hN⟩ := peel δ hd
  refine ⟨N, ?_⟩
  intro n hn A hc hx ho hcap
  dsimp only
  let sec := fun (p q : ℝ × ℝ) =>
    let m := (q.2 - p.2) / (q.1 - p.1)
    (m, p.2 - m * p.1)
  let L := Finset.image₂ sec (A 0) (A 1) ∩ Finset.image₂ sec (A 2) (A 3)
  have hits (i j : Fin 4) (hij : i < j) (l : ℝ × ℝ)
      (h : l ∈ Finset.image₂ sec (A i) (A j)) :
      (∃ p ∈ A i, p.2 = l.1 * p.1 + l.2) ∧
      (∃ q ∈ A j, q.2 = l.1 * q.1 + l.2) := by
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_image₂.mp h
    have hne := sub_ne_zero.mpr (ho i j hij p hp q hq).ne'
    constructor
    · exact ⟨p, hp, by dsimp [sec]; ring⟩
    · refine ⟨q, hq, ?_⟩
      dsimp [sec]
      field_simp
      <;> ring
  have hd' : 0 ≤ δ * (n : ℝ) := by positivity
  have bound := count (Finset.univ.biUnion A) L
    (fun p l => p.2 = l.1 * p.1 + l.2) (δ * n) hd' (by
      intro S hS hne
      apply hN n hn A S hc hx ho hcap hne
      intro l hl i
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp (hS hl)
      have h01 := hits 0 1 (by decide) l ha
      have h23 := hits 2 3 (by decide) l hb
      fin_cases i
      · exact h01.1
      · exact h01.2
      · exact h23.1
      · exact h23.2)
  calc
    _ ≤ _ := bound
    _ ≤ (n : ℝ) * (δ * n) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hd'
    _ = _ := by ring

end OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1_H3_R1
