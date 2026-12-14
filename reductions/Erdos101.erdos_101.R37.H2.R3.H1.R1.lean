import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3

/-! Duality and ordered extraction for four-point lines. -/

namespace OMA.R_Erdos101_erdos_101_R37_H2_R3_H1_R1

open EuclideanGeometry
open scoped Classical

/- A generic shear of the primal plane makes first coordinates distinct.
Dualize each resulting nonvertical four-point line to its crossing. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∃ A W : Finset (ℝ × ℝ), A.card = S.card ∧ Set.InjOn Prod.fst (↑A : Set (ℝ × ℝ)) ∧
      (∀ x y : ℝ, (A.filter (fun p => p.1 * x + p.2 = y)).card ≤ 4) ∧
      (∀ v ∈ W, (A.filter (fun p => p.1 * v.1 + p.2 = v.2)).card = 4) ∧
      W.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard

/- In an ordered linear four-uniform hypergraph, split the vertices into
balanced consecutive intervals. Edges repeating an interval use distinct
within-interval pairs. Pigeonhole the remaining edges by interval tuple. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (A W : Finset (ℝ × ℝ)) (E : (ℝ × ℝ) → Finset (ℝ × ℝ)),
      N ≤ A.card → Set.InjOn Prod.fst (↑A : Set (ℝ × ℝ)) →
      (∀ v ∈ W, E v ⊆ A ∧ (E v).card = 4) →
      (∀ v ∈ W, ∀ w ∈ W, ∀ p ∈ E v, ∀ q ∈ E v,
        p ∈ E w → q ∈ E w → p ≠ q → v = w) →
      ρ * (A.card : ℝ) ^ 2 ≤ W.card →
      ∃ F : Fin 4 → Finset (ℝ × ℝ), ∃ V : Finset (ℝ × ℝ),
        (∀ i, F i ⊆ A) ∧ (∀ i j, i < j → ∀ p ∈ F i, ∀ q ∈ F j, p.1 < q.1) ∧
        (∀ v ∈ V, ∀ i, ∃ p ∈ F i, p ∈ E v) ∧ c * (A.card : ℝ) ^ 2 ≤ V.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37_H2_R3.H1 := by
  classical
  intro dual extract ρ hρ
  obtain ⟨c, hc, N, cut⟩ := extract ρ hρ
  refine ⟨c, hc, N, ?_⟩
  intro S hn cap dense
  obtain ⟨A, W, size, inj, mult, four, count⟩ := dual S cap
  let E := fun v : ℝ × ℝ => A.filter (fun p => p.1 * v.1 + p.2 = v.2)
  have linear : ∀ v ∈ W, ∀ w ∈ W, ∀ p ∈ E v, ∀ q ∈ E v,
      p ∈ E w → q ∈ E w → p ≠ q → v = w := by
    intro v _ w _ p hp q hq hp' hq' ne
    obtain ⟨pa, pv⟩ := Finset.mem_filter.mp hp
    obtain ⟨qa, qv⟩ := Finset.mem_filter.mp hq
    have pw := (Finset.mem_filter.mp hp').2
    have qw := (Finset.mem_filter.mp hq').2
    have ds : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr (fun eq => ne (inj pa qa eq))
    have prod : (p.1 - q.1) * (v.1 - w.1) = 0 := by
      linear_combination pv - qv - pw + qw
    have x := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left ds)
    exact Prod.ext x (by rw [x] at pv; exact pv.symm.trans pw)
  obtain ⟨F, V, sub, ord, hit, lower⟩ := cut A W E (size ▸ hn) inj
    (fun v hv => ⟨Finset.filter_subset _ _, four v hv⟩) linear (by simpa [size, count] using dense)
  have unionSub : Finset.univ.biUnion F ⊆ A := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact sub i hi
  refine ⟨F, V, fun i => size ▸ Finset.card_le_card (sub i), inj.mono unionSub,
    ord, ?_, ?_, by simpa [size] using lower⟩
  · intro x y
    exact (Finset.card_le_card (Finset.filter_subset_filter _ unionSub)).trans (mult x y)
  · intro v hv i
    obtain ⟨p, hp, he⟩ := hit v hv i
    exact ⟨p, hp, (Finset.mem_filter.mp he).2⟩

end OMA.R_Erdos101_erdos_101_R37_H2_R3_H1_R1
