import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R3_H1_R1
import Mathlib

open Finset
open scoped Classical

/- Saturated fibers provide the exceptional gains. Any remaining point
outside the maximal capped family would fit in its own unsaturated fiber. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3_H1_R1.H2 := by
  intro V _ P g m C hm cap
  let good (F : Finset V) := (∀ t ∈ F, P t) ∧ ∀ a, (F.filter fun t => g t = a).card ≤ m
  let candidates := (univ : Finset (Finset V)).filter good
  have nonempty : candidates.Nonempty := ⟨∅,by simp [candidates,good]⟩
  obtain ⟨F,hF,maximal⟩ := exists_max_image candidates card nonempty
  obtain ⟨hp,counts⟩ := (mem_filter.mp hF).2
  have budget := cap F hp counts
  let K := (F.image g).filter fun a => (F.filter fun t => g t = a).card = m
  have few : K.card ≤ C := by
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      K.card*m = ∑ a ∈ K, (F.filter fun t => g t = a).card :=
        (sum_const_nat (fun a ha => (mem_filter.mp ha).2)).symm
      _ = (F.filter fun t => g t ∈ K).card := sum_card_fiberwise_eq_card_filter F K g
      _ ≤ F.card := card_filter_le ..
      _ ≤ C*m := budget
  refine ⟨K,few,F,budget,?_⟩
  intro t pt outside
  by_contra miss
  have room : (F.filter fun u => g u = g t).card < m := by
    by_contra! full
    have eq := le_antisymm (counts (g t)) full
    obtain ⟨u,hu⟩ := card_pos.mp (hm.trans_le full)
    obtain ⟨uf,eg⟩ := mem_filter.mp hu
    exact outside (mem_filter.mpr ⟨mem_image.mpr ⟨u,uf,eg⟩,eq⟩)
  have add : insert t F ∈ candidates := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|h
      · exact pt
      · exact hp u h
    · intro a
      rw [filter_insert]
      split
      · next e =>
        subst a
        exact (card_insert_le ..).trans room
      · exact counts a
  have no := maximal _ add
  rw [card_insert_of_notMem miss] at no
  omega
