import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2
import Mathlib.Combinatorics.Pigeonhole

/-! A popular four-cycle defect yields a dense additive factorization after fixing a pivot. -/

open Finset
open scoped Classical

private theorem largeFiber {A B : Type*} [DecidableEq B] (s : Finset A) (t : Finset B) (f : A → B)
    (ht : t.Nonempty) (hf : ∀ a ∈ s, f a ∈ t) (r : ℝ)
    (h : (t.card : ℝ) * r ≤ s.card) :
    ∃ b ∈ t, r ≤ ((s.filter (fun a => f a = b)).card : ℝ) := by
  have hsum : t.card • r ≤ ∑ a ∈ s, (1 : ℝ) := by
    simpa [nsmul_eq_mul] using h
  simpa using
    (Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (w := fun _ => (1 : ℝ))
      hf ht hsum)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2.H2 := by
  intro κ η hκ hη
  refine ⟨κ * η, mul_pos hκ hη, ?_⟩
  intro X _ E w Q δ hQ hcollision
  let n : ℝ := Fintype.card X
  by_cases hn : n = 0
  · exact ⟨∅, empty_subset _, by simp [show (Fintype.card X : ℝ) = 0 from hn],
      fun _ => 0, fun _ => 0, by simp⟩
  have hnpos : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
  have hQpos : 0 < (Q.card : ℝ) := (mul_pos hκ (pow_pos hnpos 4)).trans_le hQ
  have hQne : Q.Nonempty := card_pos.mp (Nat.cast_pos.mp hQpos)
  let C := (Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)
  obtain ⟨q₀, _, hq₀⟩ := largeFiber C Q Prod.snd hQne
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).2) (η * Q.card)
    (by simpa [C, pow_two, mul_left_comm, mul_comm] using hcollision)
  let D := C.filter (fun r => r.2 = q₀)
  let F := D.image Prod.fst
  have hF : F.card = D.card := card_image_of_injOn (by
    intro p hp q hq heq
    exact Prod.ext heq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  have hFdense : (κ * η) * n ^ 4 ≤ (F.card : ℝ) := by
    calc
      _ = η * (κ * n ^ 4) := by ring
      _ ≤ η * Q.card := mul_le_mul_of_nonneg_left hQ hη.le
      _ ≤ (F.card : ℝ) := by rw [hF]; exact hq₀
  have hnX : Nonempty X := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hnpos)
  let : Nonempty X := hnX
  obtain ⟨p₀, _, hp₀⟩ := largeFiber F (univ : Finset (X × X)) Prod.snd
    univ_nonempty (fun _ _ => mem_univ _) ((κ * η) * n ^ 2) (by
      rw [card_univ, Fintype.card_prod, Nat.cast_mul]
      calc
        _ = (κ * η) * n ^ 4 := by dsimp only [n]; ring
        _ ≤ _ := hFdense)
  let U := F.filter (fun q => q.2 = p₀)
  let E' := U.image Prod.fst
  have hE' : E'.card = U.card := card_image_of_injOn (by
    intro p hp q hq heq
    exact Prod.ext heq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  have info : ∀ e ∈ E', e ∈ E ∧ δ (e, p₀) = δ q₀ := by
    intro e he
    obtain ⟨q, hq, hqe⟩ := mem_image.mp he
    obtain ⟨r, hr, hrq⟩ := mem_image.mp (mem_filter.mp hq).1
    obtain ⟨hrC, hrq₀⟩ := mem_filter.mp hr
    have hqeq : (e, p₀) = q := Prod.ext hqe.symm (mem_filter.mp hq).2.symm
    have hcoll : δ (e, p₀) = δ q₀ := by
      rw [hqeq, ← hrq, ← hrq₀]
      exact (mem_filter.mp hrC).2
    have hqQ : q ∈ Q := hrq ▸ (mem_product.mp (mem_filter.mp hrC).1).1
    exact ⟨hqe ▸ (mem_product.mp (mem_filter.mp hqQ).1).1, hcoll⟩
  refine ⟨E', fun e he => (info e he).1, by rw [hE']; exact hp₀,
    fun x => w (x, p₀.2), fun y => w p₀ - w (p₀.1, y) - δ q₀, ?_⟩
  intro e he
  have h := (info e he).2
  change w e - w (e.1, p₀.2) + w p₀ - w (p₀.1, e.2) = δ q₀ at h
  linarith only [h]
