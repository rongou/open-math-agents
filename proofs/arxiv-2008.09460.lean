import OMAStatements.S_arxiv_2008_09460
import Mathlib
open Finset

-- Lemma 4.1 of arXiv:2008.09460, items (1) (a) iff (c), (2) and (4)(a). The injection is built by
-- greedy matching: match a highest particle of the smaller configuration with a highest particle
-- of the larger one and recurse. The append items follow from a count over the last coordinate.

namespace OMA.Proof_arxiv_2008_09460

open OMA.S_arxiv_2008_09460

theorem greedy {α β γ : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β] [LinearOrder γ]
    (f : α → γ) (g : β → γ) :
    ∀ (n : ℕ) (s : Finset α) (t : Finset β), s.card = n → s.card ≤ t.card →
      (∀ x, (s.filter (fun i => x < f i)).card ≤ (t.filter (fun j => x < g j)).card) →
      ∃ κ : α → β, Set.InjOn κ s ∧ (∀ i ∈ s, κ i ∈ t) ∧ ∀ i ∈ s, f i ≤ g (κ i) := by
  intro n
  induction n with
  | zero =>
    intro s t hs _ _
    have : s = ∅ := card_eq_zero.mp hs
    subst this
    exact ⟨fun _ => Classical.arbitrary β, by simp, by simp, by simp⟩
  | succ n ih =>
    intro s t hs hst h
    have hsne : s.Nonempty := by rw [← card_pos]; omega
    have htne : t.Nonempty := by rw [← card_pos]; omega
    obtain ⟨a, ha, hamax⟩ := exists_max_image s f hsne
    obtain ⟨b, hb, hbmax⟩ := exists_max_image t g htne
    have hab : f a ≤ g b := by
      by_contra hc
      rw [not_le] at hc
      have h1 := h (g b)
      have h2 : (t.filter (fun j => g b < g j)) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro j hj
        exact not_lt.mpr (hbmax j hj)
      have h3 : 0 < (s.filter (fun i => g b < f i)).card :=
        card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hc⟩⟩
      rw [h2, card_empty] at h1
      omega
    obtain ⟨κ, hinj, hmaps, hle⟩ := ih (s.erase a) (t.erase b)
      (by rw [card_erase_of_mem ha]; omega)
      (by rw [card_erase_of_mem ha, card_erase_of_mem hb]; omega)
      (by
        intro x
        by_cases hx : x < f a
        · have hxb : x < g b := lt_of_lt_of_le hx hab
          have e1 : (s.erase a).filter (fun i => x < f i) =
              (s.filter (fun i => x < f i)).erase a := by
            ext i
            simp only [mem_filter, mem_erase]
            tauto
          have e2 : (t.erase b).filter (fun j => x < g j) =
              (t.filter (fun j => x < g j)).erase b := by
            ext i
            simp only [mem_filter, mem_erase]
            tauto
          rw [e1, e2, card_erase_of_mem (mem_filter.mpr ⟨ha, hx⟩),
            card_erase_of_mem (mem_filter.mpr ⟨hb, hxb⟩)]
          have := h x
          omega
        · have e : (s.erase a).filter (fun i => x < f i) = ∅ := by
            apply filter_eq_empty_iff.mpr
            intro i hi hxi
            exact hx (lt_of_lt_of_le hxi (hamax i (mem_of_mem_erase hi)))
          rw [e]
          simp)
    have hne : ∀ j ∈ s, j ≠ a → κ j ≠ b := fun j hj hja =>
      (mem_erase.mp (hmaps j (mem_erase.mpr ⟨hja, hj⟩))).1
    refine ⟨Function.update κ a b, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      have hi' : i ∈ s := hi
      have hj' : j ∈ s := hj
      by_cases hia : i = a <;> by_cases hja : j = a
      · rw [hia, hja]
      · exfalso
        rw [hia, Function.update_self, Function.update_of_ne hja] at hij
        exact hne j hj' hja hij.symm
      · exfalso
        rw [hja, Function.update_self, Function.update_of_ne hia] at hij
        exact hne i hi' hia hij
      · rw [Function.update_of_ne hia, Function.update_of_ne hja] at hij
        exact hinj (mem_coe.mpr (mem_erase.mpr ⟨hia, hi'⟩))
          (mem_coe.mpr (mem_erase.mpr ⟨hja, hj'⟩)) hij
    · intro i hi
      by_cases hia : i = a
      · rw [hia, Function.update_self]
        exact hb
      · rw [Function.update_of_ne hia]
        exact mem_of_mem_erase (hmaps i (mem_erase.mpr ⟨hia, hi⟩))
    · intro i hi
      by_cases hia : i = a
      · rw [hia, Function.update_self]
        exact hab
      · rw [Function.update_of_ne hia]
        exact hle i (mem_erase.mpr ⟨hia, hi⟩)

theorem count_append {N : ℕ} (ζ : Fin N → WithBot ℝ) (x y : WithBot ℝ) :
    (univ.filter (fun i : Fin (N + 1) => y < append x ζ i)).card =
      (univ.filter (fun i : Fin N => y < ζ i)).card + (if y < x then 1 else 0) := by
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp [append]

end OMA.Proof_arxiv_2008_09460

open OMA.S_arxiv_2008_09460 OMA.Proof_arxiv_2008_09460 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2008_09460.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N N' ζ ζ'
    constructor
    · rintro ⟨hN, h⟩
      refine ⟨hN, ?_⟩
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      · have : Nonempty (Fin N') := ⟨⟨0, by omega⟩⟩
        obtain ⟨κ, hinj, -, hle⟩ := greedy ζ ζ' N univ univ (by simp)
          (by simpa using hN) h
        exact ⟨κ, fun i j hij => hinj (by simp) (by simp) hij, fun i => hle i (by simp)⟩
    · rintro ⟨hN, κ, hinj, hle⟩
      refine ⟨hN, fun x => ?_⟩
      apply card_le_card_of_injOn κ
      · intro i hi
        have hi' := (mem_filter.mp (mem_coe.mp hi)).2
        exact mem_coe.mpr
          (mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le hi' (hle i)⟩)
      · exact fun i _ j _ hij => hinj hij
  · intro N ζ x y
    rw [count_append]
    omega
  · intro N N' ζ ζ' x x' h hxx y
    rw [count_append, count_append]
    have := h y
    by_cases hy : y < x
    · have hy' : y < x' := lt_of_lt_of_le hy hxx
      simp only [hy, hy', if_true]
      omega
    · simp only [hy, if_false]
      omega

