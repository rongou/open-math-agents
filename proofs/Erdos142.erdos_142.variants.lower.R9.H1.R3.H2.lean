import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3
open Finset

namespace OMA.S142dbl

open Erdos142

/-- A progression-free subset of `{1, …, N}` has at most `r k N` elements. -/
lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  have hb : BddAbove {card S | (S) (_ : S ⊆ Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
    refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    exact (card_le_card hU).trans_eq (by simp)
  exact le_csSup hb ⟨S, hS, hf, rfl⟩

/-- A uniform bound on all progression-free subsets of `{1, …, N}` bounds `r k N`. -/
lemma r_le {k N c : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ c) :
    r k N ≤ c := by
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  exact h S hS hf

/-- Translating a set into a progression-free set shows it is progression-free. -/
lemma apFree_shift {A B : Set ℕ} {l : ℕ∞} (M : ℕ) (hA : A.IsAPOfLengthFree l)
    (hB : ∀ x ∈ B, x + M ∈ A) : B.IsAPOfLengthFree l := by
  rintro t ht ⟨a, d, hcard, heq⟩
  apply hA ((fun x => x + M) '' t)
  · rintro _ ⟨x, hx, rfl⟩
    exact hB x (ht hx)
  · refine ⟨a + M, d, ?_, ?_⟩
    · rw [← hcard]
      exact ENat.card_image_of_injective _ _ (add_left_injective M)
    · rw [heq]
      ext y
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, add_right_comm _ _ _⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, add_right_comm _ _ _⟩

end OMA.S142dbl

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3.H2 := by
  intro k _ M
  apply OMA.S142dbl.r_le
  intro S hS hf
  have h1 : (S.filter (· ≤ M)).card ≤ Erdos142.r k M := by
    apply OMA.S142dbl.card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hS hxS)).1, hxM⟩
    · intro T hT hAP
      refine hf T (hT.trans ?_) hAP
      intro x hx
      exact (mem_filter.mp (mem_coe.mp hx)).1
  have h2 : (S.filter (fun x => ¬ x ≤ M)).card ≤ Erdos142.r k M := by
    have hc : ((S.filter (fun x => ¬ x ≤ M)).image (fun x => x - M)).card
        = (S.filter (fun x => ¬ x ≤ M)).card := by
      apply card_image_of_injOn
      intro x hx y hy he
      have hx' := (mem_filter.mp (mem_coe.mp hx)).2
      have hy' := (mem_filter.mp (mem_coe.mp hy)).2
      change x - M = y - M at he
      omega
    rw [← hc]
    apply OMA.S142dbl.card_le_r
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
      have hx2 := (mem_Icc.mp (hS hxS)).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · apply OMA.S142dbl.apFree_shift M hf
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hy)
      obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
      have he : x - M + M = x := by omega
      rw [he]
      exact hxS
  have hsum := card_filter_add_card_filter_not (s := S) (· ≤ M)
  omega
