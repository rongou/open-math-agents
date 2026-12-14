import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R1

open Finset

namespace OMATplA6de


section SqSieve
open scoped Classical


theorem f21 : ∀ p d : ℕ, 2 ≤ p → ((Finset.range (p ^ d)).filter
    (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)).card ≤ ((p + 1) / 2) ^ d := by
  intro p d hp
  induction d with
  | zero => simp
  | succ d ih =>
    have hp0 : 0 < p := by omega
    set A := (range p).filter (fun a => 2 * a < p) with hA
    set Sd := (range (p ^ d)).filter (fun c => ∀ r ∈ range d, 2 * ((c / p ^ r) % p) < p) with hSd
    have hsub : (range (p ^ (d + 1))).filter (fun c => ∀ r ∈ range (d + 1), 2 * ((c / p ^ r) % p) < p)
        ⊆ (A ×ˢ Sd).image (fun x => x.1 + p * x.2) := by
      intro c hc
      simp only [mem_filter, mem_range] at hc
      obtain ⟨hcl, hcr⟩ := hc
      rw [mem_image]
      refine ⟨(c % p, c / p), ?_, ?_⟩
      · simp only [mem_product, hA, hSd, mem_filter, mem_range]
        refine ⟨⟨Nat.mod_lt _ hp0, ?_⟩, ?_, ?_⟩
        · have := hcr 0 (by omega)
          simpa using this
        · rw [Nat.div_lt_iff_lt_mul hp0]
          rw [pow_succ] at hcl
          exact hcl
        · intro r hr
          have := hcr (r + 1) (by omega)
          rwa [Nat.div_div_eq_div_mul, ← pow_succ']
      · simp only
        exact Nat.mod_add_div c p
    have hAc : A.card ≤ (p + 1) / 2 := by
      calc A.card ≤ (range ((p + 1) / 2)).card := by
            apply card_le_card
            intro a ha
            simp only [hA, mem_filter, mem_range] at ha ⊢
            omega
        _ = (p + 1) / 2 := card_range _
    calc _ ≤ ((A ×ˢ Sd).image (fun x => x.1 + p * x.2)).card := by convert card_le_card hsub
      _ ≤ (A ×ˢ Sd).card := card_image_le
      _ = A.card * Sd.card := card_product _ _
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ d := Nat.mul_le_mul hAc ih
      _ = ((p + 1) / 2) ^ (d + 1) := by ring

end SqSieve


section Popcount


end Popcount

section KummerDigit


end KummerDigit


end OMATplA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R1.H1 := OMATplA6de.f21
