import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2
open Finset

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R2.H1
-- Credit: @weed1231
-- Reuses our colour-class sum proof from the four-term companion, PR 60161.

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2.H1 := by
  classical
  intro m q hm g hg D hD
  have hnat := card_eq_sum_card_fiberwise
    (s := (univ : Finset (ZMod m))) (t := range q) (f := g)
    (fun u _ => mem_range.mpr (hg u))
  rw [card_univ, ZMod.card] at hnat
  have hsum : (m : ℝ) = ∑ t ∈ range q,
      (((univ.filter (fun u : ZMod m => g u = t)).card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc
    (m : ℝ) = ∑ t ∈ range q,
        (((univ.filter (fun u : ZMod m => g u = t)).card : ℕ) : ℝ) := hsum
    _ ≤ ∑ _t ∈ range q, D :=
      sum_le_sum (fun t ht => hD t (mem_range.mp ht))
    _ = (q : ℝ) * D := by simp
