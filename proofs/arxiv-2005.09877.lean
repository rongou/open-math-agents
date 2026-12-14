import OMAStatements.S_arxiv_2005_09877
import Mathlib

open OMA.S_arxiv_2005_09877

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877.main := by
  intro a b c d u v w h₁ h₂ h₃ h₄ h₅ h₆ h₇ ht
  let lo := max (c-b) (max d (max (u-a) (max (c-w) (max (v-b) (c+d-v)))))
  let hi := min c (min (u-b) (c+d-w))
  change (hiveInterior a b c d u v).ncard = (Finset.Icc lo hi).card
  have he : hiveInterior a b c d u v = ↑(Finset.Icc (lo+(a+b)) (hi+(a+b))) := by
    ext x
    simp only [hiveInterior, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_Icc, lo, hi]
    omega
  rw [he, Set.ncard_coe_finset, Int.card_Icc, Int.card_Icc]
  congr 1
  ring
