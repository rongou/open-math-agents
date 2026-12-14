import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1
import Mathlib
open Polynomial
theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R1.H2 := by
  intro K _ _ Q hm hs hn hr
  classical
  have hz : ∀ r ∈ Q.roots, r = 0 := fun r h => by_contra fun c => by
    have e := hs.nextCoeff_eq_neg_sum_roots_of_monic hm
    rw [hn, Q.roots.sum_eq_nsmul_single r fun x a b => by_contra (a <| hr x b r h · c), nsmul_eq_mul] at e
    simp [c] at e
    exact (mem_roots'.1 h).1 (e (mem_roots'.1 h).2)
  rw [hs.eq_prod_roots_of_monic hm, Multiset.eq_replicate_card.2 hz]
  simp
