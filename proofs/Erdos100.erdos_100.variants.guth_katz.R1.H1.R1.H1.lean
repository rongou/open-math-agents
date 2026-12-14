import OMAReductions.R_Erdos100_erdos_100_variants_guth_katz_R1_H1_R1

/-!
Shorter proof of `OMA.R_Erdos100_erdos_100_variants_guth_katz_R1_H1_R1.H1` (the first solve keeps its credit).

`d = c - (b - a)` on every counted pair `((a, b), (c, d))`, so `q ↦ (a, b, c)` is injective
into `A × A × A`.
-/

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_guth_katz_R1_H1_R1.H1 := by
  intro A P
  refine (Finset.card_le_card_of_injOn (fun q => (q.1.1, q.1.2, q.2.1)) (t := A ×ˢ A ×ˢ A)
    (fun q hq => ?_) fun q hq q' hq' e => ?_).trans_eq (by simp [pow_three])
  · simp_all [P]
  · simp at hq hq' e
    have k : q.2.2 = q.2.1 - (q.1.2 - q.1.1) := by rw [hq.2]; abel
    have k' : q'.2.2 = q'.2.1 - (q'.1.2 - q'.1.1) := by rw [hq'.2]; abel
    exact Prod.ext (Prod.ext e.1 e.2.1) (Prod.ext e.2.2 (by rw [k, k', e.1, e.2.1, e.2.2]))
