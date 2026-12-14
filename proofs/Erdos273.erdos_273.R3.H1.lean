import OMAReductions.R_Erdos273_erdos_273_R3
import Mathlib

-- Step Erdos273.erdos_273.R3.H1: finite Hall lemma with multiplicities: k distinct representatives per label, via the marriage theorem on the sigma index
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R3.H1 := by
  intro s k B h
  have hT : ∀ T : Finset ((q : ↥s) × Fin (k q.val)),
      T.card ≤ (T.biUnion (fun i => B i.1.val)).card := by
    intro T
    have key : ∀ u : Finset ℕ, u = T.image (fun i => i.1.val) →
        T.card ≤ (T.biUnion (fun i => B i.1.val)).card := by
      intro u hu
      have hus : u ⊆ s := by
        intro q hq
        rw [hu] at hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact i.1.property
      have hc2 : u.biUnion B ⊆ T.biUnion (fun i => B i.1.val) := by
        intro x hx
        rw [Finset.mem_biUnion] at hx ⊢
        obtain ⟨q, hq, hxq⟩ := hx
        rw [hu] at hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨i, hi, hxq⟩
      have hc1 : T.card ≤ ∑ q ∈ u, k q := by
        rw [Finset.card_eq_sum_card_image (fun i : ((q : ↥s) × Fin (k q.val)) => i.1.val) T, ← hu]
        apply Finset.sum_le_sum
        intro q _
        calc (T.filter (fun i => i.1.val = q)).card ≤ (Finset.range (k q)).card := by
              apply Finset.card_le_card_of_injOn (fun i => i.2.val)
              · intro i hi
                have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr
                  (lt_of_lt_of_eq i.2.isLt (congrArg k hi'.2)))
              · intro i hi j hj hij
                have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
                have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
                obtain ⟨⟨a, ha⟩, b⟩ := i
                obtain ⟨⟨c, hc⟩, d⟩ := j
                have h1 : a = c := hi'.2.trans hj'.2.symm
                subst h1
                have h2 : b = d := Fin.ext hij
                subst h2
                rfl
          _ = k q := Finset.card_range _
      exact hc1.trans ((h u hus).trans (Finset.card_le_card hc2))
    exact key _ rfl
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : ((q : ↥s) × Fin (k q.val)) => B i.1.val)).mp hT
