import FormalConjectures.ErdosProblems.«138»

-- First Lean proof by @TheWaler, GuillaumeBAUD-coder/open-math-agents PR #133.
-- The Hales–Jewett proof incorporates earlier shortenings by Joshua Copeland and @jacklarmer.

/-! Shorter proof of `Erdos138.monoAP_guarantee_set_nonempty` via Hales–Jewett. -/

open Finset

theorem OMA.solution : type_of% @Erdos138.monoAP_guarantee_set_nonempty := by
  intro r k
  obtain ⟨ι, fi, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let := fi
  let N := 1 + Fintype.card ι * k
  refine ⟨N, fun coloring => ?_⟩
  let pt (w : ι → Fin k) : Icc 1 N := ⟨1 + ∑ i, (w i).val, mem_Icc.2 ⟨by omega, by
    simpa [N] using sum_le_card_nsmul univ (fun i => (w i).val) k fun i _ => (w i).isLt.le⟩⟩
  obtain ⟨line, col, mono⟩ := hj fun w => coloring (pt w)
  let fx i : ℕ := ((line.idxFun i).map Fin.val).getD 0
  let wt i : ℕ := if line.idxFun i = none then 1 else 0
  let a := 1 + ∑ i, fx i
  let d := ∑ i, wt i
  have hd : 0 < d := by
    obtain ⟨i, hi⟩ := line.proper
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ i, by simp [wt, hi]⟩
  let f : Fin k → Icc 1 N := pt ∘ line
  have val (j : Fin k) : (f j).val = a + j.val * d := by
    have dig i : (line j i).val = fx i + j.val * wt i := by
      cases h : line.idxFun i <;> simp [Combinatorics.Line.coe_apply, fx, wt, h]
    change 1 + ∑ i, (line j i).val = a + j.val * d
    simp only [dig, a, d, sum_add_distrib, mul_sum, add_assoc]
  have hf : Function.Injective f := fun i j h => Fin.ext <| by simpa [val, hd.ne'] using congrArg Subtype.val h
  refine ⟨col, Set.range f, ⟨a, d, ?_, ?_⟩, by rintro _ ⟨j, rfl⟩; exact mono j⟩
  · simpa [Set.range_comp] using (ENat.card_congr (Equiv.ofInjective (Subtype.val ∘ f)
      (Subtype.val_injective.comp hf))).symm
  · rw [← Set.range_comp _ f]
    ext x
    simp only [Set.mem_range, Function.comp_apply, val]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, by exact_mod_cast hn⟩, rfl⟩
