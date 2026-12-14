import OMAReductions.R_Green17_green_17_variants_exponential_R1
import Mathlib

/-! Product construction for restricted-progression-free sets in finite-vector-space blocks. -/

-- Step Green17.green_17.variants.exponential.R1.H1: hypothesis H1 of reduction Green17.green_17.variants.exponential.R1
-- Credit: @Ciphore

open Green17

theorem OMA.solution : OMA.R_Green17_green_17_variants_exponential_R1.H1 := by
  intro m n A B hA hB
  have hi : Function.Injective fun p : 𝔽₃ m × 𝔽₃ n => Fin.append p.1 p.2 := fun a b h => by
    ext i
    · simpa using congrFun h (Fin.castAdd n i)
    · simpa using congrFun h (Fin.natAdd m i)
  refine ⟨(A ×ˢ B).map ⟨_, hi⟩, by simp, ?_⟩
  have hm : ∀ y ∈ (A ×ˢ B).map ⟨_, hi⟩,
      (fun i => y (Fin.castAdd n i)) ∈ A ∧ (fun j => y (Fin.natAdd m j)) ∈ B := by
    simp only [Finset.mem_map, Finset.mem_product]
    rintro _ ⟨⟨a, b⟩, h, rfl⟩
    simpa using h
  rintro ⟨x, d, hd, h01, hx, hxd, hx2d⟩
  by_cases hl : (fun i => d (Fin.castAdd n i)) = 0
  · exact hB ⟨_, fun j => d (Fin.natAdd m j), fun hr => hd (funext fun i =>
      Fin.addCases (congrFun hl) (congrFun hr) i), fun _ => h01 _, (hm _ hx).2, (hm _ hxd).2, (hm _ hx2d).2⟩
  · exact hA ⟨_, _, hl, fun _ => h01 _, (hm _ hx).1, (hm _ hxd).1, (hm _ hx2d).1⟩
