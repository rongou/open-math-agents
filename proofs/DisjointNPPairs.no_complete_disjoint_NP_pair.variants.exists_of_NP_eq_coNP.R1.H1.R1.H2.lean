import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R1_H1_R1

-- First proof by @OrangeHeadz (PR #4148).
-- Previous shorter proof by @misothy, assisted by ChatGPT (GPT-6.2).

open List

private theorem bound {α β : Type} (f : α → List β) {l : List α} {x : α}
    (h : x ∈ l) : (f x).length ≤ (l.flatMap f).length :=
  length_flatMap.symm ▸ le_sum_of_mem (mem_map_of_mem h)

theorem OMA.solution : OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R1_H1_R1.H2 := by
  intro F a
  let lit (t : Bool × ℕ) := [true,t.1] ++ replicate t.2 true ++ [false]
  let enc (c : List (Bool × ℕ)) := c.flatMap lit ++ [false]
  refine ⟨(range (F.flatMap enc).length).map a, by simp only [length_map,length_range]; exact le_rfl, ?_⟩
  intro c hc t ht
  have := bound lit ht
  have := bound enc hc
  grind
