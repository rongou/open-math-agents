import FormalConjectures.ErdosProblems.«775»

/-! The Moon–Moser bound via clique complements and natural logarithm estimates. -/
-- Shortening: @mnewlin; original proof credit retained below.

-- Problem: Erdős Problem 775 — moon moser
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/775.lean:78 (declaration Erdos775.erdos_775.variants.moon_moser)
-- Credit: @vkascheev (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset SimpleGraph

theorem mm_comb (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ k ≤ n, (SimpleGraph.cliqueSizes G).ncard ≤ k + 1 ∧
      (SimpleGraph.cliqueSizes G).ncard ≤ 2 ^ (n - k) := by
  classical
  let P : Finset (Fin n) → Prop := fun T => G.IsClique (T : Set (Fin n))
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  refine ⟨#K, by simpa using card_le_univ K, ?_, ?_⟩
  · exact (Set.ncard_le_ncard (t := (range (K.card + 1) : Finset ℕ)) (by
      rintro _ ⟨S, hS, rfl⟩
      simpa [hK.card_eq, Nat.lt_succ_iff] using hS.1.card_le_cliqueNum)).trans_eq (by simp)
  · have key : ∀ S S', Maximal P S → Maximal P S' → S \ K = S' \ K → S ⊆ S' := by
      intro S S' hS hS' heq x hx
      by_cases hxK : x ∈ K
      · refine hS'.2 (y := insert x S') ?_ (subset_insert x S') (mem_insert_self x S')
        simp only [P, coe_insert]
        refine hS'.1.insert fun y hy hxy => ?_
        by_cases hyK : y ∈ K
        · exact hK.isClique hxK hyK hxy
        · have := heq ▸ mem_sdiff.2 ⟨hy, hyK⟩
          exact hS.1 (by simpa using hx) (by simpa using (mem_sdiff.1 this).1) hxy
      · exact (mem_sdiff.1 (heq ▸ mem_sdiff.2 ⟨hx, hxK⟩)).1
    calc _ ≤ {S | Maximal P S}.ncard := Set.ncard_image_le (Set.toFinite _)
      _ ≤ ((univ \ K).powerset : Set (Finset (Fin n))).ncard :=
          Set.ncard_le_ncard_of_injOn (· \ K) (by simp) (fun S hS T hT h =>
            (key S T hS hT h).antisymm (key T S hT hS h.symm))
      _ = _ := by rw [Set.ncard_coe_finset, card_powerset, card_sdiff_of_subset (subset_univ _)]; simp

theorem OMA.solution : type_of% @Erdos775.erdos_775.variants.moon_moser := by
  use 3; intro n G
  obtain ⟨k, hkn, h1, h2⟩ := mm_comb n G
  have hL := Nat.lt_floor_add_one (Real.logb (2 : ℕ) n)
  rw [Real.natFloor_logb_natCast] at hL
  have : (SimpleGraph.cliqueSizes G).ncard + Nat.log 2 n ≤ n + 2 := by
    by_cases hm : Nat.log 2 n ≤ n - k
    · omega
    · have hp : 2 ^ (n - k + 1) ≤ n + 1 :=
        (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.pow_log_le_add_one 2 n)
      have hlog := Nat.log_le_self 2 (n / 2)
      rw [Nat.log_div_base] at hlog
      rw [pow_succ] at hp
      omega
  rify at this
  norm_num at hL
  linarith
