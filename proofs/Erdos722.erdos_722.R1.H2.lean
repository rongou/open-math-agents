import OMAReductions.R_Erdos722_erdos_722_R1

/-! Deterministic assembly of a block design from two complementary decompositions. -/
-- First proof: @Genbox (OMA #35115).
-- Credit: @vincentkoc (shorter proof).
open Finset

theorem OMA.solution : OMA.R_Erdos722_erdos_722_R1.H2 := by
  classical
  intro n k r _
  dsimp only
  rintro ⟨φ, hφ⟩ ⟨a, R, c, u, _, _, _, ⟨ψ, hψ⟩, absorb, ⟨hu, huc, hcu⟩, hc, hR⟩
  let U (t : ℕ) := (univ : Finset (Fin n)).powersetCard t
  let L := (U r \ a) \ c
  -- A decomposition has incidence one on its host and zero off it.
  have fiber {d w : Finset (Finset (Fin n))}
      (inside : ∀ B ∈ w, B.powersetCard r ⊆ d)
      (once : ∀ A ∈ d, (w.filter fun B => A ∈ B.powersetCard r).card = 1) (A) :
      (w.filter fun B => A ∈ B.powersetCard r).card = if A ∈ d then 1 else 0 := by
    split_ifs with h
    · exact once A h
    · exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun B hB hA => h (inside B hB hA))
  have sub (p : Prop) [Decidable p] (x y : ℤ) :
      (if p then x - y else 0) = (if p then x else 0) - (if p then y else 0) := by
    split <;> simp_all
  obtain ⟨b, hb, hba, hcb⟩ := absorb L hR (by
    refine ⟨fun B => φ B - ψ B - (if B ∈ u then 1 else 0), fun A hA => ?_⟩
    have size := (mem_powersetCard.mp hA).2
    have both : (U k).filter (fun B => A ⊆ B ∧ B ∈ u) = u.filter (fun B => A ∈ B.powersetCard r) := by
      ext B
      simp only [U, mem_filter, mem_powersetCard, subset_univ, true_and, size, and_true]
      grind
    simp_rw [sub, sum_sub_distrib, hφ A hA, hψ A hA]
    simp_rw [← ite_and]
    rw [sum_boole]
    rw [both, fiber huc hcu]
    have dis : A ∈ c → A ∉ a := fun h => (mem_sdiff.mp (hc h)).2
    by_cases h : A ∈ c <;> by_cases g : A ∈ a <;> simp_all [L, U])
  refine ⟨u ∪ b, fun B h => (mem_union.mp h).elim (hu B) (hb B), fun A size => ?_⟩
  have hA : A ∈ U r := mem_powersetCard.mpr ⟨subset_univ A, size⟩
  have dis : A ∈ c → A ∉ a := fun h => (mem_sdiff.mp (hc h)).2
  have complement : A ∈ a ∪ L ↔ A ∉ c := by
    simp only [mem_union, L, mem_sdiff, hA, true_and]
    tauto
  have h1 := fiber huc hcu A
  have h2 := fiber hba hcb A
  have one : ((u ∪ b).filter fun B => A ∈ B.powersetCard r).card = 1 := by
    rw [filter_union]
    simp only [complement] at h2
    by_cases h : A ∈ c
    · rw [if_neg (not_not_intro h)] at h2
      rw [card_eq_zero.mp h2, union_empty]
      simpa only [if_pos h] using h1
    · rw [if_neg h] at h1
      rw [card_eq_zero.mp h1, empty_union]
      simpa only [if_pos h] using h2
  simpa only [mem_filter, mem_powersetCard, size, and_true] using card_eq_one_iff_existsUnique.mp one
