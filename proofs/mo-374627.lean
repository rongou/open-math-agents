import OMAStatements.S_mo_374627
import Mathlib

open OMA.S_mo_374627

theorem OMA.solution : type_of% @OMA.S_mo_374627.main := by
  rintro ⟨U, -, hU, K, _, _, _, _, e, he, hd⟩
  have hopen : ∀ n : ℕ, IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := fun n => by
    rw [← Set.image_singleton]
    exact OnePoint.isOpen_image_coe.2 (isOpen_discrete _)
  have hmem : ∀ n : ℕ, (n : OnePoint ℕ) ∈ U := fun n => by
    obtain ⟨x, hx1, hx2⟩ := hU.inter_open_nonempty _ (hopen n) ⟨_, rfl⟩
    rw [Set.mem_singleton_iff.1 hx1] at hx2
    exact hx2
  have hclopen : ∀ n : ℕ, IsClopen ({e ⟨n, hmem n⟩} : Set K) := fun n => by
    refine ⟨isClosed_singleton, ?_⟩
    have h1 : IsOpen ({⟨n, hmem n⟩} : Set U) := by
      have : ({⟨n, hmem n⟩} : Set U) = Subtype.val ⁻¹' {(n : OnePoint ℕ)} := by
        ext x; simp [Subtype.ext_iff]
      rw [this]; exact (hopen n).preimage continuous_subtype_val
    obtain ⟨V, hV, hVe⟩ := he.isOpen_iff.1 h1
    have hsub : V ⊆ closure (V ∩ Set.range e) := hd.open_subset_closure_inter hV
    have hcap : V ∩ Set.range e = {e ⟨n, hmem n⟩} := by
      ext y
      constructor
      · rintro ⟨hy, x, rfl⟩
        have : x ∈ e ⁻¹' V := hy
        rw [hVe, Set.mem_singleton_iff] at this
        rw [this]; rfl
      · rintro rfl
        refine ⟨?_, ⟨_, rfl⟩⟩
        have : (⟨n, hmem n⟩ : U) ∈ e ⁻¹' V := by rw [hVe]; rfl
        exact this
    rw [hcap, closure_singleton] at hsub
    have : V = {e ⟨n, hmem n⟩} := Set.Subset.antisymm hsub (by rw [← hcap]; exact Set.inter_subset_left)
    rw [← this]; exact hV
  have h0 := (isClopen_iff.1 (hclopen 0)).resolve_left (Set.singleton_ne_empty _)
  have : e ⟨(1 : ℕ), hmem 1⟩ ∈ ({e ⟨(0 : ℕ), hmem 0⟩} : Set K) := by rw [h0]; trivial
  have h01 := he.injective (Set.mem_singleton_iff.1 this)
  have : ((1 : ℕ) : OnePoint ℕ) = ((0 : ℕ) : OnePoint ℕ) := congrArg Subtype.val h01
  exact one_ne_zero (OnePoint.coe_injective this)
