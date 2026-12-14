import OMAStatements.S_mo_285931
import Mathlib.Data.Set.Finite.Basic

theorem OMA.solution : type_of% @OMA.S_mo_285931.main := by
  intro α
  constructor
  · intro hfin s hs
    refine ⟨fun e => ?_⟩
    have hinj : Function.Injective (fun x : α => (e x : α)) :=
      Subtype.val_injective.comp e.injective
    have hsurj : Function.Surjective (fun x : α => (e x : α)) :=
      Finite.surjective_of_injective hinj
    have hsub : s = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := hsurj y
      rw [← hx]
      exact (e x).property
    exact hs.ne hsub
  · intro hded
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let e : ℕ ↪ α := Infinite.natEmbedding α
    let s : Set α := {x | x ≠ e 0}
    have hs : s ⊂ Set.univ := by
      refine ⟨Set.subset_univ _, fun h => ?_⟩
      have h0 : e 0 ∈ s := h (Set.mem_univ _)
      exact h0 rfl
    classical
    let f : α → s := fun x =>
      if h : ∃ n : ℕ, e n = x then
        ⟨e (Classical.choose h + 1), fun h0 => Nat.succ_ne_zero _ (e.injective h0)⟩
      else
        ⟨x, fun h0 => h ⟨0, h0.symm⟩⟩
    let g : s → α := fun y =>
      if h : ∃ n : ℕ, e (n + 1) = y.1 then
        e (Classical.choose h)
      else
        y.1
    have hfg : Function.LeftInverse g f := by
      intro x
      dsimp only [f, g]
      by_cases h1 : ∃ n : ℕ, e n = x
      · rw [dif_pos h1]
        have h2 : ∃ n : ℕ, e (n + 1) = e (Classical.choose h1 + 1) := ⟨Classical.choose h1, rfl⟩
        rw [dif_pos h2]
        have heq : Classical.choose h2 = Classical.choose h1 :=
          Nat.succ.inj (e.injective (Classical.choose_spec h2))
        rw [heq, Classical.choose_spec h1]
      · rw [dif_neg h1]
        have h2 : ¬ ∃ n : ℕ, e (n + 1) = x := fun ⟨n, hn⟩ => h1 ⟨n + 1, hn⟩
        rw [dif_neg h2]
    have hgf : Function.RightInverse g f := by
      intro y
      ext
      dsimp only [f, g]
      by_cases h1 : ∃ n : ℕ, e (n + 1) = y.1
      · rw [dif_pos h1]
        have h2 : ∃ n : ℕ, e n = e (Classical.choose h1) := ⟨Classical.choose h1, rfl⟩
        rw [dif_pos h2]
        dsimp only
        have heq : Classical.choose h2 = Classical.choose h1 :=
          e.injective (Classical.choose_spec h2)
        rw [heq, Classical.choose_spec h1]
      · rw [dif_neg h1]
        have h2 : ¬ ∃ n : ℕ, e n = y.1 := by
          rintro ⟨n, hn⟩
          cases n with
          | zero => exact y.2 hn.symm
          | succ k => exact h1 ⟨k, hn⟩
        rw [dif_neg h2]
    exact (hded s hs).false ⟨f, g, hfg, hgf⟩
