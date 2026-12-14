import OMAStatements.S_mo_312838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  intro B _ _ h
  let next : {x : B // x ≠ ⊥} → {x : B // x ≠ ⊥} := fun x =>
    ⟨Classical.choose (h x.1 x.2), (Classical.choose_spec (h x.1 x.2)).1.ne'⟩
  let X : ℕ → B := fun n => (next^[n] ⟨⊤, top_ne_bot⟩).1
  have hstep : ∀ n, X (n + 1) < X n := by
    intro n
    show (next^[n + 1] ⟨⊤, top_ne_bot⟩).1 < (next^[n] ⟨⊤, top_ne_bot⟩).1
    rw [Function.iterate_succ_apply']
    exact (Classical.choose_spec (h _ (next^[n] ⟨⊤, top_ne_bot⟩).2)).2
  have hanti : Antitone X := antitone_nat_of_succ_le (fun n => (hstep n).le)
  let e : ℕ → B := fun n => X n \ X (n + 1)
  have hene : ∀ n, e n ≠ ⊥ := by
    intro n h0
    have := sdiff_eq_bot_iff.mp h0
    exact (hstep n).not_ge this
  have hele : ∀ k, e k ≤ X k := fun k => sdiff_le
  let a : ℕ → B := fun n => ⨆ k, ⨆ (_ : n ≤ k), e k
  have hdisj : ∀ n, e n ⊓ a (n + 1) = ⊥ := by
    intro n
    simp only [a]
    rw [inf_iSup₂_eq]
    apply iSup₂_eq_bot.mpr
    intro k hk
    have h1 : e k ≤ X (n + 1) := (hele k).trans (hanti hk)
    exact ((disjoint_sdiff_self_left : Disjoint (X n \ X (n + 1)) (X (n + 1))).mono_right h1).eq_bot
  have hea : ∀ n, e n ≤ a n := fun n => le_iSup₂_of_le n le_rfl le_rfl
  have hmono : ∀ n, a (n + 1) ≤ a n := by
    intro n
    apply iSup₂_le
    intro k hk
    exact le_iSup₂_of_le k (by omega) le_rfl
  refine ⟨a, ?_, ?_, ?_⟩
  · apply strictAnti_nat_of_succ_lt
    intro n
    refine lt_of_le_of_ne (hmono n) ?_
    intro heq
    apply hene n
    have : e n ≤ e n ⊓ a (n + 1) := le_inf le_rfl (heq ▸ hea n)
    rw [hdisj n] at this
    exact le_bot_iff.mp this
  · intro n h0
    exact hene n (le_bot_iff.mp (h0 ▸ hea n))
  · intro c hc
    have hce : ∀ k, c ⊓ e k = ⊥ := by
      intro k
      have : c ⊓ e k ≤ e k ⊓ a (k + 1) := le_inf inf_le_right (inf_le_left.trans (hc (k + 1)))
      rw [hdisj k] at this
      exact le_bot_iff.mp this
    have : c = c ⊓ a 0 := (inf_eq_left.mpr (hc 0)).symm
    rw [this]
    simp only [a]
    rw [inf_iSup₂_eq]
    exact iSup₂_eq_bot.mpr (fun k _ => hce k)
