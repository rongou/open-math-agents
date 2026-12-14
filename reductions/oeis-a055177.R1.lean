import OMAStatements.S_oeis_a055177

/-!
# Reduction oeis-a055177.R1: every positive integer occurs (A055177, first term 3)

`H1`: every integer from 1 to 186 occurs (finite range).
`H2`: beyond 186, once all smaller positive integers occur together at a common stage, some value
is written exactly `m` times at some stage; that count is then written in the next segment.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a055177_R1

open OMA.S_oeis_a055177

/-- Each positive integer up to 186 occurs. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 186 → ∃ n : ℕ, m ∈ stage n

/-- For a larger candidate, it suffices that some value is written exactly `m` times at some stage,
assuming that all smaller positive integers already occur together at a common stage. -/
def H2 : Prop :=
  ∀ m : ℕ, 186 < m → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ k v : ℕ, (stage k).count v = m

lemma stage_mono {j k : ℕ} (h : j ≤ k) : stage j ⊆ stage k := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    exact fun _ hmem => hmem
  | succ k ih =>
    by_cases hj : j = k + 1
    · subst j
      exact fun _ hmem => hmem
    · intro v hv
      rw [stage]
      exact List.mem_append_left _ (ih (by omega) hv)

lemma common_stage (m : ℕ) (h : ∀ j : ℕ, 0 < j → j < m → ∃ k : ℕ, j ∈ stage k) :
    ∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K := by
  induction m with
  | zero => exact ⟨0, by omega⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih (fun j hj hjm => h j hj (by omega))
    by_cases hm : 0 < m
    · obtain ⟨L, hL⟩ := h m hm (by omega)
      refine ⟨max K L, ?_⟩
      intro j hj hjm
      by_cases he : j = m
      · subst j
        exact stage_mono (le_max_right K L) hL
      · exact stage_mono (le_max_left K L) (hK j hj (by omega))
    · exact ⟨K, fun j hj hjm => hK j hj (by omega)⟩

lemma count_occurs (k v m : ℕ) (hm : 0 < m) (he : (stage k).count v = m) :
    m ∈ stage (k + 1) := by
  have hv : v ∈ (stage k).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.count_pos_iff.mp (he.symm ▸ hm)
  rw [stage]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v, hv, by simp [he]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055177.main := by
  intro h1 h2 m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hf : m ≤ 186
    · exact h1 m hm hf
    · obtain ⟨k, v, he⟩ := h2 m (by omega) (common_stage m (fun j hj hjm => ih j hjm hj))
      exact ⟨k + 1, count_occurs k v m hm he⟩

end OMA.R_oeis_a055177_R1
