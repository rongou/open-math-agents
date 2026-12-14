import OMAStatements.S_oeis_a055190

-- Credit: @gblacher2

namespace OMA.R_oeis_a055190_R1

open OMA.S_oeis_a055190

/-- Each positive integer up to 145 has appeared. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 145 → ∃ k : ℕ, m ∈ written k

/-- For a larger candidate, it suffices to hit it as a count after assuming
that all smaller positive integers occur together at some stage. -/
def H2 : Prop :=
  ∀ m : ℕ, 145 < m → (∃ K : ℕ, ∀ j : ℕ, 1 ≤ j → j < m → j ∈ written K) →
    ∃ k v : ℕ, (written k).count v = m

lemma written_mono {j k : ℕ} (h : j ≤ k) : written j ⊆ written k := by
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
      rw [written]
      exact List.mem_append_left _ (ih (by omega) hv)

lemma common_stage (m : ℕ) (h : ∀ j : ℕ, 1 ≤ j → j < m → ∃ k : ℕ, j ∈ written k) :
    ∃ K : ℕ, ∀ j : ℕ, 1 ≤ j → j < m → j ∈ written K := by
  induction m with
  | zero => exact ⟨0, by omega⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih (fun j hj hjm => h j hj (by omega))
    by_cases hm : 1 ≤ m
    · obtain ⟨L, hL⟩ := h m hm (by omega)
      refine ⟨max K L, ?_⟩
      intro j hj hjm
      by_cases he : j = m
      · subst j
        exact written_mono (le_max_right K L) hL
      · exact written_mono (le_max_left K L) (hK j hj (by omega))
    · exact ⟨K, fun j hj hjm => hK j hj (by omega)⟩

lemma count_occurs (k v m : ℕ) (hm : 0 < m) (he : (written k).count v = m) :
    m ∈ written (k + 1) := by
  have hv : v ∈ ((written k).reverse.dedup).reverse := by
    simpa using List.count_pos_iff.mp (he.symm ▸ hm)
  rw [written]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v, hv, by simp [he]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055190.main := by
  intro h1 h2 m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hf : m ≤ 145
    · exact h1 m hm hf
    · obtain ⟨k, v, he⟩ := h2 m (by omega) (common_stage m (fun j hj hjm => ih j hjm hj))
      exact ⟨k + 1, count_occurs k v m hm he⟩

end OMA.R_oeis_a055190_R1
