import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1

-- Step Erdos61.erdos_61.R1.H2.R1.H1: hypothesis H1 of reduction Erdos61.erdos_61.R1.H2.R1
-- Credit: @ryanchard

open Erdos61 SimpleGraph

namespace OMA.Erdos61_R1_H2_R1_H1

lemma comap_compl_eq {m n : ℕ} (G : SimpleGraph (Fin n)) (g : Fin m ↪ Fin n) :
    (Gᶜ.comap g)ᶜ = G.comap g := by
  ext a b
  simp only [compl_adj, comap_adj, ne_eq, g.injective.eq_iff]
  constructor
  · rintro ⟨hab, h⟩
    by_contra hG
    exact h ⟨hab, hG⟩
  · intro hG
    refine ⟨?_, ?_⟩
    · intro hab
      subst hab
      exact G.ne_of_adj hG rfl
    · rintro ⟨_, h⟩
      exact h hG

lemma dual {m : ℕ} (H : SimpleGraph (Fin m)) (f : ℕ → ℝ)
    (h : IsErdosHajnalLowerBound Hᶜ f) : IsErdosHajnalLowerBound H f := by
  unfold IsErdosHajnalLowerBound at h ⊢
  filter_upwards [h] with n hn G hG
  have key := hn Gᶜ (by
    rintro ⟨g, hg⟩
    apply hG
    refine ⟨g, ?_⟩
    rw [← compl_compl H, hg]
    exact comap_compl_eq G g)
  rw [indepNum_compl, cliqueNum_compl] at key
  exact key.symm

lemma small {m : ℕ} (hm : m < 3) (H : SimpleGraph (Fin m)) : H = ⊤ ∨ H = ⊥ := by
  interval_cases m
  · right; ext a; exact a.elim0
  · right; ext a b
    simp only [bot_adj, iff_false]
    intro h
    exact H.ne_of_adj h (Subsingleton.elim a b)
  · by_cases hA : H.Adj 0 1
    · left
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hA, hA.symm]
    · right
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hA, H.adj_comm 1 0]

end OMA.Erdos61_R1_H2_R1_H1

open OMA.Erdos61_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos61_erdos_61_R1_H2_R1.H1 := by
  intro h m H hT hB
  by_cases hm : m < 3
  · rcases small hm H with h1 | h1
    · exact absurd h1 hT
    · exact absurd h1 hB
  rw [not_lt] at hm
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rcases H.connected_or_connected_compl with hc | hc
  · obtain ⟨k, hk⟩ := h m H hm hT hB hc
    exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩
  · have hT' : Hᶜ ≠ ⊤ := by
      intro e
      apply hB
      rw [← compl_compl H, e, compl_top]
    have hB' : Hᶜ ≠ ⊥ := by
      intro e
      apply hT
      rw [← compl_compl H, e, compl_bot]
    obtain ⟨k, hk⟩ := h m Hᶜ hm hT' hB' hc
    exact ⟨1 / ((k : ℝ) + 1), by positivity, dual H _ hk⟩
