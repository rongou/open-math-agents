import OMAStatements.S_mo_161940

open OMA.S_mo_161940

namespace OMA.P_mo_161940

lemma stays_mem {G : Type*} [Group G] (S A : Set G) (x : G) (w : List G)
    (h : stays S A x w) : x ∈ A := by
  cases w with
  | nil => exact h
  | cons s w => exact h.1

lemma word_to_walk {G : Type*} [Group G] (S A : Set G) (w : List G) :
    ∀ (u v : A), stays S A u w → (u : G) * w.prod = v →
      ∃ p : ((cayley S).induce A).Walk u v, p.length = w.length := by
  induction w with
  | nil =>
    intro u v _ huv
    have : u = v := Subtype.ext (by simpa using huv)
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | cons s w ih =>
    intro u v hs huv
    obtain ⟨_, hl, hr⟩ := hs
    let u' : A := ⟨(u : G) * s, stays_mem S A _ w hr⟩
    have h2 : (u' : G) * w.prod = v := by
      simpa [u', List.prod_cons, mul_assoc] using huv
    obtain ⟨p, hp⟩ := ih u' v hr h2
    have hadj : ((cayley S).induce A).Adj u u' := by
      change Letter S ((u : G)⁻¹ * ((u : G) * s))
      simpa using hl
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

lemma walk_to_word {G : Type*} [Group G] (S A : Set G) {u v : A}
    (p : ((cayley S).induce A).Walk u v) :
    ∃ w : List G, stays S A u w ∧ (u : G) * w.prod = v ∧ w.length = p.length := by
  induction p with
  | nil => exact ⟨[], by exact Subtype.prop _, by simp, rfl⟩
  | @cons a b c h p ih =>
    obtain ⟨w, hw1, hw2, hw3⟩ := ih
    have hl : Letter S ((a : G)⁻¹ * b) := h
    refine ⟨((a : G)⁻¹ * b) :: w, ⟨a.2, hl, ?_⟩, ?_, by simp [hw3]⟩
    · simpa using hw1
    · simpa [List.prod_cons, ← mul_assoc] using hw2

end OMA.P_mo_161940

theorem OMA.solution : type_of% @OMA.S_mo_161940.main := by
  intro G _ S A u v
  apply le_antisymm
  · apply le_sInf
    rintro n ⟨w, hs, hp, rfl⟩
    obtain ⟨p, hp'⟩ := OMA.P_mo_161940.word_to_walk S A w u v hs hp
    rw [← hp']
    exact SimpleGraph.edist_le p
  · by_cases h : ((cayley S).induce A).edist u v = ⊤
    · rw [h]; exact le_top
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
      obtain ⟨w, h1, h2, h3⟩ := OMA.P_mo_161940.walk_to_word S A p
      rw [← hp]
      exact sInf_le ⟨w, h1, h2, by rw [h3]⟩
