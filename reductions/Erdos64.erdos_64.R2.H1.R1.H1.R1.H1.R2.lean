import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1

/-! A structural split of the cubic girth-five branch by the overlap of its pentagons. -/
namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2
open SimpleGraph Finset

/-- Every vertex lies on a pentagon and none of these pentagons is isolated. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Nonempty V →
    (∀ x, G.degree x=3) →
    (∀ x, ∃ p : (cycleGraph 5).Copy G, x ∈ Set.range p) →
    (∀ p : (cycleGraph 5).Copy G, ∃ q : (cycleGraph 5).Copy G, Set.range p ≠ Set.range q ∧
      ∃ x, x ∈ Set.range p ∧ x ∈ Set.range q) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- A vertex outside every pentagon. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even n →
    16 ≤ n →
    (∃ x, ∀ p : (cycleGraph 5).Copy G, x ∉ Set.range p) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- A pentagon cover with an isolated pentagon. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    cycleGraph 5 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    (∀ c : (cycleGraph 5).Copy G, ∃ w : Fin 5 ↪ Fin n,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i, ¬ G.Adj (w i) (w (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (w i) (w (i + 2)) → G.Adj (w j) (w (j + 2)) → i = j) ∧
      (∀ u : Fin n, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        (univ.filter (fun i : Fin 5 => G.Adj u (w i))).card ≤ 2)) →
    Even n →
    16 ≤ n →
    (∀ x, ∃ p : (cycleGraph 5).Copy G, x ∈ Set.range p) →
    (∃ p : (cycleGraph 5).Copy G, ∀ q : (cycleGraph 5).Copy G, Set.range p ≠ Set.range q →
      ∀ x, x ∈ Set.range p → x ∉ Set.range q) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1.H1 := by
  classical
  intro full outside isolated n G _ conn cubic tri pair five eight radius collar even large
  by_cases cover : (∀ x, ∃ p : (cycleGraph 5).Copy G, x ∈ Set.range p)
  · by_cases meet : (∀ p : (cycleGraph 5).Copy G, ∃ q : (cycleGraph 5).Copy G, Set.range p ≠ Set.range q ∧
      ∃ x, x ∈ Set.range p ∧ x ∈ Set.range q)
    · obtain ⟨k,hk,cy⟩ := full (Fin n) G ⟨⟨0,by omega⟩⟩ cubic cover meet
      have enough : 2<2^k := lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) hk)
      obtain ⟨v,p,path,len⟩ := (cycleGraph_isContained_iff enough).mp cy
      exact ⟨k,v,p,hk,path,len⟩
    · apply isolated n G conn cubic tri pair five eight radius collar even large cover
      push Not at meet
      obtain ⟨p,hp⟩ := meet
      exact ⟨p,fun q ne x hx hy => (hp q ne x hx) hy⟩
  · apply outside n G conn cubic tri pair five eight radius collar even large
    push Not at cover
    exact cover

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2
