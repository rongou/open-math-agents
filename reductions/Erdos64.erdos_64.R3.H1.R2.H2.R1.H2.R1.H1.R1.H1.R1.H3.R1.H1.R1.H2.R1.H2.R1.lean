import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph

/-- The specified marked subgraph occurs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Reachable a b → G.dist a b = 4 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(9,7),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,3),(7,5),(8,6),(9,5),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6),(11,7),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The specified marked subgraph is absent in the current case. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Reachable a b → G.dist a b = 4 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(9,7),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,3),(7,5),(8,6),(9,5),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6),(11,7),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    (∃ xs : List V, xs.length = 12 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro present absent V _ G _ a b conn distance cap floor ordinary atA atB near independent absent0 absent1 current
  by_cases found : (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6),(11,7),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))
  · exact present V G a b conn distance cap floor ordinary atA atB near independent absent0 absent1 found
  · exact absent V G a b conn distance cap floor ordinary atA atB near independent absent0 absent1 found current

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
