import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1 of step
Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4 (`n = 13`, `20 ≤ |L_3|`).

A minimal non-13-colorable sub-hypergraph `S' ⊆ L` (where every proper subset `S'.erase e`
is 13-colorable) induces a set of high-degree points
`H_9(S') = {v ∈ Fin 13 | 9 ≤ deg_{S'}(v)}` and a set of triple-covered low-degree points
`Z(S') = {u ∈ Fin 13 \ H_9(S') | deg_{G'}(u) = 3}` where `G' = {b ∈ S' | b.card = 2}`.

This reduction splits `H4` cleanly into two positive, non-vacuous structural regimes on
sub-hypergraphs `S' ⊆ L` whose proper deletions are 13-colorable:
- `H1`: `|H_9(S')| ≠ 3`, OR `L` contains a block of size at least 4, OR `3 ≤ |Z(S')|`
  (the Galvin list-edge-coloring and `|H_9| ∈ {1, 2, 4}` regimes);
- `H2`: `|H_9(S')| = 3`, every block of `L` has size at most 3, and `|Z(S')| ≤ 2`
  (the pure-triple bounded-6 Hall regime).

Both hypotheses are stated positively (`S'` admits a proper 13-coloring) and are satisfied by
rich families of linear spaces on `Fin 13` with at least 20 large blocks. The `main` theorem
extracts a minimal non-13-colorable core `S' ⊆ L` by strong induction on cardinality and
dispatches between `H1` and `H2`.
-/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1

open scoped Classical

private lemma exists_min_noncolorable {L : Finset (Finset (Fin 13))}
    (hnot : ¬ ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) :
    ∃ S' ⊆ L,
      (¬ ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) := by
  suffices ∀ (k : ℕ) (S : Finset (Finset (Fin 13))), S.card ≤ k → S ⊆ L →
      (¬ ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) →
      ∃ S' ⊆ S,
        (¬ ∃ c : Finset (Fin 13) → Fin 13,
          ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
        (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
          ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) by
    exact this L.card L le_rfl Finset.Subset.rfl hnot
  intro k
  induction k with
  | zero =>
    intro S hSk _ hSnot
    exfalso; apply hSnot
    refine ⟨fun _ => 0, fun a ha => ?_⟩
    have := Finset.card_pos.mpr ⟨a, ha⟩; omega
  | succ k ih =>
    intro S hSk hSL hSnot
    by_cases hmin : ∀ e ∈ S, ∃ c : Finset (Fin 13) → Fin 13,
        ∀ a ∈ S.erase e, ∀ b ∈ S.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b
    · exact ⟨S, Finset.Subset.rfl, hSnot, hmin⟩
    · have hex : ∃ e ∈ S, ¬ ∃ c : Finset (Fin 13) → Fin 13,
          ∀ a ∈ S.erase e, ∀ b ∈ S.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
        by_contra h; apply hmin; intro e he; by_contra hn; exact h ⟨e, he, hn⟩
      obtain ⟨e, heS, henot⟩ := hex
      have hcard : (S.erase e).card ≤ k := by
        rw [Finset.card_erase_of_mem heS]; omega
      obtain ⟨S', hS'sub, hS'not, hS'min⟩ :=
        ih (S.erase e) hcard ((Finset.erase_subset e S).trans hSL) henot
      exact ⟨S', hS'sub.trans (Finset.erase_subset e S), hS'not, hS'min⟩

/-- Regime 1 of `H4`: every `S' ⊆ L` whose proper deletions are 13-colorable is 13-colorable
whenever `|H_9(S')| ≠ 3`, or `L` has a block of size `≥ 4`, or `3 ≤ |Z(S')|`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    20 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ∀ (S' : Finset (Finset (Fin 13))), S' ⊆ L →
    (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) →
    (((Finset.univ : Finset (Fin 13)).filter fun v => 9 ≤ (S'.filter fun b => v ∈ b).card).card ≠ 3 ∨
      (∃ b ∈ L, 4 ≤ b.card) ∨
      3 ≤ ((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
        9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
        ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card) →
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

/-- Regime 2 of `H4`: every `S' ⊆ L` whose proper deletions are 13-colorable is 13-colorable
whenever `|H_9(S')| = 3`, every block of `L` has size `≤ 3`, and `|Z(S')| ≤ 2`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    20 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ∀ (S' : Finset (Finset (Fin 13))), S' ⊆ L →
    (∀ e ∈ S', ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S'.erase e, ∀ b ∈ S'.erase e, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) →
    ((Finset.univ : Finset (Fin 13)).filter fun v => 9 ≤ (S'.filter fun b => v ∈ b).card).card = 3 →
    (∀ b ∈ L, b.card ≤ 3) →
    ((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
      9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
      ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card ≤ 2 →
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 L hsize hlin hcov hcore _ _ _ _ hL3
  suffices hcol : ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b by
    obtain ⟨c, hc⟩ := hcol
    exact ⟨fun A => c A.val, fun A B hne hint =>
      hc A.val A.property B.val B.property (fun h => hne (Subtype.ext h)) hint⟩
  by_contra hnot
  obtain ⟨S', hS'L, hS'not, hS'min⟩ := exists_min_noncolorable hnot
  by_cases hcond :
      ((Finset.univ : Finset (Fin 13)).filter fun v => 9 ≤ (S'.filter fun b => v ∈ b).card).card ≠ 3 ∨
      (∃ b ∈ L, 4 ≤ b.card) ∨
      3 ≤ ((Finset.univ \ ((Finset.univ : Finset (Fin 13)).filter fun v =>
        9 ≤ (S'.filter fun b => v ∈ b).card)).filter fun u =>
        ((S'.filter fun b => b.card = 2).filter fun b => u ∈ b).card = 3).card
  · exact hS'not (h1 L hsize hlin hcov hcore hL3 S' hS'L hS'min hcond)
  · push Not at hcond
    rcases hcond with ⟨hH9_3, hle3, hZ2⟩
    exact hS'not (h2 L hsize hlin hcov hcore hL3 S' hS'L hS'min hH9_3
      (fun b hb => by have := hle3 b hb; omega) (by omega))

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
