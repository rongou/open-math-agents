import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2_H2_R3

namespace OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H3_R1

open scoped Classical Finset

-- Partition the ordered abscissas into nearly equal blocks. A pair in
-- one block determines at most one line and costs at most four marked
-- incidences. For sufficiently many blocks these collisions consume
-- less than half the assumed density. Pigeonhole the four remaining
-- block indices and cut immediately after the first three blocks.
def H1 : Prop :=
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  let cross := fun (P : Finset (ℝ × ℝ)) (a b c : ℝ) (l : ℝ × ℝ) =>
    (∃ p ∈ P, J l p ∧ p.1 < a) ∧
    (∃ p ∈ P, J l p ∧ a ≤ p.1 ∧ p.1 < b) ∧
    (∃ p ∈ P, J l p ∧ b ≤ p.1 ∧ p.1 < c) ∧
    (∃ p ∈ P, J l p ∧ c ≤ p.1)
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ P L T : Finset (ℝ × ℝ), N ≤ P.card →
    (∀ x : ℝ, (P.filter (fun p => p.1 = x)).card ≤ 3) →
    (∀ l ∈ L, (P.filter (J l)).card = 4) → T ⊆ P →
    δ * (P.card : ℝ) ^ 2 < (∑ p ∈ T, ((L.filter (fun l => J l p)).card : ℝ)) →
    ∃ a b c : ℝ, a < b ∧ b < c ∧
      η * (P.card : ℝ) ^ 2 <
        ((L.filter (fun l => cross P a b c l ∧ ∃ p ∈ T, J l p)).card : ℝ)

-- The geometric estimate counts distinct transversal lines. The full
-- row and column through the marked point are retained in the ambient set.
def H2 : Prop :=
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  let cross := fun (P : Finset (ℝ × ℝ)) (a b c : ℝ) (l : ℝ × ℝ) =>
    (∃ p ∈ P, J l p ∧ p.1 < a) ∧
    (∃ p ∈ P, J l p ∧ a ≤ p.1 ∧ p.1 < b) ∧
    (∃ p ∈ P, J l p ∧ b ≤ p.1 ∧ p.1 < c) ∧
    (∃ p ∈ P, J l p ∧ c ≤ p.1)
  ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ P : Finset (ℝ × ℝ), M ≤ P.card →
    (∀ x : ℝ, (P.filter (fun p => p.1 = x)).card ≤ 3) →
    (∀ y : ℝ, (P.filter (fun p => p.2 = y)).card ≤ 3) →
    (∀ l, (P.filter (J l)).card ≤ 4) →
    ∀ a b c : ℝ, a < b → b < c → ∀ F : Finset (ℝ × ℝ),
    (∀ l ∈ F, cross P a b c l ∧ ∃ p ∈ P, J l p ∧
      (P.filter (fun q => q.1 = p.1)).card = 3 ∧
      (P.filter (fun q => q.2 = p.2)).card = 3) →
    (F.card : ℝ) ≤ η * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3.H3 := by
  classical
  intro extract bound δ hδ
  obtain ⟨η, hη, N, he⟩ := extract δ hδ
  obtain ⟨M, hm⟩ := bound η hη
  refine ⟨max N M, ?_⟩
  intro P L T hn hx hy hcap hL hT hcell
  by_contra! hd
  obtain ⟨a, b, c, hab, hbc, hmany⟩ :=
    he P L T ((le_max_left _ _).trans hn) hx hL hT hd
  apply (not_lt_of_ge (hm P ((le_max_right _ _).trans hn) hx hy hcap
    a b c hab hbc _ ?_)) hmany
  intro l hl
  obtain ⟨_, hc, p, hp, hj⟩ := Finset.mem_filter.mp hl
  exact ⟨hc, p, hT hp, hj, hcell p hp⟩

end OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R3_H3_R1
