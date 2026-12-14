import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R2

/-! Extract a line-disjoint packing by bounding the multiplicity of each side. -/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- A greedy matching deletes at most three full pencils of triples per choice. -/
def H1 : Prop :=
  ∀ {α β : Type} (S : Finset α) (F : α → Finset β) (d : ℕ), 0 < d →
    (∀ t ∈ S, (F t).card ≤ 3) →
    (∀ L, (S.filter (fun t => L ∈ F t)).card ≤ d) →
    ∃ M ⊆ S, (∀ t ∈ M, ∀ u ∈ M, t ≠ u → Disjoint (F t) (F u)) ∧
      S.card ≤ M.card * (3 * d)

/-- Quadratic packing bound for line-disjoint triangles of transversal sides. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ U : Finset ℝ², N ≤ U.card →
    NonCollinearFor 5 (U : Set ℝ²) → ∀ χ : ℝ → Fin 4, Monotone χ →
    ∀ M : Finset (U × U × U), ∀ F : U × U × U → Finset (AffineSubspace ℝ ℝ²),
    (∀ t, F t = {line[ℝ, t.1.val, t.2.1.val], line[ℝ, t.1.val, t.2.2.val],
      line[ℝ, t.2.1.val, t.2.2.val]}) →
    (∀ t ∈ M, ∀ u ∈ M, t ≠ u → Disjoint (F t) (F u)) →
    (∀ t ∈ M, ¬ Collinear ℝ ({t.1.val, t.2.1.val, t.2.2.val} : Set ℝ²) ∧
      χ (t.1.val 0) = 0 ∧ χ (t.2.1.val 0) = 1 ∧ χ (t.2.2.val 0) = 2 ∧
      ∀ L ∈ F t, ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ L) →
    (M.card : ℝ) < η * (U.card : ℝ) ^ 2

/-- On a transversal side there is just one point of each colour. Choosing
which pair of positions lies on that side leaves at most one free vertex. -/
def H3 : Prop :=
  ∀ U : Finset ℝ², NonCollinearFor 5 (U : Set ℝ²) → ∀ χ : ℝ → Fin 4,
    ∀ S : Finset (U × U × U), ∀ F : U × U × U → Finset (AffineSubspace ℝ ℝ²),
    (∀ t, F t = {line[ℝ, t.1.val, t.2.1.val], line[ℝ, t.1.val, t.2.2.val],
      line[ℝ, t.2.1.val, t.2.2.val]}) →
    (∀ t ∈ S, χ (t.1.val 0) = 0 ∧ χ (t.2.1.val 0) = 1 ∧ χ (t.2.2.val 0) = 2 ∧
      ∀ L ∈ F t, ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ L) →
    ∀ L, (S.filter (fun t => L ∈ F t)).card ≤ 3 * U.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2.H2 := by
  intro hmatch hpack hdeg ε hε
  obtain ⟨N, hN⟩ := hpack (ε / 9) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro U hn hnc χ hχ S hS
  let F := fun t : U × U × U =>
    ({line[ℝ, t.1.val, t.2.1.val], line[ℝ, t.1.val, t.2.2.val],
      line[ℝ, t.2.1.val, t.2.2.val]} : Finset (AffineSubspace ℝ ℝ²))
  have hs (t : U × U × U) (ht : t ∈ S) := hS t.1 t.2.1 t.2.2 ht
  have hd := hdeg U hnc χ S F (fun _ => rfl) (fun t ht => (hs t ht).2)
  have hthree (t : U × U × U) (_ : t ∈ S) : (F t).card ≤ 3 := by
    dsimp [F]
    grw [Finset.card_insert_le, Finset.card_insert_le]
    simp
  obtain ⟨M, hsub, hdis, hcount⟩ := hmatch S F _ (by omega) hthree hd
  have hm := hN U (by omega) hnc χ hχ M F (fun _ => rfl) hdis
    (fun t ht => hs t (hsub ht))
  have hp : 0 < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
  have hb : (S.card : ℝ) ≤ M.card * (3 * (3 * (U.card : ℝ))) := by exact_mod_cast hcount
  exact hb.trans_lt (by nlinarith only [mul_lt_mul_of_pos_right hm hp])

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2_H2_R1
