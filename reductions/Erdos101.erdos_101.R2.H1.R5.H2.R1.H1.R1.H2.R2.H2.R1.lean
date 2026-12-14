import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2

/-! Extracting a finite palette from a bound on disjoint configurations with distinct ratios. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2_H2_R1
open EuclideanGeometry
open scoped Classical

/-- A dense subfamily has bounded rainbow matching number for the ratio. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ E : Finset (S × S × S), δ * (S.card : ℝ) ^ 2 ≤ E.card →
      (E : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ E, (e.1 : ℝ²) 0 < (e.2.2 : ℝ²) 0 ∧ (e.2.2 : ℝ²) 0 < (e.2.1 : ℝ²) 0 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p ∈ ({Prod.fst, fun e => e.2.1, fun e => e.2.2} : Finset ((S × S × S) → S)),
        ∀ e ∈ E, (δ / 3) * S.card ≤ ((E.filter fun f => p f = p e).card : ℝ)) →
      ∃ U ⊆ E, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
        let t := fun x y z : S => ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0)
        let ratio := fun f : Fin 6 → S =>
          (1 - t (f 0) (f 4) (f 2)) *
          (t (f 0) (f 1) (f 3) / (1 - t (f 0) (f 1) (f 3))) / t (f 5) (f 1) (f 2)
        let edges := fun f : Fin 6 → S =>
            ({(f 0, f 1, f 3), (f 0, f 4, f 2), (f 5, f 1, f 2)} : Finset (S × S × S))
        ∀ P : Finset (Fin 6 → S), (∀ f ∈ P, edges f ⊆ U) →
            (P : Set (Fin 6 → S)).Pairwise (fun f g => Disjoint (edges f) (edges g)) →
            (P : Set (Fin 6 → S)).InjOn ratio → P.card ≤ k

/-- A maximal rainbow matching supplies colors and a small transversal
for the edges of all configurations outside those colors. -/
def H2 : Prop :=
  ∀ (I V : Type) [Fintype I] [DecidableEq V] (U : Finset V)
    (e : I → Finset V) (r : I → ℝ) (k : ℕ),
    (∀ i, (e i).card ≤ 3) →
    (∀ P : Finset I, (∀ i ∈ P, e i ⊆ U) →
      (P : Set I).Pairwise (fun i j => Disjoint (e i) (e j)) →
      (P : Set I).InjOn r → P.card ≤ k) →
    ∃ C : Finset ℝ, C.card ≤ k ∧
      ∀ P : Finset I, (∀ i ∈ P, e i ⊆ U ∧ r i ∉ C) →
        (P : Set I).Pairwise (fun i j => Disjoint (e i) (e j)) → P.card ≤ 3 * k

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2.H2 := by
  intro geometry matching δ hδ
  obtain ⟨k, η, hη, N, hg⟩ := geometry δ hδ
  obtain ⟨M, hM⟩ := exists_nat_ge ((18 * k : ℕ) / η : ℝ)
  refine ⟨k, η, hη, max N (max M 1), ?_⟩
  intro S hn h5 E hd hi hl hm
  obtain ⟨U, hUE, hu, hr⟩ := hg S ((le_max_left _ _).trans hn) h5 E hd hi hl hm
  refine ⟨U, hUE, hu, ?_⟩
  dsimp only at hr ⊢
  let edges (f : Fin 6 → S) : Finset (S × S × S) :=
    {(f 0, f 1, f 3), (f 0, f 4, f 2), (f 5, f 1, f 2)}
  have small (f : Fin 6 → S) : (edges f).card ≤ 3 := by
    unfold edges
    exact le_trans (Finset.card_insert_le _ _) (by
      have h := Finset.card_insert_le (f 0, f 4, f 2) ({(f 5, f 1, f 2)} : Finset (S × S × S))
      simp only [Finset.card_singleton] at h
      omega)
  obtain ⟨C, hc, bound⟩ := matching _ _ U edges _ k small hr
  refine ⟨C, hc, ?_⟩
  intro P hp hdis
  have hb := bound P hp hdis
  have hmS : M ≤ S.card := by omega
  have hs : 1 ≤ S.card := by omega
  have hlin := (div_le_iff₀ hη).mp (hM.trans (Nat.cast_le.mpr hmS))
  have hsq : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hs
    nlinarith [sq_nonneg ((S.card : ℝ) - 1)]
  have hbU : 18 * k ≤ U.card := by
    rw [mul_comm (S.card : ℝ) η] at hlin
    exact_mod_cast hlin.trans ((mul_le_mul_of_nonneg_left hsq hη.le).trans hu)
  omega

end OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R2_H2_R1
