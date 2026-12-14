import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R3

/-! Reduce palette selection to a capped count of triangles grouped by gain. -/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Bound the number of mixed triangles when each gain occurs at most as many times as there are selected records. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ (S' B : Finset ℝ²) (D : ℕ),
      let L := linesWithPointsFor 4 (S' : Set ℝ²)
      let n := S'.card
      N ≤ n → B ⊆ S' → NonCollinearFor 5 (S' : Set ℝ²) →
      η * n ≤ B.card → η * (n : ℝ)^2 ≤ L.ncard → 12 * L.ncard ≤ n * (n - 1) →
      η * n ≤ D → 3 * D ≤ n →
      (∀ p ∈ S', ∃ U : Finset (AffineSubspace ℝ ℝ²), η * n ≤ U.card ∧
        ∀ l ∈ U, p ∈ l ∧ l ∈ L) →
      (∀ p ∈ B, ∃ U : Finset (AffineSubspace ℝ ℝ²),
        (∀ l, l ∈ U ↔ p ∈ l ∧ l ∈ L) ∧ D ≤ U.card ∧ U.card < 2 * D) →
      ∃ T : Finset (S' × S' × S'), ExplicitDisjoint T ∧ ρ * (S'.card : ℝ) ^ 2 ≤ T.card ∧
        (T : Set (S' × S' × S')).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        ∃ A B : (S' × S' × S') → ℝˣ,
          (∀ e ∈ T, (A e : ℝ) + (B e : ℝ) = 1 ∧
            (A e : ℝ) • (e.1 : ℝ²) + (B e : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) ∧
          let gain := fun (t : (S' × S' × S') × (S' × S' × S') × (S' × S' × S')) =>
            A t.2.1 * (B t.1 / A t.1) / B t.2.2
          ∀ F : Finset _, (∀ t ∈ F, ∃ x y z p q r : S',
            t = ((x,y,p),(x,q,z),(r,y,z)) ∧ (x,y,p) ∈ T ∧ (x,q,z) ∈ T ∧ (r,y,z) ∈ T) →
            (∀ g, (F.filter fun t => gain t = g).card ≤ T.card) → F.card ≤ C * T.card

/-- Truncating each color class at m bounds both the number of saturated
classes and the total size of the remaining classes. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (P : V → Prop) (g : V → ℝˣ) (m C : ℕ), 0 < m →
    (∀ F : Finset V, (∀ t ∈ F, P t) →
      (∀ a, (F.filter fun t => g t = a).card ≤ m) → F.card ≤ C * m) →
    ∃ K : Finset ℝˣ, K.card ≤ C ∧ ∃ U : Finset V, U.card ≤ C * m ∧
      ∀ t, P t → g t ∉ K → t ∈ U

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3.H1 := by
  classical
  intro extract truncate η hη
  obtain ⟨C, ρ, hρ, N, select⟩ := extract η hη
  refine ⟨C + 1, C, ρ, hρ, max N 1, ?_⟩
  intro S B D hN hsub h5 hB hL hpack hD h3 hdeg hbucket
  obtain ⟨T, hd, hm, hi, hp, A, W, hw, bound⟩ :=
    select S B D ((le_max_left _ _).trans hN) hsub h5 hB hL hpack hD h3 hdeg hbucket
  let V := (S × S × S)
  let P (t : V × V × V) := ∃ x y z p q r : S,
    t = ((x,y,p),(x,q,z),(r,y,z)) ∧ (x,y,p) ∈ T ∧ (x,q,z) ∈ T ∧ (r,y,z) ∈ T
  let g (t : V × V × V) := A t.2.1 * (W t.1 / A t.1) / W t.2.2
  have hs : 0 < S.card := by omega
  have ht : 0 < T.card := by
    exact_mod_cast lt_of_lt_of_le (show 0 < ρ * (S.card : ℝ)^2 by positivity) hm
  obtain ⟨K, hk, U, hu, cover⟩ := truncate _ P g T.card C ht bound
  let E := (U.image (fun t => (t.1,t.2.1))).filter (fun uv => uv.1 ≠ uv.2)
  refine ⟨T, hd, hm, hi, hp, A, W, hw, insert 1 K, (Finset.card_insert_le _ _).trans (by omega), E,
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hu),
    fun uv huv => (Finset.mem_filter.mp huv).2, ?_⟩
  intro x y z p q r h1 h2 h3 bad
  by_cases eq : (x,y,p) = (x,q,z)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj eq).2
    have er := hd.inj₀ h1 h3
    subst r
    -- A diagonal triangle has gain one, so include it in the palette.
    exfalso
    apply bad
    simp
  · left
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨((x,y,p),(x,q,z),(r,y,z)), cover _ ⟨x,y,z,p,q,r,rfl,h1,h2,h3⟩ (fun hk => bad (Finset.mem_insert_of_mem hk)), rfl⟩, eq⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R3_H1_R1
