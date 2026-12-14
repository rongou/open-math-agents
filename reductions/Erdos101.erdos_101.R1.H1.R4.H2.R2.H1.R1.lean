import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R2

/-! Ordered extraction followed by simultaneous selection of height representatives. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1

open EuclideanGeometry
open scoped Classical

/-- An interval-partite subfamily of a dense linear hypergraph, with its
distinguished vertex in the first part. Repeated heights inside a part are allowed. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S →
      (∀ t : ℝ, (S.filter (fun p => p 1 = t)).card ≤ 4) →
      ∀ (ι : Type) (A : Finset ι) (e : ι → Finset ℝ²),
        δ * (S.card : ℝ)^2 ≤ A.card →
        (∀ a ∈ A, e a ⊆ S ∧ (e a).card = 4 ∧ ∃ p ∈ W, p ∈ e a) →
        (∀ a ∈ A, ∀ b ∈ A, ∀ p ∈ e a, ∀ q ∈ e a,
          p ≠ q → p ∈ e b → q ∈ e b → a = b) →
        ∃ (P : Fin 4 → Finset ℝ²) (C : Finset ι), C ⊆ A ∧
          c * (S.card : ℝ)^2 ≤ C.card ∧ (∀ i, P i ⊆ S) ∧ P 0 ⊆ W ∧
          (∀ i j, i ≠ j →
            (∀ x ∈ P i, ∀ y ∈ P j, x 1 < y 1) ∨
            (∀ x ∈ P i, ∀ y ∈ P j, y 1 < x 1)) ∧
          ∀ a ∈ C, ∀ i, ∃ p ∈ P i, p ∈ e a

/-- Simultaneously thin four columns of tuples to transversals of a map with
bounded fibres. Number each fibre locally and pigeonhole the four numbers. -/
def H2 : Prop :=
  ∀ (ι α β : Type) (C : Finset ι) (P : Fin 4 → Finset α) (h : α → β)
    (v : ι → Fin 4 → α),
    (∀ a ∈ C, ∀ i, v a i ∈ P i) →
    (∀ i t, ((P i).filter (fun p => h p = t)).card ≤ 4) →
    ∃ B ⊆ C, C.card ≤ 256 * B.card ∧
      ∀ i, ∀ a ∈ B, ∀ b ∈ B, h (v a i) = h (v b i) → v a i = v b i

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2.H1 := by
  classical
  intro partition thin δ hδ
  obtain ⟨c, hc, N, hpart⟩ := partition δ hδ
  refine ⟨c / 256, by positivity, N, ?_⟩
  intro S W hN hW hcap ι A e hsize hedge hlin
  obtain ⟨P, C, hCA, hC, hPS, hPW, hsep, hhit⟩ :=
    hpart S W hN hW hcap ι A e hsize hedge hlin
  choose u hu using hhit
  let v := fun a i => if ha : a ∈ C then u a ha i else 0
  have hv (a) (ha : a ∈ C) (i) : v a i ∈ P i ∧ v a i ∈ e a := by
    simpa [v, ha] using hu a ha i
  let height := fun p : ℝ² => p 1
  obtain ⟨B, hBC, hB, hinj⟩ := thin ι ℝ² ℝ C P height v
    (fun a ha i => (hv a ha i).1)
    (fun i t => (Finset.card_le_card (Finset.filter_subset_filter _ (hPS i))).trans (hcap t))
  let Q := fun i => B.image (fun a => v a i)
  have hQP (i) : Q i ⊆ P i := by
    rintro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact (hv a (hBC ha) i).1
  let U := Finset.univ.biUnion Q
  have hQU (i) {p} (hp : p ∈ Q i) : p ∈ U :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩
  have unique : Set.InjOn height (U : Set ℝ²) := by
    intro p hp q hq heq
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    by_cases hij : i = j
    · subst j
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      exact hinj i a ha b hb heq
    rcases hsep i j hij with h | h
    · exact ((h p (hQP i hi) q (hQP j hj)).ne heq).elim
    · exact ((h p (hQP i hi) q (hQP j hj)).ne' heq).elim
  let rep := fun t : ℝ => if ht : ∃ p ∈ U, height p = t then ht.choose else 0
  have hrep {p} (hp : p ∈ U) : rep (height p) = p := by
    have hex : ∃ q ∈ U, height q = height p := ⟨p, hp, rfl⟩
    simpa [rep, hex] using unique hex.choose_spec.1 hp hex.choose_spec.2
  let f := fun t => rep t 0
  let g := fun t => (WithLp.toLp 2 ![f t, t] : ℝ²)
  have hg {p} (hp : p ∈ U) : g (height p) = p := by
    ext i
    fin_cases i
    · change rep (height p) 0 = p 0
      rw [hrep hp]
    · rfl
  let D := fun i => (Q i).image height
  have hD (i) : (D i).image g ⊆ P i := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    rw [hg (hQU i hq)]
    exact hQP i hq
  refine ⟨D, f, ?_, fun i => (hD i).trans (hPS i), (hD 0).trans hPW,
    B, hBC.trans hCA, ?_, ?_⟩
  · intro i j hij
    rcases hsep i j hij with h | h
    · left
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact h p (hQP i hp) q (hQP j hq)
    · right
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact h p (hQP i hp) q (hQP j hq)
  · have hBR : (C.card : ℝ) ≤ 256 * B.card := by exact_mod_cast hB
    linarith
  · intro a ha i
    have hp : v a i ∈ Q i := Finset.mem_image_of_mem _ ha
    exact ⟨_, Finset.mem_image_of_mem height hp, (hg (hQU i hp)).symm ▸ (hv a (hBC ha) i).2⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1
