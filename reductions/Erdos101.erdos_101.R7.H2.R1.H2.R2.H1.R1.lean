import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R2

/-! Ordered block extraction and injective refinement for linear hypergraphs. -/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2_H1_R1

open scoped Classical

/-- Consecutive blocks in four label orders leave few pairs in a common block.
Charging a discarded edge to such a pair is injective by linearity. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K N : ℕ,
    ∀ {α ι : Type} (W : Finset α) (E : Finset ι) (v : ι → Finset α)
      (f : Fin 4 → α → ℝ), N ≤ W.card →
      (∀ i c, (W.filter (fun p => f i p = c)).card ≤ 4) →
      (∀ e ∈ E, v e ⊆ W) →
      (∀ e ∈ E, ∀ d ∈ E, ∀ p ∈ v e, ∀ q ∈ v e,
        p ∈ v d → q ∈ v d → p ≠ q → e = d) →
      ∃ (b : Fin 4 → α → Fin K) (G : Finset ι), G ⊆ E ∧
        (E.card : ℝ) ≤ G.card + ε * (W.card : ℝ)^2 ∧
        (∀ i, ∀ p ∈ W, ∀ q ∈ W, b i p < b i q → f i p < f i q) ∧
        ∀ e ∈ G, ∀ i, Set.InjOn (b i) (v e : Set α)

/-- Sort each edge in its first block order and pigeonhole its matrix of
sixteen block indices. Each row then has a fixed sorting permutation. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ {α ι : Type} (W : Finset α) (G : Finset ι) (v : ι → Finset α)
      (b : Fin 4 → α → Fin K),
      (∀ e ∈ G, v e ⊆ W ∧ (v e).card = 4) →
      (∀ e ∈ G, ∀ i, Set.InjOn (b i) (v e : Set α)) →
      ∃ (A : Fin 4 → Finset α) (D : Finset ι) (σ : Fin 4 → Equiv.Perm (Fin 4)),
        (∀ j, A j ⊆ W) ∧ σ 0 = Equiv.refl _ ∧
        (∀ (i j k : Fin 4), j < k →
          ∀ p ∈ A (σ i j), ∀ q ∈ A (σ i k), b i p < b i q) ∧
        D ⊆ G ∧ c * G.card ≤ D.card ∧
        ∀ e ∈ D, ∀ j, ∃ p ∈ A j, p ∈ v e

/-- Within each coordinate fiber assign distinct ranks from zero to three.
Fix the four ranks of one witness from each of the four classes by averaging. -/
def H3 : Prop :=
  ∃ t : ℝ, 0 < t ∧
    ∀ {α ι : Type} (W : Finset α) (D : Finset ι) (v : ι → Finset α)
      (f : Fin 4 → α → ℝ) (A : Fin 4 → Finset α),
      (∀ i c, (W.filter (fun p => f i p = c)).card ≤ 4) →
      (∀ j, A j ⊆ W) → (∀ e ∈ D, ∀ j, ∃ p ∈ A j, p ∈ v e) →
      ∃ (B : Fin 4 → Finset α) (F : Finset ι), (∀ j, B j ⊆ A j) ∧
        (∀ i j, Set.InjOn (f i) (B j : Set α)) ∧ F ⊆ D ∧
        t * D.card ≤ F.card ∧ ∀ e ∈ F, ∀ j, ∃ p ∈ B j, p ∈ v e

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2.H1 := by
  intro blocks patterns thin η hη
  have hhalf : 0 < η / 2 := half_pos hη
  obtain ⟨K, N, hb⟩ := blocks (η / 2) hhalf
  obtain ⟨c, hc, hp⟩ := patterns K
  obtain ⟨t, ht, hr⟩ := thin
  refine ⟨t * c * (η / 2), by positivity, N, ?_⟩
  intro α ι W E v f hn cap edge lin dense
  obtain ⟨b, G, hGE, loss, mono, rainbow⟩ :=
    hb W E v f hn cap (fun e he => (edge e he).1) lin
  obtain ⟨A, D, σ, sub, hs, sep, hDG, count, hits⟩ :=
    hp W G v b (fun e he => edge e (hGE he)) rainbow
  obtain ⟨B, F, hBA, inj, hFD, size, hhit⟩ := hr W D v f A cap sub hits
  refine ⟨B, F, σ, fun j => (hBA j).trans (sub j), inj, hs, ?_,
    hFD.trans (hDG.trans hGE), ?_, hhit⟩
  · intro i j k hj p hP q hQ
    have hpA := hBA _ hP
    have hqA := hBA _ hQ
    exact mono i p (sub _ hpA) q (sub _ hqA) (sep i j k hj p hpA q hqA)
  · have hg : η / 2 * (W.card : ℝ)^2 ≤ G.card := by linarith
    calc
      _ = t * (c * (η / 2 * (W.card : ℝ)^2)) := by ring
      _ ≤ t * D.card := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hg hc.le).trans count) ht.le
      _ ≤ _ := size

end OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2_H1_R1
