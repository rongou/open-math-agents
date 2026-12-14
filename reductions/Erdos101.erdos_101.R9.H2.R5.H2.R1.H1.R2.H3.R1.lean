import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2

/-! Ordered separation of four vertices after deleting edges containing a forbidden pair. -/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2_H3_R1

open scoped Classical

-- Split the sorted coordinates into balanced blocks. Record the distinct
-- within-block pairs and enumerate the choices of four increasing blocks.
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M N : ℕ, ∀ (α : Type) (V : Finset α) (x : α → ℝ),
    N ≤ V.card → Set.InjOn x (↑V : Set α) →
    ∃ D : Finset (α × α), ∃ c : Fin (M+1) → Fin 5 → ℝ,
      (D.card : ℝ) ≤ ε * (V.card : ℝ)^2 ∧ (∀ p ∈ D, p.1 ≠ p.2) ∧ (∀ j, StrictMono (c j)) ∧
      ∀ A ⊆ V, 4 ≤ A.card → (∀ p ∈ D, ¬ (p.1 ∈ A ∧ p.2 ∈ A)) →
        ∃ j, ∀ i : Fin 4, ∃ v ∈ A, c j i.castSucc < x v ∧ x v < c j i.succ

-- Deleting all edges containing a forbidden pair costs at most one edge
-- per pair in a linear hypergraph.
def H2 : Prop :=
  ∀ (α β : Type) (W : Finset β) (A : β → Finset α) (D : Finset (α × α)),
    (∀ p ∈ D, ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      ¬ (p.1 ∈ A a ∧ p.2 ∈ A a ∧ p.1 ∈ A b ∧ p.2 ∈ A b)) →
    ∃ T ⊆ W, W.card ≤ T.card + D.card ∧
      ∀ w ∈ T, ∀ p ∈ D, ¬ (p.1 ∈ A w ∧ p.2 ∈ A w)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H3 := by
  classical
  intro partition delete δ hδ
  obtain ⟨M,N,hpart⟩ := partition (δ/2) (by positivity)
  let η := δ / 2 / ((M : ℝ) + 1)
  refine ⟨η, by dsimp [η]; positivity, N, ?_⟩
  intro α β V W x I hN hx hfour hpair hdense
  obtain ⟨D,c,hD,hneD,hc,hsep⟩ := hpart α V x hN hx
  let A := fun w => V.filter (I w)
  obtain ⟨T,hTW,hcount,hfree⟩ := delete α β W A D (by
    intro p hp a ha b hb hab h
    obtain ⟨hu,hau⟩ := Finset.mem_filter.mp h.1
    obtain ⟨hv,hav⟩ := Finset.mem_filter.mp h.2.1
    exact hpair _ hu _ hv (hneD p hp) a ha b hb hab
      ⟨hau,hav,(Finset.mem_filter.mp h.2.2.1).2,(Finset.mem_filter.mp h.2.2.2).2⟩)
  let hex := fun w (hw : w ∈ T) =>
    hsep (A w) (Finset.filter_subset ..) (hfour w (hTW hw)) (hfree w hw)
  let f := fun w => if hw : w ∈ T then (hex w hw).choose else 0
  have hcount' : (W.card : ℝ) ≤ T.card + (D.card : ℝ) := by exact_mod_cast hcount
  have hmass : (Finset.univ : Finset (Fin (M+1))).card • (η * (V.card : ℝ)^2)
      ≤ ∑ _w ∈ T, (1 : ℝ) := by
    simp [nsmul_eq_mul, η]
    field_simp
    nlinarith
  obtain ⟨j,_,hj⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := f) (fun w (_ : w ∈ T) => Finset.mem_univ (f w)) Finset.univ_nonempty hmass
  refine ⟨_, (Finset.filter_subset ..).trans hTW, c j, hc j, by simpa using hj, ?_⟩
  intro w hw i
  obtain ⟨hw,hj'⟩ := Finset.mem_filter.mp hw
  have he : (hex w hw).choose = j := by simpa [f, hw] using hj'
  obtain ⟨v,hv,hxv⟩ := (hex w hw).choose_spec i
  exact ⟨v,(Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2, he ▸ hxv⟩

end OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2_H3_R1
