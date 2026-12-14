import OMAStatements.S_arxiv_2405_14299
import Mathlib

-- Lemma 4 and Corollary 5 of arXiv:2405.14299. Walk down the model: start in T_t and repeatedly
-- pick a neighbour in the previous part. The vertex in T_i has neighbours in all earlier parts and
-- the next path vertex, all in distinct parts, which bounds its degree from below.


theorem q1 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ℕ → Set V) (hP : ∀ j k, j ≠ k → Disjoint (P j) (P k)) (w : V) (I : Finset ℕ)
    (z1 : ∀ j ∈ I, ∃ u ∈ P j, G.Adj w u) : I.card ≤ G.degree w := by
  classical
  let f : ℕ → V := fun j => if h : ∃ u ∈ P j, G.Adj w u then h.choose else w
  have hf : ∀ j ∈ I, f j ∈ P j ∧ G.Adj w (f j) := by
    intro j hj
    have h := z1 j hj
    simp only [f, dif_pos h]
    exact h.choose_spec
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact (hf j hj).2
  · intro j hj k hk z9
    by_contra hne
    exact Set.disjoint_left.mp (hP j k hne) (hf j hj).1 (z9 ▸ (hf k hk).1)

theorem q2 (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (T : Fin t → Set V) (ht : 1 ≤ t)
    (hne : ∀ i, (T i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hdom : ∀ i j : Fin t, i < j → ∀ w ∈ T j, ∃ u ∈ T i, G.Adj w u) :
    ∃ v : Fin t → V, Function.Injective v ∧
        (∀ i j : Fin t, j.val = i.val + 1 → G.Adj (v i) (v j)) ∧
        (∀ i : Fin t, i.val + 1 = t → t - 1 ≤ G.degree (v i)) ∧
        (∀ i : Fin t, i.val + 1 < t → i.val + 1 ≤ G.degree (v i)) := by
  classical
  let P : ℕ → Set V := fun n => if h : n < t then T ⟨n, h⟩ else ∅
  have z0 : ∀ (n : ℕ) (h : n < t), P n = T ⟨n, h⟩ := fun n h => by simp only [P, dif_pos h]
  have z4 : ∀ j k, j ≠ k → Disjoint (P j) (P k) := by
    intro j k z9
    by_cases hj : j < t
    · by_cases hk : k < t
      · rw [z0 j hj, z0 k hk]; exact hdisj _ _ (fun h => z9 (by simpa using congrArg Fin.val h))
      · simp only [P, dif_neg hk]; exact Set.disjoint_empty _
    · simp only [P, dif_neg hj]; exact Set.empty_disjoint _
  have z2 : ∀ i j, i < j → j < t → ∀ w ∈ P j, ∃ u ∈ P i, G.Adj w u := by
    intro i j z6 hj w hw
    rw [z0 j hj] at hw
    obtain ⟨u, hu, hadj⟩ := hdom ⟨i, by omega⟩ ⟨j, hj⟩ (by simpa using z6) w hw
    exact ⟨u, by rw [z0 i (by omega)]; exact hu, hadj⟩
  obtain ⟨x0, hx0⟩ := hne ⟨t - 1, by omega⟩
  let z5 : ℕ → V → V := fun k y => if h : ∃ u ∈ P (t - 2 - k), G.Adj y u then h.choose else y
  let g : ℕ → V := fun k => Nat.rec (motive := fun _ => V) x0 z5 k
  have z13 : ∀ k, g (k + 1) = z5 k (g k) := fun k => rfl
  have z8 : ∀ k, k < t → g k ∈ P (t - 1 - k) ∧ (0 < k → G.Adj (g (k - 1)) (g k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
      rw [z0 _ (by omega)]
      exact hx0
    | succ k ih =>
      intro hk
      have z12 := (ih (by omega)).1
      have z1 : ∃ u ∈ P (t - 2 - k), G.Adj (g k) u :=
        z2 (t - 2 - k) (t - 1 - k) (by omega) (by omega) (g k) z12
      have z14 : z5 k (g k) = z1.choose := dif_pos z1
      rw [z13 k, z14]
      refine ⟨?_, fun _ => ?_⟩
      · rw [show t - 1 - (k + 1) = t - 2 - k by omega]; exact z1.choose_spec.1
      · simp only [Nat.add_sub_cancel]; exact z1.choose_spec.2
  let v : Fin t → V := fun i => g (t - 1 - i.val)
  have z3 : ∀ i : Fin t, v i ∈ T i := by
    intro i
    have := (z8 (t - 1 - i.val) (by omega)).1
    rw [show t - 1 - (t - 1 - i.val) = i.val by omega, z0 i.val i.isLt] at this
    exact this
  have z10 : ∀ i : Fin t, v i ∈ P i.val := fun i => by rw [z0 i.val i.isLt]; exact z3 i
  have z7 : ∀ i j : Fin t, j.val = i.val + 1 → G.Adj (v i) (v j) := by
    intro i j z6
    have h := (z8 (t - 1 - i.val) (by omega)).2 (by omega)
    rw [show t - 1 - i.val - 1 = t - 1 - j.val by omega] at h
    exact h.symm
  refine ⟨v, ?_, z7, ?_, ?_⟩
  · intro i j z6
    by_contra hne'
    exact Set.disjoint_left.mp (hdisj i j hne') (z3 i) (z6 ▸ z3 j)
  · intro i hi
    have := q1 G P z4 (v i) (Finset.range (t - 1)) (by
      intro j hj
      have z11 := Finset.mem_range.mp hj
      exact z2 j i.val (by omega) i.isLt (v i) (z10 i))
    simpa using this
  · intro i hi
    have := q1 G P z4 (v i) (insert (i.val + 1) (Finset.range i.val)) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨v ⟨i.val + 1, hi⟩, z10 ⟨i.val + 1, hi⟩, z7 i ⟨i.val + 1, hi⟩ rfl⟩
      · have z11 := Finset.mem_range.mp hj
        exact z2 j i.val z11 i.isLt (v i) (z10 i))
    rw [Finset.card_insert_of_notMem (by simp)] at this
    simpa using this


theorem OMA.solution : type_of% @OMA.S_arxiv_2405_14299.main := by
  intro V _ _ G _
  refine ⟨fun t T ht z2 z0 _ z1 => q2 V G t T ht z2 z0 z1, ?_⟩
  rintro Δ hΔ ⟨T, z2, z0, _, z1⟩
  obtain ⟨v, _, _, hlast, _⟩ := q2 V G (Δ + 2) T (by omega) z2 z0 z1
  have := hlast ⟨Δ + 1, by omega⟩ rfl
  have := hΔ (v ⟨Δ + 1, by omega⟩)
  omega
