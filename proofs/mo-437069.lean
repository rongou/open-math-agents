import OMAStatements.S_mo_437069

open OMA.S_mo_437069

namespace OMA.P_mo_437069

open Finset

lemma exists_pred {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (v w : V) (k : ℕ)
    (hw : G.dist v w = k + 1) : ∃ u, G.Adj u w ∧ G.dist v u = k := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist w v
  rw [SimpleGraph.dist_comm, hw] at hp
  cases p with
  | nil => simp at hp
  | @cons _ u _ h q =>
    refine ⟨u, h.symm, ?_⟩
    simp only [SimpleGraph.Walk.length_cons] at hp
    have h1 : G.dist u v ≤ k := by
      have := SimpleGraph.dist_le q
      omega
    have h2 : G.dist v w ≤ G.dist v u + G.dist u w := hG.dist_triangle
    have h3 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
    rw [SimpleGraph.dist_comm] at h1
    omega

lemma sphere_step {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (d : ℕ) (hd : G.IsRegularOfDegree d) (v : V) (k : ℕ) :
    (univ.filter (fun w => G.dist v w = k + 1)).card ≤
      (if k = 0 then d else d - 1) * (univ.filter (fun w => G.dist v w = k)).card := by
  classical
  let f : V → V := fun w =>
    if h : G.dist v w = k + 1 then Classical.choose (exists_pred G hG v w k h) else w
  have hf : ∀ w, G.dist v w = k + 1 → G.Adj (f w) w ∧ G.dist v (f w) = k := by
    intro w hw
    simp only [f, dif_pos hw]
    exact Classical.choose_spec (exists_pred G hG v w k hw)
  apply Finset.card_le_mul_card_image_of_maps_to
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact (hf w hw).2
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    split_ifs with hk
    · rw [← hd u]
      apply card_le_card
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [SimpleGraph.mem_neighborFinset]
      have := (hf w hw.1).1
      rw [hw.2] at this
      exact this
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨u', hu'1, hu'2⟩ := exists_pred G hG v u k' hu
      have hmem : u' ∈ G.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]; exact hu'1.symm
      rw [← hd u, ← G.card_neighborFinset_eq_degree, ← card_erase_of_mem hmem]
      apply card_le_card
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [mem_erase, SimpleGraph.mem_neighborFinset]
      have := (hf w hw.1).1
      rw [hw.2] at this
      refine ⟨?_, this⟩
      rintro rfl
      omega

lemma sphere_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (d : ℕ) (hd : G.IsRegularOfDegree d) (v : V) (k : ℕ) :
    (univ.filter (fun w => G.dist v w = k + 1)).card ≤ d * (d - 1) ^ k := by
  induction k with
  | zero =>
    have h := sphere_step G hG d hd v 0
    have h0 : (univ.filter (fun w => G.dist v w = 0)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      rw [hG.dist_eq_zero_iff] at ha hb
      rw [← ha, ← hb]
    simp only at h
    simp only [pow_zero, mul_one]
    calc _ ≤ _ := h
      _ ≤ d * 1 := Nat.mul_le_mul_left d h0
      _ = d := mul_one d
  | succ k ih =>
    have h := sphere_step G hG d hd v (k + 1)
    simp only [if_neg (Nat.succ_ne_zero k)] at h
    calc _ ≤ _ := h
      _ ≤ (d - 1) * (d * (d - 1) ^ k) := Nat.mul_le_mul_left _ ih
      _ = d * (d - 1) ^ (k + 1) := by ring

lemma ball_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (d : ℕ) (hd : G.IsRegularOfDegree d) (v : V) (r : ℕ) :
    (reachedVertices G v r).card ≤ 1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i := by
  classical
  have hsub : reachedVertices G v r ⊆
      (range (r + 1)).biUnion (fun k => univ.filter (fun w => G.dist v w = k)) := by
    intro w hw
    simp only [reachedVertices, mem_filter, mem_univ, true_and] at hw
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    exact ⟨G.dist v w, by omega, rfl⟩
  have h0 : (univ.filter (fun w => G.dist v w = 0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    rw [hG.dist_eq_zero_iff] at ha hb
    rw [← ha, ← hb]
  calc (reachedVertices G v r).card
      ≤ ((range (r + 1)).biUnion (fun k => univ.filter (fun w => G.dist v w = k))).card :=
        card_le_card hsub
    _ ≤ ∑ k ∈ range (r + 1), (univ.filter (fun w => G.dist v w = k)).card := card_biUnion_le
    _ = ∑ k ∈ range r, (univ.filter (fun w => G.dist v w = k + 1)).card
          + (univ.filter (fun w => G.dist v w = 0)).card := sum_range_succ' _ _
    _ ≤ ∑ k ∈ range r, d * (d - 1) ^ k + 1 := by
        gcongr with k hk
        exact sphere_bound G hG d hd v k
    _ = 1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i := by rw [mul_sum]; ring

lemma geom_bound (l : ℕ) (hl : 2 ≤ l) (r : ℕ) :
    1 + (l + 1) * ∑ i ∈ Finset.range r, l ^ i ≤ 3 * l ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ]
    have : 4 * l ^ r ≤ 2 * l * l ^ r := by
      have := Nat.mul_le_mul_right (l ^ r) (show 4 ≤ 2 * l by omega)
      linarith
    nlinarith

end OMA.P_mo_437069

theorem OMA.solution : type_of% @OMA.S_mo_437069.main := by
  intro V _ G _ hG d hd v r
  have hball := OMA.P_mo_437069.ball_bound G hG d hd v r
  refine ⟨hball, ?_⟩
  intro l M p hl hdl hlr hcard
  subst hdl
  have hB : (reachedVertices G v r).card ≤ 3 * M := by
    have h1 := OMA.P_mo_437069.geom_bound l hl r
    simp only [Nat.add_sub_cancel] at hball
    have h2 : 3 * l ^ r ≤ 3 * M := Nat.mul_le_mul_left 3 hlr
    omega
  have : Nonempty V := hG.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [hcard] at hpos ⊢
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hpos
    · exact h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hpos
    · exact h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hBr : ((reachedVertices G v r).card : ℝ) ≤ 3 * M := by exact_mod_cast hB
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) ≤ M * p := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hBr this]
