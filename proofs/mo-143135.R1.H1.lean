import OMAReductions.R_mo_143135_R1

/-!
# Step H1 of the reduction R1 for mo-143135

Credit: @bigdegenenergy

If the word-metric balls of the Cayley graph grow slowly, then the balls `B (n+1)` along the
radii given by slow growth form a Følner sequence, and `1` is a star center of each of them.
-/

open OMA.S_mo_143135

namespace MO143135H1

lemma adj_cases {G : Type} [Group G] (S : Finset G) {g h : G} (hgh : (cayley S).Adj g h) :
    ∃ s ∈ S, h = g * s ∨ h = g * s⁻¹ := by
  unfold cayley at hgh
  rw [SimpleGraph.fromRel_adj] at hgh
  rcases hgh.2 with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
  · exact ⟨s, hs, Or.inl e⟩
  · exact ⟨s, hs, Or.inr (by rw [e]; group)⟩

lemma adj_of_mul {G : Type} [Group G] (S : Finset G) (g s : G) (hs : s ∈ S) (h1 : g ≠ g * s) :
    (cayley S).Adj g (g * s) := by
  unfold cayley
  rw [SimpleGraph.fromRel_adj]
  exact ⟨h1, Or.inl ⟨s, hs, rfl⟩⟩

lemma reach {G : Type} [Group G] (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    (cayley S).Reachable 1 g := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  have key : ∀ x : G, (cayley S).Reachable x (x * g) := by
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      intro x
      by_cases h : s = 1
      · subst h
        rw [mul_one]
      · have hne : x ≠ x * s := fun e => h (mul_left_cancel (a := x) (by rw [mul_one]; exact e.symm))
        exact (adj_of_mul S x s hs hne).reachable
    | one =>
      intro x
      rw [mul_one]
    | mul a b _ _ ha hb =>
      intro x
      rw [← mul_assoc]
      exact (ha x).trans (hb (x * a))
    | inv a _ ha =>
      intro x
      have := ha (x * a⁻¹)
      rw [inv_mul_cancel_right] at this
      exact this.symm
  simpa using key 1

lemma walk_step {G : Type} [Group G] (S : Finset G) :
    ∀ (m : ℕ) {u v : G} (w : (cayley S).Walk u v), w.length = m + 1 →
      ∃ h, (cayley S).Adj u h ∧ (cayley S).dist h v ≤ m := by
  intro m u v w hw
  cases w with
  | nil => simp at hw
  | cons hadj p =>
    refine ⟨_, hadj, ?_⟩
    have : p.length = m := by simpa using hw
    rw [← this]
    exact SimpleGraph.dist_le p

lemma ball_step {G : Type} [Group G] (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (n : ℕ) (g : G) (hg : (cayley S).dist 1 g ≤ n + 1) :
    (cayley S).dist 1 g ≤ n ∨ ∃ h, (cayley S).dist 1 h ≤ n ∧ (cayley S).Adj h g := by
  by_cases h : (cayley S).dist 1 g ≤ n
  · exact Or.inl h
  · right
    obtain ⟨w, hw⟩ := (reach S hS g).exists_walk_length_eq_dist
    have hlen : w.reverse.length = n + 1 := by
      rw [SimpleGraph.Walk.length_reverse, hw]; omega
    obtain ⟨h', hadj, hd⟩ := walk_step S n w.reverse hlen
    refine ⟨h', ?_, hadj.symm⟩
    rw [SimpleGraph.dist_comm]
    exact hd

lemma ball_finite {G : Type} [Group G] (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (n : ℕ) : {g : G | (cayley S).dist 1 g ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (1 : G)).subset
    intro g hg
    have h0 : (cayley S).dist 1 g = 0 := Nat.le_zero.mp hg
    have := (SimpleGraph.Reachable.dist_eq_zero_iff (reach S hS g)).mp h0
    rw [Set.mem_singleton_iff]
    exact this.symm
  | succ n ih =>
    have hfin : Set.Finite (⋃ h ∈ {g : G | (cayley S).dist 1 g ≤ n},
        ((fun s => h * s) '' (S : Set G) ∪ (fun s => h * s⁻¹) '' (S : Set G))) :=
      ih.biUnion (fun h _ => ((S.finite_toSet.image _).union (S.finite_toSet.image _)))
    apply (ih.union hfin).subset
    intro g hg
    rcases ball_step S hS n g hg with h | ⟨h, hh, hadj⟩
    · exact Or.inl h
    · right
      simp only [Set.mem_iUnion]
      refine ⟨h, hh, ?_⟩
      obtain ⟨s, hs, e | e⟩ := adj_cases S hadj
      · left; exact ⟨s, hs, e.symm⟩
      · right; exact ⟨s, hs, e.symm⟩

end MO143135H1

open MO143135H1 in
theorem OMA.solution : OMA.R_mo_143135_R1.H1 := by
  classical
  intro G _ S hS hSG
  haveI : Nonempty G := ⟨1⟩
  have hconn : (cayley S).Connected :=
    ⟨fun u v => (reach S hS u).symm.trans (reach S hS v)⟩
  choose n hn hle using fun k : ℕ => hSG (1 / ((k : ℝ) + 1)) (by positivity) 0
  have hmem : ∀ (k : ℕ) (y : G),
      y ∈ (ball_finite S hS (n k + 1)).toFinset ↔ (cayley S).dist 1 y ≤ n k + 1 := by
    intro k y
    simp
  refine ⟨fun k => (ball_finite S hS (n k + 1)).toFinset, ⟨?_, ?_⟩, ?_⟩
  · intro k
    exact ⟨1, (hmem k 1).2 (by simp)⟩
  · have hup : ∀ k : ℕ,
        ((boundary S (ball_finite S hS (n k + 1)).toFinset).ncard : ℝ) /
          ((ball_finite S hS (n k + 1)).toFinset.card : ℕ) ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hcard : ((ball_finite S hS (n k + 1)).toFinset.card : ℕ) =
          {g : G | (cayley S).dist 1 g ≤ n k + 1}.ncard :=
        (Set.ncard_eq_toFinset_card _ (ball_finite S hS (n k + 1))).symm
      rw [hcard]
      have hsub : {g : G | (cayley S).dist 1 g ≤ n k} ⊆ {g : G | (cayley S).dist 1 g ≤ n k + 1} :=
        fun g hg => Nat.le_succ_of_le hg
      have hbsub : boundary S (ball_finite S hS (n k + 1)).toFinset ⊆
          {g : G | (cayley S).dist 1 g ≤ n k + 1} \ {g : G | (cayley S).dist 1 g ≤ n k} := by
        intro g hg
        obtain ⟨hgF, h, hadj, hhF⟩ := hg
        have hg1 : (cayley S).dist 1 g ≤ n k + 1 := (hmem k g).1 hgF
        have hh1 : ¬ (cayley S).dist 1 h ≤ n k + 1 := fun e => hhF ((hmem k h).2 e)
        refine ⟨hg1, fun hg0 => hh1 ?_⟩
        have hg0' : (cayley S).dist 1 g ≤ n k := hg0
        have h1 : (cayley S).dist g h = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have := hconn.dist_triangle (u := 1) (v := g) (w := h)
        omega
      have hfin1 := ball_finite S hS (n k + 1)
      have hfin0 := ball_finite S hS (n k)
      have hbd : (boundary S (ball_finite S hS (n k + 1)).toFinset).ncard ≤
          {g : G | (cayley S).dist 1 g ≤ n k + 1}.ncard -
            {g : G | (cayley S).dist 1 g ≤ n k}.ncard := by
        rw [← Set.ncard_sdiff hsub hfin0]
        exact Set.ncard_le_ncard hbsub (hfin1.subset Set.diff_subset)
      have hle0 : {g : G | (cayley S).dist 1 g ≤ n k}.ncard ≤
          {g : G | (cayley S).dist 1 g ≤ n k + 1}.ncard := Set.ncard_le_ncard hsub hfin1
      have hpos : 0 < {g : G | (cayley S).dist 1 g ≤ n k + 1}.ncard := by
        apply (Set.ncard_pos hfin1).2
        exact ⟨1, by simp⟩
      have hbdR : ((boundary S (ball_finite S hS (n k + 1)).toFinset).ncard : ℝ) ≤
          ({g : G | (cayley S).dist 1 g ≤ n k + 1}.ncard : ℝ) -
            ({g : G | (cayley S).dist 1 g ≤ n k}.ncard : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).2 hbd
        rwa [Nat.cast_sub hle0] at this
      have hk := hle k
      have hε : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
      have hle0R : ({g : G | (cayley S).dist 1 g ≤ n k}.ncard : ℝ) ≤
          ({g : G | (cayley S).dist 1 g ≤ n k + 1}.ncard : ℝ) := Nat.cast_le.2 hle0
      have hposR : (0 : ℝ) < ({g : G | (cayley S).dist 1 g ≤ n k + 1}.ncard : ℝ) :=
        Nat.cast_pos.2 hpos
      rw [div_le_iff₀ hposR]
      nlinarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => ?_) hup
    positivity
  · intro k
    refine ⟨1, (hmem k 1).2 (by simp), ?_⟩
    intro y hy
    have hy1 : (cayley S).dist 1 y ≤ n k + 1 := (hmem k y).1 hy
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist y 1
    refine ⟨w, hw, ?_⟩
    intro v hv
    rw [hmem]
    have h1 := SimpleGraph.dist_le (w.dropUntil v hv)
    have h2 := SimpleGraph.Walk.length_dropUntil_le_length w hv
    have h3 : (cayley S).dist 1 v = (cayley S).dist v 1 := SimpleGraph.dist_comm
    have h4 : (cayley S).dist 1 y = (cayley S).dist y 1 := SimpleGraph.dist_comm
    omega
