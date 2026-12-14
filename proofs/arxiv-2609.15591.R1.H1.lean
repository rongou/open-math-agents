import OMAReductions.R_arxiv_2609_15591_R1

-- Step H1 of reduction arxiv-2609.15591.R1 (reductions/arxiv-2609.15591.R1.lean)
-- Credit: @julianibarz

namespace OMA_arxiv_2609_15591_R1_H1


open OMA.S_arxiv_2609_15591

section MatchingPoly

variable {V : Type} [Fintype V] [DecidableEq V]

def q9 (G : SimpleGraph V) (S : Finset V) (π : Equiv.Perm V) : Prop :=
  (∀ v, π (π v) = v) ∧ (∀ v, v ∉ S → π v = v) ∧ (∀ v, π v = v ∨ G.Adj (π v) v)

instance instDecidableIsMatchingOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (π : Equiv.Perm V) : Decidable (q9 G S π) := by
  unfold q9
  infer_instance

noncomputable def q1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Polynomial ℝ :=
  ∑ π ∈ Finset.univ.filter (q9 G S),
    ((Equiv.Perm.sign π : ℤ) : ℝ) • Polynomial.X ^ (S.filter (fun v => π v = v)).card

lemma q30 (G : SimpleGraph V) [DecidableRel G.Adj] :
    q1 G ∅ = 1 := by
  unfold q1
  have hfilt : Finset.univ.filter (q9 G ∅) = {1} := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      ext v
      exact h.2.1 v (Finset.notMem_empty v)
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ => Or.inl rfl⟩
  rw [hfilt, Finset.sum_singleton]
  simp

lemma q35 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) (hu : u ∈ S) :
    q1 G S =
      Polynomial.X * q1 G (S.erase u) -
      ∑ v ∈ S.filter (G.Adj u), q1 G ((S.erase u).erase v) := by
  classical
  unfold q1
  set M := Finset.univ.filter (q9 G S)
  have hsplit :
      ∑ π ∈ M, ((Equiv.Perm.sign π : ℤ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ (S.filter (fun w => π w = w)).card =
      (∑ π ∈ M.filter (fun π => π u = u),
        ((Equiv.Perm.sign π : ℤ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ (S.filter (fun w => π w = w)).card) +
      (∑ π ∈ M.filter (fun π => π u ≠ u),
        ((Equiv.Perm.sign π : ℤ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ (S.filter (fun w => π w = w)).card) := by
    exact (Finset.sum_filter_add_sum_filter_not M (fun π => π u = u) _).symm
  rw [hsplit]
  -- Part 1: π u = u corresponds to q9 G (S.erase u)
  have h1 :
      ∑ π ∈ M.filter (fun π => π u = u),
        ((Equiv.Perm.sign π : ℤ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ (S.filter (fun w => π w = w)).card =
      Polynomial.X * ∑ π ∈ Finset.univ.filter (q9 G (S.erase u)),
        ((Equiv.Perm.sign π : ℤ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ ((S.erase u).filter (fun w => π w = w)).card := by
    rw [Finset.mul_sum]
    have hset : M.filter (fun π => π u = u) = Finset.univ.filter (q9 G (S.erase u)) := by
      ext π
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, q9, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hinv, hout, hadj⟩, hfix⟩
        refine ⟨hinv, ?_, hadj⟩
        intro w hw
        by_cases hwu : w = u
        · subst hwu; exact hfix
        · exact hout w (fun h => hw ⟨hwu, h⟩)
      · rintro ⟨hinv, hout, hadj⟩
        refine ⟨⟨hinv, ?_, hadj⟩, hout u (fun h => h.1 rfl)⟩
        intro w hw
        exact hout w (fun h => hw h.2)
    rw [hset]
    apply Finset.sum_congr rfl
    intro π hπ
    have hfix : π u = u := by
      rw [Finset.mem_filter] at hπ
      exact hπ.2.2.1 u (Finset.notMem_erase u S)
    have hcard : (S.filter (fun w => π w = w)).card =
        ((S.erase u).filter (fun w => π w = w)).card + 1 := by
      have : S.filter (fun w => π w = w) = insert u ((S.erase u).filter (fun w => π w = w)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hwS, hwf⟩
          by_cases hwu : w = u
          · exact Or.inl hwu
          · exact Or.inr ⟨⟨hwu, hwS⟩, hwf⟩
        · rintro (rfl | ⟨⟨_, hwS⟩, hwf⟩)
          · exact ⟨hu, hfix⟩
          · exact ⟨hwS, hwf⟩
      rw [this, Finset.card_insert_of_notMem]
      simp
    rw [hcard, pow_succ', mul_smul_comm]
  -- Part 2: π u ≠ u partitioned by v = π u ∈ S.filter (G.Adj u)
  have h2 :
      ∑ π ∈ M.filter (fun π => π u ≠ u),
        ((Equiv.Perm.sign π : ℤ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ (S.filter (fun w => π w = w)).card =
      - ∑ v ∈ S.filter (G.Adj u),
          ∑ π ∈ Finset.univ.filter (q9 G ((S.erase u).erase v)),
            ((Equiv.Perm.sign π : ℤ) : ℝ) •
              (Polynomial.X : Polynomial ℝ) ^ (((S.erase u).erase v).filter (fun w => π w = w)).card := by
    rw [← Finset.sum_neg_distrib]
    have hfiber :
        ∑ π ∈ M.filter (fun π => π u ≠ u),
          ((Equiv.Perm.sign π : ℤ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ (S.filter (fun w => π w = w)).card =
        ∑ v ∈ S.filter (G.Adj u),
          ∑ π ∈ (M.filter (fun π => π u ≠ u)).filter (fun π => π u = v),
            ((Equiv.Perm.sign π : ℤ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ (S.filter (fun w => π w = w)).card := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro π hπ
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, q9] at hπ ⊢
      rcases hπ with ⟨⟨hinv, hout, hadj⟩, hne⟩
      have hadju : G.Adj (π u) u := (hadj u).resolve_left hne
      have hvS : π u ∈ S := by
        by_contra hnot
        have := hout (π u) hnot
        rw [hinv u] at this
        exact hne this.symm
      exact ⟨hvS, hadju.symm⟩
    rw [hfiber]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [Finset.mem_filter] at hv
    rcases hv with ⟨hvS, huv⟩
    have hne_uv : u ≠ v := G.ne_of_adj huv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun π _ => π * Equiv.swap u v) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, q9] at hπ ⊢
      rcases hπ with ⟨⟨⟨hinv, hout, hadj⟩, _⟩, hπu⟩
      have hπv : π v = u := by rw [← hπu, hinv]
      refine ⟨?_, ?_, ?_⟩
      · intro w
        by_cases hwu : w = u
        · subst hwu; simp [Equiv.swap_apply_left, hπv]
        · by_cases hwv : w = v
          · subst hwv; simp [Equiv.swap_apply_right, hπu]
          · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv]
            have h1 : π w ≠ u := fun h => hwv (π.injective (h.trans hπv.symm))
            have h2 : π w ≠ v := fun h => hwu (π.injective (h.trans hπu.symm))
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hinv]
      · intro w hw
        simp only [Finset.mem_erase, not_and] at hw
        by_cases hwv : w = v
        · subst hwv; simp [Equiv.swap_apply_right, hπu]
        · by_cases hwu : w = u
          · subst hwu; simp [Equiv.swap_apply_left, hπv]
          · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv]
            exact hout w (fun h => hw hwv hwu h)
      · intro w
        by_cases hwu : w = u
        · subst hwu; left; simp [Equiv.swap_apply_left, hπv]
        · by_cases hwv : w = v
          · subst hwv; left; simp [Equiv.swap_apply_right, hπu]
          · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv]
            exact hadj w
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, q9] at hτ
      rcases hτ with ⟨hinv, hout, hadj⟩
      have hτu : τ u = u := hout u (by simp)
      have hτv : τ v = v := hout v (by simp)
      refine ⟨τ * Equiv.swap u v, ?_, by simp [mul_assoc]⟩
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, q9]
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro w
        by_cases hwu : w = u
        · subst hwu; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hτv, hτu]
        · by_cases hwv : w = v
          · subst hwv; simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hτv, hτu]
          · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv]
            have h1 : τ w ≠ u := fun h => hwu (τ.injective (h.trans hτu.symm))
            have h2 : τ w ≠ v := fun h => hwv (τ.injective (h.trans hτv.symm))
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hinv]
      · intro w hw
        have hwu : w ≠ u := fun h => hw (h ▸ hu)
        have hwv : w ≠ v := fun h => hw (h ▸ hvS)
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv]
        exact hout w (by simp [hw, hwv, hwu])
      · intro w
        by_cases hwu : w = u
        · subst hwu; right; simp [Equiv.swap_apply_left, hτv, huv.symm]
        · by_cases hwv : w = v
          · subst hwv; right; simp [Equiv.swap_apply_right, hτu, huv]
          · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv]
            exact hadj w
      · simp [Equiv.swap_apply_left, hτv, hne_uv.symm]
      · simp [Equiv.swap_apply_left, hτv]
    · intro π hπ
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, q9] at hπ
      rcases hπ with ⟨⟨⟨hinv, _, _⟩, _⟩, hπu⟩
      have hπv : π v = u := by rw [← hπu, hinv]
      have hsign : (Equiv.Perm.sign (π * Equiv.swap u v) : ℤ) = -(Equiv.Perm.sign π : ℤ) := by
        rw [map_mul, Equiv.Perm.sign_swap hne_uv]
        simp
      have hcard : (S.filter (fun w => π w = w)).card =
          (((S.erase u).erase v).filter (fun w => (π * Equiv.swap u v) w = w)).card := by
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hwS, hwf⟩
          have hwu : w ≠ u := fun h => by subst h; exact hne_uv (hwf.symm.trans hπu)
          have hwv : w ≠ v := fun h => by subst h; exact hne_uv (hπv.symm.trans hwf)
          exact ⟨⟨hwv, hwu, hwS⟩, by simp [Equiv.swap_apply_of_ne_of_ne hwu hwv, hwf]⟩
        · rintro ⟨⟨hwv, hwu, hwS⟩, hwf⟩
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv] at hwf
          exact ⟨hwS, hwf⟩
      rw [hsign, Int.cast_neg, neg_smul, neg_neg, hcard]
  rw [h1, h2, sub_eq_add_neg]

lemma q79 (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) (x : ℝ) (hx : 2 * Real.sqrt ((d : ℝ) - 1) < x) :
    ∀ n : ℕ, ∀ S : Finset V, S.card ≤ n →
      0 < (q1 G S).eval x ∧
      ∀ w ∈ S, (S.filter (G.Adj w)).card ≤ d - 1 →
        Real.sqrt ((d : ℝ) - 1) * (q1 G (S.erase w)).eval x <
          (q1 G S).eval x := by
  have hα_pos : 0 < Real.sqrt ((d : ℝ) - 1) := by
    apply Real.sqrt_pos.mpr
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα_sq : Real.sqrt ((d : ℝ) - 1) * Real.sqrt ((d : ℝ) - 1) = (d : ℝ) - 1 := by
    apply Real.mul_self_sqrt
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  intro n
  induction n with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe
    rw [q30, Polynomial.eval_one]
    exact ⟨zero_lt_one, fun _ hw => (Finset.notMem_empty _ hw).elim⟩
  | succ k ih =>
    intro S hS
    have hstep2 : ∀ w ∈ S, (S.filter (G.Adj w)).card ≤ d - 1 →
        Real.sqrt ((d : ℝ) - 1) * (q1 G (S.erase w)).eval x <
          (q1 G S).eval x := by
      intro w hw hdw
      have hcard_er : (S.erase w).card ≤ k := by
        have := Finset.card_erase_of_mem hw
        omega
      have ih_er := ih (S.erase w) hcard_er
      have hrec := q35 G S w hw
      have heval : (q1 G S).eval x =
          x * (q1 G (S.erase w)).eval x -
          ∑ v ∈ S.filter (G.Adj w), (q1 G ((S.erase w).erase v)).eval x := by
        rw [hrec]
        simp [Polynomial.eval_finsetSum]
      rw [heval]
      have hsum_le :
          ∑ v ∈ S.filter (G.Adj w), (q1 G ((S.erase w).erase v)).eval x ≤
          ((S.filter (G.Adj w)).card : ℝ) *
            ((q1 G (S.erase w)).eval x / Real.sqrt ((d : ℝ) - 1)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro v hv
        simp only [Finset.mem_filter] at hv
        have hv_er : v ∈ S.erase w := Finset.mem_erase.mpr ⟨(G.ne_of_adj hv.2).symm, hv.1⟩
        have hdv : ((S.erase w).filter (G.Adj v)).card ≤ d - 1 := by
          have hsub : (S.erase w).filter (G.Adj v) ⊆ (G.neighborFinset v).erase w := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz ⊢
            exact ⟨hz.1.1, hz.2⟩
          have hle1 := Finset.card_le_card hsub
          have hw_nb : w ∈ G.neighborFinset v := by
            rw [SimpleGraph.mem_neighborFinset]
            exact hv.2.symm
          rw [Finset.card_erase_of_mem hw_nb, SimpleGraph.card_neighborFinset_eq_degree] at hle1
          have := hdeg v
          omega
        have hlt := ih_er.2 v hv_er hdv
        rw [le_div_iff₀ hα_pos, mul_comm]
        exact le_of_lt hlt
      have hcard_cast : ((S.filter (G.Adj w)).card : ℝ) ≤ (d : ℝ) - 1 := by
        have h1 : ((S.filter (G.Adj w)).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hdw
        have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        linarith
      have hdiv_nonneg : 0 ≤ (q1 G (S.erase w)).eval x / Real.sqrt ((d : ℝ) - 1) :=
        div_nonneg (le_of_lt ih_er.1) (le_of_lt hα_pos)
      have hsum_le2 :
          ∑ v ∈ S.filter (G.Adj w), (q1 G ((S.erase w).erase v)).eval x ≤
          Real.sqrt ((d : ℝ) - 1) * (q1 G (S.erase w)).eval x := by
        calc ∑ v ∈ S.filter (G.Adj w), (q1 G ((S.erase w).erase v)).eval x
            ≤ ((S.filter (G.Adj w)).card : ℝ) *
                ((q1 G (S.erase w)).eval x / Real.sqrt ((d : ℝ) - 1)) := hsum_le
          _ ≤ ((d : ℝ) - 1) *
                ((q1 G (S.erase w)).eval x / Real.sqrt ((d : ℝ) - 1)) := by
              exact mul_le_mul_of_nonneg_right hcard_cast hdiv_nonneg
          _ = Real.sqrt ((d : ℝ) - 1) * (q1 G (S.erase w)).eval x := by
              have hne : Real.sqrt ((d : ℝ) - 1) ≠ 0 := ne_of_gt hα_pos
              field_simp [hne]
              nlinarith [hα_sq]
      have hmul : 2 * Real.sqrt ((d : ℝ) - 1) * (q1 G (S.erase w)).eval x <
          x * (q1 G (S.erase w)).eval x :=
        mul_lt_mul_of_pos_right hx ih_er.1
      linarith
    refine ⟨?_, hstep2⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · rw [q30, Polynomial.eval_one]; exact zero_lt_one
    · have hcard_er : (S.erase u).card ≤ k := by
        have := Finset.card_erase_of_mem hu
        omega
      have ih_er := ih (S.erase u) hcard_er
      have hrec := q35 G S u hu
      have heval : (q1 G S).eval x =
          x * (q1 G (S.erase u)).eval x -
          ∑ v ∈ S.filter (G.Adj u), (q1 G ((S.erase u).erase v)).eval x := by
        rw [hrec]
        simp [Polynomial.eval_finsetSum]
      rw [heval]
      have hsum_le :
          ∑ v ∈ S.filter (G.Adj u), (q1 G ((S.erase u).erase v)).eval x ≤
          ((S.filter (G.Adj u)).card : ℝ) *
            ((q1 G (S.erase u)).eval x / Real.sqrt ((d : ℝ) - 1)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro v hv
        simp only [Finset.mem_filter] at hv
        have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨(G.ne_of_adj hv.2).symm, hv.1⟩
        have hdv : ((S.erase u).filter (G.Adj v)).card ≤ d - 1 := by
          have hsub : (S.erase u).filter (G.Adj v) ⊆ (G.neighborFinset v).erase u := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz ⊢
            exact ⟨hz.1.1, hz.2⟩
          have hle1 := Finset.card_le_card hsub
          have hu_nb : u ∈ G.neighborFinset v := by
            rw [SimpleGraph.mem_neighborFinset]
            exact hv.2.symm
          rw [Finset.card_erase_of_mem hu_nb, SimpleGraph.card_neighborFinset_eq_degree] at hle1
          have := hdeg v
          omega
        have hlt := ih_er.2 v hv_er hdv
        rw [le_div_iff₀ hα_pos, mul_comm]
        exact le_of_lt hlt
      have hdu : (S.filter (G.Adj u)).card ≤ d := by
        have hsub : S.filter (G.Adj u) ⊆ G.neighborFinset u := by
          intro v hv
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv ⊢
          exact hv.2
        calc (S.filter (G.Adj u)).card ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
          _ = G.degree u := SimpleGraph.card_neighborFinset_eq_degree G u
          _ ≤ d := hdeg u
      have hcard_cast : ((S.filter (G.Adj u)).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdu
      have hdiv_nonneg : 0 ≤ (q1 G (S.erase u)).eval x / Real.sqrt ((d : ℝ) - 1) :=
        div_nonneg (le_of_lt ih_er.1) (le_of_lt hα_pos)
      have hd_le : (d : ℝ) / Real.sqrt ((d : ℝ) - 1) ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
        rw [div_le_iff₀ hα_pos]
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith [hα_sq]
      have hsum_le2 :
          ∑ v ∈ S.filter (G.Adj u), (q1 G ((S.erase u).erase v)).eval x ≤
          2 * Real.sqrt ((d : ℝ) - 1) * (q1 G (S.erase u)).eval x := by
        calc ∑ v ∈ S.filter (G.Adj u), (q1 G ((S.erase u).erase v)).eval x
            ≤ ((S.filter (G.Adj u)).card : ℝ) *
                ((q1 G (S.erase u)).eval x / Real.sqrt ((d : ℝ) - 1)) := hsum_le
          _ ≤ (d : ℝ) *
                ((q1 G (S.erase u)).eval x / Real.sqrt ((d : ℝ) - 1)) := by
              exact mul_le_mul_of_nonneg_right hcard_cast hdiv_nonneg
          _ = ((d : ℝ) / Real.sqrt ((d : ℝ) - 1)) * (q1 G (S.erase u)).eval x := by
              ring
          _ ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (q1 G (S.erase u)).eval x := by
              exact mul_le_mul_of_nonneg_right hd_le (le_of_lt ih_er.1)
      have hmul : 2 * Real.sqrt ((d : ℝ) - 1) * (q1 G (S.erase u)).eval x <
          x * (q1 G (S.erase u)).eval x :=
        mul_lt_mul_of_pos_right hx ih_er.1
      linarith

lemma q84 (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) (x : ℝ) (hx : 2 * Real.sqrt ((d : ℝ) - 1) < x) :
    0 < (q1 G Finset.univ).eval x :=
  (q79 G d hd hdeg x hx (Fintype.card V) Finset.univ (le_refl _)).1

def q2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : V ≃ Fin (Fintype.card V)) : Finset (V × V) :=
  Finset.univ.filter (fun p => G.Adj p.1 p.2 ∧ idx p.1 < idx p.2)

def q4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : V ≃ Fin (Fintype.card V)) (s : q2 G idx → Bool) : V → V → ℝ :=
  fun u v =>
    if h : (u, v) ∈ q2 G idx then
      if s ⟨(u, v), h⟩ then 1 else -1
    else if h' : (v, u) ∈ q2 G idx then
      if s ⟨(v, u), h'⟩ then 1 else -1
    else 1

lemma q31 (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : V ≃ Fin (Fintype.card V)) (s : q2 G idx → Bool) :
    IsSigning G (q4 G idx s) := by
  constructor
  · intro u v
    unfold q4
    by_cases h : (u, v) ∈ q2 G idx
    · have h' : (v, u) ∉ q2 G idx := by
        simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        intro ⟨_, hlt⟩
        exact lt_asymm h.2 hlt
      simp [h, h']
    · by_cases h' : (v, u) ∈ q2 G idx
      · simp [h, h']
      · simp [h, h']
  · intro u v _
    unfold q4
    split_ifs <;> simp

lemma q66 (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : V ≃ Fin (Fintype.card V)) (s : q2 G idx → Bool)
    (e₀ : q2 G idx) (u v : V) :
    q4 G idx (Function.update s e₀ (!s e₀)) u v =
      if (u = e₀.1.1 ∧ v = e₀.1.2) ∨ (u = e₀.1.2 ∧ v = e₀.1.1) then
        - q4 G idx s u v
      else
        q4 G idx s u v := by
  have he₀ := e₀.2
  simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and] at he₀
  unfold q4
  by_cases h1 : (u, v) ∈ q2 G idx
  · have h2 : (v, u) ∉ q2 G idx := by
      simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
      intro ⟨_, hlt⟩; exact lt_asymm h1.2 hlt
    simp only [h1, dite_true]
    by_cases heq : (⟨(u, v), h1⟩ : q2 G idx) = e₀
    · have hpair : u = e₀.1.1 ∧ v = e₀.1.2 := by
        have := congrArg Subtype.val heq
        exact Prod.mk.inj this
      rw [if_pos (Or.inl hpair), heq, Function.update_self]
      cases s e₀ <;> simp
    · have hnot : ¬ ((u = e₀.1.1 ∧ v = e₀.1.2) ∨ (u = e₀.1.2 ∧ v = e₀.1.1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact heq rfl
        · exact h2 e₀.2
      rw [if_neg hnot, Function.update_of_ne heq]
  · simp only [h1, dite_false]
    by_cases h2 : (v, u) ∈ q2 G idx
    · simp only [h2, dite_true]
      by_cases heq : (⟨(v, u), h2⟩ : q2 G idx) = e₀
      · have hpair : u = e₀.1.2 ∧ v = e₀.1.1 := by
          have := congrArg Subtype.val heq
          exact ⟨(Prod.mk.inj this).2, (Prod.mk.inj this).1⟩
        rw [if_pos (Or.inr hpair), heq, Function.update_self]
        cases s e₀ <;> simp
      · have hnot : ¬ ((u = e₀.1.1 ∧ v = e₀.1.2) ∨ (u = e₀.1.2 ∧ v = e₀.1.1)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact h1 e₀.2
          · exact heq rfl
        rw [if_neg hnot, Function.update_of_ne heq]
    · simp only [h2, dite_false]
      have hnot : ¬ ((u = e₀.1.1 ∧ v = e₀.1.2) ∨ (u = e₀.1.2 ∧ v = e₀.1.1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 e₀.2
        · exact h2 e₀.2
      rw [if_neg hnot]

lemma q85 (G : SimpleGraph V) [DecidableRel G.Adj]
    (idx : V ≃ Fin (Fintype.card V)) :
    ((1 / (2 : ℝ) ^ (q2 G idx).card) : ℝ) •
      ∑ s : q2 G idx → Bool, (signedAdj G (q4 G idx s)).charpoly =
    q1 G Finset.univ := by
  classical
  have hchar : ∀ s : q2 G idx → Bool,
      (signedAdj G (q4 G idx s)).charpoly =
        ∑ π : Equiv.Perm V, ((Equiv.Perm.sign π : ℤ) : ℝ) •
          ∏ v : V, (signedAdj G (q4 G idx s)).charmatrix (π v) v := by
    intro s
    rw [Matrix.charpoly, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro π _
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  simp_rw [hchar]
  rw [Finset.sum_comm, Finset.smul_sum]
  -- Evaluate each π term
  have hterm : ∀ π : Equiv.Perm V,
      ((1 / (2 : ℝ) ^ (q2 G idx).card) : ℝ) •
        ∑ s : q2 G idx → Bool,
          ((Equiv.Perm.sign π : ℤ) : ℝ) •
            ∏ v : V, (signedAdj G (q4 G idx s)).charmatrix (π v) v =
      if q9 G Finset.univ π then
        ((Equiv.Perm.sign π : ℤ) : ℝ) • Polynomial.X ^ (Finset.univ.filter (fun v => π v = v)).card
      else 0 := by
    intro π
    have hentry : ∀ s v,
        (signedAdj G (q4 G idx s)).charmatrix (π v) v =
          if π v = v then Polynomial.X
          else if G.Adj (π v) v then -Polynomial.C (q4 G idx s (π v) v)
          else 0 := by
      intro s v
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, signedAdj]
      by_cases hv : π v = v
      · simp [hv]
      · simp [hv]
        split_ifs <;> simp
    by_cases hM : q9 G Finset.univ π
    · rw [if_pos hM]
      have hprod_eq : ∀ s : q2 G idx → Bool,
          ∏ v : V, (signedAdj G (q4 G idx s)).charmatrix (π v) v =
            Polynomial.X ^ (Finset.univ.filter (fun v => π v = v)).card := by
        intro s
        simp_rw [hentry s]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => π v = v)]
        have hfix : ∏ v ∈ Finset.univ.filter (fun v => π v = v),
            (if π v = v then Polynomial.X
             else if G.Adj (π v) v then -Polynomial.C (q4 G idx s (π v) v) else 0) =
            Polynomial.X ^ (Finset.univ.filter (fun v => π v = v)).card := by
          rw [← Finset.prod_const]
          apply Finset.prod_congr rfl
          intro v hv
          simp [(Finset.mem_filter.mp hv).2]
        have hnonfix : ∏ v ∈ Finset.univ.filter (fun v => ¬ π v = v),
            (if π v = v then Polynomial.X
             else if G.Adj (π v) v then -Polynomial.C (q4 G idx s (π v) v) else 0) = 1 := by
          set N := Finset.univ.filter (fun v => π v ≠ v)
          rw [← Finset.prod_filter_mul_prod_filter_not N (fun v => idx v < idx (π v))]
          set Npos := N.filter (fun v => idx v < idx (π v))
          set Nneg := N.filter (fun v => ¬ idx v < idx (π v))
          have hbij : ∏ v ∈ Nneg, (if π v = v then Polynomial.X
              else if G.Adj (π v) v then -Polynomial.C (q4 G idx s (π v) v) else 0) =
              ∏ v ∈ Npos, (if π (π v) = π v then Polynomial.X
              else if G.Adj (π (π v)) (π v) then -Polynomial.C (q4 G idx s (π (π v)) (π v)) else 0) := by
            refine Finset.prod_bij (fun v _ => π v) ?_ ?_ ?_ ?_
            · intro v hv
              simp only [Nneg, Npos, N, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              have hinv := hM.1 v
              have hne : π v ≠ v := hv.1
              have hne_idx : idx (π v) ≠ idx v := fun h => hne (idx.injective h)
              have hlt : idx (π v) < idx v := lt_of_le_of_ne (not_lt.mp hv.2) hne_idx
              exact ⟨by rw [hinv]; exact hne.symm, by rw [hinv]; exact hlt⟩
            · intro v₁ _ v₂ _ h; exact π.injective h
            · intro v hv
              simp only [Nneg, Npos, N, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              have hinv := hM.1 v
              refine ⟨π v, ⟨by rw [hinv]; exact hv.1.symm, by rw [hinv]; exact not_lt.mpr (le_of_lt hv.2)⟩, hinv⟩
            · intro v _
              simp only [hM.1 v]
          rw [hbij, ← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one
          intro v hv
          simp only [Npos, N, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hinv := hM.1 v
          have hadj : G.Adj (π v) v := (hM.2.2 v).resolve_left hv.1
          have hne2 : v ≠ π v := hv.1.symm
          rw [if_neg hv.1, if_pos hadj, hinv, if_neg hne2, if_pos hadj.symm]
          have hsig := q31 G idx s
          rw [hsig.1 (π v) v]
          rcases hsig.2 v (π v) hadj.symm with h1 | h1 <;> rw [h1] <;> norm_num
        rw [hfix, hnonfix, mul_one]
      simp_rw [hprod_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      have hpos : (2 : ℝ) ^ (q2 G idx).card ≠ 0 := by positivity
      field_simp [hpos]
    · rw [if_neg hM]
      rw [← Finset.smul_sum, smul_comm]
      have hzero : ∑ s : q2 G idx → Bool,
          ∏ v : V, (signedAdj G (q4 G idx s)).charmatrix (π v) v = 0 := by
        by_cases hadj_all : ∀ v : V, π v = v ∨ G.Adj (π v) v
        · have hnotinv : ¬ ∀ v, π (π v) = v := by
            intro hinv
            exact hM ⟨hinv, fun _ h => (h (Finset.mem_univ _)).elim, hadj_all⟩
          push Not at hnotinv
          obtain ⟨v₀, hv₀⟩ := hnotinv
          have hne₀ : π v₀ ≠ v₀ := fun h => hv₀ (by rw [h, h])
          have hadj₀ : G.Adj (π v₀) v₀ := (hadj_all v₀).resolve_left hne₀
          -- Find the unique edge e₀ ∈ q2 G idx corresponding to {v₀, π v₀}
          have he₀_ex : ∃ e₀ : q2 G idx,
              (π v₀ = e₀.1.1 ∧ v₀ = e₀.1.2) ∨ (π v₀ = e₀.1.2 ∧ v₀ = e₀.1.1) := by
            rcases lt_or_gt_of_ne (fun h => hne₀ (idx.injective h)) with hlt | hgt
            · exact ⟨⟨(π v₀, v₀), by simp [q2, hadj₀, hlt]⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨(v₀, π v₀), by simp [q2, hadj₀.symm, hgt]⟩, Or.inr ⟨rfl, rfl⟩⟩
          obtain ⟨e₀, he₀⟩ := he₀_ex
          let flip : (q2 G idx → Bool) ≃ (q2 G idx → Bool) :=
            { toFun := fun s => Function.update s e₀ (!s e₀)
              invFun := fun s => Function.update s e₀ (!s e₀)
              left_inv := fun s => by ext e; by_cases h : e = e₀ <;> simp [h]
              right_inv := fun s => by ext e; by_cases h : e = e₀ <;> simp [h] }
          have hneg : ∀ s : q2 G idx → Bool,
              ∏ v : V, (signedAdj G (q4 G idx (flip s))).charmatrix (π v) v =
              - ∏ v : V, (signedAdj G (q4 G idx s)).charmatrix (π v) v := by
            intro s
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
            have hv₀_eq : (signedAdj G (q4 G idx (flip s))).charmatrix (π v₀) v₀ =
                - (signedAdj G (q4 G idx s)).charmatrix (π v₀) v₀ := by
              rw [hentry (flip s) v₀, hentry s v₀, if_neg hne₀, if_neg hne₀,
                if_pos hadj₀, if_pos hadj₀]
              simp only [flip, Equiv.coe_fn_mk, q66, if_pos he₀, map_neg, neg_neg]
            have hrest : ∏ v ∈ Finset.univ.erase v₀,
                (signedAdj G (q4 G idx (flip s))).charmatrix (π v) v =
                ∏ v ∈ Finset.univ.erase v₀,
                (signedAdj G (q4 G idx s)).charmatrix (π v) v := by
              apply Finset.prod_congr rfl
              intro v hv
              have hvv₀ : v ≠ v₀ := (Finset.mem_erase.mp hv).1
              rw [hentry (flip s) v, hentry s v]
              by_cases hfv : π v = v
              · simp [hfv]
              · simp only [hfv, ite_false]
                by_cases hadjv : G.Adj (π v) v
                · simp only [hadjv, ite_true, flip, Equiv.coe_fn_mk, q66]
                  have hnotpair : ¬ ((π v = e₀.1.1 ∧ v = e₀.1.2) ∨ (π v = e₀.1.2 ∧ v = e₀.1.1)) := by
                    rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
                      · exact hvv₀ (hb.trans h2.symm)
                      · have : v = π v₀ := hb.trans h1.symm
                        rw [this] at ha
                        exact hv₀ (ha.trans h2.symm)
                    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
                      · have : v = π v₀ := hb.trans h1.symm
                        rw [this] at ha
                        exact hv₀ (ha.trans h2.symm)
                      · exact hvv₀ (hb.trans h2.symm)
                  rw [if_neg hnotpair]
                · simp [hadjv]
            rw [hv₀_eq, hrest, neg_mul]
          have hsum_eq : ∑ s : q2 G idx → Bool,
              ∏ v : V, (signedAdj G (q4 G idx s)).charmatrix (π v) v =
              - ∑ s : q2 G idx → Bool,
              ∏ v : V, (signedAdj G (q4 G idx s)).charmatrix (π v) v := by
            conv_lhs => rw [← Fintype.sum_equiv flip _ _ (fun _ => rfl)]
            simp_rw [hneg, Finset.sum_neg_distrib]
          have h2 : (2 : ℝ) • ∑ s : q2 G idx → Bool,
              ∏ v : V, (signedAdj G (q4 G idx s)).charmatrix (π v) v = 0 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
            nth_rw 2 [hsum_eq]
            exact add_neg_cancel _
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        · push Not at hadj_all
          obtain ⟨v₀, hne₀, hnotadj₀⟩ := hadj_all
          apply Finset.sum_eq_zero
          intro s _
          apply Finset.prod_eq_zero (Finset.mem_univ v₀)
          rw [hentry s v₀, if_neg hne₀, if_neg hnotadj₀]
      rw [hzero, smul_zero, smul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

end MatchingPoly

section Interlacing

lemma q39 {p : Polynomial ℝ} (hp : p.Monic) (hs : p.Splits) (x : ℝ) :
    p.eval x = (p.roots.map (fun r => x - r)).prod := by
  have hcard : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hs
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard
  conv_lhs => rw [← hprod]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  ext r
  simp

lemma q25 {p : Polynomial ℝ} (hp : p.Monic) (hs : p.Splits)
    {a x : ℝ} (hax : a < x) (hroots : ∀ r ∈ p.roots, r ≤ a) :
    (x - a) ^ p.natDegree ≤ p.eval x := by
  rw [q39 hp hs x]
  have hcard : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hs
  rw [← hcard]
  have hpow : (x - a) ^ p.roots.card = (p.roots.map (fun _ => x - a)).prod := by
    simp
  rw [hpow]
  have haux : ∀ m : Multiset ℝ, (∀ r ∈ m, r ≤ a) →
      (m.map (fun _ => x - a)).prod ≤ (m.map (fun r => x - r)).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => intro _; simp
    | cons r s ih =>
      intro hr
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have hr1 : r ≤ a := hr r (Multiset.mem_cons_self r s)
      have hs1 : ∀ u ∈ s, u ≤ a := fun u hu => hr u (Multiset.mem_cons_of_mem hu)
      have h1 : 0 ≤ x - a := by linarith
      have h2 : x - a ≤ x - r := by linarith
      have h3 : 0 ≤ (s.map (fun _ => x - a)).prod := by
        apply Multiset.prod_nonneg
        intro y hy
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hy
        exact h1
      exact mul_le_mul h2 (ih hs1) h3 (by linarith)
  exact haux p.roots hroots

lemma q14 {p : Polynomial ℝ} (hp : p.Monic) (hs : p.Splits)
    {a x : ℝ} (hax : a < x) (hroots : ∀ r ∈ p.roots, r ≤ a) :
    0 < p.eval x := by
  have h1 := q25 hp hs hax hroots
  have h2 : 0 < (x - a) ^ p.natDegree := pow_pos (by linarith) _
  linarith

lemma q44 {n : ℕ} {g₁ g₂ : Polynomial ℝ}
    (hg₁ : g₁.Monic) (hg₂ : g₂.Monic)
    (hd₁ : g₁.natDegree = n) (hd₂ : g₂.natDegree = n) (t : ℝ) :
    (Polynomial.C t * g₁ + Polynomial.C (1 - t) * g₂).Monic ∧
    (Polynomial.C t * g₁ + Polynomial.C (1 - t) * g₂).natDegree = n := by
  set h := Polynomial.C t * g₁ + Polynomial.C (1 - t) * g₂
  have hcoeff_n : h.coeff n = 1 := by
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [← hd₁, hg₁.coeff_natDegree, hd₁, ← hd₂, hg₂.coeff_natDegree]
    ring
  have hcoeff_gt : ∀ k, n < k → h.coeff k = 0 := by
    intro k hk
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd₁ ▸ hk),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hd₂ ▸ hk)]
    ring
  have hdeg : h.natDegree = n := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact one_ne_zero)
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_n]

lemma q16 {n : ℕ} {g₁ g₂ : Polynomial ℝ}
    (hg₁ : g₁.Monic) (hg₂ : g₂.Monic)
    (hd₁ : g₁.natDegree = n) (hd₂ : g₂.natDegree = n)
    (hsplit : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Polynomial.C t * g₁ + Polynomial.C (1 - t) * g₂).Splits)
    {B α₁ α₂ : ℝ} (hB₂ : B < α₂) (hα : α₂ ≤ α₁)
    (hr₁ : g₁.eval α₁ = 0) (hr₂ : g₂.eval α₂ = 0)
    (hpos₁ : ∀ x : ℝ, α₁ < x → 0 < g₁.eval x)
    (hpos₂ : ∀ x : ℝ, α₂ < x → 0 < g₂.eval x)
    (hmid : ∀ x : ℝ, B < x →
      0 < (Polynomial.C (1 / 2 : ℝ) * g₁ + Polynomial.C (1 / 2 : ℝ) * g₂).eval x) : False := by
  let h : ℝ → Polynomial ℝ := fun t => Polynomial.C t * g₁ + Polynomial.C (1 - t) * g₂
  have heval : ∀ t x, (h t).eval x = t * g₁.eval x + (1 - t) * g₂.eval x := by
    intro t x; simp [h]
  have hne : α₂ < α₁ := by
    rcases eq_or_lt_of_le hα with rfl | hlt
    · have hm := hmid α₂ hB₂
      simp [hr₁, hr₂] at hm
    · exact hlt
  have hg₁_pos : 0 < g₁.eval α₂ := by
    by_contra hle
    push Not at hle
    have hm := hmid α₂ hB₂
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hr₂, mul_zero,
      add_zero] at hm
    linarith
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ∃ x : ℝ, α₂ < x ∧ (h t).eval x = 0}
  have h1S : (1 : ℝ) ∈ S := by
    refine ⟨⟨zero_le_one, le_refl 1⟩, α₁, hne, ?_⟩
    rw [heval]; simp [hr₁]
  have hSne : S.Nonempty := ⟨1, h1S⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_le1 : t₀ ≤ 1 := csInf_le hSbdd h1S
  -- Step 1: 0 < t₀
  have ht₀_pos : 0 < t₀ := by
    have hcont₁ : Continuous (fun x => g₁.eval x) := g₁.continuous
    have hcont₂ : Continuous (fun x => g₂.eval x) := g₂.continuous
    have hopen := Metric.continuousAt_iff.mp (hcont₁.continuousAt (x := α₂)) (g₁.eval α₂ / 2) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hopen
    set δ' := min (δ / 2) ((α₁ - α₂) / 2)
    have hδ'_pos : 0 < δ' := lt_min (by linarith) (by linarith)
    have hδ'_lt : α₂ + δ' < α₁ := by
      have : δ' ≤ (α₁ - α₂) / 2 := min_le_right _ _
      linarith
    have hK_ne : (Set.Icc (α₂ + δ') α₁).Nonempty := ⟨α₁, le_of_lt hδ'_lt, le_refl α₁⟩
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn hK_ne hcont₂.continuousOn
    obtain ⟨y_min, hy_min_mem, hy_min⟩ := isCompact_Icc.exists_isMinOn hK_ne hcont₁.continuousOn
    set c := g₂.eval x_min
    have hc_pos : 0 < c := hpos₂ x_min (by linarith [hx_min_mem.1])
    set M := max 0 (- g₁.eval y_min)
    have hM_nonneg : 0 ≤ M := le_max_left _ _
    set ε := c / (c + M + 1)
    have hε_pos : 0 < ε := div_pos hc_pos (by linarith)
    have hle_t₀ : ε ≤ t₀ := by
      apply le_csInf hSne
      intro t ht
      by_contra hlt
      push Not at hlt
      obtain ⟨⟨ht0, ht1⟩, x, hx_gt, hx_zero⟩ := ht
      have hpos : 0 < (h t).eval x := by
        rw [heval]
        by_cases hx1 : x ≤ α₂ + δ'
        · have hdist : dist x α₂ < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            have : δ' ≤ δ / 2 := min_le_left _ _
            linarith
          have hdist_val := hδ hdist
          rw [Real.dist_eq] at hdist_val
          have hg1x : 0 < g₁.eval x := by linarith [(abs_lt.mp hdist_val).1]
          have hg2x : 0 < g₂.eval x := hpos₂ x hx_gt
          have h1t : 0 < 1 - t := by
            have : ε < 1 := by rw [div_lt_one (by linarith)]; linarith
            linarith
          nlinarith
        · push Not at hx1
          by_cases hx2 : x ≤ α₁
          · have hxK : x ∈ Set.Icc (α₂ + δ') α₁ := ⟨le_of_lt hx1, hx2⟩
            have hg2x : c ≤ g₂.eval x := hx_min hxK
            have hg1x : -M ≤ g₁.eval x := by
              have h1 : g₁.eval y_min ≤ g₁.eval x := hy_min hxK
              have h2 : -g₁.eval y_min ≤ M := le_max_right _ _
              linarith
            have h1t : 0 ≤ 1 - t := by linarith
            have hstep1 : t * (-M) + (1 - t) * c ≤ t * g₁.eval x + (1 - t) * g₂.eval x := by
              nlinarith
            have hstep2 : 0 < t * (-M) + (1 - t) * c := by
              have hlt' : t * (c + M + 1) < c := by
                have := (lt_div_iff₀ (by linarith : (0 : ℝ) < c + M + 1)).mp hlt
                linarith
              nlinarith
            linarith
          · push Not at hx2
            have hg1x : 0 < g₁.eval x := hpos₁ x hx2
            have hg2x : 0 < g₂.eval x := hpos₂ x hx_gt
            have h1t : 0 < 1 - t := by
              have : ε < 1 := by rw [div_lt_one (by linarith)]; linarith
              linarith
            nlinarith
      linarith
    linarith
  -- Step 2: Find x₀ ∈ (α₂, α₁] with (h t₀).eval x₀ = 0
  have hex_x₀ : ∃ x₀ : ℝ, α₂ < x₀ ∧ (h t₀).eval x₀ = 0 := by
    have hseq : ∀ k : ℕ, ∃ t ∈ S, t < t₀ + 1 / ((k : ℝ) + 1) := by
      intro k
      have hk : t₀ < t₀ + 1 / ((k : ℝ) + 1) := by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      exact exists_lt_of_csInf_lt hSne hk
    choose ts hts_mem hts_lt using hseq
    choose xs hxs_gt hxs_zero using fun k => (hts_mem k).2
    have hxs_le : ∀ k, xs k ≤ α₁ := by
      intro k
      by_contra hgt
      push Not at hgt
      have hg1 := hpos₁ (xs k) hgt
      have hg2 := hpos₂ (xs k) (hxs_gt k)
      have ht0 := (hts_mem k).1.1
      have ht1 := (hts_mem k).1.2
      have hval := hxs_zero k
      rw [heval] at hval
      have : 0 < ts k * g₁.eval (xs k) + (1 - ts k) * g₂.eval (xs k) := by
        rcases eq_or_lt_of_le ht0 with h0 | h0
        · rw [← h0]; linarith
        · nlinarith
      linarith
    have hxs_mem : ∀ k, xs k ∈ Set.Icc α₂ α₁ := fun k => ⟨le_of_lt (hxs_gt k), hxs_le k⟩
    obtain ⟨x₀, hx₀_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hxs_mem
    have hts_lim : Filter.Tendsto ts Filter.atTop (nhds t₀) := by
      have hupper : Filter.Tendsto (fun k : ℕ => t₀ + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds t₀) := by
        have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun k => csInf_le hSbdd (hts_mem k)) (fun k => le_of_lt (hts_lt k))
    have htφ_lim : Filter.Tendsto (ts ∘ φ) Filter.atTop (nhds t₀) :=
      hts_lim.comp hφ_mono.tendsto_atTop
    have hprod_lim : Filter.Tendsto
        (fun k => (ts (φ k)) * g₁.eval (xs (φ k)) + (1 - ts (φ k)) * g₂.eval (xs (φ k)))
        Filter.atTop (nhds (t₀ * g₁.eval x₀ + (1 - t₀) * g₂.eval x₀)) := by
      have hg1_lim := g₁.continuous.continuousAt.tendsto.comp hφ_lim
      have hg2_lim := g₂.continuous.continuousAt.tendsto.comp hφ_lim
      exact (htφ_lim.mul hg1_lim).add ((tendsto_const_nhds.sub htφ_lim).mul hg2_lim)
    have hzero_seq : (fun k => (ts (φ k)) * g₁.eval (xs (φ k)) +
        (1 - ts (φ k)) * g₂.eval (xs (φ k))) = fun _ => 0 := by
      funext k
      rw [← heval]
      exact hxs_zero (φ k)
    rw [hzero_seq] at hprod_lim
    have heq0 : t₀ * g₁.eval x₀ + (1 - t₀) * g₂.eval x₀ = 0 :=
      tendsto_nhds_unique hprod_lim tendsto_const_nhds
    have hx₀_gt : α₂ < x₀ := by
      rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hlt
      · rw [hr₂, mul_zero, add_zero] at heq0
        nlinarith
      · exact hlt
    exact ⟨x₀, hx₀_gt, by rw [heval]; exact heq0⟩
  -- Step 3: For t ∈ [0, t₀), (h t).eval x₀ ≥ (x₀ - α₂) ^ n > 0; take t → t₀⁻
  obtain ⟨x₀, hx₀_gt, hx₀_zero⟩ := hex_x₀
  have hge_below : ∀ t : ℝ, 0 ≤ t → t < t₀ → (x₀ - α₂) ^ n ≤ (h t).eval x₀ := by
    intro t ht0 htt0
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, by linarith⟩
    have ht_notS : t ∉ S := fun htS => not_le.mpr htt0 (csInf_le hSbdd htS)
    have hno_root : ∀ x : ℝ, α₂ < x → (h t).eval x ≠ 0 := by
      intro x hx hzx
      exact ht_notS ⟨htIcc, x, hx, hzx⟩
    have hroots : ∀ r ∈ (h t).roots, r ≤ α₂ := by
      intro r hr
      by_contra hgt
      push Not at hgt
      exact hno_root r hgt ((Polynomial.mem_roots (q44 hg₁ hg₂ hd₁ hd₂ t).1.ne_zero).mp hr)
    have hmon := q44 hg₁ hg₂ hd₁ hd₂ t
    have hle := q25 hmon.1 (hsplit t htIcc) hx₀_gt hroots
    rwa [hmon.2] at hle
  -- Take sequence u k = t₀ - t₀ / (k + 2) → t₀
  let u : ℕ → ℝ := fun k => t₀ - t₀ / ((k : ℝ) + 2)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds t₀) := by
    have h0 : Filter.Tendsto (fun k : ℕ => t₀ / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1))
          Filter.atTop (nhds 0) := h1.comp (Filter.tendsto_add_atTop_nat 1)
      have h3 : Filter.Tendsto (fun k : ℕ => t₀ * (1 / (((k + 1 : ℕ) : ℝ) + 1)))
          Filter.atTop (nhds (t₀ * 0)) := tendsto_const_nhds.mul h2
      rw [mul_zero] at h3
      refine h3.congr fun k => ?_
      push_cast; ring
    simpa [u] using tendsto_const_nhds.sub h0
  have heval_lim : Filter.Tendsto (fun k => (h (u k)).eval x₀) Filter.atTop (nhds ((h t₀).eval x₀)) := by
    have hcont : Continuous (fun t => t * g₁.eval x₀ + (1 - t) * g₂.eval x₀) := by fun_prop
    have := hcont.continuousAt.tendsto.comp hu_lim
    simpa [heval, Function.comp_def] using this
  have hge_lim : (x₀ - α₂) ^ n ≤ (h t₀).eval x₀ := by
    apply ge_of_tendsto heval_lim
    filter_upwards with k
    apply hge_below (u k)
    · have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : t₀ / ((k : ℝ) + 2) ≤ t₀ := div_le_self (le_of_lt ht₀_pos) (by linarith)
      simp only [u]; linarith
    · have : 0 < t₀ / ((k : ℝ) + 2) := div_pos ht₀_pos (by positivity)
      simp only [u]; linarith
  have hpow_pos : 0 < (x₀ - α₂) ^ n := pow_pos (by linarith) n
  linarith

lemma q17 {p : Polynomial ℝ} (hp : p.Monic) (hs : p.Splits)
    {B : ℝ} (hnot : ¬ ∀ x : ℝ, B < x → 0 < p.eval x) :
    ∃ α : ℝ, B < α ∧ p.eval α = 0 ∧ ∀ x : ℝ, α < x → 0 < p.eval x := by
  have hex : ∃ r ∈ p.roots, B < r := by
    by_contra hall
    push Not at hall
    exact hnot (fun x hx => q14 hp hs hx hall)
  obtain ⟨r₀, hr₀, hBr₀⟩ := hex
  have hne : p.roots.toFinset.Nonempty := ⟨r₀, Multiset.mem_toFinset.mpr hr₀⟩
  set α := p.roots.toFinset.max' hne
  have hα_mem : α ∈ p.roots := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
  have hBα : B < α := lt_of_lt_of_le hBr₀ (Finset.le_max' _ r₀ (Multiset.mem_toFinset.mpr hr₀))
  refine ⟨α, hBα, (Polynomial.mem_roots hp.ne_zero).mp hα_mem, fun x hx => ?_⟩
  exact q14 hp hs hx
    (fun r hr => Finset.le_max' _ r (Multiset.mem_toFinset.mpr hr))

lemma q50 {n : ℕ} {g₁ g₂ : Polynomial ℝ}
    (hg₁ : g₁.Monic) (hg₂ : g₂.Monic)
    (hd₁ : g₁.natDegree = n) (hd₂ : g₂.natDegree = n)
    (hsplit : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Polynomial.C t * g₁ + Polynomial.C (1 - t) * g₂).Splits)
    {B : ℝ}
    (hmid : ∀ x : ℝ, B < x →
      0 < (Polynomial.C (1 / 2 : ℝ) * g₁ + Polynomial.C (1 / 2 : ℝ) * g₂).eval x) :
    (∀ x : ℝ, B < x → 0 < g₁.eval x) ∨ (∀ x : ℝ, B < x → 0 < g₂.eval x) := by
  by_contra hboth
  push Not at hboth
  have hs₁ : g₁.Splits := by
    have := hsplit 1 ⟨zero_le_one, le_refl 1⟩
    simpa using this
  have hs₂ : g₂.Splits := by
    have := hsplit 0 ⟨le_refl 0, zero_le_one⟩
    simpa using this
  obtain ⟨α₁, hB₁, hr₁, hpos₁⟩ :=
    q17 hg₁ hs₁ (fun h => by obtain ⟨x, hx, hle⟩ := hboth.1; linarith [h x hx])
  obtain ⟨α₂, hB₂, hr₂, hpos₂⟩ :=
    q17 hg₂ hs₂ (fun h => by obtain ⟨x, hx, hle⟩ := hboth.2; linarith [h x hx])
  rcases le_total α₂ α₁ with hle | hle
  · exact q16 hg₁ hg₂ hd₁ hd₂ hsplit hB₂ hle hr₁ hr₂ hpos₁ hpos₂ hmid
  · have hsplit' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (Polynomial.C t * g₂ + Polynomial.C (1 - t) * g₁).Splits := by
      intro t ht
      have h1 : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have := hsplit (1 - t) h1
      have heq : Polynomial.C (1 - t) * g₁ + Polynomial.C (1 - (1 - t)) * g₂ =
          Polynomial.C t * g₂ + Polynomial.C (1 - t) * g₁ := by
        simp only [sub_sub_cancel]; ring
      rwa [← heq]
    have hmid' : ∀ x : ℝ, B < x →
        0 < (Polynomial.C (1 / 2 : ℝ) * g₂ + Polynomial.C (1 / 2 : ℝ) * g₁).eval x := by
      intro x hx
      have := hmid x hx
      simpa [add_comm] using this
    exact q16 hg₂ hg₁ hd₂ hd₁ hsplit' hB₁ hle hr₂ hr₁ hpos₂ hpos₁ hmid'

end Interlacing

section RealStability

/-- A multivariate polynomial over ℝ is real stable if it has no zeros in the open upper half-plane. -/
def q18 {ι : Type} (P : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z P ≠ 0

/-- Outer product u uᵀ as a matrix over a ring R. -/
def q0 {R : Type*} [Mul R] {V : Type} (u : V → R) : Matrix V V R :=
  Matrix.of fun i j => u i * u j

/-- The matrix pencil X₀ I + ∑ k, X_{k+1} B_k over MvPolynomial (Option (Fin m)) ℝ. -/
noncomputable def q3 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (B : Fin m → Matrix V V ℝ) : Matrix V V (MvPolynomial (Option (Fin m)) ℝ) :=
  (MvPolynomial.X none : MvPolynomial (Option (Fin m)) ℝ) •
      (1 : Matrix V V (MvPolynomial (Option (Fin m)) ℝ)) +
    ∑ k : Fin m, (MvPolynomial.X (some k) : MvPolynomial (Option (Fin m)) ℝ) •
      (B k).map MvPolynomial.C

/-- Lemma A: Determinantal polynomial of PSD matrices (with I on none) is real stable. -/
lemma q59 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (B : Fin m → Matrix V V ℝ)
    (hB : ∀ k (v : V → ℂ), ∃ r : ℝ, 0 ≤ r ∧
      (∑ i : V, ∑ j : V, star (v i) * ((B k i j : ℝ) : ℂ) * v j) = (r : ℂ)) :
    q18 (q3 B).det := by
  intro z hz hdet
  let φ : MvPolynomial (Option (Fin m)) ℝ →+* ℂ := (MvPolynomial.aeval z).toRingHom
  have hmap_det : ((q3 B).map φ).det = 0 := by
    have h1 : (φ.mapMatrix (q3 B)).det = φ (q3 B).det :=
      (RingHom.map_det φ (q3 B)).symm
    exact h1.trans hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hmap_det
  have hquad : ∑ i : V, star (v i) * (((q3 B).map φ).mulVec v i) = 0 := by
    simp [hv_zero]
  have hM_entry : ∀ i j : V,
      ((q3 B).map φ) i j =
        (if i = j then z none else 0) + ∑ k : Fin m, z (some k) * ((B k i j : ℝ) : ℂ) := by
    intro i j
    simp only [Matrix.map_apply, q3, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.sum_apply, smul_eq_mul, map_add, map_mul, map_sum, φ,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Complex.coe_algebraMap]
    split_ifs <;> simp
  have hexpand : ∑ i : V, star (v i) * (((q3 B).map φ).mulVec v i) =
      z none * ((∑ i : V, Complex.normSq (v i) : ℝ) : ℂ) +
      ∑ k : Fin m, z (some k) * (∑ i : V, ∑ j : V, star (v i) * ((B k i j : ℝ) : ℂ) * v j) := by
    have h1 : ∀ i : V, star (v i) * (((q3 B).map φ).mulVec v i) =
        z none * ((Complex.normSq (v i) : ℝ) : ℂ) +
        ∑ k : Fin m, z (some k) * (∑ j : V, star (v i) * ((B k i j : ℝ) : ℂ) * v j) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, hM_entry, Finset.mul_sum]
      have hsplit : ∑ j : V, star (v i) * (((if i = j then z none else 0) +
            ∑ k : Fin m, z (some k) * ((B k i j : ℝ) : ℂ)) * v j) =
          (∑ j : V, star (v i) * ((if i = j then z none else 0) * v j)) +
          (∑ j : V, ∑ k : Fin m, star (v i) * (z (some k) * ((B k i j : ℝ) : ℂ) * v j)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
      rw [hsplit]
      congr 1
      · have hdiag : ∑ j : V, star (v i) * ((if i = j then z none else 0) * v j) =
            star (v i) * (z none * v i) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hdiag]
        have hns : star (v i) * v i = ((Complex.normSq (v i) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
          norm_cast
        calc star (v i) * (z none * v i) = z none * (star (v i) * v i) := by ring
          _ = z none * ((Complex.normSq (v i) : ℝ) : ℂ) := by rw [hns]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum]
  rw [hexpand] at hquad
  choose r hr_nonneg hr_eq using fun k => hB k v
  simp_rw [hr_eq] at hquad
  have him := congrArg Complex.im hquad
  simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add, Complex.im_sum] at him
  have hnorm_pos : 0 < ∑ i : V, Complex.normSq (v i) := by
    have hex : ∃ i₀ : V, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 0 < Complex.normSq (v i₀) := Complex.normSq_pos.mpr hi₀
    have hle : Complex.normSq (v i₀) ≤ ∑ i : V, Complex.normSq (v i) :=
      Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (v i)) (Finset.mem_univ i₀)
    linarith
  have hsum_nonneg : 0 ≤ ∑ k : Fin m, (z (some k)).im * r k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hz (some k))) (hr_nonneg k)
  have hfirst_pos : 0 < (z none).im * ∑ i : V, Complex.normSq (v i) :=
    mul_pos (hz none) hnorm_pos
  linarith

/-- Outer product u uᵀ is Hermitian PSD. -/
lemma q75 {V : Type} [Fintype V] (u : V → ℝ) (v : V → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i : V, ∑ j : V, star (v i) * ((q0 u i j : ℝ) : ℂ) * v j) = (r : ℂ) := by
  refine ⟨Complex.normSq (∑ j : V, (u j : ℂ) * v j), Complex.normSq_nonneg _, ?_⟩
  have h : ∑ i : V, ∑ j : V, star (v i) * ((q0 u i j : ℝ) : ℂ) * v j =
      star (∑ i : V, (u i : ℂ) * v i) * (∑ j : V, (u j : ℂ) * v j) := by
    rw [Complex.star_def, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [q0, Matrix.of_apply, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring
  rw [h, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
  norm_cast

/-- Convex combination of two outer products is Hermitian PSD. -/
lemma q67 {V : Type} [Fintype V] (u₁ u₂ : V → ℝ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : V → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∑ i : V, ∑ j : V,
        star (v i) * (((p • q0 u₁ + (1 - p) • q0 u₂) i j : ℝ) : ℂ) * v j) = (r : ℂ) := by
  obtain ⟨r₁, hr₁0, hr₁⟩ := q75 u₁ v
  obtain ⟨r₂, hr₂0, hr₂⟩ := q75 u₂ v
  refine ⟨p * r₁ + (1 - p) * r₂, by nlinarith, ?_⟩
  have hexp : ∑ i : V, ∑ j : V,
        star (v i) * (((p • q0 u₁ + (1 - p) • q0 u₂) i j : ℝ) : ℂ) * v j =
      (p : ℂ) * (∑ i : V, ∑ j : V, star (v i) * ((q0 u₁ i j : ℝ) : ℂ) * v j) +
      ((1 - p : ℝ) : ℂ) * (∑ i : V, ∑ j : V, star (v i) * ((q0 u₂ i j : ℝ) : ℂ) * v j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexp, hr₁, hr₂]
  push_cast
  ring

/-- Helper: univariate slice of an MvPolynomial at variable k, with other variables evaluated at z. -/
noncomputable def q33 {ι : Type} [DecidableEq ι] (z : ι → ℂ) (k : ι) :
    MvPolynomial ι ℝ →ₐ[ℝ] Polynomial ℂ :=
  MvPolynomial.aeval (Function.update (fun i => Polynomial.C (z i)) k Polynomial.X)

lemma q51 {ι : Type} [DecidableEq ι] (z : ι → ℂ) (k : ι) (w : ℂ) (P : MvPolynomial ι ℝ) :
    (q33 z k P).eval w = MvPolynomial.aeval (Function.update z k w) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [q33]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    simp only [q33, MvPolynomial.aeval_X]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]

lemma q77 {ι : Type} [DecidableEq ι] (z : ι → ℂ) (k : ι) (P : MvPolynomial ι ℝ) :
    (q33 z k P).derivative = q33 z k (MvPolynomial.pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [q33]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, map_add, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, MvPolynomial.pderiv_X]
    by_cases hik : i = k
    · subst hik
      simp only [Pi.single_eq_same, map_one, q33, MvPolynomial.aeval_X,
        Function.update_self, Polynomial.derivative_X]
      ring
    · simp only [Pi.single_eq_of_ne hik, map_zero, q33, MvPolynomial.aeval_X,
        Function.update_of_ne hik, Polynomial.derivative_C]
      ring

lemma q68 (S : Multiset ℂ) (w : ℂ) (hne : ∀ r ∈ S, w ≠ r) :
    (S.map (fun r => Polynomial.X - Polynomial.C r)).prod.derivative.eval w /
      (S.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval w =
    (S.map (fun r => (w - r)⁻¹)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    have hwr : w - r ≠ 0 := sub_ne_zero.mpr (hne r (Multiset.mem_cons_self r s))
    have hsne : ∀ u ∈ s, w ≠ u := fun u hu => hne u (Multiset.mem_cons_of_mem hu)
    have hp_ne : (s.map (fun u => Polynomial.X - Polynomial.C u)).prod.eval w ≠ 0 := by
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      obtain ⟨u, hu, hu0⟩ := Multiset.mem_map.mp h0
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hu0
      exact hsne u hu (sub_eq_zero.mp hu0)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [← ih hsne]
    field_simp [hwr, hp_ne]

/-- Lemma B: 1 + ∂_k preserves real stability. -/
lemma q60 {ι : Type} [DecidableEq ι] (k : ι) {P : MvPolynomial ι ℝ}
    (hP : q18 P) : q18 (P + MvPolynomial.pderiv k P) := by
  intro z hz hzero
  set q : Polynomial ℂ := q33 z k P
  have hq_ne : ∀ w : ℂ, 0 < w.im → q.eval w ≠ 0 := by
    intro w hw
    rw [q51]
    apply hP
    intro i
    by_cases hik : i = k
    · subst hik; simp [hw]
    · simp [hik, hz i]
  have hq_zk : q.eval (z k) ≠ 0 := hq_ne (z k) (hz k)
  have hq_ne0 : q ≠ 0 := fun h => hq_zk (by simp [h])
  have hq_sum0 : q.eval (z k) + q.derivative.eval (z k) = 0 := by
    have h1 : q.eval (z k) = MvPolynomial.aeval z P := by
      rw [q51, Function.update_eq_self]
    have h2 : q.derivative.eval (z k) = MvPolynomial.aeval z (MvPolynomial.pderiv k P) := by
      rw [q77, q51, Function.update_eq_self]
    rw [h1, h2, ← map_add]
    exact hzero
  have hsplits : q.Splits := IsAlgClosed.splits q
  set a := q.leadingCoeff
  set R := q.roots
  have hprod : q = Polynomial.C a * (R.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    have hcard := Polynomial.splits_iff_card_roots.mp hsplits
    exact (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  have hroot_im : ∀ r ∈ R, r.im ≤ 0 := by
    intro r hr
    by_contra hgt
    push Not at hgt
    exact hq_ne r hgt ((Polynomial.mem_roots hq_ne0).mp hr)
  have hroot_ne : ∀ r ∈ R, z k ≠ r := by
    intro r hr heq
    have := hroot_im r hr
    rw [← heq] at this
    linarith [hz k]
  have hlc_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne0
  have hdiv : q.derivative.eval (z k) / q.eval (z k) =
      (R.map (fun r => (z k - r)⁻¹)).sum := by
    have hderiv_eq : q.derivative = Polynomial.C a *
        (R.map (fun r => Polynomial.X - Polynomial.C r)).prod.derivative := by
      conv_lhs => rw [hprod]
      simp [Polynomial.derivative_mul]
    have heval_eq : q.eval (z k) = a * (R.map (fun r => Polynomial.X - Polynomial.C r)).prod.eval (z k) := by
      conv_lhs => rw [hprod]
      simp
    rw [hderiv_eq, heval_eq, Polynomial.eval_mul, Polynomial.eval_C, mul_div_mul_left _ _ hlc_ne]
    exact q68 R (z k) hroot_ne
  have hsum_eq : 1 + (R.map (fun r => (z k - r)⁻¹)).sum = 0 := by
    rw [← hdiv]
    have : q.eval (z k) / q.eval (z k) + q.derivative.eval (z k) / q.eval (z k) = 0 := by
      rw [← add_div, hq_sum0, zero_div]
    rwa [div_self hq_zk] at this
  rcases eq_or_ne R 0 with h0 | hne0
  · rw [h0] at hsum_eq
    simp at hsum_eq
  · obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hne0
    have him := congrArg Complex.im hsum_eq
    simp only [Complex.add_im, Complex.one_im, zero_add, Complex.zero_im] at him
    have haux : ∀ S : Multiset ℂ, (∀ r ∈ S, r.im ≤ 0) →
        (S.map (fun r => (z k - r)⁻¹)).sum.im ≤ 0 := by
      intro S
      induction S using Multiset.induction_on with
      | empty => intro _; simp
      | cons r s ih =>
        intro hr
        simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
        have hr1 : r.im ≤ 0 := hr r (Multiset.mem_cons_self r s)
        have hs1 := ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu))
        have hpos : 0 < (z k - r).im := by simp; linarith [hz k]
        have hneg : ((z k - r)⁻¹).im < 0 := by
          rw [Complex.inv_im]
          exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr (by
            intro h; rw [h] at hpos; simp at hpos))
        linarith
    have hsplit_r₀ : R = r₀ ::ₘ R.erase r₀ := (Multiset.cons_erase hr₀).symm
    rw [hsplit_r₀, Multiset.map_cons, Multiset.sum_cons, Complex.add_im] at him
    have hrest : ((R.erase r₀).map (fun r => (z k - r)⁻¹)).sum.im ≤ 0 :=
      haux _ (fun r hr => hroot_im r (Multiset.mem_of_mem_erase hr))
    have hpos0 : 0 < (z k - r₀).im := by simp; linarith [hz k, hroot_im r₀ hr₀]
    have hneg0 : ((z k - r₀)⁻¹).im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr (by
        intro h; rw [h] at hpos0; simp at hpos0))
    linarith

/-- Helper: univariate evaluation at none with remaining variables set to y. -/
noncomputable def q5 {m : ℕ} {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (y : Fin m → R) : MvPolynomial (Option (Fin m)) ℝ →ₐ[ℝ] Polynomial R :=
  MvPolynomial.aeval (Option.elim' Polynomial.X (fun k => Polynomial.C (y k)))

lemma q46 {m : ℕ} {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (y : Fin m → R) (w : R) (Q : MvPolynomial (Option (Fin m)) ℝ) :
    (q5 y Q).eval w = MvPolynomial.aeval (Option.elim' w y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp [q5]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    cases i with
    | none => simp [q5]
    | some k => simp [q5]

lemma q80 {m : ℕ} (Q : MvPolynomial (Option (Fin m)) ℝ) :
    (q5 (fun _ : Fin m => (0 : ℝ)) Q).map (algebraMap ℝ ℂ) =
      q5 (fun _ : Fin m => (0 : ℂ)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp [q5]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, hp, map_mul]
    congr 1
    cases i with
    | none => simp [q5]
    | some k => simp [q5]

lemma q36 (S : Multiset ℂ) :
    ‖S.prod‖ = (S.map (fun z => ‖z‖)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

lemma q69 {m : ℕ} (w : ℂ) (Q : MvPolynomial (Option (Fin m)) ℝ) :
    Continuous (fun ε : ℝ =>
      MvPolynomial.aeval (Option.elim' w (fun _ : Fin m => (ε : ℂ) * Complex.I)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    cases i with
    | none => exact hp.mul continuous_const
    | some k => exact hp.mul (Complex.continuous_ofReal.mul continuous_const)

/-- Lemma C: Specializing all some-variables to 0 preserves real-rootedness for none-monic real stable polynomials. -/
lemma q34 {m n : ℕ} {Q : MvPolynomial (Option (Fin m)) ℝ}
    (hQ : q18 Q)
    (hmon : ∀ y : Fin m → ℂ, (q5 y Q).Monic ∧ (q5 y Q).natDegree = n) :
    let f := q5 (fun _ : Fin m => (0 : ℝ)) Q
    f.Monic ∧ f.natDegree = n ∧ f.Splits := by
  intro f
  have hfmap : f.map (algebraMap ℝ ℂ) = q5 (fun _ : Fin m => (0 : ℂ)) Q :=
    q80 Q
  have hfC_mon : (f.map (algebraMap ℝ ℂ)).Monic := hfmap ▸ (hmon 0).1
  have hfC_deg : (f.map (algebraMap ℝ ℂ)).natDegree = n := hfmap ▸ (hmon 0).2
  have hinj : Function.Injective (algebraMap ℝ ℂ) := Complex.ofReal_injective
  have hf_mon : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have h1 := hfC_mon.leadingCoeff
    rw [Polynomial.leadingCoeff_map_of_injective hinj] at h1
    exact hinj (by simpa using h1)
  have hf_deg : f.natDegree = n := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hfC_deg]
  refine ⟨hf_mon, hf_deg, ?_⟩
  have hroot_real : ∀ w : ℂ, (f.map (algebraMap ℝ ℂ)).eval w = 0 → w.im = 0 := by
    have hno_upper : ∀ w : ℂ, 0 < w.im → (f.map (algebraMap ℝ ℂ)).eval w ≠ 0 := by
      intro w hw heval0
      have hge : ∀ ε : ℝ, 0 < ε →
          (w.im) ^ n ≤ ‖(q5 (fun _ : Fin m => (ε : ℂ) * Complex.I) Q).eval w‖ := by
        intro ε hε
        set q := q5 (fun _ : Fin m => (ε : ℂ) * Complex.I) Q
        have hqm : q.Monic := (hmon _).1
        have hqd : q.natDegree = n := (hmon _).2
        have hqs : q.Splits := IsAlgClosed.splits q
        have hcard : q.roots.card = n := by rw [Polynomial.splits_iff_card_roots.mp hqs, hqd]
        have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
          (Polynomial.splits_iff_card_roots.mp hqs)
        have hq_eval : q.eval w = (q.roots.map (fun r => w - r)).prod := by
          conv_lhs => rw [← hprod]
          rw [Polynomial.eval_multiset_prod, Multiset.map_map]
          congr 1; ext r; simp
        rw [hq_eval, q36, Multiset.map_map]
        have hroot_le : ∀ r ∈ q.roots, r.im ≤ 0 := by
          intro r hr
          by_contra hgt
          push Not at hgt
          have hqr0 : q.eval r = 0 := (Polynomial.mem_roots hqm.ne_zero).mp hr
          rw [q46] at hqr0
          apply hQ (Option.elim' r (fun _ => (ε : ℂ) * Complex.I))
          · intro i; cases i <;> simp [hgt, hε]
          · exact hqr0
        have hpow : w.im ^ n = (q.roots.map (fun _ => w.im)).prod := by simp [hcard]
        rw [hpow]
        have haux : ∀ S : Multiset ℂ, (∀ r ∈ S, r.im ≤ 0) →
            (S.map (fun _ => w.im)).prod ≤ (S.map (fun r => ‖w - r‖)).prod := by
          intro S
          induction S using Multiset.induction_on with
          | empty => intro _; simp
          | cons r s ih =>
            intro hr
            simp only [Multiset.map_cons, Multiset.prod_cons]
            have hr1 : r.im ≤ 0 := hr r (Multiset.mem_cons_self r s)
            have hle1 : w.im ≤ ‖w - r‖ := by
              have h1 : w.im ≤ (w - r).im := by simp; linarith
              have h2 : (w - r).im ≤ |(w - r).im| := le_abs_self _
              have h3 : |(w - r).im| ≤ ‖w - r‖ := Complex.abs_im_le_norm (w - r)
              linarith
            have hnonneg : 0 ≤ (s.map (fun _ => w.im)).prod := by
              apply Multiset.prod_nonneg
              intro y hy
              obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hy
              exact le_of_lt hw
            exact mul_le_mul hle1 (ih (fun u hu => hr u (Multiset.mem_cons_of_mem hu)))
              hnonneg (norm_nonneg _)
        exact haux q.roots hroot_le
      let g : ℝ → ℝ := fun ε =>
          ‖MvPolynomial.aeval (Option.elim' w (fun _ : Fin m => (ε : ℂ) * Complex.I)) Q‖
      have hcont : Continuous g := (q69 w Q).norm
      have hlim : Filter.Tendsto (fun k : ℕ => g (1 / ((k : ℝ) + 1))) Filter.atTop (nhds (g 0)) :=
        (hcont.continuousAt (x := 0)).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
      have hval0 : g 0 = 0 := by
        show ‖MvPolynomial.aeval (Option.elim' w (fun _ : Fin m => ((0 : ℝ) : ℂ) * Complex.I)) Q‖ = 0
        simp only [Complex.ofReal_zero, zero_mul]
        rw [← q46 (fun _ : Fin m => (0 : ℂ)) w Q, ← hfmap, heval0, norm_zero]
      rw [hval0] at hlim
      have hge0 : w.im ^ n ≤ 0 := by
        apply ge_of_tendsto hlim
        filter_upwards with k
        dsimp only [g]
        rw [← q46]
        exact hge (1 / ((k : ℝ) + 1)) (by positivity)
      have hpos : 0 < w.im ^ n := pow_pos hw n
      linarith
    intro w hw0
    rcases lt_trichotomy w.im 0 with hlt | heq | hgt
    · have hconj_im : 0 < (star w).im := by simp [hlt]
      have hconj0 : (f.map (algebraMap ℝ ℂ)).eval (star w) = 0 := by
        have h1 := Polynomial.aeval_conj f w
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h1
        rw [show (starRingEnd ℂ) w = star w from rfl] at h1
        rw [h1, hw0, map_zero]
      exact (hno_upper (star w) hconj_im hconj0).elim
    · exact heq
    · exact (hno_upper w hgt hw0).elim
  set S := (f.map (algebraMap ℝ ℂ)).roots
  have hS_prod : f.map (algebraMap ℝ ℂ) = (S.map (fun w => Polynomial.X - Polynomial.C w)).prod := by
    have hcard := Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (f.map (algebraMap ℝ ℂ)))
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfC_mon hcard).symm
  have hf_eq : f = ((S.map Complex.re).map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) hinj
    rw [hS_prod, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro w hw
    have hwim : w.im = 0 := hroot_real w ((Polynomial.mem_roots hfC_mon.ne_zero).mp hw)
    have hw_eq : (w.re : ℂ) = w := Complex.ext rfl (by simp [hwim])
    simp [hw_eq]
  rw [hf_eq]
  apply Polynomial.Splits.multisetProd
  intro p hp
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hp
  exact Polynomial.Splits.X_sub_C r

end RealStability

section MixedCharpoly

noncomputable def q15 {ι : Type} [DecidableEq ι] (i : ι)
    (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  P + MvPolynomial.pderiv i P

/-- Apply 1 + ∂_{some k} for k = 0, ..., r - 1 (with r ≤ m). -/
noncomputable def q6 {m : ℕ} :
    ∀ r : ℕ, r ≤ m → MvPolynomial (Option (Fin m)) ℝ → MvPolynomial (Option (Fin m)) ℝ
  | 0, _, P => P
  | r + 1, hr, P => q15 (some ⟨r, hr⟩) (q6 r (Nat.le_of_succ_le hr) P)

/-- Setting variable i to 0. -/
noncomputable def q8 {ι : Type} [DecidableEq ι] (i : ι) :
    MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  MvPolynomial.aeval (Function.update MvPolynomial.X i 0)

/-- Apply q8 (some k) for k = 0, ..., r - 1. -/
noncomputable def q10 {m : ℕ} :
    ∀ r : ℕ, r ≤ m → MvPolynomial (Option (Fin m)) ℝ → MvPolynomial (Option (Fin m)) ℝ
  | 0, _, P => P
  | r + 1, hr, P => q8 (some ⟨r, hr⟩) (q10 r (Nat.le_of_succ_le hr) P)

/-- P is monic of degree n in variable none, with all other monomials having strictly smaller none-degree. -/
def q13 {m : ℕ} (n : ℕ) (P : MvPolynomial (Option (Fin m)) ℝ) : Prop :=
  P.coeff (Finsupp.single none n) = 1 ∧
  ∀ d : Option (Fin m) →₀ ℕ, P.coeff d ≠ 0 →
    d none < n ∨ d = Finsupp.single none n

lemma q52 {m n : ℕ} (k : Fin m) {P : MvPolynomial (Option (Fin m)) ℝ}
    (hP : q13 n P) : q13 n (q15 (some k) P) := by
  constructor
  · unfold q15
    rw [MvPolynomial.coeff_add, hP.1, MvPolynomial.coeff_pderiv]
    have h0 : P.coeff (Finsupp.single none n + Finsupp.single (some k) 1) = 0 := by
      by_contra hne
      rcases hP.2 _ hne with hlt | heq
      · simp at hlt
      · have := congrArg (fun f : Option (Fin m) →₀ ℕ => f (some k)) heq
        simp at this
    rw [h0, zero_mul, add_zero]
  · intro d hd
    unfold q15 at hd
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_pderiv] at hd
    by_cases h1 : P.coeff d ≠ 0
    · exact hP.2 d h1
    · push Not at h1
      rw [h1, zero_add] at hd
      have h2 : P.coeff (d + Finsupp.single (some k) 1) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hd; exact hd rfl
      rcases hP.2 _ h2 with hlt | heq
      · left; simpa using hlt
      · exfalso
        have := congrArg (fun f : Option (Fin m) →₀ ℕ => f (some k)) heq
        simp at this

lemma q40 {m n : ℕ} (r : ℕ) (hr : r ≤ m)
    {P : MvPolynomial (Option (Fin m)) ℝ} (hP : q13 n P) :
    q13 n (q6 r hr P) := by
  induction r with
  | zero => exact hP
  | succ r ih => exact q52 ⟨r, hr⟩ (ih (Nat.le_of_succ_le hr))

lemma q53 {m n : ℕ} {Q : MvPolynomial (Option (Fin m)) ℝ}
    (hQ : q13 n Q) (y : Fin m → ℂ) :
    (q5 y Q).Monic ∧ (q5 y Q).natDegree = n := by
  have hmon_eval : ∀ d : Option (Fin m) →₀ ℕ,
      q5 y (MvPolynomial.monomial d (1 : ℝ)) =
        Polynomial.C (∏ k : Fin m, (y k) ^ (d (some k))) * Polynomial.X ^ (d none) := by
    intro d
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
    have hprod_split :
        ∏ i ∈ d.support, (q5 y) ((MvPolynomial.X i) ^ d i) =
        (∏ i ∈ d.support.filter (fun i => i = none), (q5 y) ((MvPolynomial.X i) ^ d i)) *
        (∏ i ∈ d.support.filter (fun i => i ≠ none), (q5 y) ((MvPolynomial.X i) ^ d i)) := by
      exact (Finset.prod_filter_mul_prod_filter_not d.support (fun i => i = none) _).symm
    rw [hprod_split, mul_comm]
    congr 1
    · rw [map_prod]
      have hsub : d.support.filter (fun i => i ≠ none) =
          (Finset.univ.filter (fun k : Fin m => d (some k) ≠ 0)).image some := by
        ext i
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ,
          true_and]
        cases i with
        | none => simp
        | some k => simp
      rw [hsub, Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
      rw [← Finset.prod_subset (Finset.filter_subset (fun k : Fin m => d (some k) ≠ 0) Finset.univ)]
      · apply Finset.prod_congr rfl
        intro k _
        simp [q5]
      · intro k _ hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        simp [hk]
    · by_cases h0 : d none = 0
      · have hempty : d.support.filter (fun i => i = none) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.notMem_empty, iff_false,
            not_and]
          rintro hne rfl; exact hne h0
        rw [hempty, Finset.prod_empty, h0, pow_zero]
      · have hsing : d.support.filter (fun i => i = none) = {none} := by
          ext i
          simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_singleton]
          constructor
          · exact fun h => h.2
          · rintro rfl; exact ⟨h0, rfl⟩
        rw [hsing, Finset.prod_singleton]
        simp [q5]
  have hQsum : q5 y Q =
      ∑ d ∈ Q.support, Polynomial.C (((Q.coeff d : ℝ) : ℂ) * ∏ k : Fin m, (y k) ^ (d (some k))) *
        Polynomial.X ^ (d none) := by
    conv_lhs => rw [MvPolynomial.as_sum Q]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro d _
    have hcm : MvPolynomial.monomial d (Q.coeff d) = MvPolynomial.C (Q.coeff d) * MvPolynomial.monomial d 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hcm, map_mul, hmon_eval d]
    simp only [q5, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Complex.coe_algebraMap]
    rw [← mul_assoc, ← map_mul]
  have hcoeff_ge : ∀ j : ℕ, n ≤ j →
      (q5 y Q).coeff j = if j = n then 1 else 0 := by
    intro j hj
    rw [hQsum, Polynomial.finsetSum_coeff]
    have hmem : Finsupp.single none n ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff, hQ.1]; exact one_ne_zero
    rw [Finset.sum_eq_single (Finsupp.single none n)]
    · simp only [Polynomial.coeff_C_mul_X_pow, Finsupp.single_eq_same, hQ.1, Complex.ofReal_one,
        one_mul]
      have hprod1 : ∏ k : Fin m, (y k) ^ ((Finsupp.single (none : Option (Fin m)) n) (some k)) = 1 := by
        apply Finset.prod_eq_one
        intro k _
        simp
      rw [hprod1]
    · intro d hd hne
      rw [Polynomial.coeff_C_mul_X_pow]
      have hlt : d none < n :=
        (hQ.2 d (MvPolynomial.mem_support_iff.mp hd)).resolve_right hne
      rw [if_neg (by omega)]
    · intro hnot; exact (hnot hmem).elim
  have hcoeff_n : (q5 y Q).coeff n = 1 := by simpa using hcoeff_ge n (le_refl n)
  have hdeg : (q5 y Q).natDegree = n := by
    apply le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      have := hcoeff_ge j (le_of_lt hj)
      rwa [if_neg (ne_of_gt hj)] at this
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact one_ne_zero)
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_n]

/-- Helper: none-degree bound for products of entries in q3. -/
lemma q70 {m : ℕ} {P Q : MvPolynomial (Option (Fin m)) ℝ} {a b : ℕ}
    (hP : ∀ d, P.coeff d ≠ 0 → d none ≤ a) (hQ : ∀ d, Q.coeff d ≠ 0 → d none ≤ b) :
    ∀ d, (P * Q).coeff d ≠ 0 → d none ≤ a + b := by
  intro d hd
  rw [MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : d₁ + d₂ = d := by simpa using hmem
  have h1 : P.coeff d₁ ≠ 0 := fun h => hne (by simp [h])
  have h2 : Q.coeff d₂ ≠ 0 := fun h => hne (by simp [h])
  have := hP d₁ h1
  have := hQ d₂ h2
  rw [← hsum, Finsupp.add_apply]
  omega

lemma q26 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (B : Fin m → Matrix V V ℝ) (i j : V) :
    (∀ d, ((q3 B) i j).coeff d ≠ 0 → d none ≤ if i = j then 1 else 0) ∧
    (i = j → ∀ d, ((q3 B) i j).coeff d ≠ 0 → d none = 1 → d = Finsupp.single none 1) ∧
    (i = j → ((q3 B) i j).coeff (Finsupp.single none 1) = 1) := by
  have hentry : (q3 B) i j =
      (if i = j then (MvPolynomial.X none : MvPolynomial (Option (Fin m)) ℝ) else 0) +
      ∑ k : Fin m, (MvPolynomial.X (some k) : MvPolynomial (Option (Fin m)) ℝ) *
        MvPolynomial.C (B k i j) := by
    simp only [q3, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sum_apply, Matrix.map_apply, smul_eq_mul]
    split_ifs <;> simp
  have hsum_coeff : ∀ d : Option (Fin m) →₀ ℕ, d none ≠ 0 →
      (∑ k : Fin m, (MvPolynomial.X (some k) : MvPolynomial (Option (Fin m)) ℝ) *
        MvPolynomial.C (B k i j)).coeff d = 0 := by
    intro d hd
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with h
    · exfalso; rw [← h] at hd; simp at hd
    · ring
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [hentry, MvPolynomial.coeff_add] at hd
    by_cases h0 : d none = 0
    · omega
    · rw [hsum_coeff d h0, add_zero] at hd
      by_cases hij : i = j
      · rw [if_pos hij] at hd ⊢
        rw [MvPolynomial.coeff_X] at hd
        split_ifs at hd with h
        · rw [← h]; simp
        · exact (hd rfl).elim
      · rw [if_neg hij] at hd
        simp at hd
  · intro hij d hd hd1
    rw [hentry, if_pos hij, MvPolynomial.coeff_add, hsum_coeff d (by omega), add_zero,
      MvPolynomial.coeff_X] at hd
    split_ifs at hd with h
    · exact h.symm
    · exact (hd rfl).elim
  · intro hij
    rw [hentry, if_pos hij, MvPolynomial.coeff_add, hsum_coeff _ (by simp), add_zero,
      MvPolynomial.coeff_X]
    simp

lemma q47 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (B : Fin m → Matrix V V ℝ) :
    q13 (Fintype.card V) (q3 B).det := by
  have hprod_bound : ∀ (π : Equiv.Perm V) (S : Finset V),
      ∀ d, (∏ i ∈ S, (q3 B) (π i) i).coeff d ≠ 0 →
        d none ≤ (S.filter (fun i => π i = i)).card := by
    intro π S
    induction S using Finset.induction_on with
    | empty =>
      intro d hd
      simp only [Finset.prod_empty, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h
      · rw [← h]; simp
      · exact (hd rfl).elim
    | insert a s ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      have h1 := q70 (q26 B (π a) a).1 ih d hd
      by_cases hfix : π a = a
      · rw [if_pos hfix] at h1
        have hcard : ((insert a s).filter (fun i => π i = i)).card =
            (s.filter (fun i => π i = i)).card + 1 := by
          rw [Finset.filter_insert, if_pos hfix, Finset.card_insert_of_notMem (by simp [ha])]
        omega
      · rw [if_neg hfix] at h1
        have hcard : ((insert a s).filter (fun i => π i = i)).card =
            (s.filter (fun i => π i = i)).card := by
          rw [Finset.filter_insert, if_neg hfix]
        omega
  have hdiag : ∀ S : Finset V,
      q13 S.card (∏ i ∈ S, (q3 B) i i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      constructor
      · simp
      · intro d hd
        simp only [Finset.prod_empty, MvPolynomial.coeff_one] at hd
        split_ifs at hd with h
        · right; simp [← h]
        · exact (hd rfl).elim
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have ha_bnd := q26 B a a
      constructor
      · rw [MvPolynomial.coeff_mul]
        rw [Finset.sum_eq_single (Finsupp.single none 1, Finsupp.single none s.card)]
        · rw [ha_bnd.2.2 rfl, ih.1, one_mul]
        · rintro ⟨d₁, d₂⟩ hmem hne
          have hsum : d₁ + d₂ = Finsupp.single none (s.card + 1) := by simpa using hmem
          by_contra hprod_ne
          have h1 : ((q3 B) a a).coeff d₁ ≠ 0 := fun h => hprod_ne (by simp [h])
          have h2 : (∏ i ∈ s, (q3 B) i i).coeff d₂ ≠ 0 := fun h => hprod_ne (by simp [h])
          have hd1_le : d₁ none ≤ 1 := by simpa using ha_bnd.1 d₁ h1
          have hd2_le : d₂ none ≤ s.card := by
            rcases ih.2 d₂ h2 with hlt | heq
            · omega
            · rw [heq]; simp
          have hsum_none : d₁ none + d₂ none = s.card + 1 := by
            have := congrArg (fun f : Option (Fin m) →₀ ℕ => f none) hsum
            simpa using this
          have hd1_eq : d₁ none = 1 := by omega
          have hd2_eq : d₂ none = s.card := by omega
          have hd1_s : d₁ = Finsupp.single none 1 := ha_bnd.2.1 rfl d₁ h1 hd1_eq
          have hd2_s : d₂ = Finsupp.single none s.card :=
            (ih.2 d₂ h2).resolve_left (by omega)
          exact hne (Prod.ext hd1_s hd2_s)
        · intro hnot
          exfalso; apply hnot
          simp [add_comm]
      · intro d hd
        rw [MvPolynomial.coeff_mul] at hd
        obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
        have hsum : d₁ + d₂ = d := by simpa using hmem
        have h1 : ((q3 B) a a).coeff d₁ ≠ 0 := fun h => hne (by simp [h])
        have h2 : (∏ i ∈ s, (q3 B) i i).coeff d₂ ≠ 0 := fun h => hne (by simp [h])
        have hd1_le : d₁ none ≤ 1 := by simpa using ha_bnd.1 d₁ h1
        have hd2_le : d₂ none ≤ s.card := by
          rcases ih.2 d₂ h2 with hlt | heq
          · omega
          · rw [heq]; simp
        have hsum_none : d none = d₁ none + d₂ none := by rw [← hsum, Finsupp.add_apply]
        by_cases hlt : d none < s.card + 1
        · exact Or.inl hlt
        · right
          have hd1_eq : d₁ none = 1 := by omega
          have hd2_eq : d₂ none = s.card := by omega
          have hd1_s : d₁ = Finsupp.single none 1 := ha_bnd.2.1 rfl d₁ h1 hd1_eq
          have hd2_s : d₂ = Finsupp.single none s.card := (ih.2 d₂ h2).resolve_left (by omega)
          rw [← hsum, hd1_s, hd2_s, ← Finsupp.single_add, add_comm]
  have hnonid : ∀ π : Equiv.Perm V, π ≠ 1 →
      ∀ d, (∏ i : V, (q3 B) (π i) i).coeff d ≠ 0 → d none < Fintype.card V := by
    intro π hne d hd
    have hle := hprod_bound π Finset.univ d hd
    have hex : ∃ v : V, π v ≠ v := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    obtain ⟨v, hv⟩ := hex
    have hss : Finset.univ.filter (fun i => π i = i) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hvmem : v ∈ Finset.univ.filter (fun i => π i = i) := by rw [heq]; exact Finset.mem_univ v
      exact hv (Finset.mem_filter.mp hvmem).2
    have hlt := Finset.card_lt_card hss
    simp only [Finset.card_univ] at hlt
    omega
  constructor
  · rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (1 : Equiv.Perm V)]
    · simp only [map_one, one_smul]
      exact (hdiag Finset.univ).1
    · intro π _ hne
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, MvPolynomial.coeff_smul, smul_eq_mul]
      have h0 : (∏ i : V, (q3 B) (π i) i).coeff (Finsupp.single none (Fintype.card V)) = 0 := by
        by_contra hne0
        have := hnonid π hne _ hne0
        simp at this
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro d hd
    rw [Matrix.det_apply, MvPolynomial.coeff_sum] at hd
    obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, MvPolynomial.coeff_smul, smul_eq_mul] at hπ
    have hprod_ne : (∏ i : V, (q3 B) (π i) i).coeff d ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hπ; exact hπ rfl
    by_cases h1 : π = 1
    · subst h1
      exact (hdiag Finset.univ).2 d hprod_ne
    · exact Or.inl (hnonid π h1 d hprod_ne)

/-! ### Part 2: Rank-1 determinant derivative identity over any ℝ-algebra R -/

/-- Directional derivative of det at M in direction A (the coefficient of T^1 in det(M + T A)). -/
def q19 {R : Type*} [CommRing R] {V : Type} [Fintype V] [DecidableEq V]
    (M A : Matrix V V R) : R :=
  ∑ j : V, ∑ π : Equiv.Perm V,
    Equiv.Perm.sign π • (A (π j) j * ∏ i ∈ Finset.univ.erase j, M (π i) i)

lemma q86 {R : Type*} [CommRing R] {V : Type} [Fintype V] [DecidableEq V]
    (M A B : Matrix V V R) : q19 M (A + B) = q19 M A + q19 M B := by
  unfold q19
  simp only [Matrix.add_apply, add_mul, smul_add, Finset.sum_add_distrib]

lemma q76 {R : Type*} [CommRing R] {V : Type} [Fintype V] [DecidableEq V]
    (M A : Matrix V V R) (c : R) : q19 M (c • A) = c * q19 M A := by
  unfold q19
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Matrix.smul_apply, smul_eq_mul, Units.smul_def, zsmul_eq_mul]
  ring

lemma q11 {R : Type*} [CommRing R] {V : Type} [Fintype V] [DecidableEq V]
    (M A : Matrix V V R) :
    (M.map Polynomial.C + (Polynomial.X : Polynomial R) • A.map Polynomial.C).det =
      ∑ S : Finset V, (Polynomial.X : Polynomial R) ^ S.card * Polynomial.C
        (∑ π : Equiv.Perm V, Equiv.Perm.sign π •
          ((∏ i ∈ S, A (π i) i) * ∏ i ∈ Sᶜ, M (π i) i)) := by
  rw [Matrix.det_apply]
  have hprod : ∀ π : Equiv.Perm V,
      ∏ i : V, (M.map Polynomial.C + (Polynomial.X : Polynomial R) • A.map Polynomial.C) (π i) i =
      ∑ S : Finset V, (Polynomial.X : Polynomial R) ^ S.card * Polynomial.C
        ((∏ i ∈ S, A (π i) i) * ∏ i ∈ Sᶜ, M (π i) i) := by
    intro π
    have hent : ∀ i : V,
        (M.map Polynomial.C + (Polynomial.X : Polynomial R) • A.map Polynomial.C) (π i) i =
          (Polynomial.X : Polynomial R) * Polynomial.C (A (π i) i) + Polynomial.C (M (π i) i) := by
      intro i
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      ring
    simp_rw [hent, Finset.prod_add, Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod, map_mul, mul_assoc,
      ← Finset.compl_eq_univ_sdiff]
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast]
  ring

lemma q23 {R : Type*} [CommRing R] {V : Type} [Fintype V] [DecidableEq V]
    (M A : Matrix V V R) :
    (M.map Polynomial.C + (Polynomial.X : Polynomial R) • A.map Polynomial.C).det.coeff 0 = M.det := by
  rw [q11, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (∅ : Finset V)]
  · simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, Finset.compl_empty,
      Polynomial.coeff_C_zero, Matrix.det_apply]
  · intro S _ hne
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
    have hpos : S.card ≠ 0 := by rwa [ne_eq, Finset.card_eq_zero]
    rw [if_neg (Ne.symm hpos)]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma q27 {R : Type*} [CommRing R] {V : Type} [Fintype V] [DecidableEq V]
    (M A : Matrix V V R) :
    (M.map Polynomial.C + (Polynomial.X : Polynomial R) • A.map Polynomial.C).det.coeff 1 =
      q19 M A := by
  rw [q11, Polynomial.finsetSum_coeff]
  have hpart :
      ∑ S : Finset V, ((Polynomial.X : Polynomial R) ^ S.card * Polynomial.C
        (∑ π : Equiv.Perm V, Equiv.Perm.sign π • ((∏ i ∈ S, A (π i) i) * ∏ i ∈ Sᶜ, M (π i) i))).coeff 1 =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = 1),
        ∑ π : Equiv.Perm V, Equiv.Perm.sign π • ((∏ i ∈ S, A (π i) i) * ∏ i ∈ Sᶜ, M (π i) i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
    by_cases h : S.card = 1
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [hpart]
  unfold q19
  symm
  refine Finset.sum_bij (fun j _ => ({j} : Finset V)) ?_ ?_ ?_ ?_
  · intro j _; simp
  · intro j₁ _ j₂ _ h; exact Finset.singleton_injective h
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hS
    obtain ⟨j, rfl⟩ := hS
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · intro j _
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.prod_singleton]
    congr 2
    rw [Finset.compl_singleton]

lemma q45 {R : Type*} [CommRing R] [Algebra ℝ R]
    {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V R) (u : V → R) :
    (M + q0 u).det = M.det + q19 M (q0 u) := by
  have hpoly : (M.map Polynomial.C + (Polynomial.X : Polynomial R) • (q0 u).map Polynomial.C).det =
      Polynomial.C M.det + (Polynomial.X : Polynomial R) * Polynomial.C (q19 M (q0 u)) := by
    rw [q11]
    have hvanish : ∀ S : Finset V, 2 ≤ S.card →
        ∑ π : Equiv.Perm V, Equiv.Perm.sign π •
          ((∏ i ∈ S, q0 u (π i) i) * ∏ i ∈ Sᶜ, M (π i) i) = 0 := by
      intro S hS
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      let sw : Equiv.Perm V ≃ Equiv.Perm V := Equiv.mulRight (Equiv.swap a b)
      have hneg : ∀ π : Equiv.Perm V,
          Equiv.Perm.sign (sw π) • ((∏ i ∈ S, q0 u ((sw π) i) i) * ∏ i ∈ Sᶜ, M ((sw π) i) i) =
          - (Equiv.Perm.sign π • ((∏ i ∈ S, q0 u (π i) i) * ∏ i ∈ Sᶜ, M (π i) i)) := by
        intro π
        have hsign : Equiv.Perm.sign (sw π) = - Equiv.Perm.sign π := by
          change Equiv.Perm.sign (π * Equiv.swap a b) = - Equiv.Perm.sign π
          rw [map_mul, Equiv.Perm.sign_swap hab]
          simp
        have hprod1 : ∏ i ∈ S, q0 u ((sw π) i) i = ∏ i ∈ S, q0 u (π i) i := by
          simp only [q0, Matrix.of_apply, Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_bij (fun i _ => Equiv.swap a b i) ?_ ?_ ?_ ?_
          · intro i hi
            by_cases hia : i = a
            · subst hia; simpa using hb
            · by_cases hib : i = b
              · subst hib; simpa using ha
              · simpa [Equiv.swap_apply_of_ne_of_ne hia hib] using hi
          · intro i₁ _ i₂ _ h; exact (Equiv.swap a b).injective h
          · intro i hi
            refine ⟨Equiv.swap a b i, ?_, Equiv.swap_apply_self a b i⟩
            by_cases hia : i = a
            · subst hia; simpa using hb
            · by_cases hib : i = b
              · subst hib; simpa using ha
              · simpa [Equiv.swap_apply_of_ne_of_ne hia hib] using hi
          · intro i _
            simp [sw]
        have hprod2 : ∏ i ∈ Sᶜ, M ((sw π) i) i = ∏ i ∈ Sᶜ, M (π i) i := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [Finset.mem_compl] at hi
          have hia : i ≠ a := fun h => hi (h ▸ ha)
          have hib : i ≠ b := fun h => hi (h ▸ hb)
          simp [sw, Equiv.swap_apply_of_ne_of_ne hia hib]
        rw [hsign, hprod1, hprod2, Units.smul_def, Units.val_neg, neg_smul, ← Units.smul_def]
      have hsum : ∑ π : Equiv.Perm V,
            Equiv.Perm.sign π • ((∏ i ∈ S, q0 u (π i) i) * ∏ i ∈ Sᶜ, M (π i) i) =
          - ∑ π : Equiv.Perm V,
            Equiv.Perm.sign π • ((∏ i ∈ S, q0 u (π i) i) * ∏ i ∈ Sᶜ, M (π i) i) := by
        conv_lhs => rw [← Fintype.sum_equiv sw _ _ (fun _ => rfl)]
        simp_rw [hneg, Finset.sum_neg_distrib]
      have h2 : (2 : ℝ) • ∑ π : Equiv.Perm V,
            Equiv.Perm.sign π • ((∏ i ∈ S, q0 u (π i) i) * ∏ i ∈ Sᶜ, M (π i) i) = 0 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
        nth_rw 2 [hsum]
        exact add_neg_cancel _
      rw [Algebra.smul_def] at h2
      have hinv : (algebraMap ℝ R 2) * (algebraMap ℝ R (1 / 2)) = 1 := by
        rw [← map_mul]; norm_num
      have := congrArg (fun x => algebraMap ℝ R (1 / 2) * x) h2
      simp only [mul_zero, ← mul_assoc] at this
      rwa [mul_comm (algebraMap ℝ R (1 / 2)), hinv, one_mul] at this
    apply Polynomial.ext
    intro k
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C]
    rcases k with _ | _ | k
    · rw [if_pos rfl, Polynomial.coeff_X_mul_zero, add_zero]
      have := q23 M (q0 u)
      rw [q11, Polynomial.finsetSum_coeff] at this
      exact this
    · rw [if_neg (by omega), zero_add, Polynomial.coeff_X_mul, Polynomial.coeff_C, if_pos rfl]
      have := q27 M (q0 u)
      rw [q11, Polynomial.finsetSum_coeff] at this
      exact this.trans (zero_add _).symm
    · rw [if_neg (by omega), zero_add, Polynomial.coeff_X_mul, Polynomial.coeff_C, if_neg (by omega)]
      apply Finset.sum_eq_zero
      intro S _
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hcard
      · exact hvanish S (by omega)
      · rfl
  have hev := congrArg (Polynomial.eval 1) hpoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    one_mul] at hev
  rw [← hev]
  let ev1 : Polynomial R →+* R := Polynomial.evalRingHom 1
  have hmap : ev1.mapMatrix (M.map Polynomial.C + (Polynomial.X : Polynomial R) • (q0 u).map Polynomial.C) =
      M + q0 u := by
    ext i j
    simp [ev1]
  rw [← hmap, ← RingHom.map_det ev1]
  rfl

lemma q61 {R : Type*} [CommRing R] [Algebra ℝ R]
    {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V R) (u₁ u₂ : V → R) (p : ℝ) :
    let B : Matrix V V R := p • q0 u₁ + (1 - p) • q0 u₂
    (M.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C).det.coeff 0 +
      (M.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C).det.coeff 1 =
    p • (M + q0 u₁).det + (1 - p) • (M + q0 u₂).det := by
  intro B
  rw [q23, q27]
  have hB : B = (algebraMap ℝ R p) • q0 u₁ + (algebraMap ℝ R (1 - p)) • q0 u₂ := by
    ext i j
    simp only [B, Matrix.add_apply, Matrix.smul_apply]
    simp [Algebra.smul_def]
  rw [hB, q86, q76, q76,
    q45 M u₁, q45 M u₂]
  simp only [Algebra.smul_def, map_sub, map_one]
  ring

/-! ### Part 3: Connecting q6 + q10 to expected characteristic polynomial -/

lemma q81 {ι : Type} [DecidableEq ι] (i j : ι) (P : MvPolynomial ι ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  ext d
  simp only [MvPolynomial.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero, add_zero, add_assoc,
      add_comm (Finsupp.single i 1), ← add_assoc]
    ring

lemma q73 {ι : Type} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (P : MvPolynomial ι ℝ) :
    q8 i (MvPolynomial.pderiv j P) = MvPolynomial.pderiv j (q8 i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [q8]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_mul (q8 i), Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      MvPolynomial.pderiv_X]
    by_cases hki : k = i
    · subst hki
      have hkj : k ≠ j := hij
      simp only [Pi.single_eq_of_ne hkj, map_zero, q8, MvPolynomial.aeval_X,
        Function.update_self, mul_zero, zero_mul, add_zero]
    · by_cases hkj : k = j
      · subst hkj
        simp only [Pi.single_eq_same, map_one, q8, MvPolynomial.aeval_X,
          Function.update_of_ne hki, MvPolynomial.pderiv_X, mul_one]
      · simp only [Pi.single_eq_of_ne hkj, map_zero, q8, MvPolynomial.aeval_X,
          Function.update_of_ne hki, MvPolynomial.pderiv_X, mul_zero]

lemma q62 {ι : Type} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (P : MvPolynomial ι ℝ) :
    q8 i (q15 j P) = q15 j (q8 i P) := by
  unfold q15
  rw [map_add, q73 hij]

lemma q87 {ι : Type} [DecidableEq ι] (i j : ι) (P : MvPolynomial ι ℝ) :
    q8 i (q8 j P) = q8 j (q8 i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [q8]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases hki : k = i
    · subst hki
      by_cases hkj : k = j
      · subst hkj; simp [q8]
      · simp [q8, hkj]
    · by_cases hkj : k = j
      · subst hkj; simp [q8, hki]
      · simp [q8, hki, hkj]

lemma q37 {m : ℕ} (r : ℕ) (hr : r ≤ m) (k : Fin m)
    (Q : MvPolynomial (Option (Fin m)) ℝ) :
    q8 (some k) (q10 r hr Q) = q10 r hr (q8 (some k) Q) := by
  induction r with
  | zero => rfl
  | succ t iht =>
    simp only [q10]
    rw [q87, iht (Nat.le_of_succ_le hr)]

lemma q41 {m : ℕ} (r : ℕ) (hr : r ≤ m) (k : Fin m)
    (Q : MvPolynomial (Option (Fin m)) ℝ) :
    q15 (some k) (q6 r hr Q) = q6 r hr (q15 (some k) Q) := by
  induction r with
  | zero => rfl
  | succ t iht =>
    simp only [q6]
    rw [← iht (Nat.le_of_succ_le hr)]
    unfold q15
    simp only [map_add, q81]
    ring

lemma q48 {m : ℕ} (r : ℕ) (hr : r ≤ m) (k : Fin m) (hk : r ≤ k.1)
    (P : MvPolynomial (Option (Fin m)) ℝ) :
    q8 (some k) (q6 r hr P) = q6 r hr (q8 (some k) P) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [q6]
    have hne : (some k : Option (Fin m)) ≠ some ⟨r, hr⟩ := by
      intro h
      have := congrArg Fin.val (Option.some.inj h)
      dsimp at this
      omega
    rw [q62 hne, ih (Nat.le_of_succ_le hr) (by omega)]

lemma q78 {m : ℕ} (r : ℕ) (hr : r ≤ m) (c₁ c₂ : ℝ)
    (P₁ P₂ : MvPolynomial (Option (Fin m)) ℝ) :
    q6 r hr (c₁ • P₁ + c₂ • P₂) = c₁ • q6 r hr P₁ + c₂ • q6 r hr P₂ := by
  induction r with
  | zero => rfl
  | succ t iht =>
    simp only [q6, iht (Nat.le_of_succ_le hr), q15, map_add, smul_add]
    have hsmul : ∀ (c : ℝ) (P : MvPolynomial (Option (Fin m)) ℝ),
        MvPolynomial.pderiv (some ⟨t, hr⟩) (c • P) = c • MvPolynomial.pderiv (some ⟨t, hr⟩) P := by
      intro c P
      ext d
      simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_smul, smul_eq_mul]
      ring
    rw [hsmul, hsmul]
    abel

lemma q71 {m : ℕ} (r : ℕ) (hr : r ≤ m) (c₁ c₂ : ℝ)
    (P₁ P₂ : MvPolynomial (Option (Fin m)) ℝ) :
    q10 r hr (c₁ • P₁ + c₂ • P₂) =
      c₁ • q10 r hr P₁ + c₂ • q10 r hr P₂ := by
  induction r with
  | zero => rfl
  | succ t iht =>
    simp only [q10, iht (Nat.le_of_succ_le hr), map_add, map_smul]

/-- Split variable i as Polynomial.X over MvPolynomial ι ℝ. -/
noncomputable def q12 {ι : Type} [DecidableEq ι] (i : ι) :
    MvPolynomial ι ℝ →ₐ[ℝ] Polynomial (MvPolynomial ι ℝ) :=
  MvPolynomial.aeval (Function.update (fun j => Polynomial.C (MvPolynomial.X j)) i Polynomial.X)

lemma q38 {ι : Type} [DecidableEq ι] (i : ι) (P : MvPolynomial ι ℝ) :
    (q12 i P).eval 0 = q8 i P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [q12, q8]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    by_cases hki : k = i
    · subst hki; simp [q12, q8]
    · simp [q12, q8, hki]

lemma q74 {ι : Type} [DecidableEq ι] (i : ι) (P : MvPolynomial ι ℝ) :
    (q12 i P).derivative = q12 i (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [q12]
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, map_add, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, MvPolynomial.pderiv_X]
    by_cases hki : k = i
    · subst hki
      simp only [Pi.single_eq_same, map_one, q12, MvPolynomial.aeval_X,
        Function.update_self, Polynomial.derivative_X]
      ring
    · simp only [Pi.single_eq_of_ne hki, map_zero, q12, MvPolynomial.aeval_X,
        Function.update_of_ne hki, Polynomial.derivative_C]
      ring

lemma q42 {ι : Type} [DecidableEq ι] (i : ι) (P : MvPolynomial ι ℝ) :
    q8 i (q15 i P) = (q12 i P).coeff 0 + (q12 i P).coeff 1 := by
  unfold q15
  rw [map_add, ← q38, ← q38, ← q74]
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative]
  simp

lemma q54 {ι : Type} [DecidableEq ι] (i : ι) (P : MvPolynomial ι ℝ)
    (hP : ∀ d, P.coeff d ≠ 0 → d i = 0) : q12 i P = Polynomial.C P := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdi : d i = 0 := hP d (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, map_prod]
  simp only [q12, MvPolynomial.aeval_C]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  have hki : k ≠ i := by
    intro heq; subst heq
    exact Finsupp.mem_support_iff.mp hk hdi
  simp [hki]

lemma q58 {ι : Type} [DecidableEq ι] (j : ι) (i : ι) (hij : j ≠ i) :
    ∀ d, (MvPolynomial.X j : MvPolynomial ι ℝ).coeff d ≠ 0 → d i = 0 := by
  intro d hd
  rw [MvPolynomial.coeff_X] at hd
  split_ifs at hd with h
  · rw [← h, Finsupp.single_eq_of_ne hij.symm]
  · exact (hd rfl).elim

lemma coeff_C_zero {ι : Type} [DecidableEq ι] (r : ℝ) (i : ι) :
    ∀ d, (MvPolynomial.C r : MvPolynomial ι ℝ).coeff d ≠ 0 → d i = 0 := by
  intro d hd
  rw [MvPolynomial.coeff_C] at hd
  split_ifs at hd with h
  · rw [← h]; simp
  · exact (hd rfl).elim

lemma q72 {ι : Type} {P Q : MvPolynomial ι ℝ} {i : ι}
    (hP : ∀ d, P.coeff d ≠ 0 → d i = 0) (hQ : ∀ d, Q.coeff d ≠ 0 → d i = 0) :
    ∀ d, (P + Q).coeff d ≠ 0 → d i = 0 := by
  intro d hd
  rw [MvPolynomial.coeff_add] at hd
  by_cases h1 : P.coeff d ≠ 0
  · exact hP d h1
  · push Not at h1
    rw [h1, zero_add] at hd
    exact hQ d hd

lemma q82 {ι α : Type} {s : Finset α} {f : α → MvPolynomial ι ℝ} {i : ι}
    (hf : ∀ a ∈ s, ∀ d, (f a).coeff d ≠ 0 → d i = 0) :
    ∀ d, (∑ a ∈ s, f a).coeff d ≠ 0 → d i = 0 := by
  intro d hd
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact hf a ha d hne

lemma q83 {ι : Type} [DecidableEq ι] {P Q : MvPolynomial ι ℝ} {i : ι}
    (hP : ∀ d, P.coeff d ≠ 0 → d i = 0) (hQ : ∀ d, Q.coeff d ≠ 0 → d i = 0) :
    ∀ d, (P * Q).coeff d ≠ 0 → d i = 0 := by
  intro d hd
  rw [MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have h1 : P.coeff d₁ ≠ 0 := fun h => hne (by simp [h])
  have h2 : Q.coeff d₂ ≠ 0 := fun h => hne (by simp [h])
  have hsum : d₁ + d₂ = d := by simpa using hmem
  rw [← hsum, Finsupp.add_apply, hP d₁ h1, hQ d₂ h2, add_zero]

/-- Single-step mixed expectation on a determinant over MvPolynomial. -/
lemma q43 {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [DecidableEq ι]
    (i : ι) (M : Matrix V V (MvPolynomial ι ℝ))
    (hM : ∀ a b d, (M a b).coeff d ≠ 0 → d i = 0)
    (u₁ u₂ : V → ℝ) (p : ℝ) :
    let B : Matrix V V ℝ := p • q0 u₁ + (1 - p) • q0 u₂
    q8 i (q15 i (M + (MvPolynomial.X i : MvPolynomial ι ℝ) • B.map MvPolynomial.C).det) =
      p • (M + (q0 u₁).map MvPolynomial.C).det +
      (1 - p) • (M + (q0 u₂).map MvPolynomial.C).det := by
  intro B
  rw [q42]
  let φ : MvPolynomial ι ℝ →+* Polynomial (MvPolynomial ι ℝ) := (q12 i).toRingHom
  have hdet : q12 i (M + (MvPolynomial.X i : MvPolynomial ι ℝ) • B.map MvPolynomial.C).det =
      (M.map Polynomial.C +
        (Polynomial.X : Polynomial (MvPolynomial ι ℝ)) • (B.map MvPolynomial.C).map Polynomial.C).det := by
    have h1 : q12 i (M + (MvPolynomial.X i : MvPolynomial ι ℝ) • B.map MvPolynomial.C).det =
        (φ.mapMatrix (M + (MvPolynomial.X i : MvPolynomial ι ℝ) • B.map MvPolynomial.C)).det :=
      RingHom.map_det φ _
    rw [h1]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    rw [q54 i (M a b) (hM a b)]
    simp [q12]
  rw [hdet]
  have hB_map : B.map (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ) =
      p • q0 (fun v => (MvPolynomial.C (u₁ v) : MvPolynomial ι ℝ)) +
      (1 - p) • q0 (fun v => (MvPolynomial.C (u₂ v) : MvPolynomial ι ℝ)) := by
    ext a b
    simp only [B, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, q0,
      Matrix.of_apply, smul_eq_mul, map_add, map_mul, MvPolynomial.smul_eq_C_mul]
  rw [hB_map]
  have hstep := q61 M (fun v => (MvPolynomial.C (u₁ v) : MvPolynomial ι ℝ))
    (fun v => (MvPolynomial.C (u₂ v) : MvPolynomial ι ℝ)) p
  have h1 : (q0 u₁).map (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ) =
      q0 (fun v => (MvPolynomial.C (u₁ v) : MvPolynomial ι ℝ)) := by
    ext a b; simp [q0]
  have h2 : (q0 u₂).map (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ) =
      q0 (fun v => (MvPolynomial.C (u₂ v) : MvPolynomial ι ℝ)) := by
    ext a b; simp [q0]
  rw [h1, h2]
  exact hstep

/-- Main algebraic identity (Lemma D): iterating 1 + ∂_{some k} and setting some-vars to 0 gives expected det. -/
lemma q63 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (u₁ u₂ : Fin m → V → ℝ) (p : Fin m → ℝ) :
    let B : Fin m → Matrix V V ℝ := fun k => p k • q0 (u₁ k) + (1 - p k) • q0 (u₂ k)
    ∀ (r : ℕ) (hr : r ≤ m) (M : Matrix V V (MvPolynomial (Option (Fin m)) ℝ)),
      (∀ (j : Fin r) a b d, (M a b).coeff d ≠ 0 → d (some ⟨j.1, lt_of_lt_of_le j.2 hr⟩) = 0) →
      q10 r hr (q6 r hr
        (M + ∑ j : Fin r, (MvPolynomial.X (some ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :
          MvPolynomial (Option (Fin m)) ℝ) • (B ⟨j.1, lt_of_lt_of_le j.2 hr⟩).map MvPolynomial.C).det) =
      ∑ s : Fin r → Bool,
        (∏ j : Fin r, if s j then p ⟨j.1, lt_of_lt_of_le j.2 hr⟩
          else 1 - p ⟨j.1, lt_of_lt_of_le j.2 hr⟩) •
        (M + ∑ j : Fin r, (q0 (if s j then u₁ ⟨j.1, lt_of_lt_of_le j.2 hr⟩
          else u₂ ⟨j.1, lt_of_lt_of_le j.2 hr⟩)).map MvPolynomial.C).det := by
  intro B r
  induction r with
  | zero =>
    intro _ M _
    simp [q10, q6]
  | succ r ih =>
    intro hr M hM
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    set klast : Fin m := ⟨r, hr⟩
    set M' : Matrix V V (MvPolynomial (Option (Fin m)) ℝ) :=
      M + ∑ j : Fin r, (MvPolynomial.X (some ⟨j.1, lt_of_lt_of_le j.2 hr'⟩) :
        MvPolynomial (Option (Fin m)) ℝ) • (B ⟨j.1, lt_of_lt_of_le j.2 hr'⟩).map MvPolynomial.C
    have hsum_split :
        M + ∑ j : Fin (r + 1), (MvPolynomial.X (some ⟨j.1, lt_of_lt_of_le j.2 hr⟩) :
          MvPolynomial (Option (Fin m)) ℝ) • (B ⟨j.1, lt_of_lt_of_le j.2 hr⟩).map MvPolynomial.C =
        M' + (MvPolynomial.X (some klast) : MvPolynomial (Option (Fin m)) ℝ) •
          (B klast).map MvPolynomial.C := by
      rw [Fin.sum_univ_castSucc, add_assoc]
      rfl
    have hM'_indep : ∀ a b d, (M' a b).coeff d ≠ 0 → d (some klast) = 0 := by
      intro a b d hd
      simp only [M', Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul] at hd
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin r)), ∀ d',
          ((MvPolynomial.X (some (⟨j.1, lt_of_lt_of_le j.2 hr'⟩ : Fin m)) :
            MvPolynomial (Option (Fin m)) ℝ) * MvPolynomial.C (B ⟨j.1, lt_of_lt_of_le j.2 hr'⟩ a b)).coeff d' ≠ 0 →
          d' (some klast) = 0 := by
        intro j _
        apply q83
        · apply q58
          intro heq
          have hval : j.1 = r := congrArg Fin.val (Option.some.inj heq)
          omega
        · exact coeff_C_zero _ _
      exact q72 (hM ⟨r, Nat.lt_succ_self r⟩ a b) (q82 hterm) d hd
    simp only [q10, q6]
    rw [hsum_split, q37 r hr' klast, q41 r hr' klast,
      q48 r hr' klast (le_refl r)]
    rw [q43 (some klast) M' hM'_indep (u₁ klast) (u₂ klast) (p klast)]
    rw [q78, q71]
    have hreassoc : ∀ u : V → ℝ,
        M' + (q0 u).map MvPolynomial.C =
          (M + (q0 u).map MvPolynomial.C) +
          ∑ j : Fin r, (MvPolynomial.X (some ⟨j.1, lt_of_lt_of_le j.2 hr'⟩) :
            MvPolynomial (Option (Fin m)) ℝ) • (B ⟨j.1, lt_of_lt_of_le j.2 hr'⟩).map MvPolynomial.C := by
      intro u; simp only [M']; abel
    have hM_plus : ∀ (u : V → ℝ) (j : Fin r) (a b : V) (d : Option (Fin m) →₀ ℕ),
        ((M + (q0 u).map (MvPolynomial.C : ℝ →+* MvPolynomial (Option (Fin m)) ℝ)) a b).coeff d ≠ 0 →
        d (some ⟨j.1, lt_of_lt_of_le j.2 hr'⟩) = 0 := by
      intro u j a b d hd
      simp only [Matrix.add_apply, Matrix.map_apply] at hd
      exact q72 (hM ⟨j.1, Nat.lt_succ_of_lt j.2⟩ a b) (coeff_C_zero _ _) d hd
    rw [hreassoc (u₁ klast), hreassoc (u₂ klast),
      ih hr' _ (hM_plus (u₁ klast)), ih hr' _ (hM_plus (u₂ klast))]
    rw [Finset.smul_sum, Finset.smul_sum]
    have hbool_split :
        ∑ s : Fin (r + 1) → Bool,
          (∏ j : Fin (r + 1), if s j then p ⟨j.1, lt_of_lt_of_le j.2 hr⟩
            else 1 - p ⟨j.1, lt_of_lt_of_le j.2 hr⟩) •
          (M + ∑ j : Fin (r + 1), (q0 (if s j then u₁ ⟨j.1, lt_of_lt_of_le j.2 hr⟩
            else u₂ ⟨j.1, lt_of_lt_of_le j.2 hr⟩)).map MvPolynomial.C).det =
        (∑ s : Fin r → Bool,
          (p klast * ∏ j : Fin r, if s j then p ⟨j.1, lt_of_lt_of_le j.2 hr'⟩
            else 1 - p ⟨j.1, lt_of_lt_of_le j.2 hr'⟩) •
          ((M + (q0 (u₁ klast)).map MvPolynomial.C) +
            ∑ j : Fin r, (q0 (if s j then u₁ ⟨j.1, lt_of_lt_of_le j.2 hr'⟩
              else u₂ ⟨j.1, lt_of_lt_of_le j.2 hr'⟩)).map MvPolynomial.C).det) +
        (∑ s : Fin r → Bool,
          ((1 - p klast) * ∏ j : Fin r, if s j then p ⟨j.1, lt_of_lt_of_le j.2 hr'⟩
            else 1 - p ⟨j.1, lt_of_lt_of_le j.2 hr'⟩) •
          ((M + (q0 (u₂ klast)).map MvPolynomial.C) +
            ∑ j : Fin r, (q0 (if s j then u₁ ⟨j.1, lt_of_lt_of_le j.2 hr'⟩
              else u₂ ⟨j.1, lt_of_lt_of_le j.2 hr'⟩)).map MvPolynomial.C).det) := by
      let e : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
        { toFun := fun s => (s (Fin.last r), fun j => s j.castSucc)
          invFun := fun ⟨b, s'⟩ => Fin.snoc s' b
          left_inv := fun s => by
            funext j
            refine Fin.lastCases ?_ ?_ j
            · simp
            · intro i; simp
          right_inv := fun ⟨b, s'⟩ => by
            ext
            · simp
            · simp }
      rw [Fintype.sum_equiv e _ (fun ⟨b, s'⟩ =>
        ((if b then p klast else 1 - p klast) *
          ∏ j : Fin r, if s' j then p ⟨j.1, lt_of_lt_of_le j.2 hr'⟩
            else 1 - p ⟨j.1, lt_of_lt_of_le j.2 hr'⟩) •
        ((M + (q0 (if b then u₁ klast else u₂ klast)).map MvPolynomial.C) +
          ∑ j : Fin r, (q0 (if s' j then u₁ ⟨j.1, lt_of_lt_of_le j.2 hr'⟩
            else u₂ ⟨j.1, lt_of_lt_of_le j.2 hr'⟩)).map MvPolynomial.C).det)]
      · rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp
      · intro s
        congr 1
        · rw [Fin.prod_univ_castSucc, mul_comm]
          rfl
        · congr 1
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_last, Fin.val_castSucc]
          abel
    rw [hbool_split]
    congr 1 <;> (apply Finset.sum_congr rfl; intro s _; rw [smul_smul])

lemma q55 {m : ℕ} (r : ℕ) (hr : r ≤ m)
    (Q : MvPolynomial (Option (Fin m)) ℝ) :
    q5 (fun _ : Fin m => (0 : ℝ)) (q10 r hr Q) =
      q5 (fun _ : Fin m => (0 : ℝ)) Q := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [q10]
    have h1 : ∀ P : MvPolynomial (Option (Fin m)) ℝ,
        q5 (fun _ : Fin m => (0 : ℝ)) (q8 (some ⟨r, hr⟩) P) =
          q5 (fun _ : Fin m => (0 : ℝ)) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp [q5, q8]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp, map_mul]
        congr 1
        cases i with
        | none => simp [q5, q8]
        | some k =>
          by_cases h : k = ⟨r, hr⟩
          · subst h; simp [q5, q8]
          · simp [q5, q8, h]
    rw [h1, ih (Nat.le_of_succ_le hr)]

/-- Corollary: specializing q6 m to 0 gives the exact expected characteristic polynomial (shifted). -/
lemma q49 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (u₁ u₂ : Fin m → V → ℝ) (p : Fin m → ℝ) :
    let B : Fin m → Matrix V V ℝ := fun k => p k • q0 (u₁ k) + (1 - p k) • q0 (u₂ k)
    q5 (fun _ : Fin m => (0 : ℝ)) (q6 m (le_refl m) (q3 B).det) =
      ∑ s : Fin m → Bool,
        (∏ k : Fin m, if s k then p k else 1 - p k) •
        ((Polynomial.X : Polynomial ℝ) • (1 : Matrix V V (Polynomial ℝ)) +
          ∑ k : Fin m, (q0 (if s k then u₁ k else u₂ k)).map Polynomial.C).det := by
  intro B
  rw [← q55 m (le_refl m)]
  have hM0 : (q3 B) =
      (MvPolynomial.X none : MvPolynomial (Option (Fin m)) ℝ) •
        (1 : Matrix V V (MvPolynomial (Option (Fin m)) ℝ)) +
      ∑ j : Fin m, (MvPolynomial.X (some ⟨j.1, lt_of_lt_of_le j.2 (le_refl m)⟩) :
        MvPolynomial (Option (Fin m)) ℝ) •
        (B ⟨j.1, lt_of_lt_of_le j.2 (le_refl m)⟩).map MvPolynomial.C := by
    rfl
  have hindep : ∀ (j : Fin m) (a b : V) d,
      (((MvPolynomial.X none : MvPolynomial (Option (Fin m)) ℝ) •
        (1 : Matrix V V (MvPolynomial (Option (Fin m)) ℝ))) a b).coeff d ≠ 0 →
      d (some ⟨j.1, lt_of_lt_of_le j.2 (le_refl m)⟩) = 0 := by
    intro j a b d hd
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hd
    split_ifs at hd with hab
    · rw [mul_one] at hd
      exact q58 none _ (by simp) d hd
    · simp at hd
  rw [hM0, q63 u₁ u₂ p m (le_refl m) _ hindep]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul]
  congr 1
  let φ : MvPolynomial (Option (Fin m)) ℝ →+* Polynomial ℝ :=
    (q5 (fun _ : Fin m => (0 : ℝ))).toRingHom
  have h1 : q5 (fun _ : Fin m => (0 : ℝ))
      ((MvPolynomial.X none : MvPolynomial (Option (Fin m)) ℝ) •
          (1 : Matrix V V (MvPolynomial (Option (Fin m)) ℝ)) +
        ∑ j : Fin m, (q0 (if s j then u₁ ⟨j.1, lt_of_lt_of_le j.2 (le_refl m)⟩
          else u₂ ⟨j.1, lt_of_lt_of_le j.2 (le_refl m)⟩)).map MvPolynomial.C).det =
      (φ.mapMatrix _).det := RingHom.map_det φ _
  rw [h1]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, smul_eq_mul, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_add, map_mul, map_sum, q5, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Option.elim'_none, Polynomial.algebraMap_eq]
  split_ifs <;> simp

end MixedCharpoly

open OMA.S_arxiv_2609_15591

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

lemma q64 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.Colorable 2) (σ : V → V → ℝ) (μ : ℝ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) (-μ) := by
  obtain ⟨col⟩ := hbip
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  let τ : V → ℝ := fun u => if col u = 0 then 1 else -1
  let w : V → ℝ := fun u => τ u * v u
  have hτ_ne : ∀ u, τ u ≠ 0 := by
    intro u; simp only [τ]; split_ifs <;> norm_num
  have hτ_adj : ∀ u j, G.Adj u j → τ j = - τ u := by
    intro u j hadj
    have hne : col u ≠ col j := col.valid hadj
    simp only [τ]
    generalize hu : col u = a at hne ⊢
    generalize hj : col j = b at hne ⊢
    fin_cases a <;> fin_cases b <;> simp_all
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv.2
    funext u
    have hu : τ u * v u = 0 := congrFun h0 u
    exact (mul_eq_zero.mp hu).resolve_left (hτ_ne u)
  have happ : Matrix.toLin' (signedAdj G σ) v = μ • v := hv.apply_eq_smul
  have hw_app : Matrix.toLin' (signedAdj G σ) w = (-μ) • w := by
    funext u
    rw [Matrix.toLin'_apply] at happ ⊢
    have hrow := congrFun happ u
    simp only [Matrix.mulVec, dotProduct, signedAdj, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, w] at hrow ⊢
    have hsum : ∑ j : V, (if G.Adj u j then σ u j else 0) * (τ j * v j) =
        - τ u * ∑ j : V, (if G.Adj u j then σ u j else 0) * v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with hadj
      · rw [hτ_adj u j hadj]; ring
      · ring
    rw [hsum, hrow]
    ring
  have hevec : Module.End.HasEigenvector (Matrix.toLin' (signedAdj G σ)) (-μ) w := by
    rw [Module.End.hasEigenvector_iff]
    exact ⟨by rw [Module.End.mem_eigenspace_iff]; exact hw_app, hw_ne⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector hevec

lemma q20 (A : Matrix V V ℝ) (μ : ℝ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    A.charpoly.eval μ = 0 := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have happ : A.mulVec v = μ • v := by
    have := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at this
  have hmul : (μ • (1 : Matrix V V ℝ) - A).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, happ, sub_self]
  have hdet : (μ • (1 : Matrix V V ℝ) - A).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv.2, hmul⟩
  let ev : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom μ
  have hev : A.charpoly.eval μ = (ev.mapMatrix A.charmatrix).det := by
    rw [Matrix.charpoly]
    exact RingHom.map_det ev A.charmatrix
  rw [hev]
  have hmat : ev.mapMatrix A.charmatrix = μ • (1 : Matrix V V ℝ) - A := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ev, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
    split_ifs <;> simp
  rw [hmat, hdet]

def q21 (a b : V) : V → ℝ :=
  fun w => (if w = a then 1 else 0) - (if w = b then 1 else 0)

def q22 (a b : V) : V → ℝ :=
  fun w => (if w = a then 1 else 0) + (if w = b then 1 else 0)

lemma q28 (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hreg : G.IsRegularOfDegree d)
    (idx : V ≃ Fin (Fintype.card V)) (s : q2 G idx → Bool) :
    ∑ e : q2 G idx,
      q0 (if s e then q21 e.1.1 e.1.2 else q22 e.1.1 e.1.2) =
    (d : ℝ) • (1 : Matrix V V ℝ) - signedAdj G (q4 G idx s) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, signedAdj, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, mul_one, G.loopless.irrefl i, ite_false, sub_zero]
    have hterm : ∀ e : q2 G idx,
        q0 (if s e then q21 e.1.1 e.1.2 else q22 e.1.1 e.1.2) i i =
          if e.1.1 = i ∨ e.1.2 = i then 1 else 0 := by
      intro e
      have hne : e.1.1 ≠ e.1.2 := by
        have he := e.2
        simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact G.ne_of_adj he.1
      simp only [q0, Matrix.of_apply]
      cases s e <;> simp only [Bool.false_eq_true, ite_true, ite_false, q21, q22]
      · by_cases h1 : i = e.1.1
        · subst h1; simp [hne]
        · by_cases h2 : i = e.1.2
          · subst h2; simp [Ne.symm hne]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      · by_cases h1 : i = e.1.1
        · subst h1; simp [hne]
        · by_cases h2 : i = e.1.2
          · subst h2; simp [Ne.symm hne]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun e : q2 G idx => e.1.1 = i ∨ e.1.2 = i)).card =
        (G.neighborFinset i).card := by
      refine Finset.card_bij
        (fun e _ => if e.1.1 = i then e.1.2 else e.1.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hed := e.2
        simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and] at hed
        rw [SimpleGraph.mem_neighborFinset]
        split_ifs with h1
        · rw [← h1]; exact hed.1
        · have h2 : e.1.2 = i := he.resolve_left h1
          rw [← h2]; exact hed.1.symm
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        have hd₁ := e₁.2
        have hd₂ := e₂.2
        simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
        apply Subtype.ext
        by_cases h1 : e₁.1.1 = i <;> by_cases h2 : e₂.1.1 = i
        · simp only [h1, h2, ite_true] at heq
          exact Prod.ext (h1.trans h2.symm) heq
        · simp only [h1, h2, ite_true, ite_false] at heq
          have h2' : e₂.1.2 = i := he₂.resolve_left h2
          exfalso
          have hlt1 : idx i < idx e₁.1.2 := h1 ▸ hd₁.2
          have hlt2 : idx e₂.1.1 < idx i := h2' ▸ hd₂.2
          rw [heq] at hlt1
          exact lt_asymm hlt1 hlt2
        · simp only [h1, h2, ite_true, ite_false] at heq
          have h1' : e₁.1.2 = i := he₁.resolve_left h1
          exfalso
          have hlt1 : idx e₁.1.1 < idx i := h1' ▸ hd₁.2
          have hlt2 : idx i < idx e₂.1.2 := h2 ▸ hd₂.2
          rw [← heq] at hlt2
          exact lt_asymm hlt1 hlt2
        · simp only [h1, h2, ite_false] at heq
          have h1' : e₁.1.2 = i := he₁.resolve_left h1
          have h2' : e₂.1.2 = i := he₂.resolve_left h2
          exact Prod.ext heq (h1'.trans h2'.symm)
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        have hne : i ≠ v := G.ne_of_adj hv
        rcases lt_or_gt_of_ne (fun h => hne (idx.injective h)) with hlt | hgt
        · refine ⟨⟨(i, v), by simp [q2, hv, hlt]⟩, by simp, by simp⟩
        · refine ⟨⟨(v, i), by simp [q2, hv.symm, hgt]⟩, by simp, by simp [hne.symm]⟩
    rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, hreg i]
  · simp only [hij, ite_false, mul_zero, zero_sub]
    have hterm : ∀ e : q2 G idx,
        q0 (if s e then q21 e.1.1 e.1.2 else q22 e.1.1 e.1.2) i j =
          if (e.1.1 = i ∧ e.1.2 = j) ∨ (e.1.1 = j ∧ e.1.2 = i) then
            -(if s e then 1 else -1)
          else 0 := by
      intro e
      have hne : e.1.1 ≠ e.1.2 := by
        have he := e.2
        simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact G.ne_of_adj he.1
      simp only [q0, Matrix.of_apply]
      cases s e <;> simp only [Bool.false_eq_true, ite_true, ite_false, q21, q22]
      · by_cases ha : i = e.1.1 <;> by_cases hb : i = e.1.2 <;>
          by_cases hc : j = e.1.1 <;> by_cases hd : j = e.1.2 <;>
          simp_all [eq_comm]
      · by_cases ha : i = e.1.1 <;> by_cases hb : i = e.1.2 <;>
          by_cases hc : j = e.1.1 <;> by_cases hd : j = e.1.2 <;>
          simp_all [eq_comm]
    simp_rw [hterm]
    by_cases hadj : G.Adj i j
    · rw [if_pos hadj]
      rcases lt_or_gt_of_ne (fun h => hij (idx.injective h)) with hlt | hgt
      · have hmem : (i, j) ∈ q2 G idx := by simp [q2, hadj, hlt]
        have hnot : (j, i) ∉ q2 G idx := by
          simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and]
          intro ⟨_, hlt'⟩; exact lt_asymm hlt hlt'
        rw [Finset.sum_eq_single (⟨(i, j), hmem⟩ : q2 G idx)]
        · simp [q4, hmem]
        · intro e _ hne
          rw [if_neg]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hne (Subtype.ext (Prod.ext h1 h2))
          · have hpe : e.1 = (j, i) := Prod.ext h1 h2
            exact hnot (hpe ▸ e.2)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hmem : (j, i) ∈ q2 G idx := by simp [q2, hadj.symm, hgt]
        have hnot : (i, j) ∉ q2 G idx := by
          simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and]
          intro ⟨_, hlt'⟩; exact lt_asymm hgt hlt'
        rw [Finset.sum_eq_single (⟨(j, i), hmem⟩ : q2 G idx)]
        · simp [q4, hnot, hmem]
        · intro e _ hne
          rw [if_neg]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hpe : e.1 = (i, j) := Prod.ext h1 h2
            exact hnot (hpe ▸ e.2)
          · exact hne (Subtype.ext (Prod.ext h1 h2))
        · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hadj, neg_zero]
      apply Finset.sum_eq_zero
      intro e _
      rw [if_neg]
      have he := e.2
      simp only [q2, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hadj (h1 ▸ h2 ▸ he.1)
      · exact hadj (h1 ▸ h2 ▸ he.1).symm

end Helpers

section FinalAssembly

open OMA.S_arxiv_2609_15591

lemma q56 {m : ℕ} (r : ℕ) (hr : r ≤ m)
    {P : MvPolynomial (Option (Fin m)) ℝ} (hP : q18 P) :
    q18 (q6 r hr P) := by
  induction r with
  | zero => exact hP
  | succ r ih =>
    have hih : q18 (q6 r (Nat.le_of_succ_le hr) P) := ih (Nat.le_of_succ_le hr)
    exact q60 (k := (some ⟨r, hr⟩ : Option (Fin m)))
      (P := q6 r (Nat.le_of_succ_le hr) P) hih

noncomputable def q7 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (u₁ u₂ : Fin m → V → ℝ) (p : Fin m → ℝ) : Polynomial ℝ :=
  ∑ s : Fin m → Bool,
    (∏ k : Fin m, if s k then p k else 1 - p k) •
    ((Polynomial.X : Polynomial ℝ) • (1 : Matrix V V (Polynomial ℝ)) +
      ∑ k : Fin m, (q0 (if s k then u₁ k else u₂ k)).map Polynomial.C).det

lemma q24 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (u₁ u₂ : Fin m → V → ℝ) (p : Fin m → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k ≤ 1) :
    (q7 u₁ u₂ p).Monic ∧
    (q7 u₁ u₂ p).natDegree = Fintype.card V ∧
    (q7 u₁ u₂ p).Splits := by
  let B : Fin m → Matrix V V ℝ := fun k => p k • q0 (u₁ k) + (1 - p k) • q0 (u₂ k)
  have hB_psd : ∀ k (v : V → ℂ), ∃ r : ℝ, 0 ≤ r ∧
      (∑ i : V, ∑ j : V, star (v i) * ((B k i j : ℝ) : ℂ) * v j) = (r : ℂ) :=
    fun k v => q67 (u₁ k) (u₂ k) (p k) (hp k).1 (hp k).2 v
  have hst : q18 (q6 m (le_refl m) (q3 B).det) :=
    q56 m (le_refl m) (q59 B hB_psd)
  have hmon_none : q13 (Fintype.card V) (q6 m (le_refl m) (q3 B).det) :=
    q40 m (le_refl m) (q47 B)
  have hspec := q34 hst (q53 hmon_none)
  have heq : q5 (fun _ : Fin m => (0 : ℝ)) (q6 m (le_refl m) (q3 B).det) =
      q7 u₁ u₂ p := q49 u₁ u₂ p
  rwa [heq] at hspec

lemma q32 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (u₁ u₂ : Fin m → V → ℝ) (p : Fin m → ℝ) (k₀ : Fin m) (t : ℝ) :
    q7 u₁ u₂ (Function.update p k₀ t) =
      Polynomial.C t * q7 u₁ u₂ (Function.update p k₀ 1) +
      Polynomial.C (1 - t) * q7 u₁ u₂ (Function.update p k₀ 0) := by
  unfold q7
  simp only [← Polynomial.smul_eq_C_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hrest : ∀ c : ℝ,
      ∏ x ∈ Finset.univ.erase k₀, (if s x then Function.update p k₀ c x else 1 - Function.update p k₀ c x) =
      ∏ x ∈ Finset.univ.erase k₀, (if s x then p x else 1 - p x) := by
    intro c
    apply Finset.prod_congr rfl
    intro x hx
    have hne : x ≠ k₀ := (Finset.mem_erase.mp hx).1
    simp [hne]
  rw [hrest t, hrest 1, hrest 0]
  cases s k₀ <;> simp

lemma q29 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hreg : G.IsRegularOfDegree d)
    (idx : V ≃ Fin (Fintype.card V))
    (eEquiv : Fin (q2 G idx).card ≃ q2 G idx)
    (s : Fin (q2 G idx).card → Bool) (y : ℝ) :
    let u₁ : Fin (q2 G idx).card → V → ℝ :=
      fun k => q21 (eEquiv k).1.1 (eEquiv k).1.2
    let u₂ : Fin (q2 G idx).card → V → ℝ :=
      fun k => q22 (eEquiv k).1.1 (eEquiv k).1.2
    (((Polynomial.X : Polynomial ℝ) • (1 : Matrix V V (Polynomial ℝ)) +
      ∑ k : Fin (q2 G idx).card, (q0 (if s k then u₁ k else u₂ k)).map Polynomial.C).det).eval y =
    (signedAdj G (q4 G idx (s ∘ eEquiv.symm))).charpoly.eval (y + (d : ℝ)) := by
  intro u₁ u₂
  let ev1 : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom y
  let ev2 : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom (y + (d : ℝ))
  have h1 : (((Polynomial.X : Polynomial ℝ) • (1 : Matrix V V (Polynomial ℝ)) +
      ∑ k : Fin (q2 G idx).card, (q0 (if s k then u₁ k else u₂ k)).map Polynomial.C).det).eval y =
      (ev1.mapMatrix ((Polynomial.X : Polynomial ℝ) • (1 : Matrix V V (Polynomial ℝ)) +
        ∑ k : Fin (q2 G idx).card, (q0 (if s k then u₁ k else u₂ k)).map Polynomial.C)).det :=
    RingHom.map_det ev1 _
  have h2 : (signedAdj G (q4 G idx (s ∘ eEquiv.symm))).charpoly.eval (y + (d : ℝ)) =
      (ev2.mapMatrix (signedAdj G (q4 G idx (s ∘ eEquiv.symm))).charmatrix).det := by
    rw [Matrix.charpoly]
    exact RingHom.map_det ev2 _
  rw [h1, h2]
  congr 1
  have hsum : ∑ k : Fin (q2 G idx).card, q0 (if s k then u₁ k else u₂ k) =
      (d : ℝ) • (1 : Matrix V V ℝ) - signedAdj G (q4 G idx (s ∘ eEquiv.symm)) := by
    have hrew := q28 G d hreg idx (s ∘ eEquiv.symm)
    rw [← hrew]
    refine Fintype.sum_equiv eEquiv _ _ fun k => ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply, u₁, u₂]
  ext i j
  have hsum_ij := congrFun (congrFun hsum i) j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, smul_eq_mul, ev1, ev2, Polynomial.coe_evalRingHom, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_finsetSum] at hsum_ij ⊢
  split_ifs with hij
  · simp only [hij, ite_true, mul_one, Polynomial.eval_one, Polynomial.eval_X] at hsum_ij ⊢
    linarith
  · simp only [hij, ite_false, mul_zero, zero_sub, Polynomial.eval_zero] at hsum_ij ⊢
    linarith

lemma q65 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (idx : V ≃ Fin (Fintype.card V))
    (eEquiv : Fin (q2 G idx).card ≃ q2 G idx) :
    let u₁ : Fin (q2 G idx).card → V → ℝ :=
      fun k => q21 (eEquiv k).1.1 (eEquiv k).1.2
    let u₂ : Fin (q2 G idx).card → V → ℝ :=
      fun k => q22 (eEquiv k).1.1 (eEquiv k).1.2
    ∀ y : ℝ, 2 * Real.sqrt ((d : ℝ) - 1) - (d : ℝ) < y →
      0 < (q7 u₁ u₂ (fun _ => (1 / 2 : ℝ))).eval y := by
  intro u₁ u₂ y hy
  unfold q7
  rw [Polynomial.eval_finsetSum]
  have hprod_half : ∀ s : Fin (q2 G idx).card → Bool,
      (∏ k : Fin (q2 G idx).card, if s k then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) =
      1 / (2 : ℝ) ^ (q2 G idx).card := by
    intro s
    have hterm : ∀ k : Fin (q2 G idx).card,
        (if s k then (1 / 2 : ℝ) else 1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by
      intro k; cases s k <;> norm_num
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [one_div_pow]
  simp_rw [Polynomial.eval_smul, smul_eq_mul, hprod_half]
  have hshift : ∀ s : Fin (q2 G idx).card → Bool,
      (((Polynomial.X : Polynomial ℝ) • (1 : Matrix V V (Polynomial ℝ)) +
        ∑ k : Fin (q2 G idx).card, (q0 (if s k then u₁ k else u₂ k)).map Polynomial.C).det).eval y =
      (signedAdj G (q4 G idx (s ∘ eEquiv.symm))).charpoly.eval (y + (d : ℝ)) :=
    fun s => q29 G d hreg idx eEquiv s y
  simp_rw [hshift, ← Finset.mul_sum]
  let fEquiv : (Fin (q2 G idx).card → Bool) ≃ (q2 G idx → Bool) :=
    Equiv.arrowCongr eEquiv (Equiv.refl Bool)
  have hsum_eq :
      ∑ s : Fin (q2 G idx).card → Bool,
        (signedAdj G (q4 G idx (s ∘ eEquiv.symm))).charpoly.eval (y + (d : ℝ)) =
      ∑ s : q2 G idx → Bool,
        (signedAdj G (q4 G idx s)).charpoly.eval (y + (d : ℝ)) := by
    refine Fintype.sum_equiv fEquiv _ _ fun s => ?_
    rfl
  rw [hsum_eq, ← Polynomial.eval_finsetSum, ← smul_eq_mul, ← Polynomial.eval_smul,
    q85 G idx]
  exact q84 G d hd (fun v => le_of_eq (hreg v)) (y + (d : ℝ)) (by linarith)

lemma q57 {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
    (u₁ u₂ : Fin m → V → ℝ) (B : ℝ)
    (hinit : ∀ y : ℝ, B < y → 0 < (q7 u₁ u₂ (fun _ => (1 / 2 : ℝ))).eval y) :
    ∃ s₀ : Fin m → Bool, ∀ y : ℝ, B < y →
      0 < (((Polynomial.X : Polynomial ℝ) • (1 : Matrix V V (Polynomial ℝ)) +
        ∑ k : Fin m, (q0 (if s₀ k then u₁ k else u₂ k)).map Polynomial.C).det).eval y := by
  have hind : ∀ r : ℕ, r ≤ m →
      ∃ p : Fin m → ℝ,
        (∀ k : Fin m, 0 ≤ p k ∧ p k ≤ 1) ∧
        (∀ k : Fin m, k.1 < r → p k = 0 ∨ p k = 1) ∧
        (∀ k : Fin m, r ≤ k.1 → p k = 1 / 2) ∧
        (∀ y : ℝ, B < y → 0 < (q7 u₁ u₂ p).eval y) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ => 1 / 2, fun _ => by norm_num, fun k hk => by omega, fun _ _ => rfl, hinit⟩
    | succ r ih =>
      intro hr
      obtain ⟨p, hp01, hplt, hpge, hpos⟩ := ih (Nat.le_of_succ_le hr)
      set k₀ : Fin m := ⟨r, hr⟩
      have hpk₀ : p k₀ = 1 / 2 := hpge k₀ (le_refl r)
      set p₁ := Function.update p k₀ (1 : ℝ)
      set p₀ := Function.update p k₀ (0 : ℝ)
      have hp₁01 : ∀ k, 0 ≤ p₁ k ∧ p₁ k ≤ 1 := by
        intro k; by_cases h : k = k₀ <;> simp [p₁, h, hp01 k]
      have hp₀01 : ∀ k, 0 ≤ p₀ k ∧ p₀ k ≤ 1 := by
        intro k; by_cases h : k = k₀ <;> simp [p₀, h, hp01 k]
      have hsp₁ := q24 u₁ u₂ p₁ hp₁01
      have hsp₀ := q24 u₁ u₂ p₀ hp₀01
      have hsplit_t : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (Polynomial.C t * q7 u₁ u₂ p₁ + Polynomial.C (1 - t) * q7 u₁ u₂ p₀).Splits := by
        intro t ht
        rw [← q32 u₁ u₂ p k₀ t]
        refine (q24 u₁ u₂ (Function.update p k₀ t) fun k => ?_).2.2
        by_cases h : k = k₀
        · subst h; simp [ht.1, ht.2]
        · simp [h, hp01 k]
      have hmid : ∀ y : ℝ, B < y →
          0 < (Polynomial.C (1 / 2 : ℝ) * q7 u₁ u₂ p₁ +
            Polynomial.C (1 / 2 : ℝ) * q7 u₁ u₂ p₀).eval y := by
        intro y hy
        have hupd := q32 u₁ u₂ p k₀ (1 / 2)
        have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
        have hself : Function.update p k₀ (1 / 2) = p := by
          rw [← hpk₀, Function.update_eq_self]
        rw [h12, hself] at hupd
        rw [← hupd]
        exact hpos y hy
      rcases q50 hsp₁.1 hsp₀.1 hsp₁.2.1 hsp₀.2.1 hsplit_t hmid with h1 | h0
      · refine ⟨p₁, hp₁01, ?_, ?_, h1⟩
        · intro k hk
          by_cases h : k = k₀
          · subst h; right; simp [p₁]
          · have hklt : k.1 < r := by
              have : k.1 ≠ r := fun heq => h (Fin.ext heq)
              omega
            simpa [p₁, h] using hplt k hklt
        · intro k hk
          have hne : k ≠ k₀ := fun h => by subst h; dsimp [k₀] at hk; omega
          simpa [p₁, hne] using hpge k (by omega)
      · refine ⟨p₀, hp₀01, ?_, ?_, h0⟩
        · intro k hk
          by_cases h : k = k₀
          · subst h; left; simp [p₀]
          · have hklt : k.1 < r := by
              have : k.1 ≠ r := fun heq => h (Fin.ext heq)
              omega
            simpa [p₀, h] using hplt k hklt
        · intro k hk
          have hne : k ≠ k₀ := fun h => by subst h; dsimp [k₀] at hk; omega
          simpa [p₀, hne] using hpge k (by omega)
  obtain ⟨p, _, hp01, _, hpos⟩ := hind m (le_refl m)
  let s₀ : Fin m → Bool := fun k => decide (p k = 1)
  have hexp_eq : q7 u₁ u₂ p =
      ((Polynomial.X : Polynomial ℝ) • (1 : Matrix V V (Polynomial ℝ)) +
        ∑ k : Fin m, (q0 (if s₀ k then u₁ k else u₂ k)).map Polynomial.C).det := by
    unfold q7
    rw [Finset.sum_eq_single s₀]
    · have hprod1 : (∏ k : Fin m, if s₀ k then p k else 1 - p k) = 1 := by
        apply Finset.prod_eq_one
        intro k _
        rcases hp01 k k.2 with h0 | h1
        · simp [s₀, h0]
        · simp [s₀, h1]
      rw [hprod1, one_smul]
    · intro s _ hne
      have hex : ∃ k : Fin m, s k ≠ s₀ k := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex
      have hprod0 : (∏ j : Fin m, if s j then p j else 1 - p j) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        rcases hp01 k k.2 with h0 | h1
        · have hs0 : s₀ k = false := by simp [s₀, h0]
          have hsk : s k = true := by cases h : s k <;> simp_all
          simp [hsk, h0]
        · have hs0 : s₀ k = true := by simp [s₀, h1]
          have hsk : s k = false := by cases h : s k <;> simp_all
          simp [hsk, h1]
      rw [hprod0, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  exact ⟨s₀, fun y hy => hexp_eq ▸ hpos y hy⟩

lemma h1_proof : OMA.R_arxiv_2609_15591_R1.H1 := by
  intro d hd V _ _ G _ hR hbip
  have hd2 : 2 ≤ d := by omega
  have hreg : G.IsRegularOfDegree d := hR.2.1
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eEquiv : Fin (q2 G idx).card ≃ q2 G idx :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (q2 G idx))).symm
  let u₁ : Fin (q2 G idx).card → V → ℝ :=
    fun k => q21 (eEquiv k).1.1 (eEquiv k).1.2
  let u₂ : Fin (q2 G idx).card → V → ℝ :=
    fun k => q22 (eEquiv k).1.1 (eEquiv k).1.2
  have hinit := q65 G d hd2 hreg idx eEquiv
  obtain ⟨s₀, hs₀⟩ := q57 u₁ u₂ (2 * Real.sqrt ((d : ℝ) - 1) - (d : ℝ)) hinit
  let σ : V → V → ℝ := q4 G idx (s₀ ∘ eEquiv.symm)
  refine ⟨σ, q31 G idx (s₀ ∘ eEquiv.symm), ?_⟩
  have hupper : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
      μ ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
    intro μ hμ
    by_contra hgt
    push Not at hgt
    have hpos := hs₀ (μ - (d : ℝ)) (by linarith)
    rw [q29 G d hreg idx eEquiv s₀ (μ - (d : ℝ)), sub_add_cancel] at hpos
    have hzero := q20 (signedAdj G σ) μ hμ
    linarith
  intro μ hμ
  rw [abs_le]
  refine ⟨?_, hupper μ hμ⟩
  have hneg := hupper (-μ) (q64 G hbip σ μ hμ)
  linarith

end FinalAssembly


end OMA_arxiv_2609_15591_R1_H1

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1.H1 :=
  OMA_arxiv_2609_15591_R1_H1.h1_proof

