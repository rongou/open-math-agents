import OMAStatements.S_mo_461420

open OMA.S_mo_461420

namespace OMA.P_mo_461420

lemma d_le_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : Copies V) (h : metricTable G x y ≤ 1) : x.1 = y.1 := by
  unfold metricTable at h
  split_ifs at h with h1 h2
  · rw [h1]
  · exact h2.1
  · omega

lemma d_le_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : Copies V) : metricTable G x y ≤ 2 := by
  unfold metricTable
  split_ifs <;> omega

lemma d_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : Copies V) : metricTable G x y = 0 ↔ x = y := by
  unfold metricTable
  split_ifs with h1 h2 <;> simp_all

lemma d_symm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : Copies V) : metricTable G x y = metricTable G y x := by
  unfold metricTable
  by_cases h : x = y
  · subst h; rfl
  · have h' : y ≠ x := Ne.symm h
    rw [if_neg h, if_neg h']
    by_cases ha : x.1 = y.1 ∧ G.Adj x.2 y.2
    · have hb : y.1 = x.1 ∧ G.Adj y.2 x.2 := ⟨ha.1.symm, ha.2.symm⟩
      rw [if_pos ha, if_pos hb]
    · have hb : ¬ (y.1 = x.1 ∧ G.Adj y.2 x.2) := fun hb => ha ⟨hb.1.symm, hb.2.symm⟩
      rw [if_neg ha, if_neg hb]

lemma d_tri {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y z : Copies V) : metricTable G x z ≤ metricTable G x y + metricTable G y z := by
  by_cases hxy : x = y
  · subst hxy
    have : metricTable G x x = 0 := (d_zero G x x).2 rfl
    omega
  by_cases hyz : y = z
  · subst hyz
    have : metricTable G y y = 0 := (d_zero G y y).2 rfl
    omega
  have h1 : metricTable G x y ≠ 0 := fun h => hxy ((d_zero G x y).1 h)
  have h2 : metricTable G y z ≠ 0 := fun h => hyz ((d_zero G y z).1 h)
  have h3 := d_le_two G x z
  omega

end OMA.P_mo_461420

open OMA.P_mo_461420 in
theorem OMA.solution : type_of% @OMA.S_mo_461420.main := by
  intro V _ _ _ G _
  dsimp only
  refine ⟨d_zero G, d_symm G, d_tri G, ?_⟩
  intro k
  constructor
  · intro h
    obtain ⟨cs, hcard, hcov⟩ := h (Classical.arbitrary _) 2 (by norm_num)
    have hn : cs.card ≤ (Finset.univ : Finset (Fin (Fintype.card V + 1))).card * k := by
      rw [Finset.card_univ, Fintype.card_fin]; exact hcard
    obtain ⟨i, _, hi⟩ := Finset.exists_card_fiber_le_of_card_le_mul (f := Prod.fst)
      Finset.univ_nonempty hn
    refine ⟨(cs.filter (fun y => y.1 = i)).image Prod.snd, Finset.card_image_le.trans hi, ?_⟩
    intro x
    have hb : ((metricTable G (Classical.arbitrary _) (i, x) : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast d_le_two G _ _
    obtain ⟨y, hy, hyx⟩ := hcov (i, x) hb
    have h1 : metricTable G y (i, x) ≤ 1 := by
      have e : (2:ℝ) / 2 = 1 := by norm_num
      rw [e] at hyx
      exact_mod_cast hyx
    have hy1 : y.1 = i := d_le_one G y (i, x) h1
    refine ⟨y.2, Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, hy1⟩, rfl⟩, ?_⟩
    unfold metricTable at h1
    split_ifs at h1 with a b
    · left; rw [a]
    · right; exact b.2
    · omega
  · rintro ⟨D, hD, hdom⟩ c r hr
    have hk : 1 ≤ k := by
      obtain ⟨y, hy, _⟩ := hdom (Classical.arbitrary V)
      exact le_trans (Finset.card_pos.2 ⟨y, hy⟩) hD
    by_cases hr2 : r < 2
    · refine ⟨Finset.univ.image (fun v => (c.1, v)), ?_, ?_⟩
      · calc _ ≤ (Finset.univ : Finset V).card := Finset.card_image_le
          _ = Fintype.card V := Finset.card_univ
          _ ≤ (Fintype.card V + 1) * k := by nlinarith
      · intro x hx
        have h1 : metricTable G c x ≤ 1 := by
          by_contra hc
          push_neg at hc
          have : (2:ℝ) ≤ (metricTable G c x : ℝ) := by exact_mod_cast hc
          linarith
        have hc1 := d_le_one G c x h1
        refine ⟨x, Finset.mem_image.2 ⟨x.2, Finset.mem_univ _, ?_⟩, ?_⟩
        · exact Prod.ext hc1 rfl
        · have : metricTable G x x = 0 := (d_zero G x x).2 rfl
          rw [this]
          push_cast
          linarith
    · push_neg at hr2
      refine ⟨Finset.univ ×ˢ D, ?_, ?_⟩
      · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ hD
      · intro x _
        obtain ⟨y, hy, hyx⟩ := hdom x.2
        refine ⟨(x.1, y), Finset.mem_product.2 ⟨Finset.mem_univ _, hy⟩, ?_⟩
        have h1 : metricTable G (x.1, y) x ≤ 1 := by
          unfold metricTable
          rcases hyx with h | h
          · subst h; simp
          · split_ifs with h1 h2
            · omega
            · omega
            · exact absurd ⟨rfl, h⟩ h2
        have : (metricTable G (x.1, y) x : ℝ) ≤ 1 := by exact_mod_cast h1
        linarith
