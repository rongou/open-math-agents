import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R1

-- Step Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R5.H2.R3.H1.R1
-- Credit: @MatEE404
-- H1 := the four-point traces of the lines incident to the points of T form at least
-- (tau^2/4)|S|^2 collinear 4-subsets of S, each meeting T, pairwise sharing at most one point.
-- Proof: take all chosen lines through points of T. Each such line meets S in exactly 4 points
-- and is the line through any two of them, so distinct lines have traces sharing at most one
-- point (and distinct traces). Double counting incidences (p in T, line through p): at least
-- tau|S| * |T| >= (tau|S|)^2 of them, and each line is counted at most 4 times.

namespace OMA.E101T

open EuclideanGeometry

lemma col_sub (p q : ℝ²) (A : Finset ℝ²) (h : ∀ x ∈ A, x ∈ line[ℝ, p, q]) :
    Collinear ℝ ((A : Set ℝ²) ∪ {p, q}) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using collinear_pair ℝ p q
  | insert a A ha ih =>
    rw [Finset.coe_insert, Set.insert_union]
    have hA : ∀ x ∈ A, x ∈ line[ℝ, p, q] := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have hmem : a ∈ affineSpan ℝ ((A : Set ℝ²) ∪ {p, q}) :=
      affineSpan_mono ℝ Set.subset_union_right (h a (Finset.mem_insert_self a A))
    rw [collinear_insert_iff_of_mem_affineSpan hmem]
    exact ih hA

end OMA.E101T

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R1.H1 := by
  classical
  intro τ hτ S T hTS _hnc hsize hstars
  let F : ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun p =>
    if h : p ∈ T then Classical.choose (hstars p h) else ∅
  have hF : ∀ p ∈ T, τ * S.card ≤ (F p).card ∧
      ∀ L ∈ F p, p ∈ L ∧ L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hp
    simp only [F, dif_pos hp]
    exact Classical.choose_spec (hstars p hp)
  let Lines := T.biUnion F
  let tr : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun x => x ∈ L)
  have hLines : ∀ L ∈ Lines, ∃ p ∈ T, p ∈ L ∧
      L ∈ EuclideanGeometry.linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L hL
    obtain ⟨p, hp, hLp⟩ := Finset.mem_biUnion.1 hL
    exact ⟨p, hp, (hF p hp).2 L hLp⟩
  have hline : ∀ L ∈ Lines, (tr L).card = 4 ∧ ∃ a b : ℝ², a ≠ b ∧ L = line[ℝ, a, b] := by
    intro L hL
    obtain ⟨p, hp, hpL, hW⟩ := hLines L hL
    obtain ⟨⟨a, ha, b, hb, hab, hLab⟩, hc⟩ := hW
    refine ⟨?_, a, b, hab, hLab.symm⟩
    have hco : ((tr L : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      simp [tr, and_comm]
    rw [← Set.ncard_coe_finset, hco]
    exact hc
  have hinter : ∀ L₁ ∈ Lines, ∀ L₂ ∈ Lines, L₁ ≠ L₂ → (tr L₁ ∩ tr L₂).card ≤ 1 := by
    intro L₁ h₁ L₂ h₂ hne
    apply Finset.card_le_one.2
    intro x hx y hy
    by_contra hxy
    simp only [tr, Finset.mem_inter, Finset.mem_filter] at hx hy
    obtain ⟨_, a₁, b₁, _, e₁⟩ := hline L₁ h₁
    obtain ⟨_, a₂, b₂, _, e₂⟩ := hline L₂ h₂
    apply hne
    have k₁ : line[ℝ, x, y] = L₁ := by
      rw [e₁] at hx hy ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1.2 hy.1.2 hxy
    have k₂ : line[ℝ, x, y] = L₂ := by
      rw [e₂] at hx hy ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2.2 hy.2.2 hxy
    rw [← k₁, k₂]
  have hinj : Set.InjOn tr (Lines : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ h₁ L₂ h₂ he
    by_contra hne
    have := hinter L₁ h₁ L₂ h₂ hne
    rw [← he, Finset.inter_self, (hline L₁ h₁).1] at this
    omega
  refine ⟨Lines.image tr, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := T) (t := Lines) (r := fun p L => L ∈ F p)
    have habove : ∀ p ∈ T, (Lines.bipartiteAbove (fun p L => L ∈ F p) p) = F p := by
      intro p hp
      ext L
      simp only [Finset.bipartiteAbove, Finset.mem_filter, and_iff_right_iff_imp]
      intro hL
      exact Finset.mem_biUnion.2 ⟨p, hp, hL⟩
    have hbelow : ∀ L ∈ Lines, (T.bipartiteBelow (fun p L => L ∈ F p) L).card ≤ 4 := by
      intro L hL
      rw [← (hline L hL).1]
      apply Finset.card_le_card
      intro p hp
      simp only [Finset.bipartiteBelow, Finset.mem_filter] at hp
      simp only [tr, Finset.mem_filter]
      exact ⟨hTS hp.1, ((hF p hp.1).2 L hp.2).1⟩
    rw [Finset.sum_congr rfl (fun p hp => by rw [habove p hp])] at hdc
    have hsum : ∑ p ∈ T, (F p).card ≤ 4 * Lines.card := by
      rw [hdc]
      calc ∑ L ∈ Lines, (T.bipartiteBelow (fun p L => L ∈ F p) L).card
          ≤ ∑ _L ∈ Lines, 4 := Finset.sum_le_sum hbelow
        _ = 4 * Lines.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hreal : (T.card : ℝ) * (τ * S.card) ≤ ∑ p ∈ T, ((F p).card : ℝ) := by
      have h := Finset.sum_le_sum (fun p hp => (hF p hp).1)
      rw [Finset.sum_const, nsmul_eq_mul] at h
      exact h
    have hsum' : (∑ p ∈ T, ((F p).card : ℝ)) ≤ 4 * (Lines.card : ℝ) := by
      exact_mod_cast hsum
    have h0 : 0 ≤ τ * (S.card : ℝ) := by positivity
    nlinarith
  · intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨p, hp, hpL, _⟩ := hLines L hL
    refine ⟨Finset.filter_subset _ _, (hline L hL).1, p, ?_⟩
    simp only [tr, Finset.mem_inter, Finset.mem_filter]
    exact ⟨⟨hTS hp, hpL⟩, hp⟩
  · intro e he f hf hef
    obtain ⟨L₁, h₁, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨L₂, h₂, rfl⟩ := Finset.mem_image.1 hf
    exact hinter L₁ h₁ L₂ h₂ (fun h => hef (h ▸ rfl))
  · intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨_, a, b, _, e⟩ := hline L hL
    have hc := OMA.E101T.col_sub a b (tr L) (by
      intro x hx
      simp only [tr, Finset.mem_filter] at hx
      rw [← e]
      exact hx.2)
    exact hc.subset Set.subset_union_left
