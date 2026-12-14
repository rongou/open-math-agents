import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R1

/-! Thin the three pencils simultaneously, then split by whether the center
triangle has a side containing exactly two points of the ambient set. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R1_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

private theorem thinThree {α β : Type*} (f g h : α → β) (s : Finset α)
    (hf : ∀ a ∈ s, (s.filter (fun x => f x = f a)).card ≤ 3)
    (hg : ∀ a ∈ s, (s.filter (fun x => g x = g a)).card ≤ 3)
    (hh : ∀ a ∈ s, (s.filter (fun x => h x = h a)).card ≤ 3) :
    ∃ t : Finset α, t ⊆ s ∧ s.card ≤ 7 * t.card ∧
      Set.InjOn f (t : Set α) ∧ Set.InjOn g (t : Set α) ∧
      Set.InjOn h (t : Set α) := by
  classical
  suffices aux : ∀ (n : ℕ) (u : Finset α), u.card ≤ n →
      (∀ a ∈ u, (u.filter (fun x => f x = f a)).card ≤ 3) →
      (∀ a ∈ u, (u.filter (fun x => g x = g a)).card ≤ 3) →
      (∀ a ∈ u, (u.filter (fun x => h x = h a)).card ≤ 3) →
      ∃ t : Finset α, t ⊆ u ∧ u.card ≤ 7 * t.card ∧
        Set.InjOn f (t : Set α) ∧ Set.InjOn g (t : Set α) ∧
        Set.InjOn h (t : Set α) by
    exact aux s.card s le_rfl hf hg hh
  intro n
  induction n with
  | zero =>
      intro u hu _ _ _
      refine ⟨∅, Finset.empty_subset _, ?_, ?_, ?_, ?_⟩
      · simpa using hu
      all_goals simp [Set.InjOn]
  | succ n ih =>
      intro u hu hfu hgu hhu
      by_cases hsmall : u.card ≤ n
      · exact ih u hsmall hfu hgu hhu
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < u.card by omega)
      let B (k : α → β) := (u.filter (fun x => k x = k a)).erase a
      have hB (k : α → β)
          (hk : ∀ p ∈ u, (u.filter (fun x => k x = k p)).card ≤ 3) :
          (B k).card ≤ 2 := by
        have hm : a ∈ u.filter (fun x => k x = k a) :=
          Finset.mem_filter.mpr ⟨ha, rfl⟩
        have he : (B k).card + 1 = (u.filter (fun x => k x = k a)).card :=
          Finset.card_erase_add_one hm
        have hk' := hk a ha
        omega
      let bad := (B f ∪ B g) ∪ B h
      have hbad : bad.card ≤ 6 := by
        have hf' := hB f hfu
        have hg' := hB g hgu
        have hh' := hB h hhu
        have hfg := Finset.card_union_le (B f) (B g)
        have hfg' : bad.card ≤ (B f ∪ B g).card + (B h).card :=
          Finset.card_union_le (B f ∪ B g) (B h)
        omega
      let r := u.filter (fun x => f x ≠ f a ∧ g x ≠ g a ∧ h x ≠ h a)
      have hrmem {x : α} (hx : x ∈ r) :
          x ∈ u ∧ f x ≠ f a ∧ g x ≠ g a ∧ h x ≠ h a :=
        Finset.mem_filter.mp hx
      have hre : r ⊆ u.erase a := by
        intro x hx
        obtain ⟨hxu, hxf, _, _⟩ := hrmem hx
        exact Finset.mem_erase.mpr ⟨fun he => hxf (congrArg f he), hxu⟩
      have hrn : r.card ≤ n := by
        have hle := Finset.card_le_card hre
        have he := Finset.card_erase_add_one ha
        omega
      have hcover : u ⊆ insert a (bad ∪ r) := by
        intro x hx
        simp only [bad, B, r, Finset.mem_insert, Finset.mem_union,
          Finset.mem_erase, Finset.mem_filter, hx, true_and]
        tauto
      have hsize : u.card ≤ 7 + r.card := by
        have hc := Finset.card_le_card hcover
        have hi := Finset.card_insert_le a (bad ∪ r)
        have hj := Finset.card_union_le bad r
        omega
      have inheritBound (k : α → β)
          (hk : ∀ p ∈ u, (u.filter (fun x => k x = k p)).card ≤ 3) :
          ∀ p ∈ r, (r.filter (fun x => k x = k p)).card ≤ 3 := by
        intro p hp
        have hsub : r.filter (fun x => k x = k p) ⊆
            u.filter (fun x => k x = k p) := by
          intro x hx
          obtain ⟨hxr, hxe⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨(hrmem hxr).1, hxe⟩
        exact (Finset.card_le_card hsub).trans (hk p (hrmem hp).1)
      obtain ⟨t, htr, htcard, htf, htg, hth⟩ :=
        ih r hrn (inheritBound f hfu) (inheritBound g hgu) (inheritBound h hhu)
      have hat : a ∉ t := by
        intro ha'
        exact (hrmem (htr ha')).2.1 rfl
      have insertInj (k : α → β) (hk : Set.InjOn k (t : Set α))
          (havoid : ∀ x ∈ r, k x ≠ k a) :
          Set.InjOn k ((insert a t : Finset α) : Set α) := by
        intro x hx y hy hxy
        change x ∈ insert a t at hx
        change y ∈ insert a t at hy
        rcases Finset.mem_insert.mp hx with hxa | hxt
        · rcases Finset.mem_insert.mp hy with hya | hyt
          · exact hxa.trans hya.symm
          · exact (havoid y (htr hyt) (hxy.symm.trans (congrArg k hxa))).elim
        · rcases Finset.mem_insert.mp hy with hya | hyt
          · exact (havoid x (htr hxt) (hxy.trans (congrArg k hya))).elim
          · exact hk hxt hyt hxy
      refine ⟨insert a t, ?_, ?_,
        insertInj f htf (fun x hx => (hrmem hx).2.1),
        insertInj g htg (fun x hx => (hrmem hx).2.2.1),
        insertInj h hth (fun x hx => (hrmem hx).2.2.2)⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxt
        · exact hxa.symm ▸ ha
        · exact (hrmem (htr hxt)).1
      · rw [Finset.card_insert_of_notMem hat]
        omega

private theorem rotateSet (a b e : ℝ²) :
    ({b, e, a} : Set ℝ²) = {a, b, e} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem rotateFinset (a b e : ℝ²) :
    ({b, e, a} : Finset ℝ²) = {a, b, e} := by
  ext p
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (d : ℕ) (c : ℝ), 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → η * S.card ≤ T.card →
      ∀ a b e : ℝ², a ∈ S → b ∈ S → e ∈ S →
        ¬ Collinear ℝ ({a, b, e} : Set ℝ²) →
        (∀ r ∈ S, r ∈ line[ℝ, a, b] → r = a ∨ r = b) →
        (∀ p ∈ T, p ∉ line[ℝ, a, b] ∧ p ∉ line[ℝ, b, e] ∧ p ∉ line[ℝ, e, a]) →
        (∀ q ∈ ({a, b, e} : Finset ℝ²),
          Set.InjOn (fun p => line[ℝ, q, p]) (T : Set ℝ²) ∧
          ∀ p ∈ T, line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (d : ℕ) (c : ℝ), 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → η * S.card ≤ T.card →
      ∀ a b e : ℝ², a ∈ S → b ∈ S → e ∈ S →
        ¬ Collinear ℝ ({a, b, e} : Set ℝ²) →
        (∃ r ∈ S, r ∈ line[ℝ, a, b] ∧ r ≠ a ∧ r ≠ b) →
        (∃ r ∈ S, r ∈ line[ℝ, b, e] ∧ r ≠ b ∧ r ≠ e) →
        (∃ r ∈ S, r ∈ line[ℝ, e, a] ∧ r ≠ e ∧ r ≠ a) →
        (∀ p ∈ T, p ∉ line[ℝ, a, b] ∧ p ∉ line[ℝ, b, e] ∧ p ∉ line[ℝ, e, a]) →
        (∀ q ∈ ({a, b, e} : Finset ℝ²),
          Set.InjOn (fun p => line[ℝ, q, p]) (T : Set ℝ²) ∧
          ∀ p ∈ T, line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 →
    OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R1.H3
  intro _ _ η hη
  have hθ : 0 < η / 7 := div_pos hη (by norm_num)
  obtain ⟨d1, c1, hc1, N1, capture1⟩ := h1 (η / 7) hθ
  obtain ⟨d2, c2, hc2, N2, capture2⟩ := h2 (η / 7) hθ
  refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
  intro S W hN hWS hNC hηW q1 q2 q3 hq1 hq2 hq3 htriangle _ hgeo hrich
  dsimp only
  intro _ _ _ _ _ _ hf1 hf2 hf3
  have fiber (q : ℝ²)
      (hq : ∀ L ∈ W.image (fun p => line[ℝ, q, p]),
        (W.filter (fun p => line[ℝ, q, p] = L)).card ≤ 3) :
      ∀ a ∈ W, (W.filter (fun p => line[ℝ, q, p] = line[ℝ, q, a])).card ≤ 3 := by
    intro a ha
    exact hq _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  obtain ⟨T, hTW, hWT, hT1, hT2, hT3⟩ :=
    thinThree (fun p => line[ℝ, q1, p]) (fun p => line[ℝ, q2, p])
      (fun p => line[ℝ, q3, p]) W (fiber q1 hf1) (fiber q2 hf2) (fiber q3 hf3)
  have hTS : T ⊆ S := fun _ hp => hWS (hTW hp)
  have hWT' : (W.card : ℝ) ≤ 7 * (T.card : ℝ) := by exact_mod_cast hWT
  have hηT : (η / 7) * (S.card : ℝ) ≤ (T.card : ℝ) := by
    calc
      (η / 7) * (S.card : ℝ) = (η * (S.card : ℝ)) / 7 := by ring
      _ ≤ (T.card : ℝ) := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 7)).2
        simpa only [mul_comm (T.card : ℝ) 7] using hηW.trans hWT'
  have hoff : ∀ p ∈ T, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧
      p ∉ line[ℝ, q3, q1] := by
    intro p hp
    obtain ⟨h12, h23, h31, _, _, _⟩ := hgeo p (hTW hp)
    exact ⟨h12, h23, h31⟩
  have hpencils : ∀ q ∈ ({q1, q2, q3} : Finset ℝ²),
      Set.InjOn (fun p => line[ℝ, q, p]) (T : Set ℝ²) ∧
      ∀ p ∈ T, line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro q hq
    have hq' : q = q1 ∨ q = q2 ∨ q = q3 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hq
    rcases hq' with rfl | rfl | rfl
    · exact ⟨hT1, fun p hp => (hgeo p (hTW hp)).2.2.2.1⟩
    · exact ⟨hT2, fun p hp => (hgeo p (hTW hp)).2.2.2.2.1⟩
    · exact ⟨hT3, fun p hp => (hgeo p (hTW hp)).2.2.2.2.2⟩
  have hrichT : ∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²),
      (η / 7) * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hp
    obtain ⟨A, hA, hlines⟩ := hrich p (hTW hp)
    have hle : η / 7 ≤ η := by linarith
    exact ⟨A, (mul_le_mul_of_nonneg_right hle (by positivity)).trans hA, hlines⟩
  have finish (d : ℕ) (c : ℝ) (hd : d ≤ max d1 d2) (hc : min c1 c2 ≤ c)
      (hcap : ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card) :
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ max d1 d2 ∧
        min c1 c2 * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card := by
    obtain ⟨F, hF, hFd, hFc⟩ := hcap
    have hz : T.filter (fun p => eval (fun i => p i) F = 0) ⊆
        W.filter (fun p => eval (fun i => p i) F = 0) := by
      intro p hp
      obtain ⟨hpT, hpF⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hTW hpT, hpF⟩
    have hz' : ((T.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) ≤
        ((W.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hz
    exact ⟨F, hF, hFd.trans hd,
      ((mul_le_mul_of_nonneg_right hc (by positivity)).trans hFc).trans hz'⟩
  have hN1 : N1 ≤ S.card := (le_max_left N1 N2).trans hN
  have hN2 : N2 ≤ S.card := (le_max_right N1 N2).trans hN
  have extra (a b : ℝ²)
      (h : ¬ (∀ r ∈ S, r ∈ line[ℝ, a, b] → r = a ∨ r = b)) :
      ∃ r ∈ S, r ∈ line[ℝ, a, b] ∧ r ≠ a ∧ r ≠ b := by
    apply Classical.byContradiction
    intro hn
    apply h
    intro r hr hl
    by_cases ha : r = a
    · exact Or.inl ha
    by_cases hb : r = b
    · exact Or.inr hb
    exact (hn ⟨r, hr, hl, ha, hb⟩).elim
  by_cases h12 : ∀ r ∈ S, r ∈ line[ℝ, q1, q2] → r = q1 ∨ r = q2
  · exact finish d1 c1 (le_max_left d1 d2) (min_le_left c1 c2)
      (capture1 S T hN1 hTS hNC hηT q1 q2 q3 hq1 hq2 hq3
        htriangle h12 hoff hpencils hrichT)
  by_cases h23 : ∀ r ∈ S, r ∈ line[ℝ, q2, q3] → r = q2 ∨ r = q3
  · apply finish d1 c1 (le_max_left d1 d2) (min_le_left c1 c2)
    refine capture1 S T hN1 hTS hNC hηT q2 q3 q1 hq2 hq3 hq1
      ?_ h23 ?_ ?_ hrichT
    · rwa [rotateSet q1 q2 q3]
    · intro p hp
      obtain ⟨ha, hb, he⟩ := hoff p hp
      exact ⟨hb, he, ha⟩
    · rwa [rotateFinset q1 q2 q3]
  by_cases h31 : ∀ r ∈ S, r ∈ line[ℝ, q3, q1] → r = q3 ∨ r = q1
  · apply finish d1 c1 (le_max_left d1 d2) (min_le_left c1 c2)
    refine capture1 S T hN1 hTS hNC hηT q3 q1 q2 hq3 hq1 hq2
      ?_ h31 ?_ ?_ hrichT
    · rwa [rotateSet q2 q3 q1, rotateSet q1 q2 q3]
    · intro p hp
      obtain ⟨ha, hb, he⟩ := hoff p hp
      exact ⟨he, ha, hb⟩
    · rwa [rotateFinset q2 q3 q1, rotateFinset q1 q2 q3]
  exact finish d2 c2 (le_max_right d1 d2) (min_le_right c1 c2)
    (capture2 S T hN2 hTS hNC hηT q1 q2 q3 hq1 hq2 hq3 htriangle
      (extra q1 q2 h12) (extra q2 q3 h23) (extra q3 q1 h31) hoff hpencils hrichT)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R1_H3_R1
