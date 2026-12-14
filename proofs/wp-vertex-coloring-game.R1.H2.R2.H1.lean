import OMAReductions.R_wp_vertex_coloring_game_R1_H2_R2

/-!
# Proof of wp-vertex-coloring-game.R1.H2.R2.H1

In the four-vacancy endgame where Bob plays a fresh color d outside Set.range e on v
and a blank triangle {x, y, z} remains, {v, x, y, z} exhausts all uncolored vertices of s.
Unpacking AliceWinsFrom G k .bob s gives a legal old color cv for v and an old winning
position s1 := update s v (some cv) related to t0 := update (Option.map e ∘ s) v (some d)
by PaletteRel e v d s1 t0 (t0 v = some d and t0 w = Option.map e (s1 w) for all w ≠ v).
Alice copies her old winning move (u1, e c1) on {x, y, z}, preserving PaletteRel on the
two-blank state. After Bob colors one of the two remaining blanks u2 with col2, Alice colors
the sole remaining blank r by case-splitting on whether col2 ∈ Set.range e, whether the
preimage move is legal in s2, and (when blocked solely by s2 v = some c2) whether G.Adj r v,
using d when ¬ G.Adj r v and lifting a legal s2 color of r when G.Adj r v.
-/

section VertexColoringEndgame

open OMA.S_wp_vertex_coloring_game Function

private def PaletteRel {n k : ℕ} (e : Fin k ↪ Fin (k + 1)) (v : Fin n) (d : Fin (k + 1))
    (s' : Fin n → Option (Fin k)) (t : Fin n → Option (Fin (k + 1))) : Prop :=
  t v = some d ∧ ∀ w, w ≠ v → t w = Option.map e (s' w)

private theorem rel_init {n k : ℕ} (e : Fin k ↪ Fin (k + 1)) (v : Fin n)
    (cv : Fin k) (d : Fin (k + 1)) (s : Fin n → Option (Fin k)) :
    PaletteRel e v d (update s v (some cv)) (update ((Option.map e) ∘ s) v (some d)) := by
  refine ⟨by simp, ?_⟩
  intro w hw
  simp [update_of_ne hw]

private theorem rel_step {n k : ℕ} {e : Fin k ↪ Fin (k + 1)} {v : Fin n} {d : Fin (k + 1)}
    {s' : Fin n → Option (Fin k)} {t : Fin n → Option (Fin (k + 1))}
    (h : PaletteRel e v d s' t) {u : Fin n} (hu : u ≠ v) (c : Fin k) :
    PaletteRel e v d (update s' u (some c)) (update t u (some (e c))) := by
  refine ⟨by rw [update_of_ne hu.symm, h.1], ?_⟩
  intro w hw
  by_cases hwu : w = u
  · subst hwu
    simp
  · rw [update_of_ne hwu, update_of_ne hwu]
    exact h.2 w hw

private theorem rel_blank_iff {n k : ℕ} {e : Fin k ↪ Fin (k + 1)} {v : Fin n} {d : Fin (k + 1)}
    {s' : Fin n → Option (Fin k)} {t : Fin n → Option (Fin (k + 1))}
    (h : PaletteRel e v d s' t) (hsv : s' v ≠ none) (w : Fin n) :
    t w = none ↔ s' w = none := by
  by_cases hw : w = v
  · subst hw
    simp [h.1, hsv]
  · rw [h.2 w hw]
    simp

private theorem rel_legal_lift {n k : ℕ} {G : SimpleGraph (Fin n)}
    {e : Fin k ↪ Fin (k + 1)} {v : Fin n} {d : Fin (k + 1)}
    {s' : Fin n → Option (Fin k)} {t : Fin n → Option (Fin (k + 1))}
    (h : PaletteRel e v d s' t) (hd : d ∉ Set.range e)
    {u : Fin n} (hu : u ≠ v) {c : Fin k} (hl : LegalMove G s' u c) :
    LegalMove G t u (e c) := by
  refine ⟨by rw [h.2 u hu, hl.1]; rfl, ?_⟩
  intro w huw htw
  by_cases hw : w = v
  · subst hw
    rw [h.1] at htw
    exact hd ⟨c, (Option.some.inj htw).symm⟩
  · rw [h.2 w hw] at htw
    cases hsw : s' w with
    | none => simp [hsw] at htw
    | some c' =>
      simp only [hsw, Option.map_some, Option.some.injEq, EmbeddingLike.apply_eq_iff_eq] at htw
      exact hl.2 w huw (htw ▸ hsw)

private theorem rel_ready_lift {n k : ℕ} {G : SimpleGraph (Fin n)}
    {e : Fin k ↪ Fin (k + 1)} {v : Fin n} {d : Fin (k + 1)}
    {s' : Fin n → Option (Fin k)} {t : Fin n → Option (Fin (k + 1))}
    (h : PaletteRel e v d s' t) (hd : d ∉ Set.range e) (hsv : s' v ≠ none)
    (hready : NoBlockedVertex G s') :
    NoBlockedVertex G t := by
  intro u htu
  have hu : u ≠ v := by
    intro huv
    subst huv
    simp [h.1] at htu
  have hsu : s' u = none := (rel_blank_iff h hsv u).mp htu
  obtain ⟨c, hlc⟩ := hready u hsu
  exact ⟨e c, rel_legal_lift h hd hu hlc⟩

private theorem update_none_iff {V α : Type*} [DecidableEq V]
    (f : V → Option α) (u : V) (c : α) (w : V) :
    update f u (some c) w = none ↔ w ≠ u ∧ f w = none := by
  by_cases h : w = u
  · subst h
    simp
  · simp [h]

private theorem four_blanks_iff {n k : ℕ} {s : Fin n → Option (Fin k)}
    {v x y z : Fin n}
    (hxv : x ≠ v) (hyv : y ≠ v) (hzv : z ≠ v)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hsv : s v = none) (hsx : s x = none) (hsy : s y = none) (hsz : s z = none)
    (hcard : (Finset.univ.filter fun w => s w = none).card ≤ 4) :
    ∀ w, s w = none ↔ w = v ∨ w = x ∨ w = y ∨ w = z := by
  let S : Finset (Fin n) := {v, x, y, z}
  let B : Finset (Fin n) := Finset.univ.filter fun w => s w = none
  have hsub : S ⊆ B := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hS_card : S.card = 4 := by
    simp [S, hxv.symm, hyv.symm, hzv.symm, hxy, hzx.symm, hyz]
  have heq : S = B := Finset.eq_of_subset_of_card_le hsub (hcard.trans_eq hS_card.symm)
  intro w
  have hmem : w ∈ S ↔ w ∈ B := by rw [heq]
  simpa [S, B] using hmem.symm

private theorem one_blank_win {n k : ℕ} {G : SimpleGraph (Fin n)}
    {e : Fin k ↪ Fin (k + 1)} {v : Fin n} {d : Fin (k + 1)}
    {s2 : Fin n → Option (Fin k)} {t1 : Fin n → Option (Fin (k + 1))}
    (hrel : PaletteRel e v d s2 t1) (hd : d ∉ Set.range e)
    (ready_s2 : NoBlockedVertex G s2)
    (win_bob_s2 : ∀ w c, LegalMove G s2 w c →
      AliceWinsFrom G k .alice (update s2 w (some c)))
    {u2 r : Fin n} (hu2v : u2 ≠ v) (hrv_ne : r ≠ v) (hru2 : r ≠ u2)
    (hs2_u2 : s2 u2 = none) (hs2_r : s2 r = none)
    {col2 : Fin (k + 1)} (hl2 : LegalMove G t1 u2 col2)
    (hblank_t2 : ∀ w, update t1 u2 (some col2) w = none ↔ w = r) :
    AliceWinsFrom G (k + 1) .alice (update t1 u2 (some col2)) := by
  have ht2_r : update t1 u2 (some col2) r = none := (hblank_t2 r).mpr rfl
  have hex : ∃ col3, LegalMove G (update t1 u2 (some col2)) r col3 := by
    by_cases hcol2 : col2 ∈ Set.range e
    · obtain ⟨c2, hc2⟩ := hcol2
      subst hc2
      by_cases hl2_s2 : LegalMove G s2 u2 c2
      · have win_s3 := win_bob_s2 u2 c2 hl2_s2
        have hs3_r : update s2 u2 (some c2) r = none := by
          rw [update_of_ne hru2]
          exact hs2_r
        cases win_s3 with
        | complete _ _ full =>
          obtain ⟨c, hc⟩ := full r
          rw [hs3_r] at hc
          cases hc
        | alice _ ready_s3 _ _ _ _ =>
          obtain ⟨c3, hl3_s3⟩ := ready_s3 r hs3_r
          exact ⟨e c3, rel_legal_lift (rel_step hrel hu2v c2) hd hrv_ne hl3_s3⟩
      · have hs2_v_c2 : s2 v = some c2 := by
          by_contra hne
          apply hl2_s2
          refine ⟨hs2_u2, ?_⟩
          intro w hu2w hsw
          have hwv : w ≠ v := by
            intro heq
            subst heq
            exact hne hsw
          apply hl2.2 w hu2w
          rw [hrel.2 w hwv, hsw]
          rfl
        by_cases hrv : G.Adj r v
        · obtain ⟨c3, hl3_s2⟩ := ready_s2 r hs2_r
          have hc23 : c2 ≠ c3 := by
            intro heq
            exact hl3_s2.2 v hrv (heq ▸ hs2_v_c2)
          have lift3 := rel_legal_lift hrel hd hrv_ne hl3_s2
          refine ⟨e c3, ht2_r, ?_⟩
          intro w hrw htw
          by_cases hwu2 : w = u2
          · subst hwu2
            simp only [update_self, Option.some.injEq, EmbeddingLike.apply_eq_iff_eq] at htw
            exact hc23 htw
          · simp only [update_of_ne hwu2] at htw
            exact lift3.2 w hrw htw
        · refine ⟨d, ht2_r, ?_⟩
          intro w hrw htw
          have hwv : w ≠ v := by
            intro heq
            subst heq
            exact hrv hrw
          by_cases hwu2 : w = u2
          · subst hwu2
            simp only [update_self, Option.some.injEq] at htw
            exact hd ⟨c2, htw⟩
          · simp only [update_of_ne hwu2, hrel.2 w hwv] at htw
            cases hsw : s2 w with
            | none => simp [hsw] at htw
            | some c' =>
              simp only [hsw, Option.map_some, Option.some.injEq] at htw
              exact hd ⟨c', htw⟩
    · obtain ⟨c3, hl3_s2⟩ := ready_s2 r hs2_r
      have lift3 := rel_legal_lift hrel hd hrv_ne hl3_s2
      refine ⟨e c3, ht2_r, ?_⟩
      intro w hrw htw
      by_cases hwu2 : w = u2
      · subst hwu2
        simp only [update_self, Option.some.injEq] at htw
        exact hcol2 ⟨c3, htw.symm⟩
      · simp only [update_of_ne hwu2] at htw
        exact lift3.2 w hrw htw
  obtain ⟨col3, hl3⟩ := hex
  let t2 := update t1 u2 (some col2)
  have ready_t2 : NoBlockedVertex G t2 := by
    intro w hw
    rw [(hblank_t2 w).mp hw]
    exact ⟨col3, hl3⟩
  refine AliceWinsFrom.alice t2 ready_t2 r col3 hl3 ?_
  apply AliceWinsFrom.complete
  intro w
  by_cases hwr : w = r
  · subst hwr
    exact ⟨col3, by simp⟩
  · rw [update_of_ne hwr]
    cases htw : t2 w with
    | none => exact False.elim (hwr ((hblank_t2 w).mp htw))
    | some c => exact ⟨c, rfl⟩

private theorem two_blank_win {n k : ℕ} {G : SimpleGraph (Fin n)}
    {e : Fin k ↪ Fin (k + 1)} {v : Fin n} {d : Fin (k + 1)}
    {s2 : Fin n → Option (Fin k)} {t1 : Fin n → Option (Fin (k + 1))}
    (hrel : PaletteRel e v d s2 t1) (hd : d ∉ Set.range e) (hsv : s2 v ≠ none)
    (win_s2 : AliceWinsFrom G k .bob s2)
    {p q : Fin n} (hpv : p ≠ v) (hqv : q ≠ v) (hpq : p ≠ q)
    (hblank_s2 : ∀ w, s2 w = none ↔ w = p ∨ w = q) :
    AliceWinsFrom G (k + 1) .bob t1 := by
  have hs2_p : s2 p = none := (hblank_s2 p).mpr (Or.inl rfl)
  have hs2_q : s2 q = none := (hblank_s2 q).mpr (Or.inr rfl)
  cases win_s2 with
  | complete _ _ full =>
    obtain ⟨c, hc⟩ := full p
    rw [hs2_p] at hc
    cases hc
  | bob _ ready_s2 win_bob_s2 =>
    have ready_t1 : NoBlockedVertex G t1 := rel_ready_lift hrel hd hsv ready_s2
    refine AliceWinsFrom.bob t1 ready_t1 ?_
    intro u2 col2 hl2
    have hblank_t1 : ∀ w, t1 w = none ↔ w = p ∨ w = q := by
      intro w
      rw [rel_blank_iff hrel hsv w, hblank_s2 w]
    rcases (hblank_t1 u2).mp hl2.1 with rfl | rfl
    · refine one_blank_win hrel hd ready_s2 win_bob_s2 hpv hqv hpq.symm hs2_p hs2_q hl2 ?_
      intro w
      rw [update_none_iff, hblank_t1]
      constructor
      · rintro ⟨hw, rfl | rfl⟩
        · exact False.elim (hw rfl)
        · rfl
      · rintro rfl
        exact ⟨hpq.symm, Or.inr rfl⟩
    · refine one_blank_win hrel hd ready_s2 win_bob_s2 hqv hpv hpq hs2_q hs2_p hl2 ?_
      intro w
      rw [update_none_iff, hblank_t1]
      constructor
      · rintro ⟨hw, rfl | rfl⟩
        · rfl
        · exact False.elim (hw rfl)
      · rintro rfl
        exact ⟨hpq, Or.inl rfl⟩

private theorem solve_h1 : OMA.R_wp_vertex_coloring_game_R1_H2_R2.H1 := by
  intro n k G _ _ s _ _ old e v d hsv hd hcard ⟨x, y, z, hxv, hyv, hzv, hsx, hsy, hsz, hxy, hyz, hzx⟩
  have hblank_s : ∀ w, s w = none ↔ w = v ∨ w = x ∨ w = y ∨ w = z :=
    four_blanks_iff hxv hyv hzv hxy.ne hyz.ne hzx.ne hsv hsx hsy hsz hcard
  cases old with
  | complete _ _ full =>
    obtain ⟨c, hc⟩ := full v
    rw [hsv] at hc
    cases hc
  | bob _ ready_s win_bob_s =>
    obtain ⟨cv, hlv⟩ := ready_s v hsv
    let s1 := update s v (some cv)
    let t0 := update ((Option.map e) ∘ s) v (some d)
    have hrel0 : PaletteRel e v d s1 t0 := rel_init e v cv d s
    have hs1_v : s1 v ≠ none := by simp [s1]
    have hblank_s1 : ∀ w, s1 w = none ↔ w = x ∨ w = y ∨ w = z := by
      intro w
      dsimp only [s1]
      rw [update_none_iff, hblank_s]
      constructor
      · rintro ⟨hw, rfl | rfl | rfl | rfl⟩
        · exact False.elim (hw rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨hxv, Or.inr (Or.inl rfl)⟩
        · exact ⟨hyv, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hzv, Or.inr (Or.inr (Or.inr rfl))⟩
    have win_s1 : AliceWinsFrom G k .alice s1 := win_bob_s v cv hlv
    have hs1_x : s1 x = none := (hblank_s1 x).mpr (Or.inl rfl)
    cases win_s1 with
    | complete _ _ full =>
      obtain ⟨c, hc⟩ := full x
      rw [hs1_x] at hc
      cases hc
    | alice _ ready_s1 u1 c1 hl1 win_s2 =>
      have hu1_mem : u1 = x ∨ u1 = y ∨ u1 = z := (hblank_s1 u1).mp hl1.1
      have hu1_v : u1 ≠ v := by
        rcases hu1_mem with rfl | rfl | rfl <;> assumption
      have ready_t0 : NoBlockedVertex G t0 := rel_ready_lift hrel0 hd hs1_v ready_s1
      have hl1_t0 : LegalMove G t0 u1 (e c1) := rel_legal_lift hrel0 hd hu1_v hl1
      refine AliceWinsFrom.alice t0 ready_t0 u1 (e c1) hl1_t0 ?_
      have hrel1 : PaletteRel e v d (update s1 u1 (some c1)) (update t0 u1 (some (e c1))) :=
        rel_step hrel0 hu1_v c1
      have hs2_v : update s1 u1 (some c1) v ≠ none := by
        rw [update_of_ne hu1_v.symm]
        exact hs1_v
      rcases hu1_mem with rfl | rfl | rfl
      · refine two_blank_win hrel1 hd hs2_v win_s2 hyv hzv hyz.ne ?_
        intro w
        rw [update_none_iff, hblank_s1]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact False.elim (hw rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hxy.ne.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hzx.ne, Or.inr (Or.inr rfl)⟩
      · refine two_blank_win hrel1 hd hs2_v win_s2 hzv hxv hzx.ne ?_
        intro w
        rw [update_none_iff, hblank_s1]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact Or.inr rfl
          · exact False.elim (hw rfl)
          · exact Or.inl rfl
        · rintro (rfl | rfl)
          · exact ⟨hyz.ne.symm, Or.inr (Or.inr rfl)⟩
          · exact ⟨hxy.ne, Or.inl rfl⟩
      · refine two_blank_win hrel1 hd hs2_v win_s2 hxv hyv hxy.ne ?_
        intro w
        rw [update_none_iff, hblank_s1]
        constructor
        · rintro ⟨hw, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (hw rfl)
        · rintro (rfl | rfl)
          · exact ⟨hzx.ne.symm, Or.inl rfl⟩
          · exact ⟨hyz.ne, Or.inr (Or.inl rfl)⟩

end VertexColoringEndgame

theorem OMA.solution : OMA.R_wp_vertex_coloring_game_R1_H2_R2.H1 :=
  solve_h1
