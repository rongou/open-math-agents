import OMAReductions.R_oeis_a351468_R1

-- Step oeis-a351468.R1.H2: hypothesis H2 of reduction oeis-a351468.R1 = conjunct 2 of the root statement OMA.S_oeis_a351468.main.
-- The body below is the ACCEPTED root proof proofs/oeis-a351468.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_oeis_a351468); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

namespace OMA

open S_oeis_a351468 (Good)

/-! The lower bounds use complementary cuts between successive copies of a letter. -/

private theorem good_of_check {n : ℕ} {s : List ℕ}
    (hr : s.all (fun x => 1 ≤ x ∧ x ≤ n) = true)
    (hp : (List.range' 1 n).permutations'.all (fun p => p.isSublist s) = true) :
    Good n s := by
  refine ⟨?_, ?_⟩
  · simpa using List.all_eq_true.mp hr
  · intro p hp'
    exact List.isSublist_iff_sublist.mp (List.all_eq_true.mp hp p
      (List.mem_permutations'.mpr hp'))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem smallWitness (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 7) :
    ∃ s : List ℕ, Good n s ∧ s.length = n ^ 2 + 4 - 2 * n := by
  interval_cases n
  · exact ⟨[1, 2, 3, 1, 2, 1, 3], good_of_check (by decide) (by decide +kernel), by decide⟩
  · exact ⟨[1, 2, 3, 4, 1, 2, 3, 1, 4, 2, 1, 3], good_of_check (by decide) (by decide +kernel), by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 1, 2, 3, 4, 1, 5, 2, 3, 1, 4, 5, 2, 1, 3], good_of_check (by decide) (by decide +kernel), by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 6, 1, 2, 3, 4, 5, 1, 6, 2, 3, 4, 1, 5, 6, 2, 3, 1, 4, 5, 6, 2, 1, 3], good_of_check (by decide) (by decide +kernel), by decide⟩
  · exact ⟨[1, 2, 3, 4, 5, 6, 7, 1, 2, 3, 4, 5, 6, 1, 7, 2, 3, 4, 5, 1, 6, 7, 2, 3, 4, 1, 5, 6, 7, 2, 3, 1, 4, 5, 6, 7, 2, 1, 3], good_of_check (by decide) (by decide +kernel), by decide⟩

private def Complete (A : ℕ → Prop) (k : ℕ) (w : List ℕ) : Prop :=
  ∀ p : List ℕ, p.Nodup → (∀ a ∈ p, A a) → p.length = k → p.Sublist w

private theorem complete_zero (A : ℕ → Prop) (w : List ℕ) : Complete A 0 w := by
  intro p _ _ hp
  simp_all

private theorem complete_append_letter {A : ℕ → Prop} {k a : ℕ} {w v : List ℕ}
    (h : Complete A k w) (ha : a ∈ v) {p : List ℕ}
    (hp : p.Nodup) (hA : ∀ x ∈ p, A x) (hl : p.length = k) :
    (p ++ [a]).Sublist (w ++ v) :=
  (h p hp hA hl).append (List.singleton_sublist.mpr ha)

private theorem complete_before_tail {A : ℕ → Prop} {k : ℕ} {w t : List ℕ}
    (h : Complete A k (w ++ t)) :
    Complete (fun x => A x ∧ x ∉ t) k w :=
  fun p hp ha hl =>
    (h p hp (fun x hx => (ha x hx).1) hl).of_sublist_append_left
      (fun x hx => (ha x hx).2)

private def Covers (A : Finset ℕ) (w : List ℕ) : Prop :=
  Complete (· ∈ A) A.card w

private def restrictWord (A : Finset ℕ) (w : List ℕ) : List ℕ :=
  w.filter (fun a => decide (a ∈ A))

private theorem restrict_complete {A : Finset ℕ} {k : ℕ} {w : List ℕ}
    (h : Complete (· ∈ A) k w) : Complete (· ∈ A) k (restrictWord A w) := by
  intro p hp ha hl
  have h' := (h p hp ha hl).filter (fun a => decide (a ∈ A))
  rwa [List.filter_eq_self.mpr (fun a hm => decide_eq_true (ha a hm))] at h'

private theorem supports_length {A : Finset ℕ} {w : List ℕ}
    (h : ∀ a ∈ A, a ∈ w) : A.card ≤ w.length :=
  (Finset.card_le_card (show A ⊆ w.toFinset from fun a ha => List.mem_toFinset.mpr (h a ha)))
    |>.trans (List.toFinset_card_le w)

private theorem covers_complete {A : Finset ℕ} {k : ℕ} {w : List ℕ}
    (h : Covers A w) (hk : k ≤ A.card) : Complete (· ∈ A) k w := by
  intro p hp hA _
  let r := (A \ p.toFinset).toList
  have hs : p.toFinset ⊆ A := fun x hx => hA x (List.mem_toFinset.mp hx)
  have hr : ∀ a ∈ r, a ∈ A ∧ a ∉ p := by
    intro a ha
    simpa [r] using ha
  have hd : (p ++ r).Nodup := List.nodup_append.mpr
    ⟨hp, Finset.nodup_toList _, fun a ha b hb e => (hr b hb).2 (e ▸ ha)⟩
  have hl : (p ++ r).length = A.card := by
    have hc := Finset.card_sdiff_add_card_eq_card hs
    simpa [r, List.toFinset_card_of_nodup hp, Nat.add_comm] using hc
  exact (List.sublist_append_left p r).trans
    (h _ hd (fun a ha => (List.mem_append.mp ha).elim (hA a) (fun hm => (hr a hm).1)) hl)

private theorem complete_support {A : Finset ℕ} {k : ℕ} {w : List ℕ}
    (h : Complete (· ∈ A) k w) (hk : 0 < k) (hk' : k ≤ A.card) :
    ∀ a ∈ A, a ∈ w := by
  intro a ha
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq
    (s := A.erase a) (n := k - 1) (by rw [Finset.card_erase_of_mem ha]; omega)
  have hnd : (a :: B.toList).Nodup := List.nodup_cons.mpr
    ⟨fun hm => (Finset.mem_erase.mp (hB (Finset.mem_toList.mp hm))).1 rfl, Finset.nodup_toList _⟩
  have hmem : ∀ x ∈ a :: B.toList, x ∈ A := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact (Finset.mem_erase.mp (hB (Finset.mem_toList.mp hx))).2
  exact (h _ hnd hmem (by simp [hBc]; omega)).mem (by simp)

private theorem last_new {A : Finset ℕ} {w : List ℕ} (hA : A.Nonempty)
    (hw : ∀ a ∈ A, a ∈ w) :
    ∃ x ∈ A, ∃ p t, w = p ++ x :: t ∧ x ∉ p ∧ ∀ a ∈ A.erase x, a ∈ p := by
  induction w generalizing A with
  | nil =>
    obtain ⟨a, ha⟩ := hA
    exact (List.not_mem_nil (hw a ha)).elim
  | cons a w ih =>
    by_cases hE : (A.erase a).Nonempty
    · have hs : ∀ x ∈ A.erase a, x ∈ w := by
        intro x hx
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx
        exact (List.mem_cons.mp (hw x hm)).resolve_left hne
      obtain ⟨x, hx, p, t, rfl, hn, hp⟩ := ih hE hs
      have hx' := Finset.mem_erase.mp hx
      refine ⟨x, hx'.2, a :: p, t, rfl, ?_, ?_⟩
      · simp [hx'.1, hn]
      · intro y hy
        by_cases he : y = a
        · simp [he]
        · exact List.mem_cons_of_mem a (hp y (by simp_all [Finset.mem_erase]))
    · obtain ⟨x, hx⟩ := hA
      have hxa : x = a := by
        by_contra h
        exact hE ⟨x, Finset.mem_erase.mpr ⟨h, hx⟩⟩
      subst x
      exact ⟨a, hx, [], w, rfl, by simp, fun y hy => (hE ⟨y, hy⟩).elim⟩

private theorem first_match {x : ℕ} {p q t : List ℕ} (hx : x ∉ p)
    (h : (x :: q).Sublist (p ++ x :: t)) : q.Sublist t := by
  induction p with
  | nil => exact List.cons_sublist_cons.mp h
  | cons a p ih =>
    have hne : x ≠ a := fun he => hx (by simp [he])
    exact ih (fun hm => hx (List.mem_cons_of_mem a hm))
      ((List.sublist_cons_iff.mp h).resolve_right (by rintro ⟨u, he, _⟩; exact hne (List.cons.inj he).1))

private theorem complete_after {A : Finset ℕ} {k x : ℕ} {p t : List ℕ}
    (h : Complete (· ∈ A) (k + 1) (p ++ x :: t)) (hx : x ∈ A) (hn : x ∉ p) :
    Complete (· ∈ A.erase x) k t := by
  intro q hq hA hl
  apply first_match hn
  apply h
  · exact List.nodup_cons.mpr ⟨fun hm => (Finset.mem_erase.mp (hA x hm)).1 rfl, hq⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hx
    · exact (Finset.mem_erase.mp (hA a ha)).2
  · simp [hl]

private theorem covers_after {A : Finset ℕ} {x : ℕ} {p t : List ℕ}
    (h : Covers A (p ++ x :: t)) (hx : x ∈ A) (hn : x ∉ p) : Covers (A.erase x) t := by
  unfold Covers at h ⊢
  rw [← Finset.card_erase_add_one hx] at h
  exact complete_after h hx hn

private theorem complete_reverse {A : ℕ → Prop} {k : ℕ} {w : List ℕ}
    (h : Complete A k w) : Complete A k w.reverse := by
  intro p hp hA hl
  have hh := h p.reverse (by simpa using hp) (by simpa using hA) (by simpa using hl)
  simpa using hh.reverse

private theorem complete_before {A : Finset ℕ} {k x : ℕ} {p t : List ℕ}
    (h : Complete (· ∈ A) (k + 1) (p ++ x :: t)) (hx : x ∈ A) (hn : x ∉ t) :
    Complete (· ∈ A.erase x) k p := by
  have hr : Complete (· ∈ A) (k + 1) (t.reverse ++ x :: p.reverse) := by
    simpa [List.reverse_cons, List.append_assoc] using complete_reverse h
  simpa using complete_reverse (complete_after hr hx (by simpa using hn))

private theorem covers_before {A : Finset ℕ} {x : ℕ} {p t : List ℕ}
    (h : Covers A (p ++ x :: t)) (hx : x ∈ A) (hn : x ∉ t) : Covers (A.erase x) p := by
  unfold Covers at h ⊢
  rw [← Finset.card_erase_add_one hx] at h
  exact complete_before h hx hn

private theorem at_first {x : ℕ} {w : List ℕ} (hx : x ∈ w) :
    ∃ p t, w = p ++ x :: t ∧ x ∉ p := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    by_cases he : a = x
    · subst a
      exact ⟨[], w, rfl, by simp⟩
    · obtain ⟨p, t, rfl, hn⟩ := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm he))
      exact ⟨a :: p, t, rfl, by simp [Ne.symm he, hn]⟩

private theorem complete_two_lower {A : Finset ℕ} {w : List ℕ} (ha : 2 ≤ A.card)
    (h : Complete (· ∈ A) 2 w) : 2 * A.card - 1 ≤ w.length := by
  obtain ⟨x, hx, p, t, rfl, hp, hs⟩ := last_new (Finset.card_pos.mp (by omega))
    (complete_support h (by decide) ha)
  have hc := Finset.card_erase_add_one hx
  have hpl := supports_length hs
  have ht := complete_after h hx hp
  have htl := supports_length (complete_support ht (by decide) (by omega))
  simp only [List.length_append, List.length_cons]
  omega

private theorem complete_three_lower {A : Finset ℕ} {w : List ℕ} (ha : 3 ≤ A.card)
    (h : Complete (· ∈ A) 3 w) : 3 * A.card - 2 ≤ w.length := by
  obtain ⟨x, hx, p, t, rfl, hp, hs⟩ := last_new (Finset.card_pos.mp (by omega))
    (complete_support h (by decide) ha)
  have hc := Finset.card_erase_add_one hx
  have hpl := supports_length hs
  have ht := restrict_complete (complete_after h hx hp)
  have ht' := complete_two_lower (by omega) ht
  have hle := List.length_filter_le (p := fun a => decide (a ∈ A.erase x)) (l := t)
  simp only [List.length_append, List.length_cons]
  by_contra! hh
  have he : (restrictWord (A.erase x) t).length = t.length := by
    unfold restrictWord at ht' ⊢
    omega
  have hxt : x ∉ t := by
    have hz := List.length_filter_eq_length_iff.mp he
    intro hm
    have hbad := hz x hm
    simpa using hbad
  have hb := complete_two_lower (by omega) (complete_before h hx hxt)
  unfold restrictWord at ht'
  omega

private theorem projection_len {A B : Finset ℕ} {w : List ℕ} (hB : B ⊆ A)
    (hA : ∀ a ∈ A, a ∈ w) :
    (restrictWord B w).length + (A.card - B.card) ≤ w.length := by
  have hmem : ∀ a ∈ A \ B, a ∈ w.filter (fun x => decide (¬ decide (x ∈ B) = true)) := by
    intro a ha
    obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp ha
    simp [hA a ha, hb]
  have hlen := supports_length hmem
  rw [Finset.card_sdiff_of_subset hB] at hlen
  have he := List.length_eq_countP_add_countP (fun a => decide (a ∈ B)) (l := w)
  simp only [List.countP_eq_length_filter] at he
  unfold restrictWord
  omega

private theorem cut_sublist {x : ℕ} {u v p g q : List ℕ} (hx : x ∉ u) (hg : x ∉ g)
    (h : (u ++ x :: v).Sublist (p ++ x :: (g ++ x :: q))) :
    u.Sublist p ∨ v.Sublist q := by
  have hh : (u ++ x :: v).Sublist ((p ++ [x]) ++ (g ++ x :: q)) := by
    simpa [List.append_assoc] using h
  obtain ⟨l, r, hE, hl, hr⟩ := List.sublist_append_iff.mp hh
  rcases List.append_eq_append_iff.mp hE with ⟨a, rfl, _⟩ | ⟨a, _, rfl⟩
  · refine Or.inl (((List.sublist_append_left _ _).trans hl).of_sublist_append_left ?_)
    intro b hb hb'
    simp only [List.mem_singleton] at hb'
    exact hx (hb' ▸ hb)
  · exact Or.inr (first_match hg ((List.sublist_append_right _ _).trans hr))

private def Cut (A : Finset ℕ) (p q : List ℕ) : Prop :=
  ∀ B ⊆ A, Covers B p ∨ Covers (A \ B) q

private theorem valid_cut {A : Finset ℕ} {p g q : List ℕ} {x : ℕ}
    (h : Covers A (p ++ x :: (g ++ x :: q))) (hx : x ∈ A) (hg : x ∉ g) :
    Cut (A.erase x) p q := by
  intro B hB
  by_contra! hneg
  unfold Covers Complete at hneg
  push Not at hneg
  obtain ⟨⟨u, hu, hmu, hcu, hnu⟩, ⟨v, hv, hmv, hcv, hnv⟩⟩ := hneg
  have hnx : x ∉ u := fun h => (Finset.mem_erase.mp (hB (hmu x h))).1 rfl
  have hp : (u ++ x :: v).Nodup := by
    refine List.nodup_append.mpr ⟨hu, List.nodup_cons.mpr ⟨?_, hv⟩, ?_⟩
    · exact fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hmv x h)).1).1 rfl
    · intro a ha b hb he
      subst b
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hnx ha
      · exact (Finset.mem_sdiff.mp (hmv a hb)).2 (hmu a ha)
  have hm : ∀ a ∈ u ++ x :: v, a ∈ A := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (Finset.mem_erase.mp (hB (hmu a ha))).2
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hmv a ha)).1).2
  have hc := Finset.card_sdiff_add_card_eq_card hB
  have hlen := Finset.card_erase_add_one hx
  exact (cut_sublist hnx hg (h _ hp hm (by simp [hcu, hcv]; omega))).elim hnu hnv

private theorem cut_symm {A : Finset ℕ} {p q : List ℕ} (h : Cut A p q) : Cut A q p := by
  intro B hB
  have hs : A \ (A \ B) = B := by
    ext a
    simp only [Finset.mem_sdiff]
    by_cases ha : a ∈ B
    · simp [ha, hB ha]
    · simp [ha]
  simpa only [hs] using (h (A \ B) Finset.sdiff_subset).symm

private theorem cut_complete {A : Finset ℕ} {p q : List ℕ} {k : ℕ} (h : Cut A p q)
    (hn : ∀ B ⊆ A, B.card = A.card - k → ¬ Covers B p) : Complete (· ∈ A) k q := by
  intro v hv hAv hl
  let B := v.toFinset
  have hB : B ⊆ A := fun a ha => hAv a (List.mem_toFinset.mp ha)
  have hBc : B.card = k := by simp [B, List.toFinset_card_of_nodup hv, hl]
  have hs : A \ (A \ B) = B := by
    ext a
    simp only [Finset.mem_sdiff]
    by_cases ha : a ∈ B
    · simp [ha, hB ha]
    · simp [ha]
  have hC := (h (A \ B) Finset.sdiff_subset).resolve_left
    (hn _ Finset.sdiff_subset (by rw [Finset.card_sdiff_of_subset hB, hBc]))
  rw [hs] at hC
  exact hC v hv (fun a ha => List.mem_toFinset.mpr ha) (hl.trans hBc.symm)

private theorem filter_plus_count {A : Finset ℕ} {t : List ℕ} {x : ℕ} (hx : x ∉ A) :
    (restrictWord A t).length + t.count x ≤ t.length := by
  induction t with
  | nil => simp [restrictWord]
  | cons a t ih =>
    by_cases he : a = x
    · subst a
      simp [restrictWord, hx] at ih ⊢
      omega
    · by_cases ha : a ∈ A <;> simp [restrictWord, he, ha, List.count_cons] at ih ⊢ <;> omega

private theorem cut_from_short {A : Finset ℕ} {p q : List ℕ} (h : Cut A p q)
    (hP : ∀ a ∈ A, a ∈ p) {k e L : ℕ} (hk : k ≤ A.card)
    (hl : p.length ≤ A.card + e) (hLe : A.card - k + e < L)
    (hmin : ∀ B : Finset ℕ, B.card = A.card - k → ∀ w, Covers B w → L ≤ w.length) :
    Complete (· ∈ A) k q := by
  apply cut_complete h
  intro B hB hBc hCov
  have hb := projection_len hB hP
  have hh := hmin B hBc (restrictWord B p) (restrict_complete hCov)
  omega

private def minimumBound : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 7
  | 4 => 12
  | 5 => 19
  | 6 => 28
  | _ => 39

private theorem cover_two_min {A : Finset ℕ} {w : List ℕ} (hA : A.card = 2)
    (h : Covers A w) : 3 ≤ w.length := by
  have hh : Complete (· ∈ A) 2 w := by simpa only [Covers, hA] using h
  simpa [hA] using complete_two_lower (by omega) hh

private theorem cover_three_min {A : Finset ℕ} {w : List ℕ} (hA : A.card = 3)
    (h : Covers A w) : 7 ≤ w.length := by
  have hh : Complete (· ∈ A) 3 w := by simpa only [Covers, hA] using h
  simpa [hA] using complete_three_lower (by omega) hh

private theorem cover_min {A : Finset ℕ} {w : List ℕ} (h : Covers A w) :
    A.card ≤ w.length := by
  exact (h _ (Finset.nodup_toList A) (by simp) (by simp)).length_le.trans_eq' (Finset.length_toList A)

set_option maxHeartbeats 0 in
private theorem minimum_through_six {A : Finset ℕ} {w : List ℕ} (hn : A.card ≤ 6)
    (hw : Covers A w) : minimumBound A.card ≤ w.length := by
  generalize hc : A.card = n at hn ⊢
  induction n using Nat.strong_induction_on generalizing A w with
  | h n ih =>
    by_cases hn0 : n ≤ 1
    · have h := cover_min hw
      interval_cases n <;> simp_all [minimumBound]
    by_cases hn2 : n = 2
    · rcases hn2 with rfl
      exact cover_two_min hc hw
    have hn3 : 3 ≤ n := by omega
    by_contra! hlen
    obtain ⟨x, hx, p, t, rfl, hpx, hs⟩ :=
      last_new (Finset.card_pos.mp (by omega)) (complete_support hw (by omega) le_rfl)
    let B := A.erase x
    have hBc : B.card = n - 1 := by simp [B, Finset.card_erase_of_mem hx, hc]
    have hB : x ∉ B := by simp [B]
    have hsB : ∀ a ∈ B, a ∈ p := hs
    have hp := supports_length hsB
    have hmin : ∀ s, Covers B s → minimumBound (n - 1) ≤ (restrictWord B s).length := by
      intro s hh
      have h := ih (n - 1) (by omega) (restrict_complete hh) hBc (by omega)
      simpa [hBc] using h
    have ht := hmin t (covers_after hw hx hpx)
    have hcost := filter_plus_count (t := t) hB
    simp only [List.length_append, List.length_cons] at hlen
    by_cases hxt : x ∈ t
    swap
    · have hprev := hmin p (covers_before hw hx hxt)
      have hcp := filter_plus_count (t := p) hB
      interval_cases n <;> simp only [minimumBound] at * <;> omega
    obtain ⟨g, v, rfl, hg⟩ := at_first hxt
    have hcut : Cut B p v := valid_cut hw hx hg
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true,
      List.length_append, List.length_cons] at hcost hlen
    have hcgv : g.count x = 0 := by simpa [List.count_eq_zero] using hg
    by_cases hmore : x ∈ v
    swap
    · have hw' : Covers A ((p ++ x :: g) ++ x :: v) := by
        simpa [List.append_assoc] using hw
      have hlast := hmin (p ++ x :: g) (covers_before hw' hx hmore)
      have hlastCost := filter_plus_count (t := p ++ x :: g) hB
      simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true,
        List.length_append, List.length_cons] at hlastCost
      have hBefore : minimumBound (n - 1) + 1 ≤ p.length + g.length + 1 := by omega
      have hCount := List.count_pos_iff.mpr hxt
      interval_cases n
      · simp only [minimumBound] at hlen ht hBefore
        omega
      · simp only [minimumBound] at hlen ht hBefore
        omega
      · have hC : Complete (· ∈ B) 2 v := by
          refine cut_from_short (e := 0) (L := 3) hcut hsB (by omega) ?_ (by omega) ?_
          · simp only [minimumBound] at ht hlen
            omega
          · intro D hD r hh
            exact cover_two_min (by omega) hh
        have hV := complete_two_lower (by omega) hC
        simp only [minimumBound] at hlen ht hBefore
        omega
      · have hC : Complete (· ∈ B) 2 v := by
          refine cut_from_short (e := 1) (L := 7) hcut hsB (by omega) ?_ (by omega) ?_
          · simp only [minimumBound] at ht hlen
            omega
          · intro D hD r hh
            exact cover_three_min (by omega) hh
        have hV := complete_two_lower (by omega) hC
        simp only [minimumBound] at hlen ht hBefore
        omega
    have hvx := List.count_pos_iff.mpr hmore
    have hn6 : n = 6 := by
      interval_cases n <;> simp only [minimumBound] at hlen ht <;> omega
    rcases hn6 with rfl
    obtain ⟨u, r, rfl, hu⟩ := at_first hmore
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true,
      List.length_append, List.length_cons, minimumBound] at hcost hlen ht hvx
    have hcr : r.count x = 0 := by omega
    have hr : x ∉ r := by
      intro h
      have hh := List.count_pos_iff.mpr h
      omega
    have hC : Complete (· ∈ B) 3 (u ++ x :: r) := by
      refine cut_from_short (e := 0) (L := 3) hcut hsB (by omega) (by omega) (by omega) ?_
      intro D hD s hDs
      exact cover_two_min (by omega) hDs
    have htail := complete_three_lower (by omega) (restrict_complete hC)
    have htailCount := filter_plus_count (t := u ++ x :: r) hB
    simp only [List.count_append, List.count_cons, beq_self_eq_true, if_true,
      List.length_append, List.length_cons] at htailCount
    let P := p ++ x :: g
    have hP : P.length ≤ 12 := by
      simp only [P, List.length_append, List.length_cons]
      omega
    have hW' : Covers A (P ++ x :: (u ++ x :: r)) := by
      simpa [P, List.append_assoc] using hw
    have hCut' : Cut B P r := valid_cut hW' hx hu
    have hwLast : Covers A ((P ++ x :: u) ++ x :: r) := by
      simpa [List.append_assoc] using hW'
    have hLL := hmin (P ++ x :: u) (covers_before hwLast hx hr)
    have hLLCount := filter_plus_count (t := P ++ x :: u) hB
    simp only [P, List.count_append, List.count_cons, beq_self_eq_true, if_true,
      List.length_append, List.length_cons, minimumBound] at hLLCount hLL
    have hrL : r.length ≤ 5 := by omega
    have hPCount : 1 ≤ P.count x := by
      simp only [P, List.count_append, List.count_cons, beq_self_eq_true, if_true]
      omega
    by_cases hR : ∀ a ∈ B, a ∈ r
    · have ht' : Complete (· ∈ B) 3 P := by
        refine cut_from_short (e := 0) (L := 3) (cut_symm hCut') hR (by omega)
          (by omega) (by omega) ?_
        intro D hD s hDs
        exact cover_two_min (by omega) hDs
      have hh := complete_three_lower (by omega) ht'
      omega
    · push Not at hR
      obtain ⟨a, ha, haR⟩ := hR
      have hD : B.erase a ⊆ B := Finset.erase_subset _ _
      have hsd : B \ B.erase a = {a} := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        grind
      have hCov : Covers (B.erase a) P := by
        refine (hCut' _ hD).resolve_right ?_
        rw [hsd]
        intro h
        exact haR (complete_support h (by simp) le_rfl a (by simp))
      have hBc' : (B.erase a).card = 4 := by rw [Finset.card_erase_of_mem ha]; omega
      have hPc := ih 4 (by decide) (restrict_complete hCov) hBc' (by decide)
      have hPn := filter_plus_count (t := P) (x := x) (show x ∉ B.erase a from fun hh => hB (hD hh))
      simp only [minimumBound] at hPc
      omega

private theorem length_restrict_eq_sum (A : Finset ℕ) (w : List ℕ) :
    (restrictWord A w).length = ∑ a ∈ A, w.count a := by
  rw [restrictWord, ← List.countP_eq_length_filter, ← Finset.sum_filter_count_eq_countP (· ∈ A)]
  apply Finset.sum_subset
  · exact fun a ha => (Finset.mem_filter.mp ha).2
  · intro a ha ha'
    apply List.count_eq_zero.mpr
    intro hm
    exact ha' (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm, ha⟩)

private theorem support_count {A : Finset ℕ} {p : List ℕ} (h : ∀ a ∈ A, a ∈ p) :
    ∀ a ∈ A, 1 ≤ p.count a := fun a ha => List.count_pos_iff.mpr (h a ha)

private theorem cover_five_min {A : Finset ℕ} {w : List ℕ} (hA : A.card = 5)
    (hw : Covers A w) : 19 ≤ w.length := by
  have h := minimum_through_six (by omega : A.card ≤ 6) hw
  simpa [hA, minimumBound] using h

private theorem cover_four_min {A : Finset ℕ} {w : List ℕ} (hA : A.card = 4)
    (hw : Covers A w) : 12 ≤ w.length := by
  have h := minimum_through_six (by omega : A.card ≤ 6) hw
  simpa [hA, minimumBound] using h

private theorem missing_at_cut {A : Finset ℕ} {p q : List ℕ} {a : ℕ} (h : Cut A p q)
    (ha : a ∈ A) (hp : a ∉ p) : Covers (A.erase a) q := by
  have hs : ({a} : Finset ℕ) ⊆ A := Finset.singleton_subset_iff.mpr ha
  have h' := (h _ hs).resolve_left (fun hh =>
    hp (complete_support hh (by simp) le_rfl a (by simp)))
  simpa [Finset.sdiff_singleton_eq_erase] using h'

private theorem distinguished_four {A : Finset ℕ} {q : List ℕ} {a : ℕ} (hc : A.card = 6)
    (ha : a ∈ A) (hw : ∀ S ⊆ A, S.card = 4 → a ∈ S → Covers S q) :
    18 ≤ q.length := by
  let J := A.erase a
  have hJ : J.card = 5 := by simp [J, Finset.card_erase_of_mem ha, hc]
  have haj : a ∉ J := by simp [J]
  have hsmall : ∀ D ⊆ J, D.card = 3 → Covers (insert a D) q := by
    intro D hD hDc
    apply hw
    · exact Finset.insert_subset_iff.mpr ⟨ha, hD.trans (Finset.erase_subset _ _)⟩
    · rw [Finset.card_insert_of_notMem (fun h => haj (hD h)), hDc]
    · simp
  have h3 : Complete (· ∈ J) 3 q := by
    intro r hr hrA hrL
    have hsub : r.toFinset ⊆ J := fun x hx => hrA x (List.mem_toFinset.mp hx)
    have hcard : r.toFinset.card = 3 := by simp [List.toFinset_card_of_nodup hr, hrL]
    exact covers_complete (hsmall _ hsub hcard) (by simp [Finset.card_insert_of_notMem (fun h => haj (hsub h)), hcard])
      r hr (fun x hx => Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)) hrL
  have hlo := complete_three_lower (by omega) (restrict_complete h3)
  rw [hJ] at hlo
  have hcq := filter_plus_count (t := q) haj
  rw [length_restrict_eq_sum] at hlo hcq
  by_contra! hlen
  have h5 : q.count a ≤ 4 := by omega
  let T := J.powersetCard 3
  have hT : T.card = 10 := by simp [T, Finset.card_powersetCard, hJ, Nat.choose]
  have hterm : ∀ D ∈ T, 12 ≤ (∑ x ∈ D, q.count x) + q.count a := by
    intro D hD
    obtain ⟨hD', hDc⟩ := Finset.mem_powersetCard.mp hD
    have hna : a ∉ D := fun h => haj (hD' h)
    have h := cover_four_min (by simp [Finset.card_insert_of_notMem hna, hDc])
      (restrict_complete (hsmall D hD' hDc))
    rw [length_restrict_eq_sum, Finset.sum_insert hna] at h
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, hT, nsmul_eq_mul] at hsum
  have hdouble : (∑ D ∈ T, ∑ x ∈ D, q.count x) = 6 * (∑ x ∈ J, q.count x) := by
    calc
      _ = ∑ D ∈ T, ∑ x ∈ J, if x ∈ D then q.count x else 0 := by
        apply Finset.sum_congr rfl
        intro D hD
        rw [← Finset.sum_filter]
        congr 1
        have hsub := (Finset.mem_powersetCard.mp hD).1
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hsub h, h⟩, And.right⟩
      _ = ∑ x ∈ J, ∑ D ∈ T, if x ∈ D then q.count x else 0 := Finset.sum_comm
      _ = ∑ x ∈ J, 6 * q.count x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have h := Finset.card_filter_powersetCard_subset {x} J 3
          (Finset.singleton_subset_iff.mpr hx) (by simp)
        simpa [T, Finset.singleton_subset_iff, hJ, Nat.choose] using h
      _ = _ := by rw [Finset.mul_sum]
  rw [hdouble] at hsum
  omega

private theorem cut_six_short {A : Finset ℕ} {p q : List ℕ} (hA : A.card = 6)
    (hp : p.length ≤ 7) (h : Cut A p q) : 18 ≤ q.length := by
  by_cases hs : ∀ a ∈ A, a ∈ p
  swap
  · push Not at hs
    obtain ⟨a, ha, hp'⟩ := hs
    have h := cover_five_min (by rw [Finset.card_erase_of_mem ha, hA]) (missing_at_cut h ha hp')
    omega
  have hlen : (∑ a ∈ A, p.count a) ≤ 7 := by
    rw [← length_restrict_eq_sum]
    exact (List.length_filter_le _ _).trans hp
  have hfreq := support_count hs
  obtain ⟨a, ha, huniq⟩ : ∃ a ∈ A, ∀ b ∈ A, b ≠ a → p.count b = 1 := by
    by_cases he : ∃ a ∈ A, 2 ≤ p.count a
    · obtain ⟨a, ha, ha2⟩ := he
      refine ⟨a, ha, fun b hb hba => ?_⟩
      have hb2 := hfreq b hb
      by_contra! hn
      have hab : ({a, b} : Finset ℕ) ⊆ A :=
        Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      have hsum : (∑ x ∈ A \ {a, b}, p.count x) + (∑ x ∈ ({a,b} : Finset ℕ), p.count x) =
          ∑ x ∈ A, p.count x := Finset.sum_sdiff hab
      have hcle : (A \ {a,b}).card ≤ ∑ x ∈ A \ {a,b}, p.count x := by
        simpa using (Finset.sum_le_sum (fun x hx => hfreq x (Finset.mem_sdiff.mp hx).1) :
          (∑ _ ∈ A \ {a,b}, 1) ≤ ∑ x ∈ A \ {a,b}, p.count x)
      have hcard : (A \ {a,b}).card = 4 := by
        rw [Finset.card_sdiff_of_subset hab, hA]
        simp [Finset.card_pair (Ne.symm hba)]
      rw [hcard] at hcle
      rw [Finset.sum_insert (by simp [Ne.symm hba]), Finset.sum_singleton] at hsum
      omega
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
      refine ⟨a, ha, ?_⟩
      intro b hb _
      have hb1 := hfreq b hb
      have hb2 : ¬ 2 ≤ p.count b := fun h => he ⟨b, hb, h⟩
      omega
  apply distinguished_four hA ha
  intro S hS hc hsa
  let D := A \ S
  have hD : D ⊆ A := Finset.sdiff_subset
  have hDc : D.card = 2 := by simp [D, Finset.card_sdiff_of_subset hS, hA, hc]
  have hleft : ¬ Covers D p := by
    intro hl
    have hs := cover_two_min hDc (restrict_complete hl)
    have he : (∑ x ∈ D, p.count x) = 2 := by
      rw [Finset.sum_const_nat (m := 1) (fun x hx =>
        huniq x (hD hx) (fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hsa))), hDc]
    rw [length_restrict_eq_sum, he] at hs
    omega
  have hh := (h D hD).resolve_left hleft
  have he : A \ D = S := by
    ext x
    simp only [D, Finset.mem_sdiff]
    by_cases hx : x ∈ S
    · simp [hx, hS hx]
    · simp [hx]
  rwa [he] at hh

private theorem covers_restrict_larger {A B : Finset ℕ} {w : List ℕ} (h : Covers A w)
    (hAB : A ⊆ B) : Covers A (restrictWord B w) := by
  intro p hp ha hl
  have h' := (h p hp ha hl).filter (fun a => decide (a ∈ B))
  rwa [List.filter_eq_self.mpr (fun a hm => decide_eq_true (hAB (ha a hm)))] at h'

private theorem cut_restrict {A : Finset ℕ} {p q : List ℕ} (h : Cut A p q) :
    Cut A (restrictWord A p) (restrictWord A q) := by
  intro B hB
  exact (h B hB).imp (fun hh => covers_restrict_larger hh hB)
    (fun hh => covers_restrict_larger hh Finset.sdiff_subset)

private theorem cover_six_min {A : Finset ℕ} {w : List ℕ} (hA : A.card = 6)
    (hw : Covers A w) : 28 ≤ w.length := by
  have h := minimum_through_six (by omega : A.card ≤ 6) hw
  simpa [hA, minimumBound] using h

private theorem cut_six_eight {A : Finset ℕ} {p r : List ℕ} (hA : A.card = 6)
    (hp : p.length ≤ 8) (h : Cut A p r) : 16 ≤ r.length := by
  by_cases hs : ∀ a ∈ A, a ∈ p
  · have ht : Complete (· ∈ A) 3 r := by
      refine cut_from_short (e := 2) (L := 7) h hs (by omega) (by omega) (by omega) ?_
      intro D hD s hDs
      exact cover_three_min (by omega) hDs
    have h := complete_three_lower (by omega) ht
    omega
  · push Not at hs
    obtain ⟨a, ha, hp'⟩ := hs
    have h := cover_five_min (by rw [Finset.card_erase_of_mem ha, hA]) (missing_at_cut h ha hp')
    omega

set_option maxHeartbeats 0 in
private theorem seven_frequencies {A : Finset ℕ} {w : List ℕ} (hA : A.card = 7)
    (hw : Covers A w) (hL : w.length ≤ 38) {x : ℕ} (hx : x ∈ A) : 4 ≤ w.count x := by
  by_contra! hcount
  obtain ⟨p, t, rfl, hp⟩ := at_first (complete_support hw (by omega) le_rfl x hx)
  let B := A.erase x
  have hB : B.card = 6 := by simp [B, Finset.card_erase_of_mem hx, hA]
  have hxB : x ∉ B := by simp [B]
  have hmin : ∀ s, Covers B s → 28 ≤ (restrictWord B s).length :=
    fun s hh => cover_six_min hB (restrict_complete hh)
  have ht := hmin t (covers_after hw hx hp)
  have htc := filter_plus_count (t := t) hxB
  simp only [List.length_append, List.length_cons, List.count_append,
    List.count_cons, beq_self_eq_true, if_true] at hL hcount
  by_cases htX : x ∈ t
  swap
  · have hpre := hmin p (covers_before hw hx htX)
    have hpc := filter_plus_count (t := p) hxB
    omega
  obtain ⟨g, v, rfl, hg⟩ := at_first htX
  have hcut : Cut B p v := valid_cut hw hx hg
  simp only [List.length_append, List.length_cons, List.count_append,
    List.count_cons, beq_self_eq_true, if_true] at hcount hL htc
  by_cases hvX : x ∈ v
  swap
  · have hW : Covers A ((p ++ x :: g) ++ x :: v) := by simpa [List.append_assoc] using hw
    have hpre := hmin (p ++ x :: g) (covers_before hW hx hvX)
    have hpc := filter_plus_count (t := p ++ x :: g) hxB
    have hv : 16 ≤ v.length := cut_six_eight hB (by omega) hcut
    simp only [List.length_append, List.length_cons, List.count_append,
      List.count_cons, beq_self_eq_true, if_true] at hpc
    omega
  obtain ⟨u, r, rfl, hu⟩ := at_first hvX
  simp only [List.length_append, List.length_cons, List.count_append,
    List.count_cons, beq_self_eq_true, if_true] at hcount hL htc
  have hr : x ∉ r := by
    intro he
    have h := List.count_pos_iff.mpr he
    omega
  let P := p ++ x :: g
  let Q := u ++ x :: r
  have hW : Covers A ((P ++ x :: u) ++ x :: r) := by simpa [P, List.append_assoc] using hw
  have hW' : Covers A (P ++ x :: (u ++ x :: r)) := by simpa [P, List.append_assoc] using hw
  have hlast := hmin (P ++ x :: u) (covers_before hW hx hr)
  dsimp only [P] at hlast
  have hlastc := filter_plus_count (t := P ++ x :: u) hxB
  simp only [P, List.length_append, List.length_cons, List.count_append,
    List.count_cons, beq_self_eq_true, if_true] at hlastc
  have hCutLast : Cut B P r := valid_cut hW' hx hu
  have hP := filter_plus_count (t := P) hxB
  have hQ := filter_plus_count (t := Q) hxB
  have hp7 : (restrictWord B p).length ≤ 7 := by
    have hh := filter_plus_count (t := p) hxB
    omega
  have hr7 : (restrictWord B r).length ≤ 7 := by
    have hh := filter_plus_count (t := r) hxB
    omega
  have hP18 := cut_six_short hB hr7 (cut_symm (cut_restrict hCutLast))
  have hQ18 := cut_six_short hB hp7 (cut_restrict hcut)
  change 18 ≤ (restrictWord B Q).length at hQ18
  dsimp only [P, Q] at hP18 hQ18
  simp only [P, List.length_append, List.length_cons, List.count_append,
    List.count_cons, beq_self_eq_true, if_true] at hP
  simp only [Q, List.length_append, List.length_cons, List.count_append,
    List.count_cons, beq_self_eq_true, if_true] at hQ
  omega

private theorem seven_first_arch {A : Finset ℕ} {w : List ℕ} (hA : A.card = 7)
    (hw : Covers A w) (hL : w.length ≤ 38) :
    w.length = 38 ∧
      ∃ x ∈ A, ∃ p t, w = p ++ x :: t ∧
        p.Nodup ∧ p.toFinset = A.erase x ∧ p.length = 6 ∧ w.count x = 4 := by
  obtain ⟨x, hx, p, t, rfl, hp, hB⟩ := last_new
    (Finset.card_pos.mp (by omega)) (complete_support hw (by omega) le_rfl)
  have hBc : (A.erase x).card = 6 := by simp [Finset.card_erase_of_mem hx, hA]
  have hPl := supports_length hB
  have hPc : p.count x = 0 := List.count_eq_zero.mpr hp
  have hT := cover_six_min hBc (restrict_complete (covers_after hw hx hp))
  have hTc := filter_plus_count (t := t) (x := x) (show x ∉ A.erase x by simp)
  have hcount := seven_frequencies hA hw hL hx
  simp only [List.length_append, List.length_cons] at hL ⊢
  simp [List.count_cons, hPc] at hcount
  have hlen : p.length = 6 := by omega
  refine ⟨by omega, x, hx, p, t, rfl, ?_, ?_, hlen, by simp [List.count_cons, hPc]; omega⟩
  · have hcard := Finset.card_le_card (show A.erase x ⊆ p.toFinset from fun a ha =>
      List.mem_toFinset.mpr (hB a ha))
    have hb := List.toFinset_card_le p
    have he : ((p : Multiset ℕ).toFinset).card = (p : Multiset ℕ).card := by
      change p.toFinset.card = p.length
      omega
    simpa using Multiset.toFinset_card_eq_card_iff_nodup.mp he
  · symm
    apply Finset.eq_of_subset_of_card_le
    · exact fun a ha => List.mem_toFinset.mpr (hB a ha)
    · have hb := List.toFinset_card_le p
      omega

/-- The cyclic block of ordinary letters with one omitted letter. -/
private def ordinary (n d : ℕ) : List ℕ :=
  List.range' (d + 1) (n - 3 - d) ++ List.range d

private theorem mem_ordinary {n d a : ℕ} (hd : d ≤ n - 2) :
    a ∈ ordinary n d ↔ a < n - 2 ∧ a ≠ d := by
  simp only [ordinary, List.mem_append, List.mem_range'_1, List.mem_range]
  omega

private def leftMiddle (n j : ℕ) : List ℕ :=
  let d := n - j
  List.range' (d + 1) (n - 3 - d) ++ List.range (d - 1) ++ [n - 2, d - 1]

private def rightMiddle (n j : ℕ) : List ℕ :=
  let d := n - j
  [d + 1, n - 2] ++ List.range' (d + 2) (n - 4 - d) ++ List.range d

private def beta (n j : ℕ) : List ℕ :=
  if j = 1 then List.range (n - 2) ++ [n - 2]
  else if j = 2 then List.range (n - 2)
  else if j = 3 then (n - 2) :: List.range (n - 3)
  else if j + 3 = n then ordinary n 3 ++ [n - 2]
  else if j + 2 = n then 3 :: ordinary n 3
  else if j + 1 = n then (n - 2) :: (3 :: ordinary n 3)
  else if 2 * j + 2 ≤ n then leftMiddle n j
  else if n + 2 ≤ 2 * j then rightMiddle n j
  else ordinary n (n - j)

private def sep (n : ℕ) (b : Bool) (j : ℕ) : List ℕ :=
  if n % 2 = 1 ∧ 2 * j = n + 1 then
    if b then [n - 2, n - 1] else [n - 1, n - 2]
  else [n - 1]

private def block (n : ℕ) (b : Bool) (j : ℕ) : List ℕ :=
  sep n b j ++ beta n j

private def pref (n : ℕ) (b : Bool) (j : ℕ) : List ℕ :=
  (List.range' 1 j).flatMap (block n b)

private theorem pref_succ (n : ℕ) (b : Bool) (j : ℕ) :
    pref n b (j + 1) = pref n b j ++ block n b (j + 1) := by
  simp [pref, List.range'_concat, Nat.add_comm]

private theorem pref_sub {n j k : ℕ} {b : Bool} (h : j ≤ k) :
    (pref n b j).Sublist (pref n b k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have he := List.range'_append (s := 1) (m := j) (n := d) (step := 1)
  unfold pref
  rw [← he, List.flatMap_append]
  exact List.sublist_append_left _ _

private theorem mem_sep {n j x : ℕ} {b : Bool} :
    x ∈ sep n b j ↔ x = n - 1 ∨ (n % 2 = 1 ∧ 2 * j = n + 1 ∧ x = n - 2) := by
  cases b <;> unfold sep <;> split <;> simp_all <;> grind

private theorem mem_beta {n j x : ℕ} (hn : 10 ≤ n) (hj : 1 ≤ j) (hj' : j < n) :
    x ∈ beta n j ↔
      (x < n - 2 ∧ (j ≤ 2 ∨ n - 2 ≤ j ∨ x ≠ n - j)) ∨
      (x = n - 2 ∧ j ≠ 2 ∧ j + 2 ≠ n ∧ (2 * j + 2 ≤ n ∨ n + 2 ≤ 2 * j)) := by
  unfold beta
  split_ifs
  all_goals
    try rw [mem_ordinary (by omega : n - j ≤ n - 2)]
    try simp only [leftMiddle, rightMiddle, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_append, List.mem_range, List.mem_range'_1,
      mem_ordinary (by omega : 3 ≤ n - 2)]
    omega

private theorem mem_block {n j x : ℕ} {b : Bool} (hn : 10 ≤ n)
    (hj : 1 ≤ j) (hj' : j < n) (hx : x < n) :
    x ∈ block n b j ↔
      ¬ (x < n - 2 ∧ 3 ≤ j ∧ j + 3 ≤ n ∧ x = n - j) ∧
      ¬ (x = n - 2 ∧ (j = 2 ∨ j + 2 = n ∨ j = n / 2)) := by
  simp only [block, List.mem_append, mem_sep, mem_beta hn hj hj']
  omega

private theorem last_beta {n j : ℕ} (hn : 10 ≤ n) (hj : 2 ≤ j) (hj' : j + 4 ≤ n) :
    ∃ u, beta n j = u ++ [n - j - 1] := by
  unfold beta
  split_ifs <;> try omega
  · subst j
    refine ⟨List.range (n - 3), ?_⟩
    rw [show List.range (n - 2) = List.range (n - 3) ++ [n - 3] by
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, List.range_succ]]
    rw [show n - 3 = n - 2 - 1 by omega]
  · subst j
    refine ⟨(n - 2) :: List.range (n - 4), ?_⟩
    rw [show n - 3 = (n - 4) + 1 by omega, List.range_succ]
    rfl
  · refine ⟨(List.range' (n - j + 1) (n - 3 - (n - j)) ++
      List.range (n - j - 1)) ++ [n - 2], ?_⟩
    simp [leftMiddle, List.append_assoc]
  · simp only [rightMiddle]
    refine ⟨[n - j + 1, n - 2] ++ List.range' (n - j + 2) (n - 4 - (n - j)) ++
      List.range (n - j - 1), ?_⟩
    rw [show List.range (n - j) = List.range (n - j - 1) ++ [n - j - 1] by
      conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega, List.range_succ]]
    simp [List.append_assoc]
  · unfold ordinary
    refine ⟨List.range' (n - j + 1) (n - 3 - (n - j)) ++ List.range (n - j - 1), ?_⟩
    rw [show List.range (n - j) = List.range (n - j - 1) ++ [n - j - 1] by
      conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega, List.range_succ]]
    simp [List.append_assoc]

private theorem last_pref {n j a : ℕ} {b : Bool} (hj : 0 < j)
    (h : ∃ u, beta n j = u ++ [a]) : ∃ u, pref n b j = u ++ [a] := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  refine ⟨pref n b k ++ sep n b (k + 1) ++ u, ?_⟩
  rw [pref_succ]
  simp [block, hu, List.append_assoc]

private theorem complete_last {n k a : ℕ} {w u p : List ℕ}
    (h : Complete (fun x => x < n) k w) (hw : w = u ++ [a])
    (hp : p.Nodup) (hA : ∀ x ∈ p, x < n) (hl : p.length = k) (ha : a ∉ p) :
    (p ++ [a]).Sublist w := by
  subst w
  exact complete_append_letter (complete_before_tail h) (by simp) hp
    (fun x hx => ⟨hA x hx, by simpa using fun he : x = a => ha (he ▸ hx)⟩) hl

private def leftHead (n j : ℕ) : List ℕ :=
  if j = 1 then List.range (n - 3)
  else if j = 2 then List.range (n - 4)
  else if j = 3 then (n - 2) :: List.range (n - 5)
  else List.range' (n - j + 1) (n - 3 - (n - j)) ++ List.range (n - j - 1)

private def leftEnd (n j : ℕ) : List ℕ :=
  if j = 1 then [n - 3, n - 2]
  else if j ≤ 3 then [n - j - 2, n - j - 1]
  else [n - 2, n - j - 1]

private theorem beta_left {n j : ℕ} (hn : 10 ≤ n) (hj : 1 ≤ j)
    (hk : 2 * j + 2 ≤ n) :
    beta n j = leftHead n j ++ leftEnd n j := by
  unfold beta leftHead leftEnd
  split_ifs <;> try omega
  · rw [show n - 2 = n - 3 + 1 by omega, List.range_succ]
    simp [List.append_assoc]
  · simp only [show n - 2 = (n - 4) + 1 + 1 by omega, List.range_succ, List.append_assoc]
    simp_all <;> omega
  · simp only [show n - 3 = (n - 5) + 1 + 1 by omega, List.range_succ, List.append_assoc]
    simp_all <;> omega
  · rfl

private theorem in_leftHead {n j a : ℕ} (hj : 1 ≤ j) (hn : 10 ≤ n)
    (h : 2 * j + 2 ≤ n) (ha : a < n - 2) (h₁ : a ≠ n - j)
    (h₂ : a ≠ n - j - 1) (h₃ : j ≤ 3 → a ≠ n - j - 2) :
    a ∈ leftHead n j := by
  unfold leftHead
  split_ifs <;> simp only [List.mem_range, List.mem_cons, List.mem_append, List.mem_range'_1] <;> omega

private theorem before_leftEnd {n j : ℕ} {b : Bool}
    (hn : 10 ≤ n) (hj : 1 ≤ j) (hj' : 2 * j + 2 ≤ n) :
    (pref n b (j - 1) ++ sep n b j ++ leftHead n j).Sublist (pref n b j) := by
  have h := pref_succ n b (j - 1)
  rw [show j - 1 + 1 = j by omega, block, beta_left hn hj hj'] at h
  rw [h]
  simp [List.append_assoc]

private theorem left_access {n j : ℕ} {b : Bool} {p : List ℕ}
    (hn : 10 ≤ n) (hj : 1 ≤ j) (hj' : 2 * j + 2 ≤ n)
    (h : Complete (fun x => x < n ∧ x ≠ n - j - 2 ∧ x ≠ n - 2) j
      (pref n b (j - 1) ++ sep n b j ++ leftHead n j))
    (hp : p.Nodup) (hA : ∀ x ∈ p, x < n ∧ x ≠ n - j - 2 ∧ x ≠ n - 2)
    (hl : p.length = j) : (p ++ [n - j - 2]).Sublist (pref n b j) := by
  have heq : pref n b j = (pref n b (j - 1) ++ sep n b j ++ leftHead n j) ++ leftEnd n j := by
    conv_lhs => rw [show j = j - 1 + 1 by omega, pref_succ, show j - 1 + 1 = j by omega]
    simp [block, beta_left hn hj hj', List.append_assoc]
  by_cases h3 : j ≤ 3
  · rw [heq]
    apply complete_append_letter h _ hp hA hl
    unfold leftEnd
    split_ifs <;> simp <;> omega
  · have hE : leftHead n j = (List.range' (n - j + 1) (n - 3 - (n - j)) ++
        List.range (n - j - 2)) ++ [n - j - 2] := by
      simp only [leftHead, if_neg (by omega : j ≠ 1), if_neg (by omega : j ≠ 2),
        if_neg (by omega : j ≠ 3)]
      conv_lhs => rw [show n - j - 1 = (n - j - 2) + 1 by omega, List.range_succ]
      simp [List.append_assoc]
    have hsub := h p hp hA hl
    simp only [hE, ← List.append_assoc] at hsub
    apply List.Sublist.trans _ (before_leftEnd hn hj hj')
    simp only [hE, ← List.append_assoc]
    refine (hsub.of_sublist_append_left ?_).append (List.Sublist.refl _)
    intro a ha ha'
    exact (hA a ha).2.1 (by simpa using ha')

private theorem snoc_of_length {p : List ℕ} {k : ℕ} (h : p.length = k + 1) :
    ∃ q a, p = q ++ [a] := by
  cases p using List.reverseRecOn with
  | nil => simp at h
  | append_singleton q a => exact ⟨q, a, rfl⟩

private theorem snoc_data {p : List ℕ} {a k : ℕ} {A : ℕ → Prop}
    (hp : (p ++ [a]).Nodup) (hA : ∀ x ∈ p ++ [a], A x) (hl : (p ++ [a]).length = k + 1) :
    p.Nodup ∧ (∀ x ∈ p, A x) ∧ p.length = k ∧ a ∉ p ∧ A a := by
  refine ⟨(List.nodup_append.mp hp).1, fun x hx => hA x (by simp [hx]), by simpa using hl,
    fun hm => (List.nodup_append.mp hp).2.2 a hm a (by simp) rfl, hA a (by simp)⟩

private theorem pref_end_ord {n j : ℕ} {b : Bool} (hn : 10 ≤ n) (hj : 3 ≤ j) (hj' : j + 3 ≤ n) :
    ∃ u, pref n b (j - 1) = u ++ [n - j] := by
  have h := last_beta (j := j - 1) hn (by omega) (by omega)
  rw [show n - (j - 1) - 1 = n - j by omega] at h
  exact last_pref (by omega) h

private theorem pref_end_mark {n j : ℕ} {b : Bool} (hn : 10 ≤ n)
    (hj : j = 2 ∨ j + 2 = n) :
    ∃ u, pref n b (j - 1) = u ++ [n - 2] := by
  apply last_pref (by omega)
  unfold beta
  rcases hj with rfl | hj
  · exact ⟨List.range (n - 2), rfl⟩
  · split_ifs
    all_goals first | exact ⟨ordinary n 3, rfl⟩ | omega

private theorem pref_split {n j : ℕ} {b : Bool} (hj : 0 < j) :
    pref n b j = pref n b (j - 1) ++ (sep n b j ++ beta n j) := by
  have h := pref_succ n b (j - 1)
  simpa only [show j - 1 + 1 = j by omega, block] using h

private def trimPref (n : ℕ) (b : Bool) (j : ℕ) : List ℕ :=
  pref n b (j - 1) ++ sep n b j ++ leftHead n j

private theorem central_mark {n j : ℕ} {b : Bool} (hn : 10 ≤ n) (hj : j = n / 2)
    (hfull : Complete (fun x => x < n) (j - 2) (pref n b (j - 2)))
    (htrim : Complete (fun x => x < n ∧ x ≠ n - (j - 2) - 2 ∧ x ≠ n - 2)
      (j - 2) (trimPref n b (j - 2))) {q : List ℕ}
    (hq : q.Nodup) (hA : ∀ a ∈ q, a < n) (hl : q.length = j - 1) (ha : n - 2 ∉ q) :
    (q ++ [n - 2]).Sublist (pref n b (j - 1)) := by
  obtain ⟨r, c, rfl⟩ := snoc_of_length (show q.length = (j - 2) + 1 by omega)
  obtain ⟨hr, hrA, hrl, hcr, hc⟩ := snoc_data hq hA (show (r ++ [c]).length = (j - 2) + 1 by omega)
  have hcA : c ≠ n - 2 := fun h => ha (by simp [h])
  have hrA' : ∀ a ∈ r, a ≠ n - 2 := fun a hm h => ha (by simp [← h, hm])
  have hj₁ : 1 ≤ j - 1 := by omega
  have hj₂ : 2 * (j - 1) + 2 ≤ n := by omega
  have hend : leftEnd n (j - 1) = [n - 2, n - j] := by
    simp only [leftEnd, if_neg (by omega : j - 1 ≠ 1), if_neg (by omega : ¬ j - 1 ≤ 3)]
    congr 2 <;> omega
  have heq : pref n b (j - 1) = trimPref n b (j - 1) ++ leftEnd n (j - 1) := by
    rw [pref_split (by omega : 0 < j - 1), beta_left hn hj₁ hj₂]
    simp [trimPref, ← List.append_assoc]
  rw [heq]
  apply List.Sublist.append _ (List.singleton_sublist.mpr (by simp [hend]))
  have hshort : (pref n b (j - 2)).Sublist (trimPref n b (j - 1)) := by
    unfold trimPref
    rw [show j - 1 - 1 = j - 2 by omega]
    simp
  by_cases hc₁ : c = n - (j - 1)
  · obtain ⟨u, hu⟩ := pref_end_ord (j := j - 1) (b := b) hn (by omega) (by omega)
    rw [show j - 1 - 1 = j - 2 by omega] at hu
    exact (complete_last hfull (hc₁ ▸ hu) hr hrA hrl hcr).trans hshort
  by_cases hc₂ : c = n - j
  · have he : n - (j - 2) - 2 = c := by omega
    refine (show (r ++ [c]).Sublist (pref n b (j - 2)) from ?_).trans hshort
    rw [← he]
    apply left_access hn (by omega) (by omega) htrim hr _ hrl
    exact fun x hx => ⟨hrA x hx, by simpa [he] using fun hh : x = c => hcr (hh ▸ hx), hrA' x hx⟩
  have hmem : c ∈ sep n b (j - 1) ++ leftHead n (j - 1) := by
    rw [List.mem_append]
    by_cases htop : c = n - 1
    · exact Or.inl (mem_sep.mpr (Or.inl htop))
    · exact Or.inr (in_leftHead hj₁ hn hj₂ (by omega) hc₁ (by omega) (by omega))
  unfold trimPref
  rw [show j - 1 - 1 = j - 2 by omega, List.append_assoc]
  exact complete_append_letter hfull hmem hr hrA hrl

set_option maxHeartbeats 0 in
private theorem complete_pref (n : ℕ) (b : Bool) (hn : 10 ≤ n) (j : ℕ) (hj : j < n) :
    Complete (fun x => x < n) j (pref n b j) ∧
    (0 < j → 2 * j + 2 ≤ n →
      Complete (fun x => x < n ∧ x ≠ n - j - 2 ∧ x ≠ n - 2) j (trimPref n b j)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj0 : j = 0
    · subst j
      exact ⟨complete_zero _ _, fun h => (by omega : False).elim⟩
    have hprev := (ih (j - 1) (by omega) (by omega)).1
    constructor
    · intro p hp hA hl
      obtain ⟨q, a, rfl⟩ := snoc_of_length (show p.length = (j - 1) + 1 by omega)
      obtain ⟨hq, hqA, hql, hqa, ha⟩ := snoc_data hp hA
        (show (q ++ [a]).length = (j - 1) + 1 by omega)
      by_cases hm : a ∈ block n b j
      · rw [pref_split (by omega), ← block]
        exact complete_append_letter hprev hm hq hqA hql
      rw [mem_block hn (by omega) hj ha] at hm
      have hcases : (a < n - 2 ∧ 3 ≤ j ∧ j + 3 ≤ n ∧ a = n - j) ∨
          (a = n - 2 ∧ (j = 2 ∨ j + 2 = n ∨ j = n / 2)) := by
        by_contra hh
        exact hm ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr h)⟩
      apply List.Sublist.trans _ (pref_sub (by omega : j - 1 ≤ j))
      rcases hcases with ⟨_, h₁, h₂, rfl⟩ | ⟨rfl, h⟩
      · obtain ⟨u, hu⟩ := pref_end_ord (b := b) hn h₁ h₂
        exact complete_last hprev hu hq hqA hql hqa
      · by_cases hh : j = 2 ∨ j + 2 = n
        · obtain ⟨u, hu⟩ := pref_end_mark (b := b) hn hh
          exact complete_last hprev hu hq hqA hql hqa
        · have hc : j = n / 2 := by omega
          obtain ⟨h₁, h₂⟩ := ih (j - 2) (by omega) (by omega)
          exact central_mark hn hc h₁ (h₂ (by omega) (by omega)) hq hqA hql hqa
    · intro hpos hhalf p hp hA hl
      obtain ⟨q, a, rfl⟩ := snoc_of_length (show p.length = (j - 1) + 1 by omega)
      obtain ⟨hq, hqA, hql, hqa, ha⟩ := snoc_data hp hA
        (show (q ++ [a]).length = (j - 1) + 1 by omega)
      have hq' : ∀ x ∈ q, x < n := fun x hm => (hqA x hm).1
      unfold trimPref
      rw [List.append_assoc]
      by_cases hm : a ∈ sep n b j ++ leftHead n j
      · exact complete_append_letter hprev hm hq hq' hql
      have hat : a < n - 2 := by
        rcases ha with ⟨ha, h₁, h₂⟩
        by_contra! H
        have he : a = n - 1 := by omega
        exact hm (List.mem_append_left _ (mem_sep.mpr (Or.inl he)))
      have hj1 : j ≠ 1 := by
        intro he
        have hmem : a ∈ leftHead n j := by
          rw [he, leftHead, if_pos rfl, List.mem_range]
          have ha' := ha.2.1
          omega
        exact hm (List.mem_append_right _ hmem)
      have hcases : a = n - j ∨ a = n - j - 1 := by
        by_contra! hc
        exact hm (List.mem_append_right _
          (in_leftHead (by omega) hn hhalf hat hc.1 hc.2 (fun _ he => ha.2.1 he)))
      apply List.Sublist.trans _ (List.sublist_append_left _ _)
      rcases hcases with he | he
      · subst a
        obtain ⟨u, hu⟩ := pref_end_ord (j := j) (b := b) hn (by omega) (by omega)
        exact complete_last hprev hu hq hq' hql hqa
      · have he' : n - (j - 1) - 2 = a := by omega
        rw [← he']
        have ht := (ih (j - 1) (by omega) (by omega)).2 (by omega) (by omega)
        apply left_access hn (by omega) (by omega) ht hq _ hql
        exact fun x hx => ⟨hq' x hx, by simpa [he'] using fun hh : x = a => hqa (hh ▸ hx), (hqA x hx).2.2⟩

private def mirror (n a : ℕ) : ℕ :=
  if a ≤ 2 then 2 - a else if a < n - 2 then n - a else a

private theorem mirror_lt {n a : ℕ} (hn : 10 ≤ n) :
    mirror n a < n ↔ a < n := by
  unfold mirror
  split_ifs <;> omega

private theorem mirror_twice (n a : ℕ) (hn : 10 ≤ n) :
    mirror n (mirror n a) = a := by
  unfold mirror
  split_ifs <;> omega

private def reflect (n : ℕ) (w : List ℕ) : List ℕ := w.reverse.map (mirror n)

private theorem reflect_append (n : ℕ) (w v : List ℕ) :
    reflect n (w ++ v) = reflect n v ++ reflect n w := by
  simp [reflect]

private theorem reflect_twice (n : ℕ) (hn : 10 ≤ n) (w : List ℕ) :
    reflect n (reflect n w) = w := by
  simp only [reflect, ← List.map_reverse, List.reverse_reverse, List.map_map]
  exact List.map_congr_left (fun a _ => mirror_twice n a hn) |>.trans (List.map_id w)

private theorem reflect_sublist {n : ℕ} {w v : List ℕ} (h : w.Sublist v) :
    (reflect n w).Sublist (reflect n v) := h.reverse.map _

private theorem reflect_range {n l k : ℕ} (hl : 3 ≤ l) (hk : l + k ≤ n - 2) :
    reflect n (List.range' l k) = List.range' (n + 1 - l - k) k := by
  apply List.ext_getElem
  · simp [reflect]
  · intro i hi _
    have h : i < k := by simpa [reflect] using hi
    simp only [reflect, List.getElem_map, List.getElem_reverse, List.length_range', List.getElem_range',
      Nat.one_mul, mirror]
    rw [if_neg (by omega : ¬ l + (k - 1 - i) ≤ 2),
        if_pos (by omega : l + (k - 1 - i) < n - 2)]
    omega

private theorem range_split_three {d : ℕ} (hd : 3 ≤ d) :
    List.range d = [0, 1, 2] ++ List.range' 3 (d - 3) := by
  rw [List.range_eq_range', show ([0, 1, 2] : List ℕ) = List.range' 0 3 by decide,
    List.range'_append]
  congr 1
  omega

private theorem reflect_three (n : ℕ) : reflect n [0, 1, 2] = [0, 1, 2] := by
  rfl

private theorem reflect_ordinary {n d : ℕ} (hd : 3 ≤ d) (hd' : d + 3 ≤ n) :
    reflect n (ordinary n d) = ordinary n (n - d) := by
  unfold ordinary
  rw [range_split_three hd, range_split_three (by omega : 3 ≤ n - d)]
  simp only [reflect_append, reflect_three]
  rw [reflect_range (by omega : 3 ≤ 3) (by omega),
      reflect_range (by omega : 3 ≤ d + 1) (by omega)]
  have h₁ : n + 1 - 3 - (d - 3) = n - d + 1 := by omega
  rw [h₁, show n - 3 - (n - d) = d - 3 by omega,
    show n + 1 - (d + 1) - (n - 3 - d) = 3 by omega,
    show n - 3 - d = n - d - 3 by omega]
  simp [List.append_assoc]

private theorem reflect_full_range {n : ℕ} (hn : 10 ≤ n) :
    reflect n (List.range (n - 2)) = 3 :: ordinary n 3 := by
  rw [range_split_three (by omega : 3 ≤ n - 2), reflect_append, reflect_three,
     reflect_range (by omega : 3 ≤ 3) (by omega)]
  rw [show n + 1 - 3 - (n - 2 - 3) = 3 by omega,
    show n - 2 - 3 = (n - 3 - 3) + 1 by omega, List.range'_succ]
  rfl

private theorem reflect_mark {n : ℕ} (hn : 10 ≤ n) :
    reflect n [n - 2] = [n - 2] := by
  simp [reflect, mirror, show ¬ n - 2 ≤ 2 by omega]

private theorem reflect_middle {n j : ℕ} (hn : 10 ≤ n) (hj : 4 ≤ j)
    (hj' : j + 4 ≤ n) : reflect n (leftMiddle n j) = rightMiddle n (n - j) := by
  let d := n - j
  have hd : 4 ≤ d := by dsimp [d]; omega
  have hd' : d + 4 ≤ n := by dsimp [d]; omega
  let pre := List.range' (d + 1) (n - 3 - d) ++ List.range (d - 1)
  let post := List.range' (j + 2) (n - 4 - j) ++ List.range j
  have he₁ : ordinary n d = pre ++ [d - 1] := by
    unfold ordinary pre
    conv_lhs => rw [show List.range d = List.range (d - 1) ++ [d - 1] by
      conv_lhs => rw [show d = d - 1 + 1 by omega, List.range_succ]]
    simp [List.append_assoc]
  have he₂ : ordinary n j = (j + 1) :: post := by
    unfold ordinary post
    rw [show n - 3 - j = (n - 4 - j) + 1 by omega, List.range'_succ]
    rfl
  have hdm : mirror n (d - 1) = j + 1 := by
    unfold mirror d
    split_ifs <;> omega
  have h := reflect_ordinary (n := n) (d := d) (by omega) (by omega)
  rw [he₁, show n - d = j by dsimp [d]; omega, he₂, reflect_append] at h
  have hs : reflect n [d - 1] = [j + 1] := by simp [reflect, hdm]
  rw [hs] at h
  simp only [List.singleton_append, List.cons.injEq, true_and] at h
  change reflect n (pre ++ [n - 2, d - 1]) = rightMiddle n (n - j)
  have hinner : reflect n [n - 2, d - 1] = [j + 1, n - 2] := by
    change [mirror n (d - 1), mirror n (n - 2)] = _
    rw [hdm]
    simp [mirror, show ¬ n - 2 ≤ 2 by omega]
  rw [reflect_append, hinner, h]
  simp only [rightMiddle, show n - (n - j) = j by omega, post, List.append_assoc]

private theorem reflect_beta_left {n j : ℕ} (hn : 10 ≤ n) (hj : 1 ≤ j)
    (hh : j ≤ n - j) : reflect n (beta n j) = beta n (n - j) := by
  have hs : ordinary n (n - 3) = List.range (n - 3) := by
    simp [ordinary]
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | rfl | hj₄
  · simp only [beta, if_true, if_neg (by omega : n - 1 ≠ 1),
      if_neg (by omega : n - 1 ≠ 2), if_neg (by omega : n - 1 ≠ 3),
      if_neg (by omega : n - 1 + 3 ≠ n), if_neg (by omega : n - 1 + 2 ≠ n),
      if_pos (by omega : n - 1 + 1 = n)]
    rw [reflect_append, reflect_mark hn, reflect_full_range hn]
    rfl
  · simp only [beta, if_neg (by decide : (2 : ℕ) ≠ 1), if_true,
      if_neg (by omega : n - 2 ≠ 1), if_neg (by omega : n - 2 ≠ 2),
      if_neg (by omega : n - 2 ≠ 3), if_neg (by omega : n - 2 + 3 ≠ n),
      if_pos (by omega : n - 2 + 2 = n)]
    exact reflect_full_range hn
  · simp only [beta, if_neg (by decide : (3 : ℕ) ≠ 1), if_neg (by decide : (3 : ℕ) ≠ 2),
      if_true, if_neg (by omega : n - 3 ≠ 1), if_neg (by omega : n - 3 ≠ 2),
      if_neg (by omega : n - 3 ≠ 3), if_pos (by omega : n - 3 + 3 = n)]
    change reflect n ([n - 2] ++ List.range (n - 3)) = _
    rw [reflect_append, reflect_mark hn, ← hs, reflect_ordinary (by omega) (by omega),
      show n - (n - 3) = 3 by omega]
  · unfold beta
    have ht : 4 ≤ n - j := by omega
    simp only [if_neg (by omega : j ≠ 1), if_neg (by omega : j ≠ 2),
      if_neg (by omega : j ≠ 3), if_neg (by omega : j + 3 ≠ n),
      if_neg (by omega : j + 2 ≠ n), if_neg (by omega : j + 1 ≠ n),
      if_neg (by omega : n - j ≠ 1), if_neg (by omega : n - j ≠ 2),
      if_neg (by omega : n - j ≠ 3), if_neg (by omega : n - j + 3 ≠ n),
      if_neg (by omega : n - j + 2 ≠ n), if_neg (by omega : n - j + 1 ≠ n),
      if_neg (by omega : ¬ n + 2 ≤ 2 * j), if_neg (by omega : ¬ 2 * (n - j) + 2 ≤ n)]
    by_cases hj' : 2 * j + 2 ≤ n
    · simpa only [if_pos hj', if_pos (by omega : n + 2 ≤ 2 * (n - j))] using
        reflect_middle hn hj₄ (by omega)
    · simp only [if_neg hj', if_neg (by omega : ¬ n + 2 ≤ 2 * (n - j))]
      exact reflect_ordinary (by omega) (by omega)

private theorem reflect_beta {n j : ℕ} (hn : 10 ≤ n) (hj : 1 ≤ j) (hj' : j < n) :
    reflect n (beta n j) = beta n (n - j) := by
  by_cases hh : j ≤ n - j
  · exact reflect_beta_left hn hj hh
  · have h := reflect_beta_left (n := n) (j := n - j) hn (by omega) (by omega)
    rw [show n - (n - j) = j by omega] at h
    rw [← h, reflect_twice n hn]

private theorem reflect_sep {n j : ℕ} (b : Bool) (hn : 10 ≤ n) (hj : 1 ≤ j) (hj' : j ≤ n) :
    reflect n (sep n b j) = sep n (!b) (n + 1 - j) := by
  have he : (n % 2 = 1 ∧ 2 * (n + 1 - j) = n + 1) ↔ (n % 2 = 1 ∧ 2 * j = n + 1) := by omega
  have hx : mirror n (n - 1) = n - 1 := by
    simp [mirror, show ¬ n - 1 ≤ 2 by omega, show ¬ n - 1 < n - 2 by omega]
  have ha : mirror n (n - 2) = n - 2 := by
    simp [mirror, show ¬ n - 2 ≤ 2 by omega]
  unfold sep
  by_cases hh : n % 2 = 1 ∧ 2 * j = n + 1 <;> cases b <;>
    simp [he, hh, reflect, hx, ha] <;> omega

private def following (n : ℕ) (b : Bool) (j k : ℕ) : List ℕ :=
  (List.range' j k).flatMap (fun i => beta n i ++ sep n b (i + 1))

private theorem following_succ (n : ℕ) (b : Bool) (j k : ℕ) :
    following n b j (k + 1) = beta n j ++ sep n b (j + 1) ++ following n b (j + 1) k := by
  simp [following, List.range'_succ, List.append_assoc]

private theorem following_append (n : ℕ) (b : Bool) (j k : ℕ) :
    following n b j (k + 1) = following n b j k ++ (beta n (j + k) ++ sep n b (j + k + 1)) := by
  simp [following, List.range'_concat]

private theorem following_reflect {n j k : ℕ} {b : Bool} (hn : 10 ≤ n)
    (hj : 1 ≤ j) (hjk : j + k = n) :
    reflect n (pref n (!b) k) = following n b j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [pref_succ, reflect_append, block, reflect_append,
      reflect_beta hn (by omega) (by omega), reflect_sep (!b) hn (by omega) (by omega)]
    rw [show n - (k + 1) = j by omega, show n + 1 - (k + 1) = j + 1 by omega,
      Bool.not_not, ih (by omega : 1 ≤ j + 1) (by omega), following_succ]

private theorem word_split_aux (n : ℕ) (b : Bool) (j k : ℕ) :
    pref n b (j + k) ++ sep n b (j + k + 1) =
      pref n b j ++ sep n b (j + 1) ++ following n b (j + 1) k := by
  induction k with
  | zero => simp [following]
  | succ k ih =>
    rw [← Nat.add_assoc, pref_succ, following_append, ← List.append_assoc, ← ih]
    simp [block, List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm k 1]

/-- The two distinguished letters split the cyclic blocks into reflected halves. -/
private def longWord (n : ℕ) : List ℕ := pref n false (n - 1) ++ sep n false n

private theorem word_split {n j : ℕ} (hn : 10 ≤ n) (h₁ : 1 ≤ j) (h₂ : j ≤ n) :
    longWord n = pref n false (j - 1) ++ sep n false j ++ reflect n (pref n true (n - j)) := by
  have hh := word_split_aux n false (j - 1) (n - j)
  rw [show j - 1 + (n - j) = n - 1 by omega, show n - 1 + 1 = n by omega,
    show j - 1 + 1 = j by omega] at hh
  rw [← following_reflect (b := false) hn h₁ (by omega : j + (n - j) = n)] at hh
  exact hh

private theorem complete_reflect {n k : ℕ} {w : List ℕ} (hn : 10 ≤ n)
    (hw : Complete (fun x => x < n) k w) : Complete (fun x => x < n) k (reflect n w) := by
  intro p hp hA hl
  have hi : Function.Injective (mirror n) := Function.LeftInverse.injective (fun a => mirror_twice n a hn)
  have hd : (reflect n p).Nodup := List.Nodup.map hi (by simpa using hp)
  have hAl : ∀ a ∈ reflect n p, a < n := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact (mirror_lt hn).mpr (hA x (by simpa using hx))
  have hz : (reflect n p).length = k := by simpa [reflect] using hl
  simpa only [reflect_twice _ hn] using reflect_sublist (n := n) (hw _ hd hAl hz)

private theorem complete_longWord {n : ℕ} (hn : 10 ≤ n) :
    Complete (fun x => x < n) n (longWord n) := by
  intro p hp hA hl
  have hx : n - 1 ∈ p := by
    by_contra! h
    have hs : p.toFinset ⊆ (List.range (n - 1)).toFinset := by
      intro a ha
      have hm := List.mem_toFinset.mp ha
      have hb := hA a hm
      have hc : a ≠ n - 1 := fun e => h (e ▸ hm)
      simpa only [List.mem_toFinset, List.mem_range] using (show a < n - 1 by omega)
    have hcard := Finset.card_le_card hs
    have hcard' : n ≤ n - 1 := by
      simpa only [List.toFinset_card_of_nodup hp, hl,
        List.toFinset_card_of_nodup List.nodup_range, List.length_range] using hcard
    omega
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hx
  let j := u.length + 1
  have h₁ : 1 ≤ j := by dsimp [j]; omega
  have h₂ : j ≤ n := by simp [j] at *; omega
  rw [word_split hn h₁ h₂]
  have hu : u.Sublist (pref n false (j - 1)) :=
    (complete_pref n false hn _ (by omega)).1 u (List.nodup_append.mp hp).1
      (fun x hx => hA x (List.mem_append_left _ hx)) (by simp [j])
  have hv : v.Sublist (reflect n (pref n true (n - j))) :=
    complete_reflect hn (complete_pref n true hn _ (by omega)).1 v
      ((List.nodup_append.mp hp).2.1.of_cons) (fun x hx => hA x (by simp [hx]))
      (by simp [j] at hl ⊢; omega)
  have hm : n - 1 ∈ sep n false j := mem_sep.mpr (Or.inl rfl)
  simpa only [List.append_assoc, List.singleton_append] using
    (hu.append (List.singleton_sublist.mpr hm)).append hv

private theorem letter_longWord {n x : ℕ} (hn : 10 ≤ n) (hx : x ∈ longWord n) : x < n := by
  simp only [longWord, List.mem_append, pref, List.mem_flatMap, List.mem_range'_1] at hx
  rcases hx with ⟨j, hj, h⟩ | h
  · simp only [block, List.mem_append, mem_sep, mem_beta hn hj.1 (by omega)] at h
    omega
  · rw [mem_sep] at h
    omega

private theorem length_block {n j : ℕ} {b : Bool} (hn : 10 ≤ n)
    (hj : 1 ≤ j) (hj' : j < n) :
    (block n b j).length + (if j = n / 2 then 1 else 0) =
      n - 1 + (if j = 1 then 1 else 0) + (if j = n - 1 then 1 else 0) := by
  have hs : (sep n b j).length = if n % 2 = 1 ∧ 2 * j = n + 1 then 2 else 1 := by
    unfold sep
    cases b <;> split <;> rfl
  simp only [block, List.length_append, hs, beta]
  split_ifs <;>
    simp only [leftMiddle, rightMiddle, ordinary, List.length_append, List.length_cons,
      List.length_nil, List.length_range, List.length_range'] <;> omega

private theorem length_pref {n k : ℕ} {b : Bool} (hn : 10 ≤ n) (hk : k < n) :
    (pref n b k).length + (if n / 2 ≤ k then 1 else 0) =
      k * (n - 1) + (if 1 ≤ k then 1 else 0) + (if n - 1 ≤ k then 1 else 0) := by
  induction k with
  | zero => simp [pref, show ¬ n / 2 ≤ 0 by omega, show ¬ n - 1 ≤ 0 by omega]
  | succ k ih =>
    rw [pref_succ, List.length_append, Nat.succ_mul]
    specialize ih (by omega)
    have h := length_block (n := n) (j := k + 1) (b := b) hn (by omega) hk
    split_ifs at ih h ⊢ <;> omega

private theorem length_longWord {n : ℕ} (hn : 10 ≤ n) :
    (longWord n).length < n ^ 2 + 4 - 2 * n := by
  have h := length_pref (n := n) (k := n - 1) (b := false) hn (by omega)
  have ha : (sep n false n).length = 1 := by
    simp [sep, show ¬ (n % 2 = 1 ∧ 2 * n = n + 1) by omega]
  simp only [if_pos (by omega : n / 2 ≤ n - 1), if_pos (by omega : 1 ≤ n - 1),
    if_pos (Nat.le_refl _)] at h
  have hm : n - 1 + 1 = n := by omega
  have hr : n ^ 2 + 4 = (n - 1) * (n - 1) + 2 * n + 3 := by
    conv_lhs => rw [← hm]
    conv_rhs => arg 1; arg 2; rw [← hm]
    ring
  rw [longWord, List.length_append, ha, hr]
  omega

private theorem largeWitness (n : ℕ) (hn : 10 ≤ n) :
    ∃ s : List ℕ, Good n s ∧ s.length < n ^ 2 + 4 - 2 * n := by
  refine ⟨(longWord n).map Nat.succ, ⟨?_, ?_⟩, by simpa using length_longWord hn⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have h := letter_longWord hn ha
    omega
  · intro p hp
    let q := p.map (fun x => x - 1)
    have hq : q.map Nat.succ = p := by
      rw [List.map_map]
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id p)
      intro x hx
      have hxl := (List.mem_range'_1.mp (hp.mem_iff.mp hx)).1
      simp [Function.comp_def]
      omega
    have hqd : q.Nodup := by
      rw [← hq] at hp
      exact List.Nodup.of_map _ (hp.nodup_iff.mpr (List.nodup_range' 1))
    have hqa : ∀ a ∈ q, a < n := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      have hxl := List.mem_range'_1.mp (hp.mem_iff.mp hx)
      omega
    have hlen : q.length = n := by simpa [q] using hp.length_eq
    rw [← hq]
    exact (complete_longWord hn q hqd hqa hlen).map _


private theorem covers_of_good {n : ℕ} {w : List ℕ} (hw : Good n w) :
    Covers (List.range' 1 n).toFinset w := by
  intro p hp ha hl
  have hbase : (List.range' 1 n).Nodup := List.nodup_range' 1
  have hcard : (List.range' 1 n).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup hbase, List.length_range']
  have hl' : p.length = (List.range' 1 n).length := by simpa [hcard] using hl
  have hp' : p.toFinset ⊆ (List.range' 1 n).toFinset := fun a ha' =>
    ha a (List.mem_toFinset.mp ha')
  have heq : p.toFinset = (List.range' 1 n).toFinset := by
    apply Finset.eq_of_subset_of_card_le hp'
    rw [List.toFinset_card_of_nodup hp, hl', List.toFinset_card_of_nodup hbase]
  have hperm : p.Perm (List.range' 1 n) := (List.perm_ext_iff_of_nodup hp hbase).mpr (by
    intro x
    rw [← List.mem_toFinset, heq, List.mem_toFinset])
  exact hw.2 p hperm

/-- At a cut, a missing permutation of one part forces all permutations of the other. -/
private theorem covers_append_cut {A : Finset ℕ} {p q : List ℕ}
    (h : Covers A (p ++ q)) : Cut A p q := by
  intro B hB
  by_contra! hn
  unfold Covers Complete at hn
  push Not at hn
  obtain ⟨⟨u, hu, huA, huL, hnu⟩, ⟨v, hv, hvA, hvL, hnv⟩⟩ := hn
  have hN : (u ++ v).Nodup := List.nodup_append.mpr
    ⟨hu, hv, fun a ha b hb e => (Finset.mem_sdiff.mp (hvA b hb)).2 (e ▸ huA a ha)⟩
  have hh := h (u ++ v) hN (fun a ha => (List.mem_append.mp ha).elim
    (fun ha => hB (huA a ha)) (fun ha => Finset.sdiff_subset (hvA a ha)))
    (by simpa [huL, hvL, Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hB)
  obtain ⟨l, r, he, hl, hr⟩ := List.sublist_append_iff.mp hh
  rcases List.append_eq_append_iff.mp he with ⟨a, rfl, _⟩ | ⟨a, _, rfl⟩
  · exact hnu ((List.sublist_append_left _ _).trans hl)
  · exact hnv ((List.sublist_append_right _ _).trans hr)

private def sevenAlphabet : Finset ℕ := Finset.range 7

private def countsAfter (cs : List ℕ) (a : ℕ) : List ℕ :=
  cs.set a (cs[a]! - 1)

private def available (cs : List ℕ) : List ℕ :=
  (List.range 7).filter (fun a => cs[a]! != 0)

private def relativeCount (cs u : List ℕ) (n : ℕ) : ℕ :=
  n - (u.map fun a => cs[a]!).sum

private def decodeOrder : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => if v == 0 then [] else (v % 8 - 1) :: decodeOrder k (v / 8)

private def lastPossible (cs u : List ℕ) (n : ℕ) : Bool :=
  (List.range 7).any fun a => !(u.contains a) &&
    (minimumBound (6 - u.length) + (6 - u.length) ≤ relativeCount cs (a :: u) n)

/-- A missing order bounds its complementary projection and can force the next letter. -/
private def checkSeven : ℕ → List ℕ → List ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _ => none
  | _, _, _, _, _, [] => none
  | k + 1, p, cs, n, cand, c :: t =>
    if c == 0 then
      if n ≤ 7 then none else
        cand.foldlM (fun t a =>
          let rest := countsAfter cs a
          checkSeven k (p ++ [a]) rest (n - 1) (available rest) t) t
    else
      let u := decodeOrder 7 (c / 3)
      if u.Nodup ∧ (∀ a ∈ u, a < 7) ∧ u.length < 7 ∧ u.isSublist p = false then
        let bound := minimumBound (7 - u.length)
        if c % 3 == 0 then
          if relativeCount cs u n < bound then some t else none
        else if c % 3 == 1 then
          if relativeCount cs u n = bound then
            checkSeven k p cs n (cand.filter (· ∈ u)) t
          else none
        else
          if lastPossible cs u n then none else some t
      else none

private def checkRoot (cs cert : List ℕ) : Bool :=
  let rest := cs.map (· - 1)
  (checkSeven 40 (List.range 7) rest 31 (available rest) cert).isSome

private def countVectors : ℕ → ℕ → List (List ℕ)
  | 0, t => if t == 0 then [[]] else []
  | n + 1, t => (List.range (n + 1)).flatMap fun i =>
    let a := i + 4
    if a ≤ t then (countVectors n (t - a)).map (a :: ·) else []
private theorem alphabet_card : sevenAlphabet.card = 7 := by simp [sevenAlphabet]

private theorem relativeCount_eq {cs u q : List ℕ} (hu : u.Nodup) (huA : ∀ a ∈ u, a < 7)
    (hqA : ∀ a ∈ q, a < 7) (hcs : ∀ a < 7, cs[a]! = q.count a) :
    relativeCount cs u q.length = (restrictWord (sevenAlphabet \ u.toFinset) q).length := by
  have hsub : u.toFinset ⊆ sevenAlphabet := fun a ha => by
    simpa [sevenAlphabet] using huA a (List.mem_toFinset.mp ha)
  have hs := Finset.sum_sdiff (f := fun a => q.count a) hsub
  simp only [← length_restrict_eq_sum] at hs
  rw [show restrictWord sevenAlphabet q = q by
    apply List.filter_eq_self.mpr
    simpa [sevenAlphabet] using hqA] at hs
  have he : (u.map fun a => cs[a]!).sum = ∑ a ∈ u.toFinset, q.count a := by
    rw [List.map_congr_left (fun a ha => hcs a (huA a ha)), List.sum_toFinset _ hu]
  unfold relativeCount
  rw [he, ← length_restrict_eq_sum]
  omega

private theorem missing_complement {p q u : List ℕ}
    (h : Covers sevenAlphabet (p ++ q)) (hu : u.Nodup) (huA : ∀ a ∈ u, a < 7)
    (hm : ¬ u.Sublist p) : Covers (sevenAlphabet \ u.toFinset) q := by
  have hs : u.toFinset ⊆ sevenAlphabet := fun a ha => by
    simpa [sevenAlphabet] using huA a (List.mem_toFinset.mp ha)
  exact ((covers_append_cut h) _ hs).resolve_left fun hh =>
    hm (hh u hu (fun _ ha => List.mem_toFinset.mpr ha) (List.toFinset_card_of_nodup hu).symm)

private theorem missing_count {p q u cs : List ℕ} (h : Covers sevenAlphabet (p ++ q))
    (hq : ∀ a ∈ q, a < 7) (hcs : ∀ a < 7, cs[a]! = q.count a) (hu : u.Nodup)
    (huA : ∀ a ∈ u, a < 7) (hm : ¬ u.Sublist p) :
    minimumBound (7 - u.length) ≤ relativeCount cs u q.length := by
  have hne : u ≠ [] := fun he => hm (he ▸ List.nil_sublist p)
  have hcard : (sevenAlphabet \ u.toFinset).card = 7 - u.length := by
    rw [Finset.card_sdiff_of_subset (fun a ha => by
      simpa [sevenAlphabet] using huA a (List.mem_toFinset.mp ha)),
      alphabet_card, List.toFinset_card_of_nodup hu]
  rw [relativeCount_eq hu huA hq hcs, ← hcard]
  apply minimum_through_six (by have : u.length ≠ 0 := fun e => hne (List.length_eq_zero_iff.mp e); omega)
  exact restrict_complete (missing_complement h hu huA hm)

private theorem head_in_missing {p q u cs : List ℕ} {a : ℕ}
    (h : Covers sevenAlphabet (p ++ a :: q)) (hq : ∀ b ∈ a :: q, b < 7)
    (hcs : ∀ b < 7, cs[b]! = (a :: q).count b) (hu : u.Nodup)
    (huA : ∀ b ∈ u, b < 7) (hm : ¬ u.Sublist p)
    (he : relativeCount cs u (a :: q).length = minimumBound (7 - u.length)) : a ∈ u := by
  by_contra ha
  have hmiss : ¬ u.Sublist (p ++ [a]) := fun hh =>
    hm (hh.of_sublist_append_left (fun b hb hb' => by
      have e : b = a := List.mem_singleton.mp hb'
      exact ha (e ▸ hb)))
  have hle := missing_count (cs := (List.range 7).map (q.count ·))
    (show Covers sevenAlphabet ((p ++ [a]) ++ q) by simpa [List.append_assoc] using h)
    (fun b hb => hq b (by simp [hb])) (fun b hb => by simp [getElem!_pos, hb]) hu huA hmiss
  rw [relativeCount_eq hu huA (fun b hb => hq b (by simp [hb]))
    (fun b hb => by simp [getElem!_pos, hb])] at hle
  rw [relativeCount_eq hu huA hq hcs] at he
  have ha' : a ∈ sevenAlphabet \ u.toFinset := by
    simpa [sevenAlphabet, ha] using hq a (by simp)
  change (List.filter (fun x => decide (x ∈ sevenAlphabet \ u.toFinset)) (a :: q)).length = _ at he
  rw [List.filter_cons, if_pos (decide_eq_true ha')] at he
  simp only [List.length_cons] at he
  change minimumBound (7 - u.length) ≤
    (List.filter (fun x => decide (x ∈ sevenAlphabet \ u.toFinset)) q).length at hle
  omega

private theorem suffix_arch_bound {B : Finset ℕ} {r s : List ℕ} (hBn : B.Nonempty)
    (hBc : B.card ≤ 7) (h : Covers B (r ++ s)) (hsN : s.Nodup) (hs : ∀ x ∈ B, x ∈ s) :
    ∃ a ∈ B, minimumBound (B.card - 1) + (B.card - 1) ≤
      (restrictWord (B.erase a) (r ++ s)).length := by
  have hseq : (restrictWord B s).toFinset = B := by
    ext a
    simp only [List.mem_toFinset, restrictWord, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun ha => ⟨hs a ha, ha⟩⟩
  have hnd : (restrictWord B s).Nodup := hsN.filter _
  cases hs' : restrictWord B s with
  | nil =>
    obtain ⟨a, ha⟩ := hBn
    rw [← hseq, hs'] at ha
    simp at ha
  | cons a t =>
    have ha : a ∈ B := by rw [← hseq, hs']; simp
    have hna : a ∉ t := (List.nodup_cons.mp (hs' ▸ hnd)).1
    have hCt : Covers B (restrictWord B r ++ a :: t) := by
      have hh := restrict_complete h
      unfold restrictWord at hh hs' ⊢
      rw [List.filter_append, hs'] at hh
      exact hh
    have hmin := minimum_through_six
      (by have := Finset.card_erase_add_one ha; omega : (B.erase a).card ≤ 6)
      (restrict_complete (covers_before hCt ha hna))
    have hcard := Finset.card_erase_add_one ha
    have hlength : t.length = (B.erase a).card := by
      have hh := List.toFinset_card_of_nodup hnd
      rw [hseq, hs', List.length_cons] at hh
      omega
    have hrest : restrictWord (B.erase a) s = t := by
      have he : restrictWord (B.erase a) (restrictWord B s) = restrictWord (B.erase a) s := by
        unfold restrictWord
        rw [List.filter_filter]
        congr 1
        funext x
        by_cases hx : x ∈ B.erase a
        · simp [hx, Finset.erase_subset _ _ hx]
        · simp [hx]
      rw [← he, hs']
      unfold restrictWord
      rw [List.filter_cons]
      simp only [Finset.notMem_erase, decide_false, Bool.false_eq_true, if_false]
      apply List.filter_eq_self.mpr
      intro b hb
      apply decide_eq_true
      exact Finset.mem_erase.mpr ⟨fun e => hna (e ▸ hb), by
        rw [← hseq, hs']
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ hb)⟩
    have hp : (restrictWord (B.erase a) (restrictWord B r)).length ≤
        (restrictWord (B.erase a) r).length := by
      exact ((List.filter_sublist (p := fun x => decide (x ∈ B)) (l := r)).filter
        (fun x => decide (x ∈ B.erase a))).length_le
    have happ : restrictWord (B.erase a) (r ++ s) =
        restrictWord (B.erase a) r ++ t := by
      change List.filter _ (r ++ s) = _
      rw [List.filter_append]
      exact congrArg _ hrest
    refine ⟨a, ha, ?_⟩
    rw [show B.card - 1 = (B.erase a).card by omega, happ, List.length_append, hlength]
    omega

private theorem lastPossible_true {p q u cs r s : List ℕ}
    (h : Covers sevenAlphabet (p ++ q)) (hq : ∀ a ∈ q, a < 7)
    (hcs : ∀ a < 7, cs[a]! = q.count a) (hu : u.Nodup) (huA : ∀ a ∈ u, a < 7)
    (hm : ¬ u.Sublist p) (hqrs : q = r ++ s) (hsN : s.Nodup)
    (hsA : s.toFinset = sevenAlphabet) (hlen : u.length < 7) :
    lastPossible cs u q.length = true := by
  let B := sevenAlphabet \ u.toFinset
  have hsub : u.toFinset ⊆ sevenAlphabet := fun a ha => by
    simpa [sevenAlphabet] using huA a (List.mem_toFinset.mp ha)
  have hc : B.card = 7 - u.length := by
    rw [Finset.card_sdiff_of_subset hsub, alphabet_card, List.toFinset_card_of_nodup hu]
  have hC : Covers B (r ++ s) := hqrs ▸ missing_complement h hu huA hm
  obtain ⟨a, ha, hb⟩ := suffix_arch_bound (Finset.card_pos.mp (by omega)) (by omega) hC hsN
    (fun a ha => List.mem_toFinset.mp (hsA ▸ Finset.sdiff_subset ha))
  have haL : a < 7 := by simpa [sevenAlphabet] using (Finset.mem_sdiff.mp ha).1
  have han : a ∉ u := by simpa using (Finset.mem_sdiff.mp ha).2
  have hB : B.erase a = sevenAlphabet \ (a :: u).toFinset := by
    ext b
    simp only [B, Finset.mem_erase, Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert]
    tauto
  have he := relativeCount_eq (List.nodup_cons.mpr ⟨han, hu⟩)
    (fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ haL) (huA b)) hq hcs
  rw [← hB] at he
  unfold lastPossible
  apply List.any_eq_true.mpr
  refine ⟨a, List.mem_range.mpr haL, ?_⟩
  simp [han, he]
  rw [hqrs, ← show B.card - 1 = 6 - u.length by omega]
  exact hb

private theorem cons_countsAfter {q cs : List ℕ} {a : ℕ} (hcsL : cs.length = 7)
    (ha : a < 7) (hcs : ∀ b < 7, cs[b]! = (a :: q).count b) :
    ∀ b < 7, (countsAfter cs a)[b]! = q.count b := by
  intro b hb
  unfold countsAfter
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set']
  by_cases he : a = b
  · subst b
    have h := hcs a ha
    rw [getElem!_pos cs a (by omega), List.count_cons_self] at h
    have h' : cs[a]'(by omega) - 1 = q.count a := by omega
    simpa [ha, hcsL] using h'
  · rw [if_neg he, ← List.getElem!_eq_getElem?_getD, hcs b hb]
    <;> exact List.count_cons_of_ne he

private theorem head_available {cs q : List ℕ} {a : ℕ} (ha : a < 7)
    (hcs : ∀ b < 7, cs[b]! = (a :: q).count b) : a ∈ available cs := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr ha, ?_⟩
  rw [hcs a ha]
  simp

private theorem option_fold_success {α β : Type} {f : β → α → Option β}
    {s : List α} {b c : β} {x : α} (hx : x ∈ s) (h : s.foldlM f b = some c) :
    ∃ i j, f i x = some j := by
  induction s generalizing b with
  | nil => simp at hx
  | cons a s ih =>
    simp only [List.foldlM_cons] at h
    cases he : f b a with
    | none => simp [he] at h
    | some j =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, j, he⟩
      · exact ih hx (by simpa [he] using h)

set_option maxHeartbeats 0 in
private theorem checkSeven_sound (fuel : ℕ) {p q cs cand cert r s : List ℕ}
    (h : Covers sevenAlphabet (p ++ q)) (hq : ∀ a ∈ q, a < 7)
    (hcsL : cs.length = 7) (hcs : ∀ a < 7, cs[a]! = q.count a)
    (hqrs : q = r ++ s) (hsN : s.Nodup) (hsA : s.toFinset = sevenAlphabet)
    (hcand : ∀ a v, q = a :: v → a ∈ cand) :
    checkSeven fuel p cs q.length cand cert = none := by
  induction fuel generalizing p q cs cand cert r with
  | zero => rfl
  | succ k ih =>
    cases cert with
    | nil => rfl
    | cons c cert =>
      rw [checkSeven]
      split
      · split
        · rfl
        · rename_i hn
          cases r with
          | nil =>
            have hL := List.toFinset_card_of_nodup hsN
            rw [hsA, alphabet_card] at hL
            simp [hqrs, ← hL] at hn
          | cons a r =>
            let v := r ++ s
            have he : q = a :: v := hqrs
            have ha : a < 7 := hq a (by simp [he])
            cases hh : cand.foldlM (fun t a =>
                let rest := countsAfter cs a
                checkSeven k (p ++ [a]) rest (q.length - 1) (available rest) t) cert with
            | none => rfl
            | some tail =>
              obtain ⟨i, j, hij⟩ := option_fold_success (hcand a v he) hh
              dsimp only at hij
              rw [show q.length - 1 = v.length by simp [he]] at hij
              have hqv : ∀ b ∈ v, b < 7 := fun b hb => hq b (by simp [he, hb])
              have hcs' := cons_countsAfter hcsL ha (he ▸ hcs)
              rw [ih (by simpa [he, List.append_assoc] using h) hqv
                (by simp [countsAfter, hcsL]) hcs' rfl
                (fun b w e => head_available (hqv b (by simp [e])) (e ▸ hcs'))] at hij
              simp at hij
      · dsimp only
        let u := decodeOrder 7 (c / 3)
        change (if u.Nodup ∧ (∀ a ∈ u, a < 7) ∧ u.length < 7 ∧ u.isSublist p = false
          then _ else none) = none
        by_cases hu : u.Nodup ∧ (∀ a ∈ u, a < 7) ∧ u.length < 7 ∧ u.isSublist p = false
        · rw [if_pos hu]
          have hm : ¬ u.Sublist p := by
            simpa [← List.isSublist_iff_sublist] using hu.2.2.2
          have hL := missing_count h hq hcs hu.1 hu.2.1 hm
          split
          · exact if_neg (not_lt_of_ge hL)
          · split
            · split
              · rename_i he
                apply ih h hq hcsL hcs hqrs
                intro a v hav
                have ha : a ∈ u := head_in_missing (hav ▸ h) (hav ▸ hq) (hav ▸ hcs)
                  hu.1 hu.2.1 hm (hav ▸ he)
                exact List.mem_filter.mpr ⟨hcand a v hav, decide_eq_true ha⟩
              · rfl
            · exact if_pos (lastPossible_true h hq hcs hu.1 hu.2.1 hm hqrs hsN hsA hu.2.2.1)
        · rw [if_neg hu]

private def orders0 : List (List ℕ × List ℕ) := [
  ([4, 4, 8, 7, 6, 5, 4], [84]),
  ([4, 5, 7, 7, 6, 5, 4], [85, 0, 112, 0, 0, 58, 139, 0, 139, 0, 34, 37, 0, 166, 688, 0, 1046, 61, 139, 0, 58,
      139, 0, 58, 61, 0, 34, 37, 0, 166, 688, 0, 58, 61, 0, 1046, 58, 139, 0, 61, 112, 0,
      58, 61, 0, 34, 37, 0, 166, 688, 0, 85, 88, 0, 0, 58, 139, 0, 139, 0, 34, 37, 0,
      166, 856, 0, 1046, 61, 139, 0, 58, 139, 0, 58, 61, 0, 34, 37, 0, 166, 856, 0, 58, 61,
      0, 1046, 58, 139, 0]),
  ([4, 5, 8, 6, 6, 5, 4], [85, 88, 0, 0, 58, 112, 0, 112, 0, 34, 139, 0, 34, 112, 0, 112, 0, 58, 139, 0, 58,
      112, 0, 58, 0, 34, 139, 0, 58, 139, 0, 58, 0, 34, 112, 0, 58, 112, 0, 58, 112, 0,
      58, 112, 0]),
  ([4, 5, 8, 7, 5, 5, 4], [84]),
  ([4, 5, 8, 7, 6, 4, 4], [84]),
  ([4, 6, 6, 7, 6, 5, 4], [0, 61, 85, 0, 58, 61, 85, 0, 85, 112, 0, 85, 88, 0, 139, 0, 37, 0, 166, 0, 469,
      496, 856, 0, 469, 472, 496, 0, 715, 1429, 1456, 0, 166, 469, 0, 31, 166, 0, 37, 139, 0, 61,
      112, 0, 61, 64, 0, 139, 0, 37, 0, 166, 0, 826, 832, 688, 0, 637, 640, 688, 0, 523, 1405,
      1456, 0, 166, 826, 0, 31, 166, 0, 37, 139, 0, 0, 58, 61, 85, 0, 85, 88, 0, 139, 0,
      37, 0, 166, 0, 826, 832, 856, 0, 469, 472, 0, 715, 1429, 1456, 0, 469, 523, 1456, 0, 166, 826,
      0, 31, 166, 0, 37, 139, 0, 61, 64, 0, 139, 0, 37, 0, 166, 0, 826, 832, 856, 0, 637,
      640, 0, 637, 715, 1456, 0, 523, 1405, 1456, 0, 166, 826, 0, 31, 166, 0, 37, 139, 0, 58, 64,
      88, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0,
      61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0]),
  ([4, 6, 7, 6, 6, 5, 4], [0, 58, 85, 0, 58, 112, 0, 85, 88, 0, 112, 0, 139, 0, 34, 0, 166, 0, 469, 472, 688,
      0, 469, 472, 496, 0, 907, 1429, 1432, 0, 166, 469, 0, 31, 166, 0, 34, 139, 0, 112, 115, 0,
      34, 0, 166, 0, 469, 472, 688, 0, 469, 472, 496, 0, 1075, 1429, 1432, 0, 166, 469, 0, 31, 166,
      0, 0, 58, 112, 0, 112, 0, 139, 0, 34, 0, 166, 0, 637, 640, 688, 0, 496, 0, 907, 1429,
      1432, 0, 496, 1402, 1432, 0, 496, 1402, 1429, 0, 166, 637, 0, 31, 166, 0, 34, 139, 0, 112, 115,
      0, 34, 0, 166, 0, 637, 640, 688, 0, 496, 0, 1075, 1429, 1432, 0, 496, 1402, 1432, 0, 496, 1402,
      1429, 0, 166, 637, 0, 31, 166, 0, 61, 64, 112, 0, 58, 64, 0, 139, 0, 34, 0, 166, 0,
      826, 640, 688, 0, 826, 832, 0, 826, 907, 1432, 0, 523, 1402, 1432, 0, 166, 826, 0, 31, 166, 0,
      34, 139, 0, 58, 61, 0, 112, 115, 0, 34, 0, 166, 0, 637, 1018, 688, 0, 1018, 1021, 0, 1018,
      1075, 1429, 0, 496, 1402, 1429, 0, 166, 637, 0, 31, 166, 0, 58, 112, 0, 58, 112, 0, 58, 88,
      0, 58, 64, 0, 139, 0, 34, 0, 166, 0, 826, 640, 856, 0, 826, 832, 856, 0, 523, 1402, 1432,
      0, 166, 826, 0, 31, 166, 0, 34, 139, 0, 58, 85, 0, 58, 61, 0, 112, 115, 0, 34, 0,
      166, 0, 637, 1018, 1045, 0, 1018, 1021, 1045, 0, 496, 1402, 1429, 0, 166, 637, 0, 31, 166, 0, 58,
      85, 0, 58, 112, 0, 58, 85, 0, 58, 112, 0]),
  ([4, 6, 7, 7, 5, 5, 4], [85, 0, 61, 0, 112, 115, 0, 0, 139, 0, 166, 637, 0, 139, 637, 0, 34, 139, 0, 37, 139,
      0, 34, 139, 0, 34, 37, 0, 166, 637, 0, 34, 37, 0, 139, 637, 0, 34, 139, 0, 58, 61,
      0, 0, 139, 0, 166, 826, 0, 139, 826, 0, 34, 139, 0, 37, 139, 0, 34, 139, 0, 34, 37,
      0, 166, 826, 0, 34, 37, 0, 139, 826, 0, 34, 139, 0, 58, 85, 0, 58, 61, 0, 0, 139,
      0, 166, 826, 0, 139, 826, 0, 34, 139, 0, 37, 139, 0, 34, 139, 0, 34, 37, 0, 166, 826,
      0, 34, 37, 0, 139, 826, 0, 34, 139, 0]),
  ([4, 6, 7, 7, 6, 4, 4], [85, 0, 61, 112, 0, 58, 61, 0, 0, 139, 142, 0, 826, 688, 0, 166, 826, 0, 166, 637, 0,
      1046, 37, 139, 0, 34, 139, 0, 34, 37, 0, 826, 688, 0, 166, 826, 0, 166, 637, 0, 34, 142,
      0, 34, 139, 0, 58, 85, 0, 58, 61, 0, 0, 139, 142, 0, 826, 856, 0, 166, 826, 0, 166,
      637, 0, 1046, 37, 139, 0, 34, 139, 0, 34, 37, 0, 826, 856, 0, 166, 826, 0, 166, 637, 0,
      34, 142, 0, 34, 139, 0]),
  ([4, 6, 8, 5, 6, 5, 4], [58, 88, 0, 58, 0, 0, 112, 139, 0, 112, 115, 0, 166, 640, 0, 34, 112, 0, 112, 139, 0,
      34, 112, 0, 34, 139, 0, 34, 0, 112, 115, 0, 166, 640, 0, 34, 112, 0, 34, 112, 0, 34,
      112, 0, 58, 64, 0, 112, 139, 0, 34, 112, 0]),
  ([4, 6, 8, 6, 5, 5, 4], [58, 85, 0, 58, 0, 0, 112, 115, 0, 139, 0, 166, 637, 0, 139, 637, 0, 34, 112, 0, 112,
      115, 0, 34, 139, 0, 34, 0, 139, 0, 166, 637, 0, 139, 637, 0, 34, 139, 0, 34, 115, 0,
      34, 112, 0, 34, 112, 0, 58, 61, 0, 112, 115, 0, 34, 139, 0]),
  ([4, 6, 8, 6, 6, 4, 4], [58, 85, 0, 58, 0, 112, 0, 34, 0, 139, 142, 0, 637, 640, 688, 0, 166, 0, 496, 1402, 1429,
      0, 166, 496, 0, 34, 139, 0, 34, 112, 0, 58, 112, 0]),
  ([4, 6, 8, 7, 4, 5, 4], [84]),
  ([4, 6, 8, 7, 5, 4, 4], [84]),
  ([4, 7, 5, 7, 6, 5, 4], [61, 0, 112, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 31, 37, 0, 166, 496, 0, 1022, 88,
      139, 0, 31, 85, 0, 85, 0, 31, 37, 0, 166, 496, 0, 31, 85, 0, 85, 88, 0, 1022, 85,
      139, 0, 85, 112, 0, 85, 0, 31, 37, 0, 166, 496, 0, 31, 85, 0, 61, 64, 0, 0, 85,
      139, 0, 85, 139, 0, 139, 0, 31, 37, 0, 166, 832, 0, 1022, 88, 139, 0, 31, 85, 0, 85,
      0, 31, 37, 0, 166, 832, 0, 31, 85, 0, 85, 88, 0, 1022, 85, 139, 0]),
  ([4, 7, 6, 6, 6, 5, 4], [0, 58, 61, 0, 85, 88, 112, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 139, 0,
      31, 0, 166, 0, 469, 472, 496, 0, 688, 0, 907, 1405, 1408, 0, 688, 1402, 1408, 0, 688, 1402, 1405,
      0, 166, 469, 0, 31, 166, 0, 31, 139, 0, 112, 115, 0, 31, 0, 166, 0, 469, 472, 496, 0,
      688, 0, 1075, 1405, 1408, 0, 688, 1402, 1408, 0, 688, 1402, 1405, 0, 166, 469, 0, 31, 166, 0, 88,
      0, 139, 0, 31, 0, 166, 0, 469, 472, 496, 0, 856, 0, 856, 1405, 1408, 0, 715, 1402, 1408, 0,
      856, 1402, 1405, 0, 166, 469, 0, 31, 166, 0, 31, 139, 0, 85, 88, 0, 31, 0, 166, 0, 469,
      472, 496, 0, 1045, 0, 1045, 1405, 1408, 0, 1045, 1402, 1408, 0, 856, 1402, 1405, 0, 166, 469, 0, 31,
      166, 0, 85, 0, 112, 115, 0, 31, 0, 166, 0, 469, 472, 496, 0, 1045, 0, 1045, 1405, 1408, 0,
      1045, 1402, 1408, 0, 688, 1402, 1405, 0, 166, 469, 0, 31, 166, 0, 85, 88, 0, 31, 0, 166, 0,
      469, 472, 496, 0, 1045, 0, 1045, 1405, 1408, 0, 1045, 1402, 1408, 0, 856, 1402, 1405, 0, 166, 469, 0,
      31, 166, 0, 85, 88, 112, 0, 85, 88, 112, 0, 61, 64, 0, 112, 0, 139, 0, 31, 0, 166,
      0, 637, 640, 496, 0, 637, 640, 688, 0, 907, 1405, 1408, 0, 166, 637, 0, 31, 166, 0, 31, 139,
      0, 112, 115, 0, 31, 0, 166, 0, 637, 640, 496, 0, 637, 640, 688, 0, 1075, 1405, 1408, 0, 166,
      637, 0, 31, 166, 0, 58, 64, 0, 88, 0, 139, 0, 31, 0, 166, 0, 826, 472, 832, 0, 826,
      832, 856, 0, 715, 1402, 1408, 0, 166, 826, 0, 31, 166, 0, 31, 139, 0, 85, 88, 0, 31, 0,
      166, 0, 826, 472, 832, 0, 826, 832, 1045, 0, 1045, 1402, 1408, 0, 166, 826, 0, 31, 166, 0, 58,
      61, 0, 85, 0, 112, 115, 0, 31, 0, 166, 0, 469, 1018, 1021, 0, 1018, 1021, 1045, 0, 688, 1402,
      1405, 0, 166, 469, 0, 31, 166, 0, 85, 88, 0, 31, 0, 166, 0, 469, 1018, 1021, 0, 1018, 1021,
      1045, 0, 856, 1402, 1405, 0, 166, 469, 0, 31, 166, 0, 58, 61, 0, 85, 88, 112, 0, 58, 61,
      0, 85, 88, 112, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders0_valid : (orders0.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders1 : List (List ℕ × List ℕ) := [
  ([4, 7, 6, 7, 5, 5, 4], [61, 0, 85, 0, 112, 115, 0, 0, 139, 0, 166, 469, 0, 139, 469, 0, 37, 139, 0, 31, 139,
      0, 31, 139, 0, 31, 37, 0, 166, 469, 0, 31, 37, 0, 139, 469, 0, 31, 139, 0, 85, 0,
      0, 139, 0, 166, 469, 0, 139, 469, 0, 37, 139, 0, 31, 139, 0, 31, 139, 0, 31, 37, 0,
      166, 469, 0, 31, 37, 0, 139, 469, 0, 31, 139, 0, 85, 88, 0, 31, 139, 0, 58, 61, 0,
      85, 0, 0, 139, 0, 166, 826, 0, 139, 826, 0, 37, 139, 0, 31, 139, 0, 31, 139, 0, 31,
      37, 0, 166, 826, 0, 31, 37, 0, 139, 826, 0, 31, 139, 0, 85, 88, 0, 31, 139, 0]),
  ([4, 7, 6, 7, 6, 4, 4], [61, 0, 85, 112, 0, 85, 88, 0, 0, 139, 142, 0, 469, 496, 0, 166, 856, 0, 166, 469, 0,
      37, 139, 0, 1022, 31, 139, 0, 31, 37, 0, 469, 496, 0, 166, 856, 0, 166, 469, 0, 31, 142,
      0, 31, 139, 0, 58, 61, 0, 85, 88, 0, 0, 139, 142, 0, 826, 832, 0, 166, 826, 0, 166,
      469, 0, 37, 139, 0, 1022, 31, 139, 0, 31, 37, 0, 826, 832, 0, 166, 826, 0, 166, 469, 0,
      31, 142, 0, 31, 139, 0]),
  ([4, 7, 7, 5, 6, 5, 4], [58, 0, 88, 0, 0, 112, 139, 0, 112, 115, 0, 166, 472, 0, 112, 139, 0, 34, 112, 0, 112,
      139, 0, 31, 112, 0, 139, 0, 31, 34, 0, 166, 472, 0, 1019, 0, 112, 115, 0, 166, 472, 0,
      34, 112, 0, 31, 112, 0, 31, 34, 0, 166, 472, 0, 31, 115, 0, 31, 112, 0, 31, 112, 0,
      112, 0, 1019, 31, 112, 0, 112, 139, 0, 31, 112, 0, 85, 88, 0, 0, 112, 115, 0, 166, 472,
      0, 34, 112, 0, 31, 112, 0, 31, 34, 0, 166, 472, 0, 31, 115, 0, 31, 112, 0, 31, 112,
      0, 58, 64, 0, 0, 112, 139, 0, 112, 115, 0, 166, 640, 0, 112, 139, 0, 34, 112, 0, 112,
      139, 0, 31, 112, 0, 139, 0, 31, 34, 0, 166, 640, 0, 1019, 0, 112, 115, 0, 166, 640, 0,
      34, 112, 0, 31, 112, 0, 31, 34, 0, 166, 640, 0, 31, 115, 0, 31, 112, 0, 31, 112, 0,
      112, 0, 1019, 31, 112, 0, 112, 139, 0, 31, 112, 0]),
  ([4, 7, 7, 6, 5, 5, 4], [58, 0, 85, 0, 0, 112, 115, 0, 139, 0, 166, 469, 0, 139, 469, 0, 112, 115, 0, 34, 139,
      0, 112, 115, 0, 31, 139, 0, 0, 139, 0, 166, 469, 0, 139, 469, 0, 34, 139, 0, 31, 139,
      0, 31, 139, 0, 31, 34, 0, 166, 469, 0, 31, 34, 0, 139, 469, 0, 31, 139, 0, 115, 0,
      31, 34, 0, 166, 469, 0, 827, 112, 0, 31, 34, 0, 139, 469, 0, 827, 112, 115, 0, 31, 139,
      0, 85, 88, 0, 0, 139, 0, 166, 469, 0, 139, 469, 0, 34, 139, 0, 31, 139, 0, 31, 139,
      0, 31, 34, 0, 166, 469, 0, 31, 34, 0, 139, 469, 0, 31, 139, 0, 58, 61, 0, 0, 112,
      115, 0, 139, 0, 166, 637, 0, 139, 637, 0, 112, 115, 0, 34, 139, 0, 112, 115, 0, 31, 139,
      0, 0, 139, 0, 166, 637, 0, 139, 637, 0, 34, 139, 0, 31, 139, 0, 31, 139, 0, 31, 34,
      0, 166, 637, 0, 31, 34, 0, 139, 637, 0, 31, 139, 0, 115, 0, 31, 34, 0, 166, 637, 0,
      827, 112, 0, 31, 34, 0, 139, 637, 0, 827, 112, 115, 0, 31, 139, 0]),
  ([4, 7, 7, 6, 6, 4, 4], [58, 0, 85, 88, 0, 112, 0, 0, 139, 142, 0, 469, 472, 0, 166, 688, 0, 166, 469, 0, 34,
      139, 0, 31, 139, 0, 1019, 31, 34, 0, 469, 472, 0, 166, 688, 0, 166, 469, 0, 31, 142, 0,
      31, 139, 0, 112, 0, 31, 34, 0, 469, 472, 0, 166, 688, 0, 166, 469, 0, 827, 58, 61, 0,
      112, 0, 0, 139, 142, 0, 637, 640, 0, 166, 637, 0, 166, 496, 0, 34, 139, 0, 31, 139, 0,
      1019, 31, 34, 0, 637, 640, 0, 166, 637, 0, 166, 496, 0, 31, 142, 0, 31, 139, 0, 112, 0,
      31, 34, 0, 637, 640, 0, 166, 637, 0, 166, 496, 0, 827]),
  ([4, 7, 7, 7, 4, 5, 4], [58, 61, 85, 0]),
  ([4, 7, 7, 7, 5, 4, 4], [58, 61, 85, 0]),
  ([4, 7, 8, 4, 6, 5, 4], [57]),
  ([4, 7, 8, 5, 5, 5, 4], [57]),
  ([4, 7, 8, 5, 6, 4, 4], [57]),
  ([4, 7, 8, 6, 4, 5, 4], [57]),
  ([4, 7, 8, 6, 5, 4, 4], [57]),
  ([4, 7, 8, 7, 4, 4, 4], [57]),
  ([4, 8, 4, 7, 6, 5, 4], [60]),
  ([4, 8, 5, 6, 6, 5, 4], [61, 64, 0, 0, 112, 0, 88, 139, 0, 85, 88, 0, 166, 496, 0, 85, 112, 0, 85, 88, 0,
      166, 496, 0, 112, 0, 88, 139, 0, 31, 85, 0, 85, 112, 0, 31, 85, 0, 112, 0, 31, 139,
      0, 31, 112, 0, 0, 88, 139, 0, 85, 88, 0, 166, 496, 0, 88, 139, 0, 31, 85, 0, 31,
      139, 0, 31, 88, 0, 31, 0, 85, 88, 0, 166, 496, 0, 31, 85, 0, 31, 88, 0, 31, 88,
      0, 0, 85, 112, 0, 85, 88, 0, 166, 496, 0, 85, 112, 0, 31, 85, 0, 31, 112, 0, 31,
      0, 85, 88, 0, 166, 496, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 112, 0,
      31, 88, 0, 31, 85, 0, 112, 0, 31, 88, 0, 31, 85, 0]),
  ([4, 8, 5, 7, 5, 5, 4], [60]),
  ([4, 8, 5, 7, 6, 4, 4], [60]),
  ([4, 8, 6, 5, 6, 5, 4], [58, 64, 0, 0, 88, 0, 112, 139, 0, 112, 115, 0, 166, 472, 0, 85, 88, 0, 112, 115, 0,
      166, 472, 0, 88, 0, 112, 139, 0, 31, 112, 0, 85, 88, 0, 31, 112, 0, 0, 112, 139, 0,
      112, 115, 0, 166, 472, 0, 112, 139, 0, 31, 112, 0, 31, 112, 0, 31, 139, 0, 31, 0, 112,
      115, 0, 166, 472, 0, 31, 112, 0, 31, 112, 0, 31, 112, 0, 88, 0, 31, 139, 0, 31, 88,
      0, 0, 85, 88, 0, 112, 115, 0, 166, 472, 0, 85, 88, 0, 31, 112, 0, 31, 0, 112, 115,
      0, 166, 472, 0, 31, 112, 0, 31, 88, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 88, 0,
      31, 112, 0, 31, 85, 0, 88, 0, 31, 112, 0, 31, 85, 0]),
  ([4, 8, 6, 6, 5, 5, 4], [58, 61, 0, 0, 85, 0, 112, 115, 0, 139, 0, 166, 469, 0, 139, 469, 0, 85, 88, 0, 139,
      0, 166, 469, 0, 139, 469, 0, 85, 0, 112, 115, 0, 31, 139, 0, 85, 88, 0, 31, 139, 0,
      0, 112, 115, 0, 139, 0, 166, 469, 0, 139, 469, 0, 112, 115, 0, 31, 139, 0, 31, 112, 0,
      31, 0, 139, 0, 166, 469, 0, 139, 469, 0, 31, 139, 0, 31, 115, 0, 31, 112, 0, 31, 112,
      0, 0, 85, 88, 0, 139, 0, 166, 469, 0, 139, 469, 0, 85, 88, 0, 31, 139, 0, 31, 0,
      139, 0, 166, 469, 0, 139, 469, 0, 31, 139, 0, 31, 88, 0, 31, 85, 0, 31, 85, 0, 31,
      85, 0, 85, 0, 31, 115, 0, 31, 85, 0, 85, 0, 31, 112, 0, 31, 85, 0, 85, 0, 31,
      112, 0, 31, 85, 0]),
  ([4, 8, 6, 6, 6, 4, 4], [58, 61, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 31, 0, 139, 142, 0, 469, 472,
      496, 0, 166, 0, 688, 1402, 1405, 0, 166, 688, 0, 31, 139, 0, 31, 112, 0, 88, 0, 31, 0,
      139, 142, 0, 469, 472, 496, 0, 166, 0, 856, 1402, 1405, 0, 166, 856, 0, 31, 139, 0, 31, 85,
      0, 85, 0, 31, 112, 0, 31, 85, 0, 85, 88, 112, 0, 85, 88, 112, 0]),
  ([4, 8, 6, 7, 4, 5, 4], [60]),
  ([4, 8, 6, 7, 5, 4, 4], [60]),
  ([4, 8, 7, 4, 6, 5, 4], [57]),
  ([4, 8, 7, 5, 5, 5, 4], [57]),
  ([4, 8, 7, 5, 6, 4, 4], [57]),
  ([4, 8, 7, 6, 4, 5, 4], [57]),
  ([4, 8, 7, 6, 5, 4, 4], [57]),
  ([4, 8, 7, 7, 4, 4, 4], [57]),
  ([4, 8, 8, 4, 5, 5, 4], [57]),
  ([4, 8, 8, 4, 6, 4, 4], [57]),
  ([4, 8, 8, 5, 4, 5, 4], [57]),
  ([4, 8, 8, 5, 5, 4, 4], [57]),
  ([4, 8, 8, 6, 4, 4, 4], [57]),
  ([4, 9, 4, 6, 6, 5, 4], [60]),
  ([4, 9, 4, 7, 5, 5, 4], [60]),
  ([4, 9, 4, 7, 6, 4, 4], [60]),
  ([4, 9, 5, 5, 6, 5, 4], [63]),
  ([4, 9, 5, 6, 5, 5, 4], [60]),
  ([4, 9, 5, 6, 6, 4, 4], [60]),
  ([4, 9, 5, 7, 4, 5, 4], [60]),
  ([4, 9, 5, 7, 5, 4, 4], [60]),
  ([4, 9, 6, 4, 6, 5, 4], [57]),
  ([4, 9, 6, 5, 5, 5, 4], [57]),
  ([4, 9, 6, 5, 6, 4, 4], [57]),
  ([4, 9, 6, 6, 4, 5, 4], [57]),
  ([4, 9, 6, 6, 5, 4, 4], [57]),
  ([4, 9, 6, 7, 4, 4, 4], [57]),
  ([4, 9, 7, 4, 5, 5, 4], [57]),
  ([4, 9, 7, 4, 6, 4, 4], [57]),
  ([4, 9, 7, 5, 4, 5, 4], [57]),
  ([4, 9, 7, 5, 5, 4, 4], [57]),
  ([4, 9, 7, 6, 4, 4, 4], [57]),
  ([4, 9, 8, 4, 4, 5, 4], [57]),
  ([4, 9, 8, 4, 5, 4, 4], [57]),
  ([4, 9, 8, 5, 4, 4, 4], [57]),
  ([5, 4, 7, 7, 6, 5, 4], [85, 0, 112, 0, 0, 139, 0, 58, 61, 0, 166, 688, 0, 1046, 34, 139, 0, 37, 139, 0, 34,
      139, 0, 34, 37, 0, 58, 61, 0, 166, 688, 0, 34, 37, 0, 1046, 34, 139, 0, 37, 112, 0,
      34, 37, 0, 58, 61, 0, 166, 688, 0, 85, 88, 0, 0, 139, 0, 58, 61, 0, 166, 856, 0,
      1046, 34, 139, 0, 37, 139, 0, 34, 139, 0, 34, 37, 0, 58, 61, 0, 166, 856, 0, 34, 37,
      0, 1046, 34, 139, 0]),
  ([5, 4, 8, 6, 6, 5, 4], [85, 88, 0, 0, 112, 0, 58, 139, 0, 58, 112, 0, 34, 112, 0, 112, 0, 34, 139, 0, 34,
      112, 0, 34, 0, 58, 139, 0, 34, 139, 0, 34, 0, 58, 112, 0, 34, 112, 0, 34, 112, 0,
      34, 112, 0]),
  ([5, 4, 8, 7, 5, 5, 4], [84]),
  ([5, 4, 8, 7, 6, 4, 4], [84]),
  ([5, 5, 6, 7, 6, 5, 4], [0, 85, 112, 0, 85, 88, 0, 61, 139, 0, 85, 112, 0, 85, 88, 0, 37, 139, 0, 112, 0,
      0, 61, 139, 0, 37, 139, 0, 37, 64, 0, 40, 64, 0, 31, 34, 58, 0, 37, 61, 0, 31,
      34, 58, 0, 37, 64, 0, 37, 64, 0, 37, 61, 0, 37, 61, 0, 31, 34, 58, 0, 0, 85,
      88, 0, 61, 139, 0, 85, 88, 0, 37, 139, 0, 0, 61, 139, 0, 37, 139, 0, 37, 64, 0,
      40, 64, 0, 31, 34, 58, 0, 37, 61, 0, 31, 34, 58, 0, 37, 64, 0, 37, 64, 0, 88,
      0, 40, 64, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0, 85, 0, 37, 61, 0, 31,
      34, 58, 0, 34, 58, 0, 31, 34, 58, 0, 85, 88, 0, 37, 64, 0, 85, 88, 0, 37, 64,
      0, 85, 0, 37, 61, 0, 37, 61, 0, 31, 34, 58, 0, 85, 0, 37, 61, 0, 31, 34, 58,
      0, 34, 58, 0, 31, 34, 58, 0, 85, 112, 0, 85, 88, 0, 37, 64, 0, 85, 112, 0, 85,
      88, 0, 37, 64, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders1_valid : (orders1.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders2 : List (List ℕ × List ℕ) := [
  ([5, 5, 7, 6, 6, 5, 4], [0, 85, 88, 0, 112, 0, 58, 139, 0, 58, 112, 0, 85, 88, 0, 112, 0, 34, 139, 0, 34,
      112, 0, 0, 112, 0, 58, 139, 0, 58, 112, 0, 112, 0, 34, 139, 0, 34, 112, 0, 112, 0,
      40, 64, 0, 31, 34, 58, 0, 37, 61, 0, 31, 34, 58, 0, 0, 58, 139, 0, 34, 139, 0,
      40, 64, 0, 31, 34, 58, 0, 34, 64, 0, 34, 58, 0, 31, 34, 58, 0, 34, 64, 0, 34,
      64, 0, 0, 58, 112, 0, 34, 112, 0, 37, 61, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34,
      58, 0, 34, 61, 0, 34, 61, 0, 34, 61, 0, 112, 0, 34, 64, 0, 34, 61, 0, 112, 0,
      34, 64, 0, 34, 61, 0, 88, 0, 0, 58, 139, 0, 34, 139, 0, 40, 64, 0, 31, 34, 58,
      0, 34, 64, 0, 34, 58, 0, 31, 34, 58, 0, 34, 64, 0, 34, 64, 0, 34, 58, 0, 34,
      58, 0, 31, 34, 58, 0, 85, 0, 0, 58, 112, 0, 34, 112, 0, 37, 61, 0, 31, 34, 58,
      0, 34, 58, 0, 31, 34, 58, 0, 34, 61, 0, 34, 61, 0, 34, 61, 0, 34, 58, 0, 34,
      58, 0, 31, 34, 58, 0, 85, 88, 0, 112, 0, 34, 64, 0, 34, 61, 0, 85, 88, 0, 112,
      0, 34, 64, 0, 34, 61, 0]),
  ([5, 5, 7, 7, 5, 5, 4], [85, 0, 0, 61, 112, 0, 58, 61, 0, 139, 0, 1238, 1046, 37, 112, 0, 34, 37, 0, 139, 0,
      1238, 1046, 37, 61, 0, 37, 61, 0, 31, 139, 0, 0, 58, 61, 0, 139, 0, 1238, 1046, 34, 37,
      0, 139, 0, 1238, 1046, 37, 61, 0, 31, 139, 0, 34, 58, 0, 31, 139, 0, 34, 61, 0, 34,
      61, 0, 34, 61, 0, 37, 61, 0, 34, 61, 0, 37, 61, 0, 34, 61, 0, 37, 61, 0, 34,
      61, 0, 85, 0, 0, 58, 61, 0, 139, 0, 1238, 1046, 34, 37, 0, 139, 0, 1238, 1046, 37, 61,
      0, 31, 139, 0, 34, 58, 0, 31, 139, 0, 34, 61, 0, 34, 61, 0, 34, 61, 0, 34, 58,
      0, 34, 58, 0, 31, 139, 0]),
  ([5, 5, 7, 7, 6, 4, 4], [85, 0, 112, 0, 0, 58, 61, 0, 1046, 34, 37, 0, 1046, 37, 64, 0, 34, 64, 0, 34, 61,
      0, 34, 61, 0, 34, 61, 0, 37, 61, 0, 34, 61, 0, 85, 88, 0, 0, 58, 61, 0, 1046,
      34, 37, 0, 1046, 37, 64, 0, 34, 64, 0, 34, 61, 0, 34, 61, 0, 34, 61, 0]),
  ([5, 5, 8, 5, 6, 5, 4], [88, 0, 0, 58, 0, 112, 139, 0, 112, 115, 0, 1241, 58, 112, 0, 34, 0, 112, 139, 0, 112,
      115, 0, 1241, 34, 112, 0, 0, 58, 112, 0, 34, 112, 0, 40, 64, 0, 31, 112, 0, 34, 64,
      0, 34, 58, 0, 31, 112, 0, 34, 64, 0, 34, 64, 0, 34, 58, 0, 34, 64, 0, 34, 58,
      0, 34, 58, 0, 31, 112, 0, 34, 58, 0, 34, 64, 0, 34, 58, 0, 34, 64, 0, 34, 58,
      0, 34, 58, 0, 34, 58, 0, 31, 112, 0]),
  ([5, 5, 8, 6, 5, 5, 4], [85, 0, 0, 58, 0, 112, 115, 0, 139, 0, 1238, 1046, 58, 112, 0, 34, 0, 112, 115, 0, 139,
      0, 1238, 1046, 34, 112, 0, 0, 58, 112, 0, 34, 112, 0, 37, 61, 0, 31, 139, 0, 34, 58,
      0, 31, 139, 0, 34, 61, 0, 34, 61, 0, 34, 61, 0, 34, 58, 0, 34, 58, 0, 31, 139,
      0, 34, 58, 0, 34, 61, 0, 34, 58, 0, 34, 61, 0, 34, 58, 0, 34, 61, 0, 34, 58,
      0, 34, 58, 0, 34, 58, 0, 31, 139, 0]),
  ([5, 5, 8, 6, 6, 4, 4], [85, 88, 0, 0, 58, 112, 0, 34, 112, 0, 112, 0, 34, 64, 0, 34, 61, 0, 34, 58, 0,
      34, 64, 0, 34, 58, 0, 34, 61, 0, 34, 112, 0, 34, 112, 0]),
  ([5, 5, 8, 7, 4, 5, 4], [84]),
  ([5, 5, 8, 7, 5, 4, 4], [84]),
  ([5, 6, 5, 7, 6, 5, 4], [0, 61, 112, 0, 61, 64, 0, 85, 139, 0, 112, 0, 0, 85, 139, 0, 37, 88, 0, 37, 139,
      0, 40, 88, 0, 31, 85, 0, 37, 85, 0, 31, 85, 0, 37, 88, 0, 37, 88, 0, 37, 85,
      0, 37, 85, 0, 31, 85, 0, 61, 112, 0, 61, 64, 0, 37, 139, 0, 0, 61, 64, 0, 85,
      139, 0, 0, 85, 139, 0, 37, 88, 0, 37, 139, 0, 40, 88, 0, 31, 85, 0, 37, 85, 0,
      31, 85, 0, 37, 88, 0, 37, 88, 0, 61, 64, 0, 37, 139, 0, 64, 0, 40, 88, 0, 31,
      85, 0, 31, 58, 0, 31, 85, 0, 61, 0, 37, 85, 0, 31, 85, 0, 31, 58, 0, 31, 85,
      0, 61, 64, 0, 37, 88, 0, 61, 64, 0, 37, 88, 0, 61, 0, 37, 85, 0, 37, 85, 0,
      31, 85, 0, 61, 0, 37, 85, 0, 31, 85, 0, 31, 58, 0, 31, 85, 0, 61, 112, 0, 61,
      64, 0, 37, 88, 0, 61, 112, 0, 61, 64, 0, 37, 88, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders2_valid : (orders2.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders3 : List (List ℕ × List ℕ) := [
  ([5, 6, 6, 6, 6, 5, 4], [0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 61, 85, 0,
      58, 112, 0, 58, 112, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 40, 139, 0, 31,
      34, 0, 166, 0, 0, 469, 472, 496, 688, 0, 689, 497, 473, 470, 469, 472, 496, 688, 0, 469, 472,
      496, 688, 0, 166, 0, 469, 472, 496, 688, 0, 166, 469, 0, 37, 112, 0, 31, 34, 0, 166, 0,
      0, 469, 472, 496, 688, 0, 689, 497, 473, 470, 469, 472, 496, 688, 0, 469, 472, 496, 688, 0, 166,
      0, 469, 472, 496, 688, 0, 166, 469, 0, 88, 0, 40, 139, 0, 31, 34, 0, 166, 0, 0, 469,
      472, 496, 856, 0, 857, 497, 473, 470, 469, 472, 496, 856, 0, 469, 472, 496, 856, 0, 166, 0, 469,
      472, 496, 856, 0, 166, 469, 0, 34, 85, 0, 31, 34, 0, 166, 0, 0, 469, 472, 496, 1045, 0,
      1046, 497, 473, 470, 469, 472, 496, 1045, 0, 469, 472, 496, 1045, 0, 166, 0, 469, 472, 496, 1045, 0,
      166, 469, 0, 85, 0, 37, 112, 0, 31, 34, 0, 166, 0, 0, 469, 472, 496, 1045, 0, 1046, 497,
      473, 470, 469, 472, 496, 1045, 0, 469, 472, 496, 1045, 0, 166, 0, 469, 472, 496, 1045, 0, 166, 469,
      0, 34, 85, 0, 31, 34, 0, 166, 0, 0, 469, 472, 496, 1045, 0, 1046, 497, 473, 470, 469, 472,
      496, 1045, 0, 469, 472, 496, 1045, 0, 166, 0, 469, 472, 496, 1045, 0, 166, 469, 0, 85, 88, 112,
      0, 85, 88, 112, 0, 0, 61, 64, 112, 0, 112, 0, 40, 139, 0, 31, 34, 0, 166, 0, 0,
      637, 640, 496, 688, 0, 689, 497, 641, 638, 637, 640, 496, 688, 0, 637, 640, 496, 688, 0, 166, 0,
      637, 640, 496, 688, 0, 166, 637, 0, 37, 112, 0, 31, 34, 0, 166, 0, 0, 637, 640, 496, 688,
      0, 689, 497, 641, 638, 637, 640, 496, 688, 0, 637, 640, 496, 688, 0, 166, 0, 637, 640, 496, 688,
      0, 166, 637, 0, 61, 64, 112, 0, 64, 0, 40, 139, 0, 31, 34, 0, 166, 0, 0, 826, 640,
      832, 688, 0, 689, 833, 641, 827, 826, 640, 832, 688, 0, 826, 640, 832, 688, 0, 166, 0, 826, 640,
      832, 688, 0, 166, 826, 0, 31, 58, 0, 31, 34, 0, 166, 0, 0, 826, 1018, 1021, 688, 0, 689,
      1022, 1019, 827, 826, 1018, 1021, 688, 0, 826, 1018, 1021, 688, 0, 166, 0, 826, 1018, 1021, 688, 0, 166,
      826, 0, 61, 0, 37, 112, 0, 31, 34, 0, 166, 0, 0, 637, 1018, 1021, 688, 0, 689, 1022, 1019,
      638, 637, 1018, 1021, 688, 0, 637, 1018, 1021, 688, 0, 166, 0, 637, 1018, 1021, 688, 0, 166, 637, 0,
      31, 58, 0, 31, 34, 0, 166, 0, 0, 826, 1018, 1021, 688, 0, 689, 1022, 1019, 827, 826, 1018, 1021,
      688, 0, 826, 1018, 1021, 688, 0, 166, 0, 826, 1018, 1021, 688, 0, 166, 826, 0, 61, 64, 112, 0,
      61, 64, 112, 0, 0, 58, 64, 88, 0, 88, 0, 40, 139, 0, 31, 34, 0, 166, 0, 0, 826,
      472, 832, 856, 0, 857, 833, 473, 827, 826, 472, 832, 856, 0, 826, 472, 832, 856, 0, 166, 0, 826,
      472, 832, 856, 0, 166, 826, 0, 34, 85, 0, 31, 34, 0, 166, 0, 0, 826, 472, 832, 1045, 0,
      1046, 833, 473, 827, 826, 472, 832, 1045, 0, 826, 472, 832, 1045, 0, 166, 0, 826, 472, 832, 1045, 0,
      166, 826, 0, 64, 0, 40, 139, 0, 31, 34, 0, 166, 0, 0, 826, 640, 832, 856, 0, 857, 833,
      641, 827, 826, 640, 832, 856, 0, 826, 640, 832, 856, 0, 166, 0, 826, 640, 832, 856, 0, 166, 826,
      0, 31, 58, 0, 31, 34, 0, 166, 0, 0, 826, 1018, 1021, 856, 0, 857, 1022, 1019, 827, 826, 1018,
      1021, 856, 0, 826, 1018, 1021, 856, 0, 166, 0, 826, 1018, 1021, 856, 0, 166, 826, 0, 58, 64, 88,
      0, 58, 0, 34, 85, 0, 31, 34, 0, 166, 0, 0, 826, 1018, 1021, 1045, 0, 1046, 1022, 1019, 827,
      826, 1018, 1021, 1045, 0, 826, 1018, 1021, 1045, 0, 166, 0, 826, 1018, 1021, 1045, 0, 166, 826, 0, 31,
      58, 0, 31, 34, 0, 166, 0, 0, 826, 1018, 1021, 1045, 0, 1046, 1022, 1019, 827, 826, 1018, 1021, 1045,
      0, 826, 1018, 1021, 1045, 0, 166, 0, 826, 1018, 1021, 1045, 0, 166, 826, 0, 58, 64, 88, 0, 58,
      64, 88, 0, 0, 58, 61, 85, 0, 85, 0, 37, 112, 0, 31, 34, 0, 166, 0, 0, 469, 1018,
      1021, 1045, 0, 1046, 1022, 1019, 470, 469, 1018, 1021, 1045, 0, 469, 1018, 1021, 1045, 0, 166, 0, 469, 1018,
      1021, 1045, 0, 166, 469, 0, 34, 85, 0, 31, 34, 0, 166, 0, 0, 469, 1018, 1021, 1045, 0, 1046,
      1022, 1019, 470, 469, 1018, 1021, 1045, 0, 469, 1018, 1021, 1045, 0, 166, 0, 469, 1018, 1021, 1045, 0, 166,
      469, 0, 61, 0, 37, 112, 0, 31, 34, 0, 166, 0, 0, 637, 1018, 1021, 1045, 0, 1046, 1022, 1019,
      638, 637, 1018, 1021, 1045, 0, 637, 1018, 1021, 1045, 0, 166, 0, 637, 1018, 1021, 1045, 0, 166, 637, 0,
      31, 58, 0, 31, 34, 0, 166, 0, 0, 826, 1018, 1021, 1045, 0, 1046, 1022, 1019, 827, 826, 1018, 1021,
      1045, 0, 826, 1018, 1021, 1045, 0, 166, 0, 826, 1018, 1021, 1045, 0, 166, 826, 0, 58, 0, 34, 85,
      0, 31, 34, 0, 166, 0, 0, 826, 1018, 1021, 1045, 0, 1046, 1022, 1019, 827, 826, 1018, 1021, 1045, 0,
      826, 1018, 1021, 1045, 0, 166, 0, 826, 1018, 1021, 1045, 0, 166, 826, 0, 31, 58, 0, 31, 34, 0,
      166, 0, 0, 826, 1018, 1021, 1045, 0, 1046, 1022, 1019, 827, 826, 1018, 1021, 1045, 0, 826, 1018, 1021, 1045,
      0, 166, 0, 826, 1018, 1021, 1045, 0, 166, 826, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61,
      85, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 61, 85,
      0, 58, 112, 0, 58, 112, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64,
      88, 0, 58, 61, 85, 0, 58, 112, 0, 58, 112, 0]),
  ([5, 6, 6, 7, 5, 5, 4], [0, 61, 85, 0, 58, 61, 85, 0, 85, 0, 37, 112, 0, 37, 0, 139, 0, 166, 0, 470, 166,
      469, 0, 139, 142, 0, 470, 31, 139, 0, 85, 0, 37, 0, 139, 0, 166, 0, 470, 166, 469, 0,
      139, 142, 0, 470, 31, 139, 0, 34, 85, 0, 31, 139, 0, 61, 0, 37, 112, 0, 37, 0, 139,
      0, 166, 0, 638, 166, 637, 0, 139, 142, 0, 638, 31, 139, 0, 61, 0, 37, 0, 139, 0, 166,
      0, 827, 166, 826, 0, 139, 142, 0, 827, 31, 139, 0, 31, 58, 0, 31, 139, 0, 0, 58, 61,
      85, 0, 85, 0, 37, 0, 139, 0, 166, 0, 827, 166, 826, 0, 139, 142, 0, 827, 31, 139, 0,
      34, 85, 0, 31, 139, 0, 61, 0, 37, 0, 139, 0, 166, 0, 827, 166, 826, 0, 139, 142, 0,
      827, 31, 139, 0, 31, 58, 0, 31, 139, 0, 58, 0, 34, 85, 0, 31, 139, 0, 31, 58, 0,
      31, 139, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85,
      0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders3_valid : (orders3.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders4 : List (List ℕ × List ℕ) := [
  ([5, 6, 6, 7, 6, 4, 4], [0, 61, 85, 0, 58, 61, 85, 0, 85, 112, 0, 85, 88, 0, 37, 40, 0, 139, 142, 0, 0,
      166, 469, 0, 857, 497, 166, 0, 469, 472, 496, 0, 613, 1432, 1456, 0, 166, 469, 0, 470, 469, 496,
      856, 0, 469, 472, 496, 0, 613, 1432, 1456, 0, 469, 496, 856, 0, 166, 469, 0, 61, 112, 0, 61,
      64, 0, 37, 40, 0, 139, 142, 0, 0, 166, 826, 0, 689, 833, 166, 0, 637, 640, 688, 0, 421,
      1408, 1456, 0, 166, 637, 0, 827, 826, 832, 688, 0, 637, 640, 688, 0, 421, 1408, 1456, 0, 826, 832,
      688, 0, 166, 637, 0, 0, 58, 61, 85, 0, 85, 88, 0, 37, 40, 0, 139, 142, 0, 0, 166,
      826, 0, 857, 833, 166, 0, 469, 472, 0, 613, 1432, 1456, 0, 421, 472, 1456, 0, 166, 469, 0, 827,
      826, 832, 856, 0, 469, 472, 0, 613, 1432, 1456, 0, 421, 472, 1456, 0, 826, 832, 856, 0, 166, 469,
      0, 61, 64, 0, 37, 40, 0, 139, 142, 0, 0, 166, 826, 0, 857, 833, 166, 0, 637, 640, 0,
      613, 640, 1456, 0, 421, 1408, 1456, 0, 166, 637, 0, 827, 826, 832, 856, 0, 637, 640, 0, 613, 640,
      1456, 0, 421, 1408, 1456, 0, 826, 832, 856, 0, 166, 637, 0, 58, 64, 88, 0, 58, 61, 85, 0,
      58, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85,
      0, 61, 85, 0, 58, 61, 85, 0]),
  ([5, 6, 7, 5, 6, 5, 4], [0, 58, 88, 0, 58, 64, 0, 112, 139, 0, 112, 115, 0, 166, 0, 641, 166, 640, 0, 88, 0,
      0, 112, 139, 0, 112, 115, 0, 166, 0, 473, 166, 472, 0, 34, 112, 0, 40, 112, 0, 31, 112,
      0, 34, 139, 0, 34, 0, 112, 115, 0, 166, 0, 473, 166, 472, 0, 31, 112, 0, 34, 112, 0,
      34, 112, 0, 34, 85, 0, 34, 0, 112, 115, 0, 166, 0, 473, 166, 472, 0, 31, 112, 0, 0,
      58, 64, 0, 112, 139, 0, 112, 115, 0, 166, 0, 641, 166, 640, 0, 0, 112, 139, 0, 112, 115,
      0, 166, 0, 641, 166, 640, 0, 34, 112, 0, 40, 112, 0, 31, 112, 0, 34, 139, 0, 34, 0,
      112, 115, 0, 166, 0, 641, 166, 640, 0, 31, 112, 0, 34, 112, 0, 34, 112, 0, 64, 0, 40,
      112, 0, 31, 112, 0, 31, 58, 0, 31, 112, 0, 58, 64, 0, 34, 139, 0, 58, 0, 34, 0,
      112, 115, 0, 166, 0, 1019, 166, 1018, 0, 31, 112, 0, 31, 58, 0, 31, 112, 0, 58, 64, 0,
      34, 112, 0, 58, 64, 0, 34, 112, 0, 58, 88, 0, 58, 64, 0, 34, 139, 0, 58, 0, 34,
      85, 0, 34, 0, 112, 115, 0, 166, 0, 1019, 166, 1018, 0, 31, 112, 0, 58, 0, 34, 0, 112,
      115, 0, 166, 0, 1019, 166, 1018, 0, 31, 112, 0, 31, 58, 0, 31, 112, 0, 58, 88, 0, 58,
      64, 0, 34, 112, 0, 58, 88, 0, 58, 64, 0, 34, 112, 0]),
  ([5, 6, 7, 6, 5, 5, 4], [0, 58, 85, 0, 58, 61, 0, 112, 115, 0, 139, 0, 166, 0, 638, 166, 637, 0, 139, 142, 0,
      638, 85, 0, 0, 112, 115, 0, 139, 0, 166, 0, 470, 166, 469, 0, 139, 142, 0, 470, 34, 112,
      0, 37, 112, 0, 31, 139, 0, 34, 0, 139, 0, 166, 0, 470, 166, 469, 0, 139, 142, 0, 470,
      31, 139, 0, 34, 115, 0, 34, 112, 0, 34, 112, 0, 34, 85, 0, 34, 0, 139, 0, 166, 0,
      470, 166, 469, 0, 139, 142, 0, 470, 31, 139, 0, 0, 58, 61, 0, 112, 115, 0, 139, 0, 166,
      0, 638, 166, 637, 0, 139, 142, 0, 638, 0, 112, 115, 0, 139, 0, 166, 0, 638, 166, 637, 0,
      139, 142, 0, 638, 34, 112, 0, 37, 112, 0, 31, 139, 0, 34, 0, 139, 0, 166, 0, 638, 166,
      637, 0, 139, 142, 0, 638, 31, 139, 0, 34, 115, 0, 34, 112, 0, 34, 112, 0, 61, 0, 37,
      112, 0, 31, 139, 0, 31, 58, 0, 31, 139, 0, 58, 0, 34, 0, 139, 0, 166, 0, 827, 166,
      826, 0, 139, 142, 0, 827, 31, 139, 0, 31, 58, 0, 31, 139, 0, 58, 61, 0, 34, 115, 0,
      58, 61, 0, 34, 112, 0, 58, 61, 0, 34, 112, 0, 58, 0, 34, 85, 0, 34, 0, 139, 0,
      166, 0, 827, 166, 826, 0, 139, 142, 0, 827, 31, 139, 0, 58, 0, 34, 0, 139, 0, 166, 0,
      827, 166, 826, 0, 139, 142, 0, 827, 31, 139, 0, 31, 58, 0, 31, 139, 0, 58, 85, 0, 58,
      61, 0, 34, 115, 0, 58, 85, 0, 58, 61, 0, 34, 112, 0, 58, 85, 0, 58, 61, 0, 34,
      112, 0]),
  ([5, 6, 7, 6, 6, 4, 4], [0, 58, 85, 0, 58, 112, 0, 85, 88, 0, 112, 0, 34, 40, 0, 139, 142, 0, 0, 166, 469,
      0, 689, 166, 0, 469, 472, 496, 0, 802, 1432, 808, 0, 166, 469, 0, 473, 470, 469, 472, 688, 0,
      469, 472, 496, 0, 802, 1432, 808, 0, 469, 472, 688, 0, 166, 469, 0, 34, 112, 0, 0, 58, 112,
      0, 112, 0, 34, 40, 0, 139, 142, 0, 0, 166, 637, 0, 689, 166, 0, 496, 0, 802, 1432, 808,
      0, 418, 496, 1432, 0, 418, 496, 802, 0, 166, 496, 0, 641, 638, 637, 640, 688, 0, 496, 0, 802,
      1432, 808, 0, 418, 496, 1432, 0, 418, 496, 802, 0, 637, 640, 688, 0, 166, 496, 0, 34, 112, 0,
      61, 64, 112, 0, 58, 64, 0, 34, 40, 0, 139, 142, 0, 0, 166, 826, 0, 689, 166, 0, 826,
      832, 0, 802, 832, 1432, 0, 418, 1408, 1432, 0, 166, 826, 0, 641, 827, 826, 640, 688, 0, 826, 832,
      0, 802, 832, 1432, 0, 418, 1408, 1432, 0, 826, 640, 688, 0, 166, 826, 0, 58, 61, 0, 34, 112,
      0, 58, 112, 0, 58, 112, 0, 58, 88, 0, 58, 64, 0, 34, 40, 0, 139, 142, 0, 0, 166,
      826, 0, 857, 166, 0, 826, 832, 856, 0, 418, 1408, 1432, 0, 166, 826, 0, 641, 827, 826, 640, 856,
      0, 826, 832, 856, 0, 418, 1408, 1432, 0, 826, 640, 856, 0, 166, 826, 0, 58, 85, 0, 58, 61,
      0, 34, 112, 0, 58, 85, 0, 58, 112, 0, 58, 85, 0, 58, 112, 0]),
  ([5, 6, 7, 7, 4, 5, 4], [85, 0, 61, 0, 37, 115, 0, 34, 37, 0, 0, 139, 637, 0, 1238, 139, 166, 0, 139, 142, 0,
      799, 1429, 0, 418, 499, 1429, 0, 139, 166, 0, 638, 166, 637, 0, 638, 139, 637, 0, 58, 61, 0,
      34, 37, 0, 0, 139, 826, 0, 1238, 139, 166, 0, 827, 139, 166, 0, 638, 166, 826, 0, 827, 139,
      826, 0, 58, 85, 0, 58, 61, 0, 34, 37, 0, 0, 139, 826, 0, 1238, 139, 166, 0, 827, 139,
      166, 0, 638, 166, 826, 0, 827, 139, 826, 0]),
  ([5, 6, 7, 7, 5, 4, 4], [85, 0, 61, 0, 37, 112, 0, 34, 37, 0, 0, 139, 637, 0, 1046, 139, 142, 0, 166, 0, 799,
      1429, 0, 418, 496, 1429, 0, 166, 799, 0, 139, 142, 0, 638, 638, 142, 637, 0, 139, 637, 0, 58,
      61, 0, 34, 37, 0, 0, 139, 826, 0, 1046, 139, 142, 0, 827, 139, 142, 0, 638, 827, 142, 826,
      0, 139, 826, 0, 58, 85, 0, 58, 61, 0, 34, 37, 0, 0, 139, 826, 0, 1046, 139, 142, 0,
      827, 139, 142, 0, 638, 827, 142, 826, 0, 139, 826, 0]),
  ([5, 6, 8, 4, 6, 5, 4], [58, 88, 0, 58, 0, 34, 0, 139, 0, 0, 112, 166, 0, 1241, 112, 166, 0, 166, 640, 0, 1211,
      641, 112, 1210, 0, 1019, 34, 139, 0, 58, 64, 0, 34, 139, 0]),
  ([5, 6, 8, 5, 5, 5, 4], [58, 0, 34, 85, 0, 34, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139,
      0, 1211, 1019, 115, 0, 1211, 827, 112, 0, 1019, 827, 112, 115, 139, 0, 34, 0, 112, 115, 139, 0,
      31, 112, 0, 58, 0, 34, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139,
      0, 1211, 1019, 115, 0, 1211, 827, 112, 0, 1019, 827, 112, 115, 139, 0, 34, 0, 112, 115, 139, 0,
      31, 112, 0, 58, 0, 34, 0, 112, 115, 139, 0, 31, 112, 0, 31, 58, 0, 31, 112, 0]),
  ([5, 6, 8, 5, 6, 4, 4], [58, 88, 0, 58, 0, 34, 0, 112, 0, 1019, 112, 0, 641, 827, 34, 112, 0, 58, 64, 0, 34,
      112, 0]),
  ([5, 6, 8, 6, 4, 5, 4], [58, 85, 0, 58, 0, 34, 0, 115, 0, 0, 139, 637, 0, 1238, 139, 166, 0, 139, 142, 0, 418,
      1429, 0, 418, 499, 1429, 0, 1211, 166, 637, 0, 638, 139, 637, 0, 827, 34, 115, 0, 58, 61, 0,
      34, 115, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders4_valid : (orders4.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders5 : List (List ℕ × List ℕ) := [
  ([5, 6, 8, 6, 5, 4, 4], [58, 85, 0, 58, 0, 34, 0, 112, 0, 0, 139, 637, 0, 1046, 139, 142, 0, 166, 0, 418, 1429,
      0, 418, 496, 1429, 0, 166, 418, 0, 1019, 638, 142, 637, 0, 139, 637, 0, 827, 34, 112, 0, 58,
      61, 0, 34, 112, 0]),
  ([5, 6, 8, 7, 4, 4, 4], [84]),
  ([5, 7, 4, 7, 6, 5, 4], [61, 0, 112, 0, 0, 139, 0, 85, 0, 166, 496, 0, 85, 166, 0, 1022, 37, 139, 0, 31, 139,
      0, 31, 139, 0, 31, 37, 0, 85, 0, 166, 496, 0, 85, 166, 0, 31, 37, 0, 1022, 31, 139,
      0, 37, 112, 0, 31, 37, 0, 85, 0, 166, 496, 0, 85, 166, 0, 61, 64, 0, 0, 139, 0,
      85, 0, 166, 832, 0, 85, 166, 0, 1022, 37, 139, 0, 31, 139, 0, 31, 139, 0, 31, 37, 0,
      85, 0, 166, 832, 0, 85, 166, 0, 31, 37, 0, 1022, 31, 139, 0]),
  ([5, 7, 5, 6, 6, 5, 4], [0, 61, 64, 0, 112, 0, 88, 139, 0, 85, 88, 0, 166, 0, 497, 166, 496, 0, 85, 112, 0,
      85, 88, 0, 166, 0, 497, 166, 496, 0, 0, 112, 0, 88, 139, 0, 85, 88, 0, 166, 0, 497,
      166, 496, 0, 85, 112, 0, 85, 88, 0, 166, 0, 497, 166, 496, 0, 112, 0, 40, 88, 0, 31,
      85, 0, 37, 85, 0, 31, 85, 0, 112, 0, 31, 139, 0, 31, 112, 0, 0, 88, 139, 0, 85,
      88, 0, 166, 0, 497, 166, 496, 0, 40, 88, 0, 31, 85, 0, 31, 139, 0, 31, 88, 0, 31,
      0, 85, 88, 0, 166, 0, 497, 166, 496, 0, 31, 85, 0, 31, 88, 0, 31, 88, 0, 0, 85,
      112, 0, 85, 88, 0, 166, 0, 497, 166, 496, 0, 37, 85, 0, 31, 85, 0, 31, 112, 0, 31,
      0, 85, 88, 0, 166, 0, 497, 166, 496, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31, 85,
      0, 112, 0, 31, 88, 0, 31, 85, 0, 112, 0, 31, 88, 0, 31, 85, 0, 61, 64, 0, 112,
      0, 31, 139, 0, 31, 112, 0, 64, 0, 0, 88, 139, 0, 85, 88, 0, 166, 0, 833, 166, 832,
      0, 40, 88, 0, 31, 85, 0, 31, 139, 0, 31, 88, 0, 31, 0, 85, 88, 0, 166, 0, 833,
      166, 832, 0, 31, 85, 0, 31, 88, 0, 31, 88, 0, 31, 58, 0, 31, 0, 85, 88, 0, 166,
      0, 1022, 166, 1021, 0, 31, 85, 0, 61, 0, 0, 85, 112, 0, 85, 88, 0, 166, 0, 1022, 166,
      1021, 0, 37, 85, 0, 31, 85, 0, 31, 112, 0, 31, 0, 85, 88, 0, 166, 0, 1022, 166, 1021,
      0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31, 58, 0, 31, 0, 85, 88, 0,
      166, 0, 1022, 166, 1021, 0, 31, 85, 0, 61, 64, 0, 112, 0, 31, 88, 0, 31, 85, 0, 61,
      64, 0, 112, 0, 31, 88, 0, 31, 85, 0]),
  ([5, 7, 5, 7, 5, 5, 4], [61, 0, 0, 85, 112, 0, 85, 0, 139, 0, 1214, 1022, 85, 139, 0, 37, 85, 0, 37, 85, 0,
      31, 85, 0, 37, 112, 0, 31, 37, 0, 139, 0, 1214, 1022, 0, 85, 0, 139, 0, 1214, 1022, 85,
      139, 0, 37, 85, 0, 31, 85, 0, 31, 37, 0, 139, 0, 1214, 1022, 31, 0, 85, 139, 0, 31,
      85, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 37, 85, 0, 31, 85, 0, 37, 85, 0, 31,
      85, 0, 37, 85, 0, 31, 85, 0, 61, 0, 0, 85, 0, 139, 0, 1214, 1022, 85, 139, 0, 37,
      85, 0, 31, 85, 0, 31, 37, 0, 139, 0, 1214, 1022, 31, 0, 85, 139, 0, 31, 85, 0, 31,
      85, 0, 31, 85, 0, 31, 85, 0, 31, 58, 0, 31, 0, 85, 139, 0, 31, 85, 0]),
  ([5, 7, 5, 7, 6, 4, 4], [61, 0, 112, 0, 0, 85, 88, 0, 1022, 37, 88, 0, 31, 37, 0, 1022, 31, 88, 0, 31, 85,
      0, 31, 85, 0, 31, 85, 0, 37, 85, 0, 31, 85, 0, 61, 64, 0, 0, 85, 88, 0, 1022,
      37, 88, 0, 31, 37, 0, 1022, 31, 88, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0]),
  ([5, 7, 6, 5, 6, 5, 4], [0, 58, 64, 0, 88, 0, 112, 139, 0, 112, 115, 0, 166, 0, 473, 166, 472, 0, 85, 88, 0,
      112, 115, 0, 166, 0, 473, 166, 472, 0, 0, 88, 0, 112, 139, 0, 112, 115, 0, 166, 0, 473,
      166, 472, 0, 85, 88, 0, 112, 115, 0, 166, 0, 473, 166, 472, 0, 88, 0, 40, 112, 0, 31,
      112, 0, 34, 85, 0, 31, 112, 0, 0, 112, 139, 0, 112, 115, 0, 166, 0, 473, 166, 472, 0,
      40, 112, 0, 31, 112, 0, 31, 112, 0, 31, 139, 0, 31, 0, 112, 115, 0, 166, 0, 473, 166,
      472, 0, 31, 112, 0, 31, 112, 0, 31, 112, 0, 88, 0, 31, 139, 0, 31, 88, 0, 0, 85,
      88, 0, 112, 115, 0, 166, 0, 473, 166, 472, 0, 34, 85, 0, 31, 112, 0, 31, 0, 112, 115,
      0, 166, 0, 473, 166, 472, 0, 31, 112, 0, 31, 88, 0, 31, 85, 0, 31, 85, 0, 31, 85,
      0, 88, 0, 31, 112, 0, 31, 85, 0, 88, 0, 31, 112, 0, 31, 85, 0, 64, 0, 0, 112,
      139, 0, 112, 115, 0, 166, 0, 641, 166, 640, 0, 40, 112, 0, 31, 112, 0, 31, 112, 0, 31,
      139, 0, 31, 0, 112, 115, 0, 166, 0, 641, 166, 640, 0, 31, 112, 0, 31, 112, 0, 31, 112,
      0, 31, 58, 0, 31, 0, 112, 115, 0, 166, 0, 1019, 166, 1018, 0, 31, 112, 0, 58, 64, 0,
      88, 0, 31, 139, 0, 31, 88, 0, 58, 0, 0, 85, 88, 0, 112, 115, 0, 166, 0, 1019, 166,
      1018, 0, 34, 85, 0, 31, 112, 0, 31, 0, 112, 115, 0, 166, 0, 1019, 166, 1018, 0, 31, 112,
      0, 31, 88, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31, 58, 0, 31, 0, 112, 115, 0,
      166, 0, 1019, 166, 1018, 0, 31, 112, 0, 58, 64, 0, 88, 0, 31, 112, 0, 31, 85, 0, 58,
      64, 0, 88, 0, 31, 112, 0, 31, 85, 0]),
  ([5, 7, 6, 6, 5, 5, 4], [0, 58, 61, 0, 85, 0, 112, 115, 0, 139, 0, 166, 0, 470, 166, 469, 0, 139, 142, 0, 470,
      85, 88, 0, 139, 0, 166, 0, 470, 166, 469, 0, 139, 142, 0, 470, 0, 85, 0, 112, 115, 0,
      139, 0, 166, 0, 470, 166, 469, 0, 139, 142, 0, 470, 85, 88, 0, 139, 0, 166, 0, 470, 166,
      469, 0, 139, 142, 0, 470, 85, 0, 37, 112, 0, 31, 139, 0, 34, 85, 0, 31, 139, 0, 0,
      112, 115, 0, 139, 0, 166, 0, 470, 166, 469, 0, 139, 142, 0, 470, 37, 112, 0, 31, 139, 0,
      31, 112, 0, 31, 0, 139, 0, 166, 0, 470, 166, 469, 0, 139, 142, 0, 470, 31, 139, 0, 31,
      115, 0, 31, 112, 0, 31, 112, 0, 0, 85, 88, 0, 139, 0, 166, 0, 470, 166, 469, 0, 139,
      142, 0, 470, 34, 85, 0, 31, 139, 0, 31, 0, 139, 0, 166, 0, 470, 166, 469, 0, 139, 142,
      0, 470, 31, 139, 0, 31, 88, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 85, 0, 31, 115,
      0, 31, 85, 0, 85, 0, 31, 112, 0, 31, 85, 0, 85, 0, 31, 112, 0, 31, 85, 0, 61,
      0, 0, 112, 115, 0, 139, 0, 166, 0, 638, 166, 637, 0, 139, 142, 0, 638, 37, 112, 0, 31,
      139, 0, 31, 112, 0, 31, 0, 139, 0, 166, 0, 638, 166, 637, 0, 139, 142, 0, 638, 31, 139,
      0, 31, 115, 0, 31, 112, 0, 31, 112, 0, 31, 58, 0, 31, 0, 139, 0, 166, 0, 827, 166,
      826, 0, 139, 142, 0, 827, 31, 139, 0, 58, 0, 0, 85, 88, 0, 139, 0, 166, 0, 827, 166,
      826, 0, 139, 142, 0, 827, 34, 85, 0, 31, 139, 0, 31, 0, 139, 0, 166, 0, 827, 166, 826,
      0, 139, 142, 0, 827, 31, 139, 0, 31, 88, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31,
      58, 0, 31, 0, 139, 0, 166, 0, 827, 166, 826, 0, 139, 142, 0, 827, 31, 139, 0, 58, 61,
      0, 85, 0, 31, 115, 0, 31, 85, 0, 58, 61, 0, 85, 0, 31, 112, 0, 31, 85, 0, 58,
      61, 0, 85, 0, 31, 112, 0, 31, 85, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders5_valid : (orders5.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders6 : List (List ℕ × List ℕ) := [
  ([5, 7, 6, 6, 6, 4, 4], [0, 58, 61, 0, 85, 88, 112, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 31, 40,
      0, 139, 142, 0, 0, 166, 469, 0, 166, 0, 688, 0, 799, 1408, 808, 0, 607, 688, 1408, 0, 607,
      688, 799, 0, 166, 688, 0, 497, 473, 470, 469, 472, 496, 0, 688, 0, 799, 1408, 808, 0, 607, 688,
      1408, 0, 607, 688, 799, 0, 469, 472, 496, 0, 166, 688, 0, 31, 112, 0, 88, 0, 31, 40, 0,
      139, 142, 0, 0, 166, 469, 0, 166, 0, 856, 0, 799, 856, 1408, 0, 607, 1408, 616, 0, 607, 856,
      799, 0, 166, 856, 0, 497, 473, 470, 469, 472, 496, 0, 856, 0, 799, 856, 1408, 0, 607, 1408, 616,
      0, 607, 856, 799, 0, 469, 472, 496, 0, 166, 856, 0, 31, 85, 0, 85, 0, 31, 112, 0, 31,
      85, 0, 85, 88, 112, 0, 85, 88, 112, 0, 61, 64, 0, 112, 0, 31, 40, 0, 139, 142, 0,
      0, 166, 637, 0, 166, 0, 637, 640, 688, 0, 799, 1408, 808, 0, 166, 637, 0, 497, 641, 638, 637,
      640, 496, 0, 637, 640, 688, 0, 799, 1408, 808, 0, 637, 640, 496, 0, 166, 637, 0, 31, 112, 0,
      58, 64, 0, 88, 0, 31, 40, 0, 139, 142, 0, 0, 166, 826, 0, 166, 0, 826, 832, 856, 0,
      607, 1408, 616, 0, 166, 826, 0, 833, 473, 827, 826, 472, 832, 0, 826, 832, 856, 0, 607, 1408, 616,
      0, 826, 472, 832, 0, 166, 826, 0, 31, 85, 0, 58, 61, 0, 85, 0, 31, 112, 0, 31, 85,
      0, 58, 61, 0, 85, 88, 112, 0, 58, 61, 0, 85, 88, 112, 0]),
  ([5, 7, 6, 7, 4, 5, 4], [61, 0, 85, 0, 37, 115, 0, 31, 37, 0, 0, 139, 469, 0, 139, 166, 0, 139, 142, 0, 799,
      691, 0, 607, 691, 1405, 0, 1214, 139, 166, 0, 470, 166, 469, 0, 470, 139, 469, 0, 85, 0, 31,
      37, 0, 0, 139, 469, 0, 139, 166, 0, 139, 142, 0, 799, 859, 0, 607, 1405, 613, 0, 1214, 139,
      166, 0, 470, 166, 469, 0, 470, 139, 469, 0, 31, 85, 0, 58, 61, 0, 85, 0, 31, 37, 0,
      0, 139, 826, 0, 139, 166, 0, 827, 1214, 139, 166, 0, 470, 166, 826, 0, 827, 139, 826, 0, 31,
      85, 0]),
  ([5, 7, 6, 7, 5, 4, 4], [61, 0, 85, 0, 37, 112, 0, 31, 37, 0, 0, 139, 469, 0, 139, 142, 0, 166, 0, 799, 688,
      0, 607, 688, 1405, 0, 166, 799, 0, 1022, 139, 142, 0, 470, 470, 142, 469, 0, 139, 469, 0, 85,
      0, 31, 37, 0, 0, 139, 469, 0, 139, 142, 0, 166, 0, 799, 856, 0, 607, 1405, 613, 0, 166,
      799, 0, 1022, 139, 142, 0, 470, 470, 142, 469, 0, 139, 469, 0, 31, 85, 0, 58, 61, 0, 85,
      0, 31, 37, 0, 0, 139, 826, 0, 139, 142, 0, 827, 1022, 139, 142, 0, 470, 827, 142, 826, 0,
      139, 826, 0, 31, 85, 0]),
  ([5, 7, 7, 4, 6, 5, 4], [58, 0, 88, 0, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 472, 0, 1211,
      473, 112, 1210, 0, 1019, 34, 139, 0, 31, 139, 0, 31, 139, 0, 31, 34, 0, 0, 112, 166, 0,
      112, 166, 0, 112, 166, 0, 166, 472, 0, 1211, 473, 112, 1210, 0, 31, 34, 0, 1019, 31, 139, 0,
      34, 88, 0, 31, 34, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 472, 0, 1211, 473,
      112, 1210, 0, 58, 64, 0, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 640,
      0, 1211, 641, 112, 1210, 0, 1019, 34, 139, 0, 31, 139, 0, 31, 139, 0, 31, 34, 0, 0, 112,
      166, 0, 112, 166, 0, 112, 166, 0, 166, 640, 0, 1211, 641, 112, 1210, 0, 31, 34, 0, 1019, 31,
      139, 0]),
  ([5, 7, 7, 5, 5, 5, 4], [58, 0, 0, 85, 88, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0,
      1211, 1019, 115, 0, 1211, 827, 112, 0, 1019, 827, 112, 115, 139, 0, 34, 85, 0, 34, 0, 112, 115,
      139, 0, 31, 112, 0, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0,
      1211, 1019, 115, 0, 1211, 827, 112, 0, 1019, 827, 112, 115, 139, 0, 34, 0, 112, 115, 139, 0, 31,
      112, 0, 31, 0, 112, 115, 139, 0, 31, 112, 0, 31, 34, 0, 139, 0, 1211, 1019, 31, 34, 0,
      115, 0, 1211, 827, 31, 34, 0, 112, 0, 1019, 827, 31, 34, 0, 112, 115, 139, 0, 34, 88, 0,
      31, 34, 0, 139, 0, 1211, 1019, 34, 85, 0, 31, 34, 0, 115, 0, 1211, 827, 34, 85, 0, 31,
      34, 0, 112, 0, 1019, 827, 34, 85, 0, 31, 34, 0, 112, 115, 139, 0, 58, 0, 0, 0, 112,
      115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1211, 1019, 115, 0, 1211, 827, 112, 0,
      1019, 827, 112, 115, 139, 0, 34, 0, 112, 115, 139, 0, 31, 112, 0, 31, 0, 112, 115, 139, 0,
      31, 112, 0, 31, 34, 0, 139, 0, 1211, 1019, 31, 34, 0, 115, 0, 1211, 827, 31, 34, 0, 112,
      0, 1019, 827, 31, 34, 0, 112, 115, 139, 0, 31, 58, 0, 31, 0, 112, 115, 139, 0, 31, 112,
      0]),
  ([5, 7, 7, 5, 6, 4, 4], [58, 0, 88, 0, 0, 112, 0, 1019, 112, 0, 473, 827, 34, 112, 0, 31, 112, 0, 31, 34, 0,
      1019, 31, 34, 0, 112, 0, 473, 827, 31, 112, 0, 31, 112, 0, 34, 85, 0, 31, 34, 0, 112,
      0, 473, 827, 58, 64, 0, 0, 112, 0, 1019, 112, 0, 641, 827, 34, 112, 0, 31, 112, 0, 31,
      34, 0, 1019, 31, 34, 0, 112, 0, 641, 827, 31, 112, 0, 31, 112, 0]),
  ([5, 7, 7, 6, 4, 5, 4], [58, 0, 85, 0, 0, 115, 0, 0, 139, 469, 0, 139, 166, 0, 139, 142, 0, 607, 691, 0, 1402,
      1405, 1429, 0, 307, 6751, 7354, 0, 307, 523, 2362, 0, 139, 166, 0, 470, 1211, 166, 469, 0, 470, 139,
      469, 0, 827, 34, 115, 0, 31, 115, 0, 31, 34, 0, 0, 139, 469, 0, 139, 166, 0, 139, 142,
      0, 607, 691, 0, 799, 1402, 802, 0, 139, 166, 0, 470, 1211, 166, 469, 0, 470, 139, 469, 0, 31,
      115, 0, 31, 34, 0, 827, 31, 115, 0, 34, 85, 0, 31, 34, 0, 0, 139, 469, 0, 139, 166,
      0, 139, 142, 0, 607, 859, 0, 799, 859, 1402, 0, 139, 166, 0, 470, 1211, 166, 469, 0, 470, 139,
      469, 0, 58, 61, 0, 0, 115, 0, 0, 139, 637, 0, 139, 166, 0, 638, 139, 166, 0, 139, 142,
      0, 418, 499, 0, 1402, 1405, 1429, 0, 307, 6751, 7354, 0, 307, 715, 2362, 0, 1211, 166, 637, 0, 638,
      139, 637, 0, 827, 34, 115, 0, 31, 115, 0, 31, 34, 0, 0, 139, 637, 0, 139, 166, 0, 638,
      139, 166, 0, 139, 142, 0, 418, 499, 0, 799, 1402, 802, 0, 1211, 166, 637, 0, 638, 139, 637, 0,
      31, 115, 0, 31, 34, 0, 827, 31, 115, 0]),
  ([5, 7, 7, 6, 5, 4, 4], [58, 0, 85, 0, 0, 112, 0, 0, 139, 469, 0, 139, 142, 0, 166, 0, 607, 688, 0, 1402, 1405,
      1429, 0, 304, 6751, 7162, 0, 304, 523, 2362, 0, 166, 607, 0, 139, 142, 0, 470, 1019, 470, 142, 469,
      0, 139, 469, 0, 827, 34, 112, 0, 31, 112, 0, 31, 34, 0, 0, 139, 469, 0, 139, 142, 0,
      166, 0, 607, 688, 0, 799, 1402, 802, 0, 166, 607, 0, 139, 142, 0, 470, 1019, 470, 142, 469, 0,
      139, 469, 0, 31, 34, 0, 827, 31, 112, 0, 31, 112, 0, 34, 85, 0, 31, 34, 0, 0, 139,
      469, 0, 139, 142, 0, 166, 0, 607, 856, 0, 799, 856, 1402, 0, 166, 607, 0, 139, 142, 0, 470,
      1019, 470, 142, 469, 0, 139, 469, 0, 58, 61, 0, 0, 112, 0, 0, 139, 637, 0, 139, 142, 0,
      638, 139, 142, 0, 166, 0, 418, 496, 0, 1402, 1405, 1429, 0, 304, 6751, 7162, 0, 304, 715, 2362, 0,
      166, 418, 0, 1019, 638, 142, 637, 0, 139, 637, 0, 827, 34, 112, 0, 31, 112, 0, 31, 34, 0,
      0, 139, 637, 0, 139, 142, 0, 638, 139, 142, 0, 166, 0, 418, 496, 0, 799, 1402, 802, 0, 166,
      418, 0, 1019, 638, 142, 637, 0, 139, 637, 0, 31, 34, 0, 827, 31, 112, 0, 31, 112, 0]),
  ([5, 7, 7, 7, 4, 4, 4], [58, 61, 85, 0]),
  ([5, 7, 8, 4, 5, 5, 4], [57]),
  ([5, 7, 8, 4, 6, 4, 4], [57]),
  ([5, 7, 8, 5, 4, 5, 4], [57]),
  ([5, 7, 8, 5, 5, 4, 4], [57]),
  ([5, 7, 8, 6, 4, 4, 4], [57])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders6_valid : (orders6.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders7 : List (List ℕ × List ℕ) := [
  ([5, 8, 4, 6, 6, 5, 4], [61, 64, 0, 0, 112, 0, 139, 0, 0, 85, 166, 0, 85, 166, 0, 166, 496, 0, 1217, 1214, 497,
      85, 1216, 0, 1022, 112, 115, 0, 0, 85, 166, 0, 85, 166, 0, 166, 496, 0, 1217, 1214, 497, 85,
      1216, 0, 112, 0, 31, 139, 0, 31, 112, 0, 31, 112, 0, 31, 0, 139, 0, 0, 85, 166, 0,
      85, 166, 0, 166, 496, 0, 1217, 1214, 497, 85, 1216, 0, 1022, 31, 139, 0, 31, 0, 112, 115, 0,
      0, 85, 166, 0, 85, 166, 0, 166, 496, 0, 1217, 1214, 497, 85, 1216, 0, 31, 112, 0, 31, 112,
      0, 31, 112, 0]),
  ([5, 8, 4, 7, 5, 5, 4], [60]),
  ([5, 8, 4, 7, 6, 4, 4], [60]),
  ([5, 8, 5, 5, 6, 5, 4], [64, 0, 0, 0, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 112, 139, 0,
      112, 115, 0, 1217, 88, 139, 0, 88, 91, 0, 1217, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112,
      115, 0, 1217, 88, 91, 0, 1217, 85, 91, 115, 0, 85, 88, 112, 0, 85, 88, 112, 0, 88, 112,
      0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 0, 88, 112, 0, 85, 88, 112, 0, 40,
      88, 0, 31, 85, 0, 31, 112, 0, 31, 88, 0, 31, 0, 85, 88, 112, 0, 31, 85, 0, 31,
      88, 0, 31, 88, 0, 31, 0, 112, 139, 0, 112, 115, 0, 1217, 31, 112, 0, 31, 0, 88, 139,
      0, 88, 91, 0, 1217, 31, 88, 0, 31, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115,
      0, 1217, 88, 91, 0, 1217, 85, 91, 115, 0, 85, 88, 112, 0, 85, 88, 112, 0, 31, 0, 85,
      88, 112, 0, 31, 85, 0, 31, 0, 88, 112, 0, 85, 88, 112, 0, 31, 88, 0, 31, 0, 88,
      112, 0, 85, 88, 112, 0, 31, 88, 0, 31, 58, 0, 31, 0, 0, 85, 88, 112, 0, 85, 88,
      112, 0, 112, 115, 0, 1217, 88, 91, 0, 1217, 85, 91, 115, 0, 85, 88, 112, 0, 85, 88, 112,
      0, 31, 0, 85, 88, 112, 0, 31, 85, 0]),
  ([5, 8, 5, 6, 5, 5, 4], [61, 0, 0, 0, 85, 112, 0, 85, 139, 0, 85, 112, 0, 85, 139, 0, 112, 115, 0, 139, 0,
      1214, 1022, 0, 85, 139, 0, 85, 139, 0, 139, 0, 1214, 1022, 88, 91, 139, 0, 85, 91, 0, 1214,
      85, 88, 0, 1022, 85, 139, 0, 85, 115, 0, 85, 91, 0, 1214, 85, 112, 0, 85, 88, 0, 1022,
      85, 112, 0, 85, 139, 0, 0, 85, 112, 0, 85, 139, 0, 37, 85, 0, 31, 85, 0, 31, 112,
      0, 31, 0, 85, 139, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31, 0, 112,
      115, 0, 139, 0, 1214, 1022, 31, 112, 0, 31, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 1214,
      1022, 88, 91, 139, 0, 85, 91, 0, 1214, 85, 88, 0, 1022, 85, 139, 0, 31, 0, 85, 139, 0,
      31, 85, 0, 31, 0, 85, 115, 0, 85, 91, 0, 1214, 31, 85, 0, 31, 0, 85, 112, 0, 85,
      88, 0, 1022, 31, 85, 0, 31, 0, 85, 112, 0, 85, 139, 0, 31, 85, 0, 31, 58, 0, 31,
      0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 1214, 1022, 88, 91, 139, 0, 85, 91, 0, 1214, 85,
      88, 0, 1022, 85, 139, 0, 31, 0, 85, 139, 0, 31, 85, 0]),
  ([5, 8, 5, 6, 6, 4, 4], [61, 64, 0, 0, 112, 0, 88, 0, 1022, 85, 88, 0, 497, 85, 112, 0, 85, 88, 0, 497, 112,
      0, 31, 88, 0, 31, 85, 0, 31, 112, 0, 31, 0, 88, 0, 1022, 85, 88, 0, 497, 31, 88,
      0, 31, 0, 85, 112, 0, 85, 88, 0, 497, 31, 85, 0, 31, 112, 0, 31, 112, 0]),
  ([5, 8, 5, 7, 4, 5, 4], [60]),
  ([5, 8, 5, 7, 5, 4, 4], [60]),
  ([5, 8, 6, 4, 6, 5, 4], [58, 64, 0, 0, 88, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 1217, 166, 472, 0, 1211, 473,
      112, 1210, 0, 1019, 88, 91, 0, 0, 112, 166, 0, 112, 166, 0, 1217, 166, 472, 0, 1211, 473, 112,
      1210, 0, 88, 0, 31, 139, 0, 31, 88, 0, 31, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0,
      1217, 166, 472, 0, 1211, 473, 112, 1210, 0, 1019, 31, 139, 0, 31, 88, 0, 31, 0, 88, 91, 0,
      0, 112, 166, 0, 112, 166, 0, 1217, 166, 472, 0, 1211, 473, 112, 1210, 0, 31, 88, 0, 31, 88,
      0, 31, 88, 0]),
  ([5, 8, 6, 5, 5, 5, 4], [58, 0, 0, 0, 85, 88, 0, 112, 115, 139, 0, 85, 88, 0, 112, 115, 139, 0, 0, 112, 115,
      139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1211, 1019, 115, 0, 1211, 827, 112, 0, 1019,
      827, 112, 115, 139, 0, 88, 91, 0, 139, 0, 1211, 1019, 85, 91, 0, 115, 0, 1211, 827, 85, 88,
      0, 112, 0, 1019, 827, 85, 88, 0, 112, 115, 139, 0, 0, 85, 88, 0, 112, 115, 139, 0, 34,
      85, 0, 31, 112, 0, 31, 0, 112, 115, 139, 0, 31, 112, 0, 31, 88, 0, 31, 85, 0, 31,
      85, 0, 31, 85, 0, 31, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139,
      0, 1211, 1019, 115, 0, 1211, 827, 112, 0, 1019, 827, 112, 115, 139, 0, 31, 0, 112, 115, 139, 0,
      31, 112, 0, 31, 0, 88, 91, 0, 139, 0, 1211, 1019, 31, 88, 0, 31, 0, 85, 91, 0, 115,
      0, 1211, 827, 31, 85, 0, 31, 0, 85, 88, 0, 112, 0, 1019, 827, 31, 85, 0, 31, 0, 85,
      88, 0, 112, 115, 139, 0, 31, 85, 0, 31, 58, 0, 31, 0, 0, 112, 115, 139, 0, 112, 115,
      139, 0, 112, 115, 139, 0, 139, 0, 1211, 1019, 115, 0, 1211, 827, 112, 0, 1019, 827, 112, 115, 139,
      0, 31, 0, 112, 115, 139, 0, 31, 112, 0]),
  ([5, 8, 6, 5, 6, 4, 4], [58, 64, 0, 0, 88, 0, 112, 0, 1019, 112, 0, 473, 827, 85, 88, 0, 112, 0, 473, 827, 88,
      0, 31, 112, 0, 31, 85, 0, 31, 0, 112, 0, 1019, 112, 0, 473, 827, 31, 112, 0, 31, 88,
      0, 31, 0, 85, 88, 0, 112, 0, 473, 827, 31, 85, 0, 31, 88, 0, 31, 88, 0]),
  ([5, 8, 6, 6, 4, 5, 4], [58, 61, 0, 0, 85, 0, 115, 0, 0, 139, 469, 0, 139, 166, 0, 139, 142, 0, 1402, 1405, 0,
      277, 1402, 1405, 0, 277, 691, 0, 277, 523, 0, 277, 523, 0, 1214, 1211, 166, 469, 0, 470, 139, 469,
      0, 827, 85, 91, 0, 0, 139, 469, 0, 139, 166, 0, 139, 142, 0, 1402, 1405, 0, 277, 1402, 1405,
      0, 277, 859, 0, 277, 523, 0, 277, 523, 0, 1214, 1211, 166, 469, 0, 470, 139, 469, 0, 85, 0,
      31, 115, 0, 31, 85, 0, 31, 0, 115, 0, 0, 139, 469, 0, 139, 166, 0, 139, 142, 0, 607,
      1405, 0, 607, 691, 1405, 0, 1214, 1211, 166, 469, 0, 470, 139, 469, 0, 827, 31, 115, 0, 31, 0,
      85, 91, 0, 0, 139, 469, 0, 139, 166, 0, 139, 142, 0, 799, 1402, 0, 799, 859, 1402, 0, 1214,
      1211, 166, 469, 0, 470, 139, 469, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0]),
  ([5, 8, 6, 6, 5, 4, 4], [58, 61, 0, 0, 85, 0, 112, 0, 0, 139, 469, 0, 139, 142, 0, 166, 0, 1402, 1405, 0, 277,
      1402, 1405, 0, 277, 688, 0, 277, 523, 0, 277, 523, 0, 166, 1210, 0, 277, 688, 0, 277, 523, 0,
      277, 523, 0, 1022, 1019, 470, 142, 469, 0, 139, 469, 0, 827, 85, 88, 0, 0, 139, 469, 0, 139,
      142, 0, 166, 0, 1402, 1405, 0, 277, 1402, 1405, 0, 277, 856, 0, 277, 523, 0, 277, 523, 0, 166,
      1210, 0, 277, 856, 0, 277, 523, 0, 277, 523, 0, 1022, 1019, 470, 142, 469, 0, 139, 469, 0, 85,
      0, 31, 112, 0, 31, 85, 0, 31, 0, 112, 0, 0, 139, 469, 0, 139, 142, 0, 166, 0, 607,
      1405, 0, 607, 688, 1405, 0, 166, 607, 0, 1022, 1019, 470, 142, 469, 0, 139, 469, 0, 827, 31, 112,
      0, 31, 0, 85, 88, 0, 0, 139, 469, 0, 139, 142, 0, 166, 0, 799, 1402, 0, 799, 856, 1402,
      0, 166, 799, 0, 1022, 1019, 470, 142, 469, 0, 139, 469, 0, 31, 85, 0, 31, 85, 0, 31, 85,
      0, 31, 85, 0]),
  ([5, 8, 6, 7, 4, 4, 4], [60]),
  ([5, 8, 7, 4, 5, 5, 4], [57]),
  ([5, 8, 7, 4, 6, 4, 4], [57]),
  ([5, 8, 7, 5, 4, 5, 4], [57]),
  ([5, 8, 7, 5, 5, 4, 4], [57]),
  ([5, 8, 7, 6, 4, 4, 4], [57]),
  ([5, 8, 8, 4, 4, 5, 4], [57]),
  ([5, 8, 8, 4, 5, 4, 4], [57]),
  ([5, 8, 8, 5, 4, 4, 4], [57]),
  ([5, 9, 4, 5, 6, 5, 4], [63]),
  ([5, 9, 4, 6, 5, 5, 4], [60]),
  ([5, 9, 4, 6, 6, 4, 4], [60]),
  ([5, 9, 4, 7, 4, 5, 4], [60]),
  ([5, 9, 4, 7, 5, 4, 4], [60]),
  ([5, 9, 5, 4, 6, 5, 4], [63])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders7_valid : (orders7.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders8 : List (List ℕ × List ℕ) := [
  ([5, 9, 5, 5, 5, 5, 4], [31, 58, 0, 31, 0, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0,
      85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139,
      0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 112, 115, 139, 0,
      112, 115, 139, 0, 112, 115, 139, 0, 1112, 920, 896, 112, 115, 139, 0, 0, 88, 91, 139, 0, 88,
      91, 139, 0, 1112, 88, 91, 139, 0, 728, 704, 88, 91, 139, 0, 0, 85, 91, 115, 0, 85, 91,
      115, 0, 920, 728, 85, 91, 115, 0, 680, 85, 91, 115, 0, 0, 85, 88, 112, 0, 85, 88, 112,
      0, 896, 704, 680, 85, 88, 112, 0, 85, 88, 112, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115,
      139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 31, 0, 0, 85,
      139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0,
      85, 139, 0, 31, 0, 85, 139, 0, 31, 85, 0]),
  ([5, 9, 5, 5, 6, 4, 4], [63]),
  ([5, 9, 5, 6, 4, 5, 4], [60]),
  ([5, 9, 5, 6, 5, 4, 4], [60]),
  ([5, 9, 5, 7, 4, 4, 4], [60]),
  ([5, 9, 6, 4, 5, 5, 4], [57]),
  ([5, 9, 6, 4, 6, 4, 4], [57]),
  ([5, 9, 6, 5, 4, 5, 4], [57]),
  ([5, 9, 6, 5, 5, 4, 4], [57]),
  ([5, 9, 6, 6, 4, 4, 4], [57]),
  ([5, 9, 7, 4, 4, 5, 4], [57]),
  ([5, 9, 7, 4, 5, 4, 4], [57]),
  ([5, 9, 7, 5, 4, 4, 4], [57]),
  ([5, 9, 8, 4, 4, 4, 4], [57]),
  ([6, 4, 6, 7, 6, 5, 4], [0, 85, 112, 0, 85, 88, 0, 139, 0, 61, 0, 166, 0, 277, 304, 856, 0, 277, 280, 304, 0,
      715, 1429, 1456, 0, 166, 277, 0, 58, 166, 0, 61, 139, 0, 37, 85, 0, 34, 37, 85, 0, 37,
      112, 0, 37, 40, 0, 139, 0, 61, 0, 166, 0, 802, 808, 688, 0, 613, 616, 688, 0, 331, 1381,
      1456, 0, 166, 802, 0, 58, 166, 0, 61, 139, 0, 0, 85, 88, 0, 139, 0, 61, 0, 166, 0,
      802, 808, 856, 0, 277, 280, 0, 715, 1429, 1456, 0, 277, 331, 1456, 0, 166, 802, 0, 58, 166, 0,
      61, 139, 0, 34, 37, 85, 0, 37, 40, 0, 139, 0, 61, 0, 166, 0, 802, 808, 856, 0, 613,
      616, 0, 613, 715, 1456, 0, 331, 1381, 1456, 0, 166, 802, 0, 58, 166, 0, 61, 139, 0, 34, 40,
      88, 0, 34, 37, 85, 0, 34, 37, 85, 0, 34, 37, 85, 0, 37, 85, 0, 34, 37, 85, 0,
      37, 85, 0, 34, 37, 85, 0, 37, 85, 0, 34, 37, 85, 0]),
  ([6, 4, 7, 6, 6, 5, 4], [0, 85, 88, 0, 112, 0, 139, 0, 58, 0, 166, 0, 277, 280, 688, 0, 277, 280, 304, 0, 907,
      1429, 1432, 0, 166, 277, 0, 58, 166, 0, 58, 139, 0, 112, 115, 0, 58, 0, 166, 0, 277, 280,
      688, 0, 277, 280, 304, 0, 1075, 1429, 1432, 0, 166, 277, 0, 58, 166, 0, 34, 85, 0, 34, 112,
      0, 0, 112, 0, 139, 0, 58, 0, 166, 0, 613, 616, 688, 0, 304, 0, 907, 1429, 1432, 0, 304,
      1378, 1432, 0, 304, 1378, 1429, 0, 166, 613, 0, 58, 166, 0, 58, 139, 0, 112, 115, 0, 58, 0,
      166, 0, 613, 616, 688, 0, 304, 0, 1075, 1429, 1432, 0, 304, 1378, 1432, 0, 304, 1378, 1429, 0, 166,
      613, 0, 58, 166, 0, 34, 112, 0, 37, 40, 112, 0, 34, 40, 0, 139, 0, 58, 0, 166, 0,
      802, 616, 688, 0, 802, 808, 0, 802, 907, 1432, 0, 331, 1378, 1432, 0, 166, 802, 0, 58, 166, 0,
      58, 139, 0, 34, 37, 0, 112, 115, 0, 58, 0, 166, 0, 613, 994, 688, 0, 994, 997, 0, 994,
      1075, 1429, 0, 304, 1378, 1429, 0, 166, 613, 0, 58, 166, 0, 34, 112, 0, 34, 112, 0, 34, 88,
      0, 34, 40, 0, 139, 0, 58, 0, 166, 0, 802, 616, 856, 0, 802, 808, 856, 0, 331, 1378, 1432,
      0, 166, 802, 0, 58, 166, 0, 58, 139, 0, 34, 85, 0, 34, 37, 0, 112, 115, 0, 58, 0,
      166, 0, 613, 994, 1045, 0, 994, 997, 1045, 0, 304, 1378, 1429, 0, 166, 613, 0, 58, 166, 0, 34,
      85, 0, 34, 112, 0, 34, 85, 0, 34, 112, 0]),
  ([6, 4, 7, 7, 5, 5, 4], [85, 0, 37, 0, 112, 115, 0, 0, 58, 139, 0, 139, 0, 166, 613, 0, 139, 613, 0, 61, 139,
      0, 58, 139, 0, 58, 61, 0, 166, 613, 0, 58, 61, 0, 139, 613, 0, 58, 139, 0, 34, 37,
      0, 0, 58, 139, 0, 139, 0, 166, 802, 0, 139, 802, 0, 61, 139, 0, 58, 139, 0, 58, 61,
      0, 166, 802, 0, 58, 61, 0, 139, 802, 0, 58, 139, 0, 34, 85, 0, 34, 37, 0, 0, 58,
      139, 0, 139, 0, 166, 802, 0, 139, 802, 0, 61, 139, 0, 58, 139, 0, 58, 61, 0, 166, 802,
      0, 58, 61, 0, 139, 802, 0, 58, 139, 0]),
  ([6, 4, 7, 7, 6, 4, 4], [85, 0, 37, 112, 0, 34, 37, 0, 0, 1046, 139, 142, 0, 802, 688, 0, 166, 802, 0, 166, 613,
      0, 61, 139, 0, 58, 139, 0, 58, 61, 0, 802, 688, 0, 166, 802, 0, 166, 613, 0, 58, 142,
      0, 58, 139, 0, 34, 85, 0, 34, 37, 0, 0, 1046, 139, 142, 0, 802, 856, 0, 166, 802, 0,
      166, 613, 0, 61, 139, 0, 58, 139, 0, 58, 61, 0, 802, 856, 0, 166, 802, 0, 166, 613, 0,
      58, 142, 0, 58, 139, 0]),
  ([6, 4, 8, 5, 6, 5, 4], [34, 88, 0, 34, 0, 0, 58, 112, 0, 112, 139, 0, 112, 115, 0, 166, 616, 0, 112, 139, 0,
      58, 112, 0, 58, 139, 0, 58, 0, 112, 115, 0, 166, 616, 0, 58, 112, 0, 58, 112, 0, 58,
      112, 0, 34, 40, 0, 112, 139, 0, 58, 112, 0]),
  ([6, 4, 8, 6, 5, 5, 4], [34, 85, 0, 34, 0, 0, 58, 112, 0, 112, 115, 0, 139, 0, 166, 613, 0, 139, 613, 0, 112,
      115, 0, 58, 139, 0, 58, 0, 139, 0, 166, 613, 0, 139, 613, 0, 58, 139, 0, 58, 115, 0,
      58, 112, 0, 58, 112, 0, 34, 37, 0, 112, 115, 0, 58, 139, 0]),
  ([6, 4, 8, 6, 6, 4, 4], [34, 85, 0, 34, 0, 112, 0, 58, 0, 139, 142, 0, 613, 616, 688, 0, 166, 0, 304, 1378, 1429,
      0, 166, 304, 0, 58, 139, 0, 58, 112, 0, 34, 112, 0]),
  ([6, 4, 8, 7, 4, 5, 4], [84]),
  ([6, 4, 8, 7, 5, 4, 4], [84]),
  ([6, 5, 5, 7, 6, 5, 4], [0, 112, 0, 0, 61, 88, 0, 85, 139, 0, 61, 139, 0, 64, 88, 0, 58, 61, 85, 0, 61,
      85, 0, 58, 61, 85, 0, 61, 88, 0, 61, 88, 0, 61, 85, 0, 61, 85, 0, 58, 61, 85,
      0, 37, 112, 0, 37, 40, 0, 85, 139, 0, 37, 112, 0, 37, 40, 0, 61, 139, 0, 0, 0,
      61, 88, 0, 85, 139, 0, 61, 139, 0, 64, 88, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61,
      85, 0, 61, 88, 0, 61, 88, 0, 37, 40, 0, 85, 139, 0, 37, 40, 0, 61, 139, 0, 40,
      0, 64, 88, 0, 58, 61, 85, 0, 31, 34, 0, 58, 61, 85, 0, 37, 0, 61, 85, 0, 58,
      61, 85, 0, 31, 34, 0, 58, 61, 85, 0, 37, 40, 0, 61, 88, 0, 37, 40, 0, 61, 88,
      0, 37, 0, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 37, 0, 61, 85, 0, 58, 61, 85,
      0, 31, 34, 0, 58, 61, 85, 0, 37, 112, 0, 37, 40, 0, 61, 88, 0, 37, 112, 0, 37,
      40, 0, 61, 88, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders8_valid : (orders8.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders9 : List (List ℕ × List ℕ) := [
  ([6, 5, 6, 6, 6, 5, 4], [0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 64, 139, 0, 58, 61, 0, 166, 0, 0,
      689, 277, 280, 304, 688, 0, 305, 281, 278, 277, 280, 304, 688, 0, 277, 280, 304, 688, 0, 166, 0,
      277, 280, 304, 688, 0, 166, 277, 0, 61, 112, 0, 58, 61, 0, 166, 0, 0, 689, 277, 280, 304,
      688, 0, 305, 281, 278, 277, 280, 304, 688, 0, 277, 280, 304, 688, 0, 166, 0, 277, 280, 304, 688,
      0, 166, 277, 0, 88, 0, 64, 139, 0, 58, 61, 0, 166, 0, 0, 857, 277, 280, 304, 856, 0,
      305, 281, 278, 277, 280, 304, 856, 0, 277, 280, 304, 856, 0, 166, 0, 277, 280, 304, 856, 0, 166,
      277, 0, 58, 85, 0, 58, 61, 0, 166, 0, 0, 1046, 277, 280, 304, 1045, 0, 305, 281, 278, 277,
      280, 304, 1045, 0, 277, 280, 304, 1045, 0, 166, 0, 277, 280, 304, 1045, 0, 166, 277, 0, 85, 0,
      61, 112, 0, 58, 61, 0, 166, 0, 0, 1046, 277, 280, 304, 1045, 0, 305, 281, 278, 277, 280, 304,
      1045, 0, 277, 280, 304, 1045, 0, 166, 0, 277, 280, 304, 1045, 0, 166, 277, 0, 58, 85, 0, 58,
      61, 0, 166, 0, 0, 1046, 277, 280, 304, 1045, 0, 305, 281, 278, 277, 280, 304, 1045, 0, 277, 280,
      304, 1045, 0, 166, 0, 277, 280, 304, 1045, 0, 166, 277, 0, 85, 88, 112, 0, 85, 88, 112, 0,
      0, 85, 88, 112, 0, 34, 112, 0, 37, 40, 112, 0, 34, 40, 88, 0, 34, 37, 85, 0, 34,
      112, 0, 34, 112, 0, 0, 112, 0, 64, 139, 0, 58, 61, 0, 166, 0, 0, 689, 613, 616, 304,
      688, 0, 305, 617, 614, 613, 616, 304, 688, 0, 613, 616, 304, 688, 0, 166, 0, 613, 616, 304, 688,
      0, 166, 613, 0, 61, 112, 0, 58, 61, 0, 166, 0, 0, 689, 613, 616, 304, 688, 0, 305, 617,
      614, 613, 616, 304, 688, 0, 613, 616, 304, 688, 0, 166, 0, 613, 616, 304, 688, 0, 166, 613, 0,
      37, 40, 112, 0, 37, 40, 112, 0, 40, 0, 64, 139, 0, 58, 61, 0, 166, 0, 0, 689, 802,
      616, 808, 688, 0, 809, 617, 803, 802, 616, 808, 688, 0, 802, 616, 808, 688, 0, 166, 0, 802, 616,
      808, 688, 0, 166, 802, 0, 31, 34, 0, 58, 61, 0, 166, 0, 0, 689, 802, 994, 997, 688, 0,
      998, 995, 803, 802, 994, 997, 688, 0, 802, 994, 997, 688, 0, 166, 0, 802, 994, 997, 688, 0, 166,
      802, 0, 37, 0, 61, 112, 0, 58, 61, 0, 166, 0, 0, 689, 613, 994, 997, 688, 0, 998, 995,
      614, 613, 994, 997, 688, 0, 613, 994, 997, 688, 0, 166, 0, 613, 994, 997, 688, 0, 166, 613, 0,
      31, 34, 0, 58, 61, 0, 166, 0, 0, 689, 802, 994, 997, 688, 0, 998, 995, 803, 802, 994, 997,
      688, 0, 802, 994, 997, 688, 0, 166, 0, 802, 994, 997, 688, 0, 166, 802, 0, 37, 40, 112, 0,
      37, 40, 112, 0, 0, 88, 0, 64, 139, 0, 58, 61, 0, 166, 0, 0, 857, 802, 280, 808, 856,
      0, 809, 281, 803, 802, 280, 808, 856, 0, 802, 280, 808, 856, 0, 166, 0, 802, 280, 808, 856, 0,
      166, 802, 0, 58, 85, 0, 58, 61, 0, 166, 0, 0, 1046, 802, 280, 808, 1045, 0, 809, 281, 803,
      802, 280, 808, 1045, 0, 802, 280, 808, 1045, 0, 166, 0, 802, 280, 808, 1045, 0, 166, 802, 0, 34,
      40, 88, 0, 40, 0, 64, 139, 0, 58, 61, 0, 166, 0, 0, 857, 802, 616, 808, 856, 0, 809,
      617, 803, 802, 616, 808, 856, 0, 802, 616, 808, 856, 0, 166, 0, 802, 616, 808, 856, 0, 166, 802,
      0, 31, 34, 0, 58, 61, 0, 166, 0, 0, 857, 802, 994, 997, 856, 0, 998, 995, 803, 802, 994,
      997, 856, 0, 802, 994, 997, 856, 0, 166, 0, 802, 994, 997, 856, 0, 166, 802, 0, 34, 40, 88,
      0, 34, 0, 58, 85, 0, 58, 61, 0, 166, 0, 0, 1046, 802, 994, 997, 1045, 0, 998, 995, 803,
      802, 994, 997, 1045, 0, 802, 994, 997, 1045, 0, 166, 0, 802, 994, 997, 1045, 0, 166, 802, 0, 31,
      34, 0, 58, 61, 0, 166, 0, 0, 1046, 802, 994, 997, 1045, 0, 998, 995, 803, 802, 994, 997, 1045,
      0, 802, 994, 997, 1045, 0, 166, 0, 802, 994, 997, 1045, 0, 166, 802, 0, 34, 40, 88, 0, 34,
      40, 88, 0, 0, 85, 0, 61, 112, 0, 58, 61, 0, 166, 0, 0, 1046, 277, 994, 997, 1045, 0,
      998, 995, 278, 277, 994, 997, 1045, 0, 277, 994, 997, 1045, 0, 166, 0, 277, 994, 997, 1045, 0, 166,
      277, 0, 58, 85, 0, 58, 61, 0, 166, 0, 0, 1046, 277, 994, 997, 1045, 0, 998, 995, 278, 277,
      994, 997, 1045, 0, 277, 994, 997, 1045, 0, 166, 0, 277, 994, 997, 1045, 0, 166, 277, 0, 34, 37,
      85, 0, 37, 0, 61, 112, 0, 58, 61, 0, 166, 0, 0, 1046, 613, 994, 997, 1045, 0, 998, 995,
      614, 613, 994, 997, 1045, 0, 613, 994, 997, 1045, 0, 166, 0, 613, 994, 997, 1045, 0, 166, 613, 0,
      31, 34, 0, 58, 61, 0, 166, 0, 0, 1046, 802, 994, 997, 1045, 0, 998, 995, 803, 802, 994, 997,
      1045, 0, 802, 994, 997, 1045, 0, 166, 0, 802, 994, 997, 1045, 0, 166, 802, 0, 34, 0, 58, 85,
      0, 58, 61, 0, 166, 0, 0, 1046, 802, 994, 997, 1045, 0, 998, 995, 803, 802, 994, 997, 1045, 0,
      802, 994, 997, 1045, 0, 166, 0, 802, 994, 997, 1045, 0, 166, 802, 0, 31, 34, 0, 58, 61, 0,
      166, 0, 0, 1046, 802, 994, 997, 1045, 0, 998, 995, 803, 802, 994, 997, 1045, 0, 802, 994, 997, 1045,
      0, 166, 0, 802, 994, 997, 1045, 0, 166, 802, 0, 34, 37, 85, 0, 34, 37, 85, 0, 34, 37,
      85, 0, 0, 85, 88, 112, 0, 34, 112, 0, 37, 40, 112, 0, 34, 40, 88, 0, 34, 37, 85,
      0, 34, 112, 0, 34, 112, 0, 0, 85, 88, 112, 0, 34, 112, 0, 37, 40, 112, 0, 34, 40,
      88, 0, 34, 37, 85, 0, 34, 112, 0, 34, 112, 0]),
  ([6, 5, 6, 7, 5, 5, 4], [0, 85, 0, 61, 112, 0, 61, 0, 139, 0, 166, 0, 278, 166, 277, 0, 139, 142, 0, 278, 58,
      139, 0, 85, 0, 61, 0, 139, 0, 166, 0, 278, 166, 277, 0, 139, 142, 0, 278, 58, 139, 0,
      58, 85, 0, 58, 139, 0, 37, 85, 0, 34, 37, 85, 0, 37, 0, 61, 112, 0, 61, 0, 139,
      0, 166, 0, 614, 166, 613, 0, 139, 142, 0, 614, 58, 139, 0, 37, 0, 61, 0, 139, 0, 166,
      0, 803, 166, 802, 0, 139, 142, 0, 803, 58, 139, 0, 31, 34, 0, 58, 139, 0, 0, 85, 0,
      61, 0, 139, 0, 166, 0, 803, 166, 802, 0, 139, 142, 0, 803, 58, 139, 0, 58, 85, 0, 58,
      139, 0, 34, 37, 85, 0, 37, 0, 61, 0, 139, 0, 166, 0, 803, 166, 802, 0, 139, 142, 0,
      803, 58, 139, 0, 31, 34, 0, 58, 139, 0, 34, 0, 58, 85, 0, 58, 139, 0, 31, 34, 0,
      58, 139, 0, 34, 37, 85, 0, 34, 37, 85, 0, 34, 37, 85, 0, 37, 85, 0, 34, 37, 85,
      0, 37, 85, 0, 34, 37, 85, 0, 37, 85, 0, 34, 37, 85, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders9_valid : (orders9.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders10 : List (List ℕ × List ℕ) := [
  ([6, 5, 6, 7, 6, 4, 4], [0, 85, 112, 0, 85, 88, 0, 61, 64, 0, 139, 142, 0, 0, 857, 166, 277, 0, 305, 166, 0,
      277, 280, 304, 0, 637, 1432, 1456, 0, 166, 277, 0, 278, 277, 304, 856, 0, 277, 280, 304, 0, 637,
      1432, 1456, 0, 277, 304, 856, 0, 166, 277, 0, 37, 85, 0, 34, 37, 85, 0, 37, 112, 0, 37,
      40, 0, 61, 64, 0, 139, 142, 0, 0, 689, 166, 802, 0, 809, 166, 0, 613, 616, 688, 0, 253,
      1384, 1456, 0, 166, 613, 0, 803, 802, 808, 688, 0, 613, 616, 688, 0, 253, 1384, 1456, 0, 802, 808,
      688, 0, 166, 613, 0, 0, 85, 88, 0, 61, 64, 0, 139, 142, 0, 0, 857, 166, 802, 0, 809,
      166, 0, 277, 280, 0, 637, 1432, 1456, 0, 253, 280, 1456, 0, 166, 277, 0, 803, 802, 808, 856, 0,
      277, 280, 0, 637, 1432, 1456, 0, 253, 280, 1456, 0, 802, 808, 856, 0, 166, 277, 0, 34, 37, 85,
      0, 37, 40, 0, 61, 64, 0, 139, 142, 0, 0, 857, 166, 802, 0, 809, 166, 0, 613, 616, 0,
      613, 640, 1456, 0, 253, 1384, 1456, 0, 166, 613, 0, 803, 802, 808, 856, 0, 613, 616, 0, 613, 640,
      1456, 0, 253, 1384, 1456, 0, 802, 808, 856, 0, 166, 613, 0, 34, 40, 88, 0, 34, 37, 85, 0,
      34, 37, 85, 0, 34, 37, 85, 0, 37, 85, 0, 34, 37, 85, 0, 37, 85, 0, 34, 37, 85,
      0, 37, 85, 0, 34, 37, 85, 0]),
  ([6, 5, 7, 5, 6, 5, 4], [0, 88, 0, 0, 58, 112, 0, 112, 139, 0, 112, 115, 0, 166, 0, 281, 166, 280, 0, 64, 112,
      0, 58, 112, 0, 58, 139, 0, 58, 0, 112, 115, 0, 166, 0, 281, 166, 280, 0, 58, 112, 0,
      58, 112, 0, 58, 112, 0, 58, 85, 0, 58, 0, 112, 115, 0, 166, 0, 281, 166, 280, 0, 58,
      112, 0, 34, 88, 0, 34, 40, 0, 112, 139, 0, 112, 115, 0, 166, 0, 617, 166, 616, 0, 0,
      0, 58, 112, 0, 112, 139, 0, 112, 115, 0, 166, 0, 617, 166, 616, 0, 64, 112, 0, 58, 112,
      0, 58, 139, 0, 58, 0, 112, 115, 0, 166, 0, 617, 166, 616, 0, 58, 112, 0, 58, 112, 0,
      58, 112, 0, 34, 40, 0, 112, 139, 0, 112, 115, 0, 166, 0, 617, 166, 616, 0, 40, 0, 64,
      112, 0, 58, 112, 0, 31, 34, 0, 58, 112, 0, 34, 40, 0, 58, 139, 0, 34, 0, 58, 0,
      112, 115, 0, 166, 0, 995, 166, 994, 0, 58, 112, 0, 31, 34, 0, 58, 112, 0, 34, 40, 0,
      58, 112, 0, 34, 40, 0, 58, 112, 0, 34, 88, 0, 34, 40, 0, 58, 139, 0, 34, 0, 58,
      85, 0, 58, 0, 112, 115, 0, 166, 0, 995, 166, 994, 0, 58, 112, 0, 34, 0, 58, 0, 112,
      115, 0, 166, 0, 995, 166, 994, 0, 58, 112, 0, 31, 34, 0, 58, 112, 0, 34, 88, 0, 34,
      40, 0, 58, 112, 0, 34, 88, 0, 34, 40, 0, 58, 112, 0]),
  ([6, 5, 7, 6, 5, 5, 4], [0, 85, 0, 0, 58, 112, 0, 112, 115, 0, 139, 0, 166, 0, 278, 166, 277, 0, 139, 142, 0,
      278, 61, 112, 0, 58, 139, 0, 58, 0, 139, 0, 166, 0, 278, 166, 277, 0, 139, 142, 0, 278,
      58, 139, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 58, 85, 0, 58, 0, 139, 0, 166, 0,
      278, 166, 277, 0, 139, 142, 0, 278, 58, 139, 0, 34, 85, 0, 34, 37, 0, 112, 115, 0, 139,
      0, 166, 0, 614, 166, 613, 0, 139, 142, 0, 614, 0, 0, 58, 112, 0, 112, 115, 0, 139, 0,
      166, 0, 614, 166, 613, 0, 139, 142, 0, 614, 61, 112, 0, 58, 139, 0, 58, 0, 139, 0, 166,
      0, 614, 166, 613, 0, 139, 142, 0, 614, 58, 139, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0,
      34, 37, 0, 112, 115, 0, 139, 0, 166, 0, 614, 166, 613, 0, 139, 142, 0, 614, 37, 0, 61,
      112, 0, 58, 139, 0, 31, 34, 0, 58, 139, 0, 34, 0, 58, 0, 139, 0, 166, 0, 803, 166,
      802, 0, 139, 142, 0, 803, 58, 139, 0, 31, 34, 0, 58, 139, 0, 34, 37, 0, 58, 115, 0,
      34, 37, 0, 58, 112, 0, 34, 37, 0, 58, 112, 0, 34, 0, 58, 85, 0, 58, 0, 139, 0,
      166, 0, 803, 166, 802, 0, 139, 142, 0, 803, 58, 139, 0, 34, 0, 58, 0, 139, 0, 166, 0,
      803, 166, 802, 0, 139, 142, 0, 803, 58, 139, 0, 31, 34, 0, 58, 139, 0, 34, 85, 0, 34,
      37, 0, 58, 115, 0, 34, 85, 0, 34, 37, 0, 58, 112, 0, 34, 85, 0, 34, 37, 0, 58,
      112, 0]),
  ([6, 5, 7, 6, 6, 4, 4], [0, 85, 88, 0, 112, 0, 58, 64, 0, 139, 142, 0, 0, 689, 166, 277, 0, 166, 0, 277, 280,
      304, 0, 826, 1432, 832, 0, 166, 277, 0, 281, 278, 277, 280, 688, 0, 277, 280, 304, 0, 826, 1432,
      832, 0, 277, 280, 688, 0, 166, 277, 0, 58, 112, 0, 34, 85, 0, 34, 112, 0, 0, 112, 0,
      58, 64, 0, 139, 142, 0, 0, 689, 166, 613, 0, 166, 0, 304, 0, 826, 1432, 832, 0, 250, 304,
      1432, 0, 250, 304, 826, 0, 166, 304, 0, 617, 614, 613, 616, 688, 0, 304, 0, 826, 1432, 832, 0,
      250, 304, 1432, 0, 250, 304, 826, 0, 613, 616, 688, 0, 166, 304, 0, 58, 112, 0, 34, 112, 0,
      37, 40, 112, 0, 34, 40, 0, 58, 64, 0, 139, 142, 0, 0, 689, 166, 802, 0, 166, 0, 802,
      808, 0, 802, 832, 1432, 0, 250, 1384, 1432, 0, 166, 802, 0, 617, 803, 802, 616, 688, 0, 802, 808,
      0, 802, 832, 1432, 0, 250, 1384, 1432, 0, 802, 616, 688, 0, 166, 802, 0, 34, 37, 0, 58, 112,
      0, 34, 112, 0, 34, 112, 0, 34, 88, 0, 34, 40, 0, 58, 64, 0, 139, 142, 0, 0, 857,
      166, 802, 0, 166, 0, 802, 808, 856, 0, 250, 1384, 1432, 0, 166, 802, 0, 617, 803, 802, 616, 856,
      0, 802, 808, 856, 0, 250, 1384, 1432, 0, 802, 616, 856, 0, 166, 802, 0, 34, 85, 0, 34, 37,
      0, 58, 112, 0, 34, 85, 0, 34, 112, 0, 34, 85, 0, 34, 112, 0]),
  ([6, 5, 7, 7, 4, 5, 4], [85, 0, 37, 0, 61, 115, 0, 58, 61, 0, 0, 1238, 139, 613, 0, 139, 166, 0, 139, 142, 0,
      253, 1429, 0, 250, 307, 1429, 0, 139, 166, 0, 614, 166, 613, 0, 614, 139, 613, 0, 34, 37, 0,
      58, 61, 0, 0, 1238, 139, 802, 0, 139, 166, 0, 803, 139, 166, 0, 614, 166, 802, 0, 803, 139,
      802, 0, 34, 85, 0, 34, 37, 0, 58, 61, 0, 0, 1238, 139, 802, 0, 139, 166, 0, 803, 139,
      166, 0, 614, 166, 802, 0, 803, 139, 802, 0]),
  ([6, 5, 7, 7, 5, 4, 4], [85, 0, 37, 0, 61, 112, 0, 58, 61, 0, 0, 1046, 139, 613, 0, 139, 142, 0, 166, 0, 253,
      1429, 0, 250, 304, 1429, 0, 166, 253, 0, 139, 142, 0, 614, 614, 142, 613, 0, 139, 613, 0, 34,
      37, 0, 58, 61, 0, 0, 1046, 139, 802, 0, 139, 142, 0, 803, 139, 142, 0, 614, 803, 142, 802,
      0, 139, 802, 0, 34, 85, 0, 34, 37, 0, 58, 61, 0, 0, 1046, 139, 802, 0, 139, 142, 0,
      803, 139, 142, 0, 614, 803, 142, 802, 0, 139, 802, 0]),
  ([6, 5, 8, 4, 6, 5, 4], [34, 88, 0, 34, 0, 58, 0, 139, 0, 0, 1241, 112, 166, 0, 112, 166, 0, 166, 616, 0, 1187,
      617, 112, 1186, 0, 995, 58, 139, 0, 34, 40, 0, 58, 139, 0]),
  ([6, 5, 8, 5, 5, 5, 4], [34, 0, 58, 85, 0, 58, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139,
      0, 1187, 995, 115, 0, 1187, 803, 112, 0, 995, 803, 112, 115, 139, 0, 58, 0, 112, 115, 139, 0,
      58, 112, 0, 34, 0, 58, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139,
      0, 1187, 995, 115, 0, 1187, 803, 112, 0, 995, 803, 112, 115, 139, 0, 58, 0, 112, 115, 139, 0,
      58, 112, 0, 34, 0, 58, 0, 112, 115, 139, 0, 58, 112, 0, 31, 34, 0, 58, 112, 0]),
  ([6, 5, 8, 5, 6, 4, 4], [34, 88, 0, 34, 0, 58, 0, 112, 0, 995, 112, 0, 617, 803, 58, 112, 0, 34, 40, 0, 58,
      112, 0]),
  ([6, 5, 8, 6, 4, 5, 4], [34, 85, 0, 34, 0, 58, 0, 115, 0, 0, 1238, 139, 613, 0, 139, 166, 0, 139, 142, 0, 250,
      1429, 0, 250, 307, 1429, 0, 1187, 166, 613, 0, 614, 139, 613, 0, 803, 58, 115, 0, 34, 37, 0,
      58, 115, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders10_valid : (orders10.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders11 : List (List ℕ × List ℕ) := [
  ([6, 5, 8, 6, 5, 4, 4], [34, 85, 0, 34, 0, 58, 0, 112, 0, 0, 1046, 139, 613, 0, 139, 142, 0, 166, 0, 250, 1429,
      0, 250, 304, 1429, 0, 166, 250, 0, 995, 614, 142, 613, 0, 139, 613, 0, 803, 58, 112, 0, 34,
      37, 0, 58, 112, 0]),
  ([6, 5, 8, 7, 4, 4, 4], [84]),
  ([6, 6, 4, 7, 6, 5, 4], [0, 61, 112, 0, 61, 64, 0, 139, 0, 85, 0, 166, 0, 253, 304, 832, 0, 253, 256, 304, 0,
      523, 1405, 1456, 0, 166, 253, 0, 85, 166, 0, 85, 139, 0, 37, 112, 0, 37, 40, 0, 139, 0,
      85, 0, 166, 0, 799, 808, 496, 0, 421, 424, 496, 0, 331, 1381, 1456, 0, 166, 799, 0, 85, 166,
      0, 85, 139, 0, 37, 61, 0, 31, 37, 61, 0, 0, 61, 64, 0, 139, 0, 85, 0, 166, 0,
      799, 808, 832, 0, 253, 256, 0, 523, 1405, 1456, 0, 253, 331, 1456, 0, 166, 799, 0, 85, 166, 0,
      85, 139, 0, 37, 40, 0, 139, 0, 85, 0, 166, 0, 799, 808, 832, 0, 421, 424, 0, 421, 523,
      1456, 0, 331, 1381, 1456, 0, 166, 799, 0, 85, 166, 0, 85, 139, 0, 31, 37, 61, 0, 31, 40,
      64, 0, 31, 37, 61, 0, 31, 37, 61, 0, 31, 37, 61, 0, 37, 61, 0, 31, 37, 61, 0,
      37, 61, 0, 31, 37, 61, 0, 37, 61, 0, 31, 37, 61, 0]),
  ([6, 6, 5, 6, 6, 5, 4], [0, 0, 61, 64, 112, 0, 112, 0, 88, 139, 0, 85, 88, 0, 166, 0, 0, 497, 305, 253, 256,
      304, 496, 0, 257, 254, 253, 256, 304, 496, 0, 253, 256, 304, 496, 0, 166, 0, 253, 256, 304, 496,
      0, 166, 253, 0, 85, 112, 0, 85, 88, 0, 166, 0, 0, 497, 305, 253, 256, 304, 496, 0, 257,
      254, 253, 256, 304, 496, 0, 253, 256, 304, 496, 0, 166, 0, 253, 256, 304, 496, 0, 166, 253, 0,
      61, 64, 112, 0, 64, 0, 88, 139, 0, 85, 88, 0, 166, 0, 0, 833, 305, 253, 256, 304, 832,
      0, 257, 254, 253, 256, 304, 832, 0, 253, 256, 304, 832, 0, 166, 0, 253, 256, 304, 832, 0, 166,
      253, 0, 58, 61, 0, 85, 88, 0, 166, 0, 0, 1022, 305, 253, 256, 304, 1021, 0, 257, 254, 253,
      256, 304, 1021, 0, 253, 256, 304, 1021, 0, 166, 0, 253, 256, 304, 1021, 0, 166, 253, 0, 61, 0,
      85, 112, 0, 85, 88, 0, 166, 0, 0, 1022, 305, 253, 256, 304, 1021, 0, 257, 254, 253, 256, 304,
      1021, 0, 253, 256, 304, 1021, 0, 166, 0, 253, 256, 304, 1021, 0, 166, 253, 0, 58, 61, 0, 85,
      88, 0, 166, 0, 0, 1022, 305, 253, 256, 304, 1021, 0, 257, 254, 253, 256, 304, 1021, 0, 253, 256,
      304, 1021, 0, 166, 0, 253, 256, 304, 1021, 0, 166, 253, 0, 61, 64, 112, 0, 61, 64, 112, 0,
      0, 112, 0, 88, 139, 0, 85, 88, 0, 166, 0, 0, 497, 305, 421, 424, 304, 496, 0, 425, 422,
      421, 424, 304, 496, 0, 421, 424, 304, 496, 0, 166, 0, 421, 424, 304, 496, 0, 166, 421, 0, 85,
      112, 0, 85, 88, 0, 166, 0, 0, 497, 305, 421, 424, 304, 496, 0, 425, 422, 421, 424, 304, 496,
      0, 421, 424, 304, 496, 0, 166, 0, 421, 424, 304, 496, 0, 166, 421, 0, 37, 40, 112, 0, 37,
      40, 112, 0, 40, 0, 88, 139, 0, 85, 88, 0, 166, 0, 0, 497, 809, 799, 424, 808, 496, 0,
      425, 800, 799, 424, 808, 496, 0, 799, 424, 808, 496, 0, 166, 0, 799, 424, 808, 496, 0, 166, 799,
      0, 31, 34, 0, 85, 88, 0, 166, 0, 0, 497, 998, 799, 991, 997, 496, 0, 992, 800, 799, 991,
      997, 496, 0, 799, 991, 997, 496, 0, 166, 0, 799, 991, 997, 496, 0, 166, 799, 0, 37, 0, 85,
      112, 0, 85, 88, 0, 166, 0, 0, 497, 998, 421, 991, 997, 496, 0, 992, 422, 421, 991, 997, 496,
      0, 421, 991, 997, 496, 0, 166, 0, 421, 991, 997, 496, 0, 166, 421, 0, 31, 34, 0, 85, 88,
      0, 166, 0, 0, 497, 998, 799, 991, 997, 496, 0, 992, 800, 799, 991, 997, 496, 0, 799, 991, 997,
      496, 0, 166, 0, 799, 991, 997, 496, 0, 166, 799, 0, 37, 40, 112, 0, 37, 40, 112, 0, 0,
      61, 64, 112, 0, 37, 40, 112, 0, 31, 112, 0, 31, 40, 64, 0, 31, 37, 61, 0, 31, 112,
      0, 31, 112, 0, 0, 64, 0, 88, 139, 0, 85, 88, 0, 166, 0, 0, 833, 809, 799, 256, 808,
      832, 0, 257, 800, 799, 256, 808, 832, 0, 799, 256, 808, 832, 0, 166, 0, 799, 256, 808, 832, 0,
      166, 799, 0, 58, 61, 0, 85, 88, 0, 166, 0, 0, 1022, 809, 799, 256, 808, 1021, 0, 257, 800,
      799, 256, 808, 1021, 0, 799, 256, 808, 1021, 0, 166, 0, 799, 256, 808, 1021, 0, 166, 799, 0, 40,
      0, 88, 139, 0, 85, 88, 0, 166, 0, 0, 833, 809, 799, 424, 808, 832, 0, 425, 800, 799, 424,
      808, 832, 0, 799, 424, 808, 832, 0, 166, 0, 799, 424, 808, 832, 0, 166, 799, 0, 31, 34, 0,
      85, 88, 0, 166, 0, 0, 833, 998, 799, 991, 997, 832, 0, 992, 800, 799, 991, 997, 832, 0, 799,
      991, 997, 832, 0, 166, 0, 799, 991, 997, 832, 0, 166, 799, 0, 31, 40, 64, 0, 31, 40, 64,
      0, 31, 0, 58, 61, 0, 85, 88, 0, 166, 0, 0, 1022, 998, 799, 991, 997, 1021, 0, 992, 800,
      799, 991, 997, 1021, 0, 799, 991, 997, 1021, 0, 166, 0, 799, 991, 997, 1021, 0, 166, 799, 0, 31,
      34, 0, 85, 88, 0, 166, 0, 0, 1022, 998, 799, 991, 997, 1021, 0, 992, 800, 799, 991, 997, 1021,
      0, 799, 991, 997, 1021, 0, 166, 0, 799, 991, 997, 1021, 0, 166, 799, 0, 31, 40, 64, 0, 31,
      40, 64, 0, 0, 61, 0, 85, 112, 0, 85, 88, 0, 166, 0, 0, 1022, 998, 253, 991, 997, 1021,
      0, 992, 254, 253, 991, 997, 1021, 0, 253, 991, 997, 1021, 0, 166, 0, 253, 991, 997, 1021, 0, 166,
      253, 0, 58, 61, 0, 85, 88, 0, 166, 0, 0, 1022, 998, 253, 991, 997, 1021, 0, 992, 254, 253,
      991, 997, 1021, 0, 253, 991, 997, 1021, 0, 166, 0, 253, 991, 997, 1021, 0, 166, 253, 0, 37, 0,
      85, 112, 0, 85, 88, 0, 166, 0, 0, 1022, 998, 421, 991, 997, 1021, 0, 992, 422, 421, 991, 997,
      1021, 0, 421, 991, 997, 1021, 0, 166, 0, 421, 991, 997, 1021, 0, 166, 421, 0, 31, 34, 0, 85,
      88, 0, 166, 0, 0, 1022, 998, 799, 991, 997, 1021, 0, 992, 800, 799, 991, 997, 1021, 0, 799, 991,
      997, 1021, 0, 166, 0, 799, 991, 997, 1021, 0, 166, 799, 0, 31, 37, 61, 0, 31, 0, 58, 61,
      0, 85, 88, 0, 166, 0, 0, 1022, 998, 799, 991, 997, 1021, 0, 992, 800, 799, 991, 997, 1021, 0,
      799, 991, 997, 1021, 0, 166, 0, 799, 991, 997, 1021, 0, 166, 799, 0, 31, 34, 0, 85, 88, 0,
      166, 0, 0, 1022, 998, 799, 991, 997, 1021, 0, 992, 800, 799, 991, 997, 1021, 0, 799, 991, 997, 1021,
      0, 166, 0, 799, 991, 997, 1021, 0, 166, 799, 0, 31, 37, 61, 0, 31, 37, 61, 0, 31, 37,
      61, 0, 0, 61, 64, 112, 0, 37, 40, 112, 0, 31, 112, 0, 31, 40, 64, 0, 31, 37, 61,
      0, 31, 112, 0, 31, 112, 0, 0, 61, 64, 112, 0, 37, 40, 112, 0, 31, 112, 0, 31, 40,
      64, 0, 31, 37, 61, 0, 31, 112, 0, 31, 112, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders11_valid : (orders11.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders12 : List (List ℕ × List ℕ) := [
  ([6, 6, 5, 7, 5, 5, 4], [0, 61, 0, 85, 112, 0, 85, 0, 139, 0, 166, 0, 254, 166, 253, 0, 139, 142, 0, 254, 85,
      139, 0, 61, 0, 85, 0, 139, 0, 166, 0, 254, 166, 253, 0, 139, 142, 0, 254, 85, 139, 0,
      58, 61, 0, 85, 139, 0, 37, 0, 85, 112, 0, 85, 0, 139, 0, 166, 0, 422, 166, 421, 0,
      139, 142, 0, 422, 85, 139, 0, 37, 0, 85, 0, 139, 0, 166, 0, 800, 166, 799, 0, 139, 142,
      0, 800, 85, 139, 0, 31, 34, 0, 85, 139, 0, 37, 61, 0, 31, 37, 61, 0, 0, 61, 0,
      85, 0, 139, 0, 166, 0, 800, 166, 799, 0, 139, 142, 0, 800, 85, 139, 0, 58, 61, 0, 85,
      139, 0, 37, 0, 85, 0, 139, 0, 166, 0, 800, 166, 799, 0, 139, 142, 0, 800, 85, 139, 0,
      31, 34, 0, 85, 139, 0, 31, 37, 61, 0, 31, 0, 58, 61, 0, 85, 139, 0, 31, 34, 0,
      85, 139, 0, 31, 37, 61, 0, 31, 37, 61, 0, 31, 37, 61, 0, 37, 61, 0, 31, 37, 61,
      0, 37, 61, 0, 31, 37, 61, 0, 37, 61, 0, 31, 37, 61, 0]),
  ([6, 6, 5, 7, 6, 4, 4], [0, 61, 112, 0, 61, 64, 0, 85, 88, 0, 139, 142, 0, 0, 833, 305, 166, 253, 0, 166, 0,
      253, 256, 304, 0, 469, 1408, 1456, 0, 166, 253, 0, 254, 253, 304, 832, 0, 253, 256, 304, 0, 469,
      1408, 1456, 0, 253, 304, 832, 0, 166, 253, 0, 37, 112, 0, 37, 40, 0, 85, 88, 0, 139, 142,
      0, 0, 497, 809, 166, 799, 0, 166, 0, 421, 424, 496, 0, 277, 1384, 1456, 0, 166, 421, 0, 800,
      799, 808, 496, 0, 421, 424, 496, 0, 277, 1384, 1456, 0, 799, 808, 496, 0, 166, 421, 0, 37, 61,
      0, 31, 37, 61, 0, 0, 61, 64, 0, 85, 88, 0, 139, 142, 0, 0, 833, 809, 166, 799, 0,
      166, 0, 253, 256, 0, 469, 1408, 1456, 0, 253, 280, 1456, 0, 166, 253, 0, 800, 799, 808, 832, 0,
      253, 256, 0, 469, 1408, 1456, 0, 253, 280, 1456, 0, 799, 808, 832, 0, 166, 253, 0, 37, 40, 0,
      85, 88, 0, 139, 142, 0, 0, 833, 809, 166, 799, 0, 166, 0, 421, 424, 0, 421, 472, 1456, 0,
      277, 1384, 1456, 0, 166, 421, 0, 800, 799, 808, 832, 0, 421, 424, 0, 421, 472, 1456, 0, 277, 1384,
      1456, 0, 799, 808, 832, 0, 166, 421, 0, 31, 37, 61, 0, 31, 40, 64, 0, 31, 37, 61, 0,
      31, 37, 61, 0, 31, 37, 61, 0, 37, 61, 0, 31, 37, 61, 0, 37, 61, 0, 31, 37, 61,
      0, 37, 61, 0, 31, 37, 61, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders12_valid : (orders12.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders13 : List (List ℕ × List ℕ) := [
  ([6, 6, 6, 5, 6, 5, 4], [0, 0, 58, 64, 88, 0, 88, 0, 112, 139, 0, 112, 115, 0, 166, 0, 0, 473, 281, 257, 250,
      256, 280, 472, 0, 251, 250, 256, 280, 472, 0, 250, 256, 280, 472, 0, 166, 0, 250, 256, 280, 472,
      0, 166, 250, 0, 85, 88, 0, 112, 115, 0, 166, 0, 0, 473, 281, 257, 250, 256, 280, 472, 0,
      251, 250, 256, 280, 472, 0, 250, 256, 280, 472, 0, 166, 0, 250, 256, 280, 472, 0, 166, 250, 0,
      64, 0, 112, 139, 0, 112, 115, 0, 166, 0, 0, 641, 281, 257, 250, 256, 280, 640, 0, 251, 250,
      256, 280, 640, 0, 250, 256, 280, 640, 0, 166, 0, 250, 256, 280, 640, 0, 166, 250, 0, 58, 61,
      0, 112, 115, 0, 166, 0, 0, 1019, 281, 257, 250, 256, 280, 1018, 0, 251, 250, 256, 280, 1018, 0,
      250, 256, 280, 1018, 0, 166, 0, 250, 256, 280, 1018, 0, 166, 250, 0, 58, 64, 88, 0, 58, 0,
      85, 88, 0, 112, 115, 0, 166, 0, 0, 1019, 281, 257, 250, 256, 280, 1018, 0, 251, 250, 256, 280,
      1018, 0, 250, 256, 280, 1018, 0, 166, 0, 250, 256, 280, 1018, 0, 166, 250, 0, 58, 61, 0, 112,
      115, 0, 166, 0, 0, 1019, 281, 257, 250, 256, 280, 1018, 0, 251, 250, 256, 280, 1018, 0, 250, 256,
      280, 1018, 0, 166, 0, 250, 256, 280, 1018, 0, 166, 250, 0, 58, 64, 88, 0, 58, 64, 88, 0,
      0, 88, 0, 112, 139, 0, 112, 115, 0, 166, 0, 0, 473, 281, 425, 418, 424, 280, 472, 0, 419,
      418, 424, 280, 472, 0, 418, 424, 280, 472, 0, 166, 0, 418, 424, 280, 472, 0, 166, 418, 0, 85,
      88, 0, 112, 115, 0, 166, 0, 0, 473, 281, 425, 418, 424, 280, 472, 0, 419, 418, 424, 280, 472,
      0, 418, 424, 280, 472, 0, 166, 0, 418, 424, 280, 472, 0, 166, 418, 0, 34, 40, 88, 0, 40,
      0, 112, 139, 0, 112, 115, 0, 166, 0, 0, 473, 617, 425, 607, 424, 616, 472, 0, 608, 607, 424,
      616, 472, 0, 607, 424, 616, 472, 0, 166, 0, 607, 424, 616, 472, 0, 166, 607, 0, 31, 34, 0,
      112, 115, 0, 166, 0, 0, 473, 995, 992, 607, 991, 994, 472, 0, 608, 607, 991, 994, 472, 0, 607,
      991, 994, 472, 0, 166, 0, 607, 991, 994, 472, 0, 166, 607, 0, 34, 40, 88, 0, 34, 0, 85,
      88, 0, 112, 115, 0, 166, 0, 0, 473, 995, 992, 418, 991, 994, 472, 0, 419, 418, 991, 994, 472,
      0, 418, 991, 994, 472, 0, 166, 0, 418, 991, 994, 472, 0, 166, 418, 0, 31, 34, 0, 112, 115,
      0, 166, 0, 0, 473, 995, 992, 607, 991, 994, 472, 0, 608, 607, 991, 994, 472, 0, 607, 991, 994,
      472, 0, 166, 0, 607, 991, 994, 472, 0, 166, 607, 0, 34, 40, 88, 0, 34, 40, 88, 0, 0,
      64, 0, 112, 139, 0, 112, 115, 0, 166, 0, 0, 641, 617, 257, 607, 256, 616, 640, 0, 608, 607,
      256, 616, 640, 0, 607, 256, 616, 640, 0, 166, 0, 607, 256, 616, 640, 0, 166, 607, 0, 58, 61,
      0, 112, 115, 0, 166, 0, 0, 1019, 617, 257, 607, 256, 616, 1018, 0, 608, 607, 256, 616, 1018, 0,
      607, 256, 616, 1018, 0, 166, 0, 607, 256, 616, 1018, 0, 166, 607, 0, 40, 0, 112, 139, 0, 112,
      115, 0, 166, 0, 0, 641, 617, 425, 607, 424, 616, 640, 0, 608, 607, 424, 616, 640, 0, 607, 424,
      616, 640, 0, 166, 0, 607, 424, 616, 640, 0, 166, 607, 0, 31, 34, 0, 112, 115, 0, 166, 0,
      0, 641, 995, 992, 607, 991, 994, 640, 0, 608, 607, 991, 994, 640, 0, 607, 991, 994, 640, 0, 166,
      0, 607, 991, 994, 640, 0, 166, 607, 0, 31, 40, 64, 0, 31, 40, 64, 0, 31, 0, 58, 61,
      0, 112, 115, 0, 166, 0, 0, 1019, 995, 992, 607, 991, 994, 1018, 0, 608, 607, 991, 994, 1018, 0,
      607, 991, 994, 1018, 0, 166, 0, 607, 991, 994, 1018, 0, 166, 607, 0, 31, 34, 0, 112, 115, 0,
      166, 0, 0, 1019, 995, 992, 607, 991, 994, 1018, 0, 608, 607, 991, 994, 1018, 0, 607, 991, 994, 1018,
      0, 166, 0, 607, 991, 994, 1018, 0, 166, 607, 0, 31, 40, 64, 0, 31, 40, 64, 0, 0, 58,
      64, 88, 0, 34, 40, 88, 0, 31, 40, 64, 0, 31, 88, 0, 31, 34, 58, 0, 31, 88, 0,
      31, 88, 0, 0, 58, 0, 85, 88, 0, 112, 115, 0, 166, 0, 0, 1019, 995, 992, 250, 991, 994,
      1018, 0, 251, 250, 991, 994, 1018, 0, 250, 991, 994, 1018, 0, 166, 0, 250, 991, 994, 1018, 0, 166,
      250, 0, 58, 61, 0, 112, 115, 0, 166, 0, 0, 1019, 995, 992, 250, 991, 994, 1018, 0, 251, 250,
      991, 994, 1018, 0, 250, 991, 994, 1018, 0, 166, 0, 250, 991, 994, 1018, 0, 166, 250, 0, 34, 0,
      85, 88, 0, 112, 115, 0, 166, 0, 0, 1019, 995, 992, 418, 991, 994, 1018, 0, 419, 418, 991, 994,
      1018, 0, 418, 991, 994, 1018, 0, 166, 0, 418, 991, 994, 1018, 0, 166, 418, 0, 31, 34, 0, 112,
      115, 0, 166, 0, 0, 1019, 995, 992, 607, 991, 994, 1018, 0, 608, 607, 991, 994, 1018, 0, 607, 991,
      994, 1018, 0, 166, 0, 607, 991, 994, 1018, 0, 166, 607, 0, 31, 0, 58, 61, 0, 112, 115, 0,
      166, 0, 0, 1019, 995, 992, 607, 991, 994, 1018, 0, 608, 607, 991, 994, 1018, 0, 607, 991, 994, 1018,
      0, 166, 0, 607, 991, 994, 1018, 0, 166, 607, 0, 31, 34, 0, 112, 115, 0, 166, 0, 0, 1019,
      995, 992, 607, 991, 994, 1018, 0, 608, 607, 991, 994, 1018, 0, 607, 991, 994, 1018, 0, 166, 0, 607,
      991, 994, 1018, 0, 166, 607, 0, 31, 34, 58, 0, 31, 34, 58, 0, 31, 34, 58, 0, 31, 34,
      58, 0, 0, 58, 64, 88, 0, 34, 40, 88, 0, 31, 40, 64, 0, 31, 88, 0, 31, 34, 58,
      0, 31, 88, 0, 31, 88, 0, 0, 58, 64, 88, 0, 34, 40, 88, 0, 31, 40, 64, 0, 31,
      88, 0, 31, 34, 58, 0, 31, 88, 0, 31, 88, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders13_valid : (orders13.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders14 : List (List ℕ × List ℕ) := [
  ([6, 6, 6, 6, 5, 5, 4], [0, 0, 58, 61, 85, 0, 85, 0, 112, 115, 0, 139, 0, 166, 0, 0, 470, 278, 254, 251, 250,
      253, 277, 469, 0, 250, 253, 277, 469, 0, 250, 253, 277, 469, 0, 166, 0, 250, 253, 277, 469, 0,
      166, 250, 0, 139, 142, 0, 0, 470, 278, 254, 251, 250, 253, 277, 469, 0, 250, 253, 277, 469, 0,
      250, 253, 277, 469, 0, 85, 88, 0, 139, 0, 166, 0, 0, 470, 278, 254, 251, 250, 253, 277, 469,
      0, 250, 253, 277, 469, 0, 250, 253, 277, 469, 0, 166, 0, 250, 253, 277, 469, 0, 166, 250, 0,
      139, 142, 0, 0, 470, 278, 254, 251, 250, 253, 277, 469, 0, 250, 253, 277, 469, 0, 250, 253, 277,
      469, 0, 61, 0, 112, 115, 0, 139, 0, 166, 0, 0, 638, 278, 254, 251, 250, 253, 277, 637, 0,
      250, 253, 277, 637, 0, 250, 253, 277, 637, 0, 166, 0, 250, 253, 277, 637, 0, 166, 250, 0, 139,
      142, 0, 0, 638, 278, 254, 251, 250, 253, 277, 637, 0, 250, 253, 277, 637, 0, 250, 253, 277, 637,
      0, 58, 61, 0, 139, 0, 166, 0, 0, 827, 278, 254, 251, 250, 253, 277, 826, 0, 250, 253, 277,
      826, 0, 250, 253, 277, 826, 0, 166, 0, 250, 253, 277, 826, 0, 166, 250, 0, 139, 142, 0, 0,
      827, 278, 254, 251, 250, 253, 277, 826, 0, 250, 253, 277, 826, 0, 250, 253, 277, 826, 0, 58, 0,
      85, 88, 0, 139, 0, 166, 0, 0, 827, 278, 254, 251, 250, 253, 277, 826, 0, 250, 253, 277, 826,
      0, 250, 253, 277, 826, 0, 166, 0, 250, 253, 277, 826, 0, 166, 250, 0, 139, 142, 0, 0, 827,
      278, 254, 251, 250, 253, 277, 826, 0, 250, 253, 277, 826, 0, 250, 253, 277, 826, 0, 58, 61, 0,
      139, 0, 166, 0, 0, 827, 278, 254, 251, 250, 253, 277, 826, 0, 250, 253, 277, 826, 0, 250, 253,
      277, 826, 0, 166, 0, 250, 253, 277, 826, 0, 166, 250, 0, 139, 142, 0, 0, 827, 278, 254, 251,
      250, 253, 277, 826, 0, 250, 253, 277, 826, 0, 250, 253, 277, 826, 0, 58, 61, 85, 0, 58, 61,
      85, 0, 58, 61, 85, 0, 0, 85, 0, 112, 115, 0, 139, 0, 166, 0, 0, 470, 278, 422, 419,
      418, 421, 277, 469, 0, 418, 421, 277, 469, 0, 418, 421, 277, 469, 0, 166, 0, 418, 421, 277, 469,
      0, 166, 418, 0, 139, 142, 0, 0, 470, 278, 422, 419, 418, 421, 277, 469, 0, 418, 421, 277, 469,
      0, 418, 421, 277, 469, 0, 85, 88, 0, 139, 0, 166, 0, 0, 470, 278, 422, 419, 418, 421, 277,
      469, 0, 418, 421, 277, 469, 0, 418, 421, 277, 469, 0, 166, 0, 418, 421, 277, 469, 0, 166, 418,
      0, 139, 142, 0, 0, 470, 278, 422, 419, 418, 421, 277, 469, 0, 418, 421, 277, 469, 0, 418, 421,
      277, 469, 0, 34, 37, 85, 0, 37, 0, 112, 115, 0, 139, 0, 166, 0, 0, 470, 614, 422, 608,
      607, 421, 613, 469, 0, 607, 421, 613, 469, 0, 607, 421, 613, 469, 0, 166, 0, 607, 421, 613, 469,
      0, 166, 607, 0, 139, 142, 0, 0, 470, 614, 422, 608, 607, 421, 613, 469, 0, 607, 421, 613, 469,
      0, 607, 421, 613, 469, 0, 31, 34, 0, 139, 0, 166, 0, 0, 470, 803, 800, 608, 607, 799, 802,
      469, 0, 607, 799, 802, 469, 0, 607, 799, 802, 469, 0, 166, 0, 607, 799, 802, 469, 0, 166, 607,
      0, 139, 142, 0, 0, 470, 803, 800, 608, 607, 799, 802, 469, 0, 607, 799, 802, 469, 0, 607, 799,
      802, 469, 0, 34, 0, 85, 88, 0, 139, 0, 166, 0, 0, 470, 803, 800, 419, 418, 799, 802, 469,
      0, 418, 799, 802, 469, 0, 418, 799, 802, 469, 0, 166, 0, 418, 799, 802, 469, 0, 166, 418, 0,
      139, 142, 0, 0, 470, 803, 800, 419, 418, 799, 802, 469, 0, 418, 799, 802, 469, 0, 418, 799, 802,
      469, 0, 31, 34, 0, 139, 0, 166, 0, 0, 470, 803, 800, 608, 607, 799, 802, 469, 0, 607, 799,
      802, 469, 0, 607, 799, 802, 469, 0, 166, 0, 607, 799, 802, 469, 0, 166, 607, 0, 139, 142, 0,
      0, 470, 803, 800, 608, 607, 799, 802, 469, 0, 607, 799, 802, 469, 0, 607, 799, 802, 469, 0, 34,
      37, 85, 0, 34, 37, 85, 0, 34, 37, 85, 0, 0, 61, 0, 112, 115, 0, 139, 0, 166, 0,
      0, 638, 614, 254, 608, 607, 253, 613, 637, 0, 607, 253, 613, 637, 0, 607, 253, 613, 637, 0, 166,
      0, 607, 253, 613, 637, 0, 166, 607, 0, 139, 142, 0, 0, 638, 614, 254, 608, 607, 253, 613, 637,
      0, 607, 253, 613, 637, 0, 607, 253, 613, 637, 0, 58, 61, 0, 139, 0, 166, 0, 0, 827, 614,
      254, 608, 607, 253, 613, 826, 0, 607, 253, 613, 826, 0, 607, 253, 613, 826, 0, 166, 0, 607, 253,
      613, 826, 0, 166, 607, 0, 139, 142, 0, 0, 827, 614, 254, 608, 607, 253, 613, 826, 0, 607, 253,
      613, 826, 0, 607, 253, 613, 826, 0, 37, 0, 112, 115, 0, 139, 0, 166, 0, 0, 638, 614, 422,
      608, 607, 421, 613, 637, 0, 607, 421, 613, 637, 0, 607, 421, 613, 637, 0, 166, 0, 607, 421, 613,
      637, 0, 166, 607, 0, 139, 142, 0, 0, 638, 614, 422, 608, 607, 421, 613, 637, 0, 607, 421, 613,
      637, 0, 607, 421, 613, 637, 0, 31, 34, 0, 139, 0, 166, 0, 0, 638, 803, 800, 608, 607, 799,
      802, 637, 0, 607, 799, 802, 637, 0, 607, 799, 802, 637, 0, 166, 0, 607, 799, 802, 637, 0, 166,
      607, 0, 139, 142, 0, 0, 638, 803, 800, 608, 607, 799, 802, 637, 0, 607, 799, 802, 637, 0, 607,
      799, 802, 637, 0, 31, 37, 61, 0, 31, 0, 58, 61, 0, 139, 0, 166, 0, 0, 827, 803, 800,
      608, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0, 166, 0, 607, 799, 802,
      826, 0, 166, 607, 0, 139, 142, 0, 0, 827, 803, 800, 608, 607, 799, 802, 826, 0, 607, 799, 802,
      826, 0, 607, 799, 802, 826, 0, 31, 34, 0, 139, 0, 166, 0, 0, 827, 803, 800, 608, 607, 799,
      802, 826, 0, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0, 166, 0, 607, 799, 802, 826, 0, 166,
      607, 0, 139, 142, 0, 0, 827, 803, 800, 608, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0, 607,
      799, 802, 826, 0, 31, 37, 61, 0, 31, 37, 61, 0, 31, 37, 61, 0, 0, 58, 0, 85, 88,
      0, 139, 0, 166, 0, 0, 827, 803, 800, 251, 250, 799, 802, 826, 0, 250, 799, 802, 826, 0, 250,
      799, 802, 826, 0, 166, 0, 250, 799, 802, 826, 0, 166, 250, 0, 139, 142, 0, 0, 827, 803, 800,
      251, 250, 799, 802, 826, 0, 250, 799, 802, 826, 0, 250, 799, 802, 826, 0, 58, 61, 0, 139, 0,
      166, 0, 0, 827, 803, 800, 251, 250, 799, 802, 826, 0, 250, 799, 802, 826, 0, 250, 799, 802, 826,
      0, 166, 0, 250, 799, 802, 826, 0, 166, 250, 0, 139, 142, 0, 0, 827, 803, 800, 251, 250, 799,
      802, 826, 0, 250, 799, 802, 826, 0, 250, 799, 802, 826, 0, 34, 0, 85, 88, 0, 139, 0, 166,
      0, 0, 827, 803, 800, 419, 418, 799, 802, 826, 0, 418, 799, 802, 826, 0, 418, 799, 802, 826, 0,
      166, 0, 418, 799, 802, 826, 0, 166, 418, 0, 139, 142, 0, 0, 827, 803, 800, 419, 418, 799, 802,
      826, 0, 418, 799, 802, 826, 0, 418, 799, 802, 826, 0, 31, 34, 0, 139, 0, 166, 0, 0, 827,
      803, 800, 608, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0, 166, 0, 607,
      799, 802, 826, 0, 166, 607, 0, 139, 142, 0, 0, 827, 803, 800, 608, 607, 799, 802, 826, 0, 607,
      799, 802, 826, 0, 607, 799, 802, 826, 0, 31, 0, 58, 61, 0, 139, 0, 166, 0, 0, 827, 803,
      800, 608, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0, 166, 0, 607, 799,
      802, 826, 0, 166, 607, 0, 139, 142, 0, 0, 827, 803, 800, 608, 607, 799, 802, 826, 0, 607, 799,
      802, 826, 0, 607, 799, 802, 826, 0, 31, 34, 0, 139, 0, 166, 0, 0, 827, 803, 800, 608, 607,
      799, 802, 826, 0, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0, 166, 0, 607, 799, 802, 826, 0,
      166, 607, 0, 139, 142, 0, 0, 827, 803, 800, 608, 607, 799, 802, 826, 0, 607, 799, 802, 826, 0,
      607, 799, 802, 826, 0, 31, 34, 58, 0, 31, 34, 58, 0, 31, 34, 58, 0, 31, 34, 58, 0,
      0, 58, 61, 85, 0, 34, 37, 85, 0, 31, 37, 61, 0, 31, 34, 58, 0, 31, 85, 0, 31,
      85, 0, 31, 85, 0, 0, 58, 61, 85, 0, 34, 37, 85, 0, 31, 37, 61, 0, 31, 34, 58,
      0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 0, 58, 61, 85, 0, 34, 37, 85, 0, 31, 37,
      61, 0, 31, 34, 58, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders14_valid : (orders14.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders15 : List (List ℕ × List ℕ) := [
  ([6, 6, 6, 6, 6, 4, 4], [0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 61, 85, 0,
      58, 112, 0, 58, 112, 0, 0, 85, 88, 112, 0, 34, 112, 0, 37, 40, 112, 0, 34, 40, 88,
      0, 34, 37, 85, 0, 34, 112, 0, 34, 112, 0, 0, 61, 64, 112, 0, 37, 40, 112, 0, 31,
      112, 0, 31, 40, 64, 0, 31, 37, 61, 0, 31, 112, 0, 31, 112, 0, 0, 58, 64, 88, 0,
      34, 40, 88, 0, 31, 40, 64, 0, 31, 88, 0, 31, 34, 58, 0, 31, 88, 0, 31, 88, 0,
      0, 58, 61, 85, 0, 34, 37, 85, 0, 31, 37, 61, 0, 31, 34, 58, 0, 31, 85, 0, 31,
      85, 0, 31, 85, 0, 0, 58, 112, 0, 34, 112, 0, 31, 112, 0, 31, 88, 0, 31, 85, 0,
      31, 85, 0, 31, 85, 0, 0, 58, 112, 0, 34, 112, 0, 31, 112, 0, 31, 88, 0, 31, 85,
      0, 31, 85, 0, 31, 85, 0]),
  ([6, 6, 6, 7, 4, 5, 4], [0, 61, 85, 0, 58, 61, 85, 0, 37, 85, 0, 34, 37, 85, 0, 37, 61, 0, 31, 37, 61,
      0, 0, 58, 61, 85, 0, 34, 37, 85, 0, 31, 37, 61, 0, 31, 34, 58, 0, 31, 85, 0,
      31, 85, 0, 31, 85, 0, 37, 61, 0, 31, 85, 0, 37, 61, 0, 31, 85, 0, 37, 61, 0,
      31, 85, 0]),
  ([6, 6, 6, 7, 5, 4, 4], [0, 61, 85, 0, 58, 61, 85, 0, 37, 85, 0, 34, 37, 85, 0, 37, 61, 0, 31, 37, 61,
      0, 0, 58, 61, 85, 0, 34, 37, 85, 0, 31, 37, 61, 0, 31, 34, 58, 0, 31, 85, 0,
      31, 85, 0, 31, 85, 0, 37, 61, 0, 31, 85, 0, 37, 61, 0, 31, 85, 0, 37, 61, 0,
      31, 85, 0]),
  ([6, 6, 7, 4, 6, 5, 4], [0, 58, 88, 0, 58, 64, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0,
      250, 280, 640, 0, 250, 256, 280, 0, 523, 1402, 1432, 0, 166, 250, 0, 115, 166, 0, 251, 112, 0,
      250, 280, 640, 0, 250, 256, 280, 0, 523, 1402, 1432, 0, 251, 112, 115, 0, 166, 250, 0, 112, 139,
      0, 112, 0, 250, 280, 640, 0, 250, 256, 280, 0, 523, 1402, 1432, 0, 251, 34, 88, 0, 34, 40,
      0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 607, 616, 472, 0, 418, 424,
      472, 0, 331, 1378, 1432, 0, 166, 607, 0, 115, 166, 0, 608, 112, 0, 607, 616, 472, 0, 418, 424,
      472, 0, 331, 1378, 1432, 0, 608, 112, 115, 0, 166, 607, 0, 112, 139, 0, 112, 0, 607, 616, 472,
      0, 418, 424, 472, 0, 331, 1378, 1432, 0, 608, 0, 58, 64, 0, 139, 0, 0, 112, 166, 0, 112,
      166, 0, 112, 166, 0, 166, 0, 607, 616, 640, 0, 250, 256, 0, 523, 1402, 1432, 0, 250, 331, 1432,
      0, 166, 607, 0, 115, 166, 0, 608, 112, 0, 607, 616, 640, 0, 250, 256, 0, 523, 1402, 1432, 0,
      250, 331, 1432, 0, 608, 112, 115, 0, 166, 607, 0, 112, 139, 0, 112, 0, 607, 616, 640, 0, 250,
      256, 0, 523, 1402, 1432, 0, 250, 331, 1432, 0, 608, 34, 40, 0, 139, 0, 0, 112, 166, 0, 112,
      166, 0, 112, 166, 0, 166, 0, 607, 616, 640, 0, 418, 424, 0, 418, 523, 1432, 0, 331, 1378, 1432,
      0, 166, 607, 0, 115, 166, 0, 608, 112, 0, 607, 616, 640, 0, 418, 424, 0, 418, 523, 1432, 0,
      331, 1378, 1432, 0, 608, 112, 115, 0, 166, 607, 0, 112, 139, 0, 112, 0, 607, 616, 640, 0, 418,
      424, 0, 418, 523, 1432, 0, 331, 1378, 1432, 0, 608, 31, 40, 64, 0, 31, 34, 58, 0, 31, 34,
      58, 0, 31, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31,
      34, 58, 0, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0]),
  ([6, 6, 7, 5, 5, 5, 4], [0, 58, 0, 85, 88, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0,
      166, 0, 251, 166, 250, 0, 139, 142, 0, 251, 115, 0, 166, 0, 251, 166, 250, 0, 112, 115, 0,
      251, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 112, 115, 139, 0, 58, 0, 0, 112, 115, 139,
      0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 251, 166, 250, 0, 139, 142, 0, 251,
      115, 0, 166, 0, 251, 166, 250, 0, 112, 115, 0, 251, 112, 0, 139, 142, 0, 251, 112, 115, 0,
      251, 112, 115, 139, 0, 58, 61, 0, 112, 115, 139, 0, 34, 0, 85, 88, 0, 0, 112, 115, 139,
      0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 419, 166, 418, 0, 139, 142, 0, 419,
      115, 0, 166, 0, 419, 166, 418, 0, 112, 115, 0, 419, 112, 0, 139, 142, 0, 419, 112, 115, 0,
      419, 112, 115, 139, 0, 34, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139,
      0, 166, 0, 608, 166, 607, 0, 139, 142, 0, 608, 115, 0, 166, 0, 608, 166, 607, 0, 112, 115,
      0, 608, 112, 0, 139, 142, 0, 608, 112, 115, 0, 608, 112, 115, 139, 0, 31, 34, 0, 112, 115,
      139, 0, 0, 58, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166,
      0, 608, 166, 607, 0, 139, 142, 0, 608, 115, 0, 166, 0, 608, 166, 607, 0, 112, 115, 0, 608,
      112, 0, 139, 142, 0, 608, 112, 115, 0, 608, 112, 115, 139, 0, 58, 61, 0, 112, 115, 139, 0,
      34, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 608, 166,
      607, 0, 139, 142, 0, 608, 115, 0, 166, 0, 608, 166, 607, 0, 112, 115, 0, 608, 112, 0, 139,
      142, 0, 608, 112, 115, 0, 608, 112, 115, 139, 0, 31, 34, 0, 112, 115, 139, 0, 31, 0, 58,
      61, 0, 112, 115, 139, 0, 31, 34, 0, 112, 115, 139, 0, 31, 34, 58, 0, 31, 34, 58, 0,
      31, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58,
      0, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders15_valid : (orders15.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders16 : List (List ℕ × List ℕ) := [
  ([6, 6, 7, 5, 6, 4, 4], [0, 58, 88, 0, 58, 64, 0, 112, 0, 139, 142, 0, 0, 641, 281, 166, 0, 250, 256, 280, 0,
      496, 1402, 1432, 0, 166, 250, 0, 166, 250, 0, 251, 250, 280, 640, 0, 250, 256, 280, 0, 496, 1402,
      1432, 0, 250, 280, 640, 0, 166, 250, 0, 112, 0, 0, 641, 281, 166, 0, 250, 256, 280, 0, 496,
      1402, 1432, 0, 166, 250, 0, 166, 250, 0, 251, 250, 280, 640, 0, 250, 256, 280, 0, 496, 1402, 1432,
      0, 250, 280, 640, 0, 166, 250, 0, 112, 115, 0, 251, 34, 88, 0, 34, 40, 0, 112, 0, 139,
      142, 0, 0, 473, 617, 166, 0, 418, 424, 472, 0, 304, 1378, 1432, 0, 166, 418, 0, 166, 607, 0,
      608, 607, 616, 472, 0, 418, 424, 472, 0, 304, 1378, 1432, 0, 607, 616, 472, 0, 166, 418, 0, 112,
      0, 0, 473, 617, 166, 0, 418, 424, 472, 0, 304, 1378, 1432, 0, 166, 418, 0, 166, 607, 0, 608,
      607, 616, 472, 0, 418, 424, 472, 0, 304, 1378, 1432, 0, 607, 616, 472, 0, 166, 418, 0, 112, 115,
      0, 608, 0, 58, 64, 0, 112, 0, 139, 142, 0, 0, 641, 617, 166, 0, 250, 256, 0, 496, 1402,
      1432, 0, 250, 304, 1432, 0, 166, 250, 0, 166, 607, 0, 608, 607, 616, 640, 0, 250, 256, 0, 496,
      1402, 1432, 0, 250, 304, 1432, 0, 607, 616, 640, 0, 166, 250, 0, 112, 0, 0, 641, 617, 166, 0,
      250, 256, 0, 496, 1402, 1432, 0, 250, 304, 1432, 0, 166, 250, 0, 166, 607, 0, 608, 607, 616, 640,
      0, 250, 256, 0, 496, 1402, 1432, 0, 250, 304, 1432, 0, 607, 616, 640, 0, 166, 250, 0, 112, 115,
      0, 608, 34, 40, 0, 112, 0, 139, 142, 0, 0, 641, 617, 166, 0, 418, 424, 0, 418, 496, 1432,
      0, 304, 1378, 1432, 0, 166, 418, 0, 166, 607, 0, 608, 607, 616, 640, 0, 418, 424, 0, 418, 496,
      1432, 0, 304, 1378, 1432, 0, 607, 616, 640, 0, 166, 418, 0, 112, 0, 0, 641, 617, 166, 0, 418,
      424, 0, 418, 496, 1432, 0, 304, 1378, 1432, 0, 166, 418, 0, 166, 607, 0, 608, 607, 616, 640, 0,
      418, 424, 0, 418, 496, 1432, 0, 304, 1378, 1432, 0, 607, 616, 640, 0, 166, 418, 0, 112, 115, 0,
      608, 31, 40, 64, 0, 31, 34, 58, 0, 31, 34, 58, 0, 31, 34, 58, 0, 31, 34, 58, 0,
      34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0,
      34, 58, 0, 31, 34, 58, 0]),
  ([6, 6, 7, 6, 4, 5, 4], [0, 58, 85, 0, 58, 61, 0, 115, 0, 0, 139, 166, 0, 638, 139, 166, 0, 278, 139, 166, 0,
      139, 142, 0, 250, 253, 277, 0, 499, 1402, 1429, 0, 139, 166, 0, 251, 166, 0, 250, 277, 637, 0,
      250, 253, 277, 0, 499, 1402, 1429, 0, 166, 250, 0, 0, 638, 278, 139, 142, 0, 250, 253, 277, 0,
      499, 1402, 1429, 0, 251, 250, 277, 637, 0, 250, 253, 277, 0, 499, 1402, 1429, 0, 142, 250, 0, 139,
      250, 0, 139, 0, 166, 250, 0, 139, 250, 0, 112, 115, 0, 0, 638, 278, 139, 142, 0, 250, 253,
      277, 0, 499, 1402, 1429, 0, 251, 250, 277, 637, 0, 250, 253, 277, 0, 499, 1402, 1429, 0, 142, 250,
      0, 139, 250, 0, 34, 85, 0, 34, 37, 0, 115, 0, 0, 139, 166, 0, 470, 139, 166, 0, 614,
      139, 166, 0, 139, 142, 0, 418, 421, 469, 0, 307, 1378, 1429, 0, 139, 166, 0, 608, 166, 0, 607,
      613, 469, 0, 418, 421, 469, 0, 307, 1378, 1429, 0, 166, 607, 0, 0, 470, 614, 139, 142, 0, 418,
      421, 469, 0, 307, 1378, 1429, 0, 608, 607, 613, 469, 0, 418, 421, 469, 0, 307, 1378, 1429, 0, 142,
      607, 0, 139, 607, 0, 139, 0, 166, 607, 0, 139, 607, 0, 112, 115, 0, 0, 470, 614, 139, 142,
      0, 418, 421, 469, 0, 307, 1378, 1429, 0, 608, 607, 613, 469, 0, 418, 421, 469, 0, 307, 1378, 1429,
      0, 142, 607, 0, 139, 607, 0, 0, 58, 61, 0, 115, 0, 0, 139, 166, 0, 638, 139, 166, 0,
      614, 139, 166, 0, 139, 142, 0, 250, 253, 0, 499, 1402, 1429, 0, 250, 307, 1429, 0, 139, 166, 0,
      608, 166, 0, 607, 613, 637, 0, 250, 253, 0, 499, 1402, 1429, 0, 250, 307, 1429, 0, 166, 607, 0,
      0, 638, 614, 139, 142, 0, 250, 253, 0, 499, 1402, 1429, 0, 250, 307, 1429, 0, 608, 607, 613, 637,
      0, 250, 253, 0, 499, 1402, 1429, 0, 250, 307, 1429, 0, 142, 607, 0, 139, 607, 0, 139, 0, 166,
      607, 0, 139, 607, 0, 112, 115, 0, 0, 638, 614, 139, 142, 0, 250, 253, 0, 499, 1402, 1429, 0,
      250, 307, 1429, 0, 608, 607, 613, 637, 0, 250, 253, 0, 499, 1402, 1429, 0, 250, 307, 1429, 0, 142,
      607, 0, 139, 607, 0, 34, 37, 0, 115, 0, 0, 139, 166, 0, 638, 139, 166, 0, 614, 139, 166,
      0, 139, 142, 0, 418, 421, 0, 418, 499, 1429, 0, 307, 1378, 1429, 0, 139, 166, 0, 608, 166, 0,
      607, 613, 637, 0, 418, 421, 0, 418, 499, 1429, 0, 307, 1378, 1429, 0, 166, 607, 0, 0, 638, 614,
      139, 142, 0, 418, 421, 0, 418, 499, 1429, 0, 307, 1378, 1429, 0, 608, 607, 613, 637, 0, 418, 421,
      0, 418, 499, 1429, 0, 307, 1378, 1429, 0, 142, 607, 0, 139, 607, 0, 139, 0, 166, 607, 0, 139,
      607, 0, 112, 115, 0, 0, 638, 614, 139, 142, 0, 418, 421, 0, 418, 499, 1429, 0, 307, 1378, 1429,
      0, 608, 607, 613, 637, 0, 418, 421, 0, 418, 499, 1429, 0, 307, 1378, 1429, 0, 142, 607, 0, 139,
      607, 0, 31, 37, 61, 0, 31, 34, 58, 0, 31, 34, 58, 0, 31, 34, 58, 0, 31, 34, 58,
      0, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58,
      0, 34, 58, 0, 31, 34, 58, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders16_valid : (orders16.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders17 : List (List ℕ × List ℕ) := [
  ([6, 6, 7, 6, 5, 4, 4], [0, 58, 85, 0, 58, 61, 0, 112, 0, 0, 139, 142, 0, 638, 139, 142, 0, 278, 139, 142, 0,
      166, 0, 250, 253, 277, 0, 496, 1402, 1429, 0, 166, 250, 0, 139, 142, 0, 251, 0, 638, 278, 166,
      0, 250, 253, 277, 0, 496, 1402, 1429, 0, 166, 250, 0, 251, 166, 250, 0, 250, 277, 637, 0, 250,
      253, 277, 0, 496, 1402, 1429, 0, 250, 277, 637, 0, 166, 250, 0, 142, 0, 250, 277, 637, 0, 250,
      253, 277, 0, 496, 1402, 1429, 0, 139, 250, 0, 139, 0, 250, 277, 637, 0, 166, 250, 0, 139, 250,
      0, 112, 115, 0, 0, 638, 278, 166, 0, 250, 253, 277, 0, 496, 1402, 1429, 0, 166, 250, 0, 251,
      166, 250, 0, 250, 277, 637, 0, 250, 253, 277, 0, 496, 1402, 1429, 0, 250, 277, 637, 0, 166, 250,
      0, 34, 85, 0, 34, 37, 0, 112, 0, 0, 139, 142, 0, 470, 139, 142, 0, 614, 139, 142, 0,
      166, 0, 418, 421, 469, 0, 304, 1378, 1429, 0, 166, 418, 0, 139, 142, 0, 608, 0, 470, 614, 166,
      0, 418, 421, 469, 0, 304, 1378, 1429, 0, 166, 418, 0, 608, 166, 607, 0, 607, 613, 469, 0, 418,
      421, 469, 0, 304, 1378, 1429, 0, 607, 613, 469, 0, 166, 418, 0, 142, 0, 607, 613, 469, 0, 418,
      421, 469, 0, 304, 1378, 1429, 0, 139, 607, 0, 139, 0, 607, 613, 469, 0, 166, 418, 0, 139, 607,
      0, 112, 115, 0, 0, 470, 614, 166, 0, 418, 421, 469, 0, 304, 1378, 1429, 0, 166, 418, 0, 608,
      166, 607, 0, 607, 613, 469, 0, 418, 421, 469, 0, 304, 1378, 1429, 0, 607, 613, 469, 0, 166, 418,
      0, 0, 58, 61, 0, 112, 0, 0, 139, 142, 0, 638, 139, 142, 0, 614, 139, 142, 0, 166, 0,
      250, 253, 0, 496, 1402, 1429, 0, 250, 304, 1429, 0, 166, 250, 0, 139, 142, 0, 608, 0, 638, 614,
      166, 0, 250, 253, 0, 496, 1402, 1429, 0, 250, 304, 1429, 0, 166, 250, 0, 608, 166, 607, 0, 607,
      613, 637, 0, 250, 253, 0, 496, 1402, 1429, 0, 250, 304, 1429, 0, 607, 613, 637, 0, 166, 250, 0,
      142, 0, 607, 613, 637, 0, 250, 253, 0, 496, 1402, 1429, 0, 250, 304, 1429, 0, 139, 607, 0, 139,
      0, 607, 613, 637, 0, 166, 250, 0, 139, 607, 0, 112, 115, 0, 0, 638, 614, 166, 0, 250, 253,
      0, 496, 1402, 1429, 0, 250, 304, 1429, 0, 166, 250, 0, 608, 166, 607, 0, 607, 613, 637, 0, 250,
      253, 0, 496, 1402, 1429, 0, 250, 304, 1429, 0, 607, 613, 637, 0, 166, 250, 0, 34, 37, 0, 112,
      0, 0, 139, 142, 0, 638, 139, 142, 0, 614, 139, 142, 0, 166, 0, 418, 421, 0, 418, 496, 1429,
      0, 304, 1378, 1429, 0, 166, 418, 0, 139, 142, 0, 608, 0, 638, 614, 166, 0, 418, 421, 0, 418,
      496, 1429, 0, 304, 1378, 1429, 0, 166, 418, 0, 608, 166, 607, 0, 607, 613, 637, 0, 418, 421, 0,
      418, 496, 1429, 0, 304, 1378, 1429, 0, 607, 613, 637, 0, 166, 418, 0, 142, 0, 607, 613, 637, 0,
      418, 421, 0, 418, 496, 1429, 0, 304, 1378, 1429, 0, 139, 607, 0, 139, 0, 607, 613, 637, 0, 166,
      418, 0, 139, 607, 0, 112, 115, 0, 0, 638, 614, 166, 0, 418, 421, 0, 418, 496, 1429, 0, 304,
      1378, 1429, 0, 166, 418, 0, 608, 166, 607, 0, 607, 613, 637, 0, 418, 421, 0, 418, 496, 1429, 0,
      304, 1378, 1429, 0, 607, 613, 637, 0, 166, 418, 0, 31, 37, 61, 0, 31, 34, 58, 0, 31, 34,
      58, 0, 31, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31,
      34, 58, 0, 34, 58, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0]),
  ([6, 6, 7, 7, 4, 4, 4], [85, 0, 37, 61, 0, 31, 34, 58, 0, 34, 58, 0, 31, 34, 58, 0]),
  ([6, 6, 8, 4, 5, 5, 4], [34, 58, 0, 34, 58, 0, 31, 34, 58, 0]),
  ([6, 6, 8, 4, 6, 4, 4], [34, 58, 0, 34, 58, 0, 31, 34, 58, 0]),
  ([6, 6, 8, 5, 4, 5, 4], [34, 58, 0, 34, 58, 0, 31, 34, 58, 0]),
  ([6, 6, 8, 5, 5, 4, 4], [34, 58, 0, 34, 58, 0, 31, 34, 58, 0]),
  ([6, 6, 8, 6, 4, 4, 4], [34, 58, 0, 34, 58, 0, 31, 34, 58, 0]),
  ([6, 7, 4, 6, 6, 5, 4], [0, 61, 64, 0, 112, 0, 139, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 253, 256, 496, 0,
      253, 256, 304, 0, 907, 1405, 1408, 0, 166, 253, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0, 253,
      256, 496, 0, 253, 256, 304, 0, 907, 1405, 1408, 0, 85, 88, 0, 166, 253, 0, 88, 139, 0, 85,
      88, 0, 253, 256, 496, 0, 253, 256, 304, 0, 907, 1405, 1408, 0, 112, 115, 0, 0, 85, 166, 0,
      85, 166, 0, 166, 0, 253, 256, 496, 0, 253, 256, 304, 0, 1075, 1405, 1408, 0, 166, 253, 0, 88,
      166, 0, 85, 166, 0, 85, 88, 0, 253, 256, 496, 0, 253, 256, 304, 0, 1075, 1405, 1408, 0, 85,
      88, 0, 166, 253, 0, 0, 112, 0, 139, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 421, 424,
      496, 0, 304, 0, 907, 1405, 1408, 0, 304, 1375, 1408, 0, 304, 1375, 1405, 0, 166, 421, 0, 88, 166,
      0, 85, 166, 0, 85, 88, 0, 421, 424, 496, 0, 304, 0, 907, 1405, 1408, 0, 304, 1375, 1408, 0,
      304, 1375, 1405, 0, 85, 88, 0, 166, 421, 0, 88, 139, 0, 85, 88, 0, 421, 424, 496, 0, 304,
      0, 907, 1405, 1408, 0, 304, 1375, 1408, 0, 304, 1375, 1405, 0, 112, 115, 0, 0, 85, 166, 0, 85,
      166, 0, 166, 0, 421, 424, 496, 0, 304, 0, 1075, 1405, 1408, 0, 304, 1375, 1408, 0, 304, 1375, 1405,
      0, 166, 421, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0, 421, 424, 496, 0, 304, 0, 1075, 1405,
      1408, 0, 304, 1375, 1408, 0, 304, 1375, 1405, 0, 85, 88, 0, 166, 421, 0, 37, 40, 112, 0, 31,
      112, 0, 31, 40, 0, 139, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 799, 424, 496, 0, 799,
      808, 0, 799, 907, 1408, 0, 331, 1375, 1408, 0, 166, 799, 0, 88, 166, 0, 85, 166, 0, 85, 88,
      0, 799, 424, 496, 0, 799, 808, 0, 799, 907, 1408, 0, 331, 1375, 1408, 0, 85, 88, 0, 166, 799,
      0, 88, 139, 0, 85, 88, 0, 799, 424, 496, 0, 799, 808, 0, 799, 907, 1408, 0, 331, 1375, 1408,
      0, 31, 37, 0, 112, 115, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 421, 991, 496, 0, 991,
      997, 0, 991, 1075, 1405, 0, 304, 1375, 1405, 0, 166, 421, 0, 88, 166, 0, 85, 166, 0, 85, 88,
      0, 421, 991, 496, 0, 991, 997, 0, 991, 1075, 1405, 0, 304, 1375, 1405, 0, 85, 88, 0, 166, 421,
      0, 31, 112, 0, 31, 112, 0, 31, 61, 0, 31, 112, 0, 31, 64, 0, 31, 40, 0, 139, 0,
      0, 85, 166, 0, 85, 166, 0, 166, 0, 799, 424, 832, 0, 799, 808, 832, 0, 331, 1375, 1408, 0,
      166, 799, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0, 799, 424, 832, 0, 799, 808, 832, 0, 331,
      1375, 1408, 0, 85, 88, 0, 166, 799, 0, 88, 139, 0, 85, 88, 0, 799, 424, 832, 0, 799, 808,
      832, 0, 331, 1375, 1408, 0, 31, 61, 0, 31, 37, 0, 112, 115, 0, 0, 85, 166, 0, 85, 166,
      0, 166, 0, 421, 991, 1021, 0, 991, 997, 1021, 0, 304, 1375, 1405, 0, 166, 421, 0, 88, 166, 0,
      85, 166, 0, 85, 88, 0, 421, 991, 1021, 0, 991, 997, 1021, 0, 304, 1375, 1405, 0, 85, 88, 0,
      166, 421, 0, 31, 61, 0, 31, 112, 0, 31, 61, 0, 31, 112, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders17_valid : (orders17.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders18 : List (List ℕ × List ℕ) := [
  ([6, 7, 4, 7, 5, 5, 4], [61, 0, 37, 0, 112, 115, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 421, 0, 139, 421,
      0, 139, 0, 85, 166, 0, 85, 139, 0, 85, 0, 166, 421, 0, 85, 166, 0, 85, 0, 139, 421,
      0, 85, 139, 0, 85, 139, 0, 31, 37, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 799,
      0, 139, 799, 0, 139, 0, 85, 166, 0, 85, 139, 0, 85, 0, 166, 799, 0, 85, 166, 0, 85,
      0, 139, 799, 0, 85, 139, 0, 85, 139, 0, 31, 61, 0, 31, 37, 0, 0, 85, 139, 0, 85,
      139, 0, 139, 0, 166, 799, 0, 139, 799, 0, 139, 0, 85, 166, 0, 85, 139, 0, 85, 0, 166,
      799, 0, 85, 166, 0, 85, 0, 139, 799, 0, 85, 139, 0, 85, 139, 0]),
  ([6, 7, 4, 7, 6, 4, 4], [61, 0, 37, 112, 0, 31, 37, 0, 0, 1022, 85, 139, 0, 139, 142, 0, 799, 496, 0, 166, 799,
      0, 166, 421, 0, 88, 139, 0, 85, 88, 0, 166, 421, 0, 85, 0, 799, 496, 0, 166, 799, 0,
      166, 421, 0, 85, 88, 0, 166, 421, 0, 85, 142, 0, 85, 139, 0, 31, 61, 0, 31, 37, 0,
      0, 1022, 85, 139, 0, 139, 142, 0, 799, 832, 0, 166, 799, 0, 166, 421, 0, 88, 139, 0, 85,
      88, 0, 166, 421, 0, 85, 0, 799, 832, 0, 166, 799, 0, 166, 421, 0, 85, 88, 0, 166, 421,
      0, 85, 142, 0, 85, 139, 0]),
  ([6, 7, 5, 5, 6, 5, 4], [0, 64, 0, 0, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 112, 139, 0,
      112, 115, 0, 166, 0, 257, 166, 256, 0, 88, 139, 0, 88, 91, 0, 166, 0, 257, 166, 256, 0,
      0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115, 0, 166, 0, 257, 166, 256, 0, 88, 91, 0,
      166, 0, 257, 166, 256, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0,
      85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 58, 61, 0, 0, 85, 88, 112, 0, 85, 88,
      112, 0, 112, 115, 0, 166, 0, 257, 166, 256, 0, 88, 91, 0, 166, 0, 257, 166, 256, 0, 85,
      91, 115, 0, 85, 88, 112, 0, 85, 88, 112, 0, 0, 0, 88, 112, 0, 85, 88, 112, 0, 88,
      112, 0, 85, 88, 112, 0, 112, 139, 0, 112, 115, 0, 166, 0, 425, 166, 424, 0, 88, 139, 0,
      88, 91, 0, 166, 0, 425, 166, 424, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115, 0,
      166, 0, 425, 166, 424, 0, 88, 91, 0, 166, 0, 425, 166, 424, 0, 85, 91, 115, 0, 85, 88,
      112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 40,
      0, 88, 112, 0, 85, 88, 112, 0, 31, 34, 0, 85, 88, 112, 0, 31, 40, 0, 112, 139, 0,
      112, 115, 0, 166, 0, 425, 166, 424, 0, 31, 40, 0, 88, 139, 0, 88, 91, 0, 166, 0, 425,
      166, 424, 0, 31, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115, 0, 166, 0, 992, 166,
      991, 0, 88, 91, 0, 166, 0, 992, 166, 991, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 88,
      112, 0, 31, 34, 0, 85, 88, 112, 0, 31, 40, 0, 88, 112, 0, 85, 88, 112, 0, 31, 40,
      0, 88, 112, 0, 85, 88, 112, 0, 31, 64, 0, 31, 40, 0, 112, 139, 0, 112, 115, 0, 166,
      0, 425, 166, 424, 0, 31, 64, 0, 31, 40, 0, 88, 139, 0, 88, 91, 0, 166, 0, 425, 166,
      424, 0, 31, 0, 58, 61, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115, 0, 166, 0,
      992, 166, 991, 0, 88, 91, 0, 166, 0, 992, 166, 991, 0, 85, 91, 115, 0, 85, 88, 112, 0,
      85, 88, 112, 0, 31, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115, 0, 166, 0, 992,
      166, 991, 0, 88, 91, 0, 166, 0, 992, 166, 991, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85,
      88, 112, 0, 31, 34, 0, 85, 88, 112, 0, 31, 64, 0, 31, 40, 0, 88, 112, 0, 85, 88,
      112, 0, 31, 64, 0, 31, 40, 0, 88, 112, 0, 85, 88, 112, 0]),
  ([6, 7, 5, 6, 5, 5, 4], [0, 61, 0, 0, 85, 112, 0, 85, 139, 0, 85, 112, 0, 85, 139, 0, 112, 115, 0, 139, 0,
      166, 0, 254, 166, 253, 0, 139, 142, 0, 254, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 0,
      254, 166, 253, 0, 139, 142, 0, 254, 88, 91, 139, 0, 85, 91, 0, 166, 0, 254, 166, 253, 0,
      85, 88, 0, 139, 142, 0, 254, 85, 139, 0, 85, 115, 0, 85, 91, 0, 166, 0, 254, 166, 253,
      0, 85, 112, 0, 85, 88, 0, 139, 142, 0, 254, 85, 112, 0, 85, 139, 0, 58, 61, 0, 0,
      85, 139, 0, 85, 139, 0, 139, 0, 166, 0, 254, 166, 253, 0, 139, 142, 0, 254, 88, 91, 139,
      0, 85, 91, 0, 166, 0, 254, 166, 253, 0, 85, 88, 0, 139, 142, 0, 254, 85, 139, 0, 0,
      0, 85, 112, 0, 85, 139, 0, 85, 112, 0, 85, 139, 0, 112, 115, 0, 139, 0, 166, 0, 422,
      166, 421, 0, 139, 142, 0, 422, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 0, 422, 166, 421,
      0, 139, 142, 0, 422, 88, 91, 139, 0, 85, 91, 0, 166, 0, 422, 166, 421, 0, 85, 88, 0,
      139, 142, 0, 422, 85, 139, 0, 85, 115, 0, 85, 91, 0, 166, 0, 422, 166, 421, 0, 85, 112,
      0, 85, 88, 0, 139, 142, 0, 422, 85, 112, 0, 85, 139, 0, 37, 0, 85, 112, 0, 85, 139,
      0, 31, 34, 0, 85, 139, 0, 31, 37, 0, 112, 115, 0, 139, 0, 166, 0, 422, 166, 421, 0,
      139, 142, 0, 422, 31, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 0, 800, 166, 799, 0,
      139, 142, 0, 800, 88, 91, 139, 0, 85, 91, 0, 166, 0, 800, 166, 799, 0, 85, 88, 0, 139,
      142, 0, 800, 85, 139, 0, 31, 34, 0, 85, 139, 0, 31, 37, 0, 85, 115, 0, 85, 91, 0,
      166, 0, 422, 166, 421, 0, 31, 37, 0, 85, 112, 0, 85, 88, 0, 139, 142, 0, 422, 31, 37,
      0, 85, 112, 0, 85, 139, 0, 31, 61, 0, 31, 37, 0, 112, 115, 0, 139, 0, 166, 0, 422,
      166, 421, 0, 139, 142, 0, 422, 31, 0, 58, 61, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0,
      166, 0, 800, 166, 799, 0, 139, 142, 0, 800, 88, 91, 139, 0, 85, 91, 0, 166, 0, 800, 166,
      799, 0, 85, 88, 0, 139, 142, 0, 800, 85, 139, 0, 31, 0, 0, 85, 139, 0, 85, 139, 0,
      139, 0, 166, 0, 800, 166, 799, 0, 139, 142, 0, 800, 88, 91, 139, 0, 85, 91, 0, 166, 0,
      800, 166, 799, 0, 85, 88, 0, 139, 142, 0, 800, 85, 139, 0, 31, 34, 0, 85, 139, 0, 31,
      61, 0, 31, 37, 0, 85, 115, 0, 85, 91, 0, 166, 0, 422, 166, 421, 0, 31, 61, 0, 31,
      37, 0, 85, 112, 0, 85, 88, 0, 139, 142, 0, 422, 31, 61, 0, 31, 37, 0, 85, 112, 0,
      85, 139, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders18_valid : (orders18.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders19 : List (List ℕ × List ℕ) := [
  ([6, 7, 5, 6, 6, 4, 4], [0, 61, 64, 0, 112, 0, 88, 0, 139, 142, 0, 0, 497, 166, 0, 253, 256, 304, 0, 856, 1405,
      1408, 0, 166, 253, 0, 166, 253, 0, 257, 254, 253, 256, 496, 0, 253, 256, 304, 0, 856, 1405, 1408,
      0, 253, 256, 496, 0, 166, 253, 0, 85, 88, 0, 0, 497, 166, 0, 253, 256, 304, 0, 1045, 1405,
      1408, 0, 166, 253, 0, 166, 253, 0, 257, 254, 253, 256, 496, 0, 253, 256, 304, 0, 1045, 1405, 1408,
      0, 253, 256, 496, 0, 166, 253, 0, 85, 112, 0, 85, 88, 0, 0, 497, 166, 0, 253, 256, 304,
      0, 1045, 1405, 1408, 0, 166, 253, 0, 166, 253, 0, 257, 254, 253, 256, 496, 0, 253, 256, 304, 0,
      1045, 1405, 1408, 0, 253, 256, 496, 0, 166, 253, 0, 0, 112, 0, 88, 0, 139, 142, 0, 0, 497,
      166, 0, 304, 0, 856, 1405, 1408, 0, 280, 1375, 1408, 0, 277, 1375, 1405, 0, 166, 304, 0, 166, 421,
      0, 425, 422, 421, 424, 496, 0, 304, 0, 856, 1405, 1408, 0, 280, 1375, 1408, 0, 277, 1375, 1405, 0,
      421, 424, 496, 0, 166, 304, 0, 85, 88, 0, 0, 497, 166, 0, 304, 0, 1045, 1405, 1408, 0, 280,
      1375, 1408, 0, 277, 1375, 1405, 0, 166, 304, 0, 166, 421, 0, 425, 422, 421, 424, 496, 0, 304, 0,
      1045, 1405, 1408, 0, 280, 1375, 1408, 0, 277, 1375, 1405, 0, 421, 424, 496, 0, 166, 304, 0, 85, 112,
      0, 85, 88, 0, 0, 497, 166, 0, 304, 0, 1045, 1405, 1408, 0, 280, 1375, 1408, 0, 277, 1375, 1405,
      0, 166, 304, 0, 166, 421, 0, 425, 422, 421, 424, 496, 0, 304, 0, 1045, 1405, 1408, 0, 280, 1375,
      1408, 0, 277, 1375, 1405, 0, 421, 424, 496, 0, 166, 304, 0, 37, 40, 112, 0, 31, 112, 0, 31,
      40, 0, 88, 0, 139, 142, 0, 0, 497, 166, 0, 799, 808, 0, 799, 856, 1408, 0, 280, 1375, 1408,
      0, 166, 799, 0, 166, 799, 0, 425, 800, 799, 424, 496, 0, 799, 808, 0, 799, 856, 1408, 0, 280,
      1375, 1408, 0, 799, 424, 496, 0, 166, 799, 0, 85, 88, 0, 0, 497, 166, 0, 799, 808, 0, 799,
      1045, 1408, 0, 280, 1375, 1408, 0, 166, 799, 0, 166, 799, 0, 425, 800, 799, 424, 496, 0, 799, 808,
      0, 799, 1045, 1408, 0, 280, 1375, 1408, 0, 799, 424, 496, 0, 166, 799, 0, 31, 37, 0, 85, 112,
      0, 85, 88, 0, 0, 497, 166, 0, 991, 997, 0, 991, 1045, 1405, 0, 277, 1375, 1405, 0, 166, 991,
      0, 166, 421, 0, 992, 422, 421, 991, 496, 0, 991, 997, 0, 991, 1045, 1405, 0, 277, 1375, 1405, 0,
      421, 991, 496, 0, 166, 991, 0, 31, 112, 0, 31, 112, 0, 31, 61, 0, 31, 112, 0, 31, 64,
      0, 31, 40, 0, 88, 0, 139, 142, 0, 0, 833, 166, 0, 799, 808, 832, 0, 280, 1375, 1408, 0,
      166, 799, 0, 166, 799, 0, 425, 800, 799, 424, 832, 0, 799, 808, 832, 0, 280, 1375, 1408, 0, 799,
      424, 832, 0, 166, 799, 0, 85, 88, 0, 0, 833, 166, 0, 799, 808, 832, 0, 280, 1375, 1408, 0,
      166, 799, 0, 166, 799, 0, 425, 800, 799, 424, 832, 0, 799, 808, 832, 0, 280, 1375, 1408, 0, 799,
      424, 832, 0, 166, 799, 0, 31, 61, 0, 31, 37, 0, 85, 112, 0, 85, 88, 0, 0, 1022, 166,
      0, 991, 997, 1021, 0, 277, 1375, 1405, 0, 166, 991, 0, 166, 421, 0, 992, 422, 421, 991, 1021, 0,
      991, 997, 1021, 0, 277, 1375, 1405, 0, 421, 991, 1021, 0, 166, 991, 0, 31, 61, 0, 31, 112, 0,
      31, 61, 0, 31, 112, 0]),
  ([6, 7, 5, 7, 4, 5, 4], [61, 0, 37, 0, 85, 115, 0, 85, 0, 0, 1214, 139, 166, 0, 139, 142, 0, 277, 1405, 0, 277,
      1375, 1405, 0, 139, 421, 0, 139, 166, 0, 422, 166, 421, 0, 422, 139, 421, 0, 85, 91, 0, 139,
      166, 0, 422, 31, 37, 0, 85, 0, 0, 1214, 139, 166, 0, 800, 139, 799, 0, 139, 166, 0, 422,
      166, 799, 0, 800, 139, 799, 0, 85, 91, 0, 139, 166, 0, 422, 31, 61, 0, 31, 37, 0, 85,
      0, 0, 1214, 139, 166, 0, 800, 139, 799, 0, 139, 166, 0, 422, 166, 799, 0, 800, 139, 799, 0,
      85, 91, 0, 139, 166, 0, 422]),
  ([6, 7, 5, 7, 5, 4, 4], [61, 0, 37, 0, 85, 112, 0, 85, 0, 0, 1022, 139, 142, 0, 166, 0, 277, 1405, 0, 277, 1375,
      1405, 0, 166, 277, 0, 139, 421, 0, 139, 142, 0, 422, 422, 142, 421, 0, 139, 421, 0, 85, 88,
      0, 139, 142, 0, 422, 31, 37, 0, 85, 0, 0, 1022, 139, 142, 0, 800, 139, 799, 0, 139, 142,
      0, 422, 800, 142, 799, 0, 139, 799, 0, 85, 88, 0, 139, 142, 0, 422, 31, 61, 0, 31, 37,
      0, 85, 0, 0, 1022, 139, 142, 0, 800, 139, 799, 0, 139, 142, 0, 422, 800, 142, 799, 0, 139,
      799, 0, 85, 88, 0, 139, 142, 0, 422])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders19_valid : (orders19.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders20 : List (List ℕ × List ℕ) := [
  ([6, 7, 6, 4, 6, 5, 4], [0, 58, 64, 0, 88, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 250,
      256, 472, 0, 250, 256, 280, 0, 715, 1402, 1408, 0, 166, 250, 0, 115, 166, 0, 251, 112, 0, 250,
      256, 472, 0, 250, 256, 280, 0, 715, 1402, 1408, 0, 251, 112, 115, 0, 166, 250, 0, 112, 139, 0,
      112, 0, 250, 256, 472, 0, 250, 256, 280, 0, 715, 1402, 1408, 0, 251, 88, 91, 0, 0, 112, 166,
      0, 112, 166, 0, 112, 166, 0, 166, 0, 250, 256, 472, 0, 250, 256, 280, 0, 1051, 1402, 1408, 0,
      166, 250, 0, 115, 166, 0, 251, 112, 0, 250, 256, 472, 0, 250, 256, 280, 0, 1051, 1402, 1408, 0,
      251, 112, 115, 0, 166, 250, 0, 0, 88, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166,
      0, 166, 0, 418, 424, 472, 0, 280, 0, 715, 1402, 1408, 0, 280, 1375, 1408, 0, 280, 1375, 1402, 0,
      166, 418, 0, 115, 166, 0, 419, 112, 0, 418, 424, 472, 0, 280, 0, 715, 1402, 1408, 0, 280, 1375,
      1408, 0, 280, 1375, 1402, 0, 419, 112, 115, 0, 166, 418, 0, 112, 139, 0, 112, 0, 418, 424, 472,
      0, 280, 0, 715, 1402, 1408, 0, 280, 1375, 1408, 0, 280, 1375, 1402, 0, 419, 88, 91, 0, 0, 112,
      166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 418, 424, 472, 0, 280, 0, 1051, 1402, 1408, 0, 280,
      1375, 1408, 0, 280, 1375, 1402, 0, 166, 418, 0, 115, 166, 0, 419, 112, 0, 418, 424, 472, 0, 280,
      0, 1051, 1402, 1408, 0, 280, 1375, 1408, 0, 280, 1375, 1402, 0, 419, 112, 115, 0, 166, 418, 0, 34,
      40, 88, 0, 31, 40, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 607,
      424, 472, 0, 607, 616, 0, 607, 715, 1408, 0, 331, 1375, 1408, 0, 166, 607, 0, 115, 166, 0, 608,
      112, 0, 607, 424, 472, 0, 607, 616, 0, 607, 715, 1408, 0, 331, 1375, 1408, 0, 608, 112, 115, 0,
      166, 607, 0, 112, 139, 0, 112, 0, 607, 424, 472, 0, 607, 616, 0, 607, 715, 1408, 0, 331, 1375,
      1408, 0, 608, 31, 88, 0, 31, 34, 0, 88, 91, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166,
      0, 166, 0, 418, 991, 472, 0, 991, 994, 0, 991, 1051, 1402, 0, 280, 1375, 1402, 0, 166, 418, 0,
      115, 166, 0, 419, 112, 0, 418, 991, 472, 0, 991, 994, 0, 991, 1051, 1402, 0, 280, 1375, 1402, 0,
      419, 112, 115, 0, 166, 418, 0, 31, 88, 0, 31, 88, 0, 31, 64, 0, 31, 40, 0, 139, 0,
      0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 607, 424, 640, 0, 607, 616, 640, 0, 331,
      1375, 1408, 0, 166, 607, 0, 115, 166, 0, 608, 112, 0, 607, 424, 640, 0, 607, 616, 640, 0, 331,
      1375, 1408, 0, 608, 112, 115, 0, 166, 607, 0, 112, 139, 0, 112, 0, 607, 424, 640, 0, 607, 616,
      640, 0, 331, 1375, 1408, 0, 608, 31, 58, 0, 31, 88, 0, 31, 58, 0, 31, 34, 0, 88, 91,
      0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 418, 991, 1018, 0, 991, 994, 1018, 0,
      280, 1375, 1402, 0, 166, 418, 0, 115, 166, 0, 419, 112, 0, 418, 991, 1018, 0, 991, 994, 1018, 0,
      280, 1375, 1402, 0, 419, 112, 115, 0, 166, 418, 0, 31, 58, 0, 31, 88, 0, 31, 58, 0, 31,
      88, 0]),
  ([6, 7, 6, 5, 5, 5, 4], [0, 58, 0, 0, 85, 88, 0, 112, 115, 139, 0, 85, 88, 0, 112, 115, 139, 0, 0, 112, 115,
      139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 251, 166, 250, 0, 139, 142, 0,
      251, 115, 0, 166, 0, 251, 166, 250, 0, 112, 115, 0, 251, 112, 0, 139, 142, 0, 251, 112, 115,
      0, 251, 112, 115, 139, 0, 88, 91, 0, 139, 0, 166, 0, 251, 166, 250, 0, 139, 142, 0, 251,
      85, 91, 0, 115, 0, 166, 0, 251, 166, 250, 0, 112, 115, 0, 251, 85, 88, 0, 112, 0, 139,
      142, 0, 251, 112, 115, 0, 251, 85, 88, 0, 112, 115, 139, 0, 58, 61, 0, 0, 112, 115, 139,
      0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 251, 166, 250, 0, 139, 142, 0, 251,
      115, 0, 166, 0, 251, 166, 250, 0, 112, 115, 0, 251, 112, 0, 139, 142, 0, 251, 112, 115, 0,
      251, 112, 115, 139, 0, 0, 0, 85, 88, 0, 112, 115, 139, 0, 85, 88, 0, 112, 115, 139, 0,
      0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 419, 166, 418, 0,
      139, 142, 0, 419, 115, 0, 166, 0, 419, 166, 418, 0, 112, 115, 0, 419, 112, 0, 139, 142, 0,
      419, 112, 115, 0, 419, 112, 115, 139, 0, 88, 91, 0, 139, 0, 166, 0, 419, 166, 418, 0, 139,
      142, 0, 419, 85, 91, 0, 115, 0, 166, 0, 419, 166, 418, 0, 112, 115, 0, 419, 85, 88, 0,
      112, 0, 139, 142, 0, 419, 112, 115, 0, 419, 85, 88, 0, 112, 115, 139, 0, 34, 0, 85, 88,
      0, 112, 115, 139, 0, 31, 34, 0, 112, 115, 139, 0, 31, 0, 0, 112, 115, 139, 0, 112, 115,
      139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 608, 166, 607, 0, 139, 142, 0, 608, 115, 0, 166,
      0, 608, 166, 607, 0, 112, 115, 0, 608, 112, 0, 139, 142, 0, 608, 112, 115, 0, 608, 112, 115,
      139, 0, 31, 34, 0, 112, 115, 139, 0, 31, 34, 0, 88, 91, 0, 139, 0, 166, 0, 419, 166,
      418, 0, 139, 142, 0, 419, 31, 34, 0, 85, 91, 0, 115, 0, 166, 0, 419, 166, 418, 0, 112,
      115, 0, 419, 31, 34, 0, 85, 88, 0, 112, 0, 139, 142, 0, 419, 112, 115, 0, 419, 31, 34,
      0, 85, 88, 0, 112, 115, 139, 0, 31, 0, 58, 61, 0, 0, 112, 115, 139, 0, 112, 115, 139,
      0, 112, 115, 139, 0, 139, 0, 166, 0, 608, 166, 607, 0, 139, 142, 0, 608, 115, 0, 166, 0,
      608, 166, 607, 0, 112, 115, 0, 608, 112, 0, 139, 142, 0, 608, 112, 115, 0, 608, 112, 115, 139,
      0, 31, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 608,
      166, 607, 0, 139, 142, 0, 608, 115, 0, 166, 0, 608, 166, 607, 0, 112, 115, 0, 608, 112, 0,
      139, 142, 0, 608, 112, 115, 0, 608, 112, 115, 139, 0, 31, 34, 0, 112, 115, 139, 0, 31, 58,
      0, 31, 34, 0, 88, 91, 0, 139, 0, 166, 0, 419, 166, 418, 0, 139, 142, 0, 419, 31, 58,
      0, 31, 34, 0, 85, 91, 0, 115, 0, 166, 0, 419, 166, 418, 0, 112, 115, 0, 419, 31, 58,
      0, 31, 34, 0, 85, 88, 0, 112, 0, 139, 142, 0, 419, 112, 115, 0, 419, 31, 58, 0, 31,
      34, 0, 85, 88, 0, 112, 115, 139, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders20_valid : (orders20.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders21 : List (List ℕ × List ℕ) := [
  ([6, 7, 6, 5, 6, 4, 4], [0, 58, 64, 0, 88, 0, 112, 0, 139, 142, 0, 0, 473, 166, 0, 250, 256, 280, 0, 688, 1402,
      1408, 0, 166, 250, 0, 257, 166, 250, 0, 251, 250, 256, 472, 0, 250, 256, 280, 0, 688, 1402, 1408,
      0, 250, 256, 472, 0, 166, 250, 0, 112, 0, 0, 473, 166, 0, 250, 256, 280, 0, 688, 1402, 1408,
      0, 166, 250, 0, 257, 166, 250, 0, 251, 250, 256, 472, 0, 250, 256, 280, 0, 688, 1402, 1408, 0,
      250, 256, 472, 0, 166, 250, 0, 112, 115, 0, 251, 85, 88, 0, 112, 0, 0, 473, 166, 0, 250,
      256, 280, 0, 1045, 1402, 1408, 0, 166, 250, 0, 257, 166, 250, 0, 251, 250, 256, 472, 0, 250, 256,
      280, 0, 1045, 1402, 1408, 0, 250, 256, 472, 0, 166, 250, 0, 112, 115, 0, 251, 0, 88, 0, 112,
      0, 139, 142, 0, 0, 473, 166, 0, 280, 0, 688, 1402, 1408, 0, 280, 1375, 1408, 0, 277, 1375, 1402,
      0, 166, 280, 0, 425, 166, 418, 0, 419, 418, 424, 472, 0, 280, 0, 688, 1402, 1408, 0, 280, 1375,
      1408, 0, 277, 1375, 1402, 0, 418, 424, 472, 0, 166, 280, 0, 112, 0, 0, 473, 166, 0, 280, 0,
      688, 1402, 1408, 0, 280, 1375, 1408, 0, 277, 1375, 1402, 0, 166, 280, 0, 425, 166, 418, 0, 419, 418,
      424, 472, 0, 280, 0, 688, 1402, 1408, 0, 280, 1375, 1408, 0, 277, 1375, 1402, 0, 418, 424, 472, 0,
      166, 280, 0, 112, 115, 0, 419, 85, 88, 0, 112, 0, 0, 473, 166, 0, 280, 0, 1045, 1402, 1408,
      0, 280, 1375, 1408, 0, 277, 1375, 1402, 0, 166, 280, 0, 425, 166, 418, 0, 419, 418, 424, 472, 0,
      280, 0, 1045, 1402, 1408, 0, 280, 1375, 1408, 0, 277, 1375, 1402, 0, 418, 424, 472, 0, 166, 280, 0,
      112, 115, 0, 419, 34, 40, 88, 0, 31, 40, 0, 112, 0, 139, 142, 0, 0, 473, 166, 0, 607,
      616, 0, 607, 688, 1408, 0, 304, 1375, 1408, 0, 166, 607, 0, 425, 166, 607, 0, 608, 607, 424, 472,
      0, 607, 616, 0, 607, 688, 1408, 0, 304, 1375, 1408, 0, 607, 424, 472, 0, 166, 607, 0, 112, 0,
      0, 473, 166, 0, 607, 616, 0, 607, 688, 1408, 0, 304, 1375, 1408, 0, 166, 607, 0, 425, 166, 607,
      0, 608, 607, 424, 472, 0, 607, 616, 0, 607, 688, 1408, 0, 304, 1375, 1408, 0, 607, 424, 472, 0,
      166, 607, 0, 112, 115, 0, 608, 31, 88, 0, 31, 34, 0, 85, 88, 0, 112, 0, 0, 473, 166,
      0, 991, 994, 0, 991, 1045, 1402, 0, 277, 1375, 1402, 0, 166, 991, 0, 992, 166, 418, 0, 419, 418,
      991, 472, 0, 991, 994, 0, 991, 1045, 1402, 0, 277, 1375, 1402, 0, 418, 991, 472, 0, 166, 991, 0,
      112, 115, 0, 419, 31, 88, 0, 31, 88, 0, 31, 64, 0, 31, 40, 0, 112, 0, 139, 142, 0,
      0, 641, 166, 0, 607, 616, 640, 0, 304, 1375, 1408, 0, 166, 607, 0, 425, 166, 607, 0, 608, 607,
      424, 640, 0, 607, 616, 640, 0, 304, 1375, 1408, 0, 607, 424, 640, 0, 166, 607, 0, 112, 0, 0,
      641, 166, 0, 607, 616, 640, 0, 304, 1375, 1408, 0, 166, 607, 0, 425, 166, 607, 0, 608, 607, 424,
      640, 0, 607, 616, 640, 0, 304, 1375, 1408, 0, 607, 424, 640, 0, 166, 607, 0, 112, 115, 0, 608,
      31, 58, 0, 31, 88, 0, 31, 58, 0, 31, 34, 0, 85, 88, 0, 112, 0, 0, 1019, 166, 0,
      991, 994, 1018, 0, 277, 1375, 1402, 0, 166, 991, 0, 992, 166, 418, 0, 419, 418, 991, 1018, 0, 991,
      994, 1018, 0, 277, 1375, 1402, 0, 418, 991, 1018, 0, 166, 991, 0, 112, 115, 0, 419, 31, 58, 0,
      31, 88, 0, 31, 58, 0, 31, 88, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders21_valid : (orders21.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders22 : List (List ℕ × List ℕ) := [
  ([6, 7, 6, 6, 4, 5, 4], [0, 58, 61, 0, 85, 0, 115, 0, 0, 139, 166, 0, 470, 139, 166, 0, 139, 142, 0, 250, 253,
      277, 0, 691, 1402, 1405, 0, 139, 166, 0, 254, 139, 166, 0, 251, 166, 0, 250, 253, 469, 0, 250,
      253, 277, 0, 691, 1402, 1405, 0, 166, 250, 0, 0, 470, 139, 142, 0, 250, 253, 277, 0, 691, 1402,
      1405, 0, 254, 251, 250, 253, 469, 0, 250, 253, 277, 0, 691, 1402, 1405, 0, 142, 250, 0, 139, 250,
      0, 139, 0, 166, 250, 0, 139, 250, 0, 112, 115, 0, 0, 470, 139, 142, 0, 250, 253, 277, 0,
      691, 1402, 1405, 0, 254, 251, 250, 253, 469, 0, 250, 253, 277, 0, 691, 1402, 1405, 0, 142, 250, 0,
      139, 250, 0, 85, 91, 0, 0, 139, 166, 0, 470, 139, 166, 0, 139, 142, 0, 250, 253, 277, 0,
      859, 1402, 1405, 0, 139, 166, 0, 254, 139, 166, 0, 251, 166, 0, 250, 253, 469, 0, 250, 253, 277,
      0, 859, 1402, 1405, 0, 166, 250, 0, 0, 470, 139, 142, 0, 250, 253, 277, 0, 859, 1402, 1405, 0,
      254, 251, 250, 253, 469, 0, 250, 253, 277, 0, 859, 1402, 1405, 0, 142, 250, 0, 139, 250, 0, 139,
      0, 166, 250, 0, 139, 250, 0, 0, 85, 0, 115, 0, 0, 139, 166, 0, 470, 139, 166, 0, 139,
      142, 0, 277, 0, 691, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 139, 166, 0, 422, 139,
      166, 0, 419, 166, 0, 418, 421, 469, 0, 277, 0, 691, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375,
      1402, 0, 166, 418, 0, 0, 470, 139, 142, 0, 277, 0, 691, 1402, 1405, 0, 277, 1375, 1405, 0, 277,
      1375, 1402, 0, 422, 419, 418, 421, 469, 0, 277, 0, 691, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375,
      1402, 0, 142, 418, 0, 139, 418, 0, 139, 0, 166, 418, 0, 139, 418, 0, 112, 115, 0, 0, 470,
      139, 142, 0, 277, 0, 691, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 422, 419, 418, 421,
      469, 0, 277, 0, 691, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 142, 418, 0, 139, 418,
      0, 85, 91, 0, 0, 139, 166, 0, 470, 139, 166, 0, 139, 142, 0, 277, 0, 859, 1402, 1405, 0,
      277, 1375, 1405, 0, 277, 1375, 1402, 0, 139, 166, 0, 422, 139, 166, 0, 419, 166, 0, 418, 421, 469,
      0, 277, 0, 859, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 166, 418, 0, 0, 470, 139,
      142, 0, 277, 0, 859, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 422, 419, 418, 421, 469,
      0, 277, 0, 859, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 142, 418, 0, 139, 418, 0,
      139, 0, 166, 418, 0, 139, 418, 0, 34, 37, 85, 0, 31, 37, 0, 115, 0, 0, 139, 166, 0,
      470, 139, 166, 0, 139, 142, 0, 607, 613, 0, 607, 691, 1405, 0, 307, 1375, 1405, 0, 139, 166, 0,
      422, 139, 166, 0, 608, 166, 0, 607, 421, 469, 0, 607, 613, 0, 607, 691, 1405, 0, 307, 1375, 1405,
      0, 166, 607, 0, 0, 470, 139, 142, 0, 607, 613, 0, 607, 691, 1405, 0, 307, 1375, 1405, 0, 422,
      608, 607, 421, 469, 0, 607, 613, 0, 607, 691, 1405, 0, 307, 1375, 1405, 0, 142, 607, 0, 139, 607,
      0, 139, 0, 166, 607, 0, 139, 607, 0, 112, 115, 0, 0, 470, 139, 142, 0, 607, 613, 0, 607,
      691, 1405, 0, 307, 1375, 1405, 0, 422, 608, 607, 421, 469, 0, 607, 613, 0, 607, 691, 1405, 0, 307,
      1375, 1405, 0, 142, 607, 0, 139, 607, 0, 31, 34, 0, 85, 91, 0, 0, 139, 166, 0, 470, 139,
      166, 0, 139, 142, 0, 799, 802, 0, 799, 859, 1402, 0, 277, 1375, 1402, 0, 139, 166, 0, 800, 139,
      166, 0, 419, 166, 0, 418, 799, 469, 0, 799, 802, 0, 799, 859, 1402, 0, 277, 1375, 1402, 0, 166,
      418, 0, 0, 470, 139, 142, 0, 799, 802, 0, 799, 859, 1402, 0, 277, 1375, 1402, 0, 800, 419, 418,
      799, 469, 0, 799, 802, 0, 799, 859, 1402, 0, 277, 1375, 1402, 0, 142, 418, 0, 139, 418, 0, 139,
      0, 166, 418, 0, 139, 418, 0, 31, 85, 0, 31, 85, 0, 31, 85, 0, 31, 61, 0, 31, 37,
      0, 115, 0, 0, 139, 166, 0, 638, 139, 166, 0, 139, 142, 0, 607, 613, 637, 0, 307, 1375, 1405,
      0, 139, 166, 0, 422, 139, 166, 0, 608, 166, 0, 607, 421, 637, 0, 607, 613, 637, 0, 307, 1375,
      1405, 0, 166, 607, 0, 0, 638, 139, 142, 0, 607, 613, 637, 0, 307, 1375, 1405, 0, 422, 608, 607,
      421, 637, 0, 607, 613, 637, 0, 307, 1375, 1405, 0, 142, 607, 0, 139, 607, 0, 139, 0, 166, 607,
      0, 139, 607, 0, 112, 115, 0, 0, 638, 139, 142, 0, 607, 613, 637, 0, 307, 1375, 1405, 0, 422,
      608, 607, 421, 637, 0, 607, 613, 637, 0, 307, 1375, 1405, 0, 142, 607, 0, 139, 607, 0, 31, 58,
      0, 31, 34, 0, 85, 91, 0, 0, 139, 166, 0, 827, 139, 166, 0, 139, 142, 0, 799, 802, 826,
      0, 277, 1375, 1402, 0, 139, 166, 0, 800, 139, 166, 0, 419, 166, 0, 418, 799, 826, 0, 799, 802,
      826, 0, 277, 1375, 1402, 0, 166, 418, 0, 0, 827, 139, 142, 0, 799, 802, 826, 0, 277, 1375, 1402,
      0, 800, 419, 418, 799, 826, 0, 799, 802, 826, 0, 277, 1375, 1402, 0, 142, 418, 0, 139, 418, 0,
      139, 0, 166, 418, 0, 139, 418, 0, 31, 58, 0, 31, 85, 0, 31, 58, 0, 31, 85, 0, 31,
      58, 0, 31, 85, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders22_valid : (orders22.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders23 : List (List ℕ × List ℕ) := [
  ([6, 7, 6, 6, 5, 4, 4], [0, 58, 61, 0, 85, 0, 112, 0, 0, 139, 142, 0, 470, 139, 142, 0, 166, 0, 250, 253, 277,
      0, 688, 1402, 1405, 0, 166, 250, 0, 139, 142, 0, 254, 139, 142, 0, 251, 0, 470, 166, 0, 250,
      253, 277, 0, 688, 1402, 1405, 0, 166, 250, 0, 254, 251, 166, 250, 0, 250, 253, 469, 0, 250, 253,
      277, 0, 688, 1402, 1405, 0, 250, 253, 469, 0, 166, 250, 0, 142, 0, 250, 253, 469, 0, 250, 253,
      277, 0, 688, 1402, 1405, 0, 139, 250, 0, 139, 0, 250, 253, 469, 0, 166, 250, 0, 139, 250, 0,
      112, 115, 0, 0, 470, 166, 0, 250, 253, 277, 0, 688, 1402, 1405, 0, 166, 250, 0, 254, 251, 166,
      250, 0, 250, 253, 469, 0, 250, 253, 277, 0, 688, 1402, 1405, 0, 250, 253, 469, 0, 166, 250, 0,
      85, 88, 0, 0, 139, 142, 0, 470, 139, 142, 0, 166, 0, 250, 253, 277, 0, 856, 1402, 1405, 0,
      166, 250, 0, 139, 142, 0, 254, 139, 142, 0, 251, 0, 470, 166, 0, 250, 253, 277, 0, 856, 1402,
      1405, 0, 166, 250, 0, 254, 251, 166, 250, 0, 250, 253, 469, 0, 250, 253, 277, 0, 856, 1402, 1405,
      0, 250, 253, 469, 0, 166, 250, 0, 142, 0, 250, 253, 469, 0, 250, 253, 277, 0, 856, 1402, 1405,
      0, 139, 250, 0, 139, 0, 250, 253, 469, 0, 166, 250, 0, 139, 250, 0, 0, 85, 0, 112, 0,
      0, 139, 142, 0, 470, 139, 142, 0, 166, 0, 277, 0, 688, 1402, 1405, 0, 277, 1375, 1405, 0, 277,
      1375, 1402, 0, 166, 277, 0, 139, 142, 0, 422, 139, 142, 0, 419, 0, 470, 166, 0, 277, 0, 688,
      1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 166, 277, 0, 422, 419, 166, 418, 0, 418, 421,
      469, 0, 277, 0, 688, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 418, 421, 469, 0, 166,
      277, 0, 142, 0, 418, 421, 469, 0, 277, 0, 688, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402,
      0, 139, 418, 0, 139, 0, 418, 421, 469, 0, 166, 277, 0, 139, 418, 0, 112, 115, 0, 0, 470,
      166, 0, 277, 0, 688, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 166, 277, 0, 422, 419,
      166, 418, 0, 418, 421, 469, 0, 277, 0, 688, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0,
      418, 421, 469, 0, 166, 277, 0, 85, 88, 0, 0, 139, 142, 0, 470, 139, 142, 0, 166, 0, 277,
      0, 856, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 166, 277, 0, 139, 142, 0, 422, 139,
      142, 0, 419, 0, 470, 166, 0, 277, 0, 856, 1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0,
      166, 277, 0, 422, 419, 166, 418, 0, 418, 421, 469, 0, 277, 0, 856, 1402, 1405, 0, 277, 1375, 1405,
      0, 277, 1375, 1402, 0, 418, 421, 469, 0, 166, 277, 0, 142, 0, 418, 421, 469, 0, 277, 0, 856,
      1402, 1405, 0, 277, 1375, 1405, 0, 277, 1375, 1402, 0, 139, 418, 0, 139, 0, 418, 421, 469, 0, 166,
      277, 0, 139, 418, 0, 34, 37, 85, 0, 31, 37, 0, 112, 0, 0, 139, 142, 0, 470, 139, 142,
      0, 166, 0, 607, 613, 0, 607, 688, 1405, 0, 304, 1375, 1405, 0, 166, 607, 0, 139, 142, 0, 422,
      139, 142, 0, 608, 0, 470, 166, 0, 607, 613, 0, 607, 688, 1405, 0, 304, 1375, 1405, 0, 166, 607,
      0, 422, 608, 166, 607, 0, 607, 421, 469, 0, 607, 613, 0, 607, 688, 1405, 0, 304, 1375, 1405, 0,
      607, 421, 469, 0, 166, 607, 0, 142, 0, 607, 421, 469, 0, 607, 613, 0, 607, 688, 1405, 0, 304,
      1375, 1405, 0, 139, 607, 0, 139, 0, 607, 421, 469, 0, 166, 607, 0, 139, 607, 0, 112, 115, 0,
      0, 470, 166, 0, 607, 613, 0, 607, 688, 1405, 0, 304, 1375, 1405, 0, 166, 607, 0, 422, 608, 166,
      607, 0, 607, 421, 469, 0, 607, 613, 0, 607, 688, 1405, 0, 304, 1375, 1405, 0, 607, 421, 469, 0,
      166, 607, 0, 31, 34, 0, 85, 88, 0, 0, 139, 142, 0, 470, 139, 142, 0, 166, 0, 799, 802,
      0, 799, 856, 1402, 0, 277, 1375, 1402, 0, 166, 799, 0, 139, 142, 0, 800, 139, 142, 0, 419, 0,
      470, 166, 0, 799, 802, 0, 799, 856, 1402, 0, 277, 1375, 1402, 0, 166, 799, 0, 800, 419, 166, 418,
      0, 418, 799, 469, 0, 799, 802, 0, 799, 856, 1402, 0, 277, 1375, 1402, 0, 418, 799, 469, 0, 166,
      799, 0, 142, 0, 418, 799, 469, 0, 799, 802, 0, 799, 856, 1402, 0, 277, 1375, 1402, 0, 139, 418,
      0, 139, 0, 418, 799, 469, 0, 166, 799, 0, 139, 418, 0, 31, 85, 0, 31, 85, 0, 31, 85,
      0, 31, 61, 0, 31, 37, 0, 112, 0, 0, 139, 142, 0, 638, 139, 142, 0, 166, 0, 607, 613,
      637, 0, 304, 1375, 1405, 0, 166, 607, 0, 139, 142, 0, 422, 139, 142, 0, 608, 0, 638, 166, 0,
      607, 613, 637, 0, 304, 1375, 1405, 0, 166, 607, 0, 422, 608, 166, 607, 0, 607, 421, 637, 0, 607,
      613, 637, 0, 304, 1375, 1405, 0, 607, 421, 637, 0, 166, 607, 0, 142, 0, 607, 421, 637, 0, 607,
      613, 637, 0, 304, 1375, 1405, 0, 139, 607, 0, 139, 0, 607, 421, 637, 0, 166, 607, 0, 139, 607,
      0, 112, 115, 0, 0, 638, 166, 0, 607, 613, 637, 0, 304, 1375, 1405, 0, 166, 607, 0, 422, 608,
      166, 607, 0, 607, 421, 637, 0, 607, 613, 637, 0, 304, 1375, 1405, 0, 607, 421, 637, 0, 166, 607,
      0, 31, 58, 0, 31, 34, 0, 85, 88, 0, 0, 139, 142, 0, 827, 139, 142, 0, 166, 0, 799,
      802, 826, 0, 277, 1375, 1402, 0, 166, 799, 0, 139, 142, 0, 800, 139, 142, 0, 419, 0, 827, 166,
      0, 799, 802, 826, 0, 277, 1375, 1402, 0, 166, 799, 0, 800, 419, 166, 418, 0, 418, 799, 826, 0,
      799, 802, 826, 0, 277, 1375, 1402, 0, 418, 799, 826, 0, 166, 799, 0, 142, 0, 418, 799, 826, 0,
      799, 802, 826, 0, 277, 1375, 1402, 0, 139, 418, 0, 139, 0, 418, 799, 826, 0, 166, 799, 0, 139,
      418, 0, 31, 58, 0, 31, 85, 0, 31, 58, 0, 31, 85, 0, 31, 58, 0, 31, 85, 0]),
  ([6, 7, 6, 7, 4, 4, 4], [61, 0, 37, 85, 0, 31, 85, 0, 31, 58, 0, 31, 85, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders23_valid : (orders23.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders24 : List (List ℕ × List ℕ) := [
  ([6, 7, 7, 4, 5, 5, 4], [58, 0, 34, 0, 88, 91, 0, 0, 139, 0, 1211, 1019, 139, 0, 115, 166, 0, 112, 115, 0, 280,
      1402, 0, 280, 1375, 1402, 0, 112, 139, 0, 112, 115, 0, 280, 1402, 0, 280, 1375, 1402, 0, 139, 0,
      115, 166, 0, 419, 112, 139, 0, 419, 139, 0, 166, 418, 0, 139, 418, 0, 0, 1211, 115, 166, 0,
      112, 115, 0, 280, 1402, 0, 280, 1375, 1402, 0, 115, 166, 0, 419, 166, 418, 0, 115, 418, 0, 419,
      115, 418, 0, 0, 1019, 112, 139, 0, 112, 115, 0, 280, 1402, 0, 280, 1375, 1402, 0, 112, 139, 0,
      419, 139, 418, 0, 419, 112, 418, 0, 112, 418, 0, 139, 0, 115, 418, 0, 112, 418, 0, 31, 34,
      0, 0, 139, 0, 1211, 1019, 139, 0, 115, 166, 0, 608, 112, 139, 0, 608, 139, 0, 115, 166, 0,
      419, 112, 139, 0, 419, 139, 0, 166, 607, 0, 139, 607, 0, 0, 1211, 115, 166, 0, 608, 115, 166,
      0, 419, 166, 607, 0, 115, 607, 0, 608, 115, 607, 0, 0, 1019, 112, 139, 0, 608, 112, 139, 0,
      419, 139, 607, 0, 608, 112, 607, 0, 112, 607, 0, 139, 0, 115, 607, 0, 112, 607, 0, 31, 58,
      0, 31, 34, 0, 0, 139, 0, 1211, 1019, 139, 0, 115, 166, 0, 608, 112, 139, 0, 608, 139, 0,
      115, 166, 0, 419, 112, 139, 0, 419, 139, 0, 166, 607, 0, 139, 607, 0, 0, 1211, 115, 166, 0,
      608, 115, 166, 0, 419, 166, 607, 0, 115, 607, 0, 608, 115, 607, 0, 0, 1019, 112, 139, 0, 608,
      112, 139, 0, 419, 139, 607, 0, 608, 112, 607, 0, 112, 607, 0, 139, 0, 115, 607, 0, 112, 607,
      0]),
  ([6, 7, 7, 4, 6, 4, 4], [58, 0, 34, 88, 0, 31, 34, 0, 0, 1019, 112, 139, 0, 112, 0, 166, 607, 0, 608, 112, 139,
      0, 112, 0, 166, 418, 0, 419, 139, 142, 0, 607, 472, 0, 166, 607, 0, 166, 418, 0, 0, 473,
      112, 0, 166, 607, 0, 608, 112, 0, 166, 418, 0, 419, 607, 472, 0, 166, 607, 0, 166, 418, 0,
      608, 112, 607, 0, 112, 607, 0, 112, 142, 0, 112, 607, 0, 112, 139, 0, 112, 607, 0, 31, 58,
      0, 31, 34, 0, 0, 1019, 112, 139, 0, 112, 0, 166, 607, 0, 608, 112, 139, 0, 112, 0, 166,
      418, 0, 419, 139, 142, 0, 607, 640, 0, 166, 607, 0, 166, 418, 0, 0, 641, 112, 0, 166, 607,
      0, 608, 112, 0, 166, 418, 0, 419, 607, 640, 0, 166, 607, 0, 166, 418, 0, 608, 112, 607, 0,
      112, 607, 0, 112, 142, 0, 112, 607, 0, 112, 139, 0, 112, 607, 0]),
  ([6, 7, 7, 5, 4, 5, 4], [58, 0, 34, 0, 85, 91, 0, 0, 115, 0, 1211, 827, 115, 0, 139, 166, 0, 139, 142, 0, 277,
      1402, 0, 277, 1375, 1402, 0, 112, 115, 0, 139, 142, 0, 277, 1402, 0, 277, 1375, 1402, 0, 115, 0,
      139, 166, 0, 419, 112, 115, 0, 419, 0, 1211, 139, 166, 0, 139, 142, 0, 277, 1402, 0, 277, 1375,
      1402, 0, 139, 166, 0, 419, 139, 418, 0, 166, 418, 0, 419, 139, 418, 0, 115, 0, 166, 418, 0,
      115, 418, 0, 0, 827, 112, 115, 0, 139, 142, 0, 277, 1402, 0, 277, 1375, 1402, 0, 112, 115, 0,
      419, 419, 115, 418, 0, 112, 418, 0, 112, 418, 0, 115, 0, 139, 418, 0, 112, 418, 0, 31, 34,
      0, 0, 115, 0, 1211, 827, 115, 0, 139, 166, 0, 608, 112, 115, 0, 608, 115, 0, 139, 166, 0,
      419, 112, 115, 0, 419, 0, 1211, 139, 166, 0, 608, 139, 166, 0, 419, 139, 607, 0, 166, 607, 0,
      608, 139, 607, 0, 115, 0, 166, 607, 0, 115, 607, 0, 0, 827, 112, 115, 0, 608, 112, 115, 0,
      419, 608, 115, 607, 0, 112, 607, 0, 112, 607, 0, 115, 0, 139, 607, 0, 112, 607, 0, 31, 58,
      0, 31, 34, 0, 0, 115, 0, 1211, 827, 115, 0, 139, 166, 0, 608, 112, 115, 0, 608, 115, 0,
      139, 166, 0, 419, 112, 115, 0, 419, 0, 1211, 139, 166, 0, 608, 139, 166, 0, 419, 139, 607, 0,
      166, 607, 0, 608, 139, 607, 0, 115, 0, 166, 607, 0, 115, 607, 0, 0, 827, 112, 115, 0, 608,
      112, 115, 0, 419, 608, 115, 607, 0, 112, 607, 0, 112, 607, 0, 115, 0, 139, 607, 0, 112, 607,
      0]),
  ([6, 7, 7, 5, 5, 4, 4], [58, 0, 34, 0, 85, 88, 0, 0, 112, 0, 1019, 827, 112, 0, 139, 142, 0, 166, 0, 277, 1402,
      0, 277, 1375, 1402, 0, 166, 277, 0, 112, 115, 0, 166, 0, 277, 1402, 0, 277, 1375, 1402, 0, 166,
      277, 0, 112, 0, 139, 142, 0, 419, 112, 115, 0, 419, 0, 1019, 139, 142, 0, 166, 0, 277, 1402,
      0, 277, 1375, 1402, 0, 166, 277, 0, 139, 142, 0, 419, 139, 418, 0, 419, 142, 418, 0, 139, 418,
      0, 0, 827, 112, 115, 0, 166, 0, 277, 1402, 0, 277, 1375, 1402, 0, 166, 277, 0, 112, 115, 0,
      419, 419, 115, 418, 0, 112, 418, 0, 112, 418, 0, 112, 0, 142, 418, 0, 112, 418, 0, 112, 0,
      139, 418, 0, 112, 418, 0, 31, 34, 0, 0, 112, 0, 1019, 827, 112, 0, 139, 142, 0, 608, 112,
      115, 0, 608, 112, 0, 139, 142, 0, 419, 112, 115, 0, 419, 0, 1019, 139, 142, 0, 608, 139, 142,
      0, 419, 139, 607, 0, 608, 142, 607, 0, 139, 607, 0, 0, 827, 112, 115, 0, 608, 112, 115, 0,
      419, 608, 115, 607, 0, 112, 607, 0, 112, 607, 0, 112, 0, 142, 607, 0, 112, 607, 0, 112, 0,
      139, 607, 0, 112, 607, 0, 31, 58, 0, 31, 34, 0, 0, 112, 0, 1019, 827, 112, 0, 139, 142,
      0, 608, 112, 115, 0, 608, 112, 0, 139, 142, 0, 419, 112, 115, 0, 419, 0, 1019, 139, 142, 0,
      608, 139, 142, 0, 419, 139, 607, 0, 608, 142, 607, 0, 139, 607, 0, 0, 827, 112, 115, 0, 608,
      112, 115, 0, 419, 608, 115, 607, 0, 112, 607, 0, 112, 607, 0, 112, 0, 142, 607, 0, 112, 607,
      0, 112, 0, 139, 607, 0, 112, 607, 0]),
  ([6, 7, 7, 6, 4, 4, 4], [58, 0, 34, 85, 0, 31, 34, 0, 0, 827, 112, 115, 0, 0, 139, 142, 166, 0, 614, 139, 142,
      166, 0, 608, 166, 607, 0, 142, 607, 0, 139, 607, 0, 112, 115, 0, 0, 470, 139, 142, 166, 0,
      422, 419, 166, 418, 0, 142, 418, 0, 139, 418, 0, 0, 470, 0, 139, 142, 166, 0, 614, 139, 142,
      166, 0, 608, 166, 607, 0, 142, 607, 0, 139, 607, 0, 0, 470, 139, 142, 166, 0, 422, 419, 166,
      418, 0, 142, 418, 0, 139, 418, 0, 608, 607, 469, 0, 166, 607, 0, 166, 418, 0, 607, 469, 0,
      142, 607, 0, 142, 418, 0, 607, 469, 0, 139, 607, 0, 139, 418, 0, 115, 118, 0, 607, 469, 0,
      166, 607, 0, 166, 418, 0, 112, 118, 0, 607, 469, 0, 142, 607, 0, 142, 418, 0, 112, 115, 0,
      607, 469, 0, 139, 607, 0, 139, 418, 0, 31, 58, 0, 31, 34, 0, 0, 827, 112, 115, 0, 0,
      638, 614, 139, 142, 166, 0, 608, 166, 607, 0, 142, 607, 0, 139, 607, 0, 112, 115, 0, 0, 139,
      142, 166, 0, 139, 142, 166, 0, 422, 419, 166, 418, 0, 142, 418, 0, 139, 418, 0, 0, 638, 0,
      638, 614, 139, 142, 166, 0, 608, 166, 607, 0, 142, 607, 0, 139, 607, 0, 0, 139, 142, 166, 0,
      139, 142, 166, 0, 422, 419, 166, 418, 0, 142, 418, 0, 139, 418, 0, 608, 607, 637, 0, 166, 607,
      0, 166, 418, 0, 607, 637, 0, 142, 607, 0, 142, 418, 0, 607, 637, 0, 139, 607, 0, 139, 418,
      0, 115, 118, 0, 607, 637, 0, 166, 607, 0, 166, 418, 0, 112, 118, 0, 607, 637, 0, 142, 607,
      0, 142, 418, 0, 112, 115, 0, 607, 637, 0, 139, 607, 0, 139, 418, 0]),
  ([6, 7, 8, 4, 4, 5, 4], [57]),
  ([6, 7, 8, 4, 5, 4, 4], [57]),
  ([6, 7, 8, 5, 4, 4, 4], [57])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders24_valid : (orders24.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders25 : List (List ℕ × List ℕ) := [
  ([6, 8, 4, 5, 6, 5, 4], [31, 64, 0, 31, 0, 0, 112, 139, 0, 112, 115, 0, 1217, 112, 139, 0, 112, 115, 0, 88, 166,
      0, 112, 139, 0, 112, 115, 0, 166, 424, 0, 139, 0, 0, 1217, 88, 166, 0, 166, 424, 0, 88,
      166, 0, 1184, 425, 88, 1183, 0, 992, 0, 112, 115, 0, 1217, 112, 115, 0, 88, 166, 0, 112, 115,
      0, 166, 424, 0, 0, 1217, 88, 166, 0, 166, 424, 0, 88, 166, 0, 1184, 425, 88, 1183, 0, 115,
      0, 1184, 800, 112, 0, 425, 800, 112, 115, 0, 88, 1183, 0, 112, 0, 992, 112, 0, 425, 800, 112,
      139, 0, 112, 115, 0, 88, 1183, 0, 31, 40, 0, 112, 139, 0, 112, 115, 0, 88, 166, 0]),
  ([6, 8, 4, 6, 5, 5, 4], [31, 61, 0, 31, 0, 0, 112, 115, 0, 139, 0, 1214, 1022, 112, 115, 0, 139, 0, 85, 166, 0,
      85, 139, 0, 112, 115, 0, 139, 0, 166, 421, 0, 139, 421, 0, 0, 139, 0, 1214, 1022, 139, 0,
      85, 166, 0, 85, 139, 0, 139, 0, 166, 421, 0, 139, 421, 0, 139, 0, 1184, 992, 0, 1214, 85,
      166, 0, 166, 421, 0, 1184, 85, 166, 0, 422, 85, 1183, 0, 0, 1022, 85, 139, 0, 139, 421, 0,
      992, 422, 85, 142, 0, 85, 139, 0, 139, 0, 85, 1183, 0, 85, 139, 0, 115, 0, 0, 1214, 85,
      166, 0, 166, 421, 0, 1184, 85, 166, 0, 422, 85, 1183, 0, 800, 112, 0, 0, 1022, 85, 139, 0,
      139, 421, 0, 992, 422, 85, 142, 0, 85, 139, 0, 800, 112, 115, 0, 139, 0, 85, 1183, 0, 85,
      139, 0, 31, 37, 0, 112, 115, 0, 139, 0, 85, 166, 0, 85, 139, 0]),
  ([6, 8, 4, 6, 6, 4, 4], [31, 61, 0, 31, 0, 112, 0, 0, 1022, 88, 139, 0, 85, 88, 0, 166, 0, 304, 1375, 1405, 0,
      166, 304, 0, 139, 142, 0, 421, 424, 496, 0, 166, 0, 304, 1375, 1405, 0, 166, 304, 0, 992, 0,
      497, 85, 88, 0, 166, 0, 304, 1375, 1405, 0, 166, 304, 0, 421, 424, 496, 0, 166, 0, 304, 1375,
      1405, 0, 166, 304, 0, 425, 422, 85, 424, 0, 85, 424, 0, 88, 142, 0, 85, 424, 0, 88, 139,
      0, 85, 424, 0, 112, 0, 0, 497, 85, 88, 0, 166, 0, 304, 1375, 1405, 0, 166, 304, 0, 421,
      424, 496, 0, 166, 0, 304, 1375, 1405, 0, 166, 304, 0, 425, 422, 85, 424, 0, 85, 424, 0, 800,
      31, 112, 0]),
  ([6, 8, 4, 7, 4, 5, 4], [60]),
  ([6, 8, 4, 7, 5, 4, 4], [60]),
  ([6, 8, 5, 4, 6, 5, 4], [31, 64, 0, 31, 0, 0, 88, 139, 0, 88, 91, 0, 1217, 88, 139, 0, 88, 91, 0, 112, 166,
      0, 139, 0, 0, 1217, 112, 166, 0, 112, 166, 0, 166, 424, 0, 1184, 425, 112, 1183, 0, 992, 88,
      139, 0, 88, 91, 0, 166, 424, 0, 0, 88, 91, 0, 1217, 88, 91, 0, 112, 166, 0, 0, 1217,
      112, 166, 0, 112, 166, 0, 166, 424, 0, 1184, 425, 112, 1183, 0, 88, 91, 0, 166, 424, 0, 91,
      0, 1184, 608, 88, 0, 425, 608, 88, 91, 0, 112, 1183, 0, 88, 0, 992, 88, 0, 425, 608, 88,
      139, 0, 88, 91, 0, 112, 1183, 0, 31, 40, 0, 88, 139, 0, 88, 91, 0, 112, 166, 0]),
  ([6, 8, 5, 5, 5, 5, 4], [31, 0, 58, 61, 0, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0,
      85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139,
      0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 112, 115, 139, 0,
      112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1184, 992, 115, 0, 1184, 800, 112, 0, 992, 800, 112,
      115, 139, 0, 0, 88, 91, 139, 0, 88, 91, 139, 0, 139, 0, 1184, 992, 88, 91, 139, 0, 91,
      0, 1184, 608, 88, 0, 992, 608, 88, 91, 139, 0, 0, 85, 91, 115, 0, 85, 91, 115, 0, 115,
      0, 1184, 800, 91, 0, 1184, 608, 85, 91, 115, 0, 85, 0, 800, 608, 85, 91, 115, 0, 0, 85,
      88, 112, 0, 85, 88, 112, 0, 112, 0, 992, 800, 88, 0, 992, 608, 85, 0, 800, 608, 85, 88,
      112, 0, 85, 88, 112, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0,
      85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 31, 0, 0, 0, 85, 139, 0, 85, 139, 0,
      112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 85,
      139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0,
      85, 139, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1184, 992, 115,
      0, 1184, 800, 112, 0, 992, 800, 112, 115, 139, 0, 0, 88, 91, 139, 0, 88, 91, 139, 0, 139,
      0, 1184, 992, 88, 91, 139, 0, 91, 0, 1184, 608, 88, 0, 992, 608, 88, 91, 139, 0, 0, 85,
      91, 115, 0, 85, 91, 115, 0, 115, 0, 1184, 800, 91, 0, 1184, 608, 85, 91, 115, 0, 85, 0,
      800, 608, 85, 91, 115, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 992, 800, 88, 0,
      992, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112, 0, 0, 85, 139, 0, 85, 139, 0,
      112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 31, 0,
      0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88,
      112, 0, 85, 139, 0, 31, 34, 0, 85, 139, 0]),
  ([6, 8, 5, 5, 6, 4, 4], [31, 64, 0, 31, 0, 0, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 112,
      0, 992, 112, 0, 425, 800, 88, 0, 992, 88, 0, 425, 608, 0, 85, 88, 112, 0, 85, 88, 112,
      0, 112, 0, 425, 800, 88, 0, 425, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112, 0,
      88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 31, 40, 0, 88, 112, 0, 85,
      88, 112, 0]),
  ([6, 8, 5, 6, 4, 5, 4], [31, 61, 0, 31, 0, 0, 85, 115, 0, 85, 91, 0, 1214, 85, 115, 0, 85, 91, 0, 139, 166,
      0, 139, 142, 0, 469, 1375, 0, 277, 1375, 1405, 0, 115, 0, 0, 1214, 139, 166, 0, 139, 142, 0,
      1375, 1405, 0, 277, 1375, 1405, 0, 277, 307, 0, 691, 523, 5407, 0, 277, 523, 0, 139, 421, 0, 1184,
      166, 421, 0, 422, 139, 421, 0, 800, 0, 85, 91, 0, 1214, 85, 91, 0, 139, 166, 0, 139, 142,
      0, 469, 1375, 0, 277, 1375, 1405, 0, 0, 1214, 139, 166, 0, 139, 142, 0, 1375, 1405, 0, 277, 1375,
      1405, 0, 277, 307, 0, 859, 523, 6751, 0, 277, 523, 0, 139, 421, 0, 1184, 166, 421, 0, 422, 139,
      421, 0, 91, 0, 1184, 608, 85, 91, 0, 166, 421, 0, 85, 0, 422, 608, 85, 91, 0, 139, 421,
      0, 85, 115, 0, 85, 91, 0, 166, 421, 0, 85, 0, 800, 85, 0, 422, 608, 85, 115, 0, 85,
      91, 0, 139, 421, 0, 31, 37, 0, 85, 115, 0, 85, 91, 0, 139, 166, 0, 422]),
  ([6, 8, 5, 6, 5, 4, 4], [31, 61, 0, 31, 0, 0, 85, 112, 0, 85, 88, 0, 1022, 85, 112, 0, 85, 88, 0, 139, 142,
      0, 166, 0, 469, 1375, 0, 277, 1375, 1405, 0, 166, 469, 0, 112, 0, 0, 1022, 139, 142, 0, 166,
      0, 1375, 1405, 0, 277, 1375, 1405, 0, 277, 304, 0, 688, 523, 5407, 0, 277, 523, 0, 166, 1183, 0,
      277, 304, 0, 688, 523, 5407, 0, 277, 523, 0, 139, 421, 0, 992, 422, 142, 421, 0, 139, 421, 0,
      800, 0, 85, 88, 0, 1022, 85, 88, 0, 139, 142, 0, 166, 0, 469, 1375, 0, 277, 1375, 1405, 0,
      166, 469, 0, 0, 1022, 139, 142, 0, 166, 0, 1375, 1405, 0, 277, 1375, 1405, 0, 277, 304, 0, 856,
      523, 6751, 0, 277, 523, 0, 166, 1183, 0, 277, 304, 0, 856, 523, 6751, 0, 277, 523, 0, 139, 421,
      0, 992, 422, 142, 421, 0, 139, 421, 0, 88, 0, 992, 608, 85, 0, 422, 608, 85, 88, 0, 142,
      421, 0, 85, 88, 0, 139, 421, 0, 85, 0, 800, 85, 0, 422, 608, 85, 112, 0, 85, 88, 0,
      142, 421, 0, 85, 112, 0, 85, 88, 0, 139, 421, 0, 31, 37, 0, 85, 112, 0, 85, 88, 0,
      139, 142, 0, 422]),
  ([6, 8, 5, 7, 4, 4, 4], [60])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders25_valid : (orders25.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders26 : List (List ℕ × List ℕ) := [
  ([6, 8, 6, 4, 5, 5, 4], [31, 58, 0, 31, 0, 0, 88, 91, 0, 139, 0, 1211, 1019, 88, 91, 0, 139, 0, 115, 166, 0,
      112, 115, 0, 472, 1375, 0, 280, 1375, 1402, 0, 112, 139, 0, 112, 115, 0, 472, 1375, 0, 280, 1375,
      1402, 0, 0, 139, 0, 1211, 1019, 139, 0, 115, 166, 0, 112, 115, 0, 1375, 1402, 0, 280, 1375, 1402,
      0, 280, 523, 283, 0, 112, 139, 0, 112, 115, 0, 1375, 1402, 0, 280, 1375, 1402, 0, 280, 523, 283,
      0, 139, 0, 1184, 992, 139, 0, 166, 418, 0, 139, 418, 0, 0, 1211, 115, 166, 0, 112, 115, 0,
      1375, 1402, 0, 280, 1375, 1402, 0, 280, 283, 0, 496, 715, 499, 0, 280, 499, 0, 1184, 166, 418, 0,
      115, 418, 0, 419, 115, 418, 0, 0, 1019, 112, 139, 0, 112, 115, 0, 1375, 1402, 0, 280, 1375, 1402,
      0, 280, 523, 283, 0, 992, 139, 418, 0, 419, 112, 418, 0, 112, 418, 0, 139, 0, 115, 418, 0,
      112, 418, 0, 88, 91, 0, 139, 0, 166, 418, 0, 139, 418, 0, 91, 0, 0, 1211, 115, 166, 0,
      112, 115, 0, 1375, 1402, 0, 280, 1375, 1402, 0, 280, 283, 0, 496, 1051, 499, 0, 280, 499, 0, 1184,
      166, 418, 0, 115, 418, 0, 419, 115, 418, 0, 608, 88, 0, 0, 1019, 112, 139, 0, 112, 115, 0,
      1375, 1402, 0, 280, 1375, 1402, 0, 280, 523, 283, 0, 992, 139, 418, 0, 419, 112, 418, 0, 112, 418,
      0, 608, 88, 91, 0, 139, 0, 115, 418, 0, 112, 418, 0, 31, 34, 0, 88, 91, 0, 139, 0,
      115, 166, 0, 419, 112, 139, 0, 419]),
  ([6, 8, 6, 4, 6, 4, 4], [31, 58, 0, 31, 0, 88, 0, 0, 1019, 112, 139, 0, 112, 0, 166, 0, 280, 1375, 1402, 0, 166,
      280, 0, 112, 166, 0, 992, 139, 142, 0, 418, 424, 472, 0, 166, 0, 280, 1375, 1402, 0, 166, 280,
      0, 0, 473, 112, 0, 166, 0, 280, 1375, 1402, 0, 166, 280, 0, 112, 166, 0, 425, 418, 424, 472,
      0, 166, 0, 280, 1375, 1402, 0, 166, 280, 0, 419, 112, 418, 0, 112, 418, 0, 112, 142, 0, 112,
      418, 0, 112, 139, 0, 112, 418, 0, 88, 0, 0, 473, 112, 0, 166, 0, 280, 1375, 1402, 0, 166,
      280, 0, 112, 166, 0, 425, 418, 424, 472, 0, 166, 0, 280, 1375, 1402, 0, 166, 280, 0, 419, 112,
      418, 0, 112, 418, 0, 608, 31, 88, 0]),
  ([6, 8, 6, 5, 4, 5, 4], [31, 58, 0, 31, 0, 0, 85, 91, 0, 115, 0, 1211, 827, 85, 91, 0, 115, 0, 139, 166, 0,
      139, 142, 0, 469, 1375, 0, 277, 1375, 1402, 0, 112, 115, 0, 139, 142, 0, 469, 1375, 0, 277, 1375,
      1402, 0, 0, 115, 0, 1211, 827, 115, 0, 139, 166, 0, 139, 142, 0, 1375, 1402, 0, 277, 1375, 1402,
      0, 277, 499, 283, 0, 112, 115, 0, 139, 142, 0, 1375, 1402, 0, 277, 1375, 1402, 0, 277, 499, 283,
      0, 115, 0, 1184, 800, 0, 1211, 139, 166, 0, 139, 142, 0, 1375, 1402, 0, 277, 1375, 1402, 0, 277,
      283, 0, 691, 523, 5407, 0, 277, 523, 0, 1184, 139, 418, 0, 166, 418, 0, 419, 139, 418, 0, 115,
      0, 166, 418, 0, 115, 418, 0, 0, 827, 112, 115, 0, 139, 142, 0, 1375, 1402, 0, 277, 1375, 1402,
      0, 277, 499, 283, 0, 800, 419, 115, 418, 0, 112, 418, 0, 112, 418, 0, 115, 0, 139, 418, 0,
      112, 418, 0, 91, 0, 0, 1211, 139, 166, 0, 139, 142, 0, 1375, 1402, 0, 277, 1375, 1402, 0, 277,
      283, 0, 859, 523, 6751, 0, 277, 523, 0, 1184, 139, 418, 0, 166, 418, 0, 419, 139, 418, 0, 608,
      85, 91, 0, 115, 0, 166, 418, 0, 115, 418, 0, 85, 0, 0, 827, 112, 115, 0, 139, 142, 0,
      1375, 1402, 0, 277, 1375, 1402, 0, 277, 499, 283, 0, 800, 419, 115, 418, 0, 112, 418, 0, 112, 418,
      0, 608, 85, 91, 0, 115, 0, 139, 418, 0, 112, 418, 0, 31, 34, 0, 85, 91, 0, 115, 0,
      139, 166, 0, 419, 112, 115, 0, 419]),
  ([6, 8, 6, 5, 5, 4, 4], [31, 58, 0, 31, 0, 0, 85, 88, 0, 112, 0, 1019, 827, 85, 88, 0, 112, 0, 139, 142, 0,
      166, 0, 469, 1375, 0, 277, 1375, 1402, 0, 166, 469, 0, 112, 115, 0, 166, 0, 469, 1375, 0, 277,
      1375, 1402, 0, 166, 469, 0, 0, 112, 0, 1019, 827, 112, 0, 139, 142, 0, 166, 0, 1375, 1402, 0,
      277, 1375, 1402, 0, 277, 496, 280, 0, 166, 1183, 0, 277, 496, 280, 0, 112, 115, 0, 166, 0, 1375,
      1402, 0, 277, 1375, 1402, 0, 277, 496, 280, 0, 166, 1183, 0, 277, 496, 280, 0, 112, 0, 992, 800,
      0, 1019, 139, 142, 0, 166, 0, 1375, 1402, 0, 277, 1375, 1402, 0, 277, 280, 0, 688, 523, 5407, 0,
      277, 523, 0, 166, 1183, 0, 277, 280, 0, 688, 523, 5407, 0, 277, 523, 0, 992, 139, 418, 0, 419,
      142, 418, 0, 139, 418, 0, 0, 827, 112, 115, 0, 166, 0, 1375, 1402, 0, 277, 1375, 1402, 0, 277,
      496, 280, 0, 166, 1183, 0, 277, 496, 280, 0, 800, 419, 115, 418, 0, 112, 418, 0, 112, 418, 0,
      112, 0, 142, 418, 0, 112, 418, 0, 112, 0, 139, 418, 0, 112, 418, 0, 88, 0, 0, 1019, 139,
      142, 0, 166, 0, 1375, 1402, 0, 277, 1375, 1402, 0, 277, 280, 0, 856, 523, 6751, 0, 277, 523, 0,
      166, 1183, 0, 277, 280, 0, 856, 523, 6751, 0, 277, 523, 0, 992, 139, 418, 0, 419, 142, 418, 0,
      139, 418, 0, 608, 85, 0, 0, 827, 112, 115, 0, 166, 0, 1375, 1402, 0, 277, 1375, 1402, 0, 277,
      496, 280, 0, 166, 1183, 0, 277, 496, 280, 0, 800, 419, 115, 418, 0, 112, 418, 0, 112, 418, 0,
      608, 85, 88, 0, 112, 0, 142, 418, 0, 112, 418, 0, 85, 88, 0, 112, 0, 139, 418, 0, 112,
      418, 0, 31, 34, 0, 85, 88, 0, 112, 0, 139, 142, 0, 419, 112, 115, 0, 419]),
  ([6, 8, 6, 6, 4, 4, 4], [31, 58, 0, 31, 0, 85, 0, 0, 827, 112, 115, 0, 0, 139, 142, 166, 0, 139, 142, 166, 0,
      139, 142, 166, 0, 139, 142, 166, 0, 166, 0, 277, 1375, 1402, 0, 166, 277, 0, 142, 0, 277, 1375,
      1402, 0, 139, 277, 0, 139, 0, 166, 277, 0, 139, 277, 0, 800, 0, 470, 0, 139, 142, 166, 0,
      139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 166, 0, 277, 1375, 1402, 0, 166, 277, 0,
      142, 0, 277, 1375, 1402, 0, 139, 277, 0, 139, 0, 166, 277, 0, 139, 277, 0, 422, 419, 418, 421,
      469, 0, 166, 0, 277, 1375, 1402, 0, 166, 277, 0, 418, 421, 469, 0, 142, 0, 277, 1375, 1402, 0,
      139, 277, 0, 418, 421, 469, 0, 139, 0, 166, 277, 0, 139, 277, 0, 115, 118, 0, 418, 421, 469,
      0, 166, 0, 277, 1375, 1402, 0, 166, 277, 0, 112, 118, 0, 418, 421, 469, 0, 142, 0, 277, 1375,
      1402, 0, 139, 277, 0, 112, 115, 0, 418, 421, 469, 0, 139, 0, 166, 277, 0, 139, 277, 0, 85,
      0, 0, 470, 0, 139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 166,
      0, 277, 1375, 1402, 0, 166, 277, 0, 142, 0, 277, 1375, 1402, 0, 139, 277, 0, 139, 0, 166, 277,
      0, 139, 277, 0, 422, 419, 418, 421, 469, 0, 166, 0, 277, 1375, 1402, 0, 166, 277, 0, 418, 421,
      469, 0, 142, 0, 277, 1375, 1402, 0, 139, 277, 0, 418, 421, 469, 0, 139, 0, 166, 277, 0, 139,
      277, 0, 608, 31, 85, 0]),
  ([6, 8, 7, 4, 4, 5, 4], [57]),
  ([6, 8, 7, 4, 5, 4, 4], [57]),
  ([6, 8, 7, 5, 4, 4, 4], [57]),
  ([6, 8, 8, 4, 4, 4, 4], [57]),
  ([6, 9, 4, 4, 6, 5, 4], [30]),
  ([6, 9, 4, 5, 5, 5, 4], [30]),
  ([6, 9, 4, 5, 6, 4, 4], [30]),
  ([6, 9, 4, 6, 4, 5, 4], [30]),
  ([6, 9, 4, 6, 5, 4, 4], [30]),
  ([6, 9, 4, 7, 4, 4, 4], [30]),
  ([6, 9, 5, 4, 5, 5, 4], [30]),
  ([6, 9, 5, 4, 6, 4, 4], [30]),
  ([6, 9, 5, 5, 4, 5, 4], [30]),
  ([6, 9, 5, 5, 5, 4, 4], [30]),
  ([6, 9, 5, 6, 4, 4, 4], [30]),
  ([6, 9, 6, 4, 4, 5, 4], [30]),
  ([6, 9, 6, 4, 5, 4, 4], [30]),
  ([6, 9, 6, 5, 4, 4, 4], [30]),
  ([6, 9, 7, 4, 4, 4, 4], [30])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders26_valid : (orders26.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders27 : List (List ℕ × List ℕ) := [
  ([7, 4, 5, 7, 6, 5, 4], [37, 0, 112, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 61, 0, 166, 304, 0, 61, 166, 0,
      998, 88, 139, 0, 85, 88, 0, 61, 166, 0, 85, 0, 61, 0, 166, 304, 0, 61, 166, 0, 85,
      88, 0, 61, 166, 0, 85, 88, 0, 998, 85, 139, 0, 85, 112, 0, 85, 0, 61, 0, 166, 304,
      0, 61, 166, 0, 85, 88, 0, 61, 166, 0, 37, 40, 0, 0, 85, 139, 0, 85, 139, 0, 139,
      0, 61, 0, 166, 808, 0, 61, 166, 0, 998, 88, 139, 0, 85, 88, 0, 61, 166, 0, 85, 0,
      61, 0, 166, 808, 0, 61, 166, 0, 85, 88, 0, 61, 166, 0, 85, 88, 0, 998, 85, 139, 0]),
  ([7, 4, 6, 6, 6, 5, 4], [0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 139, 0, 0, 58, 166, 0, 166, 0, 277,
      280, 304, 0, 688, 0, 907, 1381, 1384, 0, 688, 1378, 1384, 0, 688, 1378, 1381, 0, 166, 277, 0, 61,
      166, 0, 58, 166, 0, 58, 166, 0, 58, 61, 0, 277, 280, 304, 0, 688, 0, 907, 1381, 1384, 0,
      688, 1378, 1384, 0, 688, 1378, 1381, 0, 58, 61, 0, 166, 277, 0, 64, 139, 0, 58, 61, 0, 277,
      280, 304, 0, 688, 0, 907, 1381, 1384, 0, 688, 1378, 1384, 0, 688, 1378, 1381, 0, 112, 115, 0, 0,
      58, 166, 0, 166, 0, 277, 280, 304, 0, 688, 0, 1075, 1381, 1384, 0, 688, 1378, 1384, 0, 688, 1378,
      1381, 0, 166, 277, 0, 61, 166, 0, 58, 166, 0, 58, 166, 0, 58, 61, 0, 277, 280, 304, 0,
      688, 0, 1075, 1381, 1384, 0, 688, 1378, 1384, 0, 688, 1378, 1381, 0, 58, 61, 0, 166, 277, 0, 88,
      0, 139, 0, 0, 58, 166, 0, 166, 0, 277, 280, 304, 0, 856, 0, 856, 1381, 1384, 0, 715, 1378,
      1384, 0, 856, 1378, 1381, 0, 166, 277, 0, 61, 166, 0, 58, 166, 0, 58, 166, 0, 58, 61, 0,
      277, 280, 304, 0, 856, 0, 856, 1381, 1384, 0, 715, 1378, 1384, 0, 856, 1378, 1381, 0, 58, 61, 0,
      166, 277, 0, 64, 139, 0, 58, 61, 0, 277, 280, 304, 0, 856, 0, 856, 1381, 1384, 0, 715, 1378,
      1384, 0, 856, 1378, 1381, 0, 85, 88, 0, 0, 58, 166, 0, 166, 0, 277, 280, 304, 0, 1045, 0,
      1045, 1381, 1384, 0, 1045, 1378, 1384, 0, 856, 1378, 1381, 0, 166, 277, 0, 61, 166, 0, 58, 166, 0,
      58, 166, 0, 58, 61, 0, 277, 280, 304, 0, 1045, 0, 1045, 1381, 1384, 0, 1045, 1378, 1384, 0, 856,
      1378, 1381, 0, 58, 61, 0, 166, 277, 0, 85, 0, 112, 115, 0, 0, 58, 166, 0, 166, 0, 277,
      280, 304, 0, 1045, 0, 1045, 1381, 1384, 0, 1045, 1378, 1384, 0, 688, 1378, 1381, 0, 166, 277, 0, 61,
      166, 0, 58, 166, 0, 58, 166, 0, 58, 61, 0, 277, 280, 304, 0, 1045, 0, 1045, 1381, 1384, 0,
      1045, 1378, 1384, 0, 688, 1378, 1381, 0, 58, 61, 0, 166, 277, 0, 85, 88, 0, 0, 58, 166, 0,
      166, 0, 277, 280, 304, 0, 1045, 0, 1045, 1381, 1384, 0, 1045, 1378, 1384, 0, 856, 1378, 1381, 0, 166,
      277, 0, 61, 166, 0, 58, 166, 0, 58, 166, 0, 58, 61, 0, 277, 280, 304, 0, 1045, 0, 1045,
      1381, 1384, 0, 1045, 1378, 1384, 0, 856, 1378, 1381, 0, 58, 61, 0, 166, 277, 0, 85, 88, 112, 0,
      85, 88, 112, 0, 34, 37, 0, 85, 88, 112, 0, 37, 40, 0, 112, 0, 139, 0, 0, 58, 166,
      0, 166, 0, 613, 616, 304, 0, 613, 616, 688, 0, 907, 1381, 1384, 0, 166, 613, 0, 61, 166, 0,
      58, 166, 0, 58, 166, 0, 58, 61, 0, 613, 616, 304, 0, 613, 616, 688, 0, 907, 1381, 1384, 0,
      58, 61, 0, 166, 613, 0, 64, 139, 0, 58, 61, 0, 613, 616, 304, 0, 613, 616, 688, 0, 907,
      1381, 1384, 0, 112, 115, 0, 0, 58, 166, 0, 166, 0, 613, 616, 304, 0, 613, 616, 688, 0, 1075,
      1381, 1384, 0, 166, 613, 0, 61, 166, 0, 58, 166, 0, 58, 166, 0, 58, 61, 0, 613, 616, 304,
      0, 613, 616, 688, 0, 1075, 1381, 1384, 0, 58, 61, 0, 166, 613, 0, 34, 40, 0, 88, 0, 139,
      0, 0, 58, 166, 0, 166, 0, 802, 280, 808, 0, 802, 808, 856, 0, 715, 1378, 1384, 0, 166, 802,
      0, 61, 166, 0, 58, 166, 0, 58, 166, 0, 58, 61, 0, 802, 280, 808, 0, 802, 808, 856, 0,
      715, 1378, 1384, 0, 58, 61, 0, 166, 802, 0, 64, 139, 0, 58, 61, 0, 802, 280, 808, 0, 802,
      808, 856, 0, 715, 1378, 1384, 0, 85, 88, 0, 0, 58, 166, 0, 166, 0, 802, 280, 808, 0, 802,
      808, 1045, 0, 1045, 1378, 1384, 0, 166, 802, 0, 61, 166, 0, 58, 166, 0, 58, 166, 0, 58, 61,
      0, 802, 280, 808, 0, 802, 808, 1045, 0, 1045, 1378, 1384, 0, 58, 61, 0, 166, 802, 0, 34, 37,
      0, 85, 0, 112, 115, 0, 0, 58, 166, 0, 166, 0, 277, 994, 997, 0, 994, 997, 1045, 0, 688,
      1378, 1381, 0, 166, 277, 0, 61, 166, 0, 58, 166, 0, 58, 166, 0, 58, 61, 0, 277, 994, 997,
      0, 994, 997, 1045, 0, 688, 1378, 1381, 0, 58, 61, 0, 166, 277, 0, 85, 88, 0, 0, 58, 166,
      0, 166, 0, 277, 994, 997, 0, 994, 997, 1045, 0, 856, 1378, 1381, 0, 166, 277, 0, 61, 166, 0,
      58, 166, 0, 58, 166, 0, 58, 61, 0, 277, 994, 997, 0, 994, 997, 1045, 0, 856, 1378, 1381, 0,
      58, 61, 0, 166, 277, 0, 34, 37, 0, 85, 88, 112, 0, 34, 37, 0, 85, 88, 112, 0]),
  ([7, 4, 6, 7, 5, 5, 4], [37, 0, 85, 0, 112, 115, 0, 0, 61, 139, 0, 139, 0, 166, 277, 0, 139, 277, 0, 61, 139,
      0, 139, 0, 58, 166, 0, 58, 139, 0, 61, 0, 166, 277, 0, 58, 166, 0, 61, 0, 139, 277,
      0, 58, 139, 0, 61, 139, 0, 85, 0, 0, 61, 139, 0, 139, 0, 166, 277, 0, 139, 277, 0,
      61, 139, 0, 139, 0, 58, 166, 0, 58, 139, 0, 61, 0, 166, 277, 0, 58, 166, 0, 61, 0,
      139, 277, 0, 58, 139, 0, 61, 139, 0, 85, 88, 0, 139, 0, 58, 166, 0, 58, 139, 0, 34,
      37, 0, 85, 0, 0, 61, 139, 0, 139, 0, 166, 802, 0, 139, 802, 0, 61, 139, 0, 139, 0,
      58, 166, 0, 58, 139, 0, 61, 0, 166, 802, 0, 58, 166, 0, 61, 0, 139, 802, 0, 58, 139,
      0, 61, 139, 0, 85, 88, 0, 139, 0, 58, 166, 0, 58, 139, 0]),
  ([7, 4, 6, 7, 6, 4, 4], [37, 0, 85, 112, 0, 85, 88, 0, 0, 61, 139, 0, 139, 142, 0, 277, 304, 0, 166, 856, 0,
      166, 277, 0, 998, 64, 139, 0, 58, 61, 0, 166, 277, 0, 61, 0, 277, 304, 0, 166, 856, 0,
      166, 277, 0, 58, 61, 0, 166, 277, 0, 61, 142, 0, 61, 139, 0, 34, 37, 0, 85, 88, 0,
      0, 61, 139, 0, 139, 142, 0, 802, 808, 0, 166, 802, 0, 166, 277, 0, 998, 64, 139, 0, 58,
      61, 0, 166, 277, 0, 61, 0, 802, 808, 0, 166, 802, 0, 166, 277, 0, 58, 61, 0, 166, 277,
      0, 61, 142, 0, 61, 139, 0]),
  ([7, 4, 7, 5, 6, 5, 4], [34, 0, 88, 0, 0, 112, 139, 0, 58, 112, 0, 112, 139, 0, 112, 115, 0, 166, 280, 0, 112,
      139, 0, 112, 115, 0, 58, 166, 0, 139, 0, 58, 0, 166, 280, 0, 58, 166, 0, 995, 0, 58,
      112, 0, 112, 115, 0, 166, 280, 0, 112, 115, 0, 58, 166, 0, 58, 0, 166, 280, 0, 58, 166,
      0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 112, 0, 995, 58, 112, 0, 112, 139, 0, 58, 112,
      0, 85, 88, 0, 0, 58, 112, 0, 112, 115, 0, 166, 280, 0, 112, 115, 0, 58, 166, 0, 58,
      0, 166, 280, 0, 58, 166, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 34, 40, 0, 0, 112,
      139, 0, 58, 112, 0, 112, 139, 0, 112, 115, 0, 166, 616, 0, 112, 139, 0, 112, 115, 0, 58,
      166, 0, 139, 0, 58, 0, 166, 616, 0, 58, 166, 0, 995, 0, 58, 112, 0, 112, 115, 0, 166,
      616, 0, 112, 115, 0, 58, 166, 0, 58, 0, 166, 616, 0, 58, 166, 0, 58, 115, 0, 58, 112,
      0, 58, 112, 0, 112, 0, 995, 58, 112, 0, 112, 139, 0, 58, 112, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders27_valid : (orders27.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders28 : List (List ℕ × List ℕ) := [
  ([7, 4, 7, 6, 5, 5, 4], [34, 0, 85, 0, 0, 112, 115, 0, 58, 139, 0, 112, 115, 0, 139, 0, 166, 277, 0, 139, 277,
      0, 112, 115, 0, 139, 0, 58, 166, 0, 58, 139, 0, 0, 58, 139, 0, 139, 0, 166, 277, 0,
      139, 277, 0, 139, 0, 58, 166, 0, 58, 139, 0, 58, 139, 0, 58, 0, 166, 277, 0, 58, 166,
      0, 58, 0, 139, 277, 0, 58, 139, 0, 58, 139, 0, 115, 0, 58, 0, 166, 277, 0, 58, 166,
      0, 803, 112, 0, 58, 0, 139, 277, 0, 58, 139, 0, 803, 112, 115, 0, 58, 139, 0, 85, 88,
      0, 0, 58, 139, 0, 139, 0, 166, 277, 0, 139, 277, 0, 139, 0, 58, 166, 0, 58, 139, 0,
      58, 139, 0, 58, 0, 166, 277, 0, 58, 166, 0, 58, 0, 139, 277, 0, 58, 139, 0, 58, 139,
      0, 34, 37, 0, 0, 112, 115, 0, 58, 139, 0, 112, 115, 0, 139, 0, 166, 613, 0, 139, 613,
      0, 112, 115, 0, 139, 0, 58, 166, 0, 58, 139, 0, 0, 58, 139, 0, 139, 0, 166, 613, 0,
      139, 613, 0, 139, 0, 58, 166, 0, 58, 139, 0, 58, 139, 0, 58, 0, 166, 613, 0, 58, 166,
      0, 58, 0, 139, 613, 0, 58, 139, 0, 58, 139, 0, 115, 0, 58, 0, 166, 613, 0, 58, 166,
      0, 803, 112, 0, 58, 0, 139, 613, 0, 58, 139, 0, 803, 112, 115, 0, 58, 139, 0]),
  ([7, 4, 7, 6, 6, 4, 4], [34, 0, 85, 88, 0, 112, 0, 0, 58, 139, 0, 139, 142, 0, 277, 280, 0, 166, 688, 0, 166,
      277, 0, 64, 139, 0, 58, 61, 0, 166, 277, 0, 995, 58, 0, 277, 280, 0, 166, 688, 0, 166,
      277, 0, 58, 61, 0, 166, 277, 0, 58, 142, 0, 58, 139, 0, 112, 0, 58, 0, 277, 280, 0,
      166, 688, 0, 166, 277, 0, 58, 61, 0, 166, 277, 0, 803, 34, 37, 0, 112, 0, 0, 58, 139,
      0, 139, 142, 0, 613, 616, 0, 166, 613, 0, 166, 304, 0, 64, 139, 0, 58, 61, 0, 166, 304,
      0, 995, 58, 0, 613, 616, 0, 166, 613, 0, 166, 304, 0, 58, 61, 0, 166, 304, 0, 58, 142,
      0, 58, 139, 0, 112, 0, 58, 0, 613, 616, 0, 166, 613, 0, 166, 304, 0, 58, 61, 0, 166,
      304, 0, 803]),
  ([7, 4, 7, 7, 4, 5, 4], [34, 37, 85, 0]),
  ([7, 4, 7, 7, 5, 4, 4], [34, 37, 85, 0]),
  ([7, 4, 8, 4, 6, 5, 4], [33]),
  ([7, 4, 8, 5, 5, 5, 4], [33]),
  ([7, 4, 8, 5, 6, 4, 4], [33]),
  ([7, 4, 8, 6, 4, 5, 4], [33]),
  ([7, 4, 8, 6, 5, 4, 4], [33]),
  ([7, 4, 8, 7, 4, 4, 4], [33]),
  ([7, 5, 4, 7, 6, 5, 4], [37, 0, 112, 0, 0, 61, 139, 0, 139, 0, 85, 0, 166, 304, 0, 85, 166, 0, 998, 61, 139,
      0, 64, 139, 0, 61, 64, 0, 85, 166, 0, 61, 0, 85, 0, 166, 304, 0, 85, 166, 0, 61,
      64, 0, 85, 166, 0, 61, 64, 0, 998, 61, 139, 0, 61, 112, 0, 61, 0, 85, 0, 166, 304,
      0, 85, 166, 0, 61, 64, 0, 85, 166, 0, 37, 40, 0, 0, 61, 139, 0, 139, 0, 85, 0,
      166, 808, 0, 85, 166, 0, 998, 61, 139, 0, 64, 139, 0, 61, 64, 0, 85, 166, 0, 61, 0,
      85, 0, 166, 808, 0, 85, 166, 0, 61, 64, 0, 85, 166, 0, 61, 64, 0, 998, 61, 139, 0]),
  ([7, 5, 5, 6, 6, 5, 4], [0, 0, 112, 0, 64, 88, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 112, 0, 88,
      139, 0, 85, 88, 0, 166, 0, 305, 166, 304, 0, 85, 112, 0, 85, 88, 0, 166, 0, 305, 166,
      304, 0, 112, 0, 64, 139, 0, 61, 64, 0, 166, 0, 305, 166, 304, 0, 61, 112, 0, 61, 64,
      0, 166, 0, 305, 166, 304, 0, 0, 64, 88, 0, 58, 61, 85, 0, 88, 139, 0, 85, 88, 0,
      166, 0, 305, 166, 304, 0, 64, 139, 0, 61, 64, 0, 166, 0, 305, 166, 304, 0, 64, 88, 0,
      58, 64, 88, 0, 0, 58, 61, 85, 0, 85, 88, 0, 166, 0, 305, 166, 304, 0, 61, 64, 0,
      166, 0, 305, 166, 304, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85,
      0, 64, 88, 0, 58, 61, 85, 0, 64, 88, 0, 58, 61, 85, 0, 0, 61, 85, 0, 58, 61,
      85, 0, 85, 112, 0, 85, 88, 0, 166, 0, 305, 166, 304, 0, 61, 112, 0, 61, 64, 0, 166,
      0, 305, 166, 304, 0, 0, 58, 61, 85, 0, 85, 88, 0, 166, 0, 305, 166, 304, 0, 61, 64,
      0, 166, 0, 305, 166, 304, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61,
      85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61,
      85, 0, 112, 0, 64, 88, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 112, 0, 64,
      88, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 37, 40, 0, 112, 0, 88, 139, 0,
      85, 88, 0, 166, 0, 305, 166, 304, 0, 85, 112, 0, 85, 88, 0, 166, 0, 305, 166, 304, 0,
      37, 40, 0, 112, 0, 64, 139, 0, 61, 64, 0, 166, 0, 305, 166, 304, 0, 61, 112, 0, 61,
      64, 0, 166, 0, 305, 166, 304, 0, 40, 0, 0, 64, 88, 0, 58, 61, 85, 0, 88, 139, 0,
      85, 88, 0, 166, 0, 809, 166, 808, 0, 64, 139, 0, 61, 64, 0, 166, 0, 809, 166, 808, 0,
      64, 88, 0, 58, 64, 88, 0, 0, 58, 61, 85, 0, 85, 88, 0, 166, 0, 809, 166, 808, 0,
      61, 64, 0, 166, 0, 809, 166, 808, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58, 61, 85, 0,
      58, 61, 85, 0, 64, 88, 0, 58, 61, 85, 0, 64, 88, 0, 58, 61, 85, 0, 31, 34, 0,
      0, 58, 61, 85, 0, 85, 88, 0, 166, 0, 998, 166, 997, 0, 61, 64, 0, 166, 0, 998, 166,
      997, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 37, 0, 0,
      61, 85, 0, 58, 61, 85, 0, 85, 112, 0, 85, 88, 0, 166, 0, 998, 166, 997, 0, 61, 112,
      0, 61, 64, 0, 166, 0, 998, 166, 997, 0, 0, 58, 61, 85, 0, 85, 88, 0, 166, 0, 998,
      166, 997, 0, 61, 64, 0, 166, 0, 998, 166, 997, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58,
      61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0,
      61, 85, 0, 58, 61, 85, 0, 31, 34, 0, 0, 58, 61, 85, 0, 85, 88, 0, 166, 0, 998,
      166, 997, 0, 61, 64, 0, 166, 0, 998, 166, 997, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58,
      61, 85, 0, 58, 61, 85, 0, 37, 40, 0, 112, 0, 64, 88, 0, 58, 61, 85, 0, 61, 85,
      0, 58, 61, 85, 0, 37, 40, 0, 112, 0, 64, 88, 0, 58, 61, 85, 0, 61, 85, 0, 58,
      61, 85, 0]),
  ([7, 5, 5, 7, 5, 5, 4], [37, 0, 0, 61, 85, 0, 61, 85, 0, 58, 139, 0, 85, 112, 0, 85, 0, 139, 0, 1190, 998,
      85, 139, 0, 61, 112, 0, 61, 0, 139, 0, 1190, 998, 61, 139, 0, 0, 61, 85, 0, 58, 139,
      0, 85, 0, 139, 0, 1190, 998, 85, 139, 0, 61, 0, 139, 0, 1190, 998, 61, 139, 0, 0, 58,
      139, 0, 85, 139, 0, 61, 139, 0, 58, 139, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 139,
      0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 139, 0,
      61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61,
      85, 0, 61, 85, 0, 58, 139, 0, 37, 0, 0, 61, 85, 0, 58, 139, 0, 85, 0, 139, 0,
      1190, 998, 85, 139, 0, 61, 0, 139, 0, 1190, 998, 61, 139, 0, 0, 58, 139, 0, 85, 139, 0,
      61, 139, 0, 58, 139, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 139, 0, 61, 85, 0, 58,
      61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 139, 0, 31, 34, 0, 0, 58,
      139, 0, 85, 139, 0, 61, 139, 0, 58, 139, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 139,
      0]),
  ([7, 5, 5, 7, 6, 4, 4], [37, 0, 112, 0, 0, 61, 88, 0, 85, 88, 0, 998, 61, 64, 0, 998, 64, 88, 0, 58, 61,
      85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 88, 0, 61, 88, 0, 61, 85, 0, 61, 85, 0,
      58, 61, 85, 0, 37, 40, 0, 0, 61, 88, 0, 85, 88, 0, 998, 61, 64, 0, 998, 64, 88,
      0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 88, 0, 61, 88, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders28_valid : (orders28.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders29 : List (List ℕ × List ℕ) := [
  ([7, 5, 6, 5, 6, 5, 4], [0, 0, 88, 0, 64, 112, 0, 58, 112, 0, 58, 85, 0, 58, 112, 0, 88, 0, 112, 139, 0,
      112, 115, 0, 166, 0, 281, 166, 280, 0, 85, 88, 0, 112, 115, 0, 166, 0, 281, 166, 280, 0,
      0, 64, 112, 0, 58, 112, 0, 112, 139, 0, 112, 115, 0, 166, 0, 281, 166, 280, 0, 64, 112,
      0, 61, 64, 112, 0, 64, 139, 0, 58, 64, 0, 166, 0, 281, 166, 280, 0, 0, 58, 112, 0,
      112, 115, 0, 166, 0, 281, 166, 280, 0, 61, 64, 112, 0, 58, 64, 0, 166, 0, 281, 166, 280,
      0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 64, 112, 0, 58, 112, 0, 64, 112, 0, 58, 112,
      0, 88, 0, 64, 139, 0, 58, 64, 0, 166, 0, 281, 166, 280, 0, 58, 88, 0, 58, 64, 0,
      166, 0, 281, 166, 280, 0, 0, 58, 85, 0, 58, 112, 0, 85, 88, 0, 112, 115, 0, 166, 0,
      281, 166, 280, 0, 0, 58, 112, 0, 112, 115, 0, 166, 0, 281, 166, 280, 0, 61, 64, 112, 0,
      58, 64, 0, 166, 0, 281, 166, 280, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 58, 88, 0,
      58, 64, 0, 166, 0, 281, 166, 280, 0, 58, 85, 0, 58, 115, 0, 58, 85, 0, 58, 112, 0,
      58, 85, 0, 58, 112, 0, 88, 0, 64, 112, 0, 58, 112, 0, 58, 85, 0, 58, 112, 0, 88,
      0, 64, 112, 0, 58, 112, 0, 58, 85, 0, 58, 112, 0, 34, 40, 0, 88, 0, 112, 139, 0,
      112, 115, 0, 166, 0, 281, 166, 280, 0, 85, 88, 0, 112, 115, 0, 166, 0, 281, 166, 280, 0,
      40, 0, 0, 64, 112, 0, 58, 112, 0, 112, 139, 0, 112, 115, 0, 166, 0, 617, 166, 616, 0,
      64, 112, 0, 61, 64, 112, 0, 64, 139, 0, 58, 64, 0, 166, 0, 617, 166, 616, 0, 0, 58,
      112, 0, 112, 115, 0, 166, 0, 617, 166, 616, 0, 61, 64, 112, 0, 58, 64, 0, 166, 0, 617,
      166, 616, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 64, 112, 0, 58, 112, 0, 64, 112, 0,
      58, 112, 0, 31, 34, 0, 0, 58, 112, 0, 112, 115, 0, 166, 0, 995, 166, 994, 0, 61, 64,
      112, 0, 58, 64, 0, 166, 0, 995, 166, 994, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 34,
      40, 0, 88, 0, 64, 139, 0, 58, 64, 0, 166, 0, 281, 166, 280, 0, 58, 88, 0, 58, 64,
      0, 166, 0, 281, 166, 280, 0, 34, 0, 0, 58, 85, 0, 58, 112, 0, 85, 88, 0, 112, 115,
      0, 166, 0, 995, 166, 994, 0, 0, 58, 112, 0, 112, 115, 0, 166, 0, 995, 166, 994, 0, 61,
      64, 112, 0, 58, 64, 0, 166, 0, 995, 166, 994, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0,
      58, 88, 0, 58, 64, 0, 166, 0, 995, 166, 994, 0, 58, 85, 0, 58, 115, 0, 58, 85, 0,
      58, 112, 0, 58, 85, 0, 58, 112, 0, 31, 34, 0, 0, 58, 112, 0, 112, 115, 0, 166, 0,
      995, 166, 994, 0, 61, 64, 112, 0, 58, 64, 0, 166, 0, 995, 166, 994, 0, 58, 115, 0, 58,
      112, 0, 58, 112, 0, 34, 40, 0, 88, 0, 64, 112, 0, 58, 112, 0, 58, 85, 0, 58, 112,
      0, 34, 40, 0, 88, 0, 64, 112, 0, 58, 112, 0, 58, 85, 0, 58, 112, 0]),
  ([7, 5, 6, 6, 5, 5, 4], [0, 0, 85, 0, 61, 112, 0, 58, 139, 0, 58, 85, 0, 58, 139, 0, 85, 0, 112, 115, 0,
      139, 0, 166, 0, 278, 166, 277, 0, 139, 142, 0, 278, 85, 88, 0, 139, 0, 166, 0, 278, 166,
      277, 0, 139, 142, 0, 278, 0, 61, 112, 0, 58, 139, 0, 112, 115, 0, 139, 0, 166, 0, 278,
      166, 277, 0, 139, 142, 0, 278, 61, 112, 0, 61, 139, 0, 0, 58, 139, 0, 139, 0, 166, 0,
      278, 166, 277, 0, 139, 142, 0, 278, 61, 139, 0, 58, 139, 0, 58, 61, 0, 166, 0, 278, 166,
      277, 0, 58, 61, 0, 139, 142, 0, 278, 58, 139, 0, 61, 115, 0, 58, 61, 0, 166, 0, 278,
      166, 277, 0, 61, 112, 0, 58, 61, 0, 139, 142, 0, 278, 61, 112, 0, 58, 139, 0, 0, 58,
      85, 0, 58, 139, 0, 85, 88, 0, 139, 0, 166, 0, 278, 166, 277, 0, 139, 142, 0, 278, 0,
      58, 139, 0, 139, 0, 166, 0, 278, 166, 277, 0, 139, 142, 0, 278, 61, 139, 0, 58, 139, 0,
      58, 61, 0, 166, 0, 278, 166, 277, 0, 58, 61, 0, 139, 142, 0, 278, 58, 139, 0, 58, 88,
      0, 58, 139, 0, 58, 85, 0, 58, 61, 0, 166, 0, 278, 166, 277, 0, 58, 85, 0, 58, 61,
      0, 139, 142, 0, 278, 58, 85, 0, 58, 139, 0, 85, 0, 61, 115, 0, 58, 61, 0, 166, 0,
      278, 166, 277, 0, 58, 85, 0, 58, 61, 0, 166, 0, 278, 166, 277, 0, 85, 0, 61, 112, 0,
      58, 61, 0, 139, 142, 0, 278, 58, 85, 0, 58, 61, 0, 139, 142, 0, 278, 85, 0, 61, 112,
      0, 58, 139, 0, 58, 85, 0, 58, 139, 0, 34, 37, 0, 85, 0, 112, 115, 0, 139, 0, 166,
      0, 278, 166, 277, 0, 139, 142, 0, 278, 85, 88, 0, 139, 0, 166, 0, 278, 166, 277, 0, 139,
      142, 0, 278, 37, 0, 0, 61, 112, 0, 58, 139, 0, 112, 115, 0, 139, 0, 166, 0, 614, 166,
      613, 0, 139, 142, 0, 614, 61, 112, 0, 61, 139, 0, 0, 58, 139, 0, 139, 0, 166, 0, 614,
      166, 613, 0, 139, 142, 0, 614, 61, 139, 0, 58, 139, 0, 58, 61, 0, 166, 0, 614, 166, 613,
      0, 58, 61, 0, 139, 142, 0, 614, 58, 139, 0, 61, 115, 0, 58, 61, 0, 166, 0, 614, 166,
      613, 0, 61, 112, 0, 58, 61, 0, 139, 142, 0, 614, 61, 112, 0, 58, 139, 0, 31, 34, 0,
      0, 58, 139, 0, 139, 0, 166, 0, 803, 166, 802, 0, 139, 142, 0, 803, 61, 139, 0, 58, 139,
      0, 58, 61, 0, 166, 0, 803, 166, 802, 0, 58, 61, 0, 139, 142, 0, 803, 58, 139, 0, 34,
      0, 0, 58, 85, 0, 58, 139, 0, 85, 88, 0, 139, 0, 166, 0, 803, 166, 802, 0, 139, 142,
      0, 803, 0, 58, 139, 0, 139, 0, 166, 0, 803, 166, 802, 0, 139, 142, 0, 803, 61, 139, 0,
      58, 139, 0, 58, 61, 0, 166, 0, 803, 166, 802, 0, 58, 61, 0, 139, 142, 0, 803, 58, 139,
      0, 58, 88, 0, 58, 139, 0, 58, 85, 0, 58, 61, 0, 166, 0, 803, 166, 802, 0, 58, 85,
      0, 58, 61, 0, 139, 142, 0, 803, 58, 85, 0, 58, 139, 0, 31, 34, 0, 0, 58, 139, 0,
      139, 0, 166, 0, 803, 166, 802, 0, 139, 142, 0, 803, 61, 139, 0, 58, 139, 0, 58, 61, 0,
      166, 0, 803, 166, 802, 0, 58, 61, 0, 139, 142, 0, 803, 58, 139, 0, 34, 37, 0, 85, 0,
      61, 115, 0, 58, 61, 0, 166, 0, 278, 166, 277, 0, 58, 85, 0, 58, 61, 0, 166, 0, 278,
      166, 277, 0, 34, 37, 0, 85, 0, 61, 112, 0, 58, 61, 0, 139, 142, 0, 278, 58, 85, 0,
      58, 61, 0, 139, 142, 0, 278, 34, 37, 0, 85, 0, 61, 112, 0, 58, 139, 0, 58, 85, 0,
      58, 139, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders29_valid : (orders29.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders30 : List (List ℕ × List ℕ) := [
  ([7, 5, 6, 6, 6, 4, 4], [0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 64, 0, 139, 142, 0, 0, 166, 0, 688,
      0, 832, 1381, 1384, 0, 640, 1378, 1384, 0, 826, 1378, 1381, 0, 166, 688, 0, 166, 277, 0, 305, 281,
      278, 277, 280, 304, 0, 688, 0, 832, 1381, 1384, 0, 640, 1378, 1384, 0, 826, 1378, 1381, 0, 277, 280,
      304, 0, 166, 688, 0, 58, 61, 0, 0, 166, 0, 688, 0, 1021, 1381, 1384, 0, 1018, 1378, 1384, 0,
      826, 1378, 1381, 0, 166, 688, 0, 166, 277, 0, 305, 281, 278, 277, 280, 304, 0, 688, 0, 1021, 1381,
      1384, 0, 1018, 1378, 1384, 0, 826, 1378, 1381, 0, 277, 280, 304, 0, 166, 688, 0, 61, 112, 0, 58,
      61, 0, 0, 166, 0, 688, 0, 1021, 1381, 1384, 0, 1018, 1378, 1384, 0, 826, 1378, 1381, 0, 166, 688,
      0, 166, 277, 0, 305, 281, 278, 277, 280, 304, 0, 688, 0, 1021, 1381, 1384, 0, 1018, 1378, 1384, 0,
      826, 1378, 1381, 0, 277, 280, 304, 0, 166, 688, 0, 88, 0, 64, 0, 139, 142, 0, 0, 166, 0,
      856, 0, 832, 1381, 1384, 0, 640, 1378, 1384, 0, 826, 1378, 1381, 0, 166, 856, 0, 166, 277, 0, 305,
      281, 278, 277, 280, 304, 0, 856, 0, 832, 1381, 1384, 0, 640, 1378, 1384, 0, 826, 1378, 1381, 0, 277,
      280, 304, 0, 166, 856, 0, 58, 61, 0, 0, 166, 0, 856, 0, 1021, 1381, 1384, 0, 1018, 1378, 1384,
      0, 826, 1378, 1381, 0, 166, 856, 0, 166, 277, 0, 305, 281, 278, 277, 280, 304, 0, 856, 0, 1021,
      1381, 1384, 0, 1018, 1378, 1384, 0, 826, 1378, 1381, 0, 277, 280, 304, 0, 166, 856, 0, 58, 85, 0,
      58, 61, 0, 0, 166, 0, 1045, 0, 1021, 1381, 1384, 0, 1018, 1378, 1384, 0, 826, 1378, 1381, 0, 166,
      1045, 0, 166, 277, 0, 305, 281, 278, 277, 280, 304, 0, 1045, 0, 1021, 1381, 1384, 0, 1018, 1378, 1384,
      0, 826, 1378, 1381, 0, 277, 280, 304, 0, 166, 1045, 0, 85, 0, 61, 112, 0, 58, 61, 0, 0,
      166, 0, 1045, 0, 1021, 1381, 1384, 0, 1018, 1378, 1384, 0, 826, 1378, 1381, 0, 166, 1045, 0, 166, 277,
      0, 305, 281, 278, 277, 280, 304, 0, 1045, 0, 1021, 1381, 1384, 0, 1018, 1378, 1384, 0, 826, 1378, 1381,
      0, 277, 280, 304, 0, 166, 1045, 0, 58, 85, 0, 58, 61, 0, 0, 166, 0, 1045, 0, 1021, 1381,
      1384, 0, 1018, 1378, 1384, 0, 826, 1378, 1381, 0, 166, 1045, 0, 166, 277, 0, 305, 281, 278, 277, 280,
      304, 0, 1045, 0, 1021, 1381, 1384, 0, 1018, 1378, 1384, 0, 826, 1378, 1381, 0, 277, 280, 304, 0, 166,
      1045, 0, 85, 88, 112, 0, 85, 88, 112, 0, 34, 37, 0, 85, 88, 112, 0, 37, 40, 0, 112,
      0, 64, 0, 139, 142, 0, 0, 166, 0, 613, 616, 688, 0, 832, 1381, 1384, 0, 166, 613, 0, 166,
      613, 0, 305, 617, 614, 613, 616, 304, 0, 613, 616, 688, 0, 832, 1381, 1384, 0, 613, 616, 304, 0,
      166, 613, 0, 58, 61, 0, 0, 166, 0, 613, 616, 688, 0, 1021, 1381, 1384, 0, 166, 613, 0, 166,
      613, 0, 305, 617, 614, 613, 616, 304, 0, 613, 616, 688, 0, 1021, 1381, 1384, 0, 613, 616, 304, 0,
      166, 613, 0, 61, 112, 0, 58, 61, 0, 0, 166, 0, 613, 616, 688, 0, 1021, 1381, 1384, 0, 166,
      613, 0, 166, 613, 0, 305, 617, 614, 613, 616, 304, 0, 613, 616, 688, 0, 1021, 1381, 1384, 0, 613,
      616, 304, 0, 166, 613, 0, 34, 40, 0, 88, 0, 64, 0, 139, 142, 0, 0, 166, 0, 802, 808,
      856, 0, 640, 1378, 1384, 0, 166, 802, 0, 166, 802, 0, 809, 281, 803, 802, 280, 808, 0, 802, 808,
      856, 0, 640, 1378, 1384, 0, 802, 280, 808, 0, 166, 802, 0, 58, 61, 0, 0, 166, 0, 802, 808,
      856, 0, 1018, 1378, 1384, 0, 166, 802, 0, 166, 802, 0, 809, 281, 803, 802, 280, 808, 0, 802, 808,
      856, 0, 1018, 1378, 1384, 0, 802, 280, 808, 0, 166, 802, 0, 58, 85, 0, 58, 61, 0, 0, 166,
      0, 802, 808, 1045, 0, 1018, 1378, 1384, 0, 166, 802, 0, 166, 802, 0, 809, 281, 803, 802, 280, 808,
      0, 802, 808, 1045, 0, 1018, 1378, 1384, 0, 802, 280, 808, 0, 166, 802, 0, 34, 37, 0, 85, 0,
      61, 112, 0, 58, 61, 0, 0, 166, 0, 994, 997, 1045, 0, 826, 1378, 1381, 0, 166, 994, 0, 166,
      277, 0, 998, 995, 278, 277, 994, 997, 0, 994, 997, 1045, 0, 826, 1378, 1381, 0, 277, 994, 997, 0,
      166, 994, 0, 58, 85, 0, 58, 61, 0, 0, 166, 0, 994, 997, 1045, 0, 826, 1378, 1381, 0, 166,
      994, 0, 166, 277, 0, 998, 995, 278, 277, 994, 997, 0, 994, 997, 1045, 0, 826, 1378, 1381, 0, 277,
      994, 997, 0, 166, 994, 0, 34, 37, 0, 85, 88, 112, 0, 34, 37, 0, 85, 88, 112, 0]),
  ([7, 5, 6, 7, 4, 5, 4], [37, 0, 85, 0, 61, 115, 0, 61, 0, 0, 139, 166, 0, 139, 142, 0, 826, 1381, 0, 637, 1378,
      1381, 0, 139, 277, 0, 1190, 139, 166, 0, 278, 166, 277, 0, 278, 139, 277, 0, 58, 61, 0, 139,
      166, 0, 278, 85, 0, 61, 0, 0, 139, 166, 0, 139, 142, 0, 826, 1381, 0, 637, 1378, 1381, 0,
      139, 277, 0, 1190, 139, 166, 0, 278, 166, 277, 0, 278, 139, 277, 0, 58, 61, 0, 139, 166, 0,
      278, 58, 85, 0, 58, 61, 0, 139, 166, 0, 278, 34, 37, 0, 85, 0, 61, 0, 0, 139, 166,
      0, 803, 139, 802, 0, 1190, 139, 166, 0, 278, 166, 802, 0, 803, 139, 802, 0, 58, 61, 0, 139,
      166, 0, 278, 58, 85, 0, 58, 61, 0, 139, 166, 0, 278]),
  ([7, 5, 6, 7, 5, 4, 4], [37, 0, 85, 0, 61, 112, 0, 61, 0, 0, 139, 142, 0, 166, 0, 826, 1381, 0, 637, 1378, 1381,
      0, 166, 826, 0, 139, 277, 0, 998, 139, 142, 0, 278, 278, 142, 277, 0, 139, 277, 0, 58, 61,
      0, 139, 142, 0, 278, 85, 0, 61, 0, 0, 139, 142, 0, 166, 0, 826, 1381, 0, 637, 1378, 1381,
      0, 166, 826, 0, 139, 277, 0, 998, 139, 142, 0, 278, 278, 142, 277, 0, 139, 277, 0, 58, 61,
      0, 139, 142, 0, 278, 58, 85, 0, 58, 61, 0, 139, 142, 0, 278, 34, 37, 0, 85, 0, 61,
      0, 0, 139, 142, 0, 803, 139, 802, 0, 998, 139, 142, 0, 278, 803, 142, 802, 0, 139, 802, 0,
      58, 61, 0, 139, 142, 0, 278, 58, 85, 0, 58, 61, 0, 139, 142, 0, 278]),
  ([7, 5, 7, 4, 6, 5, 4], [34, 0, 88, 0, 0, 58, 139, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166,
      280, 0, 1187, 281, 112, 1186, 0, 995, 64, 139, 0, 58, 64, 0, 112, 166, 0, 58, 139, 0, 58,
      0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 280, 0, 1187, 281, 112, 1186, 0, 58, 64,
      0, 112, 166, 0, 58, 64, 0, 995, 58, 139, 0, 58, 88, 0, 58, 0, 0, 112, 166, 0, 112,
      166, 0, 112, 166, 0, 166, 280, 0, 1187, 281, 112, 1186, 0, 58, 64, 0, 112, 166, 0, 34, 40,
      0, 0, 58, 139, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 616, 0, 1187,
      617, 112, 1186, 0, 995, 64, 139, 0, 58, 64, 0, 112, 166, 0, 58, 139, 0, 58, 0, 0, 112,
      166, 0, 112, 166, 0, 112, 166, 0, 166, 616, 0, 1187, 617, 112, 1186, 0, 58, 64, 0, 112, 166,
      0, 58, 64, 0, 995, 58, 139, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders30_valid : (orders30.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders31 : List (List ℕ × List ℕ) := [
  ([7, 5, 7, 5, 5, 5, 4], [34, 0, 0, 58, 85, 0, 58, 0, 112, 115, 139, 0, 58, 112, 0, 85, 88, 0, 0, 112, 115,
      139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1187, 995, 115, 0, 1187, 803, 112, 0, 995,
      803, 112, 115, 139, 0, 0, 58, 0, 112, 115, 139, 0, 58, 112, 0, 0, 112, 115, 139, 0, 112,
      115, 139, 0, 112, 115, 139, 0, 139, 0, 1187, 995, 115, 0, 1187, 803, 112, 0, 995, 803, 112, 115,
      139, 0, 0, 58, 112, 0, 112, 115, 139, 0, 61, 139, 0, 58, 139, 0, 58, 115, 0, 58, 112,
      0, 58, 112, 0, 58, 0, 139, 0, 1187, 995, 58, 139, 0, 58, 0, 115, 0, 1187, 803, 58, 115,
      0, 58, 0, 112, 0, 995, 803, 58, 112, 0, 58, 0, 112, 115, 139, 0, 58, 112, 0, 58, 88,
      0, 58, 0, 139, 0, 1187, 995, 58, 139, 0, 58, 85, 0, 58, 0, 115, 0, 1187, 803, 58, 115,
      0, 58, 85, 0, 58, 0, 112, 0, 995, 803, 58, 112, 0, 58, 85, 0, 58, 0, 112, 115, 139,
      0, 58, 112, 0, 34, 0, 0, 58, 0, 112, 115, 139, 0, 58, 112, 0, 0, 112, 115, 139, 0,
      112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1187, 995, 115, 0, 1187, 803, 112, 0, 995, 803, 112,
      115, 139, 0, 0, 58, 112, 0, 112, 115, 139, 0, 61, 139, 0, 58, 139, 0, 58, 115, 0, 58,
      112, 0, 58, 112, 0, 58, 0, 139, 0, 1187, 995, 58, 139, 0, 58, 0, 115, 0, 1187, 803, 58,
      115, 0, 58, 0, 112, 0, 995, 803, 58, 112, 0, 58, 0, 112, 115, 139, 0, 58, 112, 0, 31,
      34, 0, 0, 58, 112, 0, 112, 115, 139, 0, 61, 139, 0, 58, 139, 0, 58, 115, 0, 58, 112,
      0, 58, 112, 0]),
  ([7, 5, 7, 5, 6, 4, 4], [34, 0, 88, 0, 0, 58, 112, 0, 112, 0, 995, 112, 0, 281, 803, 64, 112, 0, 58, 112, 0,
      58, 64, 0, 995, 58, 0, 112, 0, 281, 803, 58, 112, 0, 58, 112, 0, 58, 112, 0, 58, 85,
      0, 58, 0, 112, 0, 281, 803, 58, 112, 0, 34, 40, 0, 0, 58, 112, 0, 112, 0, 995, 112,
      0, 617, 803, 64, 112, 0, 58, 112, 0, 58, 64, 0, 995, 58, 0, 112, 0, 617, 803, 58, 112,
      0, 58, 112, 0, 58, 112, 0]),
  ([7, 5, 7, 6, 4, 5, 4], [34, 0, 85, 0, 0, 58, 115, 0, 115, 0, 0, 139, 166, 0, 139, 142, 0, 637, 1378, 0, 1378,
      1381, 1429, 0, 499, 3874, 7330, 0, 499, 331, 3874, 0, 139, 277, 0, 139, 166, 0, 278, 1187, 166, 277,
      0, 278, 139, 277, 0, 803, 61, 115, 0, 58, 61, 0, 139, 166, 0, 278, 58, 0, 0, 139, 166,
      0, 139, 142, 0, 826, 1378, 0, 826, 1378, 1381, 0, 139, 277, 0, 139, 166, 0, 278, 1187, 166, 277,
      0, 278, 139, 277, 0, 58, 61, 0, 139, 166, 0, 278, 58, 115, 0, 58, 61, 0, 803, 58, 115,
      0, 58, 85, 0, 58, 0, 0, 139, 166, 0, 139, 142, 0, 826, 1378, 0, 826, 1378, 1381, 0, 139,
      277, 0, 139, 166, 0, 278, 1187, 166, 277, 0, 278, 139, 277, 0, 58, 61, 0, 139, 166, 0, 278,
      34, 37, 0, 0, 58, 115, 0, 115, 0, 0, 139, 166, 0, 614, 139, 613, 0, 139, 166, 0, 139,
      142, 0, 250, 307, 0, 1378, 1381, 1429, 0, 499, 6751, 7330, 0, 499, 715, 3874, 0, 1187, 166, 613, 0,
      614, 139, 613, 0, 803, 61, 115, 0, 58, 61, 0, 139, 166, 0, 139, 142, 0, 250, 307, 0, 826,
      1378, 1381, 0, 58, 0, 0, 139, 166, 0, 614, 139, 613, 0, 139, 166, 0, 139, 142, 0, 250, 307,
      0, 826, 1378, 1381, 0, 1187, 166, 613, 0, 614, 139, 613, 0, 58, 61, 0, 139, 166, 0, 139, 142,
      0, 250, 307, 0, 826, 1378, 1381, 0, 58, 115, 0, 58, 61, 0, 803, 58, 115, 0]),
  ([7, 5, 7, 6, 5, 4, 4], [34, 0, 85, 0, 0, 58, 112, 0, 112, 0, 0, 139, 142, 0, 166, 0, 637, 1378, 0, 1378, 1381,
      1429, 0, 496, 3874, 7138, 0, 496, 331, 3874, 0, 166, 637, 0, 139, 277, 0, 139, 142, 0, 278, 995,
      278, 142, 277, 0, 139, 277, 0, 803, 61, 112, 0, 58, 61, 0, 139, 142, 0, 278, 58, 0, 0,
      139, 142, 0, 166, 0, 826, 1378, 0, 826, 1378, 1381, 0, 166, 826, 0, 139, 277, 0, 139, 142, 0,
      278, 995, 278, 142, 277, 0, 139, 277, 0, 58, 61, 0, 139, 142, 0, 278, 58, 61, 0, 803, 58,
      112, 0, 58, 112, 0, 58, 85, 0, 58, 0, 0, 139, 142, 0, 166, 0, 826, 1378, 0, 826, 1378,
      1381, 0, 166, 826, 0, 139, 277, 0, 139, 142, 0, 278, 995, 278, 142, 277, 0, 139, 277, 0, 58,
      61, 0, 139, 142, 0, 278, 34, 37, 0, 0, 58, 112, 0, 112, 0, 0, 139, 142, 0, 614, 139,
      613, 0, 139, 142, 0, 166, 0, 250, 304, 0, 1378, 1381, 1429, 0, 496, 6751, 7138, 0, 496, 715, 3874,
      0, 166, 250, 0, 995, 614, 142, 613, 0, 139, 613, 0, 803, 61, 112, 0, 58, 61, 0, 139, 142,
      0, 166, 0, 250, 304, 0, 826, 1378, 1381, 0, 166, 250, 0, 58, 0, 0, 139, 142, 0, 614, 139,
      613, 0, 139, 142, 0, 166, 0, 250, 304, 0, 826, 1378, 1381, 0, 166, 250, 0, 995, 614, 142, 613,
      0, 139, 613, 0, 58, 61, 0, 139, 142, 0, 166, 0, 250, 304, 0, 826, 1378, 1381, 0, 166, 250,
      0, 58, 61, 0, 803, 58, 112, 0, 58, 112, 0]),
  ([7, 5, 7, 7, 4, 4, 4], [34, 37, 85, 0]),
  ([7, 5, 8, 4, 5, 5, 4], [33]),
  ([7, 5, 8, 4, 6, 4, 4], [33]),
  ([7, 5, 8, 5, 4, 5, 4], [33]),
  ([7, 5, 8, 5, 5, 4, 4], [33]),
  ([7, 5, 8, 6, 4, 4, 4], [33])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders31_valid : (orders31.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders32 : List (List ℕ × List ℕ) := [
  ([7, 6, 4, 6, 6, 5, 4], [0, 0, 61, 64, 112, 0, 112, 0, 139, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 253, 256,
      304, 0, 496, 0, 907, 1381, 1384, 0, 496, 1375, 1384, 0, 496, 1375, 1381, 0, 166, 253, 0, 88, 166,
      0, 85, 166, 0, 85, 88, 0, 253, 256, 304, 0, 496, 0, 907, 1381, 1384, 0, 496, 1375, 1384, 0,
      496, 1375, 1381, 0, 85, 88, 0, 166, 253, 0, 88, 139, 0, 85, 88, 0, 253, 256, 304, 0, 496,
      0, 907, 1381, 1384, 0, 496, 1375, 1384, 0, 496, 1375, 1381, 0, 112, 115, 0, 0, 85, 166, 0, 85,
      166, 0, 166, 0, 253, 256, 304, 0, 496, 0, 1075, 1381, 1384, 0, 496, 1375, 1384, 0, 496, 1375, 1381,
      0, 166, 253, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0, 253, 256, 304, 0, 496, 0, 1075, 1381,
      1384, 0, 496, 1375, 1384, 0, 496, 1375, 1381, 0, 85, 88, 0, 166, 253, 0, 61, 64, 112, 0, 64,
      0, 139, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 253, 256, 304, 0, 832, 0, 832, 1381, 1384,
      0, 523, 1375, 1384, 0, 832, 1375, 1381, 0, 166, 253, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0,
      253, 256, 304, 0, 832, 0, 832, 1381, 1384, 0, 523, 1375, 1384, 0, 832, 1375, 1381, 0, 85, 88, 0,
      166, 253, 0, 88, 139, 0, 85, 88, 0, 253, 256, 304, 0, 832, 0, 832, 1381, 1384, 0, 523, 1375,
      1384, 0, 832, 1375, 1381, 0, 61, 64, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 253, 256, 304,
      0, 1021, 0, 1021, 1381, 1384, 0, 1021, 1375, 1384, 0, 832, 1375, 1381, 0, 166, 253, 0, 88, 166, 0,
      85, 166, 0, 85, 88, 0, 253, 256, 304, 0, 1021, 0, 1021, 1381, 1384, 0, 1021, 1375, 1384, 0, 832,
      1375, 1381, 0, 85, 88, 0, 166, 253, 0, 61, 0, 112, 115, 0, 0, 85, 166, 0, 85, 166, 0,
      166, 0, 253, 256, 304, 0, 1021, 0, 1021, 1381, 1384, 0, 1021, 1375, 1384, 0, 496, 1375, 1381, 0, 166,
      253, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0, 253, 256, 304, 0, 1021, 0, 1021, 1381, 1384, 0,
      1021, 1375, 1384, 0, 496, 1375, 1381, 0, 85, 88, 0, 166, 253, 0, 61, 64, 0, 0, 85, 166, 0,
      85, 166, 0, 166, 0, 253, 256, 304, 0, 1021, 0, 1021, 1381, 1384, 0, 1021, 1375, 1384, 0, 832, 1375,
      1381, 0, 166, 253, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0, 253, 256, 304, 0, 1021, 0, 1021,
      1381, 1384, 0, 1021, 1375, 1384, 0, 832, 1375, 1381, 0, 85, 88, 0, 166, 253, 0, 61, 64, 112, 0,
      61, 64, 112, 0, 37, 40, 0, 112, 0, 139, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 421,
      424, 304, 0, 421, 424, 496, 0, 907, 1381, 1384, 0, 166, 421, 0, 88, 166, 0, 85, 166, 0, 85,
      88, 0, 421, 424, 304, 0, 421, 424, 496, 0, 907, 1381, 1384, 0, 85, 88, 0, 166, 421, 0, 88,
      139, 0, 85, 88, 0, 421, 424, 304, 0, 421, 424, 496, 0, 907, 1381, 1384, 0, 112, 115, 0, 0,
      85, 166, 0, 85, 166, 0, 166, 0, 421, 424, 304, 0, 421, 424, 496, 0, 1075, 1381, 1384, 0, 166,
      421, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0, 421, 424, 304, 0, 421, 424, 496, 0, 1075, 1381,
      1384, 0, 85, 88, 0, 166, 421, 0, 31, 37, 0, 61, 64, 112, 0, 31, 40, 0, 64, 0, 139,
      0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 799, 256, 808, 0, 799, 808, 832, 0, 523, 1375, 1384,
      0, 166, 799, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0, 799, 256, 808, 0, 799, 808, 832, 0,
      523, 1375, 1384, 0, 85, 88, 0, 166, 799, 0, 88, 139, 0, 85, 88, 0, 799, 256, 808, 0, 799,
      808, 832, 0, 523, 1375, 1384, 0, 61, 64, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 799, 256,
      808, 0, 799, 808, 1021, 0, 1021, 1375, 1384, 0, 166, 799, 0, 88, 166, 0, 85, 166, 0, 85, 88,
      0, 799, 256, 808, 0, 799, 808, 1021, 0, 1021, 1375, 1384, 0, 85, 88, 0, 166, 799, 0, 31, 37,
      0, 61, 0, 112, 115, 0, 0, 85, 166, 0, 85, 166, 0, 166, 0, 253, 991, 997, 0, 991, 997,
      1021, 0, 496, 1375, 1381, 0, 166, 253, 0, 88, 166, 0, 85, 166, 0, 85, 88, 0, 253, 991, 997,
      0, 991, 997, 1021, 0, 496, 1375, 1381, 0, 85, 88, 0, 166, 253, 0, 61, 64, 0, 0, 85, 166,
      0, 85, 166, 0, 166, 0, 253, 991, 997, 0, 991, 997, 1021, 0, 832, 1375, 1381, 0, 166, 253, 0,
      88, 166, 0, 85, 166, 0, 85, 88, 0, 253, 991, 997, 0, 991, 997, 1021, 0, 832, 1375, 1381, 0,
      85, 88, 0, 166, 253, 0, 31, 37, 0, 61, 64, 112, 0, 31, 37, 0, 61, 64, 112, 0]),
  ([7, 6, 4, 7, 5, 5, 4], [37, 0, 61, 0, 112, 115, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 253, 0, 139, 253,
      0, 139, 0, 85, 166, 0, 85, 139, 0, 85, 0, 166, 253, 0, 85, 166, 0, 85, 0, 139, 253,
      0, 85, 139, 0, 85, 139, 0, 61, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 253, 0,
      139, 253, 0, 139, 0, 85, 166, 0, 85, 139, 0, 85, 0, 166, 253, 0, 85, 166, 0, 85, 0,
      139, 253, 0, 85, 139, 0, 85, 139, 0, 61, 64, 0, 139, 0, 85, 166, 0, 85, 139, 0, 31,
      37, 0, 61, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 799, 0, 139, 799, 0, 139, 0,
      85, 166, 0, 85, 139, 0, 85, 0, 166, 799, 0, 85, 166, 0, 85, 0, 139, 799, 0, 85, 139,
      0, 85, 139, 0, 61, 64, 0, 139, 0, 85, 166, 0, 85, 139, 0]),
  ([7, 6, 4, 7, 6, 4, 4], [37, 0, 61, 112, 0, 61, 64, 0, 0, 85, 139, 0, 998, 139, 142, 0, 253, 304, 0, 166, 832,
      0, 166, 253, 0, 88, 139, 0, 85, 88, 0, 166, 253, 0, 85, 0, 253, 304, 0, 166, 832, 0,
      166, 253, 0, 85, 88, 0, 166, 253, 0, 85, 142, 0, 85, 139, 0, 31, 37, 0, 61, 64, 0,
      0, 85, 139, 0, 998, 139, 142, 0, 799, 808, 0, 166, 799, 0, 166, 253, 0, 88, 139, 0, 85,
      88, 0, 166, 253, 0, 85, 0, 799, 808, 0, 166, 799, 0, 166, 253, 0, 85, 88, 0, 166, 253,
      0, 85, 142, 0, 85, 139, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders32_valid : (orders32.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders33 : List (List ℕ × List ℕ) := [
  ([7, 6, 5, 5, 6, 5, 4], [0, 0, 64, 0, 88, 112, 0, 85, 88, 112, 0, 58, 61, 0, 85, 88, 112, 0, 0, 88, 112,
      0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 112, 139, 0, 112, 115, 0, 166, 0, 257,
      166, 256, 0, 88, 139, 0, 88, 91, 0, 166, 0, 257, 166, 256, 0, 0, 85, 88, 112, 0, 85,
      88, 112, 0, 112, 115, 0, 166, 0, 257, 166, 256, 0, 88, 91, 0, 166, 0, 257, 166, 256, 0,
      85, 91, 115, 0, 85, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 88, 112,
      0, 85, 88, 112, 0, 64, 0, 112, 139, 0, 112, 115, 0, 166, 0, 257, 166, 256, 0, 61, 64,
      0, 112, 115, 0, 166, 0, 257, 166, 256, 0, 64, 0, 88, 139, 0, 88, 91, 0, 166, 0, 257,
      166, 256, 0, 58, 64, 0, 88, 91, 0, 166, 0, 257, 166, 256, 0, 0, 58, 61, 0, 85, 88,
      112, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115, 0, 166, 0, 257, 166, 256, 0, 88,
      91, 0, 166, 0, 257, 166, 256, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 88, 112, 0, 61,
      64, 0, 112, 115, 0, 166, 0, 257, 166, 256, 0, 58, 64, 0, 88, 91, 0, 166, 0, 257, 166,
      256, 0, 58, 61, 0, 85, 91, 115, 0, 58, 61, 0, 85, 88, 112, 0, 58, 61, 0, 85, 88,
      112, 0, 64, 0, 88, 112, 0, 85, 88, 112, 0, 58, 61, 0, 85, 88, 112, 0, 64, 0, 88,
      112, 0, 85, 88, 112, 0, 58, 61, 0, 85, 88, 112, 0, 40, 0, 0, 88, 112, 0, 85, 88,
      112, 0, 88, 112, 0, 85, 88, 112, 0, 112, 139, 0, 112, 115, 0, 166, 0, 425, 166, 424, 0,
      88, 139, 0, 88, 91, 0, 166, 0, 425, 166, 424, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0,
      112, 115, 0, 166, 0, 425, 166, 424, 0, 88, 91, 0, 166, 0, 425, 166, 424, 0, 85, 91, 115,
      0, 85, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88,
      112, 0, 31, 34, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115, 0, 166, 0, 992, 166,
      991, 0, 88, 91, 0, 166, 0, 992, 166, 991, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 88,
      112, 0, 31, 40, 0, 64, 0, 112, 139, 0, 112, 115, 0, 166, 0, 257, 166, 256, 0, 61, 64,
      0, 112, 115, 0, 166, 0, 257, 166, 256, 0, 31, 40, 0, 64, 0, 88, 139, 0, 88, 91, 0,
      166, 0, 257, 166, 256, 0, 58, 64, 0, 88, 91, 0, 166, 0, 257, 166, 256, 0, 31, 0, 0,
      58, 61, 0, 85, 88, 112, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115, 0, 166, 0,
      992, 166, 991, 0, 88, 91, 0, 166, 0, 992, 166, 991, 0, 85, 91, 115, 0, 85, 88, 112, 0,
      85, 88, 112, 0, 61, 64, 0, 112, 115, 0, 166, 0, 992, 166, 991, 0, 58, 64, 0, 88, 91,
      0, 166, 0, 992, 166, 991, 0, 58, 61, 0, 85, 91, 115, 0, 58, 61, 0, 85, 88, 112, 0,
      58, 61, 0, 85, 88, 112, 0, 31, 34, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115,
      0, 166, 0, 992, 166, 991, 0, 88, 91, 0, 166, 0, 992, 166, 991, 0, 85, 91, 115, 0, 85,
      88, 112, 0, 85, 88, 112, 0, 31, 40, 0, 64, 0, 88, 112, 0, 85, 88, 112, 0, 58, 61,
      0, 85, 88, 112, 0, 31, 40, 0, 64, 0, 88, 112, 0, 85, 88, 112, 0, 58, 61, 0, 85,
      88, 112, 0]),
  ([7, 6, 5, 6, 5, 5, 4], [0, 0, 61, 0, 85, 112, 0, 85, 139, 0, 58, 61, 0, 85, 139, 0, 0, 85, 112, 0, 85,
      139, 0, 85, 112, 0, 85, 139, 0, 112, 115, 0, 139, 0, 166, 0, 254, 166, 253, 0, 139, 142,
      0, 254, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 0, 254, 166, 253, 0, 139, 142, 0, 254,
      88, 91, 139, 0, 85, 91, 0, 166, 0, 254, 166, 253, 0, 85, 88, 0, 139, 142, 0, 254, 85,
      139, 0, 85, 115, 0, 85, 91, 0, 166, 0, 254, 166, 253, 0, 85, 112, 0, 85, 88, 0, 139,
      142, 0, 254, 85, 112, 0, 85, 139, 0, 61, 0, 112, 115, 0, 139, 0, 166, 0, 254, 166, 253,
      0, 139, 142, 0, 254, 61, 64, 0, 139, 0, 166, 0, 254, 166, 253, 0, 139, 142, 0, 254, 0,
      58, 61, 0, 85, 139, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 0, 254, 166, 253, 0,
      139, 142, 0, 254, 88, 91, 139, 0, 85, 91, 0, 166, 0, 254, 166, 253, 0, 85, 88, 0, 139,
      142, 0, 254, 85, 139, 0, 61, 64, 0, 139, 0, 166, 0, 254, 166, 253, 0, 139, 142, 0, 254,
      58, 64, 0, 88, 91, 139, 0, 58, 61, 0, 85, 91, 0, 166, 0, 254, 166, 253, 0, 58, 61,
      0, 85, 88, 0, 139, 142, 0, 254, 58, 61, 0, 85, 139, 0, 61, 0, 85, 115, 0, 85, 91,
      0, 166, 0, 254, 166, 253, 0, 58, 61, 0, 85, 91, 0, 166, 0, 254, 166, 253, 0, 61, 0,
      85, 112, 0, 85, 88, 0, 139, 142, 0, 254, 58, 61, 0, 85, 88, 0, 139, 142, 0, 254, 61,
      0, 85, 112, 0, 85, 139, 0, 58, 61, 0, 85, 139, 0, 37, 0, 0, 85, 112, 0, 85, 139,
      0, 85, 112, 0, 85, 139, 0, 112, 115, 0, 139, 0, 166, 0, 422, 166, 421, 0, 139, 142, 0,
      422, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 0, 422, 166, 421, 0, 139, 142, 0, 422, 88,
      91, 139, 0, 85, 91, 0, 166, 0, 422, 166, 421, 0, 85, 88, 0, 139, 142, 0, 422, 85, 139,
      0, 85, 115, 0, 85, 91, 0, 166, 0, 422, 166, 421, 0, 85, 112, 0, 85, 88, 0, 139, 142,
      0, 422, 85, 112, 0, 85, 139, 0, 31, 34, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166,
      0, 800, 166, 799, 0, 139, 142, 0, 800, 88, 91, 139, 0, 85, 91, 0, 166, 0, 800, 166, 799,
      0, 85, 88, 0, 139, 142, 0, 800, 85, 139, 0, 31, 37, 0, 61, 0, 112, 115, 0, 139, 0,
      166, 0, 254, 166, 253, 0, 139, 142, 0, 254, 61, 64, 0, 139, 0, 166, 0, 254, 166, 253, 0,
      139, 142, 0, 254, 31, 0, 0, 58, 61, 0, 85, 139, 0, 0, 85, 139, 0, 85, 139, 0, 139,
      0, 166, 0, 800, 166, 799, 0, 139, 142, 0, 800, 88, 91, 139, 0, 85, 91, 0, 166, 0, 800,
      166, 799, 0, 85, 88, 0, 139, 142, 0, 800, 85, 139, 0, 61, 64, 0, 139, 0, 166, 0, 800,
      166, 799, 0, 139, 142, 0, 800, 58, 64, 0, 88, 91, 139, 0, 58, 61, 0, 85, 91, 0, 166,
      0, 800, 166, 799, 0, 58, 61, 0, 85, 88, 0, 139, 142, 0, 800, 58, 61, 0, 85, 139, 0,
      31, 34, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 166, 0, 800, 166, 799, 0, 139, 142, 0,
      800, 88, 91, 139, 0, 85, 91, 0, 166, 0, 800, 166, 799, 0, 85, 88, 0, 139, 142, 0, 800,
      85, 139, 0, 31, 37, 0, 61, 0, 85, 115, 0, 85, 91, 0, 166, 0, 254, 166, 253, 0, 58,
      61, 0, 85, 91, 0, 166, 0, 254, 166, 253, 0, 31, 37, 0, 61, 0, 85, 112, 0, 85, 88,
      0, 139, 142, 0, 254, 58, 61, 0, 85, 88, 0, 139, 142, 0, 254, 31, 37, 0, 61, 0, 85,
      112, 0, 85, 139, 0, 58, 61, 0, 85, 139, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders33_valid : (orders33.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders34 : List (List ℕ × List ℕ) := [
  ([7, 6, 5, 6, 6, 4, 4], [0, 0, 61, 64, 112, 0, 112, 0, 88, 0, 139, 142, 0, 0, 166, 0, 496, 0, 856, 1381, 1384,
      0, 472, 1375, 1384, 0, 469, 1375, 1381, 0, 166, 496, 0, 305, 166, 253, 0, 257, 254, 253, 256, 304,
      0, 496, 0, 856, 1381, 1384, 0, 472, 1375, 1384, 0, 469, 1375, 1381, 0, 253, 256, 304, 0, 166, 496,
      0, 85, 88, 0, 0, 166, 0, 496, 0, 1045, 1381, 1384, 0, 472, 1375, 1384, 0, 469, 1375, 1381, 0,
      166, 496, 0, 305, 166, 253, 0, 257, 254, 253, 256, 304, 0, 496, 0, 1045, 1381, 1384, 0, 472, 1375,
      1384, 0, 469, 1375, 1381, 0, 253, 256, 304, 0, 166, 496, 0, 85, 112, 0, 85, 88, 0, 0, 166,
      0, 496, 0, 1045, 1381, 1384, 0, 472, 1375, 1384, 0, 469, 1375, 1381, 0, 166, 496, 0, 305, 166, 253,
      0, 257, 254, 253, 256, 304, 0, 496, 0, 1045, 1381, 1384, 0, 472, 1375, 1384, 0, 469, 1375, 1381, 0,
      253, 256, 304, 0, 166, 496, 0, 61, 64, 112, 0, 64, 0, 88, 0, 139, 142, 0, 0, 166, 0,
      832, 0, 832, 1381, 1384, 0, 472, 1375, 1384, 0, 826, 1375, 1381, 0, 166, 832, 0, 305, 166, 253, 0,
      257, 254, 253, 256, 304, 0, 832, 0, 832, 1381, 1384, 0, 472, 1375, 1384, 0, 826, 1375, 1381, 0, 253,
      256, 304, 0, 166, 832, 0, 85, 88, 0, 0, 166, 0, 832, 0, 832, 1381, 1384, 0, 472, 1375, 1384,
      0, 826, 1375, 1381, 0, 166, 832, 0, 305, 166, 253, 0, 257, 254, 253, 256, 304, 0, 832, 0, 832,
      1381, 1384, 0, 472, 1375, 1384, 0, 826, 1375, 1381, 0, 253, 256, 304, 0, 166, 832, 0, 58, 61, 0,
      85, 88, 0, 0, 166, 0, 1021, 0, 1021, 1381, 1384, 0, 1018, 1375, 1384, 0, 826, 1375, 1381, 0, 166,
      1021, 0, 305, 166, 253, 0, 257, 254, 253, 256, 304, 0, 1021, 0, 1021, 1381, 1384, 0, 1018, 1375, 1384,
      0, 826, 1375, 1381, 0, 253, 256, 304, 0, 166, 1021, 0, 61, 0, 85, 112, 0, 85, 88, 0, 0,
      166, 0, 1021, 0, 1021, 1381, 1384, 0, 1018, 1375, 1384, 0, 469, 1375, 1381, 0, 166, 1021, 0, 305, 166,
      253, 0, 257, 254, 253, 256, 304, 0, 1021, 0, 1021, 1381, 1384, 0, 1018, 1375, 1384, 0, 469, 1375, 1381,
      0, 253, 256, 304, 0, 166, 1021, 0, 58, 61, 0, 85, 88, 0, 0, 166, 0, 1021, 0, 1021, 1381,
      1384, 0, 1018, 1375, 1384, 0, 826, 1375, 1381, 0, 166, 1021, 0, 305, 166, 253, 0, 257, 254, 253, 256,
      304, 0, 1021, 0, 1021, 1381, 1384, 0, 1018, 1375, 1384, 0, 826, 1375, 1381, 0, 253, 256, 304, 0, 166,
      1021, 0, 61, 64, 112, 0, 61, 64, 112, 0, 37, 40, 0, 112, 0, 88, 0, 139, 142, 0, 0,
      166, 0, 421, 424, 496, 0, 856, 1381, 1384, 0, 166, 421, 0, 305, 166, 421, 0, 425, 422, 421, 424,
      304, 0, 421, 424, 496, 0, 856, 1381, 1384, 0, 421, 424, 304, 0, 166, 421, 0, 85, 88, 0, 0,
      166, 0, 421, 424, 496, 0, 1045, 1381, 1384, 0, 166, 421, 0, 305, 166, 421, 0, 425, 422, 421, 424,
      304, 0, 421, 424, 496, 0, 1045, 1381, 1384, 0, 421, 424, 304, 0, 166, 421, 0, 85, 112, 0, 85,
      88, 0, 0, 166, 0, 421, 424, 496, 0, 1045, 1381, 1384, 0, 166, 421, 0, 305, 166, 421, 0, 425,
      422, 421, 424, 304, 0, 421, 424, 496, 0, 1045, 1381, 1384, 0, 421, 424, 304, 0, 166, 421, 0, 31,
      37, 0, 61, 64, 112, 0, 31, 40, 0, 64, 0, 88, 0, 139, 142, 0, 0, 166, 0, 799, 808,
      832, 0, 472, 1375, 1384, 0, 166, 799, 0, 809, 166, 799, 0, 257, 800, 799, 256, 808, 0, 799, 808,
      832, 0, 472, 1375, 1384, 0, 799, 256, 808, 0, 166, 799, 0, 85, 88, 0, 0, 166, 0, 799, 808,
      832, 0, 472, 1375, 1384, 0, 166, 799, 0, 809, 166, 799, 0, 257, 800, 799, 256, 808, 0, 799, 808,
      832, 0, 472, 1375, 1384, 0, 799, 256, 808, 0, 166, 799, 0, 58, 61, 0, 85, 88, 0, 0, 166,
      0, 799, 808, 1021, 0, 1018, 1375, 1384, 0, 166, 799, 0, 809, 166, 799, 0, 257, 800, 799, 256, 808,
      0, 799, 808, 1021, 0, 1018, 1375, 1384, 0, 799, 256, 808, 0, 166, 799, 0, 31, 37, 0, 61, 0,
      85, 112, 0, 85, 88, 0, 0, 166, 0, 991, 997, 1021, 0, 469, 1375, 1381, 0, 166, 991, 0, 998,
      166, 253, 0, 992, 254, 253, 991, 997, 0, 991, 997, 1021, 0, 469, 1375, 1381, 0, 253, 991, 997, 0,
      166, 991, 0, 58, 61, 0, 85, 88, 0, 0, 166, 0, 991, 997, 1021, 0, 826, 1375, 1381, 0, 166,
      991, 0, 998, 166, 253, 0, 992, 254, 253, 991, 997, 0, 991, 997, 1021, 0, 826, 1375, 1381, 0, 253,
      991, 997, 0, 166, 991, 0, 31, 37, 0, 61, 64, 112, 0, 31, 37, 0, 61, 64, 112, 0]),
  ([7, 6, 5, 7, 4, 5, 4], [37, 0, 61, 0, 85, 115, 0, 85, 0, 0, 139, 166, 0, 139, 142, 0, 469, 1381, 0, 469, 1375,
      1381, 0, 1190, 139, 253, 0, 139, 166, 0, 254, 166, 253, 0, 254, 139, 253, 0, 85, 91, 0, 139,
      166, 0, 254, 61, 0, 85, 0, 0, 139, 166, 0, 139, 142, 0, 826, 1381, 0, 469, 1375, 1381, 0,
      1190, 139, 253, 0, 139, 166, 0, 254, 166, 253, 0, 254, 139, 253, 0, 85, 91, 0, 139, 166, 0,
      254, 58, 61, 0, 85, 91, 0, 139, 166, 0, 254, 31, 37, 0, 61, 0, 85, 0, 0, 139, 166,
      0, 800, 1190, 139, 799, 0, 139, 166, 0, 254, 166, 799, 0, 800, 139, 799, 0, 85, 91, 0, 139,
      166, 0, 254, 58, 61, 0, 85, 91, 0, 139, 166, 0, 254]),
  ([7, 6, 5, 7, 5, 4, 4], [37, 0, 61, 0, 85, 112, 0, 85, 0, 0, 139, 142, 0, 166, 0, 469, 1381, 0, 469, 1375, 1381,
      0, 166, 469, 0, 998, 139, 253, 0, 139, 142, 0, 254, 254, 142, 253, 0, 139, 253, 0, 85, 88,
      0, 139, 142, 0, 254, 61, 0, 85, 0, 0, 139, 142, 0, 166, 0, 826, 1381, 0, 469, 1375, 1381,
      0, 166, 826, 0, 998, 139, 253, 0, 139, 142, 0, 254, 254, 142, 253, 0, 139, 253, 0, 85, 88,
      0, 139, 142, 0, 254, 58, 61, 0, 85, 88, 0, 139, 142, 0, 254, 31, 37, 0, 61, 0, 85,
      0, 0, 139, 142, 0, 800, 998, 139, 799, 0, 139, 142, 0, 254, 800, 142, 799, 0, 139, 799, 0,
      85, 88, 0, 139, 142, 0, 254, 58, 61, 0, 85, 88, 0, 139, 142, 0, 254])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders34_valid : (orders34.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders35 : List (List ℕ × List ℕ) := [
  ([7, 6, 6, 4, 6, 5, 4], [0, 0, 58, 64, 88, 0, 88, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166,
      0, 250, 256, 280, 0, 472, 0, 715, 1378, 1384, 0, 472, 1375, 1384, 0, 472, 1375, 1378, 0, 166, 250,
      0, 115, 166, 0, 251, 112, 0, 250, 256, 280, 0, 472, 0, 715, 1378, 1384, 0, 472, 1375, 1384, 0,
      472, 1375, 1378, 0, 251, 112, 115, 0, 166, 250, 0, 112, 139, 0, 112, 0, 250, 256, 280, 0, 472,
      0, 715, 1378, 1384, 0, 472, 1375, 1384, 0, 472, 1375, 1378, 0, 251, 88, 91, 0, 0, 112, 166, 0,
      112, 166, 0, 112, 166, 0, 166, 0, 250, 256, 280, 0, 472, 0, 1051, 1378, 1384, 0, 472, 1375, 1384,
      0, 472, 1375, 1378, 0, 166, 250, 0, 115, 166, 0, 251, 112, 0, 250, 256, 280, 0, 472, 0, 1051,
      1378, 1384, 0, 472, 1375, 1384, 0, 472, 1375, 1378, 0, 251, 112, 115, 0, 166, 250, 0, 64, 0, 139,
      0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 250, 256, 280, 0, 640, 0, 640, 1378,
      1384, 0, 523, 1375, 1384, 0, 640, 1375, 1378, 0, 166, 250, 0, 115, 166, 0, 251, 112, 0, 250, 256,
      280, 0, 640, 0, 640, 1378, 1384, 0, 523, 1375, 1384, 0, 640, 1375, 1378, 0, 251, 112, 115, 0, 166,
      250, 0, 112, 139, 0, 112, 0, 250, 256, 280, 0, 640, 0, 640, 1378, 1384, 0, 523, 1375, 1384, 0,
      640, 1375, 1378, 0, 251, 58, 64, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 250,
      256, 280, 0, 1018, 0, 1018, 1378, 1384, 0, 1018, 1375, 1384, 0, 640, 1375, 1378, 0, 166, 250, 0, 115,
      166, 0, 251, 112, 0, 250, 256, 280, 0, 1018, 0, 1018, 1378, 1384, 0, 1018, 1375, 1384, 0, 640, 1375,
      1378, 0, 251, 112, 115, 0, 166, 250, 0, 58, 64, 88, 0, 58, 0, 88, 91, 0, 0, 112, 166,
      0, 112, 166, 0, 112, 166, 0, 166, 0, 250, 256, 280, 0, 1018, 0, 1018, 1378, 1384, 0, 1018, 1375,
      1384, 0, 472, 1375, 1378, 0, 166, 250, 0, 115, 166, 0, 251, 112, 0, 250, 256, 280, 0, 1018, 0,
      1018, 1378, 1384, 0, 1018, 1375, 1384, 0, 472, 1375, 1378, 0, 251, 112, 115, 0, 166, 250, 0, 58, 64,
      0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 250, 256, 280, 0, 1018, 0, 1018, 1378,
      1384, 0, 1018, 1375, 1384, 0, 640, 1375, 1378, 0, 166, 250, 0, 115, 166, 0, 251, 112, 0, 250, 256,
      280, 0, 1018, 0, 1018, 1378, 1384, 0, 1018, 1375, 1384, 0, 640, 1375, 1378, 0, 251, 112, 115, 0, 166,
      250, 0, 58, 64, 88, 0, 58, 64, 88, 0, 34, 40, 0, 88, 0, 139, 0, 0, 112, 166, 0,
      112, 166, 0, 112, 166, 0, 166, 0, 418, 424, 280, 0, 418, 424, 472, 0, 715, 1378, 1384, 0, 166,
      418, 0, 115, 166, 0, 419, 112, 0, 418, 424, 280, 0, 418, 424, 472, 0, 715, 1378, 1384, 0, 419,
      112, 115, 0, 166, 418, 0, 112, 139, 0, 112, 0, 418, 424, 280, 0, 418, 424, 472, 0, 715, 1378,
      1384, 0, 419, 88, 91, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 418, 424, 280,
      0, 418, 424, 472, 0, 1051, 1378, 1384, 0, 166, 418, 0, 115, 166, 0, 419, 112, 0, 418, 424, 280,
      0, 418, 424, 472, 0, 1051, 1378, 1384, 0, 419, 112, 115, 0, 166, 418, 0, 31, 40, 0, 64, 0,
      139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 607, 256, 616, 0, 607, 616, 640,
      0, 523, 1375, 1384, 0, 166, 607, 0, 115, 166, 0, 608, 112, 0, 607, 256, 616, 0, 607, 616, 640,
      0, 523, 1375, 1384, 0, 608, 112, 115, 0, 166, 607, 0, 112, 139, 0, 112, 0, 607, 256, 616, 0,
      607, 616, 640, 0, 523, 1375, 1384, 0, 608, 58, 64, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166,
      0, 166, 0, 607, 256, 616, 0, 607, 616, 1018, 0, 1018, 1375, 1384, 0, 166, 607, 0, 115, 166, 0,
      608, 112, 0, 607, 256, 616, 0, 607, 616, 1018, 0, 1018, 1375, 1384, 0, 608, 112, 115, 0, 166, 607,
      0, 31, 34, 0, 58, 64, 88, 0, 31, 34, 0, 58, 0, 88, 91, 0, 0, 112, 166, 0, 112,
      166, 0, 112, 166, 0, 166, 0, 250, 991, 994, 0, 991, 994, 1018, 0, 472, 1375, 1378, 0, 166, 250,
      0, 115, 166, 0, 251, 112, 0, 250, 991, 994, 0, 991, 994, 1018, 0, 472, 1375, 1378, 0, 251, 112,
      115, 0, 166, 250, 0, 58, 64, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 0, 250,
      991, 994, 0, 991, 994, 1018, 0, 640, 1375, 1378, 0, 166, 250, 0, 115, 166, 0, 251, 112, 0, 250,
      991, 994, 0, 991, 994, 1018, 0, 640, 1375, 1378, 0, 251, 112, 115, 0, 166, 250, 0, 31, 34, 0,
      58, 64, 88, 0, 31, 34, 0, 58, 64, 88, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders35_valid : (orders35.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders36 : List (List ℕ × List ℕ) := [
  ([7, 6, 6, 5, 5, 5, 4], [0, 0, 58, 0, 85, 88, 0, 112, 115, 139, 0, 58, 61, 0, 112, 115, 139, 0, 0, 85, 88,
      0, 112, 115, 139, 0, 85, 88, 0, 112, 115, 139, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0,
      112, 115, 139, 0, 139, 0, 166, 0, 251, 166, 250, 0, 139, 142, 0, 251, 115, 0, 166, 0, 251,
      166, 250, 0, 112, 115, 0, 251, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 112, 115, 139, 0,
      88, 91, 0, 139, 0, 166, 0, 251, 166, 250, 0, 139, 142, 0, 251, 85, 91, 0, 115, 0, 166,
      0, 251, 166, 250, 0, 112, 115, 0, 251, 85, 88, 0, 112, 0, 139, 142, 0, 251, 112, 115, 0,
      251, 85, 88, 0, 112, 115, 139, 0, 0, 58, 61, 0, 112, 115, 139, 0, 0, 112, 115, 139, 0,
      112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 251, 166, 250, 0, 139, 142, 0, 251, 115,
      0, 166, 0, 251, 166, 250, 0, 112, 115, 0, 251, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251,
      112, 115, 139, 0, 61, 64, 0, 112, 115, 139, 0, 58, 64, 0, 139, 0, 166, 0, 251, 166, 250,
      0, 139, 142, 0, 251, 58, 61, 0, 115, 0, 166, 0, 251, 166, 250, 0, 112, 115, 0, 251, 58,
      61, 0, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 58, 61, 0, 112, 115, 139, 0, 58, 0,
      88, 91, 0, 139, 0, 166, 0, 251, 166, 250, 0, 139, 142, 0, 251, 58, 64, 0, 139, 0, 166,
      0, 251, 166, 250, 0, 139, 142, 0, 251, 58, 0, 85, 91, 0, 115, 0, 166, 0, 251, 166, 250,
      0, 112, 115, 0, 251, 58, 61, 0, 115, 0, 166, 0, 251, 166, 250, 0, 112, 115, 0, 251, 58,
      0, 85, 88, 0, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 58, 61, 0, 112, 0, 139, 142,
      0, 251, 112, 115, 0, 251, 58, 0, 85, 88, 0, 112, 115, 139, 0, 58, 61, 0, 112, 115, 139,
      0, 34, 0, 0, 85, 88, 0, 112, 115, 139, 0, 85, 88, 0, 112, 115, 139, 0, 0, 112, 115,
      139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 419, 166, 418, 0, 139, 142, 0,
      419, 115, 0, 166, 0, 419, 166, 418, 0, 112, 115, 0, 419, 112, 0, 139, 142, 0, 419, 112, 115,
      0, 419, 112, 115, 139, 0, 88, 91, 0, 139, 0, 166, 0, 419, 166, 418, 0, 139, 142, 0, 419,
      85, 91, 0, 115, 0, 166, 0, 419, 166, 418, 0, 112, 115, 0, 419, 85, 88, 0, 112, 0, 139,
      142, 0, 419, 112, 115, 0, 419, 85, 88, 0, 112, 115, 139, 0, 31, 34, 0, 0, 112, 115, 139,
      0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 608, 166, 607, 0, 139, 142, 0, 608,
      115, 0, 166, 0, 608, 166, 607, 0, 112, 115, 0, 608, 112, 0, 139, 142, 0, 608, 112, 115, 0,
      608, 112, 115, 139, 0, 31, 0, 0, 58, 61, 0, 112, 115, 139, 0, 0, 112, 115, 139, 0, 112,
      115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 608, 166, 607, 0, 139, 142, 0, 608, 115, 0,
      166, 0, 608, 166, 607, 0, 112, 115, 0, 608, 112, 0, 139, 142, 0, 608, 112, 115, 0, 608, 112,
      115, 139, 0, 61, 64, 0, 112, 115, 139, 0, 58, 64, 0, 139, 0, 166, 0, 608, 166, 607, 0,
      139, 142, 0, 608, 58, 61, 0, 115, 0, 166, 0, 608, 166, 607, 0, 112, 115, 0, 608, 58, 61,
      0, 112, 0, 139, 142, 0, 608, 112, 115, 0, 608, 58, 61, 0, 112, 115, 139, 0, 31, 34, 0,
      0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 166, 0, 608, 166, 607, 0,
      139, 142, 0, 608, 115, 0, 166, 0, 608, 166, 607, 0, 112, 115, 0, 608, 112, 0, 139, 142, 0,
      608, 112, 115, 0, 608, 112, 115, 139, 0, 31, 34, 0, 58, 0, 88, 91, 0, 139, 0, 166, 0,
      251, 166, 250, 0, 139, 142, 0, 251, 58, 64, 0, 139, 0, 166, 0, 251, 166, 250, 0, 139, 142,
      0, 251, 31, 34, 0, 58, 0, 85, 91, 0, 115, 0, 166, 0, 251, 166, 250, 0, 112, 115, 0,
      251, 58, 61, 0, 115, 0, 166, 0, 251, 166, 250, 0, 112, 115, 0, 251, 31, 34, 0, 58, 0,
      85, 88, 0, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 58, 61, 0, 112, 0, 139, 142, 0,
      251, 112, 115, 0, 251, 31, 34, 0, 58, 0, 85, 88, 0, 112, 115, 139, 0, 58, 61, 0, 112,
      115, 139, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders36_valid : (orders36.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders37 : List (List ℕ × List ℕ) := [
  ([7, 6, 6, 5, 6, 4, 4], [0, 0, 58, 64, 88, 0, 88, 0, 112, 0, 139, 142, 0, 0, 166, 0, 472, 0, 688, 1378, 1384,
      0, 472, 1375, 1384, 0, 469, 1375, 1378, 0, 166, 472, 0, 281, 257, 166, 250, 0, 251, 250, 256, 280,
      0, 472, 0, 688, 1378, 1384, 0, 472, 1375, 1384, 0, 469, 1375, 1378, 0, 250, 256, 280, 0, 166, 472,
      0, 112, 0, 0, 166, 0, 472, 0, 688, 1378, 1384, 0, 472, 1375, 1384, 0, 469, 1375, 1378, 0, 166,
      472, 0, 281, 257, 166, 250, 0, 251, 250, 256, 280, 0, 472, 0, 688, 1378, 1384, 0, 472, 1375, 1384,
      0, 469, 1375, 1378, 0, 250, 256, 280, 0, 166, 472, 0, 112, 115, 0, 251, 85, 88, 0, 112, 0,
      0, 166, 0, 472, 0, 1045, 1378, 1384, 0, 472, 1375, 1384, 0, 469, 1375, 1378, 0, 166, 472, 0, 281,
      257, 166, 250, 0, 251, 250, 256, 280, 0, 472, 0, 1045, 1378, 1384, 0, 472, 1375, 1384, 0, 469, 1375,
      1378, 0, 250, 256, 280, 0, 166, 472, 0, 112, 115, 0, 251, 64, 0, 112, 0, 139, 142, 0, 0,
      166, 0, 640, 0, 640, 1378, 1384, 0, 496, 1375, 1384, 0, 637, 1375, 1378, 0, 166, 640, 0, 281, 257,
      166, 250, 0, 251, 250, 256, 280, 0, 640, 0, 640, 1378, 1384, 0, 496, 1375, 1384, 0, 637, 1375, 1378,
      0, 250, 256, 280, 0, 166, 640, 0, 112, 0, 0, 166, 0, 640, 0, 640, 1378, 1384, 0, 496, 1375,
      1384, 0, 637, 1375, 1378, 0, 166, 640, 0, 281, 257, 166, 250, 0, 251, 250, 256, 280, 0, 640, 0,
      640, 1378, 1384, 0, 496, 1375, 1384, 0, 637, 1375, 1378, 0, 250, 256, 280, 0, 166, 640, 0, 112, 115,
      0, 251, 58, 61, 0, 112, 0, 0, 166, 0, 1018, 0, 1018, 1378, 1384, 0, 1018, 1375, 1384, 0, 637,
      1375, 1378, 0, 166, 1018, 0, 281, 257, 166, 250, 0, 251, 250, 256, 280, 0, 1018, 0, 1018, 1378, 1384,
      0, 1018, 1375, 1384, 0, 637, 1375, 1378, 0, 250, 256, 280, 0, 166, 1018, 0, 112, 115, 0, 251, 58,
      64, 88, 0, 58, 0, 85, 88, 0, 112, 0, 0, 166, 0, 1018, 0, 1018, 1378, 1384, 0, 1018, 1375,
      1384, 0, 469, 1375, 1378, 0, 166, 1018, 0, 281, 257, 166, 250, 0, 251, 250, 256, 280, 0, 1018, 0,
      1018, 1378, 1384, 0, 1018, 1375, 1384, 0, 469, 1375, 1378, 0, 250, 256, 280, 0, 166, 1018, 0, 112, 115,
      0, 251, 58, 61, 0, 112, 0, 0, 166, 0, 1018, 0, 1018, 1378, 1384, 0, 1018, 1375, 1384, 0, 637,
      1375, 1378, 0, 166, 1018, 0, 281, 257, 166, 250, 0, 251, 250, 256, 280, 0, 1018, 0, 1018, 1378, 1384,
      0, 1018, 1375, 1384, 0, 637, 1375, 1378, 0, 250, 256, 280, 0, 166, 1018, 0, 112, 115, 0, 251, 58,
      64, 88, 0, 58, 64, 88, 0, 34, 40, 0, 88, 0, 112, 0, 139, 142, 0, 0, 166, 0, 418,
      424, 472, 0, 688, 1378, 1384, 0, 166, 418, 0, 281, 425, 166, 418, 0, 419, 418, 424, 280, 0, 418,
      424, 472, 0, 688, 1378, 1384, 0, 418, 424, 280, 0, 166, 418, 0, 112, 0, 0, 166, 0, 418, 424,
      472, 0, 688, 1378, 1384, 0, 166, 418, 0, 281, 425, 166, 418, 0, 419, 418, 424, 280, 0, 418, 424,
      472, 0, 688, 1378, 1384, 0, 418, 424, 280, 0, 166, 418, 0, 112, 115, 0, 419, 85, 88, 0, 112,
      0, 0, 166, 0, 418, 424, 472, 0, 1045, 1378, 1384, 0, 166, 418, 0, 281, 425, 166, 418, 0, 419,
      418, 424, 280, 0, 418, 424, 472, 0, 1045, 1378, 1384, 0, 418, 424, 280, 0, 166, 418, 0, 112, 115,
      0, 419, 31, 40, 0, 64, 0, 112, 0, 139, 142, 0, 0, 166, 0, 607, 616, 640, 0, 496, 1375,
      1384, 0, 166, 607, 0, 617, 257, 166, 607, 0, 608, 607, 256, 616, 0, 607, 616, 640, 0, 496, 1375,
      1384, 0, 607, 256, 616, 0, 166, 607, 0, 112, 0, 0, 166, 0, 607, 616, 640, 0, 496, 1375, 1384,
      0, 166, 607, 0, 617, 257, 166, 607, 0, 608, 607, 256, 616, 0, 607, 616, 640, 0, 496, 1375, 1384,
      0, 607, 256, 616, 0, 166, 607, 0, 112, 115, 0, 608, 58, 61, 0, 112, 0, 0, 166, 0, 607,
      616, 1018, 0, 1018, 1375, 1384, 0, 166, 607, 0, 617, 257, 166, 607, 0, 608, 607, 256, 616, 0, 607,
      616, 1018, 0, 1018, 1375, 1384, 0, 607, 256, 616, 0, 166, 607, 0, 112, 115, 0, 608, 31, 34, 0,
      58, 64, 88, 0, 31, 34, 0, 58, 0, 85, 88, 0, 112, 0, 0, 166, 0, 991, 994, 1018, 0,
      469, 1375, 1378, 0, 166, 991, 0, 995, 992, 166, 250, 0, 251, 250, 991, 994, 0, 991, 994, 1018, 0,
      469, 1375, 1378, 0, 250, 991, 994, 0, 166, 991, 0, 112, 115, 0, 251, 58, 61, 0, 112, 0, 0,
      166, 0, 991, 994, 1018, 0, 637, 1375, 1378, 0, 166, 991, 0, 995, 992, 166, 250, 0, 251, 250, 991,
      994, 0, 991, 994, 1018, 0, 637, 1375, 1378, 0, 250, 991, 994, 0, 166, 991, 0, 112, 115, 0, 251,
      31, 34, 0, 58, 64, 88, 0, 31, 34, 0, 58, 64, 88, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders37_valid : (orders37.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders38 : List (List ℕ × List ℕ) := [
  ([7, 6, 6, 6, 4, 5, 4], [0, 0, 58, 61, 85, 0, 85, 0, 115, 0, 0, 139, 166, 0, 139, 142, 0, 469, 0, 691, 1378,
      1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 139, 166, 0, 278, 139, 166, 0, 254, 139, 166, 0,
      251, 166, 0, 250, 253, 277, 0, 469, 0, 691, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0,
      166, 250, 0, 0, 139, 142, 0, 469, 0, 691, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0,
      278, 254, 251, 250, 253, 277, 0, 469, 0, 691, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0,
      142, 250, 0, 139, 250, 0, 139, 0, 166, 250, 0, 139, 250, 0, 112, 115, 0, 0, 139, 142, 0,
      469, 0, 691, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 278, 254, 251, 250, 253, 277, 0,
      469, 0, 691, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 142, 250, 0, 139, 250, 0, 85,
      91, 0, 0, 139, 166, 0, 139, 142, 0, 469, 0, 859, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375,
      1378, 0, 139, 166, 0, 278, 139, 166, 0, 254, 139, 166, 0, 251, 166, 0, 250, 253, 277, 0, 469,
      0, 859, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 166, 250, 0, 0, 139, 142, 0, 469,
      0, 859, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 278, 254, 251, 250, 253, 277, 0, 469,
      0, 859, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 142, 250, 0, 139, 250, 0, 139, 0,
      166, 250, 0, 139, 250, 0, 61, 0, 115, 0, 0, 139, 166, 0, 139, 142, 0, 637, 0, 637, 1378,
      1381, 0, 499, 1375, 1381, 0, 637, 1375, 1378, 0, 139, 166, 0, 278, 139, 166, 0, 254, 139, 166, 0,
      251, 166, 0, 250, 253, 277, 0, 637, 0, 637, 1378, 1381, 0, 499, 1375, 1381, 0, 637, 1375, 1378, 0,
      166, 250, 0, 0, 139, 142, 0, 637, 0, 637, 1378, 1381, 0, 499, 1375, 1381, 0, 637, 1375, 1378, 0,
      278, 254, 251, 250, 253, 277, 0, 637, 0, 637, 1378, 1381, 0, 499, 1375, 1381, 0, 637, 1375, 1378, 0,
      142, 250, 0, 139, 250, 0, 139, 0, 166, 250, 0, 139, 250, 0, 112, 115, 0, 0, 139, 142, 0,
      637, 0, 637, 1378, 1381, 0, 499, 1375, 1381, 0, 637, 1375, 1378, 0, 278, 254, 251, 250, 253, 277, 0,
      637, 0, 637, 1378, 1381, 0, 499, 1375, 1381, 0, 637, 1375, 1378, 0, 142, 250, 0, 139, 250, 0, 58,
      61, 0, 0, 139, 166, 0, 139, 142, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 637, 1375,
      1378, 0, 139, 166, 0, 278, 139, 166, 0, 254, 139, 166, 0, 251, 166, 0, 250, 253, 277, 0, 826,
      0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 637, 1375, 1378, 0, 166, 250, 0, 0, 139, 142, 0, 826,
      0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 637, 1375, 1378, 0, 278, 254, 251, 250, 253, 277, 0, 826,
      0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 637, 1375, 1378, 0, 142, 250, 0, 139, 250, 0, 139, 0,
      166, 250, 0, 139, 250, 0, 58, 0, 85, 91, 0, 0, 139, 166, 0, 139, 142, 0, 826, 0, 826,
      1378, 1381, 0, 826, 1375, 1381, 0, 469, 1375, 1378, 0, 139, 166, 0, 278, 139, 166, 0, 254, 139, 166,
      0, 251, 166, 0, 250, 253, 277, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 469, 1375, 1378,
      0, 166, 250, 0, 0, 139, 142, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 469, 1375, 1378,
      0, 278, 254, 251, 250, 253, 277, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 469, 1375, 1378,
      0, 142, 250, 0, 139, 250, 0, 139, 0, 166, 250, 0, 139, 250, 0, 58, 61, 0, 0, 139, 166,
      0, 139, 142, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 637, 1375, 1378, 0, 139, 166, 0,
      278, 139, 166, 0, 254, 139, 166, 0, 251, 166, 0, 250, 253, 277, 0, 826, 0, 826, 1378, 1381, 0,
      826, 1375, 1381, 0, 637, 1375, 1378, 0, 166, 250, 0, 0, 139, 142, 0, 826, 0, 826, 1378, 1381, 0,
      826, 1375, 1381, 0, 637, 1375, 1378, 0, 278, 254, 251, 250, 253, 277, 0, 826, 0, 826, 1378, 1381, 0,
      826, 1375, 1381, 0, 637, 1375, 1378, 0, 142, 250, 0, 139, 250, 0, 139, 0, 166, 250, 0, 139, 250,
      0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 34, 37, 0, 85, 0, 115, 0, 0,
      139, 166, 0, 139, 142, 0, 418, 421, 469, 0, 691, 1378, 1381, 0, 139, 166, 0, 278, 139, 166, 0,
      422, 139, 166, 0, 419, 166, 0, 418, 421, 277, 0, 418, 421, 469, 0, 691, 1378, 1381, 0, 166, 418,
      0, 0, 139, 142, 0, 418, 421, 469, 0, 691, 1378, 1381, 0, 278, 422, 419, 418, 421, 277, 0, 418,
      421, 469, 0, 691, 1378, 1381, 0, 142, 418, 0, 139, 418, 0, 139, 0, 166, 418, 0, 139, 418, 0,
      112, 115, 0, 0, 139, 142, 0, 418, 421, 469, 0, 691, 1378, 1381, 0, 278, 422, 419, 418, 421, 277,
      0, 418, 421, 469, 0, 691, 1378, 1381, 0, 142, 418, 0, 139, 418, 0, 85, 91, 0, 0, 139, 166,
      0, 139, 142, 0, 418, 421, 469, 0, 859, 1378, 1381, 0, 139, 166, 0, 278, 139, 166, 0, 422, 139,
      166, 0, 419, 166, 0, 418, 421, 277, 0, 418, 421, 469, 0, 859, 1378, 1381, 0, 166, 418, 0, 0,
      139, 142, 0, 418, 421, 469, 0, 859, 1378, 1381, 0, 278, 422, 419, 418, 421, 277, 0, 418, 421, 469,
      0, 859, 1378, 1381, 0, 142, 418, 0, 139, 418, 0, 139, 0, 166, 418, 0, 139, 418, 0, 31, 37,
      0, 61, 0, 115, 0, 0, 139, 166, 0, 139, 142, 0, 607, 613, 637, 0, 499, 1375, 1381, 0, 139,
      166, 0, 614, 139, 166, 0, 254, 139, 166, 0, 608, 166, 0, 607, 253, 613, 0, 607, 613, 637, 0,
      499, 1375, 1381, 0, 166, 607, 0, 0, 139, 142, 0, 607, 613, 637, 0, 499, 1375, 1381, 0, 614, 254,
      608, 607, 253, 613, 0, 607, 613, 637, 0, 499, 1375, 1381, 0, 142, 607, 0, 139, 607, 0, 139, 0,
      166, 607, 0, 139, 607, 0, 112, 115, 0, 0, 139, 142, 0, 607, 613, 637, 0, 499, 1375, 1381, 0,
      614, 254, 608, 607, 253, 613, 0, 607, 613, 637, 0, 499, 1375, 1381, 0, 142, 607, 0, 139, 607, 0,
      58, 61, 0, 0, 139, 166, 0, 139, 142, 0, 607, 613, 826, 0, 826, 1375, 1381, 0, 139, 166, 0,
      614, 139, 166, 0, 254, 139, 166, 0, 608, 166, 0, 607, 253, 613, 0, 607, 613, 826, 0, 826, 1375,
      1381, 0, 166, 607, 0, 0, 139, 142, 0, 607, 613, 826, 0, 826, 1375, 1381, 0, 614, 254, 608, 607,
      253, 613, 0, 607, 613, 826, 0, 826, 1375, 1381, 0, 142, 607, 0, 139, 607, 0, 139, 0, 166, 607,
      0, 139, 607, 0, 31, 34, 0, 58, 0, 85, 91, 0, 0, 139, 166, 0, 139, 142, 0, 799, 802,
      826, 0, 469, 1375, 1378, 0, 139, 166, 0, 803, 139, 166, 0, 800, 139, 166, 0, 251, 166, 0, 250,
      799, 802, 0, 799, 802, 826, 0, 469, 1375, 1378, 0, 166, 250, 0, 0, 139, 142, 0, 799, 802, 826,
      0, 469, 1375, 1378, 0, 803, 800, 251, 250, 799, 802, 0, 799, 802, 826, 0, 469, 1375, 1378, 0, 142,
      250, 0, 139, 250, 0, 139, 0, 166, 250, 0, 139, 250, 0, 58, 61, 0, 0, 139, 166, 0, 139,
      142, 0, 799, 802, 826, 0, 637, 1375, 1378, 0, 139, 166, 0, 803, 139, 166, 0, 800, 139, 166, 0,
      251, 166, 0, 250, 799, 802, 0, 799, 802, 826, 0, 637, 1375, 1378, 0, 166, 250, 0, 0, 139, 142,
      0, 799, 802, 826, 0, 637, 1375, 1378, 0, 803, 800, 251, 250, 799, 802, 0, 799, 802, 826, 0, 637,
      1375, 1378, 0, 142, 250, 0, 139, 250, 0, 139, 0, 166, 250, 0, 139, 250, 0, 31, 34, 0, 58,
      61, 85, 0, 31, 34, 0, 58, 61, 85, 0, 31, 34, 0, 58, 61, 85, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders38_valid : (orders38.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders39 : List (List ℕ × List ℕ) := [
  ([7, 6, 6, 6, 5, 4, 4], [0, 0, 58, 61, 85, 0, 85, 0, 112, 0, 0, 139, 142, 0, 166, 0, 469, 0, 688, 1378, 1381,
      0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 166, 469, 0, 139, 142, 0, 278, 139, 142, 0, 254, 139,
      142, 0, 251, 0, 166, 0, 469, 0, 688, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 166,
      469, 0, 278, 254, 251, 166, 250, 0, 250, 253, 277, 0, 469, 0, 688, 1378, 1381, 0, 469, 1375, 1381,
      0, 469, 1375, 1378, 0, 250, 253, 277, 0, 166, 469, 0, 142, 0, 250, 253, 277, 0, 469, 0, 688,
      1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 139, 250, 0, 139, 0, 250, 253, 277, 0, 166,
      469, 0, 139, 250, 0, 112, 115, 0, 0, 166, 0, 469, 0, 688, 1378, 1381, 0, 469, 1375, 1381, 0,
      469, 1375, 1378, 0, 166, 469, 0, 278, 254, 251, 166, 250, 0, 250, 253, 277, 0, 469, 0, 688, 1378,
      1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 250, 253, 277, 0, 166, 469, 0, 85, 88, 0, 0,
      139, 142, 0, 166, 0, 469, 0, 856, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 166, 469,
      0, 139, 142, 0, 278, 139, 142, 0, 254, 139, 142, 0, 251, 0, 166, 0, 469, 0, 856, 1378, 1381,
      0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 166, 469, 0, 278, 254, 251, 166, 250, 0, 250, 253, 277,
      0, 469, 0, 856, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0, 250, 253, 277, 0, 166, 469,
      0, 142, 0, 250, 253, 277, 0, 469, 0, 856, 1378, 1381, 0, 469, 1375, 1381, 0, 469, 1375, 1378, 0,
      139, 250, 0, 139, 0, 250, 253, 277, 0, 166, 469, 0, 139, 250, 0, 61, 0, 112, 0, 0, 139,
      142, 0, 166, 0, 637, 0, 637, 1378, 1381, 0, 496, 1375, 1381, 0, 637, 1375, 1378, 0, 166, 637, 0,
      139, 142, 0, 278, 139, 142, 0, 254, 139, 142, 0, 251, 0, 166, 0, 637, 0, 637, 1378, 1381, 0,
      496, 1375, 1381, 0, 637, 1375, 1378, 0, 166, 637, 0, 278, 254, 251, 166, 250, 0, 250, 253, 277, 0,
      637, 0, 637, 1378, 1381, 0, 496, 1375, 1381, 0, 637, 1375, 1378, 0, 250, 253, 277, 0, 166, 637, 0,
      142, 0, 250, 253, 277, 0, 637, 0, 637, 1378, 1381, 0, 496, 1375, 1381, 0, 637, 1375, 1378, 0, 139,
      250, 0, 139, 0, 250, 253, 277, 0, 166, 637, 0, 139, 250, 0, 112, 115, 0, 0, 166, 0, 637,
      0, 637, 1378, 1381, 0, 496, 1375, 1381, 0, 637, 1375, 1378, 0, 166, 637, 0, 278, 254, 251, 166, 250,
      0, 250, 253, 277, 0, 637, 0, 637, 1378, 1381, 0, 496, 1375, 1381, 0, 637, 1375, 1378, 0, 250, 253,
      277, 0, 166, 637, 0, 58, 61, 0, 0, 139, 142, 0, 166, 0, 826, 0, 826, 1378, 1381, 0, 826,
      1375, 1381, 0, 637, 1375, 1378, 0, 166, 826, 0, 139, 142, 0, 278, 139, 142, 0, 254, 139, 142, 0,
      251, 0, 166, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 637, 1375, 1378, 0, 166, 826, 0,
      278, 254, 251, 166, 250, 0, 250, 253, 277, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 637,
      1375, 1378, 0, 250, 253, 277, 0, 166, 826, 0, 142, 0, 250, 253, 277, 0, 826, 0, 826, 1378, 1381,
      0, 826, 1375, 1381, 0, 637, 1375, 1378, 0, 139, 250, 0, 139, 0, 250, 253, 277, 0, 166, 826, 0,
      139, 250, 0, 58, 0, 85, 88, 0, 0, 139, 142, 0, 166, 0, 826, 0, 826, 1378, 1381, 0, 826,
      1375, 1381, 0, 469, 1375, 1378, 0, 166, 826, 0, 139, 142, 0, 278, 139, 142, 0, 254, 139, 142, 0,
      251, 0, 166, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 469, 1375, 1378, 0, 166, 826, 0,
      278, 254, 251, 166, 250, 0, 250, 253, 277, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 469,
      1375, 1378, 0, 250, 253, 277, 0, 166, 826, 0, 142, 0, 250, 253, 277, 0, 826, 0, 826, 1378, 1381,
      0, 826, 1375, 1381, 0, 469, 1375, 1378, 0, 139, 250, 0, 139, 0, 250, 253, 277, 0, 166, 826, 0,
      139, 250, 0, 58, 61, 0, 0, 139, 142, 0, 166, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381,
      0, 637, 1375, 1378, 0, 166, 826, 0, 139, 142, 0, 278, 139, 142, 0, 254, 139, 142, 0, 251, 0,
      166, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 637, 1375, 1378, 0, 166, 826, 0, 278, 254,
      251, 166, 250, 0, 250, 253, 277, 0, 826, 0, 826, 1378, 1381, 0, 826, 1375, 1381, 0, 637, 1375, 1378,
      0, 250, 253, 277, 0, 166, 826, 0, 142, 0, 250, 253, 277, 0, 826, 0, 826, 1378, 1381, 0, 826,
      1375, 1381, 0, 637, 1375, 1378, 0, 139, 250, 0, 139, 0, 250, 253, 277, 0, 166, 826, 0, 139, 250,
      0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 34, 37, 0, 85, 0, 112, 0, 0,
      139, 142, 0, 166, 0, 418, 421, 469, 0, 688, 1378, 1381, 0, 166, 418, 0, 139, 142, 0, 278, 139,
      142, 0, 422, 139, 142, 0, 419, 0, 166, 0, 418, 421, 469, 0, 688, 1378, 1381, 0, 166, 418, 0,
      278, 422, 419, 166, 418, 0, 418, 421, 277, 0, 418, 421, 469, 0, 688, 1378, 1381, 0, 418, 421, 277,
      0, 166, 418, 0, 142, 0, 418, 421, 277, 0, 418, 421, 469, 0, 688, 1378, 1381, 0, 139, 418, 0,
      139, 0, 418, 421, 277, 0, 166, 418, 0, 139, 418, 0, 112, 115, 0, 0, 166, 0, 418, 421, 469,
      0, 688, 1378, 1381, 0, 166, 418, 0, 278, 422, 419, 166, 418, 0, 418, 421, 277, 0, 418, 421, 469,
      0, 688, 1378, 1381, 0, 418, 421, 277, 0, 166, 418, 0, 85, 88, 0, 0, 139, 142, 0, 166, 0,
      418, 421, 469, 0, 856, 1378, 1381, 0, 166, 418, 0, 139, 142, 0, 278, 139, 142, 0, 422, 139, 142,
      0, 419, 0, 166, 0, 418, 421, 469, 0, 856, 1378, 1381, 0, 166, 418, 0, 278, 422, 419, 166, 418,
      0, 418, 421, 277, 0, 418, 421, 469, 0, 856, 1378, 1381, 0, 418, 421, 277, 0, 166, 418, 0, 142,
      0, 418, 421, 277, 0, 418, 421, 469, 0, 856, 1378, 1381, 0, 139, 418, 0, 139, 0, 418, 421, 277,
      0, 166, 418, 0, 139, 418, 0, 31, 37, 0, 61, 0, 112, 0, 0, 139, 142, 0, 166, 0, 607,
      613, 637, 0, 496, 1375, 1381, 0, 166, 607, 0, 139, 142, 0, 614, 139, 142, 0, 254, 139, 142, 0,
      608, 0, 166, 0, 607, 613, 637, 0, 496, 1375, 1381, 0, 166, 607, 0, 614, 254, 608, 166, 607, 0,
      607, 253, 613, 0, 607, 613, 637, 0, 496, 1375, 1381, 0, 607, 253, 613, 0, 166, 607, 0, 142, 0,
      607, 253, 613, 0, 607, 613, 637, 0, 496, 1375, 1381, 0, 139, 607, 0, 139, 0, 607, 253, 613, 0,
      166, 607, 0, 139, 607, 0, 112, 115, 0, 0, 166, 0, 607, 613, 637, 0, 496, 1375, 1381, 0, 166,
      607, 0, 614, 254, 608, 166, 607, 0, 607, 253, 613, 0, 607, 613, 637, 0, 496, 1375, 1381, 0, 607,
      253, 613, 0, 166, 607, 0, 58, 61, 0, 0, 139, 142, 0, 166, 0, 607, 613, 826, 0, 826, 1375,
      1381, 0, 166, 607, 0, 139, 142, 0, 614, 139, 142, 0, 254, 139, 142, 0, 608, 0, 166, 0, 607,
      613, 826, 0, 826, 1375, 1381, 0, 166, 607, 0, 614, 254, 608, 166, 607, 0, 607, 253, 613, 0, 607,
      613, 826, 0, 826, 1375, 1381, 0, 607, 253, 613, 0, 166, 607, 0, 142, 0, 607, 253, 613, 0, 607,
      613, 826, 0, 826, 1375, 1381, 0, 139, 607, 0, 139, 0, 607, 253, 613, 0, 166, 607, 0, 139, 607,
      0, 31, 34, 0, 58, 0, 85, 88, 0, 0, 139, 142, 0, 166, 0, 799, 802, 826, 0, 469, 1375,
      1378, 0, 166, 799, 0, 139, 142, 0, 803, 139, 142, 0, 800, 139, 142, 0, 251, 0, 166, 0, 799,
      802, 826, 0, 469, 1375, 1378, 0, 166, 799, 0, 803, 800, 251, 166, 250, 0, 250, 799, 802, 0, 799,
      802, 826, 0, 469, 1375, 1378, 0, 250, 799, 802, 0, 166, 799, 0, 142, 0, 250, 799, 802, 0, 799,
      802, 826, 0, 469, 1375, 1378, 0, 139, 250, 0, 139, 0, 250, 799, 802, 0, 166, 799, 0, 139, 250,
      0, 58, 61, 0, 0, 139, 142, 0, 166, 0, 799, 802, 826, 0, 637, 1375, 1378, 0, 166, 799, 0,
      139, 142, 0, 803, 139, 142, 0, 800, 139, 142, 0, 251, 0, 166, 0, 799, 802, 826, 0, 637, 1375,
      1378, 0, 166, 799, 0, 803, 800, 251, 166, 250, 0, 250, 799, 802, 0, 799, 802, 826, 0, 637, 1375,
      1378, 0, 250, 799, 802, 0, 166, 799, 0, 142, 0, 250, 799, 802, 0, 799, 802, 826, 0, 637, 1375,
      1378, 0, 139, 250, 0, 139, 0, 250, 799, 802, 0, 166, 799, 0, 139, 250, 0, 31, 34, 0, 58,
      61, 85, 0, 31, 34, 0, 58, 61, 85, 0, 31, 34, 0, 58, 61, 85, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders39_valid : (orders39.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders40 : List (List ℕ × List ℕ) := [
  ([7, 6, 6, 7, 4, 4, 4], [37, 0, 61, 85, 0, 58, 61, 85, 0, 31, 34, 0, 58, 61, 85, 0]),
  ([7, 6, 7, 4, 5, 5, 4], [34, 0, 58, 0, 88, 91, 0, 0, 139, 0, 115, 166, 0, 112, 115, 0, 472, 1378, 0, 472, 1375,
      1378, 0, 112, 139, 0, 112, 115, 0, 472, 1378, 0, 472, 1375, 1378, 0, 139, 0, 1187, 995, 139, 0,
      115, 166, 0, 251, 112, 139, 0, 251, 139, 0, 166, 250, 0, 139, 250, 0, 0, 115, 166, 0, 112,
      115, 0, 472, 1378, 0, 472, 1375, 1378, 0, 1187, 115, 166, 0, 251, 166, 250, 0, 115, 250, 0, 251,
      115, 250, 0, 0, 112, 139, 0, 112, 115, 0, 472, 1378, 0, 472, 1375, 1378, 0, 995, 112, 139, 0,
      251, 139, 250, 0, 251, 112, 250, 0, 112, 250, 0, 139, 0, 115, 250, 0, 112, 250, 0, 58, 0,
      0, 139, 0, 115, 166, 0, 112, 115, 0, 640, 1378, 0, 1375, 1378, 1402, 0, 331, 523, 4066, 4258, 0,
      112, 139, 0, 112, 115, 0, 640, 1378, 0, 1375, 1378, 1402, 0, 331, 523, 4066, 4258, 0, 139, 0, 1187,
      995, 139, 0, 115, 166, 0, 251, 112, 139, 0, 251, 139, 0, 166, 250, 0, 139, 250, 0, 0, 115,
      166, 0, 112, 115, 0, 640, 1378, 0, 1375, 1378, 1402, 0, 523, 4066, 4258, 0, 304, 358, 0, 1264, 7930,
      0, 1264, 5983, 0, 1187, 115, 166, 0, 251, 166, 250, 0, 115, 250, 0, 251, 115, 250, 0, 0, 112,
      139, 0, 112, 115, 0, 640, 1378, 0, 1375, 1378, 1402, 0, 331, 523, 4066, 4258, 0, 995, 112, 139, 0,
      251, 139, 250, 0, 251, 112, 250, 0, 112, 250, 0, 139, 0, 115, 250, 0, 112, 250, 0, 58, 64,
      0, 139, 0, 115, 166, 0, 251, 112, 139, 0, 251, 31, 34, 0, 58, 0, 0, 139, 0, 115, 166,
      0, 608, 112, 139, 0, 608, 139, 0, 1187, 995, 139, 0, 115, 166, 0, 251, 112, 139, 0, 251, 139,
      0, 166, 607, 0, 139, 607, 0, 0, 115, 166, 0, 608, 1187, 115, 166, 0, 251, 166, 607, 0, 115,
      607, 0, 608, 115, 607, 0, 0, 112, 139, 0, 608, 995, 112, 139, 0, 251, 139, 607, 0, 608, 112,
      607, 0, 112, 607, 0, 139, 0, 115, 607, 0, 112, 607, 0, 58, 64, 0, 139, 0, 115, 166, 0,
      251, 112, 139, 0, 251]),
  ([7, 6, 7, 4, 6, 4, 4], [34, 0, 58, 88, 0, 58, 64, 0, 0, 112, 139, 0, 112, 0, 166, 640, 0, 112, 166, 0, 995,
      112, 139, 0, 112, 0, 166, 250, 0, 251, 139, 142, 0, 250, 280, 0, 166, 640, 0, 166, 250, 0,
      0, 112, 0, 166, 640, 0, 112, 166, 0, 281, 112, 0, 166, 250, 0, 251, 250, 280, 0, 166, 640,
      0, 166, 250, 0, 251, 112, 250, 0, 112, 250, 0, 112, 142, 0, 112, 250, 0, 112, 139, 0, 112,
      250, 0, 31, 34, 0, 58, 64, 0, 0, 112, 139, 0, 112, 0, 166, 607, 0, 608, 995, 112, 139,
      0, 112, 0, 166, 250, 0, 251, 139, 142, 0, 607, 616, 0, 166, 607, 0, 166, 250, 0, 0, 112,
      0, 166, 607, 0, 608, 617, 112, 0, 166, 250, 0, 251, 607, 616, 0, 166, 607, 0, 166, 250, 0,
      608, 112, 607, 0, 112, 607, 0, 112, 142, 0, 112, 607, 0, 112, 139, 0, 112, 607, 0]),
  ([7, 6, 7, 5, 4, 5, 4], [34, 0, 58, 0, 85, 91, 0, 0, 115, 0, 139, 166, 0, 139, 142, 0, 469, 1378, 0, 469, 1375,
      1378, 0, 112, 115, 0, 139, 142, 0, 469, 1378, 0, 469, 1375, 1378, 0, 115, 0, 1187, 803, 115, 0,
      139, 166, 0, 251, 112, 115, 0, 251, 0, 139, 166, 0, 139, 142, 0, 469, 1378, 0, 469, 1375, 1378,
      0, 1187, 139, 166, 0, 251, 139, 250, 0, 166, 250, 0, 251, 139, 250, 0, 115, 0, 166, 250, 0,
      115, 250, 0, 0, 112, 115, 0, 139, 142, 0, 469, 1378, 0, 469, 1375, 1378, 0, 803, 112, 115, 0,
      251, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 115, 0, 139, 250, 0, 112, 250, 0, 58, 0,
      0, 115, 0, 139, 166, 0, 139, 142, 0, 637, 1378, 0, 1375, 1378, 1402, 0, 307, 499, 3874, 4258, 0,
      112, 115, 0, 139, 142, 0, 637, 1378, 0, 1375, 1378, 1402, 0, 307, 499, 3874, 4258, 0, 115, 0, 1187,
      803, 115, 0, 139, 166, 0, 251, 112, 115, 0, 251, 0, 139, 166, 0, 139, 142, 0, 637, 1378, 0,
      1375, 1378, 1402, 0, 499, 3874, 4258, 0, 331, 6394, 0, 907, 6394, 0, 1294, 9853, 5983, 0, 1187, 139, 166,
      0, 251, 139, 250, 0, 166, 250, 0, 251, 139, 250, 0, 115, 0, 166, 250, 0, 115, 250, 0, 0,
      112, 115, 0, 139, 142, 0, 637, 1378, 0, 1375, 1378, 1402, 0, 307, 499, 3874, 4258, 0, 803, 112, 115,
      0, 251, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 115, 0, 139, 250, 0, 112, 250, 0, 58,
      61, 0, 115, 0, 139, 166, 0, 251, 112, 115, 0, 251, 31, 34, 0, 58, 0, 0, 115, 0, 139,
      166, 0, 608, 112, 115, 0, 608, 115, 0, 1187, 803, 115, 0, 139, 166, 0, 251, 112, 115, 0, 251,
      0, 139, 166, 0, 608, 1187, 139, 166, 0, 251, 139, 607, 0, 166, 607, 0, 608, 139, 607, 0, 115,
      0, 166, 607, 0, 115, 607, 0, 0, 112, 115, 0, 608, 803, 112, 115, 0, 251, 608, 115, 607, 0,
      112, 607, 0, 112, 607, 0, 115, 0, 139, 607, 0, 112, 607, 0, 58, 61, 0, 115, 0, 139, 166,
      0, 251, 112, 115, 0, 251]),
  ([7, 6, 7, 5, 5, 4, 4], [34, 0, 58, 0, 85, 88, 0, 0, 112, 0, 139, 142, 0, 166, 0, 469, 1378, 0, 469, 1375, 1378,
      0, 166, 469, 0, 112, 115, 0, 166, 0, 469, 1378, 0, 469, 1375, 1378, 0, 166, 469, 0, 112, 0,
      995, 803, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 0, 139, 142, 0, 166, 0, 469, 1378, 0,
      469, 1375, 1378, 0, 166, 469, 0, 995, 139, 142, 0, 251, 139, 250, 0, 251, 142, 250, 0, 139, 250,
      0, 0, 112, 115, 0, 166, 0, 469, 1378, 0, 469, 1375, 1378, 0, 166, 469, 0, 803, 112, 115, 0,
      251, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 112, 0, 142, 250, 0, 112, 250, 0, 112, 0,
      139, 250, 0, 112, 250, 0, 58, 0, 0, 112, 0, 139, 142, 0, 166, 0, 637, 1378, 0, 1375, 1378,
      1402, 0, 304, 496, 3874, 4066, 0, 166, 637, 0, 112, 115, 0, 166, 0, 637, 1378, 0, 1375, 1378, 1402,
      0, 304, 496, 3874, 4066, 0, 166, 637, 0, 112, 0, 995, 803, 112, 0, 139, 142, 0, 251, 112, 115,
      0, 251, 0, 139, 142, 0, 166, 0, 637, 1378, 0, 1375, 1378, 1402, 0, 496, 3874, 4066, 0, 331, 6394,
      0, 907, 6394, 0, 1126, 8317, 5983, 0, 166, 637, 0, 995, 139, 142, 0, 251, 139, 250, 0, 251, 142,
      250, 0, 139, 250, 0, 0, 112, 115, 0, 166, 0, 637, 1378, 0, 1375, 1378, 1402, 0, 304, 496, 3874,
      4066, 0, 166, 637, 0, 803, 112, 115, 0, 251, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 112,
      0, 142, 250, 0, 112, 250, 0, 112, 0, 139, 250, 0, 112, 250, 0, 58, 61, 0, 112, 0, 139,
      142, 0, 251, 112, 115, 0, 251, 31, 34, 0, 58, 0, 0, 112, 0, 139, 142, 0, 608, 112, 115,
      0, 608, 112, 0, 995, 803, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 0, 139, 142, 0, 608,
      995, 139, 142, 0, 251, 139, 607, 0, 608, 142, 607, 0, 139, 607, 0, 0, 112, 115, 0, 608, 803,
      112, 115, 0, 251, 608, 115, 607, 0, 112, 607, 0, 112, 607, 0, 112, 0, 142, 607, 0, 112, 607,
      0, 112, 0, 139, 607, 0, 112, 607, 0, 58, 61, 0, 112, 0, 139, 142, 0, 251, 112, 115, 0,
      251])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders40_valid : (orders40.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders41 : List (List ℕ × List ℕ) := [
  ([7, 6, 7, 6, 4, 4, 4], [34, 0, 58, 85, 0, 58, 61, 0, 0, 112, 115, 0, 0, 638, 139, 142, 166, 0, 139, 142, 166,
      0, 139, 142, 166, 0, 166, 637, 0, 142, 637, 0, 139, 637, 0, 803, 112, 115, 0, 0, 139, 142,
      166, 0, 278, 254, 251, 166, 250, 0, 142, 250, 0, 139, 250, 0, 0, 0, 638, 139, 142, 166, 0,
      139, 142, 166, 0, 139, 142, 166, 0, 166, 637, 0, 142, 637, 0, 139, 637, 0, 278, 0, 139, 142,
      166, 0, 278, 254, 251, 166, 250, 0, 142, 250, 0, 139, 250, 0, 251, 250, 277, 0, 166, 637, 0,
      166, 250, 0, 250, 277, 0, 142, 637, 0, 142, 250, 0, 250, 277, 0, 139, 637, 0, 139, 250, 0,
      115, 118, 0, 250, 277, 0, 166, 637, 0, 166, 250, 0, 112, 118, 0, 250, 277, 0, 142, 637, 0,
      142, 250, 0, 112, 115, 0, 250, 277, 0, 139, 637, 0, 139, 250, 0, 31, 34, 0, 58, 61, 0,
      0, 112, 115, 0, 0, 638, 614, 139, 142, 166, 0, 608, 166, 607, 0, 142, 607, 0, 139, 607, 0,
      803, 112, 115, 0, 0, 139, 142, 166, 0, 139, 142, 166, 0, 254, 251, 166, 250, 0, 142, 250, 0,
      139, 250, 0, 0, 0, 638, 614, 139, 142, 166, 0, 608, 166, 607, 0, 142, 607, 0, 139, 607, 0,
      614, 0, 139, 142, 166, 0, 139, 142, 166, 0, 254, 251, 166, 250, 0, 142, 250, 0, 139, 250, 0,
      608, 607, 613, 0, 166, 607, 0, 166, 250, 0, 607, 613, 0, 142, 607, 0, 142, 250, 0, 607, 613,
      0, 139, 607, 0, 139, 250, 0, 115, 118, 0, 607, 613, 0, 166, 607, 0, 166, 250, 0, 112, 118,
      0, 607, 613, 0, 142, 607, 0, 142, 250, 0, 112, 115, 0, 607, 613, 0, 139, 607, 0, 139, 250,
      0]),
  ([7, 6, 8, 4, 4, 5, 4], [33]),
  ([7, 6, 8, 4, 5, 4, 4], [33]),
  ([7, 6, 8, 5, 4, 4, 4], [33]),
  ([7, 7, 4, 5, 6, 5, 4], [31, 0, 64, 0, 0, 112, 139, 0, 112, 115, 0, 88, 166, 0, 112, 139, 0, 112, 115, 0, 88,
      166, 0, 112, 139, 0, 112, 115, 0, 166, 256, 0, 139, 0, 0, 88, 166, 0, 88, 166, 0, 166,
      256, 0, 88, 166, 0, 1184, 257, 88, 1183, 0, 992, 0, 112, 115, 0, 88, 166, 0, 112, 115, 0,
      88, 166, 0, 112, 115, 0, 166, 256, 0, 0, 88, 166, 0, 88, 166, 0, 166, 256, 0, 88, 166,
      0, 1184, 257, 88, 1183, 0, 115, 0, 1184, 800, 112, 0, 257, 800, 112, 115, 0, 88, 1183, 0, 112,
      0, 992, 112, 0, 257, 800, 112, 139, 0, 112, 115, 0, 88, 1183, 0, 61, 64, 0, 0, 112, 115,
      0, 88, 166, 0, 112, 115, 0, 88, 166, 0, 112, 115, 0, 166, 256, 0, 0, 88, 166, 0, 88,
      166, 0, 166, 256, 0, 88, 166, 0, 1184, 257, 88, 1183, 0, 115, 0, 1184, 800, 112, 0, 257, 800,
      112, 115, 0, 88, 1183, 0, 31, 40, 0, 0, 112, 139, 0, 112, 115, 0, 88, 166, 0, 112, 139,
      0, 112, 115, 0, 88, 166, 0, 112, 139, 0, 112, 115, 0, 166, 424, 0, 139, 0, 0, 88, 166,
      0, 88, 166, 0, 166, 424, 0, 88, 166, 0, 1184, 425, 88, 1183, 0, 992, 0, 112, 115, 0, 88,
      166, 0, 112, 115, 0, 88, 166, 0, 112, 115, 0, 166, 424, 0, 0, 88, 166, 0, 88, 166, 0,
      166, 424, 0, 88, 166, 0, 1184, 425, 88, 1183, 0, 115, 0, 1184, 800, 112, 0, 425, 800, 112, 115,
      0, 88, 1183, 0, 112, 0, 992, 112, 0, 425, 800, 112, 139, 0, 112, 115, 0, 88, 1183, 0]),
  ([7, 7, 4, 6, 5, 5, 4], [31, 0, 61, 0, 0, 112, 115, 0, 139, 0, 85, 166, 0, 85, 139, 0, 112, 115, 0, 139, 0,
      85, 166, 0, 85, 139, 0, 112, 115, 0, 139, 0, 166, 253, 0, 139, 253, 0, 0, 139, 0, 85,
      166, 0, 85, 139, 0, 139, 0, 85, 166, 0, 85, 139, 0, 139, 0, 166, 253, 0, 139, 253, 0,
      139, 0, 1184, 992, 0, 85, 166, 0, 85, 166, 0, 166, 253, 0, 1184, 85, 166, 0, 254, 85, 1183,
      0, 0, 85, 139, 0, 85, 139, 0, 139, 253, 0, 992, 254, 85, 142, 0, 85, 139, 0, 139, 0,
      85, 1183, 0, 85, 139, 0, 115, 0, 0, 85, 166, 0, 85, 166, 0, 166, 253, 0, 1184, 85, 166,
      0, 254, 85, 1183, 0, 800, 112, 0, 0, 85, 139, 0, 85, 139, 0, 139, 253, 0, 992, 254, 85,
      142, 0, 85, 139, 0, 800, 112, 115, 0, 139, 0, 85, 1183, 0, 85, 139, 0, 61, 64, 0, 0,
      139, 0, 85, 166, 0, 85, 139, 0, 139, 0, 85, 166, 0, 85, 139, 0, 139, 0, 166, 253, 0,
      139, 253, 0, 139, 0, 1184, 992, 0, 85, 166, 0, 85, 166, 0, 166, 253, 0, 1184, 85, 166, 0,
      254, 85, 1183, 0, 0, 85, 139, 0, 85, 139, 0, 139, 253, 0, 992, 254, 85, 142, 0, 85, 139,
      0, 139, 0, 85, 1183, 0, 85, 139, 0, 31, 37, 0, 0, 112, 115, 0, 139, 0, 85, 166, 0,
      85, 139, 0, 112, 115, 0, 139, 0, 85, 166, 0, 85, 139, 0, 112, 115, 0, 139, 0, 166, 421,
      0, 139, 421, 0, 0, 139, 0, 85, 166, 0, 85, 139, 0, 139, 0, 85, 166, 0, 85, 139, 0,
      139, 0, 166, 421, 0, 139, 421, 0, 139, 0, 1184, 992, 0, 85, 166, 0, 85, 166, 0, 166, 421,
      0, 1184, 85, 166, 0, 422, 85, 1183, 0, 0, 85, 139, 0, 85, 139, 0, 139, 421, 0, 992, 422,
      85, 142, 0, 85, 139, 0, 139, 0, 85, 1183, 0, 85, 139, 0, 115, 0, 0, 85, 166, 0, 85,
      166, 0, 166, 421, 0, 1184, 85, 166, 0, 422, 85, 1183, 0, 800, 112, 0, 0, 85, 139, 0, 85,
      139, 0, 139, 421, 0, 992, 422, 85, 142, 0, 85, 139, 0, 800, 112, 115, 0, 139, 0, 85, 1183,
      0, 85, 139, 0]),
  ([7, 7, 4, 6, 6, 4, 4], [31, 0, 61, 64, 0, 112, 0, 0, 88, 139, 0, 85, 88, 0, 166, 496, 0, 88, 139, 0, 85,
      88, 0, 166, 253, 0, 139, 142, 0, 253, 256, 0, 166, 496, 0, 166, 253, 0, 992, 0, 85, 88,
      0, 166, 496, 0, 85, 88, 0, 166, 253, 0, 253, 256, 0, 166, 496, 0, 166, 253, 0, 257, 254,
      85, 256, 0, 85, 256, 0, 88, 142, 0, 85, 256, 0, 88, 139, 0, 85, 256, 0, 112, 0, 0,
      85, 88, 0, 166, 496, 0, 85, 88, 0, 166, 253, 0, 253, 256, 0, 166, 496, 0, 166, 253, 0,
      257, 254, 85, 256, 0, 85, 256, 0, 800, 31, 37, 0, 112, 0, 0, 88, 139, 0, 85, 88, 0,
      166, 421, 0, 88, 139, 0, 85, 88, 0, 166, 304, 0, 139, 142, 0, 421, 424, 0, 166, 421, 0,
      166, 304, 0, 992, 0, 85, 88, 0, 166, 421, 0, 85, 88, 0, 166, 304, 0, 421, 424, 0, 166,
      421, 0, 166, 304, 0, 425, 422, 85, 424, 0, 85, 424, 0, 88, 142, 0, 85, 424, 0, 88, 139,
      0, 85, 424, 0, 112, 0, 0, 85, 88, 0, 166, 421, 0, 85, 88, 0, 166, 304, 0, 421, 424,
      0, 166, 421, 0, 166, 304, 0, 425, 422, 85, 424, 0, 85, 424, 0, 800]),
  ([7, 7, 4, 7, 4, 5, 4], [31, 37, 61, 0]),
  ([7, 7, 4, 7, 5, 4, 4], [31, 37, 61, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders41_valid : (orders41.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders42 : List (List ℕ × List ℕ) := [
  ([7, 7, 5, 4, 6, 5, 4], [31, 0, 64, 0, 0, 88, 139, 0, 88, 91, 0, 112, 166, 0, 88, 139, 0, 88, 91, 0, 112,
      166, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 256, 0, 1184, 257, 112, 1183,
      0, 992, 88, 139, 0, 88, 91, 0, 166, 256, 0, 0, 88, 91, 0, 112, 166, 0, 88, 91, 0,
      112, 166, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 256, 0, 1184, 257, 112, 1183, 0,
      88, 91, 0, 166, 256, 0, 91, 0, 1184, 608, 88, 0, 257, 608, 88, 91, 0, 112, 1183, 0, 88,
      0, 992, 88, 0, 257, 608, 88, 139, 0, 88, 91, 0, 112, 1183, 0, 58, 64, 0, 0, 88, 91,
      0, 112, 166, 0, 88, 91, 0, 112, 166, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166,
      256, 0, 1184, 257, 112, 1183, 0, 88, 91, 0, 166, 256, 0, 91, 0, 1184, 608, 88, 0, 257, 608,
      88, 91, 0, 112, 1183, 0, 31, 40, 0, 0, 88, 139, 0, 88, 91, 0, 112, 166, 0, 88, 139,
      0, 88, 91, 0, 112, 166, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 424,
      0, 1184, 425, 112, 1183, 0, 992, 88, 139, 0, 88, 91, 0, 166, 424, 0, 0, 88, 91, 0, 112,
      166, 0, 88, 91, 0, 112, 166, 0, 0, 112, 166, 0, 112, 166, 0, 112, 166, 0, 166, 424, 0,
      1184, 425, 112, 1183, 0, 88, 91, 0, 166, 424, 0, 91, 0, 1184, 608, 88, 0, 425, 608, 88, 91,
      0, 112, 1183, 0, 88, 0, 992, 88, 0, 425, 608, 88, 139, 0, 88, 91, 0, 112, 1183, 0]),
  ([7, 7, 5, 5, 5, 5, 4], [31, 0, 0, 58, 61, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0,
      85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115,
      139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 85, 139, 0,
      85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139,
      0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1184, 992, 115, 0, 1184,
      800, 112, 0, 992, 800, 112, 115, 139, 0, 0, 88, 91, 139, 0, 88, 91, 139, 0, 139, 0, 1184,
      992, 88, 91, 139, 0, 91, 0, 1184, 608, 88, 0, 992, 608, 88, 91, 139, 0, 0, 85, 91, 115,
      0, 85, 91, 115, 0, 115, 0, 1184, 800, 91, 0, 1184, 608, 85, 91, 115, 0, 85, 0, 800, 608,
      85, 91, 115, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 992, 800, 88, 0, 992, 608,
      85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115,
      139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 61, 64, 0, 0,
      112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1184, 992, 115, 0, 1184, 800, 112,
      0, 992, 800, 112, 115, 139, 0, 58, 64, 0, 0, 88, 91, 139, 0, 88, 91, 139, 0, 139, 0,
      1184, 992, 88, 91, 139, 0, 91, 0, 1184, 608, 88, 0, 992, 608, 88, 91, 139, 0, 58, 61, 0,
      0, 85, 91, 115, 0, 85, 91, 115, 0, 115, 0, 1184, 800, 91, 0, 1184, 608, 85, 91, 115, 0,
      85, 0, 800, 608, 85, 91, 115, 0, 58, 61, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112,
      0, 992, 800, 88, 0, 992, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112, 0, 58, 61,
      0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85,
      88, 112, 0, 85, 139, 0, 31, 0, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88,
      91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 85, 139, 0, 85, 139, 0,
      112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 112,
      115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1184, 992, 115, 0, 1184, 800, 112, 0,
      992, 800, 112, 115, 139, 0, 0, 88, 91, 139, 0, 88, 91, 139, 0, 139, 0, 1184, 992, 88, 91,
      139, 0, 91, 0, 1184, 608, 88, 0, 992, 608, 88, 91, 139, 0, 0, 85, 91, 115, 0, 85, 91,
      115, 0, 115, 0, 1184, 800, 91, 0, 1184, 608, 85, 91, 115, 0, 85, 0, 800, 608, 85, 91, 115,
      0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 992, 800, 88, 0, 992, 608, 85, 0, 800,
      608, 85, 88, 112, 0, 85, 88, 112, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88,
      91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 31, 34, 0, 0, 85, 139, 0,
      85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139,
      0]),
  ([7, 7, 5, 5, 6, 4, 4], [31, 0, 64, 0, 0, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 112, 0,
      992, 112, 0, 257, 800, 88, 0, 992, 88, 0, 257, 608, 0, 85, 88, 112, 0, 85, 88, 112, 0,
      112, 0, 257, 800, 88, 0, 257, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112, 0, 88,
      112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 58, 61, 0, 0, 85, 88, 112, 0,
      85, 88, 112, 0, 112, 0, 257, 800, 88, 0, 257, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85,
      88, 112, 0, 31, 40, 0, 0, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0,
      112, 0, 992, 112, 0, 425, 800, 88, 0, 992, 88, 0, 425, 608, 0, 85, 88, 112, 0, 85, 88,
      112, 0, 112, 0, 425, 800, 88, 0, 425, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112,
      0, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders42_valid : (orders42.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders43 : List (List ℕ × List ℕ) := [
  ([7, 7, 5, 6, 4, 5, 4], [31, 0, 61, 0, 0, 85, 115, 0, 85, 91, 0, 139, 166, 0, 139, 142, 0, 469, 1375, 0, 277,
      1375, 1405, 0, 85, 115, 0, 85, 91, 0, 139, 166, 0, 254, 115, 0, 0, 139, 166, 0, 139, 142,
      0, 469, 1375, 0, 1375, 1381, 1405, 0, 691, 5407, 7327, 0, 691, 331, 5407, 0, 139, 166, 0, 254, 139,
      253, 0, 1184, 166, 253, 0, 254, 139, 253, 0, 800, 0, 85, 91, 0, 139, 166, 0, 139, 142, 0,
      469, 1375, 0, 277, 1375, 1405, 0, 85, 91, 0, 139, 166, 0, 254, 0, 139, 166, 0, 139, 142, 0,
      469, 1375, 0, 1375, 1381, 1405, 0, 859, 6751, 7327, 0, 331, 4861, 0, 715, 4861, 0, 1294, 9685, 4453, 0,
      139, 166, 0, 254, 139, 253, 0, 1184, 166, 253, 0, 254, 139, 253, 0, 91, 0, 1184, 608, 85, 91,
      0, 166, 253, 0, 85, 0, 254, 608, 85, 91, 0, 139, 253, 0, 85, 115, 0, 85, 91, 0, 166,
      253, 0, 85, 0, 800, 85, 0, 254, 608, 85, 115, 0, 85, 91, 0, 139, 253, 0, 58, 61, 0,
      0, 85, 91, 0, 139, 166, 0, 139, 142, 0, 826, 1375, 0, 277, 835, 1375, 0, 85, 91, 0, 139,
      166, 0, 254, 0, 139, 166, 0, 139, 142, 0, 826, 1375, 0, 826, 1375, 1381, 0, 139, 166, 0, 254,
      139, 253, 0, 1184, 166, 253, 0, 254, 139, 253, 0, 91, 0, 1184, 608, 85, 91, 0, 166, 253, 0,
      85, 0, 254, 608, 85, 91, 0, 139, 253, 0, 31, 37, 0, 0, 85, 115, 0, 85, 91, 0, 139,
      166, 0, 422, 85, 115, 0, 85, 91, 0, 139, 166, 0, 139, 142, 0, 277, 1375, 0, 469, 1375, 1381,
      0, 115, 0, 0, 139, 166, 0, 422, 139, 166, 0, 139, 142, 0, 277, 1375, 0, 1375, 1381, 1405, 0,
      691, 5407, 7327, 0, 691, 523, 5407, 0, 139, 421, 0, 1184, 166, 421, 0, 422, 139, 421, 0, 800, 0,
      85, 91, 0, 139, 166, 0, 422, 85, 91, 0, 139, 166, 0, 139, 142, 0, 277, 1375, 0, 469, 1375,
      1381, 0, 0, 139, 166, 0, 422, 139, 166, 0, 139, 142, 0, 277, 1375, 0, 1375, 1381, 1405, 0, 859,
      6751, 7327, 0, 523, 5029, 0, 715, 5029, 0, 1294, 9493, 2941, 0, 139, 421, 0, 1184, 166, 421, 0, 422,
      139, 421, 0, 91, 0, 1184, 608, 85, 91, 0, 166, 421, 0, 85, 0, 422, 608, 85, 91, 0, 139,
      421, 0, 85, 115, 0, 85, 91, 0, 166, 421, 0, 85, 0, 800, 85, 0, 422, 608, 85, 115, 0,
      85, 91, 0, 139, 421, 0]),
  ([7, 7, 5, 6, 5, 4, 4], [31, 0, 61, 0, 0, 85, 112, 0, 85, 88, 0, 139, 142, 0, 166, 0, 469, 1375, 0, 277, 1375,
      1405, 0, 166, 469, 0, 85, 112, 0, 85, 88, 0, 139, 142, 0, 254, 112, 0, 0, 139, 142, 0,
      166, 0, 469, 1375, 0, 1375, 1381, 1405, 0, 688, 5407, 7135, 0, 688, 331, 5407, 0, 166, 469, 0, 139,
      142, 0, 254, 139, 253, 0, 992, 254, 142, 253, 0, 139, 253, 0, 800, 0, 85, 88, 0, 139, 142,
      0, 166, 0, 469, 1375, 0, 277, 1375, 1405, 0, 166, 469, 0, 85, 88, 0, 139, 142, 0, 254, 0,
      139, 142, 0, 166, 0, 469, 1375, 0, 1375, 1381, 1405, 0, 856, 6751, 7135, 0, 331, 4861, 0, 715, 4861,
      0, 1126, 8149, 4453, 0, 166, 469, 0, 139, 142, 0, 254, 139, 253, 0, 992, 254, 142, 253, 0, 139,
      253, 0, 88, 0, 992, 608, 85, 0, 254, 608, 85, 88, 0, 142, 253, 0, 85, 88, 0, 139, 253,
      0, 85, 0, 800, 85, 0, 254, 608, 85, 112, 0, 85, 88, 0, 142, 253, 0, 85, 112, 0, 85,
      88, 0, 139, 253, 0, 58, 61, 0, 0, 85, 88, 0, 139, 142, 0, 166, 0, 826, 1375, 0, 277,
      832, 1375, 0, 166, 826, 0, 85, 88, 0, 139, 142, 0, 254, 0, 139, 142, 0, 166, 0, 826, 1375,
      0, 826, 1375, 1381, 0, 166, 826, 0, 139, 142, 0, 254, 139, 253, 0, 992, 254, 142, 253, 0, 139,
      253, 0, 88, 0, 992, 608, 85, 0, 254, 608, 85, 88, 0, 142, 253, 0, 85, 88, 0, 139, 253,
      0, 31, 37, 0, 0, 85, 112, 0, 85, 88, 0, 139, 142, 0, 422, 85, 112, 0, 85, 88, 0,
      139, 142, 0, 166, 0, 277, 1375, 0, 469, 1375, 1381, 0, 166, 277, 0, 112, 0, 0, 139, 142, 0,
      422, 139, 142, 0, 166, 0, 277, 1375, 0, 1375, 1381, 1405, 0, 688, 5407, 7135, 0, 688, 523, 5407, 0,
      166, 277, 0, 139, 421, 0, 992, 422, 142, 421, 0, 139, 421, 0, 800, 0, 85, 88, 0, 139, 142,
      0, 422, 85, 88, 0, 139, 142, 0, 166, 0, 277, 1375, 0, 469, 1375, 1381, 0, 166, 277, 0, 0,
      139, 142, 0, 422, 139, 142, 0, 166, 0, 277, 1375, 0, 1375, 1381, 1405, 0, 856, 6751, 7135, 0, 523,
      5029, 0, 715, 5029, 0, 1126, 7957, 2941, 0, 166, 277, 0, 139, 421, 0, 992, 422, 142, 421, 0, 139,
      421, 0, 88, 0, 992, 608, 85, 0, 422, 608, 85, 88, 0, 142, 421, 0, 85, 88, 0, 139, 421,
      0, 85, 0, 800, 85, 0, 422, 608, 85, 112, 0, 85, 88, 0, 142, 421, 0, 85, 112, 0, 85,
      88, 0, 139, 421, 0]),
  ([7, 7, 5, 7, 4, 4, 4], [31, 37, 61, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders43_valid : (orders43.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders44 : List (List ℕ × List ℕ) := [
  ([7, 7, 6, 4, 5, 5, 4], [31, 0, 58, 0, 0, 88, 91, 0, 139, 0, 115, 166, 0, 112, 115, 0, 472, 1375, 0, 280, 1375,
      1402, 0, 112, 139, 0, 112, 115, 0, 472, 1375, 0, 280, 1375, 1402, 0, 88, 91, 0, 139, 0, 115,
      166, 0, 251, 112, 139, 0, 251, 0, 139, 0, 115, 166, 0, 112, 115, 0, 472, 1375, 0, 1375, 1378,
      1402, 0, 331, 715, 5599, 5791, 0, 112, 139, 0, 112, 115, 0, 472, 1375, 0, 1375, 1378, 1402, 0, 331,
      715, 5599, 5791, 0, 139, 0, 115, 166, 0, 251, 112, 139, 0, 251, 139, 0, 1184, 992, 139, 0, 166,
      250, 0, 139, 250, 0, 0, 115, 166, 0, 112, 115, 0, 472, 1375, 0, 1375, 1378, 1402, 0, 715, 5599,
      5791, 0, 304, 358, 0, 1264, 7930, 0, 1264, 4450, 0, 115, 166, 0, 251, 1184, 166, 250, 0, 115, 250,
      0, 251, 115, 250, 0, 0, 112, 139, 0, 112, 115, 0, 472, 1375, 0, 1375, 1378, 1402, 0, 331, 715,
      5599, 5791, 0, 112, 139, 0, 251, 992, 139, 250, 0, 251, 112, 250, 0, 112, 250, 0, 139, 0, 115,
      250, 0, 112, 250, 0, 88, 91, 0, 139, 0, 166, 250, 0, 139, 250, 0, 91, 0, 0, 115, 166,
      0, 112, 115, 0, 472, 1375, 0, 1375, 1378, 1402, 0, 1051, 8287, 5791, 0, 304, 1051, 307, 0, 115, 166,
      0, 251, 1184, 166, 250, 0, 115, 250, 0, 251, 115, 250, 0, 608, 88, 0, 0, 112, 139, 0, 112,
      115, 0, 472, 1375, 0, 1375, 1378, 1402, 0, 331, 1240, 5599, 9823, 0, 112, 139, 0, 251, 992, 139, 250,
      0, 251, 112, 250, 0, 112, 250, 0, 608, 88, 91, 0, 139, 0, 115, 250, 0, 112, 250, 0, 58,
      64, 0, 0, 139, 0, 115, 166, 0, 112, 115, 0, 640, 1375, 0, 640, 1375, 1378, 0, 112, 139, 0,
      112, 115, 0, 640, 1375, 0, 640, 1375, 1378, 0, 139, 0, 115, 166, 0, 251, 112, 139, 0, 251, 139,
      0, 1184, 992, 139, 0, 166, 250, 0, 139, 250, 0, 0, 115, 166, 0, 112, 115, 0, 640, 1375, 0,
      640, 1375, 1378, 0, 115, 166, 0, 251, 1184, 166, 250, 0, 115, 250, 0, 251, 115, 250, 0, 0, 112,
      139, 0, 112, 115, 0, 640, 1375, 0, 640, 1375, 1378, 0, 112, 139, 0, 251, 992, 139, 250, 0, 251,
      112, 250, 0, 112, 250, 0, 139, 0, 115, 250, 0, 112, 250, 0, 31, 34, 0, 0, 88, 91, 0,
      139, 0, 115, 166, 0, 419, 112, 139, 0, 419, 88, 91, 0, 139, 0, 115, 166, 0, 112, 115, 0,
      280, 1375, 0, 472, 1375, 1378, 0, 112, 139, 0, 112, 115, 0, 280, 1375, 0, 472, 1375, 1378, 0, 0,
      139, 0, 115, 166, 0, 419, 112, 139, 0, 419, 139, 0, 115, 166, 0, 112, 115, 0, 280, 1375, 0,
      1375, 1378, 1402, 0, 523, 715, 5599, 5791, 0, 112, 139, 0, 112, 115, 0, 280, 1375, 0, 1375, 1378, 1402,
      0, 523, 715, 5599, 5791, 0, 139, 0, 1184, 992, 139, 0, 166, 418, 0, 139, 418, 0, 0, 115, 166,
      0, 419, 115, 166, 0, 112, 115, 0, 280, 1375, 0, 1375, 1378, 1402, 0, 715, 5599, 5791, 0, 496, 550,
      0, 1264, 8098, 0, 1264, 2938, 0, 1184, 166, 418, 0, 115, 418, 0, 419, 115, 418, 0, 0, 112, 139,
      0, 419, 112, 139, 0, 112, 115, 0, 280, 1375, 0, 1375, 1378, 1402, 0, 523, 715, 5599, 5791, 0, 992,
      139, 418, 0, 419, 112, 418, 0, 112, 418, 0, 139, 0, 115, 418, 0, 112, 418, 0, 88, 91, 0,
      139, 0, 166, 418, 0, 139, 418, 0, 91, 0, 0, 115, 166, 0, 419, 115, 166, 0, 112, 115, 0,
      280, 1375, 0, 1375, 1378, 1402, 0, 1051, 8287, 5791, 0, 496, 1051, 499, 0, 1184, 166, 418, 0, 115, 418,
      0, 419, 115, 418, 0, 608, 88, 0, 0, 112, 139, 0, 419, 112, 139, 0, 112, 115, 0, 280, 1375,
      0, 1375, 1378, 1402, 0, 523, 1240, 5599, 9823, 0, 992, 139, 418, 0, 419, 112, 418, 0, 112, 418, 0,
      608, 88, 91, 0, 139, 0, 115, 418, 0, 112, 418, 0]),
  ([7, 7, 6, 4, 6, 4, 4], [31, 0, 58, 64, 0, 88, 0, 0, 112, 139, 0, 112, 0, 166, 472, 0, 112, 166, 0, 112, 139,
      0, 112, 0, 166, 250, 0, 251, 992, 139, 142, 0, 250, 256, 0, 166, 472, 0, 166, 250, 0, 0,
      112, 0, 166, 472, 0, 112, 166, 0, 112, 0, 166, 250, 0, 251, 257, 250, 256, 0, 166, 472, 0,
      166, 250, 0, 251, 112, 250, 0, 112, 250, 0, 112, 142, 0, 112, 250, 0, 112, 139, 0, 112, 250,
      0, 88, 0, 0, 112, 0, 166, 472, 0, 112, 166, 0, 112, 0, 166, 250, 0, 251, 257, 250, 256,
      0, 166, 472, 0, 166, 250, 0, 251, 112, 250, 0, 112, 250, 0, 608, 31, 34, 0, 88, 0, 0,
      112, 139, 0, 112, 0, 166, 418, 0, 419, 112, 139, 0, 112, 0, 166, 280, 0, 112, 166, 0, 992,
      139, 142, 0, 418, 424, 0, 166, 418, 0, 166, 280, 0, 0, 112, 0, 166, 418, 0, 419, 112, 0,
      166, 280, 0, 112, 166, 0, 425, 418, 424, 0, 166, 418, 0, 166, 280, 0, 419, 112, 418, 0, 112,
      418, 0, 112, 142, 0, 112, 418, 0, 112, 139, 0, 112, 418, 0, 88, 0, 0, 112, 0, 166, 418,
      0, 419, 112, 0, 166, 280, 0, 112, 166, 0, 425, 418, 424, 0, 166, 418, 0, 166, 280, 0, 419,
      112, 418, 0, 112, 418, 0, 608])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders44_valid : (orders44.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders45 : List (List ℕ × List ℕ) := [
  ([7, 7, 6, 5, 4, 5, 4], [31, 0, 58, 0, 0, 85, 91, 0, 115, 0, 139, 166, 0, 139, 142, 0, 469, 1375, 0, 277, 1375,
      1402, 0, 112, 115, 0, 139, 142, 0, 469, 1375, 0, 277, 1375, 1402, 0, 85, 91, 0, 115, 0, 139,
      166, 0, 251, 112, 115, 0, 251, 0, 115, 0, 139, 166, 0, 139, 142, 0, 469, 1375, 0, 1375, 1378,
      1402, 0, 307, 691, 5407, 5791, 0, 112, 115, 0, 139, 142, 0, 469, 1375, 0, 1375, 1378, 1402, 0, 307,
      691, 5407, 5791, 0, 115, 0, 139, 166, 0, 251, 112, 115, 0, 251, 115, 0, 1184, 800, 0, 139, 166,
      0, 139, 142, 0, 469, 1375, 0, 1375, 1378, 1402, 0, 691, 5407, 5791, 0, 331, 6394, 0, 907, 6394, 0,
      1294, 9685, 4450, 0, 139, 166, 0, 251, 1184, 139, 250, 0, 166, 250, 0, 251, 139, 250, 0, 115, 0,
      166, 250, 0, 115, 250, 0, 0, 112, 115, 0, 139, 142, 0, 469, 1375, 0, 1375, 1378, 1402, 0, 307,
      691, 5407, 5791, 0, 112, 115, 0, 251, 800, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 115, 0,
      139, 250, 0, 112, 250, 0, 91, 0, 0, 139, 166, 0, 139, 142, 0, 469, 1375, 0, 1375, 1378, 1402,
      0, 859, 6751, 5791, 0, 859, 331, 6751, 0, 139, 166, 0, 251, 1184, 139, 250, 0, 166, 250, 0, 251,
      139, 250, 0, 608, 85, 91, 0, 115, 0, 166, 250, 0, 115, 250, 0, 85, 0, 0, 112, 115, 0,
      139, 142, 0, 469, 1375, 0, 1375, 1378, 1402, 0, 307, 1237, 5407, 9823, 0, 112, 115, 0, 251, 800, 251,
      115, 250, 0, 112, 250, 0, 112, 250, 0, 608, 85, 91, 0, 115, 0, 139, 250, 0, 112, 250, 0,
      58, 61, 0, 0, 115, 0, 139, 166, 0, 139, 142, 0, 637, 1375, 0, 637, 1375, 1378, 0, 112, 115,
      0, 139, 142, 0, 637, 1375, 0, 637, 1375, 1378, 0, 115, 0, 139, 166, 0, 251, 112, 115, 0, 251,
      115, 0, 1184, 800, 0, 139, 166, 0, 139, 142, 0, 637, 1375, 0, 637, 1375, 1378, 0, 139, 166, 0,
      251, 1184, 139, 250, 0, 166, 250, 0, 251, 139, 250, 0, 115, 0, 166, 250, 0, 115, 250, 0, 0,
      112, 115, 0, 139, 142, 0, 637, 1375, 0, 637, 1375, 1378, 0, 112, 115, 0, 251, 800, 251, 115, 250,
      0, 112, 250, 0, 112, 250, 0, 115, 0, 139, 250, 0, 112, 250, 0, 31, 34, 0, 0, 85, 91,
      0, 115, 0, 139, 166, 0, 419, 112, 115, 0, 419, 85, 91, 0, 115, 0, 139, 166, 0, 139, 142,
      0, 277, 1375, 0, 469, 1375, 1378, 0, 112, 115, 0, 139, 142, 0, 277, 1375, 0, 469, 1375, 1378, 0,
      0, 115, 0, 139, 166, 0, 419, 112, 115, 0, 419, 115, 0, 139, 166, 0, 139, 142, 0, 277, 1375,
      0, 1375, 1378, 1402, 0, 499, 691, 5407, 5791, 0, 112, 115, 0, 139, 142, 0, 277, 1375, 0, 1375, 1378,
      1402, 0, 499, 691, 5407, 5791, 0, 115, 0, 1184, 800, 0, 139, 166, 0, 419, 139, 166, 0, 139, 142,
      0, 277, 1375, 0, 1375, 1378, 1402, 0, 691, 5407, 5791, 0, 523, 6562, 0, 907, 6562, 0, 1294, 9493, 2938,
      0, 1184, 139, 418, 0, 166, 418, 0, 419, 139, 418, 0, 115, 0, 166, 418, 0, 115, 418, 0, 0,
      112, 115, 0, 419, 112, 115, 0, 139, 142, 0, 277, 1375, 0, 1375, 1378, 1402, 0, 499, 691, 5407, 5791,
      0, 800, 419, 115, 418, 0, 112, 418, 0, 112, 418, 0, 115, 0, 139, 418, 0, 112, 418, 0, 91,
      0, 0, 139, 166, 0, 419, 139, 166, 0, 139, 142, 0, 277, 1375, 0, 1375, 1378, 1402, 0, 859, 6751,
      5791, 0, 859, 523, 6751, 0, 1184, 139, 418, 0, 166, 418, 0, 419, 139, 418, 0, 608, 85, 91, 0,
      115, 0, 166, 418, 0, 115, 418, 0, 85, 0, 0, 112, 115, 0, 419, 112, 115, 0, 139, 142, 0,
      277, 1375, 0, 1375, 1378, 1402, 0, 499, 1237, 5407, 9823, 0, 800, 419, 115, 418, 0, 112, 418, 0, 112,
      418, 0, 608, 85, 91, 0, 115, 0, 139, 418, 0, 112, 418, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders45_valid : (orders45.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders46 : List (List ℕ × List ℕ) := [
  ([7, 7, 6, 5, 5, 4, 4], [31, 0, 58, 0, 0, 85, 88, 0, 112, 0, 139, 142, 0, 166, 0, 469, 1375, 0, 277, 1375, 1402,
      0, 166, 469, 0, 112, 115, 0, 166, 0, 469, 1375, 0, 277, 1375, 1402, 0, 166, 469, 0, 85, 88,
      0, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 0, 112, 0, 139, 142, 0, 166, 0, 469, 1375,
      0, 1375, 1378, 1402, 0, 304, 688, 5407, 5599, 0, 166, 469, 0, 112, 115, 0, 166, 0, 469, 1375, 0,
      1375, 1378, 1402, 0, 304, 688, 5407, 5599, 0, 166, 469, 0, 112, 0, 139, 142, 0, 251, 112, 115, 0,
      251, 112, 0, 992, 800, 0, 139, 142, 0, 166, 0, 469, 1375, 0, 1375, 1378, 1402, 0, 688, 5407, 5599,
      0, 331, 6394, 0, 907, 6394, 0, 1126, 8149, 4450, 0, 166, 469, 0, 139, 142, 0, 251, 992, 139, 250,
      0, 251, 142, 250, 0, 139, 250, 0, 0, 112, 115, 0, 166, 0, 469, 1375, 0, 1375, 1378, 1402, 0,
      304, 688, 5407, 5599, 0, 166, 469, 0, 112, 115, 0, 251, 800, 251, 115, 250, 0, 112, 250, 0, 112,
      250, 0, 112, 0, 142, 250, 0, 112, 250, 0, 112, 0, 139, 250, 0, 112, 250, 0, 88, 0, 0,
      139, 142, 0, 166, 0, 469, 1375, 0, 1375, 1378, 1402, 0, 856, 6751, 5599, 0, 856, 331, 6751, 0, 166,
      469, 0, 139, 142, 0, 251, 992, 139, 250, 0, 251, 142, 250, 0, 139, 250, 0, 608, 85, 0, 0,
      112, 115, 0, 166, 0, 469, 1375, 0, 1375, 1378, 1402, 0, 304, 1045, 5407, 8287, 0, 166, 469, 0, 112,
      115, 0, 251, 800, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 608, 85, 88, 0, 112, 0, 142,
      250, 0, 112, 250, 0, 85, 88, 0, 112, 0, 139, 250, 0, 112, 250, 0, 58, 61, 0, 0, 112,
      0, 139, 142, 0, 166, 0, 637, 1375, 0, 637, 1375, 1378, 0, 166, 637, 0, 112, 115, 0, 166, 0,
      637, 1375, 0, 637, 1375, 1378, 0, 166, 637, 0, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 112,
      0, 992, 800, 0, 139, 142, 0, 166, 0, 637, 1375, 0, 637, 1375, 1378, 0, 166, 637, 0, 139, 142,
      0, 251, 992, 139, 250, 0, 251, 142, 250, 0, 139, 250, 0, 0, 112, 115, 0, 166, 0, 637, 1375,
      0, 637, 1375, 1378, 0, 166, 637, 0, 112, 115, 0, 251, 800, 251, 115, 250, 0, 112, 250, 0, 112,
      250, 0, 112, 0, 142, 250, 0, 112, 250, 0, 112, 0, 139, 250, 0, 112, 250, 0, 31, 34, 0,
      0, 85, 88, 0, 112, 0, 139, 142, 0, 419, 112, 115, 0, 419, 85, 88, 0, 112, 0, 139, 142,
      0, 166, 0, 277, 1375, 0, 469, 1375, 1378, 0, 166, 277, 0, 112, 115, 0, 166, 0, 277, 1375, 0,
      469, 1375, 1378, 0, 166, 277, 0, 0, 112, 0, 139, 142, 0, 419, 112, 115, 0, 419, 112, 0, 139,
      142, 0, 166, 0, 277, 1375, 0, 1375, 1378, 1402, 0, 496, 688, 5407, 5599, 0, 166, 277, 0, 112, 115,
      0, 166, 0, 277, 1375, 0, 1375, 1378, 1402, 0, 496, 688, 5407, 5599, 0, 166, 277, 0, 112, 0, 992,
      800, 0, 139, 142, 0, 419, 139, 142, 0, 166, 0, 277, 1375, 0, 1375, 1378, 1402, 0, 688, 5407, 5599,
      0, 523, 6562, 0, 907, 6562, 0, 1126, 7957, 2938, 0, 166, 277, 0, 992, 139, 418, 0, 419, 142, 418,
      0, 139, 418, 0, 0, 112, 115, 0, 419, 112, 115, 0, 166, 0, 277, 1375, 0, 1375, 1378, 1402, 0,
      496, 688, 5407, 5599, 0, 166, 277, 0, 800, 419, 115, 418, 0, 112, 418, 0, 112, 418, 0, 112, 0,
      142, 418, 0, 112, 418, 0, 112, 0, 139, 418, 0, 112, 418, 0, 88, 0, 0, 139, 142, 0, 419,
      139, 142, 0, 166, 0, 277, 1375, 0, 1375, 1378, 1402, 0, 856, 6751, 5599, 0, 856, 523, 6751, 0, 166,
      277, 0, 992, 139, 418, 0, 419, 142, 418, 0, 139, 418, 0, 608, 85, 0, 0, 112, 115, 0, 419,
      112, 115, 0, 166, 0, 277, 1375, 0, 1375, 1378, 1402, 0, 496, 1045, 5407, 8287, 0, 166, 277, 0, 800,
      419, 115, 418, 0, 112, 418, 0, 112, 418, 0, 608, 85, 88, 0, 112, 0, 142, 418, 0, 112, 418,
      0, 85, 88, 0, 112, 0, 139, 418, 0, 112, 418, 0]),
  ([7, 7, 6, 6, 4, 4, 4], [31, 0, 58, 61, 0, 85, 0, 0, 112, 115, 0, 0, 470, 139, 142, 166, 0, 139, 142, 166, 0,
      139, 142, 166, 0, 166, 469, 0, 142, 469, 0, 139, 469, 0, 112, 115, 0, 0, 139, 142, 166, 0,
      278, 254, 251, 166, 250, 0, 142, 250, 0, 139, 250, 0, 800, 0, 0, 470, 139, 142, 166, 0, 139,
      142, 166, 0, 139, 142, 166, 0, 166, 469, 0, 142, 469, 0, 139, 469, 0, 0, 139, 142, 166, 0,
      278, 254, 251, 166, 250, 0, 142, 250, 0, 139, 250, 0, 254, 251, 250, 253, 0, 166, 469, 0, 166,
      250, 0, 250, 253, 0, 142, 469, 0, 142, 250, 0, 250, 253, 0, 139, 469, 0, 139, 250, 0, 115,
      118, 0, 250, 253, 0, 166, 469, 0, 166, 250, 0, 112, 118, 0, 250, 253, 0, 142, 469, 0, 142,
      250, 0, 112, 115, 0, 250, 253, 0, 139, 469, 0, 139, 250, 0, 85, 0, 0, 0, 470, 139, 142,
      166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 166, 469, 0, 142, 469, 0, 139, 469, 0, 0, 139,
      142, 166, 0, 278, 254, 251, 166, 250, 0, 142, 250, 0, 139, 250, 0, 254, 251, 250, 253, 0, 166,
      469, 0, 166, 250, 0, 250, 253, 0, 142, 469, 0, 142, 250, 0, 250, 253, 0, 139, 469, 0, 139,
      250, 0, 608, 31, 34, 0, 85, 0, 0, 112, 115, 0, 0, 470, 139, 142, 166, 0, 422, 419, 166,
      418, 0, 142, 418, 0, 139, 418, 0, 112, 115, 0, 0, 139, 142, 166, 0, 278, 139, 142, 166, 0,
      139, 142, 166, 0, 166, 277, 0, 142, 277, 0, 139, 277, 0, 800, 0, 0, 470, 139, 142, 166, 0,
      422, 419, 166, 418, 0, 142, 418, 0, 139, 418, 0, 0, 139, 142, 166, 0, 278, 139, 142, 166, 0,
      139, 142, 166, 0, 166, 277, 0, 142, 277, 0, 139, 277, 0, 422, 419, 418, 421, 0, 166, 418, 0,
      166, 277, 0, 418, 421, 0, 142, 418, 0, 142, 277, 0, 418, 421, 0, 139, 418, 0, 139, 277, 0,
      115, 118, 0, 418, 421, 0, 166, 418, 0, 166, 277, 0, 112, 118, 0, 418, 421, 0, 142, 418, 0,
      142, 277, 0, 112, 115, 0, 418, 421, 0, 139, 418, 0, 139, 277, 0, 85, 0, 0, 0, 470, 139,
      142, 166, 0, 422, 419, 166, 418, 0, 142, 418, 0, 139, 418, 0, 0, 139, 142, 166, 0, 278, 139,
      142, 166, 0, 139, 142, 166, 0, 166, 277, 0, 142, 277, 0, 139, 277, 0, 422, 419, 418, 421, 0,
      166, 418, 0, 166, 277, 0, 418, 421, 0, 142, 418, 0, 142, 277, 0, 418, 421, 0, 139, 418, 0,
      139, 277, 0, 608]),
  ([7, 7, 7, 4, 4, 5, 4], [31, 34, 58, 0]),
  ([7, 7, 7, 4, 5, 4, 4], [31, 34, 58, 0]),
  ([7, 7, 7, 5, 4, 4, 4], [31, 34, 58, 0]),
  ([7, 7, 8, 4, 4, 4, 4], [33]),
  ([7, 8, 4, 4, 6, 5, 4], [30]),
  ([7, 8, 4, 5, 5, 5, 4], [30]),
  ([7, 8, 4, 5, 6, 4, 4], [30]),
  ([7, 8, 4, 6, 4, 5, 4], [30]),
  ([7, 8, 4, 6, 5, 4, 4], [30]),
  ([7, 8, 4, 7, 4, 4, 4], [30]),
  ([7, 8, 5, 4, 5, 5, 4], [30]),
  ([7, 8, 5, 4, 6, 4, 4], [30]),
  ([7, 8, 5, 5, 4, 5, 4], [30]),
  ([7, 8, 5, 5, 5, 4, 4], [30]),
  ([7, 8, 5, 6, 4, 4, 4], [30]),
  ([7, 8, 6, 4, 4, 5, 4], [30]),
  ([7, 8, 6, 4, 5, 4, 4], [30]),
  ([7, 8, 6, 5, 4, 4, 4], [30]),
  ([7, 8, 7, 4, 4, 4, 4], [30]),
  ([7, 9, 4, 4, 5, 5, 4], [30]),
  ([7, 9, 4, 4, 6, 4, 4], [30]),
  ([7, 9, 4, 5, 4, 5, 4], [30]),
  ([7, 9, 4, 5, 5, 4, 4], [30]),
  ([7, 9, 4, 6, 4, 4, 4], [30]),
  ([7, 9, 5, 4, 4, 5, 4], [30]),
  ([7, 9, 5, 4, 5, 4, 4], [30]),
  ([7, 9, 5, 5, 4, 4, 4], [30]),
  ([7, 9, 6, 4, 4, 4, 4], [30]),
  ([8, 4, 4, 7, 6, 5, 4], [36])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders46_valid : (orders46.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders47 : List (List ℕ × List ℕ) := [
  ([8, 4, 5, 6, 6, 5, 4], [37, 40, 0, 0, 112, 0, 88, 139, 0, 85, 88, 0, 61, 166, 0, 85, 112, 0, 85, 88, 0,
      61, 166, 0, 112, 0, 88, 139, 0, 85, 88, 0, 166, 304, 0, 85, 112, 0, 85, 88, 0, 166,
      304, 0, 112, 0, 139, 0, 0, 61, 166, 0, 166, 304, 0, 61, 166, 0, 1193, 1190, 305, 61, 1192,
      0, 998, 112, 115, 0, 0, 61, 166, 0, 166, 304, 0, 61, 166, 0, 1193, 1190, 305, 61, 1192, 0,
      0, 88, 139, 0, 85, 88, 0, 61, 166, 0, 88, 139, 0, 85, 88, 0, 166, 304, 0, 139, 0,
      0, 61, 166, 0, 166, 304, 0, 61, 166, 0, 1193, 1190, 305, 61, 1192, 0, 998, 88, 139, 0, 88,
      91, 0, 1193, 0, 85, 88, 0, 61, 166, 0, 85, 88, 0, 166, 304, 0, 0, 61, 166, 0, 166,
      304, 0, 61, 166, 0, 1193, 1190, 305, 61, 1192, 0, 88, 91, 0, 1193, 85, 91, 0, 1190, 85, 88,
      0, 305, 85, 88, 0, 61, 1192, 0, 88, 0, 998, 85, 88, 0, 305, 88, 139, 0, 85, 88, 0,
      61, 1192, 0, 0, 85, 112, 0, 85, 88, 0, 61, 166, 0, 85, 112, 0, 85, 88, 0, 166, 304,
      0, 112, 115, 0, 0, 61, 166, 0, 166, 304, 0, 61, 166, 0, 1193, 1190, 305, 61, 1192, 0, 0,
      85, 88, 0, 61, 166, 0, 85, 88, 0, 166, 304, 0, 0, 61, 166, 0, 166, 304, 0, 61, 166,
      0, 1193, 1190, 305, 61, 1192, 0, 88, 91, 0, 1193, 85, 91, 0, 1190, 85, 88, 0, 305, 85, 88,
      0, 61, 1192, 0, 85, 115, 0, 85, 91, 0, 1190, 85, 112, 0, 85, 88, 0, 305, 85, 112, 0,
      85, 88, 0, 61, 1192, 0, 112, 0, 88, 0, 998, 85, 88, 0, 305, 85, 112, 0, 85, 88, 0,
      305, 112, 0, 88, 139, 0, 85, 88, 0, 61, 1192, 0, 85, 112, 0, 85, 88, 0, 61, 1192, 0]),
  ([8, 4, 5, 7, 5, 5, 4], [36]),
  ([8, 4, 5, 7, 6, 4, 4], [36]),
  ([8, 4, 6, 5, 6, 5, 4], [34, 40, 0, 0, 88, 0, 112, 139, 0, 112, 115, 0, 58, 166, 0, 85, 88, 0, 112, 115, 0,
      58, 166, 0, 88, 0, 112, 139, 0, 112, 115, 0, 166, 280, 0, 85, 88, 0, 112, 115, 0, 166,
      280, 0, 0, 112, 139, 0, 112, 115, 0, 58, 166, 0, 112, 139, 0, 112, 115, 0, 166, 280, 0,
      112, 139, 0, 112, 115, 0, 1193, 139, 0, 0, 58, 166, 0, 166, 280, 0, 1193, 58, 166, 0, 1187,
      281, 58, 1192, 0, 995, 0, 112, 115, 0, 58, 166, 0, 112, 115, 0, 166, 280, 0, 112, 115, 0,
      1193, 0, 58, 166, 0, 166, 280, 0, 1193, 58, 166, 0, 1187, 281, 58, 1192, 0, 115, 0, 1187, 803,
      112, 0, 281, 803, 112, 115, 0, 58, 1192, 0, 112, 0, 995, 112, 0, 281, 803, 112, 139, 0, 112,
      115, 0, 58, 1192, 0, 88, 0, 139, 0, 0, 58, 166, 0, 166, 280, 0, 1193, 58, 166, 0, 1187,
      281, 58, 1192, 0, 995, 88, 91, 0, 0, 58, 166, 0, 166, 280, 0, 1193, 58, 166, 0, 1187, 281,
      58, 1192, 0, 0, 85, 88, 0, 112, 115, 0, 58, 166, 0, 85, 88, 0, 112, 115, 0, 166, 280,
      0, 0, 112, 115, 0, 58, 166, 0, 112, 115, 0, 166, 280, 0, 112, 115, 0, 1193, 0, 58, 166,
      0, 166, 280, 0, 1193, 58, 166, 0, 1187, 281, 58, 1192, 0, 115, 0, 1187, 803, 112, 0, 281, 803,
      112, 115, 0, 58, 1192, 0, 88, 91, 0, 0, 58, 166, 0, 166, 280, 0, 1193, 58, 166, 0, 1187,
      281, 58, 1192, 0, 85, 91, 0, 115, 0, 1187, 803, 85, 88, 0, 112, 0, 281, 803, 85, 88, 0,
      112, 115, 0, 58, 1192, 0, 88, 0, 112, 0, 995, 112, 0, 281, 803, 85, 88, 0, 112, 0, 281,
      803, 88, 0, 112, 139, 0, 112, 115, 0, 58, 1192, 0, 85, 88, 0, 112, 115, 0, 58, 1192, 0]),
  ([8, 4, 6, 6, 5, 5, 4], [34, 37, 0, 0, 85, 0, 112, 115, 0, 139, 0, 58, 166, 0, 58, 139, 0, 85, 88, 0, 139,
      0, 58, 166, 0, 58, 139, 0, 85, 0, 112, 115, 0, 139, 0, 166, 277, 0, 139, 277, 0, 85,
      88, 0, 139, 0, 166, 277, 0, 139, 277, 0, 0, 112, 115, 0, 139, 0, 58, 166, 0, 58, 139,
      0, 112, 115, 0, 139, 0, 166, 277, 0, 139, 277, 0, 112, 115, 0, 139, 0, 1190, 998, 0, 139,
      0, 58, 166, 0, 58, 139, 0, 139, 0, 166, 277, 0, 139, 277, 0, 139, 0, 1190, 998, 139, 0,
      1187, 995, 0, 58, 166, 0, 166, 277, 0, 1190, 1187, 58, 166, 0, 278, 58, 1189, 0, 0, 58, 139,
      0, 139, 277, 0, 998, 995, 278, 58, 142, 0, 58, 139, 0, 139, 0, 58, 1189, 0, 58, 139, 0,
      115, 0, 0, 58, 166, 0, 166, 277, 0, 1190, 1187, 58, 166, 0, 278, 58, 1189, 0, 803, 112, 0,
      0, 58, 139, 0, 139, 277, 0, 998, 995, 278, 58, 142, 0, 58, 139, 0, 803, 112, 115, 0, 139,
      0, 58, 1189, 0, 58, 139, 0, 0, 85, 88, 0, 139, 0, 58, 166, 0, 58, 139, 0, 85, 88,
      0, 139, 0, 166, 277, 0, 139, 277, 0, 0, 139, 0, 58, 166, 0, 58, 139, 0, 139, 0, 166,
      277, 0, 139, 277, 0, 139, 0, 1190, 998, 139, 0, 1187, 995, 0, 58, 166, 0, 166, 277, 0, 1190,
      1187, 58, 166, 0, 278, 58, 1189, 0, 0, 58, 139, 0, 139, 277, 0, 998, 995, 278, 58, 142, 0,
      58, 139, 0, 139, 0, 58, 1189, 0, 58, 139, 0, 88, 91, 0, 139, 0, 1187, 995, 85, 91, 0,
      0, 58, 166, 0, 166, 277, 0, 1190, 1187, 58, 166, 0, 278, 58, 1189, 0, 85, 88, 0, 0, 58,
      139, 0, 139, 277, 0, 998, 995, 278, 58, 142, 0, 58, 139, 0, 85, 88, 0, 139, 0, 58, 1189,
      0, 58, 139, 0, 85, 0, 115, 0, 0, 58, 166, 0, 166, 277, 0, 1190, 1187, 58, 166, 0, 278,
      58, 1189, 0, 803, 85, 91, 0, 0, 58, 166, 0, 166, 277, 0, 1190, 1187, 58, 166, 0, 278, 58,
      1189, 0, 85, 0, 112, 0, 0, 58, 139, 0, 139, 277, 0, 998, 995, 278, 58, 142, 0, 58, 139,
      0, 803, 85, 88, 0, 0, 58, 139, 0, 139, 277, 0, 998, 995, 278, 58, 142, 0, 58, 139, 0,
      85, 0, 112, 115, 0, 139, 0, 58, 1189, 0, 58, 139, 0, 85, 88, 0, 139, 0, 58, 1189, 0,
      58, 139, 0]),
  ([8, 4, 6, 6, 6, 4, 4], [34, 37, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 0, 64, 139, 0, 58, 61, 0,
      166, 0, 688, 1378, 1381, 0, 166, 688, 0, 139, 142, 0, 277, 280, 304, 0, 166, 0, 688, 1378, 1381,
      0, 166, 688, 0, 998, 995, 0, 58, 61, 0, 166, 0, 688, 1378, 1381, 0, 166, 688, 0, 277, 280,
      304, 0, 166, 0, 688, 1378, 1381, 0, 166, 688, 0, 305, 281, 278, 58, 304, 0, 58, 304, 0, 64,
      142, 0, 58, 304, 0, 64, 139, 0, 58, 304, 0, 112, 0, 0, 58, 61, 0, 166, 0, 688, 1378,
      1381, 0, 166, 688, 0, 277, 280, 304, 0, 166, 0, 688, 1378, 1381, 0, 166, 688, 0, 305, 281, 278,
      58, 304, 0, 58, 304, 0, 803, 88, 0, 0, 64, 139, 0, 58, 61, 0, 166, 0, 856, 1378, 1381,
      0, 166, 856, 0, 139, 142, 0, 277, 280, 304, 0, 166, 0, 856, 1378, 1381, 0, 166, 856, 0, 998,
      995, 0, 58, 61, 0, 166, 0, 856, 1378, 1381, 0, 166, 856, 0, 277, 280, 304, 0, 166, 0, 856,
      1378, 1381, 0, 166, 856, 0, 305, 281, 278, 58, 304, 0, 58, 304, 0, 64, 142, 0, 58, 304, 0,
      64, 139, 0, 58, 304, 0, 85, 88, 0, 0, 58, 61, 0, 166, 0, 1045, 1378, 1381, 0, 166, 1045,
      0, 277, 280, 304, 0, 166, 0, 1045, 1378, 1381, 0, 166, 1045, 0, 305, 281, 278, 58, 304, 0, 58,
      304, 0, 85, 0, 112, 0, 0, 58, 61, 0, 166, 0, 1045, 1378, 1381, 0, 166, 1045, 0, 277, 280,
      304, 0, 166, 0, 1045, 1378, 1381, 0, 166, 1045, 0, 305, 281, 278, 58, 304, 0, 58, 304, 0, 803,
      85, 88, 0, 0, 58, 61, 0, 166, 0, 1045, 1378, 1381, 0, 166, 1045, 0, 277, 280, 304, 0, 166,
      0, 1045, 1378, 1381, 0, 166, 1045, 0, 305, 281, 278, 58, 304, 0, 58, 304, 0, 85, 88, 112, 0,
      85, 88, 112, 0]),
  ([8, 4, 6, 7, 4, 5, 4], [36]),
  ([8, 4, 6, 7, 5, 4, 4], [36]),
  ([8, 4, 7, 4, 6, 5, 4], [33]),
  ([8, 4, 7, 5, 5, 5, 4], [33]),
  ([8, 4, 7, 5, 6, 4, 4], [33]),
  ([8, 4, 7, 6, 4, 5, 4], [33]),
  ([8, 4, 7, 6, 5, 4, 4], [33]),
  ([8, 4, 7, 7, 4, 4, 4], [33]),
  ([8, 4, 8, 4, 5, 5, 4], [33]),
  ([8, 4, 8, 4, 6, 4, 4], [33]),
  ([8, 4, 8, 5, 4, 5, 4], [33]),
  ([8, 4, 8, 5, 5, 4, 4], [33]),
  ([8, 4, 8, 6, 4, 4, 4], [33])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders47_valid : (orders47.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders48 : List (List ℕ × List ℕ) := [
  ([8, 5, 4, 6, 6, 5, 4], [37, 40, 0, 0, 112, 0, 64, 139, 0, 61, 64, 0, 85, 166, 0, 61, 112, 0, 61, 64, 0,
      85, 166, 0, 112, 0, 139, 0, 0, 85, 166, 0, 85, 166, 0, 166, 304, 0, 1193, 1190, 305, 85,
      1192, 0, 998, 112, 115, 0, 0, 85, 166, 0, 85, 166, 0, 166, 304, 0, 1193, 1190, 305, 85, 1192,
      0, 112, 0, 64, 139, 0, 61, 64, 0, 166, 304, 0, 61, 112, 0, 61, 64, 0, 166, 304, 0,
      0, 64, 139, 0, 61, 64, 0, 85, 166, 0, 139, 0, 0, 85, 166, 0, 85, 166, 0, 166, 304,
      0, 1193, 1190, 305, 85, 1192, 0, 998, 64, 139, 0, 61, 64, 0, 166, 304, 0, 64, 139, 0, 64,
      67, 0, 1193, 0, 61, 64, 0, 85, 166, 0, 0, 85, 166, 0, 85, 166, 0, 166, 304, 0, 1193,
      1190, 305, 85, 1192, 0, 61, 64, 0, 166, 304, 0, 64, 67, 0, 1193, 61, 67, 0, 1190, 61, 64,
      0, 305, 61, 64, 0, 85, 1192, 0, 64, 0, 998, 61, 64, 0, 305, 64, 139, 0, 61, 64, 0,
      85, 1192, 0, 0, 61, 112, 0, 61, 64, 0, 85, 166, 0, 112, 115, 0, 0, 85, 166, 0, 85,
      166, 0, 166, 304, 0, 1193, 1190, 305, 85, 1192, 0, 61, 112, 0, 61, 64, 0, 166, 304, 0, 0,
      61, 64, 0, 85, 166, 0, 0, 85, 166, 0, 85, 166, 0, 166, 304, 0, 1193, 1190, 305, 85, 1192,
      0, 61, 64, 0, 166, 304, 0, 64, 67, 0, 1193, 61, 67, 0, 1190, 61, 64, 0, 305, 61, 64,
      0, 85, 1192, 0, 61, 115, 0, 61, 67, 0, 1190, 61, 112, 0, 61, 64, 0, 305, 61, 112, 0,
      61, 64, 0, 85, 1192, 0, 112, 0, 64, 0, 998, 61, 64, 0, 305, 61, 112, 0, 61, 64, 0,
      305, 112, 0, 64, 139, 0, 61, 64, 0, 85, 1192, 0, 61, 112, 0, 61, 64, 0, 85, 1192, 0]),
  ([8, 5, 4, 7, 5, 5, 4], [36]),
  ([8, 5, 4, 7, 6, 4, 4], [36]),
  ([8, 5, 5, 5, 6, 5, 4], [40, 0, 0, 0, 64, 88, 0, 58, 112, 0, 88, 112, 0, 85, 88, 112, 0, 64, 112, 0, 61,
      64, 112, 0, 64, 88, 0, 58, 64, 88, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112,
      0, 58, 64, 88, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 64, 88, 0, 58, 112, 0, 64,
      88, 0, 58, 112, 0, 0, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 112,
      139, 0, 112, 115, 0, 1193, 88, 139, 0, 88, 91, 0, 1193, 0, 85, 88, 112, 0, 85, 88, 112,
      0, 112, 115, 0, 1193, 88, 91, 0, 1193, 85, 91, 115, 0, 85, 88, 112, 0, 85, 88, 112, 0,
      88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 0, 64, 112, 0, 61, 64, 112,
      0, 112, 139, 0, 112, 115, 0, 1193, 64, 112, 0, 61, 64, 112, 0, 64, 139, 0, 64, 67, 0,
      1193, 0, 61, 64, 112, 0, 112, 115, 0, 1193, 61, 64, 112, 0, 64, 67, 0, 1193, 61, 67, 115,
      0, 61, 64, 112, 0, 61, 64, 112, 0, 64, 112, 0, 61, 64, 112, 0, 64, 112, 0, 61, 64,
      112, 0, 0, 64, 88, 0, 58, 64, 88, 0, 88, 139, 0, 88, 91, 0, 1193, 64, 139, 0, 64,
      67, 0, 1193, 64, 88, 0, 58, 64, 88, 0, 0, 58, 64, 88, 0, 88, 91, 0, 1193, 64, 67,
      0, 1193, 58, 64, 88, 0, 58, 67, 91, 0, 58, 64, 88, 0, 58, 64, 88, 0, 64, 88, 0,
      58, 64, 88, 0, 64, 88, 0, 58, 64, 88, 0, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61,
      64, 112, 0, 58, 64, 88, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 0, 85, 88, 112, 0,
      85, 88, 112, 0, 112, 115, 0, 1193, 88, 91, 0, 1193, 85, 91, 115, 0, 85, 88, 112, 0, 85,
      88, 112, 0, 0, 61, 64, 112, 0, 112, 115, 0, 1193, 61, 64, 112, 0, 64, 67, 0, 1193, 61,
      67, 115, 0, 61, 64, 112, 0, 61, 64, 112, 0, 0, 58, 64, 88, 0, 88, 91, 0, 1193, 64,
      67, 0, 1193, 58, 64, 88, 0, 58, 67, 91, 0, 58, 64, 88, 0, 58, 64, 88, 0, 0, 58,
      115, 0, 85, 91, 115, 0, 61, 67, 115, 0, 58, 67, 91, 0, 58, 115, 0, 58, 61, 85, 0,
      58, 115, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 61,
      85, 0, 58, 112, 0, 58, 112, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58,
      64, 88, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 0, 64, 88, 0, 58, 112, 0, 88, 112,
      0, 85, 88, 112, 0, 64, 112, 0, 61, 64, 112, 0, 64, 88, 0, 58, 64, 88, 0, 0, 58,
      112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58, 112, 0,
      58, 112, 0, 64, 88, 0, 58, 112, 0, 64, 88, 0, 58, 112, 0, 0, 64, 88, 0, 58, 112,
      0, 88, 112, 0, 85, 88, 112, 0, 64, 112, 0, 61, 64, 112, 0, 64, 88, 0, 58, 64, 88,
      0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 115, 0, 58,
      112, 0, 58, 112, 0, 64, 88, 0, 58, 112, 0, 64, 88, 0, 58, 112, 0, 31, 34, 0, 0,
      0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 115, 0, 58, 112,
      0, 58, 112, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 115, 0, 1193, 88, 91, 0, 1193,
      85, 91, 115, 0, 85, 88, 112, 0, 85, 88, 112, 0, 0, 61, 64, 112, 0, 112, 115, 0, 1193,
      61, 64, 112, 0, 64, 67, 0, 1193, 61, 67, 115, 0, 61, 64, 112, 0, 61, 64, 112, 0, 0,
      58, 64, 88, 0, 88, 91, 0, 1193, 64, 67, 0, 1193, 58, 64, 88, 0, 58, 67, 91, 0, 58,
      64, 88, 0, 58, 64, 88, 0, 0, 58, 115, 0, 85, 91, 115, 0, 61, 67, 115, 0, 58, 67,
      91, 0, 58, 115, 0, 58, 61, 85, 0, 58, 115, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61,
      64, 112, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58, 112, 0, 58, 112, 0, 0, 58, 112, 0,
      85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders48_valid : (orders48.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders49 : List (List ℕ × List ℕ) := [
  ([8, 5, 5, 6, 5, 5, 4], [37, 0, 0, 0, 61, 85, 0, 58, 139, 0, 85, 112, 0, 85, 139, 0, 61, 112, 0, 61, 139,
      0, 0, 58, 139, 0, 85, 139, 0, 61, 139, 0, 58, 139, 0, 58, 61, 85, 0, 58, 61, 85,
      0, 58, 139, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0,
      58, 139, 0, 0, 85, 112, 0, 85, 139, 0, 85, 112, 0, 85, 139, 0, 112, 115, 0, 139, 0,
      1190, 998, 0, 85, 139, 0, 85, 139, 0, 139, 0, 1190, 998, 88, 91, 139, 0, 85, 91, 0, 1190,
      85, 88, 0, 998, 85, 139, 0, 85, 115, 0, 85, 91, 0, 1190, 85, 112, 0, 85, 88, 0, 998,
      85, 112, 0, 85, 139, 0, 0, 61, 112, 0, 61, 139, 0, 112, 115, 0, 139, 0, 1190, 998, 61,
      112, 0, 61, 139, 0, 0, 61, 139, 0, 139, 0, 1190, 998, 61, 139, 0, 64, 67, 139, 0, 61,
      67, 0, 1190, 61, 64, 0, 998, 61, 139, 0, 61, 115, 0, 61, 67, 0, 1190, 61, 112, 0, 61,
      64, 0, 998, 61, 112, 0, 61, 139, 0, 0, 0, 58, 139, 0, 85, 139, 0, 61, 139, 0, 58,
      139, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 139, 0, 0, 85, 139, 0, 85, 139, 0, 139,
      0, 1190, 998, 88, 91, 139, 0, 85, 91, 0, 1190, 85, 88, 0, 998, 85, 139, 0, 0, 61, 139,
      0, 139, 0, 1190, 998, 61, 139, 0, 64, 67, 139, 0, 61, 67, 0, 1190, 61, 64, 0, 998, 61,
      139, 0, 0, 58, 139, 0, 88, 91, 139, 0, 64, 67, 139, 0, 58, 139, 0, 58, 67, 91, 0,
      58, 64, 88, 0, 58, 139, 0, 0, 58, 61, 85, 0, 85, 91, 0, 1190, 61, 67, 0, 1190, 58,
      67, 91, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 0, 58, 61, 85, 0, 85,
      88, 0, 998, 61, 64, 0, 998, 58, 64, 88, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61,
      85, 0, 0, 58, 139, 0, 85, 139, 0, 61, 139, 0, 58, 139, 0, 58, 61, 85, 0, 58, 61,
      85, 0, 58, 139, 0, 0, 61, 85, 0, 58, 61, 85, 0, 85, 115, 0, 85, 91, 0, 1190, 61,
      115, 0, 61, 67, 0, 1190, 0, 58, 61, 85, 0, 85, 91, 0, 1190, 61, 67, 0, 1190, 58, 67,
      91, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0,
      61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 0, 61, 85, 0, 58, 61, 85,
      0, 85, 112, 0, 85, 88, 0, 998, 61, 112, 0, 61, 64, 0, 998, 0, 58, 61, 85, 0, 85,
      88, 0, 998, 61, 64, 0, 998, 58, 64, 88, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61,
      85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61,
      85, 0, 0, 61, 85, 0, 58, 139, 0, 85, 112, 0, 85, 139, 0, 61, 112, 0, 61, 139, 0,
      0, 58, 139, 0, 85, 139, 0, 61, 139, 0, 58, 139, 0, 58, 61, 85, 0, 58, 61, 85, 0,
      58, 139, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58,
      139, 0, 31, 34, 0, 0, 0, 58, 139, 0, 85, 139, 0, 61, 139, 0, 58, 139, 0, 58, 61,
      85, 0, 58, 61, 85, 0, 58, 139, 0, 0, 85, 139, 0, 85, 139, 0, 139, 0, 1190, 998, 88,
      91, 139, 0, 85, 91, 0, 1190, 85, 88, 0, 998, 85, 139, 0, 0, 61, 139, 0, 139, 0, 1190,
      998, 61, 139, 0, 64, 67, 139, 0, 61, 67, 0, 1190, 61, 64, 0, 998, 61, 139, 0, 0, 58,
      139, 0, 88, 91, 139, 0, 64, 67, 139, 0, 58, 139, 0, 58, 67, 91, 0, 58, 64, 88, 0,
      58, 139, 0, 0, 58, 61, 85, 0, 85, 91, 0, 1190, 61, 67, 0, 1190, 58, 67, 91, 0, 58,
      61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 0, 58, 61, 85, 0, 85, 88, 0, 998, 61,
      64, 0, 998, 58, 64, 88, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 0, 58,
      139, 0, 85, 139, 0, 61, 139, 0, 58, 139, 0, 58, 61, 85, 0, 58, 61, 85, 0, 58, 139,
      0]),
  ([8, 5, 5, 6, 6, 4, 4], [37, 40, 0, 0, 112, 0, 64, 88, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 112,
      0, 88, 0, 998, 85, 88, 0, 305, 85, 112, 0, 85, 88, 0, 305, 112, 0, 64, 0, 998, 61,
      64, 0, 305, 61, 112, 0, 61, 64, 0, 305, 0, 64, 88, 0, 58, 61, 85, 0, 88, 0, 998,
      85, 88, 0, 305, 64, 0, 998, 61, 64, 0, 305, 64, 88, 0, 58, 64, 88, 0, 0, 58, 61,
      85, 0, 85, 88, 0, 305, 61, 64, 0, 305, 58, 64, 88, 0, 58, 61, 85, 0, 58, 61, 85,
      0, 58, 61, 85, 0, 64, 88, 0, 58, 61, 85, 0, 64, 88, 0, 58, 61, 85, 0, 0, 61,
      85, 0, 58, 61, 85, 0, 85, 112, 0, 85, 88, 0, 305, 61, 112, 0, 61, 64, 0, 305, 0,
      58, 61, 85, 0, 85, 88, 0, 305, 61, 64, 0, 305, 58, 64, 88, 0, 58, 61, 85, 0, 58,
      61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0,
      61, 85, 0, 58, 61, 85, 0, 112, 0, 64, 88, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61,
      85, 0, 112, 0, 64, 88, 0, 58, 61, 85, 0, 61, 85, 0, 58, 61, 85, 0]),
  ([8, 5, 5, 7, 4, 5, 4], [36]),
  ([8, 5, 5, 7, 5, 4, 4], [36]),
  ([8, 5, 6, 4, 6, 5, 4], [34, 40, 0, 0, 88, 0, 64, 139, 0, 58, 64, 0, 112, 166, 0, 58, 88, 0, 58, 64, 0,
      112, 166, 0, 88, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 1193, 166, 280, 0, 1187, 281, 112,
      1186, 0, 995, 88, 91, 0, 0, 112, 166, 0, 112, 166, 0, 1193, 166, 280, 0, 1187, 281, 112, 1186,
      0, 0, 64, 139, 0, 58, 64, 0, 112, 166, 0, 139, 0, 0, 112, 166, 0, 112, 166, 0, 1193,
      166, 280, 0, 1187, 281, 112, 1186, 0, 995, 64, 139, 0, 64, 67, 0, 1193, 64, 139, 0, 58, 64,
      0, 166, 280, 0, 0, 58, 64, 0, 112, 166, 0, 0, 112, 166, 0, 112, 166, 0, 1193, 166, 280,
      0, 1187, 281, 112, 1186, 0, 64, 67, 0, 1193, 58, 64, 0, 166, 280, 0, 58, 67, 0, 1187, 58,
      64, 0, 281, 58, 64, 0, 112, 1186, 0, 64, 0, 995, 58, 64, 0, 281, 64, 139, 0, 58, 64,
      0, 112, 1186, 0, 88, 0, 64, 139, 0, 58, 64, 0, 166, 280, 0, 58, 88, 0, 58, 64, 0,
      166, 280, 0, 0, 58, 88, 0, 58, 64, 0, 112, 166, 0, 88, 91, 0, 0, 112, 166, 0, 112,
      166, 0, 1193, 166, 280, 0, 1187, 281, 112, 1186, 0, 0, 58, 64, 0, 112, 166, 0, 0, 112, 166,
      0, 112, 166, 0, 1193, 166, 280, 0, 1187, 281, 112, 1186, 0, 64, 67, 0, 1193, 58, 64, 0, 166,
      280, 0, 58, 67, 0, 1187, 58, 64, 0, 281, 58, 64, 0, 112, 1186, 0, 58, 88, 0, 58, 64,
      0, 166, 280, 0, 58, 91, 0, 58, 67, 0, 1187, 58, 88, 0, 58, 64, 0, 281, 58, 88, 0,
      58, 64, 0, 112, 1186, 0, 88, 0, 64, 0, 995, 58, 64, 0, 281, 58, 88, 0, 58, 64, 0,
      281, 88, 0, 64, 139, 0, 58, 64, 0, 112, 1186, 0, 58, 88, 0, 58, 64, 0, 112, 1186, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders49_valid : (orders49.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders50 : List (List ℕ × List ℕ) := [
  ([8, 5, 6, 5, 5, 5, 4], [34, 0, 0, 0, 58, 85, 0, 58, 112, 0, 85, 88, 0, 112, 115, 139, 0, 0, 58, 112, 0,
      112, 115, 139, 0, 61, 139, 0, 58, 139, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 58, 88,
      0, 58, 139, 0, 58, 85, 0, 58, 115, 0, 58, 85, 0, 58, 112, 0, 58, 85, 0, 58, 112,
      0, 0, 85, 88, 0, 112, 115, 139, 0, 85, 88, 0, 112, 115, 139, 0, 0, 112, 115, 139, 0,
      112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1187, 995, 115, 0, 1187, 803, 112, 0, 995, 803, 112,
      115, 139, 0, 88, 91, 0, 139, 0, 1187, 995, 85, 91, 0, 115, 0, 1187, 803, 85, 88, 0, 112,
      0, 995, 803, 85, 88, 0, 112, 115, 139, 0, 0, 0, 58, 112, 0, 112, 115, 139, 0, 61, 139,
      0, 58, 139, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 0, 112, 115, 139, 0, 112, 115, 139,
      0, 112, 115, 139, 0, 139, 0, 1187, 995, 115, 0, 1187, 803, 112, 0, 995, 803, 112, 115, 139, 0,
      0, 61, 139, 0, 112, 115, 139, 0, 61, 139, 0, 64, 67, 139, 0, 61, 67, 115, 0, 61, 64,
      112, 0, 61, 139, 0, 0, 58, 139, 0, 139, 0, 1187, 995, 64, 67, 139, 0, 58, 139, 0, 58,
      67, 0, 1187, 58, 64, 0, 995, 58, 139, 0, 0, 58, 115, 0, 115, 0, 1187, 803, 61, 67, 115,
      0, 58, 67, 0, 1187, 58, 115, 0, 58, 61, 0, 803, 58, 115, 0, 0, 58, 112, 0, 112, 0,
      995, 803, 61, 64, 112, 0, 58, 64, 0, 995, 58, 61, 0, 803, 58, 112, 0, 58, 112, 0, 0,
      58, 112, 0, 112, 115, 139, 0, 61, 139, 0, 58, 139, 0, 58, 115, 0, 58, 112, 0, 58, 112,
      0, 0, 58, 88, 0, 58, 139, 0, 88, 91, 0, 139, 0, 1187, 995, 0, 58, 139, 0, 139, 0,
      1187, 995, 64, 67, 139, 0, 58, 139, 0, 58, 67, 0, 1187, 58, 64, 0, 995, 58, 139, 0, 58,
      88, 0, 58, 139, 0, 58, 91, 0, 58, 67, 0, 1187, 58, 88, 0, 58, 64, 0, 995, 58, 88,
      0, 58, 139, 0, 0, 58, 85, 0, 58, 115, 0, 85, 91, 0, 115, 0, 1187, 803, 0, 58, 115,
      0, 115, 0, 1187, 803, 61, 67, 115, 0, 58, 67, 0, 1187, 58, 115, 0, 58, 61, 0, 803, 58,
      115, 0, 58, 91, 0, 58, 67, 0, 1187, 58, 85, 0, 58, 115, 0, 58, 85, 0, 58, 61, 0,
      803, 58, 85, 0, 58, 115, 0, 0, 58, 85, 0, 58, 112, 0, 85, 88, 0, 112, 0, 995, 803,
      0, 58, 112, 0, 112, 0, 995, 803, 61, 64, 112, 0, 58, 64, 0, 995, 58, 61, 0, 803, 58,
      112, 0, 58, 112, 0, 58, 88, 0, 58, 64, 0, 995, 58, 85, 0, 58, 61, 0, 803, 58, 85,
      0, 58, 112, 0, 58, 85, 0, 58, 112, 0, 0, 58, 85, 0, 58, 112, 0, 85, 88, 0, 112,
      115, 139, 0, 0, 58, 112, 0, 112, 115, 139, 0, 61, 139, 0, 58, 139, 0, 58, 115, 0, 58,
      112, 0, 58, 112, 0, 58, 88, 0, 58, 139, 0, 58, 85, 0, 58, 115, 0, 58, 85, 0, 58,
      112, 0, 58, 85, 0, 58, 112, 0, 31, 34, 0, 0, 0, 58, 112, 0, 112, 115, 139, 0, 61,
      139, 0, 58, 139, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 0, 112, 115, 139, 0, 112, 115,
      139, 0, 112, 115, 139, 0, 139, 0, 1187, 995, 115, 0, 1187, 803, 112, 0, 995, 803, 112, 115, 139,
      0, 0, 61, 139, 0, 112, 115, 139, 0, 61, 139, 0, 64, 67, 139, 0, 61, 67, 115, 0, 61,
      64, 112, 0, 61, 139, 0, 0, 58, 139, 0, 139, 0, 1187, 995, 64, 67, 139, 0, 58, 139, 0,
      58, 67, 0, 1187, 58, 64, 0, 995, 58, 139, 0, 0, 58, 115, 0, 115, 0, 1187, 803, 61, 67,
      115, 0, 58, 67, 0, 1187, 58, 115, 0, 58, 61, 0, 803, 58, 115, 0, 0, 58, 112, 0, 112,
      0, 995, 803, 61, 64, 112, 0, 58, 64, 0, 995, 58, 61, 0, 803, 58, 112, 0, 58, 112, 0,
      0, 58, 112, 0, 112, 115, 139, 0, 61, 139, 0, 58, 139, 0, 58, 115, 0, 58, 112, 0, 58,
      112, 0]),
  ([8, 5, 6, 5, 6, 4, 4], [34, 40, 0, 0, 88, 0, 64, 112, 0, 58, 112, 0, 58, 85, 0, 58, 112, 0, 88, 0, 112,
      0, 995, 112, 0, 281, 803, 85, 88, 0, 112, 0, 281, 803, 0, 64, 112, 0, 58, 112, 0, 112,
      0, 995, 112, 0, 281, 803, 64, 112, 0, 61, 64, 112, 0, 64, 0, 995, 58, 64, 0, 281, 0,
      58, 112, 0, 112, 0, 281, 803, 61, 64, 112, 0, 58, 64, 0, 281, 58, 61, 0, 803, 58, 112,
      0, 58, 112, 0, 64, 112, 0, 58, 112, 0, 64, 112, 0, 58, 112, 0, 88, 0, 64, 0, 995,
      58, 64, 0, 281, 58, 88, 0, 58, 64, 0, 281, 0, 58, 85, 0, 58, 112, 0, 85, 88, 0,
      112, 0, 281, 803, 0, 58, 112, 0, 112, 0, 281, 803, 61, 64, 112, 0, 58, 64, 0, 281, 58,
      61, 0, 803, 58, 112, 0, 58, 112, 0, 58, 88, 0, 58, 64, 0, 281, 58, 85, 0, 58, 61,
      0, 803, 58, 85, 0, 58, 112, 0, 58, 85, 0, 58, 112, 0, 88, 0, 64, 112, 0, 58, 112,
      0, 58, 85, 0, 58, 112, 0, 88, 0, 64, 112, 0, 58, 112, 0, 58, 85, 0, 58, 112, 0]),
  ([8, 5, 6, 6, 4, 5, 4], [34, 37, 0, 0, 85, 0, 61, 115, 0, 58, 61, 0, 139, 166, 0, 278, 58, 85, 0, 58, 61,
      0, 139, 166, 0, 278, 85, 0, 115, 0, 0, 139, 166, 0, 139, 142, 0, 1378, 1381, 0, 469, 1378,
      1381, 0, 469, 691, 0, 469, 331, 0, 469, 331, 0, 139, 277, 0, 1190, 1187, 166, 277, 0, 278, 139,
      277, 0, 803, 85, 91, 0, 0, 139, 166, 0, 139, 142, 0, 1378, 1381, 0, 469, 1378, 1381, 0, 469,
      859, 0, 469, 331, 0, 469, 331, 0, 139, 277, 0, 1190, 1187, 166, 277, 0, 278, 139, 277, 0, 0,
      61, 115, 0, 58, 61, 0, 139, 166, 0, 139, 142, 0, 250, 307, 0, 826, 1378, 1381, 0, 115, 0,
      0, 139, 166, 0, 139, 142, 0, 1378, 1381, 0, 637, 1378, 1381, 0, 637, 691, 0, 499, 331, 3874, 0,
      637, 331, 0, 139, 277, 0, 1190, 1187, 166, 277, 0, 278, 139, 277, 0, 803, 61, 115, 0, 61, 67,
      0, 1190, 0, 58, 61, 0, 139, 166, 0, 139, 142, 0, 250, 1381, 0, 826, 1378, 1381, 0, 0, 139,
      166, 0, 139, 142, 0, 1378, 1381, 0, 826, 1378, 1381, 0, 826, 691, 0, 826, 331, 0, 637, 331, 0,
      139, 277, 0, 1190, 1187, 166, 277, 0, 278, 139, 277, 0, 61, 67, 0, 1190, 58, 67, 0, 1187, 58,
      61, 0, 166, 277, 0, 58, 61, 0, 278, 58, 61, 0, 139, 277, 0, 61, 115, 0, 58, 61, 0,
      166, 277, 0, 61, 0, 803, 58, 61, 0, 278, 61, 115, 0, 58, 61, 0, 139, 277, 0, 0, 58,
      85, 0, 58, 61, 0, 139, 166, 0, 278, 85, 91, 0, 0, 139, 166, 0, 139, 142, 0, 1378, 1381,
      0, 826, 1378, 1381, 0, 826, 859, 0, 826, 331, 0, 469, 331, 0, 139, 277, 0, 1190, 1187, 166, 277,
      0, 278, 139, 277, 0, 0, 58, 61, 0, 139, 166, 0, 139, 142, 0, 250, 1381, 0, 826, 1378, 1381,
      0, 0, 139, 166, 0, 139, 142, 0, 1378, 1381, 0, 826, 1378, 1381, 0, 826, 859, 0, 826, 331, 0,
      637, 331, 0, 139, 277, 0, 1190, 1187, 166, 277, 0, 278, 139, 277, 0, 61, 67, 0, 1190, 58, 67,
      0, 1187, 58, 61, 0, 166, 277, 0, 58, 61, 0, 278, 58, 61, 0, 139, 277, 0, 58, 91, 0,
      58, 67, 0, 1187, 58, 85, 0, 58, 61, 0, 166, 277, 0, 58, 85, 0, 58, 61, 0, 278, 58,
      85, 0, 58, 61, 0, 139, 277, 0, 85, 0, 61, 115, 0, 58, 61, 0, 166, 277, 0, 58, 85,
      0, 58, 61, 0, 166, 277, 0, 85, 0, 61, 0, 803, 58, 61, 0, 278, 58, 85, 0, 58, 61,
      0, 278, 85, 0, 61, 115, 0, 58, 61, 0, 139, 277, 0, 58, 85, 0, 58, 61, 0, 139, 277,
      0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders50_valid : (orders50.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders51 : List (List ℕ × List ℕ) := [
  ([8, 5, 6, 6, 5, 4, 4], [34, 37, 0, 0, 85, 0, 61, 112, 0, 58, 61, 0, 139, 142, 0, 278, 58, 85, 0, 58, 61,
      0, 139, 142, 0, 278, 85, 0, 112, 0, 0, 139, 142, 0, 166, 0, 1378, 1381, 0, 469, 1378, 1381,
      0, 469, 688, 0, 469, 331, 0, 469, 331, 0, 166, 1186, 0, 469, 688, 0, 469, 331, 0, 469, 331,
      0, 139, 277, 0, 998, 995, 278, 142, 277, 0, 139, 277, 0, 803, 85, 88, 0, 0, 139, 142, 0,
      166, 0, 1378, 1381, 0, 469, 1378, 1381, 0, 469, 856, 0, 469, 331, 0, 469, 331, 0, 166, 1186, 0,
      469, 856, 0, 469, 331, 0, 469, 331, 0, 139, 277, 0, 998, 995, 278, 142, 277, 0, 139, 277, 0,
      0, 61, 112, 0, 58, 61, 0, 139, 142, 0, 166, 0, 250, 304, 0, 826, 1378, 1381, 0, 166, 250,
      0, 112, 0, 0, 139, 142, 0, 166, 0, 1378, 1381, 0, 637, 1378, 1381, 0, 637, 688, 0, 496, 331,
      3874, 0, 637, 331, 0, 166, 1186, 0, 637, 688, 0, 496, 331, 3874, 0, 637, 331, 0, 139, 277, 0,
      998, 995, 278, 142, 277, 0, 139, 277, 0, 803, 61, 112, 0, 61, 64, 0, 998, 0, 58, 61, 0,
      139, 142, 0, 166, 0, 250, 1381, 0, 826, 1378, 1381, 0, 166, 250, 0, 0, 139, 142, 0, 166, 0,
      1378, 1381, 0, 826, 1378, 1381, 0, 826, 688, 0, 826, 331, 0, 637, 331, 0, 166, 1186, 0, 826, 688,
      0, 826, 331, 0, 637, 331, 0, 139, 277, 0, 998, 995, 278, 142, 277, 0, 139, 277, 0, 61, 64,
      0, 998, 58, 64, 0, 995, 58, 61, 0, 278, 58, 61, 0, 142, 277, 0, 58, 61, 0, 139, 277,
      0, 61, 0, 803, 58, 61, 0, 278, 61, 112, 0, 58, 61, 0, 142, 277, 0, 61, 112, 0, 58,
      61, 0, 139, 277, 0, 0, 58, 85, 0, 58, 61, 0, 139, 142, 0, 278, 85, 88, 0, 0, 139,
      142, 0, 166, 0, 1378, 1381, 0, 826, 1378, 1381, 0, 826, 856, 0, 826, 331, 0, 469, 331, 0, 166,
      1186, 0, 826, 856, 0, 826, 331, 0, 469, 331, 0, 139, 277, 0, 998, 995, 278, 142, 277, 0, 139,
      277, 0, 0, 58, 61, 0, 139, 142, 0, 166, 0, 250, 1381, 0, 826, 1378, 1381, 0, 166, 250, 0,
      0, 139, 142, 0, 166, 0, 1378, 1381, 0, 826, 1378, 1381, 0, 826, 856, 0, 826, 331, 0, 637, 331,
      0, 166, 1186, 0, 826, 856, 0, 826, 331, 0, 637, 331, 0, 139, 277, 0, 998, 995, 278, 142, 277,
      0, 139, 277, 0, 61, 64, 0, 998, 58, 64, 0, 995, 58, 61, 0, 278, 58, 61, 0, 142, 277,
      0, 58, 61, 0, 139, 277, 0, 58, 88, 0, 58, 64, 0, 995, 58, 85, 0, 58, 61, 0, 278,
      58, 85, 0, 58, 61, 0, 142, 277, 0, 58, 85, 0, 58, 61, 0, 139, 277, 0, 85, 0, 61,
      0, 803, 58, 61, 0, 278, 58, 85, 0, 58, 61, 0, 278, 85, 0, 61, 112, 0, 58, 61, 0,
      142, 277, 0, 58, 85, 0, 58, 61, 0, 142, 277, 0, 85, 0, 61, 112, 0, 58, 61, 0, 139,
      277, 0, 58, 85, 0, 58, 61, 0, 139, 277, 0]),
  ([8, 5, 6, 7, 4, 4, 4], [36]),
  ([8, 5, 7, 4, 5, 5, 4], [33]),
  ([8, 5, 7, 4, 6, 4, 4], [33]),
  ([8, 5, 7, 5, 4, 5, 4], [33]),
  ([8, 5, 7, 5, 5, 4, 4], [33]),
  ([8, 5, 7, 6, 4, 4, 4], [33]),
  ([8, 5, 8, 4, 4, 5, 4], [33]),
  ([8, 5, 8, 4, 5, 4, 4], [33]),
  ([8, 5, 8, 5, 4, 4, 4], [33]),
  ([8, 6, 4, 5, 6, 5, 4], [31, 40, 0, 0, 64, 0, 112, 139, 0, 112, 115, 0, 88, 166, 0, 61, 64, 0, 112, 115, 0,
      88, 166, 0, 0, 112, 139, 0, 112, 115, 0, 88, 166, 0, 112, 139, 0, 112, 115, 0, 1193, 112,
      139, 0, 112, 115, 0, 166, 256, 0, 139, 0, 0, 88, 166, 0, 1193, 166, 256, 0, 88, 166, 0,
      1184, 257, 88, 1183, 0, 992, 0, 112, 115, 0, 88, 166, 0, 112, 115, 0, 1193, 112, 115, 0, 166,
      256, 0, 0, 88, 166, 0, 1193, 166, 256, 0, 88, 166, 0, 1184, 257, 88, 1183, 0, 115, 0, 1184,
      800, 112, 0, 257, 800, 112, 115, 0, 88, 1183, 0, 112, 0, 992, 112, 0, 257, 800, 112, 139, 0,
      112, 115, 0, 88, 1183, 0, 64, 0, 112, 139, 0, 112, 115, 0, 166, 256, 0, 61, 64, 0, 112,
      115, 0, 166, 256, 0, 64, 0, 139, 0, 0, 88, 166, 0, 1193, 166, 256, 0, 88, 166, 0, 1184,
      257, 88, 1183, 0, 992, 64, 67, 0, 0, 88, 166, 0, 1193, 166, 256, 0, 88, 166, 0, 1184, 257,
      88, 1183, 0, 0, 61, 64, 0, 112, 115, 0, 88, 166, 0, 0, 112, 115, 0, 88, 166, 0, 112,
      115, 0, 1193, 112, 115, 0, 166, 256, 0, 0, 88, 166, 0, 1193, 166, 256, 0, 88, 166, 0, 1184,
      257, 88, 1183, 0, 115, 0, 1184, 800, 112, 0, 257, 800, 112, 115, 0, 88, 1183, 0, 61, 64, 0,
      112, 115, 0, 166, 256, 0, 64, 67, 0, 0, 88, 166, 0, 1193, 166, 256, 0, 88, 166, 0, 1184,
      257, 88, 1183, 0, 61, 67, 0, 115, 0, 1184, 800, 61, 64, 0, 112, 0, 257, 800, 61, 64, 0,
      112, 115, 0, 88, 1183, 0, 64, 0, 112, 0, 992, 112, 0, 257, 800, 61, 64, 0, 112, 0, 257,
      800, 64, 0, 112, 139, 0, 112, 115, 0, 88, 1183, 0, 61, 64, 0, 112, 115, 0, 88, 1183, 0]),
  ([8, 6, 4, 6, 5, 5, 4], [31, 37, 0, 0, 61, 0, 112, 115, 0, 139, 0, 85, 166, 0, 85, 139, 0, 61, 64, 0, 139,
      0, 85, 166, 0, 85, 139, 0, 0, 112, 115, 0, 139, 0, 85, 166, 0, 85, 139, 0, 112, 115,
      0, 139, 0, 1190, 998, 112, 115, 0, 139, 0, 166, 253, 0, 139, 253, 0, 0, 139, 0, 85, 166,
      0, 85, 139, 0, 139, 0, 1190, 998, 139, 0, 166, 253, 0, 139, 253, 0, 139, 0, 1184, 992, 0,
      85, 166, 0, 1190, 166, 253, 0, 1184, 85, 166, 0, 254, 85, 1183, 0, 0, 85, 139, 0, 998, 139,
      253, 0, 992, 254, 85, 142, 0, 85, 139, 0, 139, 0, 85, 1183, 0, 85, 139, 0, 115, 0, 0,
      85, 166, 0, 1190, 166, 253, 0, 1184, 85, 166, 0, 254, 85, 1183, 0, 800, 112, 0, 0, 85, 139,
      0, 998, 139, 253, 0, 992, 254, 85, 142, 0, 85, 139, 0, 800, 112, 115, 0, 139, 0, 85, 1183,
      0, 85, 139, 0, 61, 0, 112, 115, 0, 139, 0, 166, 253, 0, 139, 253, 0, 61, 64, 0, 139,
      0, 166, 253, 0, 139, 253, 0, 0, 61, 64, 0, 139, 0, 85, 166, 0, 85, 139, 0, 0, 139,
      0, 85, 166, 0, 85, 139, 0, 139, 0, 1190, 998, 139, 0, 166, 253, 0, 139, 253, 0, 139, 0,
      1184, 992, 0, 85, 166, 0, 1190, 166, 253, 0, 1184, 85, 166, 0, 254, 85, 1183, 0, 0, 85, 139,
      0, 998, 139, 253, 0, 992, 254, 85, 142, 0, 85, 139, 0, 139, 0, 85, 1183, 0, 85, 139, 0,
      61, 64, 0, 139, 0, 166, 253, 0, 139, 253, 0, 64, 67, 0, 139, 0, 1184, 992, 61, 67, 0,
      0, 85, 166, 0, 1190, 166, 253, 0, 1184, 85, 166, 0, 254, 85, 1183, 0, 61, 64, 0, 0, 85,
      139, 0, 998, 139, 253, 0, 992, 254, 85, 142, 0, 85, 139, 0, 61, 64, 0, 139, 0, 85, 1183,
      0, 85, 139, 0, 61, 0, 115, 0, 0, 85, 166, 0, 1190, 166, 253, 0, 1184, 85, 166, 0, 254,
      85, 1183, 0, 800, 61, 67, 0, 0, 85, 166, 0, 1190, 166, 253, 0, 1184, 85, 166, 0, 254, 85,
      1183, 0, 61, 0, 112, 0, 0, 85, 139, 0, 998, 139, 253, 0, 992, 254, 85, 142, 0, 85, 139,
      0, 800, 61, 64, 0, 0, 85, 139, 0, 998, 139, 253, 0, 992, 254, 85, 142, 0, 85, 139, 0,
      61, 0, 112, 115, 0, 139, 0, 85, 1183, 0, 85, 139, 0, 61, 64, 0, 139, 0, 85, 1183, 0,
      85, 139, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders51_valid : (orders51.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders52 : List (List ℕ × List ℕ) := [
  ([8, 6, 4, 6, 6, 4, 4], [31, 37, 0, 0, 61, 64, 112, 0, 112, 0, 0, 88, 139, 0, 85, 88, 0, 166, 0, 496, 1375,
      1381, 0, 166, 496, 0, 998, 139, 142, 0, 253, 256, 304, 0, 166, 0, 496, 1375, 1381, 0, 166, 496,
      0, 992, 0, 85, 88, 0, 166, 0, 496, 1375, 1381, 0, 166, 496, 0, 305, 253, 256, 304, 0, 166,
      0, 496, 1375, 1381, 0, 166, 496, 0, 257, 254, 85, 256, 0, 85, 256, 0, 88, 142, 0, 85, 256,
      0, 88, 139, 0, 85, 256, 0, 112, 0, 0, 85, 88, 0, 166, 0, 496, 1375, 1381, 0, 166, 496,
      0, 305, 253, 256, 304, 0, 166, 0, 496, 1375, 1381, 0, 166, 496, 0, 257, 254, 85, 256, 0, 85,
      256, 0, 800, 61, 64, 112, 0, 64, 0, 0, 88, 139, 0, 85, 88, 0, 166, 0, 832, 1375, 1381,
      0, 166, 832, 0, 998, 139, 142, 0, 253, 256, 304, 0, 166, 0, 832, 1375, 1381, 0, 166, 832, 0,
      992, 0, 85, 88, 0, 166, 0, 832, 1375, 1381, 0, 166, 832, 0, 305, 253, 256, 304, 0, 166, 0,
      832, 1375, 1381, 0, 166, 832, 0, 257, 254, 85, 256, 0, 85, 256, 0, 88, 142, 0, 85, 256, 0,
      88, 139, 0, 85, 256, 0, 61, 64, 0, 0, 85, 88, 0, 166, 0, 1021, 1375, 1381, 0, 166, 1021,
      0, 305, 253, 256, 304, 0, 166, 0, 1021, 1375, 1381, 0, 166, 1021, 0, 257, 254, 85, 256, 0, 85,
      256, 0, 61, 0, 112, 0, 0, 85, 88, 0, 166, 0, 1021, 1375, 1381, 0, 166, 1021, 0, 305, 253,
      256, 304, 0, 166, 0, 1021, 1375, 1381, 0, 166, 1021, 0, 257, 254, 85, 256, 0, 85, 256, 0, 800,
      61, 64, 0, 0, 85, 88, 0, 166, 0, 1021, 1375, 1381, 0, 166, 1021, 0, 305, 253, 256, 304, 0,
      166, 0, 1021, 1375, 1381, 0, 166, 1021, 0, 257, 254, 85, 256, 0, 85, 256, 0, 61, 64, 112, 0,
      61, 64, 112, 0]),
  ([8, 6, 4, 7, 4, 5, 4], [36]),
  ([8, 6, 4, 7, 5, 4, 4], [36]),
  ([8, 6, 5, 4, 6, 5, 4], [31, 40, 0, 0, 64, 0, 88, 139, 0, 88, 91, 0, 112, 166, 0, 58, 64, 0, 88, 91, 0,
      112, 166, 0, 0, 88, 139, 0, 88, 91, 0, 112, 166, 0, 88, 139, 0, 88, 91, 0, 1193, 139,
      0, 0, 112, 166, 0, 1193, 112, 166, 0, 166, 256, 0, 1184, 257, 112, 1183, 0, 992, 88, 139, 0,
      88, 91, 0, 166, 256, 0, 0, 88, 91, 0, 112, 166, 0, 88, 91, 0, 1193, 0, 112, 166, 0,
      1193, 112, 166, 0, 166, 256, 0, 1184, 257, 112, 1183, 0, 88, 91, 0, 166, 256, 0, 91, 0, 1184,
      608, 88, 0, 257, 608, 88, 91, 0, 112, 1183, 0, 88, 0, 992, 88, 0, 257, 608, 88, 139, 0,
      88, 91, 0, 112, 1183, 0, 64, 0, 139, 0, 0, 112, 166, 0, 1193, 112, 166, 0, 166, 256, 0,
      1184, 257, 112, 1183, 0, 992, 64, 67, 0, 0, 112, 166, 0, 1193, 112, 166, 0, 166, 256, 0, 1184,
      257, 112, 1183, 0, 64, 0, 88, 139, 0, 88, 91, 0, 166, 256, 0, 58, 64, 0, 88, 91, 0,
      166, 256, 0, 0, 58, 64, 0, 88, 91, 0, 112, 166, 0, 0, 88, 91, 0, 112, 166, 0, 88,
      91, 0, 1193, 0, 112, 166, 0, 1193, 112, 166, 0, 166, 256, 0, 1184, 257, 112, 1183, 0, 88, 91,
      0, 166, 256, 0, 91, 0, 1184, 608, 88, 0, 257, 608, 88, 91, 0, 112, 1183, 0, 64, 67, 0,
      0, 112, 166, 0, 1193, 112, 166, 0, 166, 256, 0, 1184, 257, 112, 1183, 0, 58, 64, 0, 88, 91,
      0, 166, 256, 0, 58, 67, 0, 91, 0, 1184, 608, 58, 64, 0, 88, 0, 257, 608, 58, 64, 0,
      88, 91, 0, 112, 1183, 0, 64, 0, 88, 0, 992, 88, 0, 257, 608, 58, 64, 0, 88, 0, 257,
      608, 64, 0, 88, 139, 0, 88, 91, 0, 112, 1183, 0, 58, 64, 0, 88, 91, 0, 112, 1183, 0]),
  ([8, 6, 5, 5, 5, 5, 4], [31, 0, 0, 0, 58, 61, 0, 85, 139, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0,
      88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 61, 64, 0, 112, 115, 139,
      0, 58, 64, 0, 88, 91, 139, 0, 58, 61, 0, 85, 91, 115, 0, 58, 61, 0, 85, 88, 112,
      0, 58, 61, 0, 85, 139, 0, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91,
      139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 85, 139, 0, 85, 139, 0, 112,
      115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 112, 115,
      139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1184, 992, 115, 0, 1184, 800, 112, 0, 992,
      800, 112, 115, 139, 0, 0, 88, 91, 139, 0, 88, 91, 139, 0, 139, 0, 1184, 992, 88, 91, 139,
      0, 91, 0, 1184, 608, 88, 0, 992, 608, 88, 91, 139, 0, 0, 85, 91, 115, 0, 85, 91, 115,
      0, 115, 0, 1184, 800, 91, 0, 1184, 608, 85, 91, 115, 0, 85, 0, 800, 608, 85, 91, 115, 0,
      0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 992, 800, 88, 0, 992, 608, 85, 0, 800, 608,
      85, 88, 112, 0, 85, 88, 112, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91,
      139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 61, 64, 0, 112, 115, 139, 0,
      0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1184, 992, 115, 0, 1184, 800,
      112, 0, 992, 800, 112, 115, 139, 0, 61, 64, 0, 112, 115, 139, 0, 64, 67, 0, 139, 0, 1184,
      992, 61, 67, 0, 115, 0, 1184, 800, 61, 64, 0, 112, 0, 992, 800, 61, 64, 0, 112, 115, 139,
      0, 0, 58, 64, 0, 88, 91, 139, 0, 0, 88, 91, 139, 0, 88, 91, 139, 0, 139, 0, 1184,
      992, 88, 91, 139, 0, 91, 0, 1184, 608, 88, 0, 992, 608, 88, 91, 139, 0, 64, 67, 0, 139,
      0, 1184, 992, 58, 64, 0, 88, 91, 139, 0, 58, 67, 0, 91, 0, 1184, 608, 58, 64, 0, 88,
      0, 992, 608, 58, 64, 0, 88, 91, 139, 0, 0, 58, 61, 0, 85, 91, 115, 0, 0, 85, 91,
      115, 0, 85, 91, 115, 0, 115, 0, 1184, 800, 91, 0, 1184, 608, 85, 91, 115, 0, 85, 0, 800,
      608, 85, 91, 115, 0, 61, 67, 0, 115, 0, 1184, 800, 58, 67, 0, 91, 0, 1184, 608, 58, 61,
      0, 85, 91, 115, 0, 58, 61, 0, 85, 0, 800, 608, 58, 61, 0, 85, 91, 115, 0, 0, 58,
      61, 0, 85, 88, 112, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 992, 800, 88, 0,
      992, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112, 0, 61, 64, 0, 112, 0, 992, 800,
      58, 64, 0, 88, 0, 992, 608, 58, 61, 0, 85, 0, 800, 608, 58, 61, 0, 85, 88, 112, 0,
      58, 61, 0, 85, 88, 112, 0, 0, 58, 61, 0, 85, 139, 0, 0, 85, 139, 0, 85, 139, 0,
      112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 61, 64,
      0, 112, 115, 139, 0, 58, 64, 0, 88, 91, 139, 0, 58, 61, 0, 85, 91, 115, 0, 58, 61,
      0, 85, 88, 112, 0, 58, 61, 0, 85, 139, 0, 31, 34, 0, 0, 0, 85, 139, 0, 85, 139,
      0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0,
      85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112,
      0, 85, 139, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 139, 0, 1184, 992,
      115, 0, 1184, 800, 112, 0, 992, 800, 112, 115, 139, 0, 0, 88, 91, 139, 0, 88, 91, 139, 0,
      139, 0, 1184, 992, 88, 91, 139, 0, 91, 0, 1184, 608, 88, 0, 992, 608, 88, 91, 139, 0, 0,
      85, 91, 115, 0, 85, 91, 115, 0, 115, 0, 1184, 800, 91, 0, 1184, 608, 85, 91, 115, 0, 85,
      0, 800, 608, 85, 91, 115, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 992, 800, 88,
      0, 992, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112, 0, 0, 85, 139, 0, 85, 139,
      0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders52_valid : (orders52.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders53 : List (List ℕ × List ℕ) := [
  ([8, 6, 5, 5, 6, 4, 4], [31, 40, 0, 0, 64, 0, 88, 112, 0, 85, 88, 112, 0, 58, 61, 0, 85, 88, 112, 0, 0,
      88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112, 0, 112, 0, 992, 112, 0, 257, 800,
      88, 0, 992, 88, 0, 257, 608, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 257, 800, 88,
      0, 257, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112, 0, 88, 112, 0, 85, 88, 112,
      0, 88, 112, 0, 85, 88, 112, 0, 64, 0, 112, 0, 992, 112, 0, 257, 800, 61, 64, 0, 112,
      0, 257, 800, 64, 0, 88, 0, 992, 88, 0, 257, 608, 58, 64, 0, 88, 0, 257, 608, 0, 58,
      61, 0, 85, 88, 112, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 112, 0, 257, 800, 88, 0,
      257, 608, 85, 0, 800, 608, 85, 88, 112, 0, 85, 88, 112, 0, 61, 64, 0, 112, 0, 257, 800,
      58, 64, 0, 88, 0, 257, 608, 58, 61, 0, 85, 0, 800, 608, 58, 61, 0, 85, 88, 112, 0,
      58, 61, 0, 85, 88, 112, 0, 64, 0, 88, 112, 0, 85, 88, 112, 0, 58, 61, 0, 85, 88,
      112, 0, 64, 0, 88, 112, 0, 85, 88, 112, 0, 58, 61, 0, 85, 88, 112, 0]),
  ([8, 6, 5, 6, 4, 5, 4], [31, 37, 0, 0, 61, 0, 85, 115, 0, 85, 91, 0, 139, 166, 0, 254, 58, 61, 0, 85, 91,
      0, 139, 166, 0, 254, 0, 85, 115, 0, 85, 91, 0, 139, 166, 0, 139, 142, 0, 277, 1375, 0,
      469, 1375, 1381, 0, 85, 115, 0, 85, 91, 0, 1190, 115, 0, 0, 139, 166, 0, 139, 142, 0, 1375,
      1381, 0, 469, 1375, 1381, 0, 469, 499, 0, 691, 331, 5407, 0, 469, 331, 0, 1190, 139, 253, 0, 1184,
      166, 253, 0, 254, 139, 253, 0, 800, 0, 85, 91, 0, 139, 166, 0, 139, 142, 0, 277, 1375, 0,
      469, 1375, 1381, 0, 85, 91, 0, 1190, 0, 139, 166, 0, 139, 142, 0, 1375, 1381, 0, 469, 1375, 1381,
      0, 469, 499, 0, 859, 331, 6751, 0, 469, 331, 0, 1190, 139, 253, 0, 1184, 166, 253, 0, 254, 139,
      253, 0, 91, 0, 1184, 608, 85, 91, 0, 166, 253, 0, 85, 0, 254, 608, 85, 91, 0, 139, 253,
      0, 85, 115, 0, 85, 91, 0, 166, 253, 0, 85, 0, 800, 85, 0, 254, 608, 85, 115, 0, 85,
      91, 0, 139, 253, 0, 61, 0, 115, 0, 0, 139, 166, 0, 139, 142, 0, 1375, 1381, 0, 637, 1375,
      1381, 0, 637, 499, 0, 637, 331, 0, 637, 331, 0, 1190, 139, 253, 0, 1184, 166, 253, 0, 254, 139,
      253, 0, 800, 61, 67, 0, 0, 139, 166, 0, 139, 142, 0, 1375, 1381, 0, 826, 1375, 1381, 0, 826,
      835, 0, 826, 331, 0, 637, 331, 0, 1190, 139, 253, 0, 1184, 166, 253, 0, 254, 139, 253, 0, 0,
      58, 61, 0, 85, 91, 0, 139, 166, 0, 254, 0, 85, 91, 0, 139, 166, 0, 139, 142, 0, 277,
      1375, 0, 826, 1375, 1381, 0, 85, 91, 0, 1190, 0, 139, 166, 0, 139, 142, 0, 1375, 1381, 0, 826,
      1375, 1381, 0, 826, 835, 0, 826, 331, 0, 469, 331, 0, 1190, 139, 253, 0, 1184, 166, 253, 0, 254,
      139, 253, 0, 91, 0, 1184, 608, 85, 91, 0, 166, 253, 0, 85, 0, 254, 608, 85, 91, 0, 139,
      253, 0, 61, 67, 0, 0, 139, 166, 0, 139, 142, 0, 1375, 1381, 0, 826, 1375, 1381, 0, 826, 835,
      0, 826, 331, 0, 637, 331, 0, 1190, 139, 253, 0, 1184, 166, 253, 0, 254, 139, 253, 0, 58, 67,
      0, 91, 0, 1184, 608, 58, 61, 0, 85, 91, 0, 166, 253, 0, 58, 61, 0, 85, 0, 254, 608,
      58, 61, 0, 85, 91, 0, 139, 253, 0, 61, 0, 85, 115, 0, 85, 91, 0, 166, 253, 0, 58,
      61, 0, 85, 91, 0, 166, 253, 0, 61, 0, 85, 0, 800, 85, 0, 254, 608, 58, 61, 0, 85,
      0, 254, 608, 61, 0, 85, 115, 0, 85, 91, 0, 139, 253, 0, 58, 61, 0, 85, 91, 0, 139,
      253, 0]),
  ([8, 6, 5, 6, 5, 4, 4], [31, 37, 0, 0, 61, 0, 85, 112, 0, 85, 88, 0, 139, 142, 0, 254, 58, 61, 0, 85, 88,
      0, 139, 142, 0, 254, 0, 85, 112, 0, 85, 88, 0, 139, 142, 0, 166, 0, 277, 1375, 0, 469,
      1375, 1381, 0, 166, 277, 0, 85, 112, 0, 85, 88, 0, 998, 112, 0, 0, 139, 142, 0, 166, 0,
      1375, 1381, 0, 469, 1375, 1381, 0, 469, 496, 0, 688, 331, 5407, 0, 469, 331, 0, 166, 1183, 0, 469,
      496, 0, 688, 331, 5407, 0, 469, 331, 0, 998, 139, 253, 0, 992, 254, 142, 253, 0, 139, 253, 0,
      800, 0, 85, 88, 0, 139, 142, 0, 166, 0, 277, 1375, 0, 469, 1375, 1381, 0, 166, 277, 0, 85,
      88, 0, 998, 0, 139, 142, 0, 166, 0, 1375, 1381, 0, 469, 1375, 1381, 0, 469, 496, 0, 856, 331,
      6751, 0, 469, 331, 0, 166, 1183, 0, 469, 496, 0, 856, 331, 6751, 0, 469, 331, 0, 998, 139, 253,
      0, 992, 254, 142, 253, 0, 139, 253, 0, 88, 0, 992, 608, 85, 0, 254, 608, 85, 88, 0, 142,
      253, 0, 85, 88, 0, 139, 253, 0, 85, 0, 800, 85, 0, 254, 608, 85, 112, 0, 85, 88, 0,
      142, 253, 0, 85, 112, 0, 85, 88, 0, 139, 253, 0, 61, 0, 112, 0, 0, 139, 142, 0, 166,
      0, 1375, 1381, 0, 637, 1375, 1381, 0, 637, 496, 0, 637, 331, 0, 637, 331, 0, 166, 1183, 0, 637,
      496, 0, 637, 331, 0, 637, 331, 0, 998, 139, 253, 0, 992, 254, 142, 253, 0, 139, 253, 0, 800,
      61, 64, 0, 0, 139, 142, 0, 166, 0, 1375, 1381, 0, 826, 1375, 1381, 0, 826, 832, 0, 826, 331,
      0, 637, 331, 0, 166, 1183, 0, 826, 832, 0, 826, 331, 0, 637, 331, 0, 998, 139, 253, 0, 992,
      254, 142, 253, 0, 139, 253, 0, 0, 58, 61, 0, 85, 88, 0, 139, 142, 0, 254, 0, 85, 88,
      0, 139, 142, 0, 166, 0, 277, 1375, 0, 826, 1375, 1381, 0, 166, 277, 0, 85, 88, 0, 998, 0,
      139, 142, 0, 166, 0, 1375, 1381, 0, 826, 1375, 1381, 0, 826, 832, 0, 826, 331, 0, 469, 331, 0,
      166, 1183, 0, 826, 832, 0, 826, 331, 0, 469, 331, 0, 998, 139, 253, 0, 992, 254, 142, 253, 0,
      139, 253, 0, 88, 0, 992, 608, 85, 0, 254, 608, 85, 88, 0, 142, 253, 0, 85, 88, 0, 139,
      253, 0, 61, 64, 0, 0, 139, 142, 0, 166, 0, 1375, 1381, 0, 826, 1375, 1381, 0, 826, 832, 0,
      826, 331, 0, 637, 331, 0, 166, 1183, 0, 826, 832, 0, 826, 331, 0, 637, 331, 0, 998, 139, 253,
      0, 992, 254, 142, 253, 0, 139, 253, 0, 58, 64, 0, 88, 0, 992, 608, 58, 61, 0, 85, 0,
      254, 608, 58, 61, 0, 85, 88, 0, 142, 253, 0, 58, 61, 0, 85, 88, 0, 139, 253, 0, 61,
      0, 85, 0, 800, 85, 0, 254, 608, 58, 61, 0, 85, 0, 254, 608, 61, 0, 85, 112, 0, 85,
      88, 0, 142, 253, 0, 58, 61, 0, 85, 88, 0, 142, 253, 0, 61, 0, 85, 112, 0, 85, 88,
      0, 139, 253, 0, 58, 61, 0, 85, 88, 0, 139, 253, 0]),
  ([8, 6, 5, 7, 4, 4, 4], [36])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders53_valid : (orders53.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders54 : List (List ℕ × List ℕ) := [
  ([8, 6, 6, 4, 5, 5, 4], [31, 34, 0, 0, 58, 0, 88, 91, 0, 139, 0, 115, 166, 0, 251, 112, 139, 0, 251, 58, 64,
      0, 139, 0, 115, 166, 0, 251, 112, 139, 0, 251, 0, 88, 91, 0, 139, 0, 115, 166, 0, 112,
      115, 0, 280, 1375, 0, 472, 1375, 1378, 0, 112, 139, 0, 112, 115, 0, 280, 1375, 0, 472, 1375, 1378,
      0, 88, 91, 0, 139, 0, 1187, 995, 0, 139, 0, 115, 166, 0, 112, 115, 0, 1375, 1378, 0, 472,
      1375, 1378, 0, 472, 331, 475, 0, 112, 139, 0, 112, 115, 0, 1375, 1378, 0, 472, 1375, 1378, 0, 472,
      331, 475, 0, 139, 0, 1187, 995, 139, 0, 1184, 992, 139, 0, 166, 250, 0, 139, 250, 0, 0, 115,
      166, 0, 112, 115, 0, 1375, 1378, 0, 472, 1375, 1378, 0, 472, 475, 0, 304, 715, 307, 0, 472, 307,
      0, 1187, 1184, 166, 250, 0, 115, 250, 0, 251, 115, 250, 0, 0, 112, 139, 0, 112, 115, 0, 1375,
      1378, 0, 472, 1375, 1378, 0, 472, 331, 475, 0, 995, 992, 139, 250, 0, 251, 112, 250, 0, 112, 250,
      0, 139, 0, 115, 250, 0, 112, 250, 0, 88, 91, 0, 139, 0, 166, 250, 0, 139, 250, 0, 91,
      0, 0, 115, 166, 0, 112, 115, 0, 1375, 1378, 0, 472, 1375, 1378, 0, 472, 475, 0, 304, 1051, 307,
      0, 472, 307, 0, 1187, 1184, 166, 250, 0, 115, 250, 0, 251, 115, 250, 0, 608, 88, 0, 0, 112,
      139, 0, 112, 115, 0, 1375, 1378, 0, 472, 1375, 1378, 0, 472, 331, 475, 0, 995, 992, 139, 250, 0,
      251, 112, 250, 0, 112, 250, 0, 608, 88, 91, 0, 139, 0, 115, 250, 0, 112, 250, 0, 0, 58,
      64, 0, 139, 0, 115, 166, 0, 251, 112, 139, 0, 251, 0, 139, 0, 115, 166, 0, 112, 115, 0,
      1375, 1378, 0, 640, 1375, 1378, 0, 640, 331, 643, 0, 112, 139, 0, 112, 115, 0, 1375, 1378, 0, 640,
      1375, 1378, 0, 640, 331, 643, 0, 139, 0, 1187, 995, 139, 0, 1184, 992, 139, 0, 166, 250, 0, 139,
      250, 0, 0, 115, 166, 0, 112, 115, 0, 1375, 1378, 0, 640, 1375, 1378, 0, 640, 643, 0, 640, 307,
      0, 304, 523, 307, 0, 1187, 1184, 166, 250, 0, 115, 250, 0, 251, 115, 250, 0, 0, 112, 139, 0,
      112, 115, 0, 1375, 1378, 0, 640, 1375, 1378, 0, 640, 331, 643, 0, 995, 992, 139, 250, 0, 251, 112,
      250, 0, 112, 250, 0, 139, 0, 115, 250, 0, 112, 250, 0, 64, 67, 0, 139, 0, 1184, 992, 58,
      64, 0, 139, 0, 166, 250, 0, 139, 250, 0, 58, 67, 0, 0, 115, 166, 0, 112, 115, 0, 1375,
      1378, 0, 1018, 1375, 1378, 0, 1018, 643, 0, 1018, 307, 0, 1018, 307, 0, 1187, 1184, 166, 250, 0, 115,
      250, 0, 251, 115, 250, 0, 58, 64, 0, 0, 112, 139, 0, 112, 115, 0, 1375, 1378, 0, 640, 1375,
      1378, 0, 640, 331, 1210, 0, 995, 992, 139, 250, 0, 251, 112, 250, 0, 112, 250, 0, 58, 64, 0,
      139, 0, 115, 250, 0, 112, 250, 0, 58, 0, 88, 91, 0, 139, 0, 166, 250, 0, 139, 250, 0,
      58, 64, 0, 139, 0, 166, 250, 0, 139, 250, 0, 58, 0, 91, 0, 0, 115, 166, 0, 112, 115,
      0, 1375, 1378, 0, 1018, 1375, 1378, 0, 1018, 475, 0, 1018, 307, 0, 1018, 307, 0, 1187, 1184, 166, 250,
      0, 115, 250, 0, 251, 115, 250, 0, 608, 58, 67, 0, 0, 115, 166, 0, 112, 115, 0, 1375, 1378,
      0, 1018, 1375, 1378, 0, 1018, 643, 0, 1018, 307, 0, 1018, 307, 0, 1187, 1184, 166, 250, 0, 115, 250,
      0, 251, 115, 250, 0, 58, 0, 88, 0, 0, 112, 139, 0, 112, 115, 0, 1375, 1378, 0, 472, 1375,
      1378, 0, 472, 331, 1210, 0, 995, 992, 139, 250, 0, 251, 112, 250, 0, 112, 250, 0, 608, 58, 64,
      0, 0, 112, 139, 0, 112, 115, 0, 1375, 1378, 0, 640, 1375, 1378, 0, 640, 331, 1210, 0, 995, 992,
      139, 250, 0, 251, 112, 250, 0, 112, 250, 0, 58, 0, 88, 91, 0, 139, 0, 115, 250, 0, 112,
      250, 0, 58, 64, 0, 139, 0, 115, 250, 0, 112, 250, 0]),
  ([8, 6, 6, 4, 6, 4, 4], [31, 34, 0, 0, 58, 64, 88, 0, 88, 0, 0, 112, 139, 0, 112, 0, 166, 0, 472, 1375, 1378,
      0, 166, 472, 0, 112, 166, 0, 995, 992, 139, 142, 0, 250, 256, 280, 0, 166, 0, 472, 1375, 1378,
      0, 166, 472, 0, 0, 112, 0, 166, 0, 472, 1375, 1378, 0, 166, 472, 0, 112, 166, 0, 281, 257,
      250, 256, 280, 0, 166, 0, 472, 1375, 1378, 0, 166, 472, 0, 251, 112, 250, 0, 112, 250, 0, 112,
      142, 0, 112, 250, 0, 112, 139, 0, 112, 250, 0, 88, 0, 0, 112, 0, 166, 0, 472, 1375, 1378,
      0, 166, 472, 0, 112, 166, 0, 281, 257, 250, 256, 280, 0, 166, 0, 472, 1375, 1378, 0, 166, 472,
      0, 251, 112, 250, 0, 112, 250, 0, 608, 64, 0, 0, 112, 139, 0, 112, 0, 166, 0, 640, 1375,
      1378, 0, 166, 640, 0, 112, 166, 0, 995, 992, 139, 142, 0, 250, 256, 280, 0, 166, 0, 640, 1375,
      1378, 0, 166, 640, 0, 0, 112, 0, 166, 0, 640, 1375, 1378, 0, 166, 640, 0, 112, 166, 0, 281,
      257, 250, 256, 280, 0, 166, 0, 640, 1375, 1378, 0, 166, 640, 0, 251, 112, 250, 0, 112, 250, 0,
      112, 142, 0, 112, 250, 0, 112, 139, 0, 112, 250, 0, 58, 64, 0, 0, 112, 0, 166, 0, 1018,
      1375, 1378, 0, 166, 1018, 0, 112, 166, 0, 281, 257, 250, 256, 280, 0, 166, 0, 1018, 1375, 1378, 0,
      166, 1018, 0, 251, 112, 250, 0, 112, 250, 0, 58, 64, 88, 0, 58, 0, 88, 0, 0, 112, 0,
      166, 0, 1018, 1375, 1378, 0, 166, 1018, 0, 112, 166, 0, 281, 257, 250, 256, 280, 0, 166, 0, 1018,
      1375, 1378, 0, 166, 1018, 0, 251, 112, 250, 0, 112, 250, 0, 608, 58, 64, 0, 0, 112, 0, 166,
      0, 1018, 1375, 1378, 0, 166, 1018, 0, 112, 166, 0, 281, 257, 250, 256, 280, 0, 166, 0, 1018, 1375,
      1378, 0, 166, 1018, 0, 251, 112, 250, 0, 112, 250, 0, 58, 64, 88, 0, 58, 64, 88, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders54_valid : (orders54.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders55 : List (List ℕ × List ℕ) := [
  ([8, 6, 6, 5, 4, 5, 4], [31, 34, 0, 0, 58, 0, 85, 91, 0, 115, 0, 139, 166, 0, 251, 112, 115, 0, 251, 58, 61,
      0, 115, 0, 139, 166, 0, 251, 112, 115, 0, 251, 0, 85, 91, 0, 115, 0, 139, 166, 0, 139,
      142, 0, 277, 1375, 0, 469, 1375, 1378, 0, 112, 115, 0, 139, 142, 0, 277, 1375, 0, 469, 1375, 1378,
      0, 85, 91, 0, 115, 0, 1187, 803, 0, 115, 0, 139, 166, 0, 139, 142, 0, 1375, 1378, 0, 469,
      1375, 1378, 0, 469, 307, 475, 0, 112, 115, 0, 139, 142, 0, 1375, 1378, 0, 469, 1375, 1378, 0, 469,
      307, 475, 0, 115, 0, 1187, 803, 115, 0, 1184, 800, 0, 139, 166, 0, 139, 142, 0, 1375, 1378, 0,
      469, 1375, 1378, 0, 469, 475, 0, 691, 331, 5407, 0, 469, 331, 0, 1187, 1184, 139, 250, 0, 166, 250,
      0, 251, 139, 250, 0, 115, 0, 166, 250, 0, 115, 250, 0, 0, 112, 115, 0, 139, 142, 0, 1375,
      1378, 0, 469, 1375, 1378, 0, 469, 307, 475, 0, 803, 800, 251, 115, 250, 0, 112, 250, 0, 112, 250,
      0, 115, 0, 139, 250, 0, 112, 250, 0, 91, 0, 0, 139, 166, 0, 139, 142, 0, 1375, 1378, 0,
      469, 1375, 1378, 0, 469, 475, 0, 859, 331, 6751, 0, 469, 331, 0, 1187, 1184, 139, 250, 0, 166, 250,
      0, 251, 139, 250, 0, 608, 85, 91, 0, 115, 0, 166, 250, 0, 115, 250, 0, 85, 0, 0, 112,
      115, 0, 139, 142, 0, 1375, 1378, 0, 469, 1375, 1378, 0, 469, 307, 475, 0, 803, 800, 251, 115, 250,
      0, 112, 250, 0, 112, 250, 0, 608, 85, 91, 0, 115, 0, 139, 250, 0, 112, 250, 0, 0, 58,
      61, 0, 115, 0, 139, 166, 0, 251, 112, 115, 0, 251, 0, 115, 0, 139, 166, 0, 139, 142, 0,
      1375, 1378, 0, 637, 1375, 1378, 0, 637, 307, 643, 0, 112, 115, 0, 139, 142, 0, 1375, 1378, 0, 637,
      1375, 1378, 0, 637, 307, 643, 0, 115, 0, 1187, 803, 115, 0, 1184, 800, 0, 139, 166, 0, 139, 142,
      0, 1375, 1378, 0, 637, 1375, 1378, 0, 637, 643, 0, 637, 331, 0, 499, 331, 3874, 0, 1187, 1184, 139,
      250, 0, 166, 250, 0, 251, 139, 250, 0, 115, 0, 166, 250, 0, 115, 250, 0, 0, 112, 115, 0,
      139, 142, 0, 1375, 1378, 0, 637, 1375, 1378, 0, 637, 307, 643, 0, 803, 800, 251, 115, 250, 0, 112,
      250, 0, 112, 250, 0, 115, 0, 139, 250, 0, 112, 250, 0, 61, 67, 0, 115, 0, 1184, 800, 58,
      67, 0, 0, 139, 166, 0, 139, 142, 0, 1375, 1378, 0, 826, 1375, 1378, 0, 826, 643, 0, 826, 331,
      0, 826, 331, 0, 1187, 1184, 139, 250, 0, 166, 250, 0, 251, 139, 250, 0, 58, 61, 0, 115, 0,
      166, 250, 0, 115, 250, 0, 58, 61, 0, 0, 112, 115, 0, 139, 142, 0, 1375, 1378, 0, 637, 1375,
      1378, 0, 637, 307, 1210, 0, 803, 800, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 58, 61, 0,
      115, 0, 139, 250, 0, 112, 250, 0, 58, 0, 91, 0, 0, 139, 166, 0, 139, 142, 0, 1375, 1378,
      0, 826, 1375, 1378, 0, 826, 475, 0, 826, 331, 0, 826, 331, 0, 1187, 1184, 139, 250, 0, 166, 250,
      0, 251, 139, 250, 0, 608, 58, 67, 0, 0, 139, 166, 0, 139, 142, 0, 1375, 1378, 0, 826, 1375,
      1378, 0, 826, 643, 0, 826, 331, 0, 826, 331, 0, 1187, 1184, 139, 250, 0, 166, 250, 0, 251, 139,
      250, 0, 58, 0, 85, 91, 0, 115, 0, 166, 250, 0, 115, 250, 0, 58, 61, 0, 115, 0, 166,
      250, 0, 115, 250, 0, 58, 0, 85, 0, 0, 112, 115, 0, 139, 142, 0, 1375, 1378, 0, 469, 1375,
      1378, 0, 469, 307, 1210, 0, 803, 800, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 608, 58, 61,
      0, 0, 112, 115, 0, 139, 142, 0, 1375, 1378, 0, 637, 1375, 1378, 0, 637, 307, 1210, 0, 803, 800,
      251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 58, 0, 85, 91, 0, 115, 0, 139, 250, 0, 112,
      250, 0, 58, 61, 0, 115, 0, 139, 250, 0, 112, 250, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders55_valid : (orders55.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders56 : List (List ℕ × List ℕ) := [
  ([8, 6, 6, 5, 5, 4, 4], [31, 34, 0, 0, 58, 0, 85, 88, 0, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 58, 61,
      0, 112, 0, 139, 142, 0, 251, 112, 115, 0, 251, 0, 85, 88, 0, 112, 0, 139, 142, 0, 166,
      0, 277, 1375, 0, 469, 1375, 1378, 0, 166, 277, 0, 112, 115, 0, 166, 0, 277, 1375, 0, 469, 1375,
      1378, 0, 166, 277, 0, 85, 88, 0, 112, 0, 995, 803, 0, 112, 0, 139, 142, 0, 166, 0, 1375,
      1378, 0, 469, 1375, 1378, 0, 469, 304, 472, 0, 166, 1183, 0, 469, 304, 472, 0, 112, 115, 0, 166,
      0, 1375, 1378, 0, 469, 1375, 1378, 0, 469, 304, 472, 0, 166, 1183, 0, 469, 304, 472, 0, 112, 0,
      995, 803, 112, 0, 992, 800, 0, 139, 142, 0, 166, 0, 1375, 1378, 0, 469, 1375, 1378, 0, 469, 472,
      0, 688, 331, 5407, 0, 469, 331, 0, 166, 1183, 0, 469, 472, 0, 688, 331, 5407, 0, 469, 331, 0,
      995, 992, 139, 250, 0, 251, 142, 250, 0, 139, 250, 0, 0, 112, 115, 0, 166, 0, 1375, 1378, 0,
      469, 1375, 1378, 0, 469, 304, 472, 0, 166, 1183, 0, 469, 304, 472, 0, 803, 800, 251, 115, 250, 0,
      112, 250, 0, 112, 250, 0, 112, 0, 142, 250, 0, 112, 250, 0, 112, 0, 139, 250, 0, 112, 250,
      0, 88, 0, 0, 139, 142, 0, 166, 0, 1375, 1378, 0, 469, 1375, 1378, 0, 469, 472, 0, 856, 331,
      6751, 0, 469, 331, 0, 166, 1183, 0, 469, 472, 0, 856, 331, 6751, 0, 469, 331, 0, 995, 992, 139,
      250, 0, 251, 142, 250, 0, 139, 250, 0, 608, 85, 0, 0, 112, 115, 0, 166, 0, 1375, 1378, 0,
      469, 1375, 1378, 0, 469, 304, 472, 0, 166, 1183, 0, 469, 304, 472, 0, 803, 800, 251, 115, 250, 0,
      112, 250, 0, 112, 250, 0, 608, 85, 88, 0, 112, 0, 142, 250, 0, 112, 250, 0, 85, 88, 0,
      112, 0, 139, 250, 0, 112, 250, 0, 0, 58, 61, 0, 112, 0, 139, 142, 0, 251, 112, 115, 0,
      251, 0, 112, 0, 139, 142, 0, 166, 0, 1375, 1378, 0, 637, 1375, 1378, 0, 637, 304, 640, 0, 166,
      1183, 0, 637, 304, 640, 0, 112, 115, 0, 166, 0, 1375, 1378, 0, 637, 1375, 1378, 0, 637, 304, 640,
      0, 166, 1183, 0, 637, 304, 640, 0, 112, 0, 995, 803, 112, 0, 992, 800, 0, 139, 142, 0, 166,
      0, 1375, 1378, 0, 637, 1375, 1378, 0, 637, 640, 0, 637, 331, 0, 496, 331, 3874, 0, 166, 1183, 0,
      637, 640, 0, 637, 331, 0, 496, 331, 3874, 0, 995, 992, 139, 250, 0, 251, 142, 250, 0, 139, 250,
      0, 0, 112, 115, 0, 166, 0, 1375, 1378, 0, 637, 1375, 1378, 0, 637, 304, 640, 0, 166, 1183, 0,
      637, 304, 640, 0, 803, 800, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 112, 0, 142, 250, 0,
      112, 250, 0, 112, 0, 139, 250, 0, 112, 250, 0, 61, 64, 0, 112, 0, 992, 800, 58, 64, 0,
      0, 139, 142, 0, 166, 0, 1375, 1378, 0, 826, 1375, 1378, 0, 826, 640, 0, 826, 331, 0, 826, 331,
      0, 166, 1183, 0, 826, 640, 0, 826, 331, 0, 826, 331, 0, 995, 992, 139, 250, 0, 251, 142, 250,
      0, 139, 250, 0, 58, 61, 0, 0, 112, 115, 0, 166, 0, 1375, 1378, 0, 637, 1375, 1378, 0, 637,
      304, 1018, 0, 166, 1183, 0, 637, 304, 1018, 0, 803, 800, 251, 115, 250, 0, 112, 250, 0, 112, 250,
      0, 58, 61, 0, 112, 0, 142, 250, 0, 112, 250, 0, 58, 61, 0, 112, 0, 139, 250, 0, 112,
      250, 0, 58, 0, 88, 0, 0, 139, 142, 0, 166, 0, 1375, 1378, 0, 826, 1375, 1378, 0, 826, 472,
      0, 826, 331, 0, 826, 331, 0, 166, 1183, 0, 826, 472, 0, 826, 331, 0, 826, 331, 0, 995, 992,
      139, 250, 0, 251, 142, 250, 0, 139, 250, 0, 608, 58, 64, 0, 0, 139, 142, 0, 166, 0, 1375,
      1378, 0, 826, 1375, 1378, 0, 826, 640, 0, 826, 331, 0, 826, 331, 0, 166, 1183, 0, 826, 640, 0,
      826, 331, 0, 826, 331, 0, 995, 992, 139, 250, 0, 251, 142, 250, 0, 139, 250, 0, 58, 0, 85,
      0, 0, 112, 115, 0, 166, 0, 1375, 1378, 0, 469, 1375, 1378, 0, 469, 304, 1018, 0, 166, 1183, 0,
      469, 304, 1018, 0, 803, 800, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 608, 58, 61, 0, 0,
      112, 115, 0, 166, 0, 1375, 1378, 0, 637, 1375, 1378, 0, 637, 304, 1018, 0, 166, 1183, 0, 637, 304,
      1018, 0, 803, 800, 251, 115, 250, 0, 112, 250, 0, 112, 250, 0, 58, 0, 85, 88, 0, 112, 0,
      142, 250, 0, 112, 250, 0, 58, 61, 0, 112, 0, 142, 250, 0, 112, 250, 0, 58, 0, 85, 88,
      0, 112, 0, 139, 250, 0, 112, 250, 0, 58, 61, 0, 112, 0, 139, 250, 0, 112, 250, 0])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders56_valid : (orders56.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders57 : List (List ℕ × List ℕ) := [
  ([8, 6, 6, 6, 4, 4, 4], [31, 34, 0, 0, 58, 61, 85, 0, 85, 0, 0, 112, 115, 0, 0, 139, 142, 166, 0, 139, 142,
      166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 166, 0, 469, 1375, 1378, 0, 166, 469, 0, 142, 0,
      469, 1375, 1378, 0, 139, 469, 0, 139, 0, 166, 469, 0, 139, 469, 0, 803, 800, 0, 0, 139, 142,
      166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 166, 0, 469, 1375, 1378, 0, 166,
      469, 0, 142, 0, 469, 1375, 1378, 0, 139, 469, 0, 139, 0, 166, 469, 0, 139, 469, 0, 278, 254,
      251, 250, 253, 277, 0, 166, 0, 469, 1375, 1378, 0, 166, 469, 0, 250, 253, 277, 0, 142, 0, 469,
      1375, 1378, 0, 139, 469, 0, 250, 253, 277, 0, 139, 0, 166, 469, 0, 139, 469, 0, 115, 118, 0,
      250, 253, 277, 0, 166, 0, 469, 1375, 1378, 0, 166, 469, 0, 112, 118, 0, 250, 253, 277, 0, 142,
      0, 469, 1375, 1378, 0, 139, 469, 0, 112, 115, 0, 250, 253, 277, 0, 139, 0, 166, 469, 0, 139,
      469, 0, 85, 0, 0, 0, 139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166,
      0, 166, 0, 469, 1375, 1378, 0, 166, 469, 0, 142, 0, 469, 1375, 1378, 0, 139, 469, 0, 139, 0,
      166, 469, 0, 139, 469, 0, 278, 254, 251, 250, 253, 277, 0, 166, 0, 469, 1375, 1378, 0, 166, 469,
      0, 250, 253, 277, 0, 142, 0, 469, 1375, 1378, 0, 139, 469, 0, 250, 253, 277, 0, 139, 0, 166,
      469, 0, 139, 469, 0, 608, 61, 0, 0, 112, 115, 0, 0, 139, 142, 166, 0, 139, 142, 166, 0,
      139, 142, 166, 0, 139, 142, 166, 0, 166, 0, 637, 1375, 1378, 0, 166, 637, 0, 142, 0, 637, 1375,
      1378, 0, 139, 637, 0, 139, 0, 166, 637, 0, 139, 637, 0, 803, 800, 0, 0, 139, 142, 166, 0,
      139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 166, 0, 637, 1375, 1378, 0, 166, 637, 0,
      142, 0, 637, 1375, 1378, 0, 139, 637, 0, 139, 0, 166, 637, 0, 139, 637, 0, 278, 254, 251, 250,
      253, 277, 0, 166, 0, 637, 1375, 1378, 0, 166, 637, 0, 250, 253, 277, 0, 142, 0, 637, 1375, 1378,
      0, 139, 637, 0, 250, 253, 277, 0, 139, 0, 166, 637, 0, 139, 637, 0, 115, 118, 0, 250, 253,
      277, 0, 166, 0, 637, 1375, 1378, 0, 166, 637, 0, 112, 118, 0, 250, 253, 277, 0, 142, 0, 637,
      1375, 1378, 0, 139, 637, 0, 112, 115, 0, 250, 253, 277, 0, 139, 0, 166, 637, 0, 139, 637, 0,
      58, 61, 0, 0, 0, 139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166, 0,
      166, 0, 826, 1375, 1378, 0, 166, 826, 0, 142, 0, 826, 1375, 1378, 0, 139, 826, 0, 139, 0, 166,
      826, 0, 139, 826, 0, 278, 254, 251, 250, 253, 277, 0, 166, 0, 826, 1375, 1378, 0, 166, 826, 0,
      250, 253, 277, 0, 142, 0, 826, 1375, 1378, 0, 139, 826, 0, 250, 253, 277, 0, 139, 0, 166, 826,
      0, 139, 826, 0, 58, 0, 85, 0, 0, 0, 139, 142, 166, 0, 139, 142, 166, 0, 139, 142, 166,
      0, 139, 142, 166, 0, 166, 0, 826, 1375, 1378, 0, 166, 826, 0, 142, 0, 826, 1375, 1378, 0, 139,
      826, 0, 139, 0, 166, 826, 0, 139, 826, 0, 278, 254, 251, 250, 253, 277, 0, 166, 0, 826, 1375,
      1378, 0, 166, 826, 0, 250, 253, 277, 0, 142, 0, 826, 1375, 1378, 0, 139, 826, 0, 250, 253, 277,
      0, 139, 0, 166, 826, 0, 139, 826, 0, 608, 58, 61, 0, 0, 0, 139, 142, 166, 0, 139, 142,
      166, 0, 139, 142, 166, 0, 139, 142, 166, 0, 166, 0, 826, 1375, 1378, 0, 166, 826, 0, 142, 0,
      826, 1375, 1378, 0, 139, 826, 0, 139, 0, 166, 826, 0, 139, 826, 0, 278, 254, 251, 250, 253, 277,
      0, 166, 0, 826, 1375, 1378, 0, 166, 826, 0, 250, 253, 277, 0, 142, 0, 826, 1375, 1378, 0, 139,
      826, 0, 250, 253, 277, 0, 139, 0, 166, 826, 0, 139, 826, 0, 58, 61, 85, 0, 58, 61, 85,
      0, 58, 61, 85, 0]),
  ([8, 6, 7, 4, 4, 5, 4], [33]),
  ([8, 6, 7, 4, 5, 4, 4], [33]),
  ([8, 6, 7, 5, 4, 4, 4], [33]),
  ([8, 6, 8, 4, 4, 4, 4], [33]),
  ([8, 7, 4, 4, 6, 5, 4], [30]),
  ([8, 7, 4, 5, 5, 5, 4], [30]),
  ([8, 7, 4, 5, 6, 4, 4], [30]),
  ([8, 7, 4, 6, 4, 5, 4], [30]),
  ([8, 7, 4, 6, 5, 4, 4], [30]),
  ([8, 7, 4, 7, 4, 4, 4], [30]),
  ([8, 7, 5, 4, 5, 5, 4], [30]),
  ([8, 7, 5, 4, 6, 4, 4], [30]),
  ([8, 7, 5, 5, 4, 5, 4], [30]),
  ([8, 7, 5, 5, 5, 4, 4], [30]),
  ([8, 7, 5, 6, 4, 4, 4], [30]),
  ([8, 7, 6, 4, 4, 5, 4], [30]),
  ([8, 7, 6, 4, 5, 4, 4], [30]),
  ([8, 7, 6, 5, 4, 4, 4], [30]),
  ([8, 7, 7, 4, 4, 4, 4], [30]),
  ([8, 8, 4, 4, 5, 5, 4], [30]),
  ([8, 8, 4, 4, 6, 4, 4], [30]),
  ([8, 8, 4, 5, 4, 5, 4], [30]),
  ([8, 8, 4, 5, 5, 4, 4], [30]),
  ([8, 8, 4, 6, 4, 4, 4], [30]),
  ([8, 8, 5, 4, 4, 5, 4], [30]),
  ([8, 8, 5, 4, 5, 4, 4], [30]),
  ([8, 8, 5, 5, 4, 4, 4], [30]),
  ([8, 8, 6, 4, 4, 4, 4], [30]),
  ([8, 9, 4, 4, 4, 5, 4], [30]),
  ([8, 9, 4, 4, 5, 4, 4], [30]),
  ([8, 9, 4, 5, 4, 4, 4], [30]),
  ([8, 9, 5, 4, 4, 4, 4], [30]),
  ([9, 4, 4, 6, 6, 5, 4], [36]),
  ([9, 4, 4, 7, 5, 5, 4], [36]),
  ([9, 4, 4, 7, 6, 4, 4], [36]),
  ([9, 4, 5, 5, 6, 5, 4], [39]),
  ([9, 4, 5, 6, 5, 5, 4], [36]),
  ([9, 4, 5, 6, 6, 4, 4], [36]),
  ([9, 4, 5, 7, 4, 5, 4], [36]),
  ([9, 4, 5, 7, 5, 4, 4], [36]),
  ([9, 4, 6, 4, 6, 5, 4], [33]),
  ([9, 4, 6, 5, 5, 5, 4], [33]),
  ([9, 4, 6, 5, 6, 4, 4], [33]),
  ([9, 4, 6, 6, 4, 5, 4], [33]),
  ([9, 4, 6, 6, 5, 4, 4], [33]),
  ([9, 4, 6, 7, 4, 4, 4], [33]),
  ([9, 4, 7, 4, 5, 5, 4], [33]),
  ([9, 4, 7, 4, 6, 4, 4], [33]),
  ([9, 4, 7, 5, 4, 5, 4], [33]),
  ([9, 4, 7, 5, 5, 4, 4], [33]),
  ([9, 4, 7, 6, 4, 4, 4], [33]),
  ([9, 4, 8, 4, 4, 5, 4], [33]),
  ([9, 4, 8, 4, 5, 4, 4], [33]),
  ([9, 4, 8, 5, 4, 4, 4], [33]),
  ([9, 5, 4, 5, 6, 5, 4], [39]),
  ([9, 5, 4, 6, 5, 5, 4], [36]),
  ([9, 5, 4, 6, 6, 4, 4], [36]),
  ([9, 5, 4, 7, 4, 5, 4], [36]),
  ([9, 5, 4, 7, 5, 4, 4], [36]),
  ([9, 5, 5, 4, 6, 5, 4], [39])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders57_valid : (orders57.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def orders58 : List (List ℕ × List ℕ) := [
  ([9, 5, 5, 5, 5, 5, 4], [31, 34, 0, 0, 0, 0, 58, 112, 0, 85, 139, 0, 61, 139, 0, 58, 139, 0, 58, 115, 0,
      58, 112, 0, 58, 112, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0,
      85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 61, 139, 0, 112, 115, 139, 0, 61, 139,
      0, 64, 67, 139, 0, 61, 67, 115, 0, 61, 64, 112, 0, 61, 139, 0, 0, 58, 139, 0, 88,
      91, 139, 0, 64, 67, 139, 0, 58, 139, 0, 58, 67, 91, 0, 58, 64, 88, 0, 58, 139, 0,
      0, 58, 115, 0, 85, 91, 115, 0, 61, 67, 115, 0, 58, 67, 91, 0, 58, 115, 0, 58, 61,
      85, 0, 58, 115, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0,
      58, 61, 85, 0, 58, 112, 0, 58, 112, 0, 0, 58, 112, 0, 85, 139, 0, 61, 139, 0, 58,
      139, 0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115,
      139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 85, 139, 0,
      85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139,
      0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0, 1109, 917, 893, 112, 115, 139, 0,
      0, 88, 91, 139, 0, 88, 91, 139, 0, 1109, 88, 91, 139, 0, 725, 701, 88, 91, 139, 0, 0,
      85, 91, 115, 0, 85, 91, 115, 0, 917, 725, 85, 91, 115, 0, 677, 85, 91, 115, 0, 0, 85,
      88, 112, 0, 85, 88, 112, 0, 893, 701, 677, 85, 88, 112, 0, 85, 88, 112, 0, 0, 85, 139,
      0, 85, 139, 0, 112, 115, 139, 0, 88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85,
      139, 0, 0, 0, 61, 139, 0, 112, 115, 139, 0, 61, 139, 0, 64, 67, 139, 0, 61, 67, 115,
      0, 61, 64, 112, 0, 61, 139, 0, 0, 112, 115, 139, 0, 112, 115, 139, 0, 112, 115, 139, 0,
      1109, 917, 893, 112, 115, 139, 0, 0, 61, 139, 0, 112, 115, 139, 0, 61, 139, 0, 64, 67, 139,
      0, 61, 67, 115, 0, 61, 64, 112, 0, 61, 139, 0, 0, 64, 67, 139, 0, 1109, 64, 67, 139,
      0, 64, 67, 139, 0, 533, 509, 64, 67, 139, 0, 0, 61, 67, 115, 0, 917, 61, 67, 115, 0,
      533, 61, 67, 115, 0, 485, 61, 67, 115, 0, 0, 61, 64, 112, 0, 893, 61, 64, 112, 0, 509,
      485, 61, 64, 112, 0, 61, 64, 112, 0, 0, 61, 139, 0, 112, 115, 139, 0, 61, 139, 0, 64,
      67, 139, 0, 61, 67, 115, 0, 61, 64, 112, 0, 61, 139, 0, 0, 0, 58, 139, 0, 88, 91,
      139, 0, 64, 67, 139, 0, 58, 139, 0, 58, 67, 91, 0, 58, 64, 88, 0, 58, 139, 0, 0,
      88, 91, 139, 0, 88, 91, 139, 0, 1109, 88, 91, 139, 0, 725, 701, 88, 91, 139, 0, 0, 64,
      67, 139, 0, 1109, 64, 67, 139, 0, 64, 67, 139, 0, 533, 509, 64, 67, 139, 0, 0, 58, 139,
      0, 88, 91, 139, 0, 64, 67, 139, 0, 58, 139, 0, 58, 67, 91, 0, 58, 64, 88, 0, 58,
      139, 0, 0, 58, 67, 91, 0, 725, 533, 58, 67, 91, 0, 58, 67, 91, 0, 461, 58, 67, 91,
      0, 0, 58, 64, 88, 0, 701, 509, 58, 64, 88, 0, 461, 58, 64, 88, 0, 58, 64, 88, 0,
      0, 58, 139, 0, 88, 91, 139, 0, 64, 67, 139, 0, 58, 139, 0, 58, 67, 91, 0, 58, 64,
      88, 0, 58, 139, 0, 0, 0, 58, 115, 0, 85, 91, 115, 0, 61, 67, 115, 0, 58, 67, 91,
      0, 58, 115, 0, 58, 61, 85, 0, 58, 115, 0, 0, 85, 91, 115, 0, 85, 91, 115, 0, 917,
      725, 85, 91, 115, 0, 677, 85, 91, 115, 0, 0, 61, 67, 115, 0, 917, 61, 67, 115, 0, 533,
      61, 67, 115, 0, 485, 61, 67, 115, 0, 0, 58, 67, 91, 0, 725, 533, 58, 67, 91, 0, 58,
      67, 91, 0, 461, 58, 67, 91, 0, 0, 58, 115, 0, 85, 91, 115, 0, 61, 67, 115, 0, 58,
      67, 91, 0, 58, 115, 0, 58, 61, 85, 0, 58, 115, 0, 0, 58, 61, 85, 0, 677, 485, 461,
      58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 0, 58, 115, 0, 85, 91, 115, 0, 61,
      67, 115, 0, 58, 67, 91, 0, 58, 115, 0, 58, 61, 85, 0, 58, 115, 0, 0, 0, 58, 112,
      0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58, 112, 0, 58,
      112, 0, 0, 85, 88, 112, 0, 85, 88, 112, 0, 893, 701, 677, 85, 88, 112, 0, 85, 88, 112,
      0, 0, 61, 64, 112, 0, 893, 61, 64, 112, 0, 509, 485, 61, 64, 112, 0, 61, 64, 112, 0,
      0, 58, 64, 88, 0, 701, 509, 58, 64, 88, 0, 461, 58, 64, 88, 0, 58, 64, 88, 0, 0,
      58, 61, 85, 0, 677, 485, 461, 58, 61, 85, 0, 58, 61, 85, 0, 58, 61, 85, 0, 0, 58,
      112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 61, 85, 0, 58, 112, 0,
      58, 112, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0, 58, 64, 88, 0, 58, 61,
      85, 0, 58, 112, 0, 58, 112, 0, 0, 0, 58, 112, 0, 85, 139, 0, 61, 139, 0, 58, 139,
      0, 58, 115, 0, 58, 112, 0, 58, 112, 0, 0, 85, 139, 0, 85, 139, 0, 112, 115, 139, 0,
      88, 91, 139, 0, 85, 91, 115, 0, 85, 88, 112, 0, 85, 139, 0, 0, 61, 139, 0, 112, 115,
      139, 0, 61, 139, 0, 64, 67, 139, 0, 61, 67, 115, 0, 61, 64, 112, 0, 61, 139, 0, 0,
      58, 139, 0, 88, 91, 139, 0, 64, 67, 139, 0, 58, 139, 0, 58, 67, 91, 0, 58, 64, 88,
      0, 58, 139, 0, 0, 58, 115, 0, 85, 91, 115, 0, 61, 67, 115, 0, 58, 67, 91, 0, 58,
      115, 0, 58, 61, 85, 0, 58, 115, 0, 0, 58, 112, 0, 85, 88, 112, 0, 61, 64, 112, 0,
      58, 64, 88, 0, 58, 61, 85, 0, 58, 112, 0, 58, 112, 0, 572020, 0, 58, 112, 0, 85, 139,
      0, 61, 139, 0, 58, 139, 0, 58, 115, 0, 58, 112, 0]),
  ([9, 5, 5, 5, 6, 4, 4], [39]),
  ([9, 5, 5, 6, 4, 5, 4], [36]),
  ([9, 5, 5, 6, 5, 4, 4], [36]),
  ([9, 5, 5, 7, 4, 4, 4], [36]),
  ([9, 5, 6, 4, 5, 5, 4], [33]),
  ([9, 5, 6, 4, 6, 4, 4], [33]),
  ([9, 5, 6, 5, 4, 5, 4], [33]),
  ([9, 5, 6, 5, 5, 4, 4], [33]),
  ([9, 5, 6, 6, 4, 4, 4], [33]),
  ([9, 5, 7, 4, 4, 5, 4], [33]),
  ([9, 5, 7, 4, 5, 4, 4], [33]),
  ([9, 5, 7, 5, 4, 4, 4], [33]),
  ([9, 5, 8, 4, 4, 4, 4], [33]),
  ([9, 6, 4, 4, 6, 5, 4], [30]),
  ([9, 6, 4, 5, 5, 5, 4], [30]),
  ([9, 6, 4, 5, 6, 4, 4], [30]),
  ([9, 6, 4, 6, 4, 5, 4], [30]),
  ([9, 6, 4, 6, 5, 4, 4], [30]),
  ([9, 6, 4, 7, 4, 4, 4], [30]),
  ([9, 6, 5, 4, 5, 5, 4], [30]),
  ([9, 6, 5, 4, 6, 4, 4], [30]),
  ([9, 6, 5, 5, 4, 5, 4], [30]),
  ([9, 6, 5, 5, 5, 4, 4], [30]),
  ([9, 6, 5, 6, 4, 4, 4], [30]),
  ([9, 6, 6, 4, 4, 5, 4], [30]),
  ([9, 6, 6, 4, 5, 4, 4], [30]),
  ([9, 6, 6, 5, 4, 4, 4], [30]),
  ([9, 6, 7, 4, 4, 4, 4], [30]),
  ([9, 7, 4, 4, 5, 5, 4], [30]),
  ([9, 7, 4, 4, 6, 4, 4], [30]),
  ([9, 7, 4, 5, 4, 5, 4], [30]),
  ([9, 7, 4, 5, 5, 4, 4], [30]),
  ([9, 7, 4, 6, 4, 4, 4], [30]),
  ([9, 7, 5, 4, 4, 5, 4], [30]),
  ([9, 7, 5, 4, 5, 4, 4], [30]),
  ([9, 7, 5, 5, 4, 4, 4], [30]),
  ([9, 7, 6, 4, 4, 4, 4], [30]),
  ([9, 8, 4, 4, 4, 5, 4], [30]),
  ([9, 8, 4, 4, 5, 4, 4], [30]),
  ([9, 8, 4, 5, 4, 4, 4], [30]),
  ([9, 8, 5, 4, 4, 4, 4], [30]),
  ([9, 9, 4, 4, 4, 4, 4], [30]),
  ([10, 4, 4, 5, 6, 5, 4], [36]),
  ([10, 4, 4, 6, 5, 5, 4], [36]),
  ([10, 4, 4, 6, 6, 4, 4], [36]),
  ([10, 4, 4, 7, 4, 5, 4], [36]),
  ([10, 4, 4, 7, 5, 4, 4], [36]),
  ([10, 4, 5, 4, 6, 5, 4], [33]),
  ([10, 4, 5, 5, 5, 5, 4], [33]),
  ([10, 4, 5, 5, 6, 4, 4], [33]),
  ([10, 4, 5, 6, 4, 5, 4], [33]),
  ([10, 4, 5, 6, 5, 4, 4], [33]),
  ([10, 4, 5, 7, 4, 4, 4], [33]),
  ([10, 4, 6, 4, 5, 5, 4], [33]),
  ([10, 4, 6, 4, 6, 4, 4], [33]),
  ([10, 4, 6, 5, 4, 5, 4], [33]),
  ([10, 4, 6, 5, 5, 4, 4], [33]),
  ([10, 4, 6, 6, 4, 4, 4], [33]),
  ([10, 4, 7, 4, 4, 5, 4], [33]),
  ([10, 4, 7, 4, 5, 4, 4], [33]),
  ([10, 4, 7, 5, 4, 4, 4], [33]),
  ([10, 4, 8, 4, 4, 4, 4], [33]),
  ([10, 5, 4, 4, 6, 5, 4], [30]),
  ([10, 5, 4, 5, 5, 5, 4], [30]),
  ([10, 5, 4, 5, 6, 4, 4], [30]),
  ([10, 5, 4, 6, 4, 5, 4], [30]),
  ([10, 5, 4, 6, 5, 4, 4], [30]),
  ([10, 5, 4, 7, 4, 4, 4], [30]),
  ([10, 5, 5, 4, 5, 5, 4], [30]),
  ([10, 5, 5, 4, 6, 4, 4], [30]),
  ([10, 5, 5, 5, 4, 5, 4], [30]),
  ([10, 5, 5, 5, 5, 4, 4], [30]),
  ([10, 5, 5, 6, 4, 4, 4], [30]),
  ([10, 5, 6, 4, 4, 5, 4], [30]),
  ([10, 5, 6, 4, 5, 4, 4], [30]),
  ([10, 5, 6, 5, 4, 4, 4], [30]),
  ([10, 5, 7, 4, 4, 4, 4], [30]),
  ([10, 6, 4, 4, 5, 5, 4], [30]),
  ([10, 6, 4, 4, 6, 4, 4], [30]),
  ([10, 6, 4, 5, 4, 5, 4], [30]),
  ([10, 6, 4, 5, 5, 4, 4], [30]),
  ([10, 6, 4, 6, 4, 4, 4], [30]),
  ([10, 6, 5, 4, 4, 5, 4], [30]),
  ([10, 6, 5, 4, 5, 4, 4], [30]),
  ([10, 6, 5, 5, 4, 4, 4], [30]),
  ([10, 6, 6, 4, 4, 4, 4], [30]),
  ([10, 7, 4, 4, 4, 5, 4], [30]),
  ([10, 7, 4, 4, 5, 4, 4], [30]),
  ([10, 7, 4, 5, 4, 4, 4], [30]),
  ([10, 7, 5, 4, 4, 4, 4], [30]),
  ([10, 8, 4, 4, 4, 4, 4], [30])
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem orders58_valid : (orders58.all fun row => checkRoot row.1 row.2) = true := by
  decide +kernel

private def allOrders : List (List (List ℕ × List ℕ)) := [
  orders0, orders1, orders2, orders3, orders4, orders5, orders6, orders7,
  orders8, orders9, orders10, orders11, orders12, orders13, orders14, orders15,
  orders16, orders17, orders18, orders19, orders20, orders21, orders22, orders23,
  orders24, orders25, orders26, orders27, orders28, orders29, orders30, orders31,
  orders32, orders33, orders34, orders35, orders36, orders37, orders38, orders39,
  orders40, orders41, orders42, orders43, orders44, orders45, orders46, orders47,
  orders48, orders49, orders50, orders51, orders52, orders53, orders54, orders55,
  orders56, orders57, orders58
]

private theorem allOrders_valid :
    (allOrders.all fun group => group.all fun row => checkRoot row.1 row.2) = true := by
  simp only [allOrders, List.all_cons, List.all_nil,
    orders0_valid, orders1_valid, orders2_valid, orders3_valid, orders4_valid,
    orders5_valid, orders6_valid, orders7_valid, orders8_valid, orders9_valid,
    orders10_valid, orders11_valid, orders12_valid, orders13_valid, orders14_valid,
    orders15_valid, orders16_valid, orders17_valid, orders18_valid, orders19_valid,
    orders20_valid, orders21_valid, orders22_valid, orders23_valid, orders24_valid,
    orders25_valid, orders26_valid, orders27_valid, orders28_valid, orders29_valid,
    orders30_valid, orders31_valid, orders32_valid, orders33_valid, orders34_valid,
    orders35_valid, orders36_valid, orders37_valid, orders38_valid, orders39_valid,
    orders40_valid, orders41_valid, orders42_valid, orders43_valid, orders44_valid,
    orders45_valid, orders46_valid, orders47_valid, orders48_valid, orders49_valid,
    orders50_valid, orders51_valid, orders52_valid, orders53_valid, orders54_valid,
    orders55_valid, orders56_valid, orders57_valid, orders58_valid, Bool.and_self]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem allOrders_counts : allOrders.flatten.map Prod.fst = countVectors 7 38 := by
  decide +kernel

private theorem mem_countVectors {n t : ℕ} {cs : List ℕ}
    (hL : cs.length = n) (hS : cs.sum = t)
    (hB : ∀ i < n, 4 ≤ cs[i]! ∧ cs[i]! ≤ n + 3 - i) :
    cs ∈ countVectors n t := by
  induction cs generalizing n t with
  | nil =>
    have hn : n = 0 := hL.symm
    have ht : t = 0 := hS.symm
    subst n
    subst t
    simp [countVectors]
  | cons a cs ih =>
    cases n with
    | zero => simp at hL
    | succ n =>
      have ha := hB 0 (by omega)
      simp at ha hL hS
      rw [countVectors]
      apply List.mem_flatMap.mpr
      refine ⟨a - 4, List.mem_range.mpr (by omega), ?_⟩
      rw [show a - 4 + 4 = a by omega, if_pos (show a ≤ t by omega)]
      apply List.mem_map.mpr
      refine ⟨cs, ih hL (by omega) ?_, rfl⟩
      intro i hi
      have hh := hB (i + 1) (by omega)
      change 4 ≤ cs[i]! ∧ cs[i]! ≤ n + 1 + 3 - (i + 1) at hh
      exact ⟨hh.1, by omega⟩

private theorem alphabet_sum_count {q : List ℕ} (h : ∀ a ∈ q, a < 7) :
    ((List.range 7).map (q.count ·)).sum = q.length := by
  rw [← List.sum_toFinset _ List.nodup_range]
  have hr : (List.range 7).toFinset = sevenAlphabet := by ext a; simp [sevenAlphabet]
  rw [hr, ← length_restrict_eq_sum]
  congr 1
  exact List.filter_eq_self.mpr (fun a ha => by simpa [sevenAlphabet] using h a ha)

private theorem normalizedCounts {q : List ℕ} (h : Covers sevenAlphabet (List.range 7 ++ q))
    (hq : ∀ a ∈ q, a < 7) (hL : (List.range 7 ++ q).length = 38) :
    (List.range 7).map ((List.range 7 ++ q).count ·) ∈ countVectors 7 38 := by
  apply mem_countVectors (by simp)
  · rw [alphabet_sum_count _ , hL]
    intro a ha
    exact (List.mem_append.mp ha).elim List.mem_range.mp (hq a)
  · intro a ha
    have hcount := seven_frequencies alphabet_card h hL.le (x := a) (by simpa [sevenAlphabet])
    have he : List.range 7 = List.range a ++ a :: List.range' (a + 1) (6 - a) := by
      calc
        List.range 7 = List.range' 0 (a + (6 - a + 1)) := by
          rw [show a + (6 - a + 1) = 7 by omega, List.range_eq_range']
        _ = List.range' 0 a ++ List.range' (0 + a) (6 - a + 1) :=
          List.range'_append_1.symm
        _ = _ := by rw [Nat.zero_add, List.range'_succ, ← List.range_eq_range']
    have hh : Covers sevenAlphabet (List.range a ++ a :: (List.range' (a + 1) (6 - a) ++ q)) := by
      simpa only [he, List.append_assoc, List.cons_append] using h
    have htail := cover_six_min (A := sevenAlphabet.erase a)
      (by rw [Finset.card_erase_of_mem (by simpa [sevenAlphabet]), alphabet_card])
      (restrict_complete (covers_after hh (by simpa [sevenAlphabet]) (by simp)))
    have hbudget := filter_plus_count (A := sevenAlphabet.erase a)
      (t := List.range' (a + 1) (6 - a) ++ q) (x := a) (by simp)
    have hzero : (List.range' (a + 1) (6 - a)).count a = 0 :=
      List.count_eq_zero.mpr (by simp)
    have hfirst : (List.range 7).count a = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    simp only [List.count_append, hzero, zero_add, List.length_append, List.length_range'] at hbudget
    simp only [List.length_append, List.length_range] at hL
    simp only [getElem!_pos, List.length_map, List.length_range, ha, List.getElem_map,
      List.getElem_range, List.count_append, hfirst]
    rw [List.count_append, hfirst] at hcount
    omega

private theorem exclude_normalized {q r s : List ℕ} (hq : ∀ a ∈ q, a < 7)
    (h : Covers sevenAlphabet (List.range 7 ++ q))
    (hL : (List.range 7 ++ q).length = 38)
    (hqrs : q = r ++ s) (hsN : s.Nodup) (hsA : s.toFinset = sevenAlphabet) : False := by
  let cs := (List.range 7).map ((List.range 7 ++ q).count ·)
  have hcs : cs ∈ countVectors 7 38 := normalizedCounts h hq hL
  rw [← allOrders_counts] at hcs
  obtain ⟨⟨counts, data⟩, hm, he⟩ := List.mem_map.mp hcs
  change counts = cs at he
  subst counts
  obtain ⟨group, hg, hm⟩ := List.mem_flatten.mp hm
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp allOrders_valid group hg) (cs, data) hm
  change checkRoot cs data = true at hcheck
  let rest := cs.map (· - 1)
  have hr : ∀ a < 7, rest[a]! = q.count a := by
    intro a ha
    have hfirst : (List.range 7).count a = 1 :=
      List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha)
    unfold rest cs
    simp only [getElem!_pos, List.length_map, List.length_range, ha, List.getElem_map,
      List.getElem_range, List.count_append, hfirst]
    omega
  have hl : q.length = 31 := by simp at hL; omega
  have hz := checkSeven_sound 40 (cert := data) h hq (by simp [rest, cs]) hr hqrs hsN hsA
    (fun a v e => head_available (hq a (by simp [e])) (e ▸ hr))
  change (checkSeven 40 (List.range 7) rest 31 (available rest) data).isSome = true at hcheck
  rw [← hl, hz] at hcheck
  simp at hcheck

private theorem seven_arch_exclusion {A : Finset ℕ} {w : List ℕ} (hA : A.card = 7)
    (hw : Covers A w) (hL : w.length = 38) (hAlph : ∀ x ∈ w, x ∈ A)
    (hfirst : ∃ x ∈ A, ∃ p t, w = p ++ x :: t ∧
      p.Nodup ∧ p.toFinset = A.erase x ∧ p.length = 6 ∧ w.count x = 4)
    (hlast : ∃ x ∈ A, ∃ p t, w.reverse = p ++ x :: t ∧
      p.Nodup ∧ p.toFinset = A.erase x ∧ p.length = 6 ∧ w.reverse.count x = 4) : False := by
  obtain ⟨a, ha, p, t, he, hpN, hpA, hpL, _⟩ := hfirst
  obtain ⟨b, hb, r, u, he', hrN, hrA, hrL, _⟩ := hlast
  let P := p ++ [a]
  let R := (b :: r.reverse)
  have hp : w = P ++ t := by simpa [P, List.append_assoc] using he
  have hr : w = u.reverse ++ R := by
    have hh := congrArg List.reverse he'
    simpa [R, List.reverse_append, List.reverse_cons, List.append_assoc] using hh
  have hpAN : P.toFinset = A := by
    suffices insert a (A.erase a) = A by simpa [P, hpA, Finset.union_comm] using this
    exact Finset.insert_erase ha
  have hrAN : R.toFinset = A := by simpa [R, hrA] using Finset.insert_erase hb
  have hpND : P.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hpN, by simp, ?_⟩
    intro x hx y hy e
    have hy' : y = a := List.mem_singleton.mp hy
    have hm := List.mem_toFinset.mpr ((e.trans hy') ▸ hx)
    rw [hpA] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  have hrND : R.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, by simpa using hrN⟩
    intro hm
    have hn : b ∈ r.toFinset := List.mem_toFinset.mpr (by simpa using hm)
    rw [hrA] at hn
    exact (Finset.mem_erase.mp hn).1 rfl
  have hpLen : P.length = 7 := by simp [P, hpL]
  have hrLen : R.length = 7 := by simp [R, hrL]
  let f := fun x => P.idxOf x
  let g := fun (i : ℕ) => P[i]!
  have hf : ∀ x ∈ A, f x < 7 := by
    intro x hx
    rw [← hpLen]
    exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (hpAN ▸ hx))
  have hg : ∀ i < 7, g i ∈ A := by
    intro i hi
    rw [← hpAN]
    exact List.mem_toFinset.mpr (by
      unfold g
      rw [getElem!_pos _ _ (by omega)]
      exact List.getElem_mem _)
  have hfg : ∀ i < 7, f (g i) = i := by
    intro i hi
    unfold f g
    rw [getElem!_pos _ _ (by omega)]
    exact List.get_idxOf hpND ⟨i, by omega⟩
  have hgf : ∀ x ∈ A, g (f x) = x := by
    intro x hx
    unfold f g
    rw [getElem!_pos _ _ (by have := hf x hx; exact hpLen ▸ this)]
    exact List.getElem_idxOf _
  have hP : P.map f = List.range 7 := by
    apply List.ext_getElem
    · simp [hpLen]
    · intro i hi hi'
      rw [List.getElem_map, List.getElem_range]
      exact List.get_idxOf hpND ⟨i, by simpa [hpLen] using hi'⟩
  have hR : (R.map f).Nodup := List.Nodup.map_on (fun x hx y hy e => by
    have hx' : x ∈ A := hrAN ▸ List.mem_toFinset.mpr hx
    have hy' : y ∈ A := hrAN ▸ List.mem_toFinset.mpr hy
    rw [← hgf x hx', ← hgf y hy', e]) hrND
  have hRA : (R.map f).toFinset = sevenAlphabet := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, sevenAlphabet, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hf y (hrAN ▸ List.mem_toFinset.mpr hy)
    · intro hx
      exact ⟨g x, List.mem_toFinset.mp (hrAN ▸ hg x hx), hfg x hx⟩
  have ht : ∀ x ∈ t.map f, x < 7 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hf y (hAlph y (hp ▸ List.mem_append_right _ hy))
  have hC : Covers sevenAlphabet (w.map f) := by
    intro v hv hvA hvL
    have hInv : (v.map g).map f = v := by
      rw [List.map_map]
      have he : v.map (f ∘ g) = v.map id := List.map_congr_left
        (fun x hx => hfg x (by simpa [sevenAlphabet] using hvA x hx))
      rw [he, List.map_id]
    have hN : (v.map g).Nodup := by
      have hh : ((v.map g).map f).Nodup := by rw [hInv]; exact hv
      exact hh.of_map
    have hh := (hw (v.map g) hN (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hg y (by simpa [sevenAlphabet] using hvA y hy))
      (by simpa [hA, alphabet_card] using hvL)).map f
    rwa [hInv] at hh
  have he1 : w.map f = List.range 7 ++ t.map f := by simp [hp, hP]
  have he2 : w.map f = u.reverse.map f ++ R.map f := by simp [hr]
  have hrle : (List.range 7).length ≤ (u.reverse.map f).length := by
    have hh := congrArg List.length hr
    simp [hL, hrLen] at hh
    simp
    omega
  have hv : t.map f = (u.reverse.map f).drop 7 ++ R.map f := by
    calc
      t.map f = (w.map f).drop 7 := by rw [he1]; exact (List.drop_left' (by simp)).symm
      _ = (u.reverse.map f).drop 7 ++ R.map f := by
        rw [he2, List.drop_append_of_le_length (by simpa using hrle)]
  exact exclude_normalized ht (he1 ▸ hC) (by rw [← he1, List.length_map, hL]) hv hR hRA

private theorem smallLower (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 7)
    (s : List ℕ) (hs : Good n s) : n ^ 2 + 4 - 2 * n ≤ s.length := by
  have h := covers_of_good hs
  have hc : (List.range' 1 n).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup (List.nodup_range' 1), List.length_range']
  by_cases hn7 : n ≤ 6
  · have hh := minimum_through_six (by omega) h
    rw [hc] at hh
    interval_cases n <;> exact hh
  have hn7' : n = 7 := by omega
  rcases hn7' with rfl
  by_contra! hlt
  have hL : s.length ≤ 38 := by omega
  have hR : Covers (List.range' 1 7).toFinset s.reverse := complete_reverse h
  have hRL : s.reverse.length ≤ 38 := by simpa using hL
  obtain ⟨hlen, hf⟩ := seven_first_arch hc h hL
  have hAlph : ∀ x ∈ s, x ∈ (List.range' 1 7).toFinset := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := hs.1 x hx
    exact List.mem_toFinset.mpr (List.mem_range'_1.mpr ⟨hx₁, by omega⟩)
  exact seven_arch_exclusion hc h hlen hAlph hf
    (seven_first_arch hc hR hRL).2

end OMA

theorem oma_root_main_oeis_a351468 : type_of% @OMA.S_oeis_a351468.main :=
  ⟨fun n hn hn' => ⟨OMA.smallWitness n hn hn', OMA.smallLower n hn hn'⟩, OMA.largeWitness⟩

theorem OMA.solution : OMA.R_oeis_a351468_R1.H2 :=
  oma_root_main_oeis_a351468.2
