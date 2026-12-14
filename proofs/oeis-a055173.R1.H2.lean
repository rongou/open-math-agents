import OMAReductions.R_oeis_a055173_R1

-- Step oeis-a055173.R1.H2: hypothesis H2 of reduction oeis-a055173.R1
-- Credit: @MatEE404
-- H2 := two positive indices with the same term are equal.
-- Proof: the count c k of 1 in stage k strictly increases and c j is written in stage j + 1, so the
-- duplicate-free list of stage k has length >= k and every index is eventually in range. Earlier stages
-- are prefixes, so their duplicate-free lists are prefixes too (eraseDups_append); a n and a m are then
-- entries n - 1 and m - 1 of one duplicate-free list.

namespace OMA.A055173K

open OMA.S_oeis_a055173

lemma nd_aux (n : ℕ) : ∀ l : List ℕ, l.length = n → l.eraseDups.Nodup := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons]
      refine List.nodup_cons.2 ⟨?_, ih _ ?_ _ rfl⟩
      · intro h
        rw [List.mem_eraseDups, List.mem_filter] at h
        simp at h
      · have := List.length_filter_le (fun b => !b == a) as
        simp only [List.length_cons] at hl
        omega

lemma nd (l : List ℕ) : l.eraseDups.Nodup := nd_aux _ l rfl

lemma stage_prefix (j k : ℕ) (h : j ≤ k) : stage j <+: stage k := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact List.prefix_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · exact (ih (by omega)).trans (List.prefix_append _ _)
    · have : j = k + 1 := by omega
      subst this
      exact List.prefix_refl _

lemma one_mem (k : ℕ) : 1 ∈ stage k :=
  (stage_prefix 0 k (Nat.zero_le k)).subset (by simp [stage])

lemma seg_mem (xs : List ℕ) (h : 1 ∈ xs) :
    1 ∈ nextSegment xs ∧ xs.count 1 ∈ nextSegment xs := by
  unfold nextSegment
  simp only [List.mem_flatMap, List.mem_eraseDups]
  exact ⟨⟨1, h, by simp⟩, ⟨1, h, by simp⟩⟩

lemma count_succ (k : ℕ) : (stage k).count 1 < (stage (k + 1)).count 1 := by
  have h := (seg_mem _ (one_mem k)).1
  simp only [stage, List.count_append]
  have := List.count_pos_iff.2 h
  omega

lemma count_mono : StrictMono (fun k => (stage k).count 1) :=
  strictMono_nat_of_lt_succ count_succ

lemma count_mem (j k : ℕ) (h : j < k) : (stage j).count 1 ∈ stage k := by
  have h1 : (stage j).count 1 ∈ stage (j + 1) :=
    List.mem_append_right _ (seg_mem _ (one_mem j)).2
  exact (stage_prefix (j + 1) k h).subset h1

lemma len_ge (k : ℕ) : k ≤ (stage k).eraseDups.length := by
  classical
  have hinj : Set.InjOn (fun j => (stage j).count 1) ((Finset.range k : Finset ℕ) : Set ℕ) :=
    count_mono.injective.injOn
  have hsub : (Finset.range k).image (fun j => (stage j).count 1) ⊆ (stage k).eraseDups.toFinset := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.mem_toFinset, List.mem_eraseDups]
    exact count_mem j k hj
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range,
    List.toFinset_card_of_nodup (nd _)] at h1
  exact h1

lemma stage_pos (k : ℕ) : ∀ x ∈ stage k, 0 < x := by
  induction k with
  | zero => intro x hx; simp [stage] at hx; omega
  | succ k ih =>
    intro x hx
    simp only [stage, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · unfold nextSegment at hx
      simp only [List.mem_flatMap, List.mem_eraseDups, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      obtain ⟨y, hy, rfl | rfl⟩ := hx
      · exact ih _ hy
      · exact List.count_pos_iff.2 hy

lemma idx_mem (n : ℕ) (hn : 1 ≤ n) :
    n - 1 < (stage (sInf {k : ℕ | n - 1 < (stage k).eraseDups.length})).eraseDups.length := by
  have hne : {k : ℕ | n - 1 < (stage k).eraseDups.length}.Nonempty :=
    ⟨n, by
      have := len_ge n
      simp only [Set.mem_setOf_eq]
      omega⟩
  exact Nat.sInf_mem hne

lemma ed_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) : l₁.eraseDups <+: l₂.eraseDups := by
  obtain ⟨r, rfl⟩ := h
  rw [List.eraseDups_append]
  exact List.prefix_append _ _

lemma a_eq (n K : ℕ) (hn : 1 ≤ n)
    (hK : sInf {k : ℕ | n - 1 < (stage k).eraseDups.length} ≤ K)
    (hi : n - 1 < (stage K).eraseDups.length) :
    a n = (stage K).eraseDups[n - 1] := by
  unfold a
  have h0 := idx_mem n hn
  rw [List.getD_eq_getElem _ _ h0]
  exact (ed_prefix (stage_prefix _ _ hK)).getElem h0

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  have h0 := idx_mem n hn
  unfold a
  rw [List.getD_eq_getElem _ _ h0]
  have hm := List.getElem_mem h0
  rw [List.mem_eraseDups] at hm
  exact stage_pos _ _ hm

end OMA.A055173K

theorem OMA.solution : OMA.R_oeis_a055173_R1.H2 := by
  intro n hn m hm hc
  simp only [Set.mem_Ici] at hn hm
  set K := max (sInf {k : ℕ | n - 1 < (OMA.S_oeis_a055173.stage k).eraseDups.length})
    (sInf {k : ℕ | m - 1 < (OMA.S_oeis_a055173.stage k).eraseDups.length})
  have hnl : n - 1 < (OMA.S_oeis_a055173.stage K).eraseDups.length :=
    lt_of_lt_of_le (OMA.A055173K.idx_mem n hn)
      (OMA.A055173K.ed_prefix (OMA.A055173K.stage_prefix _ _ (le_max_left _ _))).length_le
  have hml : m - 1 < (OMA.S_oeis_a055173.stage K).eraseDups.length :=
    lt_of_lt_of_le (OMA.A055173K.idx_mem m hm)
      (OMA.A055173K.ed_prefix (OMA.A055173K.stage_prefix _ _ (le_max_right _ _))).length_le
  rw [OMA.A055173K.a_eq n K hn (le_max_left _ _) hnl,
    OMA.A055173K.a_eq m K hm (le_max_right _ _) hml] at hc
  have := ((OMA.A055173K.nd _).getElem_inj_iff).mp hc
  omega
