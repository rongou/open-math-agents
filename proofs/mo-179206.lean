import OMAStatements.S_mo_179206
import Mathlib

open scoped Classical
open OMA.S_mo_179206

namespace OMA.P_mo_179206

variable {N M : ℕ}

private theorem improve (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) (hX : IsMatching X)
    (R : Finset (Fin N × Fin M)) (hR : R ⊆ X) (hne : R.Nonempty)
    (f : Fin N × Fin M → Fin N × Fin M) (hf : ∀ p ∈ R, f p ∈ R)
    (hlt : ∀ p ∈ R, v p.1 p.2 < v (f p).1 p.2) :
    ∃ Y, IsMatching Y ∧ matchingWeight v X < matchingWeight v Y := by
  obtain ⟨p0, hp0⟩ := hne
  have hit : ∀ n, f^[n] p0 ∈ R := by
    intro n; induction n with
    | zero => simpa
    | succ n ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  set P := R.filter (· ∈ Function.periodicPts f) with hPdef
  have hPne : P.Nonempty := by
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] p0)
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨f^[a] p0, Finset.mem_filter.2 ⟨hit a, Function.mk_mem_periodicPts (n := b - a) (by omega) ?_⟩⟩
      show f^[b-a] (f^[a] p0) = f^[a] p0
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact he.symm
    · refine ⟨f^[b] p0, Finset.mem_filter.2 ⟨hit b, Function.mk_mem_periodicPts (n := a - b) (by omega) ?_⟩⟩
      show f^[a-b] (f^[b] p0) = f^[b] p0
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact he
  have hPR : P ⊆ R := Finset.filter_subset _ _
  have hPX : P ⊆ X := hPR.trans hR
  have hinj : Set.InjOn f P := (Function.bijOn_periodicPts f).injOn.mono (fun p hp => (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2)
  have hmaps : ∀ p ∈ P, f p ∈ P := fun p hp =>
    Finset.mem_filter.2 ⟨hf p (hPR hp), (Function.bijOn_periodicPts f).mapsTo (Finset.mem_filter.1 hp).2⟩
  have himg : P.image f = P := Finset.eq_of_subset_of_card_le (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq; exact hmaps p hp)
    (Finset.card_image_of_injOn hinj).ge
  -- items determine pairs in X
  have hitem : ∀ p ∈ X, ∀ q ∈ X, p.2 = q.2 → p = q := hX.2
  have hbid : ∀ p ∈ X, ∀ q ∈ X, p.1 = q.1 → p = q := hX.1
  set g : Fin N × Fin M → Fin N × Fin M := fun p => ((f p).1, p.2)
  have ginj : Set.InjOn g P := fun ⦃p⦄ hp ⦃q⦄ hq h => hitem p (hPX hp) q (hPX hq) (by have := congrArg Prod.snd h; simpa [g] using this)
  refine ⟨(X \ P) ∪ P.image g, ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb h1
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at ha hb
    rcases ha with ⟨haX, haP⟩ | ⟨p, hp, rfl⟩ <;> rcases hb with ⟨hbX, hbP⟩ | ⟨q, hq, rfl⟩
    · exact hbid a haX b hbX h1
    · exfalso; apply haP
      have := hbid a haX (f q) (hPX (hmaps q hq)) h1; rw [this]; exact hmaps q hq
    · exfalso; apply hbP
      have := hbid b hbX (f p) (hPX (hmaps p hp)) h1.symm; rw [this]; exact hmaps p hp
    · have e := hbid _ (hPX (hmaps p hp)) _ (hPX (hmaps q hq)) h1
      rw [hinj hp hq e]
  · intro a ha b hb h1
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image] at ha hb
    rcases ha with ⟨haX, haP⟩ | ⟨p, hp, rfl⟩ <;> rcases hb with ⟨hbX, hbP⟩ | ⟨q, hq, rfl⟩
    · exact hitem a haX b hbX h1
    · exact absurd (by rw [hitem a haX q (hPX hq) h1]; exact hq) haP
    · exact absurd (by rw [hitem b hbX p (hPX hp) h1.symm]; exact hp) hbP
    · rw [hitem p (hPX hp) q (hPX hq) h1]
  · have hdisj : Disjoint (X \ P) (P.image g) := by
      rw [Finset.disjoint_left]; intro a ha hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
      have h := Finset.mem_sdiff.1 ha
      exact h.2 (by rw [hitem _ h.1 p (hPX hp) rfl]; exact hp)
    unfold matchingWeight
    rw [Finset.sum_union hdisj, Finset.sum_image ginj, ← Finset.sum_sdiff hPX]
    gcongr ?_ + ?_
    exact Finset.sum_lt_sum_of_nonempty hPne (fun p hp => hlt p (hPR hp))

private theorem step (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) (hX : IsMatching X)
    (hW : ∀ Y, IsMatching Y → matchingWeight v Y ≤ matchingWeight v X)
    (D : Finset (Fin N × Fin M)) (hne : (X \ D).Nonempty) :
    ∃ p ∈ X \ D, ∀ k : Fin N, (∀ q ∈ D, q.1 ≠ k) → v k p.2 ≤ v p.1 p.2 := by
  haveI : Nonempty (Fin N) := ⟨hne.choose.1⟩
  haveI : Nonempty (Fin M) := ⟨hne.choose.2⟩
  by_contra h
  push_neg at h
  choose! kk hkkD hkk using h
  by_cases hA : ∃ p ∈ X \ D, ∀ q ∈ X, q.1 ≠ kk p
  · obtain ⟨p, hp, hfree⟩ := hA
    have hpX := (Finset.mem_sdiff.1 hp).1
    have hnot : (kk p, p.2) ∉ X.erase p := fun h => hfree _ (Finset.mem_of_mem_erase h) rfl
    have hY : IsMatching (insert (kk p, p.2) (X.erase p)) := by
      constructor
      · intro a ha b hb h1
        rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
        · rfl
        · exact absurd h1.symm (hfree b (Finset.mem_of_mem_erase hb))
        · exact absurd h1 (hfree a (Finset.mem_of_mem_erase ha))
        · exact hX.1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) h1
      · intro a ha b hb h1
        rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
        · rfl
        · exact absurd (hX.2 b (Finset.mem_of_mem_erase hb) p hpX h1.symm) (Finset.ne_of_mem_erase hb)
        · exact absurd (hX.2 a (Finset.mem_of_mem_erase ha) p hpX h1) (Finset.ne_of_mem_erase ha)
        · exact hX.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) h1
    have := hW _ hY
    unfold matchingWeight at this
    rw [Finset.sum_insert hnot, ← Finset.add_sum_erase X _ hpX] at this
    linarith [hkk p hp]
  · push_neg at hA
    choose! ff hffX hff using hA
    obtain ⟨Y, hYm, hYw⟩ := improve v X hX (X \ D) Finset.sdiff_subset hne ff
      (fun p hp => Finset.mem_sdiff.2 ⟨hffX p hp, fun hD => hkkD p hp _ hD (hff p hp)⟩)
      (fun p hp => by rw [hff p hp]; exact hkk p hp)
    exact absurd (hW Y hYm) (not_le.2 hYw)

def Good (v : Fin N → Fin M → ℝ) (L : List (Fin N × Fin M)) : Prop :=
  ∀ i (hi : i < L.length) (k : Fin N), (∀ j (hj : j < i), (L[j]'(hj.trans hi)).1 ≠ k) →
    v k (L[i]).2 ≤ v (L[i]).1 (L[i]).2

private theorem build (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) (hX : IsMatching X)
    (hW : ∀ Y, IsMatching Y → matchingWeight v Y ≤ matchingWeight v X) :
    ∀ n ≤ X.card, ∃ L : List (Fin N × Fin M), L.Nodup ∧ (∀ p ∈ L, p ∈ X) ∧ L.length = n ∧ Good v L := by
  intro n
  induction n with
  | zero => intro _; exact ⟨[], List.nodup_nil, by simp, rfl, fun i hi => by simp at hi⟩
  | succ n ih =>
    intro hn
    obtain ⟨L, hnd, hsub, hlen, hgood⟩ := ih (by omega)
    have hcard : L.toFinset.card = n := by rw [List.toFinset_card_of_nodup hnd, hlen]
    have hne : (X \ L.toFinset).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      intro h; have := Finset.card_le_card h; omega
    obtain ⟨p, hp, hpk⟩ := step v X hX hW L.toFinset hne
    have hpL : p ∉ L := fun h => (Finset.mem_sdiff.1 hp).2 (List.mem_toFinset.2 h)
    refine ⟨L ++ [p], ?_, ?_, by simp [hlen], ?_⟩
    · exact List.nodup_append.2 ⟨hnd, List.nodup_singleton p, fun a ha b hb h => hpL (by rw [List.mem_singleton.1 hb] at h; exact h ▸ ha)⟩
    · intro q hq
      rcases List.mem_append.1 hq with h | h
      · exact hsub q h
      · rw [List.mem_singleton.1 h]; exact (Finset.mem_sdiff.1 hp).1
    · intro i hi k hk
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 (hlen ▸ hi) with h | h
      · rw [List.getElem_append_left (hlen ▸ h)]
        refine hgood i (hlen ▸ h) k fun j hj => ?_
        have := hk j hj; rwa [List.getElem_append_left] at this
      · subst h
        rw [List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_singleton]
        apply hpk k
        intro q hq hqk
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hq)
        have := hk j (hlen ▸ hj); rw [List.getElem_append_left hj] at this
        exact this hqk

private theorem revenue_le (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M))
    (hW : ∀ Y, IsMatching Y → matchingWeight v Y ≤ matchingWeight v X)
    (σ : Equiv.Perm (Fin M)) (w : Fin M → Option (Fin N)) (hrun : ValidAuctionRun v σ w) :
    auctionRevenue v σ w ≤ matchingWeight v X := by
  let piece : Fin M → Finset (Fin N × Fin M) := fun t => (w t).elim ∅ (fun i => {(i, σ t)})
  have hmem : ∀ t a, a ∈ piece t ↔ w t = some a.1 ∧ a.2 = σ t := by
    intro t a; simp only [piece]; cases w t <;> simp [Prod.ext_iff, eq_comm]
  have hdisj : (Set.univ : Set (Fin M)).PairwiseDisjoint piece := by
    intro s _ t _ hst
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha hb
    exact hst (σ.injective (((hmem s a).1 ha).2.symm.trans ((hmem t a).1 hb).2))
  have hrev : auctionRevenue v σ w = matchingWeight v (Finset.univ.biUnion piece) := by
    unfold auctionRevenue matchingWeight
    rw [Finset.sum_biUnion (by simpa using hdisj)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [piece]; cases w t <;> simp
  rw [hrev]
  apply hW
  constructor
  · intro a ha b hb h1
    obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hb
    obtain ⟨hs1, hs2⟩ := (hmem s a).1 hs
    obtain ⟨ht1, ht2⟩ := (hmem t b).1 ht
    rw [h1] at hs1
    have hst : s = t := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hrun t; rw [ht1] at this; exact this.1 s h hs1
      · have := hrun s; rw [hs1] at this; exact this.1 t h ht1
    exact Prod.ext h1 (by rw [hs2, ht2, hst])
  · intro a ha b hb h1
    obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hb
    obtain ⟨hs1, hs2⟩ := (hmem s a).1 hs
    obtain ⟨ht1, ht2⟩ := (hmem t b).1 ht
    have hst : s = t := σ.injective (hs2.symm.trans (h1.trans ht2))
    subst hst
    exact Prod.ext (Option.some_injective _ (hs1.symm.trans ht1)) h1

private theorem achieve (v : Fin N → Fin M → ℝ) (X : Finset (Fin N × Fin M)) (hX : IsMatching X)
    (hW : ∀ Y, IsMatching Y → matchingWeight v Y ≤ matchingWeight v X)
    (hfull : (∃ j : Fin M, ∀ p ∈ X, p.2 ≠ j) → ∀ i : Fin N, ∃ p ∈ X, p.1 = i) :
    ∃ (σ : Equiv.Perm (Fin M)) (w : Fin M → Option (Fin N)),
      ValidAuctionRun v σ w ∧ auctionRevenue v σ w = matchingWeight v X := by
  obtain ⟨L, hnd, hsub, hlen, hgood⟩ := build v X hX hW X.card le_rfl
  have hLX : L.toFinset = X := Finset.eq_of_subset_of_card_le
    (fun p hp => hsub p (List.mem_toFinset.1 hp)) (by rw [List.toFinset_card_of_nodup hnd, hlen])
  have hmemL : ∀ p, p ∈ L ↔ p ∈ X := fun p => by rw [← hLX, List.mem_toFinset]
  set U := (Finset.univ.filter fun j : Fin M => ∀ p ∈ X, p.2 ≠ j).toList with hU
  set Li := L.map Prod.snd ++ U with hLi
  have hndi : Li.Nodup := by
    refine List.nodup_append.2 ⟨(List.nodup_map_iff_inj_on hnd).2
      (fun a ha b hb h => hX.2 a ((hmemL a).1 ha) b ((hmemL b).1 hb) h), Finset.nodup_toList _, ?_⟩
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    have := (Finset.mem_filter.1 (Finset.mem_toList.1 hb)).2 p ((hmemL p).1 hp)
    exact this hab
  have hall : ∀ j, j ∈ Li := by
    intro j
    by_cases h : ∃ p ∈ X, p.2 = j
    · obtain ⟨p, hp, rfl⟩ := h
      exact List.mem_append_left _ (List.mem_map.2 ⟨p, (hmemL p).2 hp, rfl⟩)
    · push_neg at h
      exact List.mem_append_right _ (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  set e := List.Nodup.getEquivOfForallMemList Li hndi hall
  have hlenM : Li.length = M := by simpa using Fintype.card_congr e
  have hLM : L.length ≤ M := by
    have := hlenM; simp only [hLi, List.length_append, List.length_map] at this; omega
  let σ : Equiv.Perm (Fin M) := (finCongr hlenM.symm).trans e
  have hσ : ∀ t : Fin M, σ t = Li[t.val]'(by omega) := fun t => rfl
  have hσL : ∀ t : Fin M, (ht : t.val < L.length) → σ t = (L[t.val]).2 := by
    intro t ht; rw [hσ]; simp [hLi, List.getElem_append_left, ht]
  have hσU : ∀ t : Fin M, L.length ≤ t.val → ∀ p ∈ X, p.2 ≠ σ t := by
    intro t ht
    have hm : σ t ∈ U := by
      rw [hσ]; simp only [hLi]
      rw [List.getElem_append_right (by simpa using ht)]; exact List.getElem_mem _
    exact (Finset.mem_filter.1 (Finset.mem_toList.1 hm)).2
  let w : Fin M → Option (Fin N) := fun t => if h : t.val < L.length then some (L[t.val]).1 else none
  refine ⟨σ, w, ?_, ?_⟩
  · intro t
    by_cases ht : t.val < L.length
    · have hwt : w t = some (L[t.val]).1 := dif_pos ht
      rw [hwt]
      refine ⟨fun s hs h => ?_, fun i hi => ?_⟩
      · have hs' : s.val < L.length := lt_trans hs ht
        have h' : (L[s.val]).1 = (L[t.val]).1 := by
          have : w s = some (L[s.val]).1 := dif_pos hs'
          rw [this] at h; exact Option.some_injective _ h
        have := hX.1 _ ((hmemL _).1 (List.getElem_mem _)) _ ((hmemL _).1 (List.getElem_mem _)) h'
        have := (List.Nodup.getElem_inj_iff hnd).1 this
        exact absurd this (Fin.val_ne_of_ne (ne_of_lt hs))
      · rw [hσL t ht]
        apply hgood t.val ht i
        intro j hj hji
        have hjM : j < M := by omega
        apply hi ⟨j, hjM⟩ (Fin.lt_def.2 hj)
        show (if h : j < L.length then some (L[j]).1 else none) = some i
        rw [dif_pos (by omega), hji]
    · have hwt : w t = none := dif_neg ht
      rw [hwt]
      intro i
      obtain ⟨p, hp, rfl⟩ := hfull ⟨σ t, hσU t (by omega)⟩ i
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmemL p).2 hp)
      refine ⟨⟨j, by omega⟩, Fin.lt_def.2 (by simp; omega), ?_⟩
      show (if h : j < L.length then some (L[j]).1 else none) = some (L[j]).1
      rw [dif_pos hj]
  · let g : ℕ → ℝ := fun n => if h : n < L.length then v (L[n]).1 (L[n]).2 else 0
    have h1 : auctionRevenue v σ w = ∑ t : Fin M, g t.val := by
      unfold auctionRevenue
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t.val < L.length
      · have hwt : w t = some (L[t.val]).1 := dif_pos ht
        rw [hwt]; simp only [g, dif_pos ht, hσL t ht]
      · have hwt : w t = none := dif_neg ht
        rw [hwt]; simp only [g, dif_neg ht]
    rw [h1, Fin.sum_univ_eq_sum_range (fun n => g n),
      ← Finset.sum_subset (Finset.range_subset_range.2 hLM) (fun n _ hn => dif_neg (by simpa using hn)),
      ← Fin.sum_univ_eq_sum_range (fun n => g n)]
    unfold matchingWeight
    rw [← hLX, List.sum_toFinset _ hnd, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, dif_pos i.isLt]

end OMA.P_mo_179206

open OMA.P_mo_179206 in
theorem OMA.solution : type_of% @OMA.S_mo_179206.main:= by
  intro N M v hv
  let S := (Finset.univ : Finset (Finset (Fin N × Fin M))).filter IsMatching
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [IsMatching]⟩⟩
  obtain ⟨X, hXS, hmax⟩ := S.exists_max_image (fun Y => toLex (matchingWeight v Y, Y.card)) hS
  have hX : IsMatching X := (Finset.mem_filter.1 hXS).2
  have hle : ∀ Y, IsMatching Y →
      toLex (matchingWeight v Y, Y.card) ≤ toLex (matchingWeight v X, X.card) :=
    fun Y hY => hmax Y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hY⟩)
  have hW : ∀ Y, IsMatching Y → matchingWeight v Y ≤ matchingWeight v X := fun Y hY => by
    have := hle Y hY
    rw [Prod.Lex.toLex_le_toLex] at this
    rcases this with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  have hfull : (∃ j : Fin M, ∀ p ∈ X, p.2 ≠ j) → ∀ i : Fin N, ∃ p ∈ X, p.1 = i := by
    rintro ⟨j, hj⟩ i
    by_contra hi
    push_neg at hi
    have hnot : (i, j) ∉ X := fun h => hi _ h rfl
    have hY : IsMatching (insert (i, j) X) := by
      constructor
      · intro a ha b hb h1
        rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
        · rfl
        · exact absurd h1.symm (hi b hb)
        · exact absurd h1 (hi a ha)
        · exact hX.1 a ha b hb h1
      · intro a ha b hb h1
        rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hb with rfl | hb
        · rfl
        · exact absurd h1.symm (hj b hb)
        · exact absurd h1 (hj a ha)
        · exact hX.2 a ha b hb h1
    have := hle _ hY
    rw [Prod.Lex.toLex_le_toLex] at this
    unfold matchingWeight at this
    rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot] at this
    rcases this with h | ⟨h, h'⟩
    · linarith [hv i j]
    · omega
  obtain ⟨σ, w, hrun, hrev⟩ := achieve v X hX hW hfull
  exact ⟨X, ⟨hX, hW⟩, fun σ w h => revenue_le v X hW σ w h, σ, w, hrun, hrev⟩
