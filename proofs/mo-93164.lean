import OMAStatements.S_mo_93164
import Mathlib

namespace OMA.P93164
open OMA.S_mo_93164 Finset

theorem label_append_mem {L : List Box} {b c : Box} (hb : b ∈ L) :
    label (L ++ [c]) b = label L b := by
  unfold label; rw [List.idxOf_append_of_mem hb]

theorem label_append_last {L : List Box} {c : Box} (hc : c ∉ L) :
    label (L ++ [c]) c = L.length + 1 := by
  unfold label; rw [List.idxOf_append_of_notMem hc]; simp

theorem label_le {L : List Box} {b : Box} (hb : b ∈ L) : label L b ≤ L.length := by
  unfold label; have := List.idxOf_lt_length_of_mem hb; omega

theorem erase_diagram {S : Shape} (hS : Diagram S) {c : Box} (hc : corner S c) :
    Diagram (S.erase c) := by
  intro b hb a h1 h2
  rw [Finset.mem_erase] at hb ⊢
  refine ⟨fun hac => ?_, hS b hb.2 a h1 h2⟩
  subst hac
  exact hb.1 (hc.2 b hb.2 h1 h2)

theorem mem_cornerList {S : Shape} {b : Box} : b ∈ cornerList S ↔ corner S b := by
  unfold cornerList
  simp only [List.mem_filter, List.mem_map, Finset.mem_sort, Finset.mem_image, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨Nat.pair b.1 b.2, ⟨b, h.1, rfl⟩, by simp⟩, h⟩

theorem exists_corner {S : Shape} (hne : S.Nonempty) : ∃ c, corner S c := by
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image S (fun b : Box => b.1 + b.2) hne
  refine ⟨b, hb, fun c hc h1 h2 => ?_⟩
  have := hmax c hc
  exact Prod.ext (by omega) (by omega)

theorem syt_snoc {S : Shape} {c : Box} (hc : corner S c) {L : List Box}
    (hL : StandardTableau (S.erase c) L) : StandardTableau S (L ++ [c]) := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  have hcL : c ∉ L := by
    intro h; rw [← List.mem_toFinset, h1] at h; simp at h
  have hmemL : ∀ b, b ∈ S → b ≠ c → b ∈ L := by
    intro b hb hbc; rw [← List.mem_toFinset, h1]; exact Finset.mem_erase.mpr ⟨hbc, hb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.toFinset_append, h1]; simp [Finset.insert_erase hc.1]
  · exact List.nodup_append.mpr ⟨h2, List.nodup_singleton c, fun a ha b hb hab =>
      hcL (by rw [List.mem_singleton] at hb; rw [hab, hb] at ha; exact ha)⟩
  · intro i j k hj hk hjk
    by_cases hkc : (i, k) = c
    · have hjc : (i, j) ≠ c := by intro h; rw [← h] at hkc; simp at hkc; omega
      have hjL := hmemL _ hj hjc
      rw [label_append_mem hjL, hkc, label_append_last hcL]
      have := label_le hjL; omega
    · by_cases hjc : (i, j) = c
      · exfalso; apply hkc
        have := hc.2 (i, k) hk (by rw [← hjc]) (by rw [← hjc]; exact hjk.le)
        exact this
      · rw [label_append_mem (hmemL _ hj hjc), label_append_mem (hmemL _ hk hkc)]
        exact h3 i j k (Finset.mem_erase.mpr ⟨hjc, hj⟩) (Finset.mem_erase.mpr ⟨hkc, hk⟩) hjk
  · intro i j k hj hk hjk
    by_cases hkc : (k, j) = c
    · have hjc : (i, j) ≠ c := by intro h; rw [← h] at hkc; simp at hkc; omega
      have hjL := hmemL _ hj hjc
      rw [label_append_mem hjL, hkc, label_append_last hcL]
      have := label_le hjL; omega
    · by_cases hjc : (i, j) = c
      · exfalso; apply hkc
        have := hc.2 (k, j) hk (by rw [← hjc]; exact hjk.le) (by rw [← hjc])
        exact this
      · rw [label_append_mem (hmemL _ hj hjc), label_append_mem (hmemL _ hk hkc)]
        exact h4 i j k (Finset.mem_erase.mpr ⟨hjc, hj⟩) (Finset.mem_erase.mpr ⟨hkc, hk⟩) hjk

theorem syt_unsnoc {S : Shape} (hS : Diagram S) {c : Box} {L : List Box}
    (hv : StandardTableau S (L ++ [c])) : corner S c ∧ StandardTableau (S.erase c) L := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hcL : c ∉ L := by
    have := (List.nodup_append.mp h2).2.2
    intro h; exact this c h c (List.mem_singleton_self c) rfl
  have hcS : c ∈ S := by rw [← h1]; simp
  have hmemL : ∀ b, b ∈ S → b ≠ c → b ∈ L := by
    intro b hb hbc
    rw [← h1, List.mem_toFinset, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hb
    · exact absurd (List.mem_singleton.mp hb) hbc
  have hlab : ∀ b ∈ L, label (L ++ [c]) b = label L b := fun b hb => label_append_mem hb
  refine ⟨⟨hcS, fun b hb hb1 hb2 => ?_⟩, ?_, ?_, ?_, ?_⟩
  · by_contra hbc
    have hbL := hmemL b hb hbc
    have hlb : label (L ++ [c]) b ≤ L.length := by rw [hlab b hbL]; exact label_le hbL
    have hlc : label (L ++ [c]) c = L.length + 1 := label_append_last hcL
    have hmid : (c.1, b.2) ∈ S := hS b hb _ hb1 le_rfl
    have e1 : label (L ++ [c]) c ≤ label (L ++ [c]) (c.1, b.2) := by
      rcases hb2.lt_or_eq with h | h
      · exact (h3 c.1 c.2 b.2 (by simpa using hcS) hmid h).le
      · rw [← h]
    have e2 : label (L ++ [c]) (c.1, b.2) ≤ label (L ++ [c]) b := by
      rcases hb1.lt_or_eq with h | h
      · exact (h4 c.1 b.2 b.1 hmid (by simpa using hb) h).le
      · rw [h]
    omega
  · apply Finset.ext; intro b
    rw [List.mem_toFinset, Finset.mem_erase]
    constructor
    · intro hb; refine ⟨fun h => hcL (h ▸ hb), ?_⟩
      rw [← h1]; simp [hb]
    · rintro ⟨hbc, hb⟩; exact hmemL b hb hbc
  · exact (List.nodup_append.mp h2).1
  · intro i j k hj hk hjk
    have hj' := hmemL _ (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have hk' := hmemL _ (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
    have := h3 i j k (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
    rwa [hlab _ hj', hlab _ hk'] at this
  · intro i j k hj hk hjk
    have hj' := hmemL _ (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have hk' := hmemL _ (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
    have := h4 i j k (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
    rwa [hlab _ hj', hlab _ hk'] at this

theorem score_snoc (w : ℕ → ℤ) (L : List Box) (c : Box) :
    score w (L ++ [c]) = score w L + w (L.length + 1) * content c := by
  unfold score; rw [List.mapIdx_append_one]; simp

theorem syt_length {S : Shape} {L : List Box} (h : StandardTableau S L) : L.length = S.card := by
  rw [← h.1, List.toFinset_card_of_nodup h.2.1]

theorem plan_spec (w : ℕ → ℤ) : ∀ h (S : Shape), S.card = h → Diagram S →
    StandardTableau S (planAux w h S) ∧
      ∀ v, StandardTableau S v → score w v ≤ score w (planAux w h S) := by
  intro h
  induction h with
  | zero =>
    intro S hcard _
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    refine ⟨⟨by simp [planAux], by simp [planAux], by simp, by simp⟩, fun v hv => ?_⟩
    have : v = [] := by
      have := hv.1; rw [List.toFinset_eq_empty_iff] at this; exact this
    subst this; simp [planAux]
  | succ h ih =>
    intro S hcard hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set opts := (cornerList S).map fun c => planAux w h (S.erase c) ++ [c] with hopts
    have hplan : planAux w (h + 1) S = (opts.argmax (score w)).getD [] := rfl
    have hopt_spec : ∀ c, corner S c →
        StandardTableau S (planAux w h (S.erase c) ++ [c]) ∧
        ∀ L, StandardTableau (S.erase c) L →
          score w (L ++ [c]) ≤ score w (planAux w h (S.erase c) ++ [c]) := by
      intro c hc
      have hcard' : (S.erase c).card = h := by rw [Finset.card_erase_of_mem hc.1]; omega
      obtain ⟨hsyt, hopt⟩ := ih (S.erase c) hcard' (erase_diagram hS hc)
      refine ⟨syt_snoc hc hsyt, fun L hL => ?_⟩
      rw [score_snoc, score_snoc, syt_length hL, syt_length hsyt]
      have := hopt L hL
      linarith
    obtain ⟨c0, hc0⟩ := exists_corner hne
    have hopts_ne : opts ≠ [] := by
      rw [hopts]; intro h0
      rw [List.map_eq_nil_iff] at h0
      have := mem_cornerList.mpr hc0
      rw [h0] at this; simp at this
    obtain ⟨best, hbest⟩ : ∃ best, opts.argmax (score w) = some best := by
      cases hx : opts.argmax (score w) with
      | none => exact absurd (List.argmax_eq_none.mp hx) hopts_ne
      | some b => exact ⟨b, rfl⟩
    rw [hplan, hbest, Option.getD_some]
    have hbmem := List.argmax_mem hbest
    rw [hopts, List.mem_map] at hbmem
    obtain ⟨cb, hcb, rfl⟩ := hbmem
    refine ⟨(hopt_spec cb (mem_cornerList.mp hcb)).1, fun v hv => ?_⟩
    have hvne : v ≠ [] := by
      intro h0; subst h0
      have := hv.1; simp at this; rw [← this] at hne; simp at hne
    obtain ⟨L, c, rfl⟩ : ∃ L c, v = L ++ [c] := by
      rcases List.eq_nil_or_concat v with h0 | ⟨L, c, h0⟩
      · exact absurd h0 hvne
      · exact ⟨L, c, by rw [h0, List.concat_eq_append]⟩
    obtain ⟨hcc, hL⟩ := syt_unsnoc hS hv
    have h1 := (hopt_spec c hcc).2 L hL
    have h2 : planAux w h (S.erase c) ++ [c] ∈ opts := by
      rw [hopts, List.mem_map]; exact ⟨c, mem_cornerList.mpr hcc, rfl⟩
    have h3 := List.le_of_mem_argmax h2 hbest
    exact h1.trans h3

theorem score_eq_sum {S : Shape} (A : Finset (Fin S.card)) (l : List Box)
    (hl : l.length = S.card) :
    score (selectedWeight A) l = ∑ j ∈ A, labelContent l j := by
  classical
  unfold score
  rw [List.mapIdx_eq_ofFn, List.sum_ofFn]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin l.length => (Fin.cast hl i) ∈ A)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin l.length => ¬ (Fin.cast hl i) ∈ A),
      selectedWeight A (i.val + 1) * content (l.get i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have : selectedWeight A (i.val + 1) = 0 := by
      unfold selectedWeight
      rw [if_neg]
      simp only [Finset.mem_image, not_exists, not_and]
      intro j hj hji
      apply hi
      have : j = Fin.cast hl i := Fin.ext (by simp; omega)
      rwa [← this]
    rw [this, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_nbij' (fun i => Fin.cast hl i) (fun j => Fin.cast hl.symm j) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simpa using hj
  · intro i _; simp
  · intro j _; simp
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have : selectedWeight A (i.val + 1) = 1 := by
      unfold selectedWeight
      rw [if_pos]
      exact Finset.mem_image.mpr ⟨Fin.cast hl i, hi, by simp⟩
    rw [this, one_mul]
    unfold labelContent
    simp

end OMA.P93164

open OMA.S_mo_93164 in
theorem OMA.solution : type_of% @OMA.S_mo_93164.main := by
  intro S hS A w l
  obtain ⟨hsyt, hopt⟩ := OMA.P93164.plan_spec w S.card S rfl hS
  refine ⟨hsyt, hopt, fun ρ hρ => ?_⟩
  have hact : ∀ v t, selectedAction ρ A v t =
      ((score w t.val : ℤ) : ℂ) * v t := by
    intro v t
    unfold selectedAction
    rw [LinearMap.sum_apply, Finset.sum_apply]
    have hρ' := hρ
    unfold YoungContentRule at hρ'
    simp only [hρ']
    rw [← Finset.sum_mul]
    congr 1
    rw [OMA.P93164.score_eq_sum A t.val (OMA.P93164.syt_length t.property)]
    push_cast; rfl
  refine ⟨?_, fun z hz => ?_⟩
  · classical
    let t0 : {v : List Box // StandardTableau S v} := ⟨l, hsyt⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single t0 1)
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      funext t
      rw [hact]
      by_cases ht : t = t0
      · subst ht; simp [t0]
      · simp [Pi.single_apply, ht]
    · intro h0
      have := congrFun h0 t0
      simp at this
  · obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
      by_contra h0; push Not at h0
      exact hv.2 (funext h0)
    have h1 := congrFun (Module.End.mem_eigenspace_iff.mp hv.1) t
    rw [hact, Pi.smul_apply, smul_eq_mul] at h1
    have hz' : z = ((score w t.val : ℤ) : ℂ) := (mul_right_cancel₀ ht h1).symm
    subst hz'
    refine ⟨by simp, ?_⟩
    have := hopt t.val t.property
    simp only [Complex.intCast_re]
    exact_mod_cast this
