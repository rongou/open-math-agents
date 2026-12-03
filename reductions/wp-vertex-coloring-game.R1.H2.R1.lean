import OMAReductions.R_wp_vertex_coloring_game_R1
import Mathlib

/-!
A necessary condition for losing with a palette of size p is a nonempty set A
of vertices of degree at least p, with |A| + deg_A(v) > p for every v in A.

If no such set exists, repeatedly remove a vertex with |A| + deg_A(v) ≤ p
and take the reverse removal order as Alice's priority order. While a high-degree
vertex v is pending, all earlier Alice moves chose earlier vertices in the order;
before v is colored, Bob can have made at most one move per earlier vertex.
The two contributions together leave a legal color at every pending vertex.

Chamberlin, DeCapua, Elser, Gerraputa, and Hamm, North Carolina Journal of
Mathematics and Statistics 5 (2019), 17–27, Theorem 4.1, used early coloring
of few maximum-degree vertices when the palette size equals the maximum degree.
Here the palette can be smaller than the maximum degree and the bound uses the
edges of every induced subset of the high-degree vertices.
-/

namespace OMA.R_wp_vertex_coloring_game_R1_H2_R1
open OMA.S_wp_vertex_coloring_game

private def blank {n p : ℕ} (s : Fin n → Option (Fin p)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => s v = none)

private def danger {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter (fun v => p ≤ (Finset.univ.filter (G.Adj v)).card)

private def pending {n p : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin n → Option (Fin p)) : Finset (Fin n) :=
  blank s ∩ danger G p

private lemma blank_update {n p : ℕ} (s : Fin n → Option (Fin p)) (v : Fin n) (c : Fin p) :
    blank (Function.update s v (some c)) = (blank s).erase v := by
  ext x
  by_cases h : x = v
  · subst x
    simp [blank]
  · simp [blank, h]

private lemma pending_update {n p : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin n → Option (Fin p)) (v : Fin n) (c : Fin p) :
    pending G (Function.update s v (some c)) = (pending G s).erase v := by
  unfold pending
  rw [blank_update]
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase]
  tauto




private def before {n : ℕ} (r : Fin n → ℕ) (v : Fin n)
    (A : Finset (Fin n)) : Finset (Fin n) :=
  A.filter (fun w => r w < r v)

private lemma before_erase {n : ℕ} (r : Fin n → ℕ) (v w : Fin n)
    (A : Finset (Fin n)) : before r v (A.erase w) = (before r v A).erase w := by
  ext a
  simp only [before, Finset.mem_filter, Finset.mem_erase]
  tauto

private def Priority {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℕ) (r : Fin n → ℕ) : Prop :=
  ∀ v ∈ danger G p,
    (before r v (danger G p)).card +
      ((before r v (danger G p)).filter (G.Adj v)).card < p

private def PlayedEarlier {n p : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n → ℕ) (s : Fin n → Option (Fin p)) (B : Finset (Fin n)) : Prop :=
  ∀ v ∈ pending G s, ∀ w, s w ≠ none → w ∉ B → w ∈ before r v (danger G p)

private def OnSchedule {n p : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : Fin n → ℕ) (s : Fin n → Option (Fin p)) (B : Finset (Fin n)) (t : Player) : Prop :=
  ∀ v ∈ pending G s, B.card + (before r v (pending G s)).card +
    (match t with | .alice => 0 | .bob => 1) ≤ (before r v (danger G p)).card

private lemma ready_on_schedule {n p : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : Fin n → ℕ) (hr : Priority G p r)
    (t : Player) (s : Fin n → Option (Fin p)) (B : Finset (Fin n))
    (hE : PlayedEarlier G r s B) (hS : OnSchedule G r s B t) : NoBlockedVertex G s := by
  intro v hv
  let seen : Finset (Fin n) := Finset.univ.filter (fun w => G.Adj v w ∧ s w ≠ none)
  have hseen : seen.card < p := by
    by_cases hh : v ∈ danger G p
    · have hpend : v ∈ pending G s := by simp [pending, blank, hh, hv]
      let prev := (before r v (danger G p)).filter (G.Adj v)
      have hsub : seen ⊆ B ∪ prev := by
        intro w hw
        obtain ⟨_, hadj, hcolored⟩ := Finset.mem_filter.mp hw
        by_cases hb : w ∈ B
        · exact Finset.mem_union_left _ hb
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hE v hpend w hcolored hb, hadj⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le B prev)
      have hs := hS v hpend
      have hp := hr v hh
      change (before r v (danger G p)).card + prev.card < p at hp
      omega
    · have hdeg : (Finset.univ.filter (G.Adj v)).card < p := by
        simpa [danger, Nat.not_le] using hh
      apply lt_of_le_of_lt _ hdeg
      apply Finset.card_le_card
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
  let used := seen.image s
  let allColors : Finset (Option (Fin p)) := (Finset.univ : Finset (Fin p)).image some
  have htotal : allColors.card = p := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ, Fintype.card_fin]
  have hc : used.card < allColors.card := by
    rw [htotal]
    exact lt_of_le_of_lt Finset.card_image_le hseen
  obtain ⟨o, ho, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ho
  refine ⟨c, hv, fun w hw hs => hnot ?_⟩
  exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, by simp [hs]⟩, hs⟩

private lemma wins_by_priority_aux {n p : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : Fin n → ℕ) (hinj : Set.InjOn r (danger G p : Set (Fin n))) (hr : Priority G p r) :
    ∀ (m : ℕ) (t : Player) (s : Fin n → Option (Fin p)) (B : Finset (Fin n)),
    (blank s).card = m → PlayedEarlier G r s B → OnSchedule G r s B t →
    AliceWinsFrom G p t s := by
  intro m
  induction m with
  | zero =>
      intro t s B hm _ _
      apply AliceWinsFrom.complete
      intro v
      cases h : s v with
      | some c => exact ⟨c, rfl⟩
      | none =>
          have hn : v ∈ blank s := by simp [blank, h]
          have := Finset.card_pos.mpr ⟨v, hn⟩
          omega
  | succ m ih =>
      intro t s B hm hE hS
      have ready := ready_on_schedule G r hr t s B hE hS
      have hcount (v : Fin n) (c : Fin p) (hv : s v = none) :
          (blank (Function.update s v (some c))).card = m := by
        rw [blank_update, Finset.card_erase_of_mem (by simp [blank, hv]), hm]
        omega
      cases t with
      | alice =>
          have chooseMove :
              ∃ v ∈ blank s, ∀ w ∈ (pending G s).erase v,
                v ∈ before r w (pending G s) := by
            by_cases hne : (pending G s).Nonempty
            · obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (pending G s) r hne
              refine ⟨v, (Finset.mem_inter.mp hv).1, ?_⟩
              intro w hw
              obtain ⟨hne', hw⟩ := Finset.mem_erase.mp hw
              exact Finset.mem_filter.mpr ⟨hv, lt_of_le_of_ne (hmin w hw) (fun h => hne' (hinj (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hv).2 h.symm))⟩
            · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (blank s).card by omega)
              exact ⟨v, hv, fun w hw => (hne ⟨w, Finset.mem_of_mem_erase hw⟩).elim⟩
          obtain ⟨v, hv, hpick⟩ := chooseMove
          have hvnone : s v = none := (Finset.mem_filter.mp hv).2
          obtain ⟨c, hc⟩ := ready v hvnone
          apply AliceWinsFrom.alice s ready v c hc
          apply ih .bob _ B (hcount v c hvnone)
          · intro w hw x hx hB
            rw [pending_update] at hw
            by_cases h : x = v
            · subst x
              obtain ⟨hp, hlt⟩ := Finset.mem_filter.mp (hpick w hw)
              exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hp).2, hlt⟩
            · rw [Function.update_of_ne h] at hx
              exact hE w (Finset.mem_of_mem_erase hw) x hx hB
          · intro w hw
            rw [pending_update] at hw
            rw [pending_update, before_erase, Finset.card_erase_of_mem (hpick w hw)]
            have hb := hS w (Finset.mem_of_mem_erase hw)
            have hpos := Finset.card_pos.mpr ⟨v, hpick w hw⟩
            simp only at hb ⊢
            omega
      | bob =>
          apply AliceWinsFrom.bob s ready
          intro v c hc
          apply ih .alice _ (insert v B) (hcount v c hc.1)
          · intro w hw x hx hB
            rw [pending_update] at hw
            have h : x ≠ v := fun he => hB (by simp [he])
            rw [Function.update_of_ne h] at hx
            exact hE w (Finset.mem_of_mem_erase hw) x hx
              (fun hm => hB (Finset.mem_insert_of_mem hm))
          · intro w hw
            rw [pending_update] at hw
            rw [pending_update, before_erase]
            have hb := hS w (Finset.mem_of_mem_erase hw)
            have hcB := Finset.card_insert_le (s := B) (a := v)
            have hErase := Finset.card_erase_le (s := before r w (pending G s)) (a := v)
            simp only at hb ⊢
            omega

private lemma wins_by_priority {n p : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : Fin n → ℕ) (hinj : Set.InjOn r (danger G p : Set (Fin n))) (hr : Priority G p r) :
    AliceWinsFrom G p .alice (fun _ ↦ none) := by
  apply wins_by_priority_aux G r hinj hr n .alice _ ∅
  · simp [blank]
  · intro _ _ _ h
    exact (h rfl).elim
  · intro _ _
    simp [pending, blank]

/-- In a small remaining set, some vertex can be placed last in the priority order. -/
private def CanRemove {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ A ⊆ S, A.Nonempty → ∃ v ∈ A, A.card + (A.filter (G.Adj v)).card ≤ p

private lemma rank_exists {n p : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (hS : CanRemove G p S) :
    ∃ r : Fin n → ℕ, Set.InjOn r (S : Set (Fin n)) ∧
      (∀ v ∈ S, r v < S.card) ∧
      (∀ v ∈ S, (before r v S).card + ((before r v S).filter (G.Adj v)).card < p) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
      by_cases hne : S.Nonempty
      · obtain ⟨v, hv, hd⟩ := hS S (fun _ h => h) hne
        have her : S.erase v ⊆ S := Finset.erase_subset _ _
        have hsmall : S.erase v ⊂ S := Finset.erase_ssubset hv
        obtain ⟨r, hinj, hbound, hprior⟩ := ih (S.erase v) hsmall
          (fun A hA hneA => hS A (hA.trans her) hneA)
        let r' := Function.update r v (S.erase v).card
        have hv' : r' v = (S.erase v).card := by simp [r']
        have hne' {w : Fin n} (hw : w ∈ S.erase v) : r' w = r w := by
          simp [r', (Finset.mem_erase.mp hw).1]
        have hcard : (S.erase v).card < S.card := Finset.card_lt_card hsmall
        have hbefore_v : before r' v S = S.erase v := by
          ext w
          by_cases h : w = v
          · simp [h, before]
          · simp only [before, Finset.mem_filter]
            constructor
            · exact fun hw => Finset.mem_erase.mpr ⟨h, hw.1⟩
            · intro hwe
              exact ⟨Finset.mem_of_mem_erase hwe, by simpa [hne' hwe, hv'] using hbound w hwe⟩
        have hbefore_other {w : Fin n} (hw : w ∈ S.erase v) :
            before r' w S = before r w (S.erase v) := by
          ext u
          by_cases h : u = v
          · subst u
            have hn := not_lt_of_ge (Nat.le_of_lt (hbound w hw))
            simp [before, hv', hne' hw, hn]
          · simp only [before, Finset.mem_filter, Finset.mem_erase]
            by_cases hu : u ∈ S
            · have hue : u ∈ S.erase v := Finset.mem_erase.mpr ⟨h, hu⟩
              simp [h, hu, hne' hw, hne' hue]
            · simp [hu]
        refine ⟨r', ?_, ?_, ?_⟩
        · intro a ha b hb he
          change a ∈ S at ha
          change b ∈ S at hb
          by_cases hav : a = v
          · subst a
            by_contra h
            have hbe := Finset.mem_erase.mpr ⟨Ne.symm h, hb⟩
            rw [hv', hne' hbe] at he
            exact (ne_of_lt (hbound b hbe)) he.symm
          · have hae := Finset.mem_erase.mpr ⟨hav, ha⟩
            by_cases hbv : b = v
            · subst b
              rw [hne' hae, hv'] at he
              exact ((ne_of_lt (hbound a hae)) he).elim
            · have hbe := Finset.mem_erase.mpr ⟨hbv, hb⟩
              rw [hne' hae, hne' hbe] at he
              exact hinj hae hbe he
        · intro w hw
          by_cases hwv : w = v
          · simpa [hwv, hv'] using hcard
          · have hwe := Finset.mem_erase.mpr ⟨hwv, hw⟩
            simpa [hne' hwe] using (hbound w hwe).trans hcard
        · intro w hw
          by_cases hwv : w = v
          · subst w
            rw [hbefore_v]
            have hFilt := Finset.card_le_card (s := (S.erase v).filter (G.Adj v))
              (t := S.filter (G.Adj v)) (Finset.filter_subset_filter _ her)
            omega
          · have hwe := Finset.mem_erase.mpr ⟨hwv, hw⟩
            rw [hbefore_other hwe]
            exact hprior w hwe
      · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst S
        refine ⟨fun _ => 0, ?_, by simp, by simp⟩
        simp [Set.InjOn]

private lemma wins_without_dense_core {n p : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : CanRemove G p (danger G p)) :
    AliceWinsFrom G p .alice (fun _ ↦ none) := by
  obtain ⟨r, hi, _, hp⟩ := rank_exists G (danger G p) h
  exact wins_by_priority G r hi hp


/-- A set of high-degree vertices which cannot be pruned by the priority strategy. -/
private def HasDenseCore {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : ℕ) : Prop :=
  ∃ A : Finset (Fin n), A ⊆ danger G p ∧ A.Nonempty ∧
    ∀ v ∈ A, p < A.card + (A.filter (G.Adj v)).card

/-- Residual for three colors versus four. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    5 ≤ n →
    (∃ f : Fin n → Fin 3, ∀ u v, G.Adj u v → f u ≠ f v) →
    HasDenseCore G 4 →
    AliceWinsFrom G 3 .alice (fun _ ↦ none) →
    AliceWinsFrom G 4 .alice (fun _ ↦ none)

/-- Residual for at least four initial colors. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ k → k + 2 ≤ n →
    (∃ f : Fin n → Fin k, ∀ u v, G.Adj u v → f u ≠ f v) →
    HasDenseCore G (k + 1) →
    AliceWinsFrom G k .alice (fun _ ↦ none) →
    AliceWinsFrom G (k + 1) .alice (fun _ ↦ none)

theorem main : H1 → H2 → OMA.R_wp_vertex_coloring_game_R1.H2 := by
  intro h1 h2 n k G _ hk hn hcolor _ hwin
  by_cases hc : HasDenseCore G (k + 1)
  · by_cases he : k = 3
    · subst k
      exact h1 n G hn hcolor hc hwin
    · exact h2 n k G (by omega) hn hcolor hc hwin
  · apply wins_without_dense_core G
    intro A hA hne
    by_contra! h
    exact hc ⟨A, hA, hne, h⟩

end OMA.R_wp_vertex_coloring_game_R1_H2_R1
