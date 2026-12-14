import OMAStatements.S_mo_311875
import Mathlib

namespace OMA.S_mo_311875_pf

open OMA.S_mo_311875

section General

variable {T C : Type*} [DecidableEq T] [DecidableEq C] [Fintype C]

theorem count_erase (cells : T → Finset C) (S : Finset T) (a : T) (ha : a ∈ S) (x : C) :
    ((S.erase a).filter fun b => x ∈ cells b).card =
      (S.filter fun b => x ∈ cells b).card - (if x ∈ cells a then 1 else 0) := by
  rw [Finset.filter_erase]
  split_ifs with hx
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hx⟩)]
  · rw [Finset.erase_eq_of_notMem (s := S.filter (fun b => x ∈ cells b)) (a := a)
      (fun h => hx (Finset.mem_filter.mp h).2), Nat.sub_zero]

theorem count_insert (cells : T → Finset C) (S : Finset T) (a : T) (ha : a ∉ S) (x : C) :
    ((insert a S).filter fun b => x ∈ cells b).card =
      (S.filter fun b => x ∈ cells b).card + (if x ∈ cells a then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with hx
  · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
  · rfl

omit [Fintype C] in
theorem mem_completions (cells : T → Finset C) (paint : Finset T → Bool) (U : Finset T)
    (R : Finset C) (used S : Finset T) [Fintype C] :
    S ∈ completions cells paint U R used ↔
      S ⊆ U ∧ partitions cells R S ∧ paint (used ∪ S) = true := by
  unfold completions
  rw [Finset.mem_filter, Finset.mem_powerset]

theorem mem_choices (cells : T → Finset C) (U : Finset T) (R : Finset C) (c : C) (a : T) :
    a ∈ choices cells U R c ↔ a ∈ U ∧ c ∈ cells a ∧ cells a ⊆ R := by
  unfold choices
  rw [Finset.mem_filter]

theorem completions_eq (cells : T → Finset C) (paint : Finset T → Bool) (U : Finset T)
    (R : Finset C) (used : Finset T) (c : C) (hc : c ∈ R) :
    completions cells paint U R used = (choices cells U R c).biUnion (fun a =>
      (completions cells paint (U.erase a) (R \ cells a) (insert a used)).image (insert a)) := by
  ext S
  simp only [mem_completions, Finset.mem_biUnion, mem_choices, Finset.mem_image]
  unfold partitions
  constructor
  · rintro ⟨hSU, hpart, hpaint⟩
    have h1 := hpart c
    rw [if_pos hc] at h1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hmemf : a ∈ S.filter (fun b => c ∈ cells b) := by rw [ha]; exact Finset.mem_singleton_self a
    have haS : a ∈ S := (Finset.mem_filter.mp hmemf).1
    have hca : c ∈ cells a := (Finset.mem_filter.mp hmemf).2
    have hsub : cells a ⊆ R := by
      intro x hx
      by_contra hxR
      have := hpart x
      rw [if_neg hxR, Finset.card_eq_zero] at this
      have : a ∈ S.filter (fun b => x ∈ cells b) := Finset.mem_filter.mpr ⟨haS, hx⟩
      simp_all
    refine ⟨a, ⟨hSU haS, hca, hsub⟩, S.erase a, ⟨?_, ?_, ?_⟩, Finset.insert_erase haS⟩
    · exact Finset.erase_subset_erase a hSU
    · intro x
      rw [count_erase cells S a haS x, hpart x]
      by_cases hx : x ∈ cells a
      · rw [if_pos (hsub hx), if_pos hx, if_neg (fun h => (Finset.mem_sdiff.mp h).2 hx)]
      · rw [if_neg hx, Nat.sub_zero]
        congr 1
        exact propext ⟨fun h => Finset.mem_sdiff.mpr ⟨h, hx⟩, fun h => (Finset.mem_sdiff.mp h).1⟩
    · have : insert a used ∪ S.erase a = used ∪ S := by
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ((rfl | h) | ⟨-, h⟩)
          · exact Or.inr haS
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · by_cases hy : y = a
            · exact Or.inl (Or.inl hy)
            · exact Or.inr ⟨hy, h⟩
      rw [this]; exact hpaint
  · rintro ⟨a, ⟨haU, hca, hsub⟩, S', ⟨hS'U, hpart, hpaint⟩, rfl⟩
    have haS' : a ∉ S' := fun h => (Finset.mem_erase.mp (hS'U h)).1 rfl
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact haU
      · exact (Finset.mem_erase.mp (hS'U hy)).2
    · intro x
      rw [count_insert cells S' a haS' x, hpart x]
      by_cases hx : x ∈ cells a
      · rw [if_pos (hsub hx), if_pos hx, if_neg (fun h => (Finset.mem_sdiff.mp h).2 hx)]
      · rw [if_neg hx, add_zero]
        congr 1
        exact propext ⟨fun h => (Finset.mem_sdiff.mp h).1, fun h => Finset.mem_sdiff.mpr ⟨h, hx⟩⟩
    · have : used ∪ insert a S' = insert a used ∪ S' := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [this]; exact hpaint

theorem completions_card (cells : T → Finset C) (paint : Finset T → Bool) (U : Finset T)
    (R : Finset C) (used : Finset T) (c : C) (hc : c ∈ R) :
    (completions cells paint U R used).card = ∑ a ∈ choices cells U R c,
      (completions cells paint (U.erase a) (R \ cells a) (insert a used)).card := by
  rw [completions_eq cells paint U R used c hc, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a ha => ?_
    apply Finset.card_image_of_injOn
    intro S1 hS1 S2 hS2 h
    have h1 : a ∉ S1 := fun h' =>
      (Finset.mem_erase.mp (((mem_completions _ _ _ _ _ _).mp hS1).1 h')).1 rfl
    have h2 : a ∉ S2 := fun h' =>
      (Finset.mem_erase.mp (((mem_completions _ _ _ _ _ _).mp hS2).1 h')).1 rfl
    have := congrArg (fun S => Finset.erase S a) h
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro S hSa hSb
    obtain ⟨S1, hS1, rfl⟩ := Finset.mem_image.mp hSa
    obtain ⟨S2, hS2, hS2eq⟩ := Finset.mem_image.mp hSb
    -- both a and b cover c in the same completion
    have hmem : insert a S1 ∈ completions cells paint U R used := by
      rw [completions_eq cells paint U R used c hc, Finset.mem_biUnion]
      exact ⟨a, ha, Finset.mem_image_of_mem _ hS1⟩
    rw [mem_completions] at hmem
    have h1 := hmem.2.1 c
    rw [if_pos hc] at h1
    have hca : c ∈ cells a := ((mem_choices _ _ _ _ _).mp ha).2.1
    have hcb : c ∈ cells b := ((mem_choices _ _ _ _ _).mp hb).2.1
    have hbS : b ∈ insert a S1 := by rw [← hS2eq]; exact Finset.mem_insert_self _ _
    have hsub : ({a, b} : Finset T) ⊆ (insert a S1).filter (fun d => c ∈ cells d) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hca⟩
      · rw [Finset.mem_singleton] at hy; subst hy
        exact Finset.mem_filter.mpr ⟨hbS, hcb⟩
    have := Finset.card_le_card hsub
    rw [h1, Finset.card_pair hab] at this
    omega

theorem completions_empty (cells : T → Finset C) (paint : Finset T → Bool) (U : Finset T)
    (used : Finset T) (hne : ∀ a, (cells a).Nonempty) :
    (completions cells paint U ∅ used).card = if paint used then 1 else 0 := by
  have : completions cells paint U ∅ used = if paint used then {∅} else ∅ := by
    ext S
    rw [mem_completions]
    unfold partitions
    constructor
    · rintro ⟨-, hpart, hp⟩
      have hS : S = ∅ := by
        by_contra hS
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        obtain ⟨x, hx⟩ := hne a
        have h0 := hpart x
        rw [if_neg (Finset.notMem_empty x), Finset.card_eq_zero] at h0
        have : a ∈ S.filter (fun b => x ∈ cells b) := Finset.mem_filter.mpr ⟨ha, hx⟩
        rw [h0] at this
        exact Finset.notMem_empty a this
      subst hS
      rw [Finset.union_empty] at hp
      rw [if_pos hp]
      exact Finset.mem_singleton_self _
    · intro h
      by_cases hp : paint used = true
      · rw [if_pos hp, Finset.mem_singleton] at h
        subst h
        refine ⟨Finset.empty_subset _, fun x => by simp, by rw [Finset.union_empty]; exact hp⟩
      · rw [if_neg hp] at h
        exact absurd h (Finset.notMem_empty S)
  rw [this]
  split_ifs <;> simp

theorem pivot_eq (cells : T → Finset C) (paint : Finset T → Bool) (pick : Finset C → C)
    (hne : ∀ a, (cells a).Nonempty) (hpick : ∀ R : Finset C, R.Nonempty → pick R ∈ R) :
    ∀ (h : ℕ) (U : Finset T) (R : Finset C) (used : Finset T), R.card ≤ h →
      pivotCount cells paint pick h U R used = (completions cells paint U R used).card := by
  intro h
  induction h with
  | zero =>
    intro U R used hR
    have hR0 : R = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hR0
    simp only [pivotCount, true_and]
    rw [completions_empty cells paint U used hne]
  | succ h ih =>
    intro U R used hR
    simp only [pivotCount]
    by_cases hR0 : R = ∅
    · rw [if_pos hR0]
      subst hR0
      rw [completions_empty cells paint U used hne]
    · rw [if_neg hR0]
      have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR0
      have hc := hpick R hRne
      rw [completions_card cells paint U R used (pick R) hc]
      refine Finset.sum_congr rfl fun a ha => ?_
      apply ih
      have ha' := (mem_choices _ _ _ _ _).mp ha
      have hsub : cells a ⊆ R := ha'.2.2
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      have hpos : 0 < (cells a).card := Finset.card_pos.mpr ⟨_, ha'.2.1⟩
      omega

end General

theorem card_original : original.card = 36 := by decide +kernel

theorem partitions_original : partitions occupied Finset.univ original := by
  unfold partitions; decide +kernel

theorem allCells_complete : ∀ c : Cell, c ∈ allCells := by decide +kernel

theorem proper_id : proper id (fun _ => false) := by decide

theorem self_match (p : Placement) (hp : p.2 = id) : paintMatches p p := by
  refine ⟨fun _ => false, by rw [hp]; exact proper_id, fun i b => ?_⟩
  rw [hp]
  simp

theorem mem_original (p : Placement) : p ∈ original ↔
    fits p ∧ p.2 = id ∧ ∀ i, (p.1 i).val % extent p i = 0 := by
  unfold original; rw [Finset.mem_filter]; simp

set_option maxRecDepth 100000 in
theorem original_mem : original ∈ crackPatterns := by
  unfold crackPatterns
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, partitions_original, ?_⟩
  · intro p hp
    have hp' := (mem_original p).mp hp
    unfold candidates
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp'.1, p, hp, self_match p hp'.2.1⟩
  · refine ⟨fun x => x, Function.bijective_id, fun p => ?_⟩
    exact self_match p.val ((mem_original p.val).mp p.2).2.1

theorem crack_eq : crackPatterns = completions occupied allowedPaint candidates Finset.univ ∅ := by
  ext S
  rw [mem_completions]
  unfold crackPatterns allowedPaint
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.empty_union, decide_eq_true_iff]

theorem occupied_nonempty (p : Placement) : (occupied p).Nonempty := by
  refine ⟨p.1, ?_⟩
  unfold occupied
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i => ⟨le_rfl, ?_⟩⟩
  unfold extent
  omega

theorem firstFree_mem (R : Finset Cell) (hR : R.Nonempty) : firstFree R ∈ R := by
  obtain ⟨c, hc⟩ := hR
  unfold firstFree
  have hsome : (allCells.find? (fun c => decide (c ∈ R))).isSome := by
    rw [List.find?_isSome]
    exact ⟨c, allCells_complete c, by simpa using hc⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  rw [hy, Option.getD_some]
  have := List.find?_some hy
  simpa using this

theorem pivot_main :
    pivotCount occupied allowedPaint firstFree 216 candidates Finset.univ ∅ = crackPatterns.card := by
  rw [crack_eq]
  apply pivot_eq occupied allowedPaint firstFree occupied_nonempty firstFree_mem
  rw [Finset.card_univ]
  simp

end OMA.S_mo_311875_pf

set_option maxRecDepth 100000 in
open OMA.S_mo_311875 OMA.S_mo_311875_pf in
theorem OMA.solution : type_of% @OMA.S_mo_311875.main :=
  ⟨card_original, original_mem, pivot_main,
    fun U R used c hc => completions_card occupied allowedPaint U R used c hc⟩
