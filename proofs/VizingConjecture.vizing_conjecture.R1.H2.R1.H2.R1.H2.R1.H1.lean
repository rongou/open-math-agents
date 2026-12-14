import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The global lemma: scheduling the fibres

Credit: @mht77

Step H1 of the reduction for Vizing's inequality when `γ(G) = 3` (Sun 2004; shorter proof by
Brešar 2015). The ordering argument here (witness scheduling) is our repair of a step the
published proof leaves unjustified.

`vz3_schedule` (Lemma A): a fibre with a coloured witness adapts to it, and when no uncoloured
fibre has a coloured witness, an uncoloured fibre is coloured together with its (uncoloured)
witness. Colours once chosen never change, so every certificate stays valid. Then every late
fibre is finished against the colouring of the non-late fibres, and coverage is checked colour by
colour.
-/

open Finset

theorem vz3_schedule {β σ : Type} [Fintype β] [DecidableEq β] [Inhabited σ] (A : Finset β)
    (St : β → Set σ) (w : β → β) (R : β → β → σ → σ → Prop)
    (hA1 : ∀ y, y ∉ A → ∃ s, s ∈ St y)
    (hA2 : ∀ y ∈ A, w y ≠ y ∧ ∀ s' ∈ St (w y), ∃ s ∈ St y, R y (w y) s s')
    (hA3 : ∀ y ∈ A, w y ∈ A → ∃ s ∈ St y, ∃ s' ∈ St (w y), R y (w y) s s' ∧ R (w y) y s' s) :
    ∃ f : β → σ, (∀ y, f y ∈ St y) ∧ ∀ y ∈ A, ∃ y', R y y' (f y) (f y') := by
  classical
  let P : Finset β → Prop := fun S => ∃ f : β → σ, (∀ y ∈ S, f y ∈ St y) ∧
    ∀ y ∈ S, y ∈ A → ∃ y' ∈ S, R y y' (f y) (f y')
  have step : ∀ n, ∀ S : Finset β, (univ \ S).card = n → (∀ y, y ∉ A → y ∈ S) → P S → P univ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro S hn hSA hP
    by_cases hS : S = univ
    · exact hS ▸ hP
    obtain ⟨y0, hy0⟩ : ∃ y, y ∉ S := by
      by_contra h
      push Not at h
      exact hS (eq_univ_of_forall h)
    obtain ⟨f, hf, hcert⟩ := hP
    have hlt : ∀ T : Finset β, S ⊂ T → (univ \ T).card < n := fun T hT => by
      have h1 := card_lt_card hT
      have h2 := card_le_univ T
      rw [← hn, card_univ_sdiff, card_univ_sdiff]
      omega
    by_cases hc1 : ∃ y, y ∉ S ∧ w y ∈ S
    · obtain ⟨y, hyS, hwS⟩ := hc1
      have hyA : y ∈ A := by
        by_contra h
        exact hyS (hSA y h)
      obtain ⟨hwy, hadapt⟩ := hA2 y hyA
      obtain ⟨s, hs, hR⟩ := hadapt (f (w y)) (hf _ hwS)
      refine ih _ (hlt (insert y S) (ssubset_insert hyS)) (insert y S) rfl
        (fun z hz => mem_insert_of_mem (hSA z hz)) ⟨Function.update f y s, ?_, ?_⟩
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · simpa using hs
        · have hzy : z ≠ y := fun h => hyS (h ▸ hz)
          rw [Function.update_of_ne hzy]
          exact hf z hz
      · intro z hz hzA
        rcases mem_insert.1 hz with rfl | hz
        · refine ⟨w z, mem_insert_of_mem hwS, ?_⟩
          rw [Function.update_self, Function.update_of_ne hwy]
          exact hR
        · have hzy : z ≠ y := fun h => hyS (h ▸ hz)
          obtain ⟨z', hz', hRz⟩ := hcert z hz hzA
          have hz'y : z' ≠ y := fun h => hyS (h ▸ hz')
          refine ⟨z', mem_insert_of_mem hz', ?_⟩
          rw [Function.update_of_ne hzy, Function.update_of_ne hz'y]
          exact hRz
    · push Not at hc1
      have hyA : y0 ∈ A := by
        by_contra h
        exact hy0 (hSA y0 h)
      have hwS : w y0 ∉ S := hc1 y0 hy0
      have hwA : w y0 ∈ A := by
        by_contra h
        exact hwS (hSA _ h)
      have hwy : w y0 ≠ y0 := (hA2 y0 hyA).1
      obtain ⟨s, hs, s', hs', hR1, hR2⟩ := hA3 y0 hyA hwA
      set y1 := w y0 with hy1
      let f' := Function.update (Function.update f y0 s) y1 s'
      have e0 : f' y0 = s := by
        simp only [f']
        rw [Function.update_of_ne hwy.symm, Function.update_self]
      have e1 : f' y1 = s' := by simp [f']
      have eo : ∀ z, z ∈ S → f' z = f z := fun z hz => by
        have h0 : z ≠ y0 := fun h => hy0 (h ▸ hz)
        have h1 : z ≠ y1 := fun h => hwS (h ▸ hz)
        simp only [f']
        rw [Function.update_of_ne h1, Function.update_of_ne h0]
      have hsub : S ⊂ insert y1 (insert y0 S) :=
        (ssubset_insert hy0).trans_subset (subset_insert _ _)
      refine ih _ (hlt _ hsub) (insert y1 (insert y0 S)) rfl
        (fun z hz => mem_insert_of_mem (mem_insert_of_mem (hSA z hz))) ⟨f', ?_, ?_⟩
      · intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · rw [e1]; exact hs'
        rcases mem_insert.1 hz with rfl | hz
        · rw [e0]; exact hs
        · rw [eo z hz]; exact hf z hz
      · intro z hz hzA
        rcases mem_insert.1 hz with rfl | hz
        · refine ⟨y0, mem_insert_of_mem (mem_insert_self _ _), ?_⟩
          rw [e0, e1]; exact hR2
        rcases mem_insert.1 hz with rfl | hz
        · refine ⟨y1, mem_insert_self _ _, ?_⟩
          rw [e0, e1]; exact hR1
        · obtain ⟨z', hz', hRz⟩ := hcert z hz hzA
          refine ⟨z', mem_insert_of_mem (mem_insert_of_mem hz'), ?_⟩
          rw [eo z hz, eo z' hz']
          exact hRz
  have base : P (univ.filter fun y => y ∉ A) := by
    refine ⟨fun y => if h : y ∉ A then (hA1 y h).choose else default, ?_, ?_⟩
    · intro y hy
      have h := (mem_filter.1 hy).2
      simp only [dif_pos h]
      exact (hA1 y h).choose_spec
    · intro y hy hyA
      exact ((mem_filter.1 hy).2 hyA).elim
  obtain ⟨f, hf, hcert⟩ := step _ _ rfl (fun y hy => mem_filter.2 ⟨mem_univ _, hy⟩) base
  exact ⟨f, fun y => hf y (mem_univ _), fun y hy => (hcert y (mem_univ _) hy).imp
    fun y' h => h.2⟩

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro β _ _ H m L U k w hi hii hiii hiv hv
  have k3 : ∀ y, k y = 0 ∨ k y = 1 ∨ k y = 2 := fun y => by
    rcases k y with ⟨_ | _ | _ | n, hn⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · omega
  let St : β → Set (Finset (Fin 3)) := fun y =>
    if k y = 0 then {s | s ∈ L y ∧ U y ⊆ s} else if k y = 1 then {s | s ∈ L y} else {∅}
  let R : β → β → Finset (Fin 3) → Finset (Fin 3) → Prop := fun y y' s s' =>
    H.Adj y y' ∧ k y' ≠ 2 ∧ U y ⊆ s ∪ s'
  have hStL : ∀ y, k y ≠ 2 → ∀ s ∈ St y, s ∈ L y := by
    intro y hy s hs
    rcases k3 y with h | h | h
    · simp only [St, h, if_true, Set.mem_ofPred_eq] at hs
      exact hs.1
    · simp only [St, h, if_true] at hs
      simpa [St, h] using hs
    · exact (hy h).elim
  have hSt1 : ∀ y, k y = 1 → ∀ s ∈ L y, s ∈ St y := fun y hy s hs => by
    simp only [St, hy, if_true]
    simpa using hs
  obtain ⟨f, hf, hcert⟩ := vz3_schedule (univ.filter fun y => k y = 1) St w R
    (by
      intro y hy
      have hy : k y ≠ 1 := fun h => hy (mem_filter.2 ⟨mem_univ _, h⟩)
      rcases k3 y with h | h | h
      · obtain ⟨s, hs, hU⟩ := hiii y h
        exact ⟨s, by simp only [St, h, if_true]; exact ⟨hs, hU⟩⟩
      · exact (hy h).elim
      · exact ⟨∅, by simp [St, h]⟩)
    (by
      intro y hy
      have hy := (mem_filter.1 hy).2
      obtain ⟨hadj, hk, had, -⟩ := hiv y hy
      refine ⟨fun h => hadj.ne h.symm, fun s' hs' => ?_⟩
      obtain ⟨s, hs, hU⟩ := had s' (hStL _ hk s' hs')
      exact ⟨s, hSt1 y hy s hs, hadj, hk, hU⟩)
    (by
      intro y hy hwy
      have hy := (mem_filter.1 hy).2
      have hwy := (mem_filter.1 hwy).2
      obtain ⟨hadj, hk, -, hpair⟩ := hiv y hy
      obtain ⟨s, hs, s', hs', hU⟩ := hpair hwy
      refine ⟨s, hSt1 y hy s hs, s', hSt1 _ hwy s' hs', ⟨hadj, hk, ?_⟩, ⟨hadj.symm, ?_, ?_⟩⟩
      · exact subset_union_left.trans hU
      · rw [hy]; decide
      · rw [union_comm]; exact subset_union_right.trans hU)
  have hfL : ∀ y, k y ≠ 2 → f y ∈ L y := fun y hy => hStL y hy _ (hf y)
  have hlate : ∀ y, k y = 2 → ∃ s : Finset (Fin 3), s.card ≤ m y ∧
      (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ f y') ∧
      (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
        i ∈ s ∨ i ∈ f y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ f y'') :=
    fun y hy => hv y hy f hfL
  classical
  let C : β → Finset (Fin 3) := fun y => if h : k y = 2 then (hlate y h).choose else f y
  have hCl : ∀ y (h : k y = 2), C y = (hlate y h).choose := fun y h => by simp [C, h]
  have hCn : ∀ y, k y ≠ 2 → C y = f y := fun y h => by simp [C, h]
  refine ⟨C, fun y => ?_, fun y i => ?_⟩
  · by_cases h : k y = 2
    · rw [hCl y h]; exact (hlate y h).choose_spec.1
    · rw [hCn y h]; exact hi y _ (hfL y h)
  by_cases h : k y = 2
  · rcases (hlate y h).choose_spec.2.1 i with h1 | ⟨y', hy', hk', hi'⟩
    · exact .inl (by rw [hCl y h]; exact h1)
    · exact .inr ⟨y', hy', by rw [hCn y' hk']; exact hi'⟩
  by_cases hU : i ∈ U y
  · rcases k3 y with h0 | h1 | h2
    · have : f y ∈ St y := hf y
      simp only [St, h0, if_true, Set.mem_ofPred_eq] at this
      exact .inl (by rw [hCn y h]; exact this.2 hU)
    · obtain ⟨y', hadj, hk', hU'⟩ := hcert y (mem_filter.2 ⟨mem_univ _, h1⟩)
      rcases mem_union.1 (hU' hU) with h3 | h3
      · exact .inl (by rw [hCn y h]; exact h3)
      · exact .inr ⟨y', hadj, by rw [hCn y' hk']; exact h3⟩
    · exact (h h2).elim
  obtain ⟨y', hy', hall⟩ := hii y i hU
  by_cases hk' : k y' = 2
  · have hyy : y' ≠ y := fun e => h (e ▸ hk')
    have hadj : H.Adj y y' := hy'.resolve_left hyy
    rcases (hlate y' hk').choose_spec.2.2 with hL | hsec
    · exact .inr ⟨y', hadj, by rw [hCl y' hk']; exact hall _ hL⟩
    · rcases hsec y hadj.symm i with h1 | h1 | ⟨y'', hy'', hk'', h1⟩
      · exact .inr ⟨y', hadj, by rw [hCl y' hk']; exact h1⟩
      · exact .inl (by rw [hCn y h]; exact h1)
      · exact .inr ⟨y'', hy'', by rw [hCn y'' hk'']; exact h1⟩
  · have hi' : i ∈ C y' := by rw [hCn y' hk']; exact hall _ (hfL y' hk')
    rcases hy' with rfl | hadj
    · exact .inl hi'
    · exact .inr ⟨y', hadj, hi'⟩
